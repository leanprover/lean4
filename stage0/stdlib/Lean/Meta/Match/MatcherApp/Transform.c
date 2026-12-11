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
lean_object* l_Subarray_empty___redArg();
lean_object* l_Array_instInhabited___redArg();
lean_object* l_instInhabitedOfMonad___redArg(lean_object*, lean_object*);
lean_object* lean_panic_fn_borrowed(lean_object*, lean_object*);
lean_object* l_Lean_Meta_whnfForall(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_array_push(lean_object*, lean_object*);
lean_object* l_Lean_Meta_mkLambdaFVars(lean_object*, lean_object*, uint8_t, uint8_t, uint8_t, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_isExprDefEq(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_withLocalDeclNoLocalInstanceUpdate___redArg(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_stringToMessageData(lean_object*);
lean_object* lean_st_ref_get(lean_object*);
lean_object* l_Lean_Environment_setRecordingDeps(lean_object*, uint8_t);
lean_object* l_Lean_Meta_instantiateForall(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_Exception_isInterrupt(lean_object*);
uint8_t l_Lean_Exception_isRuntime(lean_object*);
lean_object* lean_array_get_size(lean_object*);
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
lean_object* l_Nat_reprFast(lean_object*);
lean_object* l_Lean_MessageData_ofFormat(lean_object*);
size_t lean_usize_add(size_t, size_t);
uint8_t lean_usize_dec_lt(size_t, size_t);
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
lean_object* lean_array_fget(lean_object*, lean_object*);
lean_object* lean_nat_add(lean_object*, lean_object*);
lean_object* lean_array_uget_borrowed(lean_object*, size_t);
lean_object* l_Lean_Meta_isProof(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_mkEqHEq(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_mkArrow(lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_Expr_isHEq(lean_object*);
uint8_t l_Lean_Expr_isFVar(lean_object*);
size_t lean_array_size(lean_object*);
lean_object* lean_array_uget(lean_object*, size_t);
lean_object* lean_array_uset(lean_object*, size_t, lean_object*);
lean_object* lean_infer_type(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_MatcherApp_altNumParams(lean_object*);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
lean_object* lean_array_fget_borrowed(lean_object*, lean_object*);
lean_object* l_Lean_Expr_getAppNumArgs(lean_object*);
lean_object* lean_nat_sub(lean_object*, lean_object*);
lean_object* l_Lean_Expr_getRevArg_x21(lean_object*, lean_object*);
lean_object* l___private_Lean_Meta_Basic_0__Lean_Meta_forallTelescopeReducingAux(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l___private_Lean_Meta_Basic_0__Lean_Meta_forallTelescopeReducingAuxAux(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_array_to_list(lean_object*);
lean_object* l_Lean_mkConst(lean_object*, lean_object*);
lean_object* l_Lean_mkAppN(lean_object*, lean_object*);
lean_object* l_Lean_Expr_app___override(lean_object*, lean_object*);
lean_object* l_Lean_Meta_isTypeCorrect(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
extern lean_object* l_Lean_instInhabitedExpr;
lean_object* lean_array_get_borrowed(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_kabstract(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_expr_instantiate1(lean_object*, lean_object*);
lean_object* l_Lean_Meta_mkEq(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_array_set(lean_object*, lean_object*, lean_object*);
lean_object* l___private_Lean_Meta_Basic_0__Lean_Meta_lambdaTelescopeImp(lean_object*, lean_object*, uint8_t, uint8_t, uint8_t, uint8_t, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Array_zip___redArg(lean_object*, lean_object*);
size_t lean_usize_of_nat(lean_object*);
uint8_t lean_usize_dec_eq(size_t, size_t);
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
lean_object* l_Lean_Meta_instantiateLambda(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Array_append___redArg(lean_object*, lean_object*);
lean_object* l_Lean_Meta_getLevel___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_mkLambdaFVars___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Array_toSubarray___redArg(lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_Expr_hasFVar(lean_object*);
uint8_t l_Lean_instBEqFVarId_beq(lean_object*, lean_object*);
lean_object* l_Lean_MessageData_ofExpr(lean_object*);
lean_object* l_Subarray_copy___redArg(lean_object*);
lean_object* lean_usize_to_nat(size_t);
lean_object* lean_array_get(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_instantiateLambda___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_lambdaTelescope___redArg(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t);
lean_object* l_Lean_Meta_forallBoundedTelescope___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, uint8_t);
lean_object* l_Lean_Name_mkStr1(lean_object*);
lean_object* l_Lean_throwError___redArg(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_FVarId_getUserName___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*);
lean_object* l_Lean_Meta_mkEqRefl(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_mkHEqRefl(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_isCasesOnRecursor(lean_object*, lean_object*);
lean_object* l_Lean_Meta_mkEqHEq___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_isProof___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*);
lean_object* l_Lean_indentExpr(lean_object*);
lean_object* l_WellFounded_opaqueFix_u2083___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_inferArgumentTypesN___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_indentD(lean_object*);
lean_object* l_Lean_Meta_check___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_mapErrorImp___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_mkPanicMessageWithDecl(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_panic___redArg(lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr2(lean_object*, lean_object*);
lean_object* l_Lean_Meta_mkAppM___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_instantiateForall___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_Match_forallAltVarsTelescope___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_Match_getEquationsFor___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Array_reverse___redArg(lean_object*);
lean_object* l_Lean_MessageData_ofName(lean_object*);
lean_object* l_Lean_Meta_Match_MatcherInfo_getNumDiscrEqs(lean_object*);
lean_object* l_Lean_Meta_getMatcherInfo_x3f___redArg(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_whnfD(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_array_fset(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Expr_replaceFVar(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_getLevel(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_mkFreshExprSyntheticOpaqueMVar(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Expr_mvarId_x21(lean_object*);
lean_object* l_Lean_Meta_Split_simpMatchTarget(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_MVarId_refl(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_mkEqMPR(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_MVarId_admit(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_arrowDomainsN(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Expr_sort___override(lean_object*);
lean_object* l_Lean_Meta_MatcherApp_toExpr(lean_object*);
lean_object* l_Lean_mkArrowN(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Level_succ___override(lean_object*);
lean_object* l_Lean_Meta_inferArgumentTypesN(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_FVarId_getUserName___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_get_match_equations_for(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_mkAppM(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_Match_Extension_getMatcherInfo_x3f(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_lambdaBoundedTelescope___at___00__private_Lean_Meta_Match_MatcherApp_Transform_0__Lean_Meta_MatcherApp_updateAlts_spec__1___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_lambdaBoundedTelescope___at___00__private_Lean_Meta_Match_MatcherApp_Transform_0__Lean_Meta_MatcherApp_updateAlts_spec__1___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_lambdaBoundedTelescope___at___00__private_Lean_Meta_Match_MatcherApp_Transform_0__Lean_Meta_MatcherApp_updateAlts_spec__1___redArg(lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_lambdaBoundedTelescope___at___00__private_Lean_Meta_Match_MatcherApp_Transform_0__Lean_Meta_MatcherApp_updateAlts_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_lambdaBoundedTelescope___at___00__private_Lean_Meta_Match_MatcherApp_Transform_0__Lean_Meta_MatcherApp_updateAlts_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_lambdaBoundedTelescope___at___00__private_Lean_Meta_Match_MatcherApp_Transform_0__Lean_Meta_MatcherApp_updateAlts_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Match_MatcherApp_Transform_0__Lean_Meta_MatcherApp_updateAlts___lam__0(lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Match_MatcherApp_Transform_0__Lean_Meta_MatcherApp_updateAlts___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_throwError___at___00__private_Lean_Meta_Match_MatcherApp_Transform_0__Lean_Meta_MatcherApp_updateAlts_spec__0_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_throwError___at___00__private_Lean_Meta_Match_MatcherApp_Transform_0__Lean_Meta_MatcherApp_updateAlts_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00__private_Lean_Meta_Match_MatcherApp_Transform_0__Lean_Meta_MatcherApp_updateAlts_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l___private_Lean_Meta_Match_MatcherApp_Transform_0__Lean_Meta_MatcherApp_updateAlts___lam__1(uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Match_MatcherApp_Transform_0__Lean_Meta_MatcherApp_updateAlts___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Meta_Match_MatcherApp_Transform_0__Lean_Meta_MatcherApp_updateAlts___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 90, .m_capacity = 90, .m_length = 89, .m_data = "failed to add argument to matcher application, argument type was not refined by `casesOn`"};
static const lean_object* l___private_Lean_Meta_Match_MatcherApp_Transform_0__Lean_Meta_MatcherApp_updateAlts___closed__0 = (const lean_object*)&l___private_Lean_Meta_Match_MatcherApp_Transform_0__Lean_Meta_MatcherApp_updateAlts___closed__0_value;
static lean_once_cell_t l___private_Lean_Meta_Match_MatcherApp_Transform_0__Lean_Meta_MatcherApp_updateAlts___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Match_MatcherApp_Transform_0__Lean_Meta_MatcherApp_updateAlts___closed__1;
LEAN_EXPORT lean_object* l___private_Lean_Meta_Match_MatcherApp_Transform_0__Lean_Meta_MatcherApp_updateAlts(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Match_MatcherApp_Transform_0__Lean_Meta_MatcherApp_updateAlts___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00__private_Lean_Meta_Match_MatcherApp_Transform_0__Lean_Meta_MatcherApp_updateAlts_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00__private_Lean_Meta_Match_MatcherApp_Transform_0__Lean_Meta_MatcherApp_updateAlts_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_lambdaTelescope___at___00Lean_Meta_MatcherApp_addArg_spec__1___redArg(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_lambdaTelescope___at___00Lean_Meta_MatcherApp_addArg_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_lambdaTelescope___at___00Lean_Meta_MatcherApp_addArg_spec__1(lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l_Lean_Meta_MatcherApp_addArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_MatcherApp_addArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_MatcherApp_addArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_MatcherApp_addArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_MatcherApp_addArg_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_MatcherApp_addArg_x3f___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_forallBoundedTelescope___at___00Lean_Meta_MatcherApp_refineThrough_spec__1___redArg(lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_forallBoundedTelescope___at___00Lean_Meta_MatcherApp_refineThrough_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_forallBoundedTelescope___at___00Lean_Meta_MatcherApp_refineThrough_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_forallBoundedTelescope___at___00Lean_Meta_MatcherApp_refineThrough_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_forallTelescope___at___00Lean_Meta_MatcherApp_refineThrough_spec__4___redArg(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_forallTelescope___at___00Lean_Meta_MatcherApp_refineThrough_spec__4___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_forallTelescope___at___00Lean_Meta_MatcherApp_refineThrough_spec__4(lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_forallTelescope___at___00Lean_Meta_MatcherApp_refineThrough_spec__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_MatcherApp_refineThrough_spec__2(size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_MatcherApp_refineThrough_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Array_zipWithMAux___at___00Lean_Meta_MatcherApp_refineThrough_spec__3___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 91, .m_capacity = 91, .m_length = 90, .m_data = "failed to transfer argument through matcher application, alt type must be telescope with #"};
static const lean_object* l_Array_zipWithMAux___at___00Lean_Meta_MatcherApp_refineThrough_spec__3___lam__0___closed__0 = (const lean_object*)&l_Array_zipWithMAux___at___00Lean_Meta_MatcherApp_refineThrough_spec__3___lam__0___closed__0_value;
static lean_once_cell_t l_Array_zipWithMAux___at___00Lean_Meta_MatcherApp_refineThrough_spec__3___lam__0___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Array_zipWithMAux___at___00Lean_Meta_MatcherApp_refineThrough_spec__3___lam__0___closed__1;
LEAN_EXPORT lean_object* l_Array_zipWithMAux___at___00Lean_Meta_MatcherApp_refineThrough_spec__3___lam__0(uint8_t, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_zipWithMAux___at___00Lean_Meta_MatcherApp_refineThrough_spec__3___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_zipWithMAux___at___00Lean_Meta_MatcherApp_refineThrough_spec__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_zipWithMAux___at___00Lean_Meta_MatcherApp_refineThrough_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_array_object l_Lean_Meta_MatcherApp_refineThrough___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_Meta_MatcherApp_refineThrough___lam__0___closed__0 = (const lean_object*)&l_Lean_Meta_MatcherApp_refineThrough___lam__0___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_Meta_MatcherApp_refineThrough___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_MatcherApp_refineThrough___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Nat_Control_0__Nat_foldRevM_loop___at___00Lean_Meta_MatcherApp_refineThrough_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Nat_Control_0__Nat_foldRevM_loop___at___00Lean_Meta_MatcherApp_refineThrough_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Meta_MatcherApp_refineThrough___lam__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 101, .m_capacity = 101, .m_length = 100, .m_data = "failed to transfer argument through matcher application, type error when constructing the new motive"};
static const lean_object* l_Lean_Meta_MatcherApp_refineThrough___lam__1___closed__0 = (const lean_object*)&l_Lean_Meta_MatcherApp_refineThrough___lam__1___closed__0_value;
static lean_once_cell_t l_Lean_Meta_MatcherApp_refineThrough___lam__1___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_MatcherApp_refineThrough___lam__1___closed__1;
static const lean_string_object l_Lean_Meta_MatcherApp_refineThrough___lam__1___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 97, .m_capacity = 97, .m_length = 96, .m_data = "failed to transfer argument through matcher application, motive must be lambda expression with #"};
static const lean_object* l_Lean_Meta_MatcherApp_refineThrough___lam__1___closed__2 = (const lean_object*)&l_Lean_Meta_MatcherApp_refineThrough___lam__1___closed__2_value;
static lean_once_cell_t l_Lean_Meta_MatcherApp_refineThrough___lam__1___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_MatcherApp_refineThrough___lam__1___closed__3;
LEAN_EXPORT lean_object* l_Lean_Meta_MatcherApp_refineThrough___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_MatcherApp_refineThrough___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_MatcherApp_refineThrough(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_MatcherApp_refineThrough___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Nat_Control_0__Nat_foldRevM_loop___at___00Lean_Meta_MatcherApp_refineThrough_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Nat_Control_0__Nat_foldRevM_loop___at___00Lean_Meta_MatcherApp_refineThrough_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_MatcherApp_refineThrough_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_MatcherApp_refineThrough_x3f___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLCtx_x27___at___00__private_Lean_Meta_Match_MatcherApp_Transform_0__Lean_Meta_MatcherApp_withUserNamesImpl_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLCtx_x27___at___00__private_Lean_Meta_Match_MatcherApp_Transform_0__Lean_Meta_MatcherApp_withUserNamesImpl_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLCtx_x27___at___00__private_Lean_Meta_Match_MatcherApp_Transform_0__Lean_Meta_MatcherApp_withUserNamesImpl_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLCtx_x27___at___00__private_Lean_Meta_Match_MatcherApp_Transform_0__Lean_Meta_MatcherApp_withUserNamesImpl_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Meta_Match_MatcherApp_Transform_0__Lean_Meta_MatcherApp_withUserNamesImpl_spec__1(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Meta_Match_MatcherApp_Transform_0__Lean_Meta_MatcherApp_withUserNamesImpl_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Match_MatcherApp_Transform_0__Lean_Meta_MatcherApp_withUserNamesImpl___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Match_MatcherApp_Transform_0__Lean_Meta_MatcherApp_withUserNamesImpl___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Match_MatcherApp_Transform_0__Lean_Meta_MatcherApp_withUserNamesImpl(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Match_MatcherApp_Transform_0__Lean_Meta_MatcherApp_withUserNamesImpl___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_MatcherApp_withUserNames___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_MatcherApp_withUserNames___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_MatcherApp_withUserNames___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_MatcherApp_withUserNames(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Match_MatcherApp_Transform_0__Lean_Meta_MatcherApp_forallAltTelescope_x27___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Match_MatcherApp_Transform_0__Lean_Meta_MatcherApp_forallAltTelescope_x27___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Match_MatcherApp_Transform_0__Lean_Meta_MatcherApp_forallAltTelescope_x27___redArg___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l_Lean_Meta_MatcherApp_transform___redArg___lam__4(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_MatcherApp_transform___redArg___lam__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_MatcherApp_transform___redArg___lam__5(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_MatcherApp_transform___redArg___lam__6(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_MatcherApp_transform___redArg___lam__7(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_MatcherApp_transform___redArg___lam__8(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l_Lean_Meta_MatcherApp_transform___redArg___lam__33(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l_Lean_Meta_MatcherApp_transform___redArg___lam__53(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_MatcherApp_transform___redArg___lam__53___boxed(lean_object**);
LEAN_EXPORT lean_object* l_Lean_Meta_MatcherApp_transform___redArg___lam__51(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_MatcherApp_transform___redArg___lam__51___boxed(lean_object**);
LEAN_EXPORT lean_object* l_Lean_Meta_MatcherApp_transform___redArg___lam__52(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l_Lean_Meta_MatcherApp_inferMatchType___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_MatcherApp_inferMatchType___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_MatcherApp_inferMatchType___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l_Lean_logAt___at___00Lean_log___at___00Lean_logInfo___at___00Lean_Meta_MatcherApp_inferMatchType_spec__0_spec__0_spec__1(lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_logAt___at___00Lean_log___at___00Lean_logInfo___at___00Lean_Meta_MatcherApp_inferMatchType_spec__0_spec__0_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_log___at___00Lean_logInfo___at___00Lean_Meta_MatcherApp_inferMatchType_spec__0_spec__0(lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_log___at___00Lean_logInfo___at___00Lean_Meta_MatcherApp_inferMatchType_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_logInfo___at___00Lean_Meta_MatcherApp_inferMatchType_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_logInfo___at___00Lean_Meta_MatcherApp_inferMatchType_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Meta_MatcherApp_inferMatchType___lam__2___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 36, .m_capacity = 36, .m_length = 35, .m_data = "Cannot close goal after splitting: "};
static const lean_object* l_Lean_Meta_MatcherApp_inferMatchType___lam__2___closed__0 = (const lean_object*)&l_Lean_Meta_MatcherApp_inferMatchType___lam__2___closed__0_value;
static lean_once_cell_t l_Lean_Meta_MatcherApp_inferMatchType___lam__2___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_MatcherApp_inferMatchType___lam__2___closed__1;
LEAN_EXPORT lean_object* l_Lean_Meta_MatcherApp_inferMatchType___lam__2(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_MatcherApp_inferMatchType___lam__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Lean_Expr_0__Lean_Expr_hasAnyFVar_visit___at___00Lean_Meta_MatcherApp_inferMatchType_spec__1(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Expr_0__Lean_Expr_hasAnyFVar_visit___at___00Lean_Meta_MatcherApp_inferMatchType_spec__1___boxed(lean_object*, lean_object*);
static const lean_string_object l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_MatcherApp_inferMatchType_spec__2___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "Type "};
static const lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_MatcherApp_inferMatchType_spec__2___redArg___closed__0 = (const lean_object*)&l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_MatcherApp_inferMatchType_spec__2___redArg___closed__0_value;
static lean_once_cell_t l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_MatcherApp_inferMatchType_spec__2___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_MatcherApp_inferMatchType_spec__2___redArg___closed__1;
static const lean_string_object l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_MatcherApp_inferMatchType_spec__2___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 17, .m_capacity = 17, .m_length = 16, .m_data = " of alternative "};
static const lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_MatcherApp_inferMatchType_spec__2___redArg___closed__2 = (const lean_object*)&l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_MatcherApp_inferMatchType_spec__2___redArg___closed__2_value;
static lean_once_cell_t l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_MatcherApp_inferMatchType_spec__2___redArg___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_MatcherApp_inferMatchType_spec__2___redArg___closed__3;
static const lean_string_object l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_MatcherApp_inferMatchType_spec__2___redArg___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 19, .m_capacity = 19, .m_length = 18, .m_data = " still depends on "};
static const lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_MatcherApp_inferMatchType_spec__2___redArg___closed__4 = (const lean_object*)&l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_MatcherApp_inferMatchType_spec__2___redArg___closed__4_value;
static lean_once_cell_t l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_MatcherApp_inferMatchType_spec__2___redArg___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_MatcherApp_inferMatchType_spec__2___redArg___closed__5;
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_MatcherApp_inferMatchType_spec__2___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_MatcherApp_inferMatchType_spec__2___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_Meta_MatcherApp_inferMatchType_spec__3___redArg___lam__0(lean_object*, lean_object*, uint8_t, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_Meta_MatcherApp_inferMatchType_spec__3___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_Meta_MatcherApp_inferMatchType_spec__3___redArg(lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_Meta_MatcherApp_inferMatchType_spec__3___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_Meta_MatcherApp_inferMatchType___lam__3___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_MatcherApp_inferMatchType___lam__3___closed__0;
static lean_once_cell_t l_Lean_Meta_MatcherApp_inferMatchType___lam__3___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_MatcherApp_inferMatchType___lam__3___closed__1;
LEAN_EXPORT lean_object* l_Lean_Meta_MatcherApp_inferMatchType___lam__3(lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_MatcherApp_inferMatchType___lam__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Match_MatcherApp_Transform_0__Lean_Meta_MatcherApp_forallAltTelescope_x27___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__13___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Match_MatcherApp_Transform_0__Lean_Meta_MatcherApp_forallAltTelescope_x27___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__13___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Match_MatcherApp_Transform_0__Lean_Meta_MatcherApp_forallAltTelescope_x27___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__13___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Match_MatcherApp_Transform_0__Lean_Meta_MatcherApp_forallAltTelescope_x27___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__13___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__14___redArg___lam__4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__14___redArg___lam__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__14___redArg___lam__5(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__14___redArg___lam__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__14___redArg___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__14___redArg___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__14___redArg___lam__2(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__14___redArg___lam__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_panic___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__11___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_panic___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__11___closed__0;
static const lean_closure_object l_panic___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__11___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Core_instMonadCoreM___lam__0___boxed, .m_arity = 5, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_panic___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__11___closed__1 = (const lean_object*)&l_panic___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__11___closed__1_value;
static const lean_closure_object l_panic___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__11___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Core_instMonadCoreM___lam__1___boxed, .m_arity = 7, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_panic___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__11___closed__2 = (const lean_object*)&l_panic___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__11___closed__2_value;
static const lean_closure_object l_panic___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__11___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Meta_instMonadMetaM___lam__0___boxed, .m_arity = 7, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_panic___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__11___closed__3 = (const lean_object*)&l_panic___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__11___closed__3_value;
static const lean_closure_object l_panic___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__11___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Meta_instMonadMetaM___lam__1___boxed, .m_arity = 9, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_panic___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__11___closed__4 = (const lean_object*)&l_panic___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__11___closed__4_value;
LEAN_EXPORT lean_object* l_panic___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__11(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_panic___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__11___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__14___redArg___lam__3(lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__14___redArg___lam__3___boxed(lean_object**);
LEAN_EXPORT lean_object* l_panic___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__12(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_panic___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__12___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__14___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__14___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__14___redArg(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__14___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__7(uint8_t, uint8_t, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__7___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4___lam__3(lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4___lam__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__8(lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__8___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__10___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__10___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__5___redArg(size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__5___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__10___redArg___lam__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__10___redArg___lam__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__10___redArg___lam__5(lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__10___redArg___lam__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_MatcherApp_withUserNames___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__9___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_MatcherApp_withUserNames___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__9___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__10___redArg___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__10___redArg___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__10___redArg___lam__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__10___redArg___lam__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__10___redArg___lam__4(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__10___redArg___lam__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__10___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__10___redArg___lam__3___boxed, .m_arity = 7, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__10___redArg___closed__0 = (const lean_object*)&l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__10___redArg___closed__0_value;
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__10___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__10___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__6(lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__6___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_getMatcherInfo_x3f___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__15___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_getMatcherInfo_x3f___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__15___redArg___boxed(lean_object*, lean_object*, lean_object*);
static const lean_ctor_object l_Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4___boxed__const__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*0 + sizeof(size_t)*1, .m_other = 0, .m_tag = 0}, .m_objs = {(lean_object*)(size_t)(0ULL)}};
LEAN_EXPORT const lean_object* l_Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4___boxed__const__1 = (const lean_object*)&l_Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4___boxed__const__1_value;
LEAN_EXPORT lean_object* l_Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4(lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Lean_Meta_MatcherApp_inferMatchType___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Meta_MatcherApp_inferMatchType___lam__0___boxed, .m_arity = 6, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Meta_MatcherApp_inferMatchType___closed__0 = (const lean_object*)&l_Lean_Meta_MatcherApp_inferMatchType___closed__0_value;
static const lean_closure_object l_Lean_Meta_MatcherApp_inferMatchType___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Meta_MatcherApp_inferMatchType___lam__1___boxed, .m_arity = 6, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Meta_MatcherApp_inferMatchType___closed__1 = (const lean_object*)&l_Lean_Meta_MatcherApp_inferMatchType___closed__1_value;
static const lean_closure_object l_Lean_Meta_MatcherApp_inferMatchType___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*1, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Meta_MatcherApp_inferMatchType___lam__2___boxed, .m_arity = 10, .m_num_fixed = 1, .m_objs = {((lean_object*)(((size_t)(1) << 1) | 1))} };
static const lean_object* l_Lean_Meta_MatcherApp_inferMatchType___closed__2 = (const lean_object*)&l_Lean_Meta_MatcherApp_inferMatchType___closed__2_value;
LEAN_EXPORT lean_object* l_Lean_Meta_MatcherApp_inferMatchType(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_MatcherApp_inferMatchType___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_MatcherApp_inferMatchType_spec__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_MatcherApp_inferMatchType_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_Meta_MatcherApp_inferMatchType_spec__3(lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_Meta_MatcherApp_inferMatchType_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_MatcherApp_withUserNames___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__9(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_MatcherApp_withUserNames___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__9___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Match_MatcherApp_Transform_0__Lean_Meta_MatcherApp_forallAltTelescope_x27___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__13(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Match_MatcherApp_Transform_0__Lean_Meta_MatcherApp_forallAltTelescope_x27___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__13___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_getMatcherInfo_x3f___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__15(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_getMatcherInfo_x3f___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__15___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__5(size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__10(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__10___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__14(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__14___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_lambdaBoundedTelescope___at___00__private_Lean_Meta_Match_MatcherApp_Transform_0__Lean_Meta_MatcherApp_updateAlts_spec__1___redArg___lam__0(lean_object* v_k_1_, lean_object* v_b_2_, lean_object* v_c_3_, lean_object* v___y_4_, lean_object* v___y_5_, lean_object* v___y_6_, lean_object* v___y_7_){
_start:
{
lean_object* v___x_9_; 
lean_inc(v___y_7_);
lean_inc_ref(v___y_6_);
lean_inc(v___y_5_);
lean_inc_ref(v___y_4_);
v___x_9_ = lean_apply_7(v_k_1_, v_b_2_, v_c_3_, v___y_4_, v___y_5_, v___y_6_, v___y_7_, lean_box(0));
return v___x_9_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_lambdaBoundedTelescope___at___00__private_Lean_Meta_Match_MatcherApp_Transform_0__Lean_Meta_MatcherApp_updateAlts_spec__1___redArg___lam__0___boxed(lean_object* v_k_10_, lean_object* v_b_11_, lean_object* v_c_12_, lean_object* v___y_13_, lean_object* v___y_14_, lean_object* v___y_15_, lean_object* v___y_16_, lean_object* v___y_17_){
_start:
{
lean_object* v_res_18_; 
v_res_18_ = l_Lean_Meta_lambdaBoundedTelescope___at___00__private_Lean_Meta_Match_MatcherApp_Transform_0__Lean_Meta_MatcherApp_updateAlts_spec__1___redArg___lam__0(v_k_10_, v_b_11_, v_c_12_, v___y_13_, v___y_14_, v___y_15_, v___y_16_);
lean_dec(v___y_16_);
lean_dec_ref(v___y_15_);
lean_dec(v___y_14_);
lean_dec_ref(v___y_13_);
return v_res_18_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_lambdaBoundedTelescope___at___00__private_Lean_Meta_Match_MatcherApp_Transform_0__Lean_Meta_MatcherApp_updateAlts_spec__1___redArg(lean_object* v_e_19_, lean_object* v_maxFVars_20_, lean_object* v_k_21_, uint8_t v_cleanupAnnotations_22_, lean_object* v___y_23_, lean_object* v___y_24_, lean_object* v___y_25_, lean_object* v___y_26_){
_start:
{
lean_object* v___f_28_; uint8_t v___x_29_; uint8_t v___x_30_; lean_object* v___x_31_; lean_object* v___x_32_; 
v___f_28_ = lean_alloc_closure((void*)(l_Lean_Meta_lambdaBoundedTelescope___at___00__private_Lean_Meta_Match_MatcherApp_Transform_0__Lean_Meta_MatcherApp_updateAlts_spec__1___redArg___lam__0___boxed), 8, 1);
lean_closure_set(v___f_28_, 0, v_k_21_);
v___x_29_ = 1;
v___x_30_ = 0;
v___x_31_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_31_, 0, v_maxFVars_20_);
v___x_32_ = l___private_Lean_Meta_Basic_0__Lean_Meta_lambdaTelescopeImp(lean_box(0), v_e_19_, v___x_29_, v___x_30_, v___x_29_, v___x_30_, v___x_31_, v___f_28_, v_cleanupAnnotations_22_, v___y_23_, v___y_24_, v___y_25_, v___y_26_);
lean_dec_ref_known(v___x_31_, 1);
if (lean_obj_tag(v___x_32_) == 0)
{
lean_object* v_a_33_; lean_object* v___x_35_; uint8_t v_isShared_36_; uint8_t v_isSharedCheck_40_; 
v_a_33_ = lean_ctor_get(v___x_32_, 0);
v_isSharedCheck_40_ = !lean_is_exclusive(v___x_32_);
if (v_isSharedCheck_40_ == 0)
{
v___x_35_ = v___x_32_;
v_isShared_36_ = v_isSharedCheck_40_;
goto v_resetjp_34_;
}
else
{
lean_inc(v_a_33_);
lean_dec(v___x_32_);
v___x_35_ = lean_box(0);
v_isShared_36_ = v_isSharedCheck_40_;
goto v_resetjp_34_;
}
v_resetjp_34_:
{
lean_object* v___x_38_; 
if (v_isShared_36_ == 0)
{
v___x_38_ = v___x_35_;
goto v_reusejp_37_;
}
else
{
lean_object* v_reuseFailAlloc_39_; 
v_reuseFailAlloc_39_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_39_, 0, v_a_33_);
v___x_38_ = v_reuseFailAlloc_39_;
goto v_reusejp_37_;
}
v_reusejp_37_:
{
return v___x_38_;
}
}
}
else
{
lean_object* v_a_41_; lean_object* v___x_43_; uint8_t v_isShared_44_; uint8_t v_isSharedCheck_48_; 
v_a_41_ = lean_ctor_get(v___x_32_, 0);
v_isSharedCheck_48_ = !lean_is_exclusive(v___x_32_);
if (v_isSharedCheck_48_ == 0)
{
v___x_43_ = v___x_32_;
v_isShared_44_ = v_isSharedCheck_48_;
goto v_resetjp_42_;
}
else
{
lean_inc(v_a_41_);
lean_dec(v___x_32_);
v___x_43_ = lean_box(0);
v_isShared_44_ = v_isSharedCheck_48_;
goto v_resetjp_42_;
}
v_resetjp_42_:
{
lean_object* v___x_46_; 
if (v_isShared_44_ == 0)
{
v___x_46_ = v___x_43_;
goto v_reusejp_45_;
}
else
{
lean_object* v_reuseFailAlloc_47_; 
v_reuseFailAlloc_47_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_47_, 0, v_a_41_);
v___x_46_ = v_reuseFailAlloc_47_;
goto v_reusejp_45_;
}
v_reusejp_45_:
{
return v___x_46_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_lambdaBoundedTelescope___at___00__private_Lean_Meta_Match_MatcherApp_Transform_0__Lean_Meta_MatcherApp_updateAlts_spec__1___redArg___boxed(lean_object* v_e_49_, lean_object* v_maxFVars_50_, lean_object* v_k_51_, lean_object* v_cleanupAnnotations_52_, lean_object* v___y_53_, lean_object* v___y_54_, lean_object* v___y_55_, lean_object* v___y_56_, lean_object* v___y_57_){
_start:
{
uint8_t v_cleanupAnnotations_boxed_58_; lean_object* v_res_59_; 
v_cleanupAnnotations_boxed_58_ = lean_unbox(v_cleanupAnnotations_52_);
v_res_59_ = l_Lean_Meta_lambdaBoundedTelescope___at___00__private_Lean_Meta_Match_MatcherApp_Transform_0__Lean_Meta_MatcherApp_updateAlts_spec__1___redArg(v_e_49_, v_maxFVars_50_, v_k_51_, v_cleanupAnnotations_boxed_58_, v___y_53_, v___y_54_, v___y_55_, v___y_56_);
lean_dec(v___y_56_);
lean_dec_ref(v___y_55_);
lean_dec(v___y_54_);
lean_dec_ref(v___y_53_);
return v_res_59_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_lambdaBoundedTelescope___at___00__private_Lean_Meta_Match_MatcherApp_Transform_0__Lean_Meta_MatcherApp_updateAlts_spec__1(lean_object* v_00_u03b1_60_, lean_object* v_e_61_, lean_object* v_maxFVars_62_, lean_object* v_k_63_, uint8_t v_cleanupAnnotations_64_, lean_object* v___y_65_, lean_object* v___y_66_, lean_object* v___y_67_, lean_object* v___y_68_){
_start:
{
lean_object* v___x_70_; 
v___x_70_ = l_Lean_Meta_lambdaBoundedTelescope___at___00__private_Lean_Meta_Match_MatcherApp_Transform_0__Lean_Meta_MatcherApp_updateAlts_spec__1___redArg(v_e_61_, v_maxFVars_62_, v_k_63_, v_cleanupAnnotations_64_, v___y_65_, v___y_66_, v___y_67_, v___y_68_);
return v___x_70_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_lambdaBoundedTelescope___at___00__private_Lean_Meta_Match_MatcherApp_Transform_0__Lean_Meta_MatcherApp_updateAlts_spec__1___boxed(lean_object* v_00_u03b1_71_, lean_object* v_e_72_, lean_object* v_maxFVars_73_, lean_object* v_k_74_, lean_object* v_cleanupAnnotations_75_, lean_object* v___y_76_, lean_object* v___y_77_, lean_object* v___y_78_, lean_object* v___y_79_, lean_object* v___y_80_){
_start:
{
uint8_t v_cleanupAnnotations_boxed_81_; lean_object* v_res_82_; 
v_cleanupAnnotations_boxed_81_ = lean_unbox(v_cleanupAnnotations_75_);
v_res_82_ = l_Lean_Meta_lambdaBoundedTelescope___at___00__private_Lean_Meta_Match_MatcherApp_Transform_0__Lean_Meta_MatcherApp_updateAlts_spec__1(v_00_u03b1_71_, v_e_72_, v_maxFVars_73_, v_k_74_, v_cleanupAnnotations_boxed_81_, v___y_76_, v___y_77_, v___y_78_, v___y_79_);
lean_dec(v___y_79_);
lean_dec_ref(v___y_78_);
lean_dec(v___y_77_);
lean_dec_ref(v___y_76_);
return v_res_82_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Match_MatcherApp_Transform_0__Lean_Meta_MatcherApp_updateAlts___lam__0(lean_object* v_xs_83_, lean_object* v_alt_84_, uint8_t v___x_85_, uint8_t v_refined_86_, lean_object* v_unrefinedArgType_87_, lean_object* v_binderType_88_, lean_object* v_x_89_, lean_object* v___y_90_, lean_object* v___y_91_, lean_object* v___y_92_, lean_object* v___y_93_){
_start:
{
uint8_t v_refined_96_; 
if (v_refined_86_ == 0)
{
lean_object* v___x_119_; 
v___x_119_ = l_Lean_Meta_isExprDefEq(v_unrefinedArgType_87_, v_binderType_88_, v___y_90_, v___y_91_, v___y_92_, v___y_93_);
if (lean_obj_tag(v___x_119_) == 0)
{
lean_object* v_a_120_; uint8_t v___x_121_; 
v_a_120_ = lean_ctor_get(v___x_119_, 0);
lean_inc(v_a_120_);
lean_dec_ref_known(v___x_119_, 1);
v___x_121_ = lean_unbox(v_a_120_);
lean_dec(v_a_120_);
if (v___x_121_ == 0)
{
v_refined_96_ = v___x_85_;
goto v___jp_95_;
}
else
{
v_refined_96_ = v_refined_86_;
goto v___jp_95_;
}
}
else
{
lean_object* v_a_122_; lean_object* v___x_124_; uint8_t v_isShared_125_; uint8_t v_isSharedCheck_129_; 
lean_dec_ref(v_x_89_);
lean_dec_ref(v_alt_84_);
lean_dec_ref(v_xs_83_);
v_a_122_ = lean_ctor_get(v___x_119_, 0);
v_isSharedCheck_129_ = !lean_is_exclusive(v___x_119_);
if (v_isSharedCheck_129_ == 0)
{
v___x_124_ = v___x_119_;
v_isShared_125_ = v_isSharedCheck_129_;
goto v_resetjp_123_;
}
else
{
lean_inc(v_a_122_);
lean_dec(v___x_119_);
v___x_124_ = lean_box(0);
v_isShared_125_ = v_isSharedCheck_129_;
goto v_resetjp_123_;
}
v_resetjp_123_:
{
lean_object* v___x_127_; 
if (v_isShared_125_ == 0)
{
v___x_127_ = v___x_124_;
goto v_reusejp_126_;
}
else
{
lean_object* v_reuseFailAlloc_128_; 
v_reuseFailAlloc_128_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_128_, 0, v_a_122_);
v___x_127_ = v_reuseFailAlloc_128_;
goto v_reusejp_126_;
}
v_reusejp_126_:
{
return v___x_127_;
}
}
}
}
else
{
lean_dec_ref(v_binderType_88_);
lean_dec_ref(v_unrefinedArgType_87_);
v_refined_96_ = v_refined_86_;
goto v___jp_95_;
}
v___jp_95_:
{
lean_object* v___x_97_; uint8_t v___x_98_; uint8_t v___x_99_; lean_object* v___x_100_; 
v___x_97_ = lean_array_push(v_xs_83_, v_x_89_);
v___x_98_ = 0;
v___x_99_ = 1;
v___x_100_ = l_Lean_Meta_mkLambdaFVars(v___x_97_, v_alt_84_, v___x_98_, v___x_85_, v___x_98_, v___x_85_, v___x_99_, v___y_90_, v___y_91_, v___y_92_, v___y_93_);
lean_dec_ref(v___x_97_);
if (lean_obj_tag(v___x_100_) == 0)
{
lean_object* v_a_101_; lean_object* v___x_103_; uint8_t v_isShared_104_; uint8_t v_isSharedCheck_110_; 
v_a_101_ = lean_ctor_get(v___x_100_, 0);
v_isSharedCheck_110_ = !lean_is_exclusive(v___x_100_);
if (v_isSharedCheck_110_ == 0)
{
v___x_103_ = v___x_100_;
v_isShared_104_ = v_isSharedCheck_110_;
goto v_resetjp_102_;
}
else
{
lean_inc(v_a_101_);
lean_dec(v___x_100_);
v___x_103_ = lean_box(0);
v_isShared_104_ = v_isSharedCheck_110_;
goto v_resetjp_102_;
}
v_resetjp_102_:
{
lean_object* v___x_105_; lean_object* v___x_106_; lean_object* v___x_108_; 
v___x_105_ = lean_box(v_refined_96_);
v___x_106_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_106_, 0, v_a_101_);
lean_ctor_set(v___x_106_, 1, v___x_105_);
if (v_isShared_104_ == 0)
{
lean_ctor_set(v___x_103_, 0, v___x_106_);
v___x_108_ = v___x_103_;
goto v_reusejp_107_;
}
else
{
lean_object* v_reuseFailAlloc_109_; 
v_reuseFailAlloc_109_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_109_, 0, v___x_106_);
v___x_108_ = v_reuseFailAlloc_109_;
goto v_reusejp_107_;
}
v_reusejp_107_:
{
return v___x_108_;
}
}
}
else
{
lean_object* v_a_111_; lean_object* v___x_113_; uint8_t v_isShared_114_; uint8_t v_isSharedCheck_118_; 
v_a_111_ = lean_ctor_get(v___x_100_, 0);
v_isSharedCheck_118_ = !lean_is_exclusive(v___x_100_);
if (v_isSharedCheck_118_ == 0)
{
v___x_113_ = v___x_100_;
v_isShared_114_ = v_isSharedCheck_118_;
goto v_resetjp_112_;
}
else
{
lean_inc(v_a_111_);
lean_dec(v___x_100_);
v___x_113_ = lean_box(0);
v_isShared_114_ = v_isSharedCheck_118_;
goto v_resetjp_112_;
}
v_resetjp_112_:
{
lean_object* v___x_116_; 
if (v_isShared_114_ == 0)
{
v___x_116_ = v___x_113_;
goto v_reusejp_115_;
}
else
{
lean_object* v_reuseFailAlloc_117_; 
v_reuseFailAlloc_117_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_117_, 0, v_a_111_);
v___x_116_ = v_reuseFailAlloc_117_;
goto v_reusejp_115_;
}
v_reusejp_115_:
{
return v___x_116_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Match_MatcherApp_Transform_0__Lean_Meta_MatcherApp_updateAlts___lam__0___boxed(lean_object* v_xs_130_, lean_object* v_alt_131_, lean_object* v___x_132_, lean_object* v_refined_133_, lean_object* v_unrefinedArgType_134_, lean_object* v_binderType_135_, lean_object* v_x_136_, lean_object* v___y_137_, lean_object* v___y_138_, lean_object* v___y_139_, lean_object* v___y_140_, lean_object* v___y_141_){
_start:
{
uint8_t v___x_3924__boxed_142_; uint8_t v_refined_boxed_143_; lean_object* v_res_144_; 
v___x_3924__boxed_142_ = lean_unbox(v___x_132_);
v_refined_boxed_143_ = lean_unbox(v_refined_133_);
v_res_144_ = l___private_Lean_Meta_Match_MatcherApp_Transform_0__Lean_Meta_MatcherApp_updateAlts___lam__0(v_xs_130_, v_alt_131_, v___x_3924__boxed_142_, v_refined_boxed_143_, v_unrefinedArgType_134_, v_binderType_135_, v_x_136_, v___y_137_, v___y_138_, v___y_139_, v___y_140_);
lean_dec(v___y_140_);
lean_dec_ref(v___y_139_);
lean_dec(v___y_138_);
lean_dec_ref(v___y_137_);
return v_res_144_;
}
}
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_throwError___at___00__private_Lean_Meta_Match_MatcherApp_Transform_0__Lean_Meta_MatcherApp_updateAlts_spec__0_spec__0(lean_object* v_msgData_145_, lean_object* v___y_146_, lean_object* v___y_147_, lean_object* v___y_148_, lean_object* v___y_149_){
_start:
{
lean_object* v___x_151_; lean_object* v_env_152_; uint8_t v___x_153_; lean_object* v_env_154_; lean_object* v___x_155_; lean_object* v_toCold_156_; lean_object* v_mctx_157_; lean_object* v_lctx_158_; lean_object* v_options_159_; lean_object* v___x_160_; lean_object* v___x_161_; lean_object* v___x_162_; 
v___x_151_ = lean_st_ref_get(v___y_149_);
v_env_152_ = lean_ctor_get(v___x_151_, 0);
lean_inc_ref(v_env_152_);
lean_dec(v___x_151_);
v___x_153_ = 0;
v_env_154_ = l_Lean_Environment_setRecordingDeps(v_env_152_, v___x_153_);
v___x_155_ = lean_st_ref_get(v___y_147_);
v_toCold_156_ = lean_ctor_get(v___y_148_, 0);
v_mctx_157_ = lean_ctor_get(v___x_155_, 0);
lean_inc_ref(v_mctx_157_);
lean_dec(v___x_155_);
v_lctx_158_ = lean_ctor_get(v___y_146_, 2);
v_options_159_ = lean_ctor_get(v_toCold_156_, 2);
lean_inc_ref(v_options_159_);
lean_inc_ref(v_lctx_158_);
v___x_160_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_160_, 0, v_env_154_);
lean_ctor_set(v___x_160_, 1, v_mctx_157_);
lean_ctor_set(v___x_160_, 2, v_lctx_158_);
lean_ctor_set(v___x_160_, 3, v_options_159_);
v___x_161_ = lean_alloc_ctor(3, 2, 0);
lean_ctor_set(v___x_161_, 0, v___x_160_);
lean_ctor_set(v___x_161_, 1, v_msgData_145_);
v___x_162_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_162_, 0, v___x_161_);
return v___x_162_;
}
}
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_throwError___at___00__private_Lean_Meta_Match_MatcherApp_Transform_0__Lean_Meta_MatcherApp_updateAlts_spec__0_spec__0___boxed(lean_object* v_msgData_163_, lean_object* v___y_164_, lean_object* v___y_165_, lean_object* v___y_166_, lean_object* v___y_167_, lean_object* v___y_168_){
_start:
{
lean_object* v_res_169_; 
v_res_169_ = l_Lean_addMessageContextFull___at___00Lean_throwError___at___00__private_Lean_Meta_Match_MatcherApp_Transform_0__Lean_Meta_MatcherApp_updateAlts_spec__0_spec__0(v_msgData_163_, v___y_164_, v___y_165_, v___y_166_, v___y_167_);
lean_dec(v___y_167_);
lean_dec_ref(v___y_166_);
lean_dec(v___y_165_);
lean_dec_ref(v___y_164_);
return v_res_169_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00__private_Lean_Meta_Match_MatcherApp_Transform_0__Lean_Meta_MatcherApp_updateAlts_spec__0___redArg(lean_object* v_msg_170_, lean_object* v___y_171_, lean_object* v___y_172_, lean_object* v___y_173_, lean_object* v___y_174_){
_start:
{
lean_object* v_ref_176_; lean_object* v___x_177_; lean_object* v_a_178_; lean_object* v___x_180_; uint8_t v_isShared_181_; uint8_t v_isSharedCheck_186_; 
v_ref_176_ = lean_ctor_get(v___y_173_, 2);
v___x_177_ = l_Lean_addMessageContextFull___at___00Lean_throwError___at___00__private_Lean_Meta_Match_MatcherApp_Transform_0__Lean_Meta_MatcherApp_updateAlts_spec__0_spec__0(v_msg_170_, v___y_171_, v___y_172_, v___y_173_, v___y_174_);
v_a_178_ = lean_ctor_get(v___x_177_, 0);
v_isSharedCheck_186_ = !lean_is_exclusive(v___x_177_);
if (v_isSharedCheck_186_ == 0)
{
v___x_180_ = v___x_177_;
v_isShared_181_ = v_isSharedCheck_186_;
goto v_resetjp_179_;
}
else
{
lean_inc(v_a_178_);
lean_dec(v___x_177_);
v___x_180_ = lean_box(0);
v_isShared_181_ = v_isSharedCheck_186_;
goto v_resetjp_179_;
}
v_resetjp_179_:
{
lean_object* v___x_182_; lean_object* v___x_184_; 
lean_inc(v_ref_176_);
v___x_182_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_182_, 0, v_ref_176_);
lean_ctor_set(v___x_182_, 1, v_a_178_);
if (v_isShared_181_ == 0)
{
lean_ctor_set_tag(v___x_180_, 1);
lean_ctor_set(v___x_180_, 0, v___x_182_);
v___x_184_ = v___x_180_;
goto v_reusejp_183_;
}
else
{
lean_object* v_reuseFailAlloc_185_; 
v_reuseFailAlloc_185_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_185_, 0, v___x_182_);
v___x_184_ = v_reuseFailAlloc_185_;
goto v_reusejp_183_;
}
v_reusejp_183_:
{
return v___x_184_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00__private_Lean_Meta_Match_MatcherApp_Transform_0__Lean_Meta_MatcherApp_updateAlts_spec__0___redArg___boxed(lean_object* v_msg_187_, lean_object* v___y_188_, lean_object* v___y_189_, lean_object* v___y_190_, lean_object* v___y_191_, lean_object* v___y_192_){
_start:
{
lean_object* v_res_193_; 
v_res_193_ = l_Lean_throwError___at___00__private_Lean_Meta_Match_MatcherApp_Transform_0__Lean_Meta_MatcherApp_updateAlts_spec__0___redArg(v_msg_187_, v___y_188_, v___y_189_, v___y_190_, v___y_191_);
lean_dec(v___y_191_);
lean_dec_ref(v___y_190_);
lean_dec(v___y_189_);
lean_dec_ref(v___y_188_);
return v_res_193_;
}
}
static lean_object* _init_l___private_Lean_Meta_Match_MatcherApp_Transform_0__Lean_Meta_MatcherApp_updateAlts___lam__1___closed__1(void){
_start:
{
lean_object* v___x_195_; lean_object* v___x_196_; 
v___x_195_ = ((lean_object*)(l___private_Lean_Meta_Match_MatcherApp_Transform_0__Lean_Meta_MatcherApp_updateAlts___lam__1___closed__0));
v___x_196_ = l_Lean_stringToMessageData(v___x_195_);
return v___x_196_;
}
}
static lean_object* _init_l___private_Lean_Meta_Match_MatcherApp_Transform_0__Lean_Meta_MatcherApp_updateAlts___lam__1___closed__3(void){
_start:
{
lean_object* v___x_198_; lean_object* v___x_199_; 
v___x_198_ = ((lean_object*)(l___private_Lean_Meta_Match_MatcherApp_Transform_0__Lean_Meta_MatcherApp_updateAlts___lam__1___closed__2));
v___x_199_ = l_Lean_stringToMessageData(v___x_198_);
return v___x_199_;
}
}
static lean_object* _init_l___private_Lean_Meta_Match_MatcherApp_Transform_0__Lean_Meta_MatcherApp_updateAlts___lam__1___closed__5(void){
_start:
{
lean_object* v___x_201_; lean_object* v___x_202_; 
v___x_201_ = ((lean_object*)(l___private_Lean_Meta_Match_MatcherApp_Transform_0__Lean_Meta_MatcherApp_updateAlts___lam__1___closed__4));
v___x_202_ = l_Lean_stringToMessageData(v___x_201_);
return v___x_202_;
}
}
static lean_object* _init_l___private_Lean_Meta_Match_MatcherApp_Transform_0__Lean_Meta_MatcherApp_updateAlts___lam__1___closed__7(void){
_start:
{
lean_object* v___x_204_; lean_object* v___x_205_; 
v___x_204_ = ((lean_object*)(l___private_Lean_Meta_Match_MatcherApp_Transform_0__Lean_Meta_MatcherApp_updateAlts___lam__1___closed__6));
v___x_205_ = l_Lean_stringToMessageData(v___x_204_);
return v___x_205_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Match_MatcherApp_Transform_0__Lean_Meta_MatcherApp_updateAlts___lam__1(uint8_t v___x_206_, uint8_t v_refined_207_, lean_object* v_unrefinedArgType_208_, lean_object* v_binderType_209_, lean_object* v_numParams_210_, lean_object* v_xs_211_, lean_object* v_alt_212_, lean_object* v___y_213_, lean_object* v___y_214_, lean_object* v___y_215_, lean_object* v___y_216_){
_start:
{
lean_object* v___y_219_; lean_object* v___y_220_; lean_object* v___y_221_; lean_object* v___y_222_; lean_object* v_a_223_; lean_object* v___x_270_; uint8_t v___x_271_; 
v___x_270_ = lean_array_get_size(v_xs_211_);
v___x_271_ = lean_nat_dec_eq(v___x_270_, v_numParams_210_);
if (v___x_271_ == 0)
{
lean_object* v___x_272_; lean_object* v___x_273_; lean_object* v___x_274_; lean_object* v___x_275_; lean_object* v___x_276_; lean_object* v___x_277_; lean_object* v___x_278_; lean_object* v___x_279_; 
v___x_272_ = lean_obj_once(&l___private_Lean_Meta_Match_MatcherApp_Transform_0__Lean_Meta_MatcherApp_updateAlts___lam__1___closed__5, &l___private_Lean_Meta_Match_MatcherApp_Transform_0__Lean_Meta_MatcherApp_updateAlts___lam__1___closed__5_once, _init_l___private_Lean_Meta_Match_MatcherApp_Transform_0__Lean_Meta_MatcherApp_updateAlts___lam__1___closed__5);
v___x_273_ = l_Nat_reprFast(v_numParams_210_);
v___x_274_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_274_, 0, v___x_273_);
v___x_275_ = l_Lean_MessageData_ofFormat(v___x_274_);
v___x_276_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_276_, 0, v___x_272_);
lean_ctor_set(v___x_276_, 1, v___x_275_);
v___x_277_ = lean_obj_once(&l___private_Lean_Meta_Match_MatcherApp_Transform_0__Lean_Meta_MatcherApp_updateAlts___lam__1___closed__7, &l___private_Lean_Meta_Match_MatcherApp_Transform_0__Lean_Meta_MatcherApp_updateAlts___lam__1___closed__7_once, _init_l___private_Lean_Meta_Match_MatcherApp_Transform_0__Lean_Meta_MatcherApp_updateAlts___lam__1___closed__7);
v___x_278_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_278_, 0, v___x_276_);
lean_ctor_set(v___x_278_, 1, v___x_277_);
v___x_279_ = l_Lean_throwError___at___00__private_Lean_Meta_Match_MatcherApp_Transform_0__Lean_Meta_MatcherApp_updateAlts_spec__0___redArg(v___x_278_, v___y_213_, v___y_214_, v___y_215_, v___y_216_);
if (lean_obj_tag(v___x_279_) == 0)
{
lean_dec_ref_known(v___x_279_, 1);
goto v___jp_243_;
}
else
{
lean_object* v_a_280_; lean_object* v___x_282_; uint8_t v_isShared_283_; uint8_t v_isSharedCheck_287_; 
lean_dec_ref(v_alt_212_);
lean_dec_ref(v_xs_211_);
lean_dec_ref(v_binderType_209_);
lean_dec_ref(v_unrefinedArgType_208_);
v_a_280_ = lean_ctor_get(v___x_279_, 0);
v_isSharedCheck_287_ = !lean_is_exclusive(v___x_279_);
if (v_isSharedCheck_287_ == 0)
{
v___x_282_ = v___x_279_;
v_isShared_283_ = v_isSharedCheck_287_;
goto v_resetjp_281_;
}
else
{
lean_inc(v_a_280_);
lean_dec(v___x_279_);
v___x_282_ = lean_box(0);
v_isShared_283_ = v_isSharedCheck_287_;
goto v_resetjp_281_;
}
v_resetjp_281_:
{
lean_object* v___x_285_; 
if (v_isShared_283_ == 0)
{
v___x_285_ = v___x_282_;
goto v_reusejp_284_;
}
else
{
lean_object* v_reuseFailAlloc_286_; 
v_reuseFailAlloc_286_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_286_, 0, v_a_280_);
v___x_285_ = v_reuseFailAlloc_286_;
goto v_reusejp_284_;
}
v_reusejp_284_:
{
return v___x_285_;
}
}
}
}
else
{
goto v___jp_243_;
}
v___jp_218_:
{
lean_object* v___x_224_; 
v___x_224_ = l_Lean_Meta_whnfForall(v_a_223_, v___y_221_, v___y_219_, v___y_220_, v___y_222_);
if (lean_obj_tag(v___x_224_) == 0)
{
lean_object* v_a_225_; 
v_a_225_ = lean_ctor_get(v___x_224_, 0);
lean_inc(v_a_225_);
lean_dec_ref_known(v___x_224_, 1);
if (lean_obj_tag(v_a_225_) == 7)
{
lean_object* v_binderName_226_; lean_object* v_binderType_227_; uint8_t v_binderInfo_228_; lean_object* v___x_229_; lean_object* v___x_230_; lean_object* v___f_231_; lean_object* v___x_232_; 
v_binderName_226_ = lean_ctor_get(v_a_225_, 0);
lean_inc(v_binderName_226_);
v_binderType_227_ = lean_ctor_get(v_a_225_, 1);
lean_inc_ref_n(v_binderType_227_, 2);
v_binderInfo_228_ = lean_ctor_get_uint8(v_a_225_, sizeof(void*)*3 + 8);
lean_dec_ref_known(v_a_225_, 3);
v___x_229_ = lean_box(v___x_206_);
v___x_230_ = lean_box(v_refined_207_);
v___f_231_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Match_MatcherApp_Transform_0__Lean_Meta_MatcherApp_updateAlts___lam__0___boxed), 12, 6);
lean_closure_set(v___f_231_, 0, v_xs_211_);
lean_closure_set(v___f_231_, 1, v_alt_212_);
lean_closure_set(v___f_231_, 2, v___x_229_);
lean_closure_set(v___f_231_, 3, v___x_230_);
lean_closure_set(v___f_231_, 4, v_unrefinedArgType_208_);
lean_closure_set(v___f_231_, 5, v_binderType_227_);
v___x_232_ = l_Lean_Meta_withLocalDeclNoLocalInstanceUpdate___redArg(v_binderName_226_, v_binderInfo_228_, v_binderType_227_, v___f_231_, v___y_221_, v___y_219_, v___y_220_, v___y_222_);
return v___x_232_;
}
else
{
lean_object* v___x_233_; lean_object* v___x_234_; 
lean_dec(v_a_225_);
lean_dec_ref(v_alt_212_);
lean_dec_ref(v_xs_211_);
lean_dec_ref(v_unrefinedArgType_208_);
v___x_233_ = lean_obj_once(&l___private_Lean_Meta_Match_MatcherApp_Transform_0__Lean_Meta_MatcherApp_updateAlts___lam__1___closed__1, &l___private_Lean_Meta_Match_MatcherApp_Transform_0__Lean_Meta_MatcherApp_updateAlts___lam__1___closed__1_once, _init_l___private_Lean_Meta_Match_MatcherApp_Transform_0__Lean_Meta_MatcherApp_updateAlts___lam__1___closed__1);
v___x_234_ = l_Lean_throwError___at___00__private_Lean_Meta_Match_MatcherApp_Transform_0__Lean_Meta_MatcherApp_updateAlts_spec__0___redArg(v___x_233_, v___y_221_, v___y_219_, v___y_220_, v___y_222_);
return v___x_234_;
}
}
else
{
lean_object* v_a_235_; lean_object* v___x_237_; uint8_t v_isShared_238_; uint8_t v_isSharedCheck_242_; 
lean_dec_ref(v_alt_212_);
lean_dec_ref(v_xs_211_);
lean_dec_ref(v_unrefinedArgType_208_);
v_a_235_ = lean_ctor_get(v___x_224_, 0);
v_isSharedCheck_242_ = !lean_is_exclusive(v___x_224_);
if (v_isSharedCheck_242_ == 0)
{
v___x_237_ = v___x_224_;
v_isShared_238_ = v_isSharedCheck_242_;
goto v_resetjp_236_;
}
else
{
lean_inc(v_a_235_);
lean_dec(v___x_224_);
v___x_237_ = lean_box(0);
v_isShared_238_ = v_isSharedCheck_242_;
goto v_resetjp_236_;
}
v_resetjp_236_:
{
lean_object* v___x_240_; 
if (v_isShared_238_ == 0)
{
v___x_240_ = v___x_237_;
goto v_reusejp_239_;
}
else
{
lean_object* v_reuseFailAlloc_241_; 
v_reuseFailAlloc_241_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_241_, 0, v_a_235_);
v___x_240_ = v_reuseFailAlloc_241_;
goto v_reusejp_239_;
}
v_reusejp_239_:
{
return v___x_240_;
}
}
}
}
v___jp_243_:
{
lean_object* v___x_244_; 
v___x_244_ = l_Lean_Meta_instantiateForall(v_binderType_209_, v_xs_211_, v___y_213_, v___y_214_, v___y_215_, v___y_216_);
if (lean_obj_tag(v___x_244_) == 0)
{
lean_object* v_a_245_; 
v_a_245_ = lean_ctor_get(v___x_244_, 0);
lean_inc(v_a_245_);
lean_dec_ref_known(v___x_244_, 1);
v___y_219_ = v___y_214_;
v___y_220_ = v___y_215_;
v___y_221_ = v___y_213_;
v___y_222_ = v___y_216_;
v_a_223_ = v_a_245_;
goto v___jp_218_;
}
else
{
lean_object* v_a_246_; lean_object* v___x_248_; uint8_t v_isShared_249_; uint8_t v_isSharedCheck_269_; 
v_a_246_ = lean_ctor_get(v___x_244_, 0);
v_isSharedCheck_269_ = !lean_is_exclusive(v___x_244_);
if (v_isSharedCheck_269_ == 0)
{
v___x_248_ = v___x_244_;
v_isShared_249_ = v_isSharedCheck_269_;
goto v_resetjp_247_;
}
else
{
lean_inc(v_a_246_);
lean_dec(v___x_244_);
v___x_248_ = lean_box(0);
v_isShared_249_ = v_isSharedCheck_269_;
goto v_resetjp_247_;
}
v_resetjp_247_:
{
uint8_t v___x_250_; 
v___x_250_ = l_Lean_Exception_isInterrupt(v_a_246_);
if (v___x_250_ == 0)
{
uint8_t v___x_251_; 
lean_inc(v_a_246_);
v___x_251_ = l_Lean_Exception_isRuntime(v_a_246_);
if (v___x_251_ == 0)
{
lean_object* v___x_252_; lean_object* v___x_253_; 
lean_del_object(v___x_248_);
lean_dec(v_a_246_);
v___x_252_ = lean_obj_once(&l___private_Lean_Meta_Match_MatcherApp_Transform_0__Lean_Meta_MatcherApp_updateAlts___lam__1___closed__3, &l___private_Lean_Meta_Match_MatcherApp_Transform_0__Lean_Meta_MatcherApp_updateAlts___lam__1___closed__3_once, _init_l___private_Lean_Meta_Match_MatcherApp_Transform_0__Lean_Meta_MatcherApp_updateAlts___lam__1___closed__3);
v___x_253_ = l_Lean_throwError___at___00__private_Lean_Meta_Match_MatcherApp_Transform_0__Lean_Meta_MatcherApp_updateAlts_spec__0___redArg(v___x_252_, v___y_213_, v___y_214_, v___y_215_, v___y_216_);
if (lean_obj_tag(v___x_253_) == 0)
{
lean_object* v_a_254_; 
v_a_254_ = lean_ctor_get(v___x_253_, 0);
lean_inc(v_a_254_);
lean_dec_ref_known(v___x_253_, 1);
v___y_219_ = v___y_214_;
v___y_220_ = v___y_215_;
v___y_221_ = v___y_213_;
v___y_222_ = v___y_216_;
v_a_223_ = v_a_254_;
goto v___jp_218_;
}
else
{
lean_object* v_a_255_; lean_object* v___x_257_; uint8_t v_isShared_258_; uint8_t v_isSharedCheck_262_; 
lean_dec_ref(v_alt_212_);
lean_dec_ref(v_xs_211_);
lean_dec_ref(v_unrefinedArgType_208_);
v_a_255_ = lean_ctor_get(v___x_253_, 0);
v_isSharedCheck_262_ = !lean_is_exclusive(v___x_253_);
if (v_isSharedCheck_262_ == 0)
{
v___x_257_ = v___x_253_;
v_isShared_258_ = v_isSharedCheck_262_;
goto v_resetjp_256_;
}
else
{
lean_inc(v_a_255_);
lean_dec(v___x_253_);
v___x_257_ = lean_box(0);
v_isShared_258_ = v_isSharedCheck_262_;
goto v_resetjp_256_;
}
v_resetjp_256_:
{
lean_object* v___x_260_; 
if (v_isShared_258_ == 0)
{
v___x_260_ = v___x_257_;
goto v_reusejp_259_;
}
else
{
lean_object* v_reuseFailAlloc_261_; 
v_reuseFailAlloc_261_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_261_, 0, v_a_255_);
v___x_260_ = v_reuseFailAlloc_261_;
goto v_reusejp_259_;
}
v_reusejp_259_:
{
return v___x_260_;
}
}
}
}
else
{
lean_object* v___x_264_; 
lean_dec_ref(v_alt_212_);
lean_dec_ref(v_xs_211_);
lean_dec_ref(v_unrefinedArgType_208_);
if (v_isShared_249_ == 0)
{
v___x_264_ = v___x_248_;
goto v_reusejp_263_;
}
else
{
lean_object* v_reuseFailAlloc_265_; 
v_reuseFailAlloc_265_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_265_, 0, v_a_246_);
v___x_264_ = v_reuseFailAlloc_265_;
goto v_reusejp_263_;
}
v_reusejp_263_:
{
return v___x_264_;
}
}
}
else
{
lean_object* v___x_267_; 
lean_dec_ref(v_alt_212_);
lean_dec_ref(v_xs_211_);
lean_dec_ref(v_unrefinedArgType_208_);
if (v_isShared_249_ == 0)
{
v___x_267_ = v___x_248_;
goto v_reusejp_266_;
}
else
{
lean_object* v_reuseFailAlloc_268_; 
v_reuseFailAlloc_268_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_268_, 0, v_a_246_);
v___x_267_ = v_reuseFailAlloc_268_;
goto v_reusejp_266_;
}
v_reusejp_266_:
{
return v___x_267_;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Match_MatcherApp_Transform_0__Lean_Meta_MatcherApp_updateAlts___lam__1___boxed(lean_object* v___x_288_, lean_object* v_refined_289_, lean_object* v_unrefinedArgType_290_, lean_object* v_binderType_291_, lean_object* v_numParams_292_, lean_object* v_xs_293_, lean_object* v_alt_294_, lean_object* v___y_295_, lean_object* v___y_296_, lean_object* v___y_297_, lean_object* v___y_298_, lean_object* v___y_299_){
_start:
{
uint8_t v___x_4100__boxed_300_; uint8_t v_refined_boxed_301_; lean_object* v_res_302_; 
v___x_4100__boxed_300_ = lean_unbox(v___x_288_);
v_refined_boxed_301_ = lean_unbox(v_refined_289_);
v_res_302_ = l___private_Lean_Meta_Match_MatcherApp_Transform_0__Lean_Meta_MatcherApp_updateAlts___lam__1(v___x_4100__boxed_300_, v_refined_boxed_301_, v_unrefinedArgType_290_, v_binderType_291_, v_numParams_292_, v_xs_293_, v_alt_294_, v___y_295_, v___y_296_, v___y_297_, v___y_298_);
lean_dec(v___y_298_);
lean_dec_ref(v___y_297_);
lean_dec(v___y_296_);
lean_dec_ref(v___y_295_);
lean_dec(v_numParams_292_);
return v_res_302_;
}
}
static lean_object* _init_l___private_Lean_Meta_Match_MatcherApp_Transform_0__Lean_Meta_MatcherApp_updateAlts___closed__1(void){
_start:
{
lean_object* v___x_304_; lean_object* v___x_305_; 
v___x_304_ = ((lean_object*)(l___private_Lean_Meta_Match_MatcherApp_Transform_0__Lean_Meta_MatcherApp_updateAlts___closed__0));
v___x_305_ = l_Lean_stringToMessageData(v___x_304_);
return v___x_305_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Match_MatcherApp_Transform_0__Lean_Meta_MatcherApp_updateAlts(lean_object* v_unrefinedArgType_306_, lean_object* v_typeNew_307_, lean_object* v_altNumParams_308_, lean_object* v_alts_309_, uint8_t v_refined_310_, lean_object* v_i_311_, lean_object* v_a_312_, lean_object* v_a_313_, lean_object* v_a_314_, lean_object* v_a_315_){
_start:
{
lean_object* v___x_317_; uint8_t v___x_318_; 
v___x_317_ = lean_array_get_size(v_alts_309_);
v___x_318_ = lean_nat_dec_lt(v_i_311_, v___x_317_);
if (v___x_318_ == 0)
{
lean_dec(v_i_311_);
lean_dec_ref(v_typeNew_307_);
lean_dec_ref(v_unrefinedArgType_306_);
if (v_refined_310_ == 0)
{
lean_object* v___x_319_; lean_object* v___x_320_; 
lean_dec_ref(v_alts_309_);
v___x_319_ = lean_obj_once(&l___private_Lean_Meta_Match_MatcherApp_Transform_0__Lean_Meta_MatcherApp_updateAlts___closed__1, &l___private_Lean_Meta_Match_MatcherApp_Transform_0__Lean_Meta_MatcherApp_updateAlts___closed__1_once, _init_l___private_Lean_Meta_Match_MatcherApp_Transform_0__Lean_Meta_MatcherApp_updateAlts___closed__1);
v___x_320_ = l_Lean_throwError___at___00__private_Lean_Meta_Match_MatcherApp_Transform_0__Lean_Meta_MatcherApp_updateAlts_spec__0___redArg(v___x_319_, v_a_312_, v_a_313_, v_a_314_, v_a_315_);
return v___x_320_;
}
else
{
lean_object* v___x_321_; 
v___x_321_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_321_, 0, v_alts_309_);
return v___x_321_;
}
}
else
{
lean_object* v___x_322_; lean_object* v_alt_323_; lean_object* v_numParams_324_; lean_object* v___x_325_; 
v___x_322_ = lean_unsigned_to_nat(0u);
v_alt_323_ = lean_array_fget_borrowed(v_alts_309_, v_i_311_);
v_numParams_324_ = lean_array_get_borrowed(v___x_322_, v_altNumParams_308_, v_i_311_);
v___x_325_ = l_Lean_Meta_whnfD(v_typeNew_307_, v_a_312_, v_a_313_, v_a_314_, v_a_315_);
if (lean_obj_tag(v___x_325_) == 0)
{
lean_object* v_a_326_; 
v_a_326_ = lean_ctor_get(v___x_325_, 0);
lean_inc(v_a_326_);
lean_dec_ref_known(v___x_325_, 1);
if (lean_obj_tag(v_a_326_) == 7)
{
lean_object* v_binderType_327_; lean_object* v_body_328_; lean_object* v___x_329_; lean_object* v___x_330_; lean_object* v___f_331_; uint8_t v___x_332_; lean_object* v___x_333_; 
v_binderType_327_ = lean_ctor_get(v_a_326_, 1);
lean_inc_ref(v_binderType_327_);
v_body_328_ = lean_ctor_get(v_a_326_, 2);
lean_inc_ref(v_body_328_);
lean_dec_ref_known(v_a_326_, 3);
v___x_329_ = lean_box(v___x_318_);
v___x_330_ = lean_box(v_refined_310_);
lean_inc_n(v_numParams_324_, 2);
lean_inc_ref(v_unrefinedArgType_306_);
v___f_331_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Match_MatcherApp_Transform_0__Lean_Meta_MatcherApp_updateAlts___lam__1___boxed), 12, 5);
lean_closure_set(v___f_331_, 0, v___x_329_);
lean_closure_set(v___f_331_, 1, v___x_330_);
lean_closure_set(v___f_331_, 2, v_unrefinedArgType_306_);
lean_closure_set(v___f_331_, 3, v_binderType_327_);
lean_closure_set(v___f_331_, 4, v_numParams_324_);
v___x_332_ = 0;
lean_inc(v_alt_323_);
v___x_333_ = l_Lean_Meta_lambdaBoundedTelescope___at___00__private_Lean_Meta_Match_MatcherApp_Transform_0__Lean_Meta_MatcherApp_updateAlts_spec__1___redArg(v_alt_323_, v_numParams_324_, v___f_331_, v___x_332_, v_a_312_, v_a_313_, v_a_314_, v_a_315_);
if (lean_obj_tag(v___x_333_) == 0)
{
lean_object* v_a_334_; lean_object* v_fst_335_; lean_object* v_snd_336_; lean_object* v___x_337_; lean_object* v___x_338_; lean_object* v___x_339_; lean_object* v___x_340_; uint8_t v___x_341_; 
v_a_334_ = lean_ctor_get(v___x_333_, 0);
lean_inc(v_a_334_);
lean_dec_ref_known(v___x_333_, 1);
v_fst_335_ = lean_ctor_get(v_a_334_, 0);
lean_inc(v_fst_335_);
v_snd_336_ = lean_ctor_get(v_a_334_, 1);
lean_inc(v_snd_336_);
lean_dec(v_a_334_);
v___x_337_ = lean_expr_instantiate1(v_body_328_, v_fst_335_);
lean_dec_ref(v_body_328_);
v___x_338_ = lean_array_fset(v_alts_309_, v_i_311_, v_fst_335_);
v___x_339_ = lean_unsigned_to_nat(1u);
v___x_340_ = lean_nat_add(v_i_311_, v___x_339_);
lean_dec(v_i_311_);
v___x_341_ = lean_unbox(v_snd_336_);
lean_dec(v_snd_336_);
v_typeNew_307_ = v___x_337_;
v_alts_309_ = v___x_338_;
v_refined_310_ = v___x_341_;
v_i_311_ = v___x_340_;
goto _start;
}
else
{
lean_object* v_a_343_; lean_object* v___x_345_; uint8_t v_isShared_346_; uint8_t v_isSharedCheck_350_; 
lean_dec_ref(v_body_328_);
lean_dec(v_i_311_);
lean_dec_ref(v_alts_309_);
lean_dec_ref(v_unrefinedArgType_306_);
v_a_343_ = lean_ctor_get(v___x_333_, 0);
v_isSharedCheck_350_ = !lean_is_exclusive(v___x_333_);
if (v_isSharedCheck_350_ == 0)
{
v___x_345_ = v___x_333_;
v_isShared_346_ = v_isSharedCheck_350_;
goto v_resetjp_344_;
}
else
{
lean_inc(v_a_343_);
lean_dec(v___x_333_);
v___x_345_ = lean_box(0);
v_isShared_346_ = v_isSharedCheck_350_;
goto v_resetjp_344_;
}
v_resetjp_344_:
{
lean_object* v___x_348_; 
if (v_isShared_346_ == 0)
{
v___x_348_ = v___x_345_;
goto v_reusejp_347_;
}
else
{
lean_object* v_reuseFailAlloc_349_; 
v_reuseFailAlloc_349_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_349_, 0, v_a_343_);
v___x_348_ = v_reuseFailAlloc_349_;
goto v_reusejp_347_;
}
v_reusejp_347_:
{
return v___x_348_;
}
}
}
}
else
{
lean_object* v___x_351_; lean_object* v___x_352_; 
lean_dec(v_a_326_);
lean_dec(v_i_311_);
lean_dec_ref(v_alts_309_);
lean_dec_ref(v_unrefinedArgType_306_);
v___x_351_ = lean_obj_once(&l___private_Lean_Meta_Match_MatcherApp_Transform_0__Lean_Meta_MatcherApp_updateAlts___lam__1___closed__1, &l___private_Lean_Meta_Match_MatcherApp_Transform_0__Lean_Meta_MatcherApp_updateAlts___lam__1___closed__1_once, _init_l___private_Lean_Meta_Match_MatcherApp_Transform_0__Lean_Meta_MatcherApp_updateAlts___lam__1___closed__1);
v___x_352_ = l_Lean_throwError___at___00__private_Lean_Meta_Match_MatcherApp_Transform_0__Lean_Meta_MatcherApp_updateAlts_spec__0___redArg(v___x_351_, v_a_312_, v_a_313_, v_a_314_, v_a_315_);
return v___x_352_;
}
}
else
{
lean_object* v_a_353_; lean_object* v___x_355_; uint8_t v_isShared_356_; uint8_t v_isSharedCheck_360_; 
lean_dec(v_i_311_);
lean_dec_ref(v_alts_309_);
lean_dec_ref(v_unrefinedArgType_306_);
v_a_353_ = lean_ctor_get(v___x_325_, 0);
v_isSharedCheck_360_ = !lean_is_exclusive(v___x_325_);
if (v_isSharedCheck_360_ == 0)
{
v___x_355_ = v___x_325_;
v_isShared_356_ = v_isSharedCheck_360_;
goto v_resetjp_354_;
}
else
{
lean_inc(v_a_353_);
lean_dec(v___x_325_);
v___x_355_ = lean_box(0);
v_isShared_356_ = v_isSharedCheck_360_;
goto v_resetjp_354_;
}
v_resetjp_354_:
{
lean_object* v___x_358_; 
if (v_isShared_356_ == 0)
{
v___x_358_ = v___x_355_;
goto v_reusejp_357_;
}
else
{
lean_object* v_reuseFailAlloc_359_; 
v_reuseFailAlloc_359_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_359_, 0, v_a_353_);
v___x_358_ = v_reuseFailAlloc_359_;
goto v_reusejp_357_;
}
v_reusejp_357_:
{
return v___x_358_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Match_MatcherApp_Transform_0__Lean_Meta_MatcherApp_updateAlts___boxed(lean_object* v_unrefinedArgType_361_, lean_object* v_typeNew_362_, lean_object* v_altNumParams_363_, lean_object* v_alts_364_, lean_object* v_refined_365_, lean_object* v_i_366_, lean_object* v_a_367_, lean_object* v_a_368_, lean_object* v_a_369_, lean_object* v_a_370_, lean_object* v_a_371_){
_start:
{
uint8_t v_refined_boxed_372_; lean_object* v_res_373_; 
v_refined_boxed_372_ = lean_unbox(v_refined_365_);
v_res_373_ = l___private_Lean_Meta_Match_MatcherApp_Transform_0__Lean_Meta_MatcherApp_updateAlts(v_unrefinedArgType_361_, v_typeNew_362_, v_altNumParams_363_, v_alts_364_, v_refined_boxed_372_, v_i_366_, v_a_367_, v_a_368_, v_a_369_, v_a_370_);
lean_dec(v_a_370_);
lean_dec_ref(v_a_369_);
lean_dec(v_a_368_);
lean_dec_ref(v_a_367_);
lean_dec_ref(v_altNumParams_363_);
return v_res_373_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00__private_Lean_Meta_Match_MatcherApp_Transform_0__Lean_Meta_MatcherApp_updateAlts_spec__0(lean_object* v_00_u03b1_374_, lean_object* v_msg_375_, lean_object* v___y_376_, lean_object* v___y_377_, lean_object* v___y_378_, lean_object* v___y_379_){
_start:
{
lean_object* v___x_381_; 
v___x_381_ = l_Lean_throwError___at___00__private_Lean_Meta_Match_MatcherApp_Transform_0__Lean_Meta_MatcherApp_updateAlts_spec__0___redArg(v_msg_375_, v___y_376_, v___y_377_, v___y_378_, v___y_379_);
return v___x_381_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00__private_Lean_Meta_Match_MatcherApp_Transform_0__Lean_Meta_MatcherApp_updateAlts_spec__0___boxed(lean_object* v_00_u03b1_382_, lean_object* v_msg_383_, lean_object* v___y_384_, lean_object* v___y_385_, lean_object* v___y_386_, lean_object* v___y_387_, lean_object* v___y_388_){
_start:
{
lean_object* v_res_389_; 
v_res_389_ = l_Lean_throwError___at___00__private_Lean_Meta_Match_MatcherApp_Transform_0__Lean_Meta_MatcherApp_updateAlts_spec__0(v_00_u03b1_382_, v_msg_383_, v___y_384_, v___y_385_, v___y_386_, v___y_387_);
lean_dec(v___y_387_);
lean_dec_ref(v___y_386_);
lean_dec(v___y_385_);
lean_dec_ref(v___y_384_);
return v_res_389_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_lambdaTelescope___at___00Lean_Meta_MatcherApp_addArg_spec__1___redArg(lean_object* v_e_390_, lean_object* v_k_391_, uint8_t v_cleanupAnnotations_392_, lean_object* v___y_393_, lean_object* v___y_394_, lean_object* v___y_395_, lean_object* v___y_396_){
_start:
{
lean_object* v___f_398_; uint8_t v___x_399_; uint8_t v___x_400_; lean_object* v___x_401_; lean_object* v___x_402_; 
v___f_398_ = lean_alloc_closure((void*)(l_Lean_Meta_lambdaBoundedTelescope___at___00__private_Lean_Meta_Match_MatcherApp_Transform_0__Lean_Meta_MatcherApp_updateAlts_spec__1___redArg___lam__0___boxed), 8, 1);
lean_closure_set(v___f_398_, 0, v_k_391_);
v___x_399_ = 1;
v___x_400_ = 0;
v___x_401_ = lean_box(0);
v___x_402_ = l___private_Lean_Meta_Basic_0__Lean_Meta_lambdaTelescopeImp(lean_box(0), v_e_390_, v___x_399_, v___x_400_, v___x_399_, v___x_400_, v___x_401_, v___f_398_, v_cleanupAnnotations_392_, v___y_393_, v___y_394_, v___y_395_, v___y_396_);
if (lean_obj_tag(v___x_402_) == 0)
{
lean_object* v_a_403_; lean_object* v___x_405_; uint8_t v_isShared_406_; uint8_t v_isSharedCheck_410_; 
v_a_403_ = lean_ctor_get(v___x_402_, 0);
v_isSharedCheck_410_ = !lean_is_exclusive(v___x_402_);
if (v_isSharedCheck_410_ == 0)
{
v___x_405_ = v___x_402_;
v_isShared_406_ = v_isSharedCheck_410_;
goto v_resetjp_404_;
}
else
{
lean_inc(v_a_403_);
lean_dec(v___x_402_);
v___x_405_ = lean_box(0);
v_isShared_406_ = v_isSharedCheck_410_;
goto v_resetjp_404_;
}
v_resetjp_404_:
{
lean_object* v___x_408_; 
if (v_isShared_406_ == 0)
{
v___x_408_ = v___x_405_;
goto v_reusejp_407_;
}
else
{
lean_object* v_reuseFailAlloc_409_; 
v_reuseFailAlloc_409_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_409_, 0, v_a_403_);
v___x_408_ = v_reuseFailAlloc_409_;
goto v_reusejp_407_;
}
v_reusejp_407_:
{
return v___x_408_;
}
}
}
else
{
lean_object* v_a_411_; lean_object* v___x_413_; uint8_t v_isShared_414_; uint8_t v_isSharedCheck_418_; 
v_a_411_ = lean_ctor_get(v___x_402_, 0);
v_isSharedCheck_418_ = !lean_is_exclusive(v___x_402_);
if (v_isSharedCheck_418_ == 0)
{
v___x_413_ = v___x_402_;
v_isShared_414_ = v_isSharedCheck_418_;
goto v_resetjp_412_;
}
else
{
lean_inc(v_a_411_);
lean_dec(v___x_402_);
v___x_413_ = lean_box(0);
v_isShared_414_ = v_isSharedCheck_418_;
goto v_resetjp_412_;
}
v_resetjp_412_:
{
lean_object* v___x_416_; 
if (v_isShared_414_ == 0)
{
v___x_416_ = v___x_413_;
goto v_reusejp_415_;
}
else
{
lean_object* v_reuseFailAlloc_417_; 
v_reuseFailAlloc_417_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_417_, 0, v_a_411_);
v___x_416_ = v_reuseFailAlloc_417_;
goto v_reusejp_415_;
}
v_reusejp_415_:
{
return v___x_416_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_lambdaTelescope___at___00Lean_Meta_MatcherApp_addArg_spec__1___redArg___boxed(lean_object* v_e_419_, lean_object* v_k_420_, lean_object* v_cleanupAnnotations_421_, lean_object* v___y_422_, lean_object* v___y_423_, lean_object* v___y_424_, lean_object* v___y_425_, lean_object* v___y_426_){
_start:
{
uint8_t v_cleanupAnnotations_boxed_427_; lean_object* v_res_428_; 
v_cleanupAnnotations_boxed_427_ = lean_unbox(v_cleanupAnnotations_421_);
v_res_428_ = l_Lean_Meta_lambdaTelescope___at___00Lean_Meta_MatcherApp_addArg_spec__1___redArg(v_e_419_, v_k_420_, v_cleanupAnnotations_boxed_427_, v___y_422_, v___y_423_, v___y_424_, v___y_425_);
lean_dec(v___y_425_);
lean_dec_ref(v___y_424_);
lean_dec(v___y_423_);
lean_dec_ref(v___y_422_);
return v_res_428_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_lambdaTelescope___at___00Lean_Meta_MatcherApp_addArg_spec__1(lean_object* v_00_u03b1_429_, lean_object* v_e_430_, lean_object* v_k_431_, uint8_t v_cleanupAnnotations_432_, lean_object* v___y_433_, lean_object* v___y_434_, lean_object* v___y_435_, lean_object* v___y_436_){
_start:
{
lean_object* v___x_438_; 
v___x_438_ = l_Lean_Meta_lambdaTelescope___at___00Lean_Meta_MatcherApp_addArg_spec__1___redArg(v_e_430_, v_k_431_, v_cleanupAnnotations_432_, v___y_433_, v___y_434_, v___y_435_, v___y_436_);
return v___x_438_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_lambdaTelescope___at___00Lean_Meta_MatcherApp_addArg_spec__1___boxed(lean_object* v_00_u03b1_439_, lean_object* v_e_440_, lean_object* v_k_441_, lean_object* v_cleanupAnnotations_442_, lean_object* v___y_443_, lean_object* v___y_444_, lean_object* v___y_445_, lean_object* v___y_446_, lean_object* v___y_447_){
_start:
{
uint8_t v_cleanupAnnotations_boxed_448_; lean_object* v_res_449_; 
v_cleanupAnnotations_boxed_448_ = lean_unbox(v_cleanupAnnotations_442_);
v_res_449_ = l_Lean_Meta_lambdaTelescope___at___00Lean_Meta_MatcherApp_addArg_spec__1(v_00_u03b1_439_, v_e_440_, v_k_441_, v_cleanupAnnotations_boxed_448_, v___y_443_, v___y_444_, v___y_445_, v___y_446_);
lean_dec(v___y_446_);
lean_dec_ref(v___y_445_);
lean_dec(v___y_444_);
lean_dec_ref(v___y_443_);
return v_res_449_;
}
}
LEAN_EXPORT lean_object* l_Nat_foldRev___at___00Nat_foldRev___at___00Lean_Meta_MatcherApp_addArg_spec__0_spec__0(lean_object* v___x_450_, lean_object* v_motiveArgs_451_, lean_object* v_x_452_, lean_object* v_x_453_){
_start:
{
lean_object* v_zero_454_; uint8_t v_isZero_455_; 
v_zero_454_ = lean_unsigned_to_nat(0u);
v_isZero_455_ = lean_nat_dec_eq(v_x_452_, v_zero_454_);
if (v_isZero_455_ == 1)
{
lean_dec(v_x_452_);
return v_x_453_;
}
else
{
lean_object* v_one_456_; lean_object* v_n_457_; lean_object* v___x_458_; uint8_t v___x_459_; 
v_one_456_ = lean_unsigned_to_nat(1u);
v_n_457_ = lean_nat_sub(v_x_452_, v_one_456_);
lean_dec(v_x_452_);
v___x_458_ = lean_array_fget_borrowed(v___x_450_, v_n_457_);
v___x_459_ = l_Lean_Expr_isFVar(v___x_458_);
if (v___x_459_ == 0)
{
v_x_452_ = v_n_457_;
goto _start;
}
else
{
lean_object* v___x_461_; lean_object* v___x_462_; lean_object* v___x_463_; 
v___x_461_ = l_Lean_instInhabitedExpr;
v___x_462_ = lean_array_get_borrowed(v___x_461_, v_motiveArgs_451_, v_n_457_);
lean_inc(v___x_458_);
v___x_463_ = l_Lean_Expr_replaceFVar(v_x_453_, v___x_458_, v___x_462_);
lean_dec_ref(v_x_453_);
v_x_452_ = v_n_457_;
v_x_453_ = v___x_463_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l_Nat_foldRev___at___00Nat_foldRev___at___00Lean_Meta_MatcherApp_addArg_spec__0_spec__0___boxed(lean_object* v___x_465_, lean_object* v_motiveArgs_466_, lean_object* v_x_467_, lean_object* v_x_468_){
_start:
{
lean_object* v_res_469_; 
v_res_469_ = l_Nat_foldRev___at___00Nat_foldRev___at___00Lean_Meta_MatcherApp_addArg_spec__0_spec__0(v___x_465_, v_motiveArgs_466_, v_x_467_, v_x_468_);
lean_dec_ref(v_motiveArgs_466_);
lean_dec_ref(v___x_465_);
return v_res_469_;
}
}
LEAN_EXPORT lean_object* l_Nat_foldRev___at___00Lean_Meta_MatcherApp_addArg_spec__0(lean_object* v___x_470_, lean_object* v_motiveArgs_471_, lean_object* v_x_472_, lean_object* v_x_473_){
_start:
{
lean_object* v_zero_474_; uint8_t v_isZero_475_; 
v_zero_474_ = lean_unsigned_to_nat(0u);
v_isZero_475_ = lean_nat_dec_eq(v_x_472_, v_zero_474_);
if (v_isZero_475_ == 1)
{
return v_x_473_;
}
else
{
lean_object* v_one_476_; lean_object* v_n_477_; lean_object* v___x_478_; uint8_t v___x_479_; 
v_one_476_ = lean_unsigned_to_nat(1u);
v_n_477_ = lean_nat_sub(v_x_472_, v_one_476_);
v___x_478_ = lean_array_fget_borrowed(v___x_470_, v_n_477_);
v___x_479_ = l_Lean_Expr_isFVar(v___x_478_);
if (v___x_479_ == 0)
{
lean_object* v___x_480_; 
v___x_480_ = l_Nat_foldRev___at___00Nat_foldRev___at___00Lean_Meta_MatcherApp_addArg_spec__0_spec__0(v___x_470_, v_motiveArgs_471_, v_n_477_, v_x_473_);
return v___x_480_;
}
else
{
lean_object* v___x_481_; lean_object* v___x_482_; lean_object* v___x_483_; lean_object* v___x_484_; 
v___x_481_ = l_Lean_instInhabitedExpr;
v___x_482_ = lean_array_get_borrowed(v___x_481_, v_motiveArgs_471_, v_n_477_);
lean_inc(v___x_478_);
v___x_483_ = l_Lean_Expr_replaceFVar(v_x_473_, v___x_478_, v___x_482_);
lean_dec_ref(v_x_473_);
v___x_484_ = l_Nat_foldRev___at___00Nat_foldRev___at___00Lean_Meta_MatcherApp_addArg_spec__0_spec__0(v___x_470_, v_motiveArgs_471_, v_n_477_, v___x_483_);
return v___x_484_;
}
}
}
}
LEAN_EXPORT lean_object* l_Nat_foldRev___at___00Lean_Meta_MatcherApp_addArg_spec__0___boxed(lean_object* v___x_485_, lean_object* v_motiveArgs_486_, lean_object* v_x_487_, lean_object* v_x_488_){
_start:
{
lean_object* v_res_489_; 
v_res_489_ = l_Nat_foldRev___at___00Lean_Meta_MatcherApp_addArg_spec__0(v___x_485_, v_motiveArgs_486_, v_x_487_, v_x_488_);
lean_dec(v_x_487_);
lean_dec_ref(v_motiveArgs_486_);
lean_dec_ref(v___x_485_);
return v_res_489_;
}
}
static lean_object* _init_l_Lean_Meta_MatcherApp_addArg___lam__0___closed__1(void){
_start:
{
lean_object* v___x_491_; lean_object* v___x_492_; 
v___x_491_ = ((lean_object*)(l_Lean_Meta_MatcherApp_addArg___lam__0___closed__0));
v___x_492_ = l_Lean_stringToMessageData(v___x_491_);
return v___x_492_;
}
}
static lean_object* _init_l_Lean_Meta_MatcherApp_addArg___lam__0___closed__3(void){
_start:
{
lean_object* v___x_494_; lean_object* v___x_495_; 
v___x_494_ = ((lean_object*)(l_Lean_Meta_MatcherApp_addArg___lam__0___closed__2));
v___x_495_ = l_Lean_stringToMessageData(v___x_494_);
return v___x_495_;
}
}
static lean_object* _init_l_Lean_Meta_MatcherApp_addArg___lam__0___closed__5(void){
_start:
{
lean_object* v___x_497_; lean_object* v___x_498_; 
v___x_497_ = ((lean_object*)(l_Lean_Meta_MatcherApp_addArg___lam__0___closed__4));
v___x_498_ = l_Lean_stringToMessageData(v___x_497_);
return v___x_498_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_MatcherApp_addArg___lam__0(lean_object* v_matcherApp_499_, lean_object* v_e_500_, lean_object* v_discrs_501_, lean_object* v_toMatcherInfo_502_, lean_object* v_remaining_503_, lean_object* v_alts_504_, lean_object* v_params_505_, lean_object* v_matcherName_506_, lean_object* v_matcherLevels_507_, lean_object* v_motiveArgs_508_, lean_object* v_motiveBody_509_, lean_object* v___y_510_, lean_object* v___y_511_, lean_object* v___y_512_, lean_object* v___y_513_){
_start:
{
lean_object* v___y_516_; lean_object* v___y_517_; lean_object* v___y_518_; lean_object* v___y_519_; lean_object* v___y_520_; lean_object* v___y_521_; lean_object* v___y_522_; lean_object* v___y_523_; uint8_t v___y_524_; lean_object* v___y_525_; lean_object* v___y_526_; lean_object* v___y_527_; lean_object* v___y_528_; lean_object* v___y_529_; lean_object* v___y_530_; lean_object* v___y_566_; lean_object* v___y_567_; lean_object* v___y_568_; lean_object* v___y_569_; lean_object* v___y_570_; lean_object* v___y_571_; lean_object* v___y_572_; lean_object* v___y_573_; lean_object* v_matcherLevels_574_; lean_object* v___y_575_; lean_object* v___y_576_; lean_object* v___y_577_; lean_object* v___y_578_; lean_object* v___y_619_; lean_object* v___y_620_; lean_object* v___y_621_; lean_object* v___y_622_; lean_object* v___x_659_; lean_object* v___x_660_; uint8_t v___x_661_; 
v___x_659_ = lean_array_get_size(v_motiveArgs_508_);
v___x_660_ = lean_array_get_size(v_discrs_501_);
v___x_661_ = lean_nat_dec_eq(v___x_659_, v___x_660_);
if (v___x_661_ == 0)
{
lean_object* v___x_662_; lean_object* v___x_663_; lean_object* v___x_664_; lean_object* v___x_665_; lean_object* v___x_666_; lean_object* v___x_667_; lean_object* v___x_668_; lean_object* v___x_669_; lean_object* v_a_670_; lean_object* v___x_672_; uint8_t v_isShared_673_; uint8_t v_isSharedCheck_677_; 
lean_dec_ref(v_motiveBody_509_);
lean_dec_ref(v_matcherLevels_507_);
lean_dec(v_matcherName_506_);
lean_dec_ref(v_params_505_);
lean_dec_ref(v_alts_504_);
lean_dec_ref(v_toMatcherInfo_502_);
lean_dec_ref(v_discrs_501_);
lean_dec_ref(v_e_500_);
lean_dec_ref(v_matcherApp_499_);
v___x_662_ = lean_obj_once(&l_Lean_Meta_MatcherApp_addArg___lam__0___closed__3, &l_Lean_Meta_MatcherApp_addArg___lam__0___closed__3_once, _init_l_Lean_Meta_MatcherApp_addArg___lam__0___closed__3);
v___x_663_ = l_Nat_reprFast(v___x_660_);
v___x_664_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_664_, 0, v___x_663_);
v___x_665_ = l_Lean_MessageData_ofFormat(v___x_664_);
v___x_666_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_666_, 0, v___x_662_);
lean_ctor_set(v___x_666_, 1, v___x_665_);
v___x_667_ = lean_obj_once(&l_Lean_Meta_MatcherApp_addArg___lam__0___closed__5, &l_Lean_Meta_MatcherApp_addArg___lam__0___closed__5_once, _init_l_Lean_Meta_MatcherApp_addArg___lam__0___closed__5);
v___x_668_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_668_, 0, v___x_666_);
lean_ctor_set(v___x_668_, 1, v___x_667_);
v___x_669_ = l_Lean_throwError___at___00__private_Lean_Meta_Match_MatcherApp_Transform_0__Lean_Meta_MatcherApp_updateAlts_spec__0___redArg(v___x_668_, v___y_510_, v___y_511_, v___y_512_, v___y_513_);
v_a_670_ = lean_ctor_get(v___x_669_, 0);
v_isSharedCheck_677_ = !lean_is_exclusive(v___x_669_);
if (v_isSharedCheck_677_ == 0)
{
v___x_672_ = v___x_669_;
v_isShared_673_ = v_isSharedCheck_677_;
goto v_resetjp_671_;
}
else
{
lean_inc(v_a_670_);
lean_dec(v___x_669_);
v___x_672_ = lean_box(0);
v_isShared_673_ = v_isSharedCheck_677_;
goto v_resetjp_671_;
}
v_resetjp_671_:
{
lean_object* v___x_675_; 
if (v_isShared_673_ == 0)
{
v___x_675_ = v___x_672_;
goto v_reusejp_674_;
}
else
{
lean_object* v_reuseFailAlloc_676_; 
v_reuseFailAlloc_676_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_676_, 0, v_a_670_);
v___x_675_ = v_reuseFailAlloc_676_;
goto v_reusejp_674_;
}
v_reusejp_674_:
{
return v___x_675_;
}
}
}
else
{
v___y_619_ = v___y_510_;
v___y_620_ = v___y_511_;
v___y_621_ = v___y_512_;
v___y_622_ = v___y_513_;
goto v___jp_618_;
}
v___jp_515_:
{
lean_object* v___x_531_; 
lean_inc(v___y_530_);
lean_inc_ref(v___y_529_);
lean_inc(v___y_528_);
lean_inc_ref(v___y_527_);
v___x_531_ = lean_infer_type(v___y_519_, v___y_527_, v___y_528_, v___y_529_, v___y_530_);
if (lean_obj_tag(v___x_531_) == 0)
{
lean_object* v_a_532_; lean_object* v___x_533_; lean_object* v___x_534_; lean_object* v___x_535_; 
v_a_532_ = lean_ctor_get(v___x_531_, 0);
lean_inc(v_a_532_);
lean_dec_ref_known(v___x_531_, 1);
v___x_533_ = l_Lean_Meta_MatcherApp_altNumParams(v_matcherApp_499_);
v___x_534_ = lean_unsigned_to_nat(0u);
v___x_535_ = l___private_Lean_Meta_Match_MatcherApp_Transform_0__Lean_Meta_MatcherApp_updateAlts(v___y_517_, v_a_532_, v___x_533_, v___y_521_, v___y_524_, v___x_534_, v___y_527_, v___y_528_, v___y_529_, v___y_530_);
lean_dec_ref(v___x_533_);
if (lean_obj_tag(v___x_535_) == 0)
{
lean_object* v_a_536_; lean_object* v___x_538_; uint8_t v_isShared_539_; uint8_t v_isSharedCheck_548_; 
v_a_536_ = lean_ctor_get(v___x_535_, 0);
v_isSharedCheck_548_ = !lean_is_exclusive(v___x_535_);
if (v_isSharedCheck_548_ == 0)
{
v___x_538_ = v___x_535_;
v_isShared_539_ = v_isSharedCheck_548_;
goto v_resetjp_537_;
}
else
{
lean_inc(v_a_536_);
lean_dec(v___x_535_);
v___x_538_ = lean_box(0);
v_isShared_539_ = v_isSharedCheck_548_;
goto v_resetjp_537_;
}
v_resetjp_537_:
{
lean_object* v___x_540_; lean_object* v___x_541_; lean_object* v___x_542_; lean_object* v___x_543_; lean_object* v___x_544_; lean_object* v___x_546_; 
v___x_540_ = lean_unsigned_to_nat(1u);
v___x_541_ = lean_mk_empty_array_with_capacity(v___x_540_);
v___x_542_ = lean_array_push(v___x_541_, v_e_500_);
v___x_543_ = l_Array_append___redArg(v___x_542_, v___y_518_);
v___x_544_ = lean_alloc_ctor(0, 8, 0);
lean_ctor_set(v___x_544_, 0, v___y_523_);
lean_ctor_set(v___x_544_, 1, v___y_526_);
lean_ctor_set(v___x_544_, 2, v___y_520_);
lean_ctor_set(v___x_544_, 3, v___y_525_);
lean_ctor_set(v___x_544_, 4, v___y_522_);
lean_ctor_set(v___x_544_, 5, v___y_516_);
lean_ctor_set(v___x_544_, 6, v_a_536_);
lean_ctor_set(v___x_544_, 7, v___x_543_);
if (v_isShared_539_ == 0)
{
lean_ctor_set(v___x_538_, 0, v___x_544_);
v___x_546_ = v___x_538_;
goto v_reusejp_545_;
}
else
{
lean_object* v_reuseFailAlloc_547_; 
v_reuseFailAlloc_547_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_547_, 0, v___x_544_);
v___x_546_ = v_reuseFailAlloc_547_;
goto v_reusejp_545_;
}
v_reusejp_545_:
{
return v___x_546_;
}
}
}
else
{
lean_object* v_a_549_; lean_object* v___x_551_; uint8_t v_isShared_552_; uint8_t v_isSharedCheck_556_; 
lean_dec(v___y_526_);
lean_dec_ref(v___y_525_);
lean_dec_ref(v___y_523_);
lean_dec_ref(v___y_522_);
lean_dec_ref(v___y_520_);
lean_dec_ref(v___y_516_);
lean_dec_ref(v_e_500_);
v_a_549_ = lean_ctor_get(v___x_535_, 0);
v_isSharedCheck_556_ = !lean_is_exclusive(v___x_535_);
if (v_isSharedCheck_556_ == 0)
{
v___x_551_ = v___x_535_;
v_isShared_552_ = v_isSharedCheck_556_;
goto v_resetjp_550_;
}
else
{
lean_inc(v_a_549_);
lean_dec(v___x_535_);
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
lean_object* v_a_557_; lean_object* v___x_559_; uint8_t v_isShared_560_; uint8_t v_isSharedCheck_564_; 
lean_dec(v___y_526_);
lean_dec_ref(v___y_525_);
lean_dec_ref(v___y_523_);
lean_dec_ref(v___y_522_);
lean_dec_ref(v___y_521_);
lean_dec_ref(v___y_520_);
lean_dec_ref(v___y_517_);
lean_dec_ref(v___y_516_);
lean_dec_ref(v_e_500_);
lean_dec_ref(v_matcherApp_499_);
v_a_557_ = lean_ctor_get(v___x_531_, 0);
v_isSharedCheck_564_ = !lean_is_exclusive(v___x_531_);
if (v_isSharedCheck_564_ == 0)
{
v___x_559_ = v___x_531_;
v_isShared_560_ = v_isSharedCheck_564_;
goto v_resetjp_558_;
}
else
{
lean_inc(v_a_557_);
lean_dec(v___x_531_);
v___x_559_ = lean_box(0);
v_isShared_560_ = v_isSharedCheck_564_;
goto v_resetjp_558_;
}
v_resetjp_558_:
{
lean_object* v___x_562_; 
if (v_isShared_560_ == 0)
{
v___x_562_ = v___x_559_;
goto v_reusejp_561_;
}
else
{
lean_object* v_reuseFailAlloc_563_; 
v_reuseFailAlloc_563_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_563_, 0, v_a_557_);
v___x_562_ = v_reuseFailAlloc_563_;
goto v_reusejp_561_;
}
v_reusejp_561_:
{
return v___x_562_;
}
}
}
}
v___jp_565_:
{
uint8_t v___x_579_; uint8_t v___x_580_; uint8_t v___x_581_; lean_object* v___x_582_; 
v___x_579_ = 0;
v___x_580_ = 1;
v___x_581_ = 1;
v___x_582_ = l_Lean_Meta_mkLambdaFVars(v_motiveArgs_508_, v___y_569_, v___x_579_, v___x_580_, v___x_579_, v___x_580_, v___x_581_, v___y_575_, v___y_576_, v___y_577_, v___y_578_);
if (lean_obj_tag(v___x_582_) == 0)
{
lean_object* v_a_583_; lean_object* v___x_584_; lean_object* v___x_585_; lean_object* v___x_586_; lean_object* v___x_587_; lean_object* v___x_588_; lean_object* v___x_589_; 
v_a_583_ = lean_ctor_get(v___x_582_, 0);
lean_inc_n(v_a_583_, 2);
lean_dec_ref_known(v___x_582_, 1);
lean_inc_ref(v_matcherLevels_574_);
v___x_584_ = lean_array_to_list(v_matcherLevels_574_);
lean_inc(v___y_573_);
v___x_585_ = l_Lean_mkConst(v___y_573_, v___x_584_);
v___x_586_ = l_Lean_mkAppN(v___x_585_, v___y_572_);
v___x_587_ = l_Lean_Expr_app___override(v___x_586_, v_a_583_);
v___x_588_ = l_Lean_mkAppN(v___x_587_, v___y_566_);
lean_inc_ref(v___x_588_);
v___x_589_ = l_Lean_Meta_isTypeCorrect(v___x_588_, v___y_575_, v___y_576_, v___y_577_, v___y_578_);
if (lean_obj_tag(v___x_589_) == 0)
{
lean_object* v_a_590_; uint8_t v___x_591_; 
v_a_590_ = lean_ctor_get(v___x_589_, 0);
lean_inc(v_a_590_);
lean_dec_ref_known(v___x_589_, 1);
v___x_591_ = lean_unbox(v_a_590_);
lean_dec(v_a_590_);
if (v___x_591_ == 0)
{
lean_object* v___x_592_; lean_object* v___x_593_; lean_object* v_a_594_; lean_object* v___x_596_; uint8_t v_isShared_597_; uint8_t v_isSharedCheck_601_; 
lean_dec_ref(v___x_588_);
lean_dec(v_a_583_);
lean_dec_ref(v_matcherLevels_574_);
lean_dec(v___y_573_);
lean_dec_ref(v___y_572_);
lean_dec_ref(v___y_571_);
lean_dec_ref(v___y_570_);
lean_dec_ref(v___y_567_);
lean_dec_ref(v___y_566_);
lean_dec_ref(v_e_500_);
lean_dec_ref(v_matcherApp_499_);
v___x_592_ = lean_obj_once(&l_Lean_Meta_MatcherApp_addArg___lam__0___closed__1, &l_Lean_Meta_MatcherApp_addArg___lam__0___closed__1_once, _init_l_Lean_Meta_MatcherApp_addArg___lam__0___closed__1);
v___x_593_ = l_Lean_throwError___at___00__private_Lean_Meta_Match_MatcherApp_Transform_0__Lean_Meta_MatcherApp_updateAlts_spec__0___redArg(v___x_592_, v___y_575_, v___y_576_, v___y_577_, v___y_578_);
v_a_594_ = lean_ctor_get(v___x_593_, 0);
v_isSharedCheck_601_ = !lean_is_exclusive(v___x_593_);
if (v_isSharedCheck_601_ == 0)
{
v___x_596_ = v___x_593_;
v_isShared_597_ = v_isSharedCheck_601_;
goto v_resetjp_595_;
}
else
{
lean_inc(v_a_594_);
lean_dec(v___x_593_);
v___x_596_ = lean_box(0);
v_isShared_597_ = v_isSharedCheck_601_;
goto v_resetjp_595_;
}
v_resetjp_595_:
{
lean_object* v___x_599_; 
if (v_isShared_597_ == 0)
{
v___x_599_ = v___x_596_;
goto v_reusejp_598_;
}
else
{
lean_object* v_reuseFailAlloc_600_; 
v_reuseFailAlloc_600_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_600_, 0, v_a_594_);
v___x_599_ = v_reuseFailAlloc_600_;
goto v_reusejp_598_;
}
v_reusejp_598_:
{
return v___x_599_;
}
}
}
else
{
v___y_516_ = v___y_566_;
v___y_517_ = v___y_567_;
v___y_518_ = v___y_568_;
v___y_519_ = v___x_588_;
v___y_520_ = v_matcherLevels_574_;
v___y_521_ = v___y_570_;
v___y_522_ = v_a_583_;
v___y_523_ = v___y_571_;
v___y_524_ = v___x_579_;
v___y_525_ = v___y_572_;
v___y_526_ = v___y_573_;
v___y_527_ = v___y_575_;
v___y_528_ = v___y_576_;
v___y_529_ = v___y_577_;
v___y_530_ = v___y_578_;
goto v___jp_515_;
}
}
else
{
lean_object* v_a_602_; lean_object* v___x_604_; uint8_t v_isShared_605_; uint8_t v_isSharedCheck_609_; 
lean_dec_ref(v___x_588_);
lean_dec(v_a_583_);
lean_dec_ref(v_matcherLevels_574_);
lean_dec(v___y_573_);
lean_dec_ref(v___y_572_);
lean_dec_ref(v___y_571_);
lean_dec_ref(v___y_570_);
lean_dec_ref(v___y_567_);
lean_dec_ref(v___y_566_);
lean_dec_ref(v_e_500_);
lean_dec_ref(v_matcherApp_499_);
v_a_602_ = lean_ctor_get(v___x_589_, 0);
v_isSharedCheck_609_ = !lean_is_exclusive(v___x_589_);
if (v_isSharedCheck_609_ == 0)
{
v___x_604_ = v___x_589_;
v_isShared_605_ = v_isSharedCheck_609_;
goto v_resetjp_603_;
}
else
{
lean_inc(v_a_602_);
lean_dec(v___x_589_);
v___x_604_ = lean_box(0);
v_isShared_605_ = v_isSharedCheck_609_;
goto v_resetjp_603_;
}
v_resetjp_603_:
{
lean_object* v___x_607_; 
if (v_isShared_605_ == 0)
{
v___x_607_ = v___x_604_;
goto v_reusejp_606_;
}
else
{
lean_object* v_reuseFailAlloc_608_; 
v_reuseFailAlloc_608_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_608_, 0, v_a_602_);
v___x_607_ = v_reuseFailAlloc_608_;
goto v_reusejp_606_;
}
v_reusejp_606_:
{
return v___x_607_;
}
}
}
}
else
{
lean_object* v_a_610_; lean_object* v___x_612_; uint8_t v_isShared_613_; uint8_t v_isSharedCheck_617_; 
lean_dec_ref(v_matcherLevels_574_);
lean_dec(v___y_573_);
lean_dec_ref(v___y_572_);
lean_dec_ref(v___y_571_);
lean_dec_ref(v___y_570_);
lean_dec_ref(v___y_567_);
lean_dec_ref(v___y_566_);
lean_dec_ref(v_e_500_);
lean_dec_ref(v_matcherApp_499_);
v_a_610_ = lean_ctor_get(v___x_582_, 0);
v_isSharedCheck_617_ = !lean_is_exclusive(v___x_582_);
if (v_isSharedCheck_617_ == 0)
{
v___x_612_ = v___x_582_;
v_isShared_613_ = v_isSharedCheck_617_;
goto v_resetjp_611_;
}
else
{
lean_inc(v_a_610_);
lean_dec(v___x_582_);
v___x_612_ = lean_box(0);
v_isShared_613_ = v_isSharedCheck_617_;
goto v_resetjp_611_;
}
v_resetjp_611_:
{
lean_object* v___x_615_; 
if (v_isShared_613_ == 0)
{
v___x_615_ = v___x_612_;
goto v_reusejp_614_;
}
else
{
lean_object* v_reuseFailAlloc_616_; 
v_reuseFailAlloc_616_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_616_, 0, v_a_610_);
v___x_615_ = v_reuseFailAlloc_616_;
goto v_reusejp_614_;
}
v_reusejp_614_:
{
return v___x_615_;
}
}
}
}
v___jp_618_:
{
lean_object* v___x_623_; 
lean_inc(v___y_622_);
lean_inc_ref(v___y_621_);
lean_inc(v___y_620_);
lean_inc_ref(v___y_619_);
lean_inc_ref(v_e_500_);
v___x_623_ = lean_infer_type(v_e_500_, v___y_619_, v___y_620_, v___y_621_, v___y_622_);
if (lean_obj_tag(v___x_623_) == 0)
{
lean_object* v_a_624_; lean_object* v___x_625_; lean_object* v___x_626_; lean_object* v___x_627_; 
v_a_624_ = lean_ctor_get(v___x_623_, 0);
lean_inc_n(v_a_624_, 2);
lean_dec_ref_known(v___x_623_, 1);
v___x_625_ = lean_array_get_size(v_discrs_501_);
v___x_626_ = l_Nat_foldRev___at___00Lean_Meta_MatcherApp_addArg_spec__0(v_discrs_501_, v_motiveArgs_508_, v___x_625_, v_a_624_);
v___x_627_ = l_Lean_mkArrow(v___x_626_, v_motiveBody_509_, v___y_621_, v___y_622_);
if (lean_obj_tag(v___x_627_) == 0)
{
lean_object* v_uElimPos_x3f_628_; 
v_uElimPos_x3f_628_ = lean_ctor_get(v_toMatcherInfo_502_, 3);
if (lean_obj_tag(v_uElimPos_x3f_628_) == 0)
{
lean_object* v_a_629_; 
v_a_629_ = lean_ctor_get(v___x_627_, 0);
lean_inc(v_a_629_);
lean_dec_ref_known(v___x_627_, 1);
v___y_566_ = v_discrs_501_;
v___y_567_ = v_a_624_;
v___y_568_ = v_remaining_503_;
v___y_569_ = v_a_629_;
v___y_570_ = v_alts_504_;
v___y_571_ = v_toMatcherInfo_502_;
v___y_572_ = v_params_505_;
v___y_573_ = v_matcherName_506_;
v_matcherLevels_574_ = v_matcherLevels_507_;
v___y_575_ = v___y_619_;
v___y_576_ = v___y_620_;
v___y_577_ = v___y_621_;
v___y_578_ = v___y_622_;
goto v___jp_565_;
}
else
{
lean_object* v_a_630_; lean_object* v_val_631_; lean_object* v___x_632_; 
v_a_630_ = lean_ctor_get(v___x_627_, 0);
lean_inc_n(v_a_630_, 2);
lean_dec_ref_known(v___x_627_, 1);
v_val_631_ = lean_ctor_get(v_uElimPos_x3f_628_, 0);
v___x_632_ = l_Lean_Meta_getLevel(v_a_630_, v___y_619_, v___y_620_, v___y_621_, v___y_622_);
if (lean_obj_tag(v___x_632_) == 0)
{
lean_object* v_a_633_; lean_object* v___x_634_; 
v_a_633_ = lean_ctor_get(v___x_632_, 0);
lean_inc(v_a_633_);
lean_dec_ref_known(v___x_632_, 1);
v___x_634_ = lean_array_set(v_matcherLevels_507_, v_val_631_, v_a_633_);
v___y_566_ = v_discrs_501_;
v___y_567_ = v_a_624_;
v___y_568_ = v_remaining_503_;
v___y_569_ = v_a_630_;
v___y_570_ = v_alts_504_;
v___y_571_ = v_toMatcherInfo_502_;
v___y_572_ = v_params_505_;
v___y_573_ = v_matcherName_506_;
v_matcherLevels_574_ = v___x_634_;
v___y_575_ = v___y_619_;
v___y_576_ = v___y_620_;
v___y_577_ = v___y_621_;
v___y_578_ = v___y_622_;
goto v___jp_565_;
}
else
{
lean_object* v_a_635_; lean_object* v___x_637_; uint8_t v_isShared_638_; uint8_t v_isSharedCheck_642_; 
lean_dec(v_a_630_);
lean_dec(v_a_624_);
lean_dec_ref(v_matcherLevels_507_);
lean_dec(v_matcherName_506_);
lean_dec_ref(v_params_505_);
lean_dec_ref(v_alts_504_);
lean_dec_ref(v_toMatcherInfo_502_);
lean_dec_ref(v_discrs_501_);
lean_dec_ref(v_e_500_);
lean_dec_ref(v_matcherApp_499_);
v_a_635_ = lean_ctor_get(v___x_632_, 0);
v_isSharedCheck_642_ = !lean_is_exclusive(v___x_632_);
if (v_isSharedCheck_642_ == 0)
{
v___x_637_ = v___x_632_;
v_isShared_638_ = v_isSharedCheck_642_;
goto v_resetjp_636_;
}
else
{
lean_inc(v_a_635_);
lean_dec(v___x_632_);
v___x_637_ = lean_box(0);
v_isShared_638_ = v_isSharedCheck_642_;
goto v_resetjp_636_;
}
v_resetjp_636_:
{
lean_object* v___x_640_; 
if (v_isShared_638_ == 0)
{
v___x_640_ = v___x_637_;
goto v_reusejp_639_;
}
else
{
lean_object* v_reuseFailAlloc_641_; 
v_reuseFailAlloc_641_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_641_, 0, v_a_635_);
v___x_640_ = v_reuseFailAlloc_641_;
goto v_reusejp_639_;
}
v_reusejp_639_:
{
return v___x_640_;
}
}
}
}
}
else
{
lean_object* v_a_643_; lean_object* v___x_645_; uint8_t v_isShared_646_; uint8_t v_isSharedCheck_650_; 
lean_dec(v_a_624_);
lean_dec_ref(v_matcherLevels_507_);
lean_dec(v_matcherName_506_);
lean_dec_ref(v_params_505_);
lean_dec_ref(v_alts_504_);
lean_dec_ref(v_toMatcherInfo_502_);
lean_dec_ref(v_discrs_501_);
lean_dec_ref(v_e_500_);
lean_dec_ref(v_matcherApp_499_);
v_a_643_ = lean_ctor_get(v___x_627_, 0);
v_isSharedCheck_650_ = !lean_is_exclusive(v___x_627_);
if (v_isSharedCheck_650_ == 0)
{
v___x_645_ = v___x_627_;
v_isShared_646_ = v_isSharedCheck_650_;
goto v_resetjp_644_;
}
else
{
lean_inc(v_a_643_);
lean_dec(v___x_627_);
v___x_645_ = lean_box(0);
v_isShared_646_ = v_isSharedCheck_650_;
goto v_resetjp_644_;
}
v_resetjp_644_:
{
lean_object* v___x_648_; 
if (v_isShared_646_ == 0)
{
v___x_648_ = v___x_645_;
goto v_reusejp_647_;
}
else
{
lean_object* v_reuseFailAlloc_649_; 
v_reuseFailAlloc_649_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_649_, 0, v_a_643_);
v___x_648_ = v_reuseFailAlloc_649_;
goto v_reusejp_647_;
}
v_reusejp_647_:
{
return v___x_648_;
}
}
}
}
else
{
lean_object* v_a_651_; lean_object* v___x_653_; uint8_t v_isShared_654_; uint8_t v_isSharedCheck_658_; 
lean_dec_ref(v_motiveBody_509_);
lean_dec_ref(v_matcherLevels_507_);
lean_dec(v_matcherName_506_);
lean_dec_ref(v_params_505_);
lean_dec_ref(v_alts_504_);
lean_dec_ref(v_toMatcherInfo_502_);
lean_dec_ref(v_discrs_501_);
lean_dec_ref(v_e_500_);
lean_dec_ref(v_matcherApp_499_);
v_a_651_ = lean_ctor_get(v___x_623_, 0);
v_isSharedCheck_658_ = !lean_is_exclusive(v___x_623_);
if (v_isSharedCheck_658_ == 0)
{
v___x_653_ = v___x_623_;
v_isShared_654_ = v_isSharedCheck_658_;
goto v_resetjp_652_;
}
else
{
lean_inc(v_a_651_);
lean_dec(v___x_623_);
v___x_653_ = lean_box(0);
v_isShared_654_ = v_isSharedCheck_658_;
goto v_resetjp_652_;
}
v_resetjp_652_:
{
lean_object* v___x_656_; 
if (v_isShared_654_ == 0)
{
v___x_656_ = v___x_653_;
goto v_reusejp_655_;
}
else
{
lean_object* v_reuseFailAlloc_657_; 
v_reuseFailAlloc_657_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_657_, 0, v_a_651_);
v___x_656_ = v_reuseFailAlloc_657_;
goto v_reusejp_655_;
}
v_reusejp_655_:
{
return v___x_656_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_MatcherApp_addArg___lam__0___boxed(lean_object* v_matcherApp_678_, lean_object* v_e_679_, lean_object* v_discrs_680_, lean_object* v_toMatcherInfo_681_, lean_object* v_remaining_682_, lean_object* v_alts_683_, lean_object* v_params_684_, lean_object* v_matcherName_685_, lean_object* v_matcherLevels_686_, lean_object* v_motiveArgs_687_, lean_object* v_motiveBody_688_, lean_object* v___y_689_, lean_object* v___y_690_, lean_object* v___y_691_, lean_object* v___y_692_, lean_object* v___y_693_){
_start:
{
lean_object* v_res_694_; 
v_res_694_ = l_Lean_Meta_MatcherApp_addArg___lam__0(v_matcherApp_678_, v_e_679_, v_discrs_680_, v_toMatcherInfo_681_, v_remaining_682_, v_alts_683_, v_params_684_, v_matcherName_685_, v_matcherLevels_686_, v_motiveArgs_687_, v_motiveBody_688_, v___y_689_, v___y_690_, v___y_691_, v___y_692_);
lean_dec(v___y_692_);
lean_dec_ref(v___y_691_);
lean_dec(v___y_690_);
lean_dec_ref(v___y_689_);
lean_dec_ref(v_motiveArgs_687_);
lean_dec_ref(v_remaining_682_);
return v_res_694_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_MatcherApp_addArg(lean_object* v_matcherApp_695_, lean_object* v_e_696_, lean_object* v_a_697_, lean_object* v_a_698_, lean_object* v_a_699_, lean_object* v_a_700_){
_start:
{
lean_object* v_toMatcherInfo_702_; lean_object* v_matcherName_703_; lean_object* v_matcherLevels_704_; lean_object* v_params_705_; lean_object* v_motive_706_; lean_object* v_discrs_707_; lean_object* v_alts_708_; lean_object* v_remaining_709_; lean_object* v___f_710_; uint8_t v___x_711_; lean_object* v___x_712_; 
v_toMatcherInfo_702_ = lean_ctor_get(v_matcherApp_695_, 0);
lean_inc_ref(v_toMatcherInfo_702_);
v_matcherName_703_ = lean_ctor_get(v_matcherApp_695_, 1);
lean_inc(v_matcherName_703_);
v_matcherLevels_704_ = lean_ctor_get(v_matcherApp_695_, 2);
lean_inc_ref(v_matcherLevels_704_);
v_params_705_ = lean_ctor_get(v_matcherApp_695_, 3);
lean_inc_ref(v_params_705_);
v_motive_706_ = lean_ctor_get(v_matcherApp_695_, 4);
lean_inc_ref(v_motive_706_);
v_discrs_707_ = lean_ctor_get(v_matcherApp_695_, 5);
lean_inc_ref(v_discrs_707_);
v_alts_708_ = lean_ctor_get(v_matcherApp_695_, 6);
lean_inc_ref(v_alts_708_);
v_remaining_709_ = lean_ctor_get(v_matcherApp_695_, 7);
lean_inc_ref(v_remaining_709_);
v___f_710_ = lean_alloc_closure((void*)(l_Lean_Meta_MatcherApp_addArg___lam__0___boxed), 16, 9);
lean_closure_set(v___f_710_, 0, v_matcherApp_695_);
lean_closure_set(v___f_710_, 1, v_e_696_);
lean_closure_set(v___f_710_, 2, v_discrs_707_);
lean_closure_set(v___f_710_, 3, v_toMatcherInfo_702_);
lean_closure_set(v___f_710_, 4, v_remaining_709_);
lean_closure_set(v___f_710_, 5, v_alts_708_);
lean_closure_set(v___f_710_, 6, v_params_705_);
lean_closure_set(v___f_710_, 7, v_matcherName_703_);
lean_closure_set(v___f_710_, 8, v_matcherLevels_704_);
v___x_711_ = 0;
v___x_712_ = l_Lean_Meta_lambdaTelescope___at___00Lean_Meta_MatcherApp_addArg_spec__1___redArg(v_motive_706_, v___f_710_, v___x_711_, v_a_697_, v_a_698_, v_a_699_, v_a_700_);
return v___x_712_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_MatcherApp_addArg___boxed(lean_object* v_matcherApp_713_, lean_object* v_e_714_, lean_object* v_a_715_, lean_object* v_a_716_, lean_object* v_a_717_, lean_object* v_a_718_, lean_object* v_a_719_){
_start:
{
lean_object* v_res_720_; 
v_res_720_ = l_Lean_Meta_MatcherApp_addArg(v_matcherApp_713_, v_e_714_, v_a_715_, v_a_716_, v_a_717_, v_a_718_);
lean_dec(v_a_718_);
lean_dec_ref(v_a_717_);
lean_dec(v_a_716_);
lean_dec_ref(v_a_715_);
return v_res_720_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_MatcherApp_addArg_x3f(lean_object* v_matcherApp_721_, lean_object* v_e_722_, lean_object* v_a_723_, lean_object* v_a_724_, lean_object* v_a_725_, lean_object* v_a_726_){
_start:
{
lean_object* v___x_728_; 
v___x_728_ = l_Lean_Meta_MatcherApp_addArg(v_matcherApp_721_, v_e_722_, v_a_723_, v_a_724_, v_a_725_, v_a_726_);
if (lean_obj_tag(v___x_728_) == 0)
{
lean_object* v_a_729_; lean_object* v___x_731_; uint8_t v_isShared_732_; uint8_t v_isSharedCheck_737_; 
v_a_729_ = lean_ctor_get(v___x_728_, 0);
v_isSharedCheck_737_ = !lean_is_exclusive(v___x_728_);
if (v_isSharedCheck_737_ == 0)
{
v___x_731_ = v___x_728_;
v_isShared_732_ = v_isSharedCheck_737_;
goto v_resetjp_730_;
}
else
{
lean_inc(v_a_729_);
lean_dec(v___x_728_);
v___x_731_ = lean_box(0);
v_isShared_732_ = v_isSharedCheck_737_;
goto v_resetjp_730_;
}
v_resetjp_730_:
{
lean_object* v___x_733_; lean_object* v___x_735_; 
v___x_733_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_733_, 0, v_a_729_);
if (v_isShared_732_ == 0)
{
lean_ctor_set(v___x_731_, 0, v___x_733_);
v___x_735_ = v___x_731_;
goto v_reusejp_734_;
}
else
{
lean_object* v_reuseFailAlloc_736_; 
v_reuseFailAlloc_736_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_736_, 0, v___x_733_);
v___x_735_ = v_reuseFailAlloc_736_;
goto v_reusejp_734_;
}
v_reusejp_734_:
{
return v___x_735_;
}
}
}
else
{
lean_object* v_a_738_; lean_object* v___x_740_; uint8_t v_isShared_741_; uint8_t v_isSharedCheck_754_; 
v_a_738_ = lean_ctor_get(v___x_728_, 0);
v_isSharedCheck_754_ = !lean_is_exclusive(v___x_728_);
if (v_isSharedCheck_754_ == 0)
{
v___x_740_ = v___x_728_;
v_isShared_741_ = v_isSharedCheck_754_;
goto v_resetjp_739_;
}
else
{
lean_inc(v_a_738_);
lean_dec(v___x_728_);
v___x_740_ = lean_box(0);
v_isShared_741_ = v_isSharedCheck_754_;
goto v_resetjp_739_;
}
v_resetjp_739_:
{
uint8_t v___x_742_; 
v___x_742_ = l_Lean_Exception_isInterrupt(v_a_738_);
if (v___x_742_ == 0)
{
uint8_t v___x_743_; 
lean_inc(v_a_738_);
v___x_743_ = l_Lean_Exception_isRuntime(v_a_738_);
if (v___x_743_ == 0)
{
lean_object* v___x_744_; lean_object* v___x_746_; 
lean_dec(v_a_738_);
v___x_744_ = lean_box(0);
if (v_isShared_741_ == 0)
{
lean_ctor_set_tag(v___x_740_, 0);
lean_ctor_set(v___x_740_, 0, v___x_744_);
v___x_746_ = v___x_740_;
goto v_reusejp_745_;
}
else
{
lean_object* v_reuseFailAlloc_747_; 
v_reuseFailAlloc_747_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_747_, 0, v___x_744_);
v___x_746_ = v_reuseFailAlloc_747_;
goto v_reusejp_745_;
}
v_reusejp_745_:
{
return v___x_746_;
}
}
else
{
lean_object* v___x_749_; 
if (v_isShared_741_ == 0)
{
v___x_749_ = v___x_740_;
goto v_reusejp_748_;
}
else
{
lean_object* v_reuseFailAlloc_750_; 
v_reuseFailAlloc_750_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_750_, 0, v_a_738_);
v___x_749_ = v_reuseFailAlloc_750_;
goto v_reusejp_748_;
}
v_reusejp_748_:
{
return v___x_749_;
}
}
}
else
{
lean_object* v___x_752_; 
if (v_isShared_741_ == 0)
{
v___x_752_ = v___x_740_;
goto v_reusejp_751_;
}
else
{
lean_object* v_reuseFailAlloc_753_; 
v_reuseFailAlloc_753_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_753_, 0, v_a_738_);
v___x_752_ = v_reuseFailAlloc_753_;
goto v_reusejp_751_;
}
v_reusejp_751_:
{
return v___x_752_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_MatcherApp_addArg_x3f___boxed(lean_object* v_matcherApp_755_, lean_object* v_e_756_, lean_object* v_a_757_, lean_object* v_a_758_, lean_object* v_a_759_, lean_object* v_a_760_, lean_object* v_a_761_){
_start:
{
lean_object* v_res_762_; 
v_res_762_ = l_Lean_Meta_MatcherApp_addArg_x3f(v_matcherApp_755_, v_e_756_, v_a_757_, v_a_758_, v_a_759_, v_a_760_);
lean_dec(v_a_760_);
lean_dec_ref(v_a_759_);
lean_dec(v_a_758_);
lean_dec_ref(v_a_757_);
return v_res_762_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_forallBoundedTelescope___at___00Lean_Meta_MatcherApp_refineThrough_spec__1___redArg(lean_object* v_type_763_, lean_object* v_maxFVars_x3f_764_, lean_object* v_k_765_, uint8_t v_cleanupAnnotations_766_, uint8_t v_whnfType_767_, lean_object* v___y_768_, lean_object* v___y_769_, lean_object* v___y_770_, lean_object* v___y_771_){
_start:
{
lean_object* v___f_773_; lean_object* v___x_774_; 
v___f_773_ = lean_alloc_closure((void*)(l_Lean_Meta_lambdaBoundedTelescope___at___00__private_Lean_Meta_Match_MatcherApp_Transform_0__Lean_Meta_MatcherApp_updateAlts_spec__1___redArg___lam__0___boxed), 8, 1);
lean_closure_set(v___f_773_, 0, v_k_765_);
v___x_774_ = l___private_Lean_Meta_Basic_0__Lean_Meta_forallTelescopeReducingAux(lean_box(0), v_type_763_, v_maxFVars_x3f_764_, v___f_773_, v_cleanupAnnotations_766_, v_whnfType_767_, v___y_768_, v___y_769_, v___y_770_, v___y_771_);
if (lean_obj_tag(v___x_774_) == 0)
{
lean_object* v_a_775_; lean_object* v___x_777_; uint8_t v_isShared_778_; uint8_t v_isSharedCheck_782_; 
v_a_775_ = lean_ctor_get(v___x_774_, 0);
v_isSharedCheck_782_ = !lean_is_exclusive(v___x_774_);
if (v_isSharedCheck_782_ == 0)
{
v___x_777_ = v___x_774_;
v_isShared_778_ = v_isSharedCheck_782_;
goto v_resetjp_776_;
}
else
{
lean_inc(v_a_775_);
lean_dec(v___x_774_);
v___x_777_ = lean_box(0);
v_isShared_778_ = v_isSharedCheck_782_;
goto v_resetjp_776_;
}
v_resetjp_776_:
{
lean_object* v___x_780_; 
if (v_isShared_778_ == 0)
{
v___x_780_ = v___x_777_;
goto v_reusejp_779_;
}
else
{
lean_object* v_reuseFailAlloc_781_; 
v_reuseFailAlloc_781_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_781_, 0, v_a_775_);
v___x_780_ = v_reuseFailAlloc_781_;
goto v_reusejp_779_;
}
v_reusejp_779_:
{
return v___x_780_;
}
}
}
else
{
lean_object* v_a_783_; lean_object* v___x_785_; uint8_t v_isShared_786_; uint8_t v_isSharedCheck_790_; 
v_a_783_ = lean_ctor_get(v___x_774_, 0);
v_isSharedCheck_790_ = !lean_is_exclusive(v___x_774_);
if (v_isSharedCheck_790_ == 0)
{
v___x_785_ = v___x_774_;
v_isShared_786_ = v_isSharedCheck_790_;
goto v_resetjp_784_;
}
else
{
lean_inc(v_a_783_);
lean_dec(v___x_774_);
v___x_785_ = lean_box(0);
v_isShared_786_ = v_isSharedCheck_790_;
goto v_resetjp_784_;
}
v_resetjp_784_:
{
lean_object* v___x_788_; 
if (v_isShared_786_ == 0)
{
v___x_788_ = v___x_785_;
goto v_reusejp_787_;
}
else
{
lean_object* v_reuseFailAlloc_789_; 
v_reuseFailAlloc_789_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_789_, 0, v_a_783_);
v___x_788_ = v_reuseFailAlloc_789_;
goto v_reusejp_787_;
}
v_reusejp_787_:
{
return v___x_788_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_forallBoundedTelescope___at___00Lean_Meta_MatcherApp_refineThrough_spec__1___redArg___boxed(lean_object* v_type_791_, lean_object* v_maxFVars_x3f_792_, lean_object* v_k_793_, lean_object* v_cleanupAnnotations_794_, lean_object* v_whnfType_795_, lean_object* v___y_796_, lean_object* v___y_797_, lean_object* v___y_798_, lean_object* v___y_799_, lean_object* v___y_800_){
_start:
{
uint8_t v_cleanupAnnotations_boxed_801_; uint8_t v_whnfType_boxed_802_; lean_object* v_res_803_; 
v_cleanupAnnotations_boxed_801_ = lean_unbox(v_cleanupAnnotations_794_);
v_whnfType_boxed_802_ = lean_unbox(v_whnfType_795_);
v_res_803_ = l_Lean_Meta_forallBoundedTelescope___at___00Lean_Meta_MatcherApp_refineThrough_spec__1___redArg(v_type_791_, v_maxFVars_x3f_792_, v_k_793_, v_cleanupAnnotations_boxed_801_, v_whnfType_boxed_802_, v___y_796_, v___y_797_, v___y_798_, v___y_799_);
lean_dec(v___y_799_);
lean_dec_ref(v___y_798_);
lean_dec(v___y_797_);
lean_dec_ref(v___y_796_);
return v_res_803_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_forallBoundedTelescope___at___00Lean_Meta_MatcherApp_refineThrough_spec__1(lean_object* v_00_u03b1_804_, lean_object* v_type_805_, lean_object* v_maxFVars_x3f_806_, lean_object* v_k_807_, uint8_t v_cleanupAnnotations_808_, uint8_t v_whnfType_809_, lean_object* v___y_810_, lean_object* v___y_811_, lean_object* v___y_812_, lean_object* v___y_813_){
_start:
{
lean_object* v___x_815_; 
v___x_815_ = l_Lean_Meta_forallBoundedTelescope___at___00Lean_Meta_MatcherApp_refineThrough_spec__1___redArg(v_type_805_, v_maxFVars_x3f_806_, v_k_807_, v_cleanupAnnotations_808_, v_whnfType_809_, v___y_810_, v___y_811_, v___y_812_, v___y_813_);
return v___x_815_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_forallBoundedTelescope___at___00Lean_Meta_MatcherApp_refineThrough_spec__1___boxed(lean_object* v_00_u03b1_816_, lean_object* v_type_817_, lean_object* v_maxFVars_x3f_818_, lean_object* v_k_819_, lean_object* v_cleanupAnnotations_820_, lean_object* v_whnfType_821_, lean_object* v___y_822_, lean_object* v___y_823_, lean_object* v___y_824_, lean_object* v___y_825_, lean_object* v___y_826_){
_start:
{
uint8_t v_cleanupAnnotations_boxed_827_; uint8_t v_whnfType_boxed_828_; lean_object* v_res_829_; 
v_cleanupAnnotations_boxed_827_ = lean_unbox(v_cleanupAnnotations_820_);
v_whnfType_boxed_828_ = lean_unbox(v_whnfType_821_);
v_res_829_ = l_Lean_Meta_forallBoundedTelescope___at___00Lean_Meta_MatcherApp_refineThrough_spec__1(v_00_u03b1_816_, v_type_817_, v_maxFVars_x3f_818_, v_k_819_, v_cleanupAnnotations_boxed_827_, v_whnfType_boxed_828_, v___y_822_, v___y_823_, v___y_824_, v___y_825_);
lean_dec(v___y_825_);
lean_dec_ref(v___y_824_);
lean_dec(v___y_823_);
lean_dec_ref(v___y_822_);
return v_res_829_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_forallTelescope___at___00Lean_Meta_MatcherApp_refineThrough_spec__4___redArg(lean_object* v_type_830_, lean_object* v_k_831_, uint8_t v_cleanupAnnotations_832_, lean_object* v___y_833_, lean_object* v___y_834_, lean_object* v___y_835_, lean_object* v___y_836_){
_start:
{
lean_object* v___f_838_; uint8_t v___x_839_; lean_object* v___x_840_; lean_object* v___x_841_; 
v___f_838_ = lean_alloc_closure((void*)(l_Lean_Meta_lambdaBoundedTelescope___at___00__private_Lean_Meta_Match_MatcherApp_Transform_0__Lean_Meta_MatcherApp_updateAlts_spec__1___redArg___lam__0___boxed), 8, 1);
lean_closure_set(v___f_838_, 0, v_k_831_);
v___x_839_ = 0;
v___x_840_ = lean_box(0);
v___x_841_ = l___private_Lean_Meta_Basic_0__Lean_Meta_forallTelescopeReducingAuxAux(lean_box(0), v___x_839_, v___x_840_, v_type_830_, v___f_838_, v_cleanupAnnotations_832_, v___x_839_, v___y_833_, v___y_834_, v___y_835_, v___y_836_);
if (lean_obj_tag(v___x_841_) == 0)
{
lean_object* v_a_842_; lean_object* v___x_844_; uint8_t v_isShared_845_; uint8_t v_isSharedCheck_849_; 
v_a_842_ = lean_ctor_get(v___x_841_, 0);
v_isSharedCheck_849_ = !lean_is_exclusive(v___x_841_);
if (v_isSharedCheck_849_ == 0)
{
v___x_844_ = v___x_841_;
v_isShared_845_ = v_isSharedCheck_849_;
goto v_resetjp_843_;
}
else
{
lean_inc(v_a_842_);
lean_dec(v___x_841_);
v___x_844_ = lean_box(0);
v_isShared_845_ = v_isSharedCheck_849_;
goto v_resetjp_843_;
}
v_resetjp_843_:
{
lean_object* v___x_847_; 
if (v_isShared_845_ == 0)
{
v___x_847_ = v___x_844_;
goto v_reusejp_846_;
}
else
{
lean_object* v_reuseFailAlloc_848_; 
v_reuseFailAlloc_848_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_848_, 0, v_a_842_);
v___x_847_ = v_reuseFailAlloc_848_;
goto v_reusejp_846_;
}
v_reusejp_846_:
{
return v___x_847_;
}
}
}
else
{
lean_object* v_a_850_; lean_object* v___x_852_; uint8_t v_isShared_853_; uint8_t v_isSharedCheck_857_; 
v_a_850_ = lean_ctor_get(v___x_841_, 0);
v_isSharedCheck_857_ = !lean_is_exclusive(v___x_841_);
if (v_isSharedCheck_857_ == 0)
{
v___x_852_ = v___x_841_;
v_isShared_853_ = v_isSharedCheck_857_;
goto v_resetjp_851_;
}
else
{
lean_inc(v_a_850_);
lean_dec(v___x_841_);
v___x_852_ = lean_box(0);
v_isShared_853_ = v_isSharedCheck_857_;
goto v_resetjp_851_;
}
v_resetjp_851_:
{
lean_object* v___x_855_; 
if (v_isShared_853_ == 0)
{
v___x_855_ = v___x_852_;
goto v_reusejp_854_;
}
else
{
lean_object* v_reuseFailAlloc_856_; 
v_reuseFailAlloc_856_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_856_, 0, v_a_850_);
v___x_855_ = v_reuseFailAlloc_856_;
goto v_reusejp_854_;
}
v_reusejp_854_:
{
return v___x_855_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_forallTelescope___at___00Lean_Meta_MatcherApp_refineThrough_spec__4___redArg___boxed(lean_object* v_type_858_, lean_object* v_k_859_, lean_object* v_cleanupAnnotations_860_, lean_object* v___y_861_, lean_object* v___y_862_, lean_object* v___y_863_, lean_object* v___y_864_, lean_object* v___y_865_){
_start:
{
uint8_t v_cleanupAnnotations_boxed_866_; lean_object* v_res_867_; 
v_cleanupAnnotations_boxed_866_ = lean_unbox(v_cleanupAnnotations_860_);
v_res_867_ = l_Lean_Meta_forallTelescope___at___00Lean_Meta_MatcherApp_refineThrough_spec__4___redArg(v_type_858_, v_k_859_, v_cleanupAnnotations_boxed_866_, v___y_861_, v___y_862_, v___y_863_, v___y_864_);
lean_dec(v___y_864_);
lean_dec_ref(v___y_863_);
lean_dec(v___y_862_);
lean_dec_ref(v___y_861_);
return v_res_867_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_forallTelescope___at___00Lean_Meta_MatcherApp_refineThrough_spec__4(lean_object* v_00_u03b1_868_, lean_object* v_type_869_, lean_object* v_k_870_, uint8_t v_cleanupAnnotations_871_, lean_object* v___y_872_, lean_object* v___y_873_, lean_object* v___y_874_, lean_object* v___y_875_){
_start:
{
lean_object* v___x_877_; 
v___x_877_ = l_Lean_Meta_forallTelescope___at___00Lean_Meta_MatcherApp_refineThrough_spec__4___redArg(v_type_869_, v_k_870_, v_cleanupAnnotations_871_, v___y_872_, v___y_873_, v___y_874_, v___y_875_);
return v___x_877_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_forallTelescope___at___00Lean_Meta_MatcherApp_refineThrough_spec__4___boxed(lean_object* v_00_u03b1_878_, lean_object* v_type_879_, lean_object* v_k_880_, lean_object* v_cleanupAnnotations_881_, lean_object* v___y_882_, lean_object* v___y_883_, lean_object* v___y_884_, lean_object* v___y_885_, lean_object* v___y_886_){
_start:
{
uint8_t v_cleanupAnnotations_boxed_887_; lean_object* v_res_888_; 
v_cleanupAnnotations_boxed_887_ = lean_unbox(v_cleanupAnnotations_881_);
v_res_888_ = l_Lean_Meta_forallTelescope___at___00Lean_Meta_MatcherApp_refineThrough_spec__4(v_00_u03b1_878_, v_type_879_, v_k_880_, v_cleanupAnnotations_boxed_887_, v___y_882_, v___y_883_, v___y_884_, v___y_885_);
lean_dec(v___y_885_);
lean_dec_ref(v___y_884_);
lean_dec(v___y_883_);
lean_dec_ref(v___y_882_);
return v_res_888_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_MatcherApp_refineThrough_spec__2(size_t v_sz_889_, size_t v_i_890_, lean_object* v_bs_891_, lean_object* v___y_892_, lean_object* v___y_893_, lean_object* v___y_894_, lean_object* v___y_895_){
_start:
{
uint8_t v___x_897_; 
v___x_897_ = lean_usize_dec_lt(v_i_890_, v_sz_889_);
if (v___x_897_ == 0)
{
lean_object* v___x_898_; 
v___x_898_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_898_, 0, v_bs_891_);
return v___x_898_;
}
else
{
lean_object* v_v_899_; lean_object* v___x_900_; lean_object* v_bs_x27_901_; lean_object* v___x_902_; 
v_v_899_ = lean_array_uget(v_bs_891_, v_i_890_);
v___x_900_ = lean_unsigned_to_nat(0u);
v_bs_x27_901_ = lean_array_uset(v_bs_891_, v_i_890_, v___x_900_);
lean_inc(v___y_895_);
lean_inc_ref(v___y_894_);
lean_inc(v___y_893_);
lean_inc_ref(v___y_892_);
v___x_902_ = lean_infer_type(v_v_899_, v___y_892_, v___y_893_, v___y_894_, v___y_895_);
if (lean_obj_tag(v___x_902_) == 0)
{
lean_object* v_a_903_; size_t v___x_904_; size_t v___x_905_; lean_object* v___x_906_; 
v_a_903_ = lean_ctor_get(v___x_902_, 0);
lean_inc(v_a_903_);
lean_dec_ref_known(v___x_902_, 1);
v___x_904_ = ((size_t)1ULL);
v___x_905_ = lean_usize_add(v_i_890_, v___x_904_);
v___x_906_ = lean_array_uset(v_bs_x27_901_, v_i_890_, v_a_903_);
v_i_890_ = v___x_905_;
v_bs_891_ = v___x_906_;
goto _start;
}
else
{
lean_object* v_a_908_; lean_object* v___x_910_; uint8_t v_isShared_911_; uint8_t v_isSharedCheck_915_; 
lean_dec_ref(v_bs_x27_901_);
v_a_908_ = lean_ctor_get(v___x_902_, 0);
v_isSharedCheck_915_ = !lean_is_exclusive(v___x_902_);
if (v_isSharedCheck_915_ == 0)
{
v___x_910_ = v___x_902_;
v_isShared_911_ = v_isSharedCheck_915_;
goto v_resetjp_909_;
}
else
{
lean_inc(v_a_908_);
lean_dec(v___x_902_);
v___x_910_ = lean_box(0);
v_isShared_911_ = v_isSharedCheck_915_;
goto v_resetjp_909_;
}
v_resetjp_909_:
{
lean_object* v___x_913_; 
if (v_isShared_911_ == 0)
{
v___x_913_ = v___x_910_;
goto v_reusejp_912_;
}
else
{
lean_object* v_reuseFailAlloc_914_; 
v_reuseFailAlloc_914_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_914_, 0, v_a_908_);
v___x_913_ = v_reuseFailAlloc_914_;
goto v_reusejp_912_;
}
v_reusejp_912_:
{
return v___x_913_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_MatcherApp_refineThrough_spec__2___boxed(lean_object* v_sz_916_, lean_object* v_i_917_, lean_object* v_bs_918_, lean_object* v___y_919_, lean_object* v___y_920_, lean_object* v___y_921_, lean_object* v___y_922_, lean_object* v___y_923_){
_start:
{
size_t v_sz_boxed_924_; size_t v_i_boxed_925_; lean_object* v_res_926_; 
v_sz_boxed_924_ = lean_unbox_usize(v_sz_916_);
lean_dec(v_sz_916_);
v_i_boxed_925_ = lean_unbox_usize(v_i_917_);
lean_dec(v_i_917_);
v_res_926_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_MatcherApp_refineThrough_spec__2(v_sz_boxed_924_, v_i_boxed_925_, v_bs_918_, v___y_919_, v___y_920_, v___y_921_, v___y_922_);
lean_dec(v___y_922_);
lean_dec_ref(v___y_921_);
lean_dec(v___y_920_);
lean_dec_ref(v___y_919_);
return v_res_926_;
}
}
static lean_object* _init_l_Array_zipWithMAux___at___00Lean_Meta_MatcherApp_refineThrough_spec__3___lam__0___closed__1(void){
_start:
{
lean_object* v___x_928_; lean_object* v___x_929_; 
v___x_928_ = ((lean_object*)(l_Array_zipWithMAux___at___00Lean_Meta_MatcherApp_refineThrough_spec__3___lam__0___closed__0));
v___x_929_ = l_Lean_stringToMessageData(v___x_928_);
return v___x_929_;
}
}
LEAN_EXPORT lean_object* l_Array_zipWithMAux___at___00Lean_Meta_MatcherApp_refineThrough_spec__3___lam__0(uint8_t v___x_930_, uint8_t v___x_931_, uint8_t v___x_932_, lean_object* v_a_933_, lean_object* v_fvs_934_, lean_object* v_body_935_, lean_object* v___y_936_, lean_object* v___y_937_, lean_object* v___y_938_, lean_object* v___y_939_){
_start:
{
lean_object* v___x_949_; uint8_t v___x_950_; 
v___x_949_ = lean_array_get_size(v_fvs_934_);
v___x_950_ = lean_nat_dec_eq(v___x_949_, v_a_933_);
if (v___x_950_ == 0)
{
lean_object* v___x_951_; lean_object* v___x_952_; lean_object* v___x_953_; lean_object* v___x_954_; lean_object* v___x_955_; lean_object* v___x_956_; lean_object* v___x_957_; lean_object* v___x_958_; lean_object* v_a_959_; lean_object* v___x_961_; uint8_t v_isShared_962_; uint8_t v_isSharedCheck_966_; 
v___x_951_ = lean_obj_once(&l_Array_zipWithMAux___at___00Lean_Meta_MatcherApp_refineThrough_spec__3___lam__0___closed__1, &l_Array_zipWithMAux___at___00Lean_Meta_MatcherApp_refineThrough_spec__3___lam__0___closed__1_once, _init_l_Array_zipWithMAux___at___00Lean_Meta_MatcherApp_refineThrough_spec__3___lam__0___closed__1);
v___x_952_ = l_Nat_reprFast(v_a_933_);
v___x_953_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_953_, 0, v___x_952_);
v___x_954_ = l_Lean_MessageData_ofFormat(v___x_953_);
v___x_955_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_955_, 0, v___x_951_);
lean_ctor_set(v___x_955_, 1, v___x_954_);
v___x_956_ = lean_obj_once(&l_Lean_Meta_MatcherApp_addArg___lam__0___closed__5, &l_Lean_Meta_MatcherApp_addArg___lam__0___closed__5_once, _init_l_Lean_Meta_MatcherApp_addArg___lam__0___closed__5);
v___x_957_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_957_, 0, v___x_955_);
lean_ctor_set(v___x_957_, 1, v___x_956_);
v___x_958_ = l_Lean_throwError___at___00__private_Lean_Meta_Match_MatcherApp_Transform_0__Lean_Meta_MatcherApp_updateAlts_spec__0___redArg(v___x_957_, v___y_936_, v___y_937_, v___y_938_, v___y_939_);
v_a_959_ = lean_ctor_get(v___x_958_, 0);
v_isSharedCheck_966_ = !lean_is_exclusive(v___x_958_);
if (v_isSharedCheck_966_ == 0)
{
v___x_961_ = v___x_958_;
v_isShared_962_ = v_isSharedCheck_966_;
goto v_resetjp_960_;
}
else
{
lean_inc(v_a_959_);
lean_dec(v___x_958_);
v___x_961_ = lean_box(0);
v_isShared_962_ = v_isSharedCheck_966_;
goto v_resetjp_960_;
}
v_resetjp_960_:
{
lean_object* v___x_964_; 
if (v_isShared_962_ == 0)
{
v___x_964_ = v___x_961_;
goto v_reusejp_963_;
}
else
{
lean_object* v_reuseFailAlloc_965_; 
v_reuseFailAlloc_965_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_965_, 0, v_a_959_);
v___x_964_ = v_reuseFailAlloc_965_;
goto v_reusejp_963_;
}
v_reusejp_963_:
{
return v___x_964_;
}
}
}
else
{
goto v___jp_941_;
}
v___jp_941_:
{
lean_object* v___x_942_; lean_object* v___x_943_; lean_object* v___x_944_; lean_object* v___x_945_; lean_object* v___x_946_; lean_object* v___x_947_; lean_object* v___x_948_; 
v___x_942_ = lean_unsigned_to_nat(2u);
v___x_943_ = l_Lean_Expr_getAppNumArgs(v_body_935_);
v___x_944_ = lean_nat_sub(v___x_943_, v___x_942_);
lean_dec(v___x_943_);
v___x_945_ = lean_unsigned_to_nat(1u);
v___x_946_ = lean_nat_sub(v___x_944_, v___x_945_);
lean_dec(v___x_944_);
v___x_947_ = l_Lean_Expr_getRevArg_x21(v_body_935_, v___x_946_);
v___x_948_ = l_Lean_Meta_mkLambdaFVars(v_fvs_934_, v___x_947_, v___x_930_, v___x_931_, v___x_930_, v___x_931_, v___x_932_, v___y_936_, v___y_937_, v___y_938_, v___y_939_);
return v___x_948_;
}
}
}
LEAN_EXPORT lean_object* l_Array_zipWithMAux___at___00Lean_Meta_MatcherApp_refineThrough_spec__3___lam__0___boxed(lean_object* v___x_967_, lean_object* v___x_968_, lean_object* v___x_969_, lean_object* v_a_970_, lean_object* v_fvs_971_, lean_object* v_body_972_, lean_object* v___y_973_, lean_object* v___y_974_, lean_object* v___y_975_, lean_object* v___y_976_, lean_object* v___y_977_){
_start:
{
uint8_t v___x_4175__boxed_978_; uint8_t v___x_4176__boxed_979_; uint8_t v___x_4177__boxed_980_; lean_object* v_res_981_; 
v___x_4175__boxed_978_ = lean_unbox(v___x_967_);
v___x_4176__boxed_979_ = lean_unbox(v___x_968_);
v___x_4177__boxed_980_ = lean_unbox(v___x_969_);
v_res_981_ = l_Array_zipWithMAux___at___00Lean_Meta_MatcherApp_refineThrough_spec__3___lam__0(v___x_4175__boxed_978_, v___x_4176__boxed_979_, v___x_4177__boxed_980_, v_a_970_, v_fvs_971_, v_body_972_, v___y_973_, v___y_974_, v___y_975_, v___y_976_);
lean_dec(v___y_976_);
lean_dec_ref(v___y_975_);
lean_dec(v___y_974_);
lean_dec_ref(v___y_973_);
lean_dec_ref(v_body_972_);
lean_dec_ref(v_fvs_971_);
lean_dec(v_a_970_);
return v_res_981_;
}
}
LEAN_EXPORT lean_object* l_Array_zipWithMAux___at___00Lean_Meta_MatcherApp_refineThrough_spec__3(lean_object* v_as_982_, lean_object* v_bs_983_, lean_object* v_i_984_, lean_object* v_cs_985_, lean_object* v___y_986_, lean_object* v___y_987_, lean_object* v___y_988_, lean_object* v___y_989_){
_start:
{
lean_object* v___x_991_; uint8_t v___x_992_; 
v___x_991_ = lean_array_get_size(v_as_982_);
v___x_992_ = lean_nat_dec_lt(v_i_984_, v___x_991_);
if (v___x_992_ == 0)
{
lean_object* v___x_993_; 
lean_dec(v_i_984_);
v___x_993_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_993_, 0, v_cs_985_);
return v___x_993_;
}
else
{
lean_object* v___x_994_; uint8_t v___x_995_; 
v___x_994_ = lean_array_get_size(v_bs_983_);
v___x_995_ = lean_nat_dec_lt(v_i_984_, v___x_994_);
if (v___x_995_ == 0)
{
lean_object* v___x_996_; 
lean_dec(v_i_984_);
v___x_996_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_996_, 0, v_cs_985_);
return v___x_996_;
}
else
{
uint8_t v___x_997_; uint8_t v___x_998_; lean_object* v_a_999_; lean_object* v___x_1000_; lean_object* v___x_1001_; lean_object* v___x_1002_; lean_object* v___f_1003_; lean_object* v_b_1004_; lean_object* v___x_1005_; lean_object* v___x_1006_; 
v___x_997_ = 0;
v___x_998_ = 1;
v_a_999_ = lean_array_fget_borrowed(v_as_982_, v_i_984_);
v___x_1000_ = lean_box(v___x_997_);
v___x_1001_ = lean_box(v___x_995_);
v___x_1002_ = lean_box(v___x_998_);
lean_inc_n(v_a_999_, 2);
v___f_1003_ = lean_alloc_closure((void*)(l_Array_zipWithMAux___at___00Lean_Meta_MatcherApp_refineThrough_spec__3___lam__0___boxed), 11, 4);
lean_closure_set(v___f_1003_, 0, v___x_1000_);
lean_closure_set(v___f_1003_, 1, v___x_1001_);
lean_closure_set(v___f_1003_, 2, v___x_1002_);
lean_closure_set(v___f_1003_, 3, v_a_999_);
v_b_1004_ = lean_array_fget_borrowed(v_bs_983_, v_i_984_);
v___x_1005_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1005_, 0, v_a_999_);
lean_inc(v_b_1004_);
v___x_1006_ = l_Lean_Meta_forallBoundedTelescope___at___00Lean_Meta_MatcherApp_refineThrough_spec__1___redArg(v_b_1004_, v___x_1005_, v___f_1003_, v___x_997_, v___x_997_, v___y_986_, v___y_987_, v___y_988_, v___y_989_);
if (lean_obj_tag(v___x_1006_) == 0)
{
lean_object* v_a_1007_; lean_object* v___x_1008_; lean_object* v___x_1009_; lean_object* v___x_1010_; 
v_a_1007_ = lean_ctor_get(v___x_1006_, 0);
lean_inc(v_a_1007_);
lean_dec_ref_known(v___x_1006_, 1);
v___x_1008_ = lean_unsigned_to_nat(1u);
v___x_1009_ = lean_nat_add(v_i_984_, v___x_1008_);
lean_dec(v_i_984_);
v___x_1010_ = lean_array_push(v_cs_985_, v_a_1007_);
v_i_984_ = v___x_1009_;
v_cs_985_ = v___x_1010_;
goto _start;
}
else
{
lean_object* v_a_1012_; lean_object* v___x_1014_; uint8_t v_isShared_1015_; uint8_t v_isSharedCheck_1019_; 
lean_dec_ref(v_cs_985_);
lean_dec(v_i_984_);
v_a_1012_ = lean_ctor_get(v___x_1006_, 0);
v_isSharedCheck_1019_ = !lean_is_exclusive(v___x_1006_);
if (v_isSharedCheck_1019_ == 0)
{
v___x_1014_ = v___x_1006_;
v_isShared_1015_ = v_isSharedCheck_1019_;
goto v_resetjp_1013_;
}
else
{
lean_inc(v_a_1012_);
lean_dec(v___x_1006_);
v___x_1014_ = lean_box(0);
v_isShared_1015_ = v_isSharedCheck_1019_;
goto v_resetjp_1013_;
}
v_resetjp_1013_:
{
lean_object* v___x_1017_; 
if (v_isShared_1015_ == 0)
{
v___x_1017_ = v___x_1014_;
goto v_reusejp_1016_;
}
else
{
lean_object* v_reuseFailAlloc_1018_; 
v_reuseFailAlloc_1018_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1018_, 0, v_a_1012_);
v___x_1017_ = v_reuseFailAlloc_1018_;
goto v_reusejp_1016_;
}
v_reusejp_1016_:
{
return v___x_1017_;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Array_zipWithMAux___at___00Lean_Meta_MatcherApp_refineThrough_spec__3___boxed(lean_object* v_as_1020_, lean_object* v_bs_1021_, lean_object* v_i_1022_, lean_object* v_cs_1023_, lean_object* v___y_1024_, lean_object* v___y_1025_, lean_object* v___y_1026_, lean_object* v___y_1027_, lean_object* v___y_1028_){
_start:
{
lean_object* v_res_1029_; 
v_res_1029_ = l_Array_zipWithMAux___at___00Lean_Meta_MatcherApp_refineThrough_spec__3(v_as_1020_, v_bs_1021_, v_i_1022_, v_cs_1023_, v___y_1024_, v___y_1025_, v___y_1026_, v___y_1027_);
lean_dec(v___y_1027_);
lean_dec_ref(v___y_1026_);
lean_dec(v___y_1025_);
lean_dec_ref(v___y_1024_);
lean_dec_ref(v_bs_1021_);
lean_dec_ref(v_as_1020_);
return v_res_1029_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_MatcherApp_refineThrough___lam__0(lean_object* v_matcherApp_1032_, lean_object* v_altAuxs_1033_, lean_object* v_x_1034_, lean_object* v___y_1035_, lean_object* v___y_1036_, lean_object* v___y_1037_, lean_object* v___y_1038_){
_start:
{
size_t v_sz_1040_; size_t v___x_1041_; lean_object* v___x_1042_; 
v_sz_1040_ = lean_array_size(v_altAuxs_1033_);
v___x_1041_ = ((size_t)0ULL);
v___x_1042_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_MatcherApp_refineThrough_spec__2(v_sz_1040_, v___x_1041_, v_altAuxs_1033_, v___y_1035_, v___y_1036_, v___y_1037_, v___y_1038_);
if (lean_obj_tag(v___x_1042_) == 0)
{
lean_object* v_a_1043_; lean_object* v___x_1044_; lean_object* v___x_1045_; lean_object* v___x_1046_; lean_object* v___x_1047_; 
v_a_1043_ = lean_ctor_get(v___x_1042_, 0);
lean_inc(v_a_1043_);
lean_dec_ref_known(v___x_1042_, 1);
v___x_1044_ = l_Lean_Meta_MatcherApp_altNumParams(v_matcherApp_1032_);
v___x_1045_ = lean_unsigned_to_nat(0u);
v___x_1046_ = ((lean_object*)(l_Lean_Meta_MatcherApp_refineThrough___lam__0___closed__0));
v___x_1047_ = l_Array_zipWithMAux___at___00Lean_Meta_MatcherApp_refineThrough_spec__3(v___x_1044_, v_a_1043_, v___x_1045_, v___x_1046_, v___y_1035_, v___y_1036_, v___y_1037_, v___y_1038_);
lean_dec(v_a_1043_);
lean_dec_ref(v___x_1044_);
return v___x_1047_;
}
else
{
lean_dec_ref(v_matcherApp_1032_);
return v___x_1042_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_MatcherApp_refineThrough___lam__0___boxed(lean_object* v_matcherApp_1048_, lean_object* v_altAuxs_1049_, lean_object* v_x_1050_, lean_object* v___y_1051_, lean_object* v___y_1052_, lean_object* v___y_1053_, lean_object* v___y_1054_, lean_object* v___y_1055_){
_start:
{
lean_object* v_res_1056_; 
v_res_1056_ = l_Lean_Meta_MatcherApp_refineThrough___lam__0(v_matcherApp_1048_, v_altAuxs_1049_, v_x_1050_, v___y_1051_, v___y_1052_, v___y_1053_, v___y_1054_);
lean_dec(v___y_1054_);
lean_dec_ref(v___y_1053_);
lean_dec(v___y_1052_);
lean_dec_ref(v___y_1051_);
lean_dec_ref(v_x_1050_);
return v_res_1056_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Nat_Control_0__Nat_foldRevM_loop___at___00Lean_Meta_MatcherApp_refineThrough_spec__0___redArg(lean_object* v_motiveArgs_1057_, lean_object* v___x_1058_, lean_object* v_i_1059_, lean_object* v_a_1060_, lean_object* v___y_1061_, lean_object* v___y_1062_, lean_object* v___y_1063_, lean_object* v___y_1064_){
_start:
{
lean_object* v_zero_1066_; uint8_t v_isZero_1067_; 
v_zero_1066_ = lean_unsigned_to_nat(0u);
v_isZero_1067_ = lean_nat_dec_eq(v_i_1059_, v_zero_1066_);
if (v_isZero_1067_ == 1)
{
lean_object* v___x_1068_; 
lean_dec(v_i_1059_);
v___x_1068_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1068_, 0, v_a_1060_);
return v___x_1068_;
}
else
{
lean_object* v___x_1069_; lean_object* v_one_1070_; lean_object* v_n_1071_; lean_object* v_motiveArg_1072_; lean_object* v_discr_1073_; lean_object* v___x_1074_; lean_object* v___x_1075_; 
v___x_1069_ = l_Lean_instInhabitedExpr;
v_one_1070_ = lean_unsigned_to_nat(1u);
v_n_1071_ = lean_nat_sub(v_i_1059_, v_one_1070_);
lean_dec(v_i_1059_);
v_motiveArg_1072_ = lean_array_get_borrowed(v___x_1069_, v_motiveArgs_1057_, v_n_1071_);
v_discr_1073_ = lean_array_fget_borrowed(v___x_1058_, v_n_1071_);
v___x_1074_ = lean_box(0);
lean_inc(v_discr_1073_);
v___x_1075_ = l_Lean_Meta_kabstract(v_a_1060_, v_discr_1073_, v___x_1074_, v___y_1061_, v___y_1062_, v___y_1063_, v___y_1064_);
if (lean_obj_tag(v___x_1075_) == 0)
{
lean_object* v_a_1076_; lean_object* v___x_1077_; 
v_a_1076_ = lean_ctor_get(v___x_1075_, 0);
lean_inc(v_a_1076_);
lean_dec_ref_known(v___x_1075_, 1);
v___x_1077_ = lean_expr_instantiate1(v_a_1076_, v_motiveArg_1072_);
lean_dec(v_a_1076_);
v_i_1059_ = v_n_1071_;
v_a_1060_ = v___x_1077_;
goto _start;
}
else
{
lean_dec(v_n_1071_);
return v___x_1075_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Nat_Control_0__Nat_foldRevM_loop___at___00Lean_Meta_MatcherApp_refineThrough_spec__0___redArg___boxed(lean_object* v_motiveArgs_1079_, lean_object* v___x_1080_, lean_object* v_i_1081_, lean_object* v_a_1082_, lean_object* v___y_1083_, lean_object* v___y_1084_, lean_object* v___y_1085_, lean_object* v___y_1086_, lean_object* v___y_1087_){
_start:
{
lean_object* v_res_1088_; 
v_res_1088_ = l___private_Init_Data_Nat_Control_0__Nat_foldRevM_loop___at___00Lean_Meta_MatcherApp_refineThrough_spec__0___redArg(v_motiveArgs_1079_, v___x_1080_, v_i_1081_, v_a_1082_, v___y_1083_, v___y_1084_, v___y_1085_, v___y_1086_);
lean_dec(v___y_1086_);
lean_dec_ref(v___y_1085_);
lean_dec(v___y_1084_);
lean_dec_ref(v___y_1083_);
lean_dec_ref(v___x_1080_);
lean_dec_ref(v_motiveArgs_1079_);
return v_res_1088_;
}
}
static lean_object* _init_l_Lean_Meta_MatcherApp_refineThrough___lam__1___closed__1(void){
_start:
{
lean_object* v___x_1090_; lean_object* v___x_1091_; 
v___x_1090_ = ((lean_object*)(l_Lean_Meta_MatcherApp_refineThrough___lam__1___closed__0));
v___x_1091_ = l_Lean_stringToMessageData(v___x_1090_);
return v___x_1091_;
}
}
static lean_object* _init_l_Lean_Meta_MatcherApp_refineThrough___lam__1___closed__3(void){
_start:
{
lean_object* v___x_1093_; lean_object* v___x_1094_; 
v___x_1093_ = ((lean_object*)(l_Lean_Meta_MatcherApp_refineThrough___lam__1___closed__2));
v___x_1094_ = l_Lean_stringToMessageData(v___x_1093_);
return v___x_1094_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_MatcherApp_refineThrough___lam__1(lean_object* v___f_1095_, lean_object* v_discrs_1096_, lean_object* v_e_1097_, lean_object* v_toMatcherInfo_1098_, lean_object* v_params_1099_, lean_object* v_matcherName_1100_, lean_object* v_matcherLevels_1101_, lean_object* v_motiveArgs_1102_, lean_object* v___motiveBody_1103_, lean_object* v___y_1104_, lean_object* v___y_1105_, lean_object* v___y_1106_, lean_object* v___y_1107_){
_start:
{
uint8_t v___y_1110_; lean_object* v___y_1111_; lean_object* v___y_1112_; lean_object* v___y_1113_; lean_object* v___y_1114_; lean_object* v___y_1115_; lean_object* v___y_1116_; lean_object* v___y_1129_; lean_object* v___y_1130_; lean_object* v___y_1131_; lean_object* v___y_1132_; lean_object* v_matcherLevels_1133_; lean_object* v___y_1134_; lean_object* v___y_1135_; lean_object* v___y_1136_; lean_object* v___y_1137_; lean_object* v___y_1178_; lean_object* v___y_1179_; lean_object* v___y_1180_; lean_object* v___y_1181_; lean_object* v___x_1208_; lean_object* v___x_1209_; uint8_t v___x_1210_; 
v___x_1208_ = lean_array_get_size(v_motiveArgs_1102_);
v___x_1209_ = lean_array_get_size(v_discrs_1096_);
v___x_1210_ = lean_nat_dec_eq(v___x_1208_, v___x_1209_);
if (v___x_1210_ == 0)
{
lean_object* v___x_1211_; lean_object* v___x_1212_; lean_object* v___x_1213_; lean_object* v___x_1214_; lean_object* v___x_1215_; lean_object* v___x_1216_; lean_object* v___x_1217_; lean_object* v___x_1218_; lean_object* v_a_1219_; lean_object* v___x_1221_; uint8_t v_isShared_1222_; uint8_t v_isSharedCheck_1226_; 
lean_dec_ref(v_matcherLevels_1101_);
lean_dec(v_matcherName_1100_);
lean_dec_ref(v_e_1097_);
lean_dec_ref(v___f_1095_);
v___x_1211_ = lean_obj_once(&l_Lean_Meta_MatcherApp_refineThrough___lam__1___closed__3, &l_Lean_Meta_MatcherApp_refineThrough___lam__1___closed__3_once, _init_l_Lean_Meta_MatcherApp_refineThrough___lam__1___closed__3);
v___x_1212_ = l_Nat_reprFast(v___x_1209_);
v___x_1213_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_1213_, 0, v___x_1212_);
v___x_1214_ = l_Lean_MessageData_ofFormat(v___x_1213_);
v___x_1215_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_1215_, 0, v___x_1211_);
lean_ctor_set(v___x_1215_, 1, v___x_1214_);
v___x_1216_ = lean_obj_once(&l_Lean_Meta_MatcherApp_addArg___lam__0___closed__5, &l_Lean_Meta_MatcherApp_addArg___lam__0___closed__5_once, _init_l_Lean_Meta_MatcherApp_addArg___lam__0___closed__5);
v___x_1217_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_1217_, 0, v___x_1215_);
lean_ctor_set(v___x_1217_, 1, v___x_1216_);
v___x_1218_ = l_Lean_throwError___at___00__private_Lean_Meta_Match_MatcherApp_Transform_0__Lean_Meta_MatcherApp_updateAlts_spec__0___redArg(v___x_1217_, v___y_1104_, v___y_1105_, v___y_1106_, v___y_1107_);
v_a_1219_ = lean_ctor_get(v___x_1218_, 0);
v_isSharedCheck_1226_ = !lean_is_exclusive(v___x_1218_);
if (v_isSharedCheck_1226_ == 0)
{
v___x_1221_ = v___x_1218_;
v_isShared_1222_ = v_isSharedCheck_1226_;
goto v_resetjp_1220_;
}
else
{
lean_inc(v_a_1219_);
lean_dec(v___x_1218_);
v___x_1221_ = lean_box(0);
v_isShared_1222_ = v_isSharedCheck_1226_;
goto v_resetjp_1220_;
}
v_resetjp_1220_:
{
lean_object* v___x_1224_; 
if (v_isShared_1222_ == 0)
{
v___x_1224_ = v___x_1221_;
goto v_reusejp_1223_;
}
else
{
lean_object* v_reuseFailAlloc_1225_; 
v_reuseFailAlloc_1225_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1225_, 0, v_a_1219_);
v___x_1224_ = v_reuseFailAlloc_1225_;
goto v_reusejp_1223_;
}
v_reusejp_1223_:
{
return v___x_1224_;
}
}
}
else
{
v___y_1178_ = v___y_1104_;
v___y_1179_ = v___y_1105_;
v___y_1180_ = v___y_1106_;
v___y_1181_ = v___y_1107_;
goto v___jp_1177_;
}
v___jp_1109_:
{
lean_object* v___x_1117_; 
lean_inc(v___y_1116_);
lean_inc_ref(v___y_1115_);
lean_inc(v___y_1114_);
lean_inc_ref(v___y_1113_);
v___x_1117_ = lean_infer_type(v___y_1111_, v___y_1113_, v___y_1114_, v___y_1115_, v___y_1116_);
if (lean_obj_tag(v___x_1117_) == 0)
{
lean_object* v_a_1118_; lean_object* v___x_1119_; 
v_a_1118_ = lean_ctor_get(v___x_1117_, 0);
lean_inc(v_a_1118_);
lean_dec_ref_known(v___x_1117_, 1);
v___x_1119_ = l_Lean_Meta_forallTelescope___at___00Lean_Meta_MatcherApp_refineThrough_spec__4___redArg(v_a_1118_, v___y_1112_, v___y_1110_, v___y_1113_, v___y_1114_, v___y_1115_, v___y_1116_);
return v___x_1119_;
}
else
{
lean_object* v_a_1120_; lean_object* v___x_1122_; uint8_t v_isShared_1123_; uint8_t v_isSharedCheck_1127_; 
lean_dec_ref(v___y_1112_);
v_a_1120_ = lean_ctor_get(v___x_1117_, 0);
v_isSharedCheck_1127_ = !lean_is_exclusive(v___x_1117_);
if (v_isSharedCheck_1127_ == 0)
{
v___x_1122_ = v___x_1117_;
v_isShared_1123_ = v_isSharedCheck_1127_;
goto v_resetjp_1121_;
}
else
{
lean_inc(v_a_1120_);
lean_dec(v___x_1117_);
v___x_1122_ = lean_box(0);
v_isShared_1123_ = v_isSharedCheck_1127_;
goto v_resetjp_1121_;
}
v_resetjp_1121_:
{
lean_object* v___x_1125_; 
if (v_isShared_1123_ == 0)
{
v___x_1125_ = v___x_1122_;
goto v_reusejp_1124_;
}
else
{
lean_object* v_reuseFailAlloc_1126_; 
v_reuseFailAlloc_1126_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1126_, 0, v_a_1120_);
v___x_1125_ = v_reuseFailAlloc_1126_;
goto v_reusejp_1124_;
}
v_reusejp_1124_:
{
return v___x_1125_;
}
}
}
}
v___jp_1128_:
{
uint8_t v___x_1138_; uint8_t v___x_1139_; uint8_t v___x_1140_; lean_object* v___x_1141_; 
v___x_1138_ = 0;
v___x_1139_ = 1;
v___x_1140_ = 1;
v___x_1141_ = l_Lean_Meta_mkLambdaFVars(v_motiveArgs_1102_, v___y_1131_, v___x_1138_, v___x_1139_, v___x_1138_, v___x_1139_, v___x_1140_, v___y_1134_, v___y_1135_, v___y_1136_, v___y_1137_);
if (lean_obj_tag(v___x_1141_) == 0)
{
lean_object* v_a_1142_; lean_object* v___x_1143_; lean_object* v___x_1144_; lean_object* v___x_1145_; lean_object* v___x_1146_; lean_object* v___x_1147_; lean_object* v___x_1148_; 
v_a_1142_ = lean_ctor_get(v___x_1141_, 0);
lean_inc(v_a_1142_);
lean_dec_ref_known(v___x_1141_, 1);
v___x_1143_ = lean_array_to_list(v_matcherLevels_1133_);
v___x_1144_ = l_Lean_mkConst(v___y_1130_, v___x_1143_);
v___x_1145_ = l_Lean_mkAppN(v___x_1144_, v___y_1129_);
v___x_1146_ = l_Lean_Expr_app___override(v___x_1145_, v_a_1142_);
v___x_1147_ = l_Lean_mkAppN(v___x_1146_, v___y_1132_);
lean_inc_ref(v___x_1147_);
v___x_1148_ = l_Lean_Meta_isTypeCorrect(v___x_1147_, v___y_1134_, v___y_1135_, v___y_1136_, v___y_1137_);
if (lean_obj_tag(v___x_1148_) == 0)
{
lean_object* v_a_1149_; uint8_t v___x_1150_; 
v_a_1149_ = lean_ctor_get(v___x_1148_, 0);
lean_inc(v_a_1149_);
lean_dec_ref_known(v___x_1148_, 1);
v___x_1150_ = lean_unbox(v_a_1149_);
lean_dec(v_a_1149_);
if (v___x_1150_ == 0)
{
lean_object* v___x_1151_; lean_object* v___x_1152_; lean_object* v_a_1153_; lean_object* v___x_1155_; uint8_t v_isShared_1156_; uint8_t v_isSharedCheck_1160_; 
lean_dec_ref(v___x_1147_);
lean_dec_ref(v___f_1095_);
v___x_1151_ = lean_obj_once(&l_Lean_Meta_MatcherApp_refineThrough___lam__1___closed__1, &l_Lean_Meta_MatcherApp_refineThrough___lam__1___closed__1_once, _init_l_Lean_Meta_MatcherApp_refineThrough___lam__1___closed__1);
v___x_1152_ = l_Lean_throwError___at___00__private_Lean_Meta_Match_MatcherApp_Transform_0__Lean_Meta_MatcherApp_updateAlts_spec__0___redArg(v___x_1151_, v___y_1134_, v___y_1135_, v___y_1136_, v___y_1137_);
v_a_1153_ = lean_ctor_get(v___x_1152_, 0);
v_isSharedCheck_1160_ = !lean_is_exclusive(v___x_1152_);
if (v_isSharedCheck_1160_ == 0)
{
v___x_1155_ = v___x_1152_;
v_isShared_1156_ = v_isSharedCheck_1160_;
goto v_resetjp_1154_;
}
else
{
lean_inc(v_a_1153_);
lean_dec(v___x_1152_);
v___x_1155_ = lean_box(0);
v_isShared_1156_ = v_isSharedCheck_1160_;
goto v_resetjp_1154_;
}
v_resetjp_1154_:
{
lean_object* v___x_1158_; 
if (v_isShared_1156_ == 0)
{
v___x_1158_ = v___x_1155_;
goto v_reusejp_1157_;
}
else
{
lean_object* v_reuseFailAlloc_1159_; 
v_reuseFailAlloc_1159_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1159_, 0, v_a_1153_);
v___x_1158_ = v_reuseFailAlloc_1159_;
goto v_reusejp_1157_;
}
v_reusejp_1157_:
{
return v___x_1158_;
}
}
}
else
{
v___y_1110_ = v___x_1138_;
v___y_1111_ = v___x_1147_;
v___y_1112_ = v___f_1095_;
v___y_1113_ = v___y_1134_;
v___y_1114_ = v___y_1135_;
v___y_1115_ = v___y_1136_;
v___y_1116_ = v___y_1137_;
goto v___jp_1109_;
}
}
else
{
lean_object* v_a_1161_; lean_object* v___x_1163_; uint8_t v_isShared_1164_; uint8_t v_isSharedCheck_1168_; 
lean_dec_ref(v___x_1147_);
lean_dec_ref(v___f_1095_);
v_a_1161_ = lean_ctor_get(v___x_1148_, 0);
v_isSharedCheck_1168_ = !lean_is_exclusive(v___x_1148_);
if (v_isSharedCheck_1168_ == 0)
{
v___x_1163_ = v___x_1148_;
v_isShared_1164_ = v_isSharedCheck_1168_;
goto v_resetjp_1162_;
}
else
{
lean_inc(v_a_1161_);
lean_dec(v___x_1148_);
v___x_1163_ = lean_box(0);
v_isShared_1164_ = v_isSharedCheck_1168_;
goto v_resetjp_1162_;
}
v_resetjp_1162_:
{
lean_object* v___x_1166_; 
if (v_isShared_1164_ == 0)
{
v___x_1166_ = v___x_1163_;
goto v_reusejp_1165_;
}
else
{
lean_object* v_reuseFailAlloc_1167_; 
v_reuseFailAlloc_1167_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1167_, 0, v_a_1161_);
v___x_1166_ = v_reuseFailAlloc_1167_;
goto v_reusejp_1165_;
}
v_reusejp_1165_:
{
return v___x_1166_;
}
}
}
}
else
{
lean_object* v_a_1169_; lean_object* v___x_1171_; uint8_t v_isShared_1172_; uint8_t v_isSharedCheck_1176_; 
lean_dec_ref(v_matcherLevels_1133_);
lean_dec(v___y_1130_);
lean_dec_ref(v___f_1095_);
v_a_1169_ = lean_ctor_get(v___x_1141_, 0);
v_isSharedCheck_1176_ = !lean_is_exclusive(v___x_1141_);
if (v_isSharedCheck_1176_ == 0)
{
v___x_1171_ = v___x_1141_;
v_isShared_1172_ = v_isSharedCheck_1176_;
goto v_resetjp_1170_;
}
else
{
lean_inc(v_a_1169_);
lean_dec(v___x_1141_);
v___x_1171_ = lean_box(0);
v_isShared_1172_ = v_isSharedCheck_1176_;
goto v_resetjp_1170_;
}
v_resetjp_1170_:
{
lean_object* v___x_1174_; 
if (v_isShared_1172_ == 0)
{
v___x_1174_ = v___x_1171_;
goto v_reusejp_1173_;
}
else
{
lean_object* v_reuseFailAlloc_1175_; 
v_reuseFailAlloc_1175_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1175_, 0, v_a_1169_);
v___x_1174_ = v_reuseFailAlloc_1175_;
goto v_reusejp_1173_;
}
v_reusejp_1173_:
{
return v___x_1174_;
}
}
}
}
v___jp_1177_:
{
lean_object* v___x_1182_; lean_object* v___x_1183_; 
v___x_1182_ = lean_array_get_size(v_discrs_1096_);
v___x_1183_ = l___private_Init_Data_Nat_Control_0__Nat_foldRevM_loop___at___00Lean_Meta_MatcherApp_refineThrough_spec__0___redArg(v_motiveArgs_1102_, v_discrs_1096_, v___x_1182_, v_e_1097_, v___y_1178_, v___y_1179_, v___y_1180_, v___y_1181_);
if (lean_obj_tag(v___x_1183_) == 0)
{
lean_object* v_a_1184_; lean_object* v___x_1185_; 
v_a_1184_ = lean_ctor_get(v___x_1183_, 0);
lean_inc_n(v_a_1184_, 2);
lean_dec_ref_known(v___x_1183_, 1);
v___x_1185_ = l_Lean_Meta_mkEq(v_a_1184_, v_a_1184_, v___y_1178_, v___y_1179_, v___y_1180_, v___y_1181_);
if (lean_obj_tag(v___x_1185_) == 0)
{
lean_object* v_uElimPos_x3f_1186_; 
v_uElimPos_x3f_1186_ = lean_ctor_get(v_toMatcherInfo_1098_, 3);
if (lean_obj_tag(v_uElimPos_x3f_1186_) == 0)
{
lean_object* v_a_1187_; 
v_a_1187_ = lean_ctor_get(v___x_1185_, 0);
lean_inc(v_a_1187_);
lean_dec_ref_known(v___x_1185_, 1);
v___y_1129_ = v_params_1099_;
v___y_1130_ = v_matcherName_1100_;
v___y_1131_ = v_a_1187_;
v___y_1132_ = v_discrs_1096_;
v_matcherLevels_1133_ = v_matcherLevels_1101_;
v___y_1134_ = v___y_1178_;
v___y_1135_ = v___y_1179_;
v___y_1136_ = v___y_1180_;
v___y_1137_ = v___y_1181_;
goto v___jp_1128_;
}
else
{
lean_object* v_a_1188_; lean_object* v_val_1189_; lean_object* v___x_1190_; lean_object* v___x_1191_; 
v_a_1188_ = lean_ctor_get(v___x_1185_, 0);
lean_inc(v_a_1188_);
lean_dec_ref_known(v___x_1185_, 1);
v_val_1189_ = lean_ctor_get(v_uElimPos_x3f_1186_, 0);
v___x_1190_ = lean_box(0);
v___x_1191_ = lean_array_set(v_matcherLevels_1101_, v_val_1189_, v___x_1190_);
v___y_1129_ = v_params_1099_;
v___y_1130_ = v_matcherName_1100_;
v___y_1131_ = v_a_1188_;
v___y_1132_ = v_discrs_1096_;
v_matcherLevels_1133_ = v___x_1191_;
v___y_1134_ = v___y_1178_;
v___y_1135_ = v___y_1179_;
v___y_1136_ = v___y_1180_;
v___y_1137_ = v___y_1181_;
goto v___jp_1128_;
}
}
else
{
lean_object* v_a_1192_; lean_object* v___x_1194_; uint8_t v_isShared_1195_; uint8_t v_isSharedCheck_1199_; 
lean_dec_ref(v_matcherLevels_1101_);
lean_dec(v_matcherName_1100_);
lean_dec_ref(v___f_1095_);
v_a_1192_ = lean_ctor_get(v___x_1185_, 0);
v_isSharedCheck_1199_ = !lean_is_exclusive(v___x_1185_);
if (v_isSharedCheck_1199_ == 0)
{
v___x_1194_ = v___x_1185_;
v_isShared_1195_ = v_isSharedCheck_1199_;
goto v_resetjp_1193_;
}
else
{
lean_inc(v_a_1192_);
lean_dec(v___x_1185_);
v___x_1194_ = lean_box(0);
v_isShared_1195_ = v_isSharedCheck_1199_;
goto v_resetjp_1193_;
}
v_resetjp_1193_:
{
lean_object* v___x_1197_; 
if (v_isShared_1195_ == 0)
{
v___x_1197_ = v___x_1194_;
goto v_reusejp_1196_;
}
else
{
lean_object* v_reuseFailAlloc_1198_; 
v_reuseFailAlloc_1198_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1198_, 0, v_a_1192_);
v___x_1197_ = v_reuseFailAlloc_1198_;
goto v_reusejp_1196_;
}
v_reusejp_1196_:
{
return v___x_1197_;
}
}
}
}
else
{
lean_object* v_a_1200_; lean_object* v___x_1202_; uint8_t v_isShared_1203_; uint8_t v_isSharedCheck_1207_; 
lean_dec_ref(v_matcherLevels_1101_);
lean_dec(v_matcherName_1100_);
lean_dec_ref(v___f_1095_);
v_a_1200_ = lean_ctor_get(v___x_1183_, 0);
v_isSharedCheck_1207_ = !lean_is_exclusive(v___x_1183_);
if (v_isSharedCheck_1207_ == 0)
{
v___x_1202_ = v___x_1183_;
v_isShared_1203_ = v_isSharedCheck_1207_;
goto v_resetjp_1201_;
}
else
{
lean_inc(v_a_1200_);
lean_dec(v___x_1183_);
v___x_1202_ = lean_box(0);
v_isShared_1203_ = v_isSharedCheck_1207_;
goto v_resetjp_1201_;
}
v_resetjp_1201_:
{
lean_object* v___x_1205_; 
if (v_isShared_1203_ == 0)
{
v___x_1205_ = v___x_1202_;
goto v_reusejp_1204_;
}
else
{
lean_object* v_reuseFailAlloc_1206_; 
v_reuseFailAlloc_1206_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1206_, 0, v_a_1200_);
v___x_1205_ = v_reuseFailAlloc_1206_;
goto v_reusejp_1204_;
}
v_reusejp_1204_:
{
return v___x_1205_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_MatcherApp_refineThrough___lam__1___boxed(lean_object* v___f_1227_, lean_object* v_discrs_1228_, lean_object* v_e_1229_, lean_object* v_toMatcherInfo_1230_, lean_object* v_params_1231_, lean_object* v_matcherName_1232_, lean_object* v_matcherLevels_1233_, lean_object* v_motiveArgs_1234_, lean_object* v___motiveBody_1235_, lean_object* v___y_1236_, lean_object* v___y_1237_, lean_object* v___y_1238_, lean_object* v___y_1239_, lean_object* v___y_1240_){
_start:
{
lean_object* v_res_1241_; 
v_res_1241_ = l_Lean_Meta_MatcherApp_refineThrough___lam__1(v___f_1227_, v_discrs_1228_, v_e_1229_, v_toMatcherInfo_1230_, v_params_1231_, v_matcherName_1232_, v_matcherLevels_1233_, v_motiveArgs_1234_, v___motiveBody_1235_, v___y_1236_, v___y_1237_, v___y_1238_, v___y_1239_);
lean_dec(v___y_1239_);
lean_dec_ref(v___y_1238_);
lean_dec(v___y_1237_);
lean_dec_ref(v___y_1236_);
lean_dec_ref(v___motiveBody_1235_);
lean_dec_ref(v_motiveArgs_1234_);
lean_dec_ref(v_params_1231_);
lean_dec_ref(v_toMatcherInfo_1230_);
lean_dec_ref(v_discrs_1228_);
return v_res_1241_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_MatcherApp_refineThrough(lean_object* v_matcherApp_1242_, lean_object* v_e_1243_, lean_object* v_a_1244_, lean_object* v_a_1245_, lean_object* v_a_1246_, lean_object* v_a_1247_){
_start:
{
lean_object* v_toMatcherInfo_1249_; lean_object* v_matcherName_1250_; lean_object* v_matcherLevels_1251_; lean_object* v_params_1252_; lean_object* v_motive_1253_; lean_object* v_discrs_1254_; lean_object* v___f_1255_; lean_object* v___f_1256_; uint8_t v___x_1257_; lean_object* v___x_1258_; 
v_toMatcherInfo_1249_ = lean_ctor_get(v_matcherApp_1242_, 0);
lean_inc_ref(v_toMatcherInfo_1249_);
v_matcherName_1250_ = lean_ctor_get(v_matcherApp_1242_, 1);
lean_inc(v_matcherName_1250_);
v_matcherLevels_1251_ = lean_ctor_get(v_matcherApp_1242_, 2);
lean_inc_ref(v_matcherLevels_1251_);
v_params_1252_ = lean_ctor_get(v_matcherApp_1242_, 3);
lean_inc_ref(v_params_1252_);
v_motive_1253_ = lean_ctor_get(v_matcherApp_1242_, 4);
lean_inc_ref(v_motive_1253_);
v_discrs_1254_ = lean_ctor_get(v_matcherApp_1242_, 5);
lean_inc_ref(v_discrs_1254_);
v___f_1255_ = lean_alloc_closure((void*)(l_Lean_Meta_MatcherApp_refineThrough___lam__0___boxed), 8, 1);
lean_closure_set(v___f_1255_, 0, v_matcherApp_1242_);
v___f_1256_ = lean_alloc_closure((void*)(l_Lean_Meta_MatcherApp_refineThrough___lam__1___boxed), 14, 7);
lean_closure_set(v___f_1256_, 0, v___f_1255_);
lean_closure_set(v___f_1256_, 1, v_discrs_1254_);
lean_closure_set(v___f_1256_, 2, v_e_1243_);
lean_closure_set(v___f_1256_, 3, v_toMatcherInfo_1249_);
lean_closure_set(v___f_1256_, 4, v_params_1252_);
lean_closure_set(v___f_1256_, 5, v_matcherName_1250_);
lean_closure_set(v___f_1256_, 6, v_matcherLevels_1251_);
v___x_1257_ = 0;
v___x_1258_ = l_Lean_Meta_lambdaTelescope___at___00Lean_Meta_MatcherApp_addArg_spec__1___redArg(v_motive_1253_, v___f_1256_, v___x_1257_, v_a_1244_, v_a_1245_, v_a_1246_, v_a_1247_);
return v___x_1258_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_MatcherApp_refineThrough___boxed(lean_object* v_matcherApp_1259_, lean_object* v_e_1260_, lean_object* v_a_1261_, lean_object* v_a_1262_, lean_object* v_a_1263_, lean_object* v_a_1264_, lean_object* v_a_1265_){
_start:
{
lean_object* v_res_1266_; 
v_res_1266_ = l_Lean_Meta_MatcherApp_refineThrough(v_matcherApp_1259_, v_e_1260_, v_a_1261_, v_a_1262_, v_a_1263_, v_a_1264_);
lean_dec(v_a_1264_);
lean_dec_ref(v_a_1263_);
lean_dec(v_a_1262_);
lean_dec_ref(v_a_1261_);
return v_res_1266_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Nat_Control_0__Nat_foldRevM_loop___at___00Lean_Meta_MatcherApp_refineThrough_spec__0(lean_object* v_motiveArgs_1267_, lean_object* v___x_1268_, lean_object* v_n_1269_, lean_object* v_i_1270_, lean_object* v_a_1271_, lean_object* v_a_1272_, lean_object* v___y_1273_, lean_object* v___y_1274_, lean_object* v___y_1275_, lean_object* v___y_1276_){
_start:
{
lean_object* v___x_1278_; 
v___x_1278_ = l___private_Init_Data_Nat_Control_0__Nat_foldRevM_loop___at___00Lean_Meta_MatcherApp_refineThrough_spec__0___redArg(v_motiveArgs_1267_, v___x_1268_, v_i_1270_, v_a_1272_, v___y_1273_, v___y_1274_, v___y_1275_, v___y_1276_);
return v___x_1278_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Nat_Control_0__Nat_foldRevM_loop___at___00Lean_Meta_MatcherApp_refineThrough_spec__0___boxed(lean_object* v_motiveArgs_1279_, lean_object* v___x_1280_, lean_object* v_n_1281_, lean_object* v_i_1282_, lean_object* v_a_1283_, lean_object* v_a_1284_, lean_object* v___y_1285_, lean_object* v___y_1286_, lean_object* v___y_1287_, lean_object* v___y_1288_, lean_object* v___y_1289_){
_start:
{
lean_object* v_res_1290_; 
v_res_1290_ = l___private_Init_Data_Nat_Control_0__Nat_foldRevM_loop___at___00Lean_Meta_MatcherApp_refineThrough_spec__0(v_motiveArgs_1279_, v___x_1280_, v_n_1281_, v_i_1282_, v_a_1283_, v_a_1284_, v___y_1285_, v___y_1286_, v___y_1287_, v___y_1288_);
lean_dec(v___y_1288_);
lean_dec_ref(v___y_1287_);
lean_dec(v___y_1286_);
lean_dec_ref(v___y_1285_);
lean_dec(v_n_1281_);
lean_dec_ref(v___x_1280_);
lean_dec_ref(v_motiveArgs_1279_);
return v_res_1290_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_MatcherApp_refineThrough_x3f(lean_object* v_matcherApp_1291_, lean_object* v_e_1292_, lean_object* v_a_1293_, lean_object* v_a_1294_, lean_object* v_a_1295_, lean_object* v_a_1296_){
_start:
{
lean_object* v___x_1298_; 
v___x_1298_ = l_Lean_Meta_MatcherApp_refineThrough(v_matcherApp_1291_, v_e_1292_, v_a_1293_, v_a_1294_, v_a_1295_, v_a_1296_);
if (lean_obj_tag(v___x_1298_) == 0)
{
lean_object* v_a_1299_; lean_object* v___x_1301_; uint8_t v_isShared_1302_; uint8_t v_isSharedCheck_1307_; 
v_a_1299_ = lean_ctor_get(v___x_1298_, 0);
v_isSharedCheck_1307_ = !lean_is_exclusive(v___x_1298_);
if (v_isSharedCheck_1307_ == 0)
{
v___x_1301_ = v___x_1298_;
v_isShared_1302_ = v_isSharedCheck_1307_;
goto v_resetjp_1300_;
}
else
{
lean_inc(v_a_1299_);
lean_dec(v___x_1298_);
v___x_1301_ = lean_box(0);
v_isShared_1302_ = v_isSharedCheck_1307_;
goto v_resetjp_1300_;
}
v_resetjp_1300_:
{
lean_object* v___x_1303_; lean_object* v___x_1305_; 
v___x_1303_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1303_, 0, v_a_1299_);
if (v_isShared_1302_ == 0)
{
lean_ctor_set(v___x_1301_, 0, v___x_1303_);
v___x_1305_ = v___x_1301_;
goto v_reusejp_1304_;
}
else
{
lean_object* v_reuseFailAlloc_1306_; 
v_reuseFailAlloc_1306_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1306_, 0, v___x_1303_);
v___x_1305_ = v_reuseFailAlloc_1306_;
goto v_reusejp_1304_;
}
v_reusejp_1304_:
{
return v___x_1305_;
}
}
}
else
{
lean_object* v_a_1308_; lean_object* v___x_1310_; uint8_t v_isShared_1311_; uint8_t v_isSharedCheck_1324_; 
v_a_1308_ = lean_ctor_get(v___x_1298_, 0);
v_isSharedCheck_1324_ = !lean_is_exclusive(v___x_1298_);
if (v_isSharedCheck_1324_ == 0)
{
v___x_1310_ = v___x_1298_;
v_isShared_1311_ = v_isSharedCheck_1324_;
goto v_resetjp_1309_;
}
else
{
lean_inc(v_a_1308_);
lean_dec(v___x_1298_);
v___x_1310_ = lean_box(0);
v_isShared_1311_ = v_isSharedCheck_1324_;
goto v_resetjp_1309_;
}
v_resetjp_1309_:
{
uint8_t v___x_1312_; 
v___x_1312_ = l_Lean_Exception_isInterrupt(v_a_1308_);
if (v___x_1312_ == 0)
{
uint8_t v___x_1313_; 
lean_inc(v_a_1308_);
v___x_1313_ = l_Lean_Exception_isRuntime(v_a_1308_);
if (v___x_1313_ == 0)
{
lean_object* v___x_1314_; lean_object* v___x_1316_; 
lean_dec(v_a_1308_);
v___x_1314_ = lean_box(0);
if (v_isShared_1311_ == 0)
{
lean_ctor_set_tag(v___x_1310_, 0);
lean_ctor_set(v___x_1310_, 0, v___x_1314_);
v___x_1316_ = v___x_1310_;
goto v_reusejp_1315_;
}
else
{
lean_object* v_reuseFailAlloc_1317_; 
v_reuseFailAlloc_1317_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1317_, 0, v___x_1314_);
v___x_1316_ = v_reuseFailAlloc_1317_;
goto v_reusejp_1315_;
}
v_reusejp_1315_:
{
return v___x_1316_;
}
}
else
{
lean_object* v___x_1319_; 
if (v_isShared_1311_ == 0)
{
v___x_1319_ = v___x_1310_;
goto v_reusejp_1318_;
}
else
{
lean_object* v_reuseFailAlloc_1320_; 
v_reuseFailAlloc_1320_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1320_, 0, v_a_1308_);
v___x_1319_ = v_reuseFailAlloc_1320_;
goto v_reusejp_1318_;
}
v_reusejp_1318_:
{
return v___x_1319_;
}
}
}
else
{
lean_object* v___x_1322_; 
if (v_isShared_1311_ == 0)
{
v___x_1322_ = v___x_1310_;
goto v_reusejp_1321_;
}
else
{
lean_object* v_reuseFailAlloc_1323_; 
v_reuseFailAlloc_1323_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1323_, 0, v_a_1308_);
v___x_1322_ = v_reuseFailAlloc_1323_;
goto v_reusejp_1321_;
}
v_reusejp_1321_:
{
return v___x_1322_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_MatcherApp_refineThrough_x3f___boxed(lean_object* v_matcherApp_1325_, lean_object* v_e_1326_, lean_object* v_a_1327_, lean_object* v_a_1328_, lean_object* v_a_1329_, lean_object* v_a_1330_, lean_object* v_a_1331_){
_start:
{
lean_object* v_res_1332_; 
v_res_1332_ = l_Lean_Meta_MatcherApp_refineThrough_x3f(v_matcherApp_1325_, v_e_1326_, v_a_1327_, v_a_1328_, v_a_1329_, v_a_1330_);
lean_dec(v_a_1330_);
lean_dec_ref(v_a_1329_);
lean_dec(v_a_1328_);
lean_dec_ref(v_a_1327_);
return v_res_1332_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLCtx_x27___at___00__private_Lean_Meta_Match_MatcherApp_Transform_0__Lean_Meta_MatcherApp_withUserNamesImpl_spec__0___redArg(lean_object* v_lctx_1333_, lean_object* v_x_1334_, lean_object* v___y_1335_, lean_object* v___y_1336_, lean_object* v___y_1337_, lean_object* v___y_1338_){
_start:
{
lean_object* v_keyedConfig_1340_; uint8_t v_trackZetaDelta_1341_; lean_object* v_zetaDeltaSet_1342_; lean_object* v_localInstances_1343_; lean_object* v_defEqCtx_x3f_1344_; lean_object* v_synthPendingDepth_1345_; lean_object* v_customCanUnfoldPredicate_x3f_1346_; uint8_t v_univApprox_1347_; uint8_t v_inTypeClassResolution_1348_; uint8_t v_cacheInferType_1349_; lean_object* v___x_1350_; lean_object* v___x_1351_; 
v_keyedConfig_1340_ = lean_ctor_get(v___y_1335_, 0);
v_trackZetaDelta_1341_ = lean_ctor_get_uint8(v___y_1335_, sizeof(void*)*7);
v_zetaDeltaSet_1342_ = lean_ctor_get(v___y_1335_, 1);
v_localInstances_1343_ = lean_ctor_get(v___y_1335_, 3);
v_defEqCtx_x3f_1344_ = lean_ctor_get(v___y_1335_, 4);
v_synthPendingDepth_1345_ = lean_ctor_get(v___y_1335_, 5);
v_customCanUnfoldPredicate_x3f_1346_ = lean_ctor_get(v___y_1335_, 6);
v_univApprox_1347_ = lean_ctor_get_uint8(v___y_1335_, sizeof(void*)*7 + 1);
v_inTypeClassResolution_1348_ = lean_ctor_get_uint8(v___y_1335_, sizeof(void*)*7 + 2);
v_cacheInferType_1349_ = lean_ctor_get_uint8(v___y_1335_, sizeof(void*)*7 + 3);
lean_inc(v_customCanUnfoldPredicate_x3f_1346_);
lean_inc(v_synthPendingDepth_1345_);
lean_inc(v_defEqCtx_x3f_1344_);
lean_inc_ref(v_localInstances_1343_);
lean_inc(v_zetaDeltaSet_1342_);
lean_inc_ref(v_keyedConfig_1340_);
v___x_1350_ = lean_alloc_ctor(0, 7, 4);
lean_ctor_set(v___x_1350_, 0, v_keyedConfig_1340_);
lean_ctor_set(v___x_1350_, 1, v_zetaDeltaSet_1342_);
lean_ctor_set(v___x_1350_, 2, v_lctx_1333_);
lean_ctor_set(v___x_1350_, 3, v_localInstances_1343_);
lean_ctor_set(v___x_1350_, 4, v_defEqCtx_x3f_1344_);
lean_ctor_set(v___x_1350_, 5, v_synthPendingDepth_1345_);
lean_ctor_set(v___x_1350_, 6, v_customCanUnfoldPredicate_x3f_1346_);
lean_ctor_set_uint8(v___x_1350_, sizeof(void*)*7, v_trackZetaDelta_1341_);
lean_ctor_set_uint8(v___x_1350_, sizeof(void*)*7 + 1, v_univApprox_1347_);
lean_ctor_set_uint8(v___x_1350_, sizeof(void*)*7 + 2, v_inTypeClassResolution_1348_);
lean_ctor_set_uint8(v___x_1350_, sizeof(void*)*7 + 3, v_cacheInferType_1349_);
lean_inc(v___y_1338_);
lean_inc_ref(v___y_1337_);
lean_inc(v___y_1336_);
v___x_1351_ = lean_apply_5(v_x_1334_, v___x_1350_, v___y_1336_, v___y_1337_, v___y_1338_, lean_box(0));
return v___x_1351_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLCtx_x27___at___00__private_Lean_Meta_Match_MatcherApp_Transform_0__Lean_Meta_MatcherApp_withUserNamesImpl_spec__0___redArg___boxed(lean_object* v_lctx_1352_, lean_object* v_x_1353_, lean_object* v___y_1354_, lean_object* v___y_1355_, lean_object* v___y_1356_, lean_object* v___y_1357_, lean_object* v___y_1358_){
_start:
{
lean_object* v_res_1359_; 
v_res_1359_ = l_Lean_Meta_withLCtx_x27___at___00__private_Lean_Meta_Match_MatcherApp_Transform_0__Lean_Meta_MatcherApp_withUserNamesImpl_spec__0___redArg(v_lctx_1352_, v_x_1353_, v___y_1354_, v___y_1355_, v___y_1356_, v___y_1357_);
lean_dec(v___y_1357_);
lean_dec_ref(v___y_1356_);
lean_dec(v___y_1355_);
lean_dec_ref(v___y_1354_);
return v_res_1359_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLCtx_x27___at___00__private_Lean_Meta_Match_MatcherApp_Transform_0__Lean_Meta_MatcherApp_withUserNamesImpl_spec__0(lean_object* v_00_u03b1_1360_, lean_object* v_lctx_1361_, lean_object* v_x_1362_, lean_object* v___y_1363_, lean_object* v___y_1364_, lean_object* v___y_1365_, lean_object* v___y_1366_){
_start:
{
lean_object* v___x_1368_; 
v___x_1368_ = l_Lean_Meta_withLCtx_x27___at___00__private_Lean_Meta_Match_MatcherApp_Transform_0__Lean_Meta_MatcherApp_withUserNamesImpl_spec__0___redArg(v_lctx_1361_, v_x_1362_, v___y_1363_, v___y_1364_, v___y_1365_, v___y_1366_);
return v___x_1368_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLCtx_x27___at___00__private_Lean_Meta_Match_MatcherApp_Transform_0__Lean_Meta_MatcherApp_withUserNamesImpl_spec__0___boxed(lean_object* v_00_u03b1_1369_, lean_object* v_lctx_1370_, lean_object* v_x_1371_, lean_object* v___y_1372_, lean_object* v___y_1373_, lean_object* v___y_1374_, lean_object* v___y_1375_, lean_object* v___y_1376_){
_start:
{
lean_object* v_res_1377_; 
v_res_1377_ = l_Lean_Meta_withLCtx_x27___at___00__private_Lean_Meta_Match_MatcherApp_Transform_0__Lean_Meta_MatcherApp_withUserNamesImpl_spec__0(v_00_u03b1_1369_, v_lctx_1370_, v_x_1371_, v___y_1372_, v___y_1373_, v___y_1374_, v___y_1375_);
lean_dec(v___y_1375_);
lean_dec_ref(v___y_1374_);
lean_dec(v___y_1373_);
lean_dec_ref(v___y_1372_);
return v_res_1377_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Meta_Match_MatcherApp_Transform_0__Lean_Meta_MatcherApp_withUserNamesImpl_spec__1(lean_object* v_as_1378_, size_t v_i_1379_, size_t v_stop_1380_, lean_object* v_b_1381_){
_start:
{
uint8_t v___x_1382_; 
v___x_1382_ = lean_usize_dec_eq(v_i_1379_, v_stop_1380_);
if (v___x_1382_ == 0)
{
lean_object* v___x_1383_; lean_object* v_fst_1384_; lean_object* v_snd_1385_; lean_object* v___x_1386_; lean_object* v___x_1387_; size_t v___x_1388_; size_t v___x_1389_; 
v___x_1383_ = lean_array_uget_borrowed(v_as_1378_, v_i_1379_);
v_fst_1384_ = lean_ctor_get(v___x_1383_, 0);
v_snd_1385_ = lean_ctor_get(v___x_1383_, 1);
v___x_1386_ = l_Lean_Expr_fvarId_x21(v_fst_1384_);
lean_inc(v_snd_1385_);
v___x_1387_ = l_Lean_LocalContext_setUserName(v_b_1381_, v___x_1386_, v_snd_1385_);
v___x_1388_ = ((size_t)1ULL);
v___x_1389_ = lean_usize_add(v_i_1379_, v___x_1388_);
v_i_1379_ = v___x_1389_;
v_b_1381_ = v___x_1387_;
goto _start;
}
else
{
return v_b_1381_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Meta_Match_MatcherApp_Transform_0__Lean_Meta_MatcherApp_withUserNamesImpl_spec__1___boxed(lean_object* v_as_1391_, lean_object* v_i_1392_, lean_object* v_stop_1393_, lean_object* v_b_1394_){
_start:
{
size_t v_i_boxed_1395_; size_t v_stop_boxed_1396_; lean_object* v_res_1397_; 
v_i_boxed_1395_ = lean_unbox_usize(v_i_1392_);
lean_dec(v_i_1392_);
v_stop_boxed_1396_ = lean_unbox_usize(v_stop_1393_);
lean_dec(v_stop_1393_);
v_res_1397_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Meta_Match_MatcherApp_Transform_0__Lean_Meta_MatcherApp_withUserNamesImpl_spec__1(v_as_1391_, v_i_boxed_1395_, v_stop_boxed_1396_, v_b_1394_);
lean_dec_ref(v_as_1391_);
return v_res_1397_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Match_MatcherApp_Transform_0__Lean_Meta_MatcherApp_withUserNamesImpl___redArg(lean_object* v_fvars_1398_, lean_object* v_names_1399_, lean_object* v_k_1400_, lean_object* v_a_1401_, lean_object* v_a_1402_, lean_object* v_a_1403_, lean_object* v_a_1404_){
_start:
{
lean_object* v_lctx_1406_; lean_object* v___x_1407_; lean_object* v___x_1408_; lean_object* v___x_1409_; uint8_t v___x_1410_; 
v_lctx_1406_ = lean_ctor_get(v_a_1401_, 2);
v___x_1407_ = l_Array_zip___redArg(v_fvars_1398_, v_names_1399_);
v___x_1408_ = lean_unsigned_to_nat(0u);
v___x_1409_ = lean_array_get_size(v___x_1407_);
v___x_1410_ = lean_nat_dec_lt(v___x_1408_, v___x_1409_);
if (v___x_1410_ == 0)
{
lean_object* v___x_1411_; 
lean_dec_ref(v___x_1407_);
lean_inc_ref(v_lctx_1406_);
v___x_1411_ = l_Lean_Meta_withLCtx_x27___at___00__private_Lean_Meta_Match_MatcherApp_Transform_0__Lean_Meta_MatcherApp_withUserNamesImpl_spec__0___redArg(v_lctx_1406_, v_k_1400_, v_a_1401_, v_a_1402_, v_a_1403_, v_a_1404_);
return v___x_1411_;
}
else
{
size_t v___x_1412_; size_t v___x_1413_; lean_object* v___x_1414_; lean_object* v___x_1415_; 
v___x_1412_ = ((size_t)0ULL);
v___x_1413_ = lean_usize_of_nat(v___x_1409_);
lean_inc_ref(v_lctx_1406_);
v___x_1414_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Meta_Match_MatcherApp_Transform_0__Lean_Meta_MatcherApp_withUserNamesImpl_spec__1(v___x_1407_, v___x_1412_, v___x_1413_, v_lctx_1406_);
lean_dec_ref(v___x_1407_);
v___x_1415_ = l_Lean_Meta_withLCtx_x27___at___00__private_Lean_Meta_Match_MatcherApp_Transform_0__Lean_Meta_MatcherApp_withUserNamesImpl_spec__0___redArg(v___x_1414_, v_k_1400_, v_a_1401_, v_a_1402_, v_a_1403_, v_a_1404_);
return v___x_1415_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Match_MatcherApp_Transform_0__Lean_Meta_MatcherApp_withUserNamesImpl___redArg___boxed(lean_object* v_fvars_1416_, lean_object* v_names_1417_, lean_object* v_k_1418_, lean_object* v_a_1419_, lean_object* v_a_1420_, lean_object* v_a_1421_, lean_object* v_a_1422_, lean_object* v_a_1423_){
_start:
{
lean_object* v_res_1424_; 
v_res_1424_ = l___private_Lean_Meta_Match_MatcherApp_Transform_0__Lean_Meta_MatcherApp_withUserNamesImpl___redArg(v_fvars_1416_, v_names_1417_, v_k_1418_, v_a_1419_, v_a_1420_, v_a_1421_, v_a_1422_);
lean_dec(v_a_1422_);
lean_dec_ref(v_a_1421_);
lean_dec(v_a_1420_);
lean_dec_ref(v_a_1419_);
lean_dec_ref(v_names_1417_);
lean_dec_ref(v_fvars_1416_);
return v_res_1424_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Match_MatcherApp_Transform_0__Lean_Meta_MatcherApp_withUserNamesImpl(lean_object* v_00_u03b1_1425_, lean_object* v_fvars_1426_, lean_object* v_names_1427_, lean_object* v_k_1428_, lean_object* v_a_1429_, lean_object* v_a_1430_, lean_object* v_a_1431_, lean_object* v_a_1432_){
_start:
{
lean_object* v___x_1434_; 
v___x_1434_ = l___private_Lean_Meta_Match_MatcherApp_Transform_0__Lean_Meta_MatcherApp_withUserNamesImpl___redArg(v_fvars_1426_, v_names_1427_, v_k_1428_, v_a_1429_, v_a_1430_, v_a_1431_, v_a_1432_);
return v___x_1434_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Match_MatcherApp_Transform_0__Lean_Meta_MatcherApp_withUserNamesImpl___boxed(lean_object* v_00_u03b1_1435_, lean_object* v_fvars_1436_, lean_object* v_names_1437_, lean_object* v_k_1438_, lean_object* v_a_1439_, lean_object* v_a_1440_, lean_object* v_a_1441_, lean_object* v_a_1442_, lean_object* v_a_1443_){
_start:
{
lean_object* v_res_1444_; 
v_res_1444_ = l___private_Lean_Meta_Match_MatcherApp_Transform_0__Lean_Meta_MatcherApp_withUserNamesImpl(v_00_u03b1_1435_, v_fvars_1436_, v_names_1437_, v_k_1438_, v_a_1439_, v_a_1440_, v_a_1441_, v_a_1442_);
lean_dec(v_a_1442_);
lean_dec_ref(v_a_1441_);
lean_dec(v_a_1440_);
lean_dec_ref(v_a_1439_);
lean_dec_ref(v_names_1437_);
lean_dec_ref(v_fvars_1436_);
return v_res_1444_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_MatcherApp_withUserNames___redArg___lam__0(lean_object* v_k_1445_, lean_object* v_fvars_1446_, lean_object* v_names_1447_, lean_object* v_runInBase_1448_, lean_object* v___y_1449_, lean_object* v___y_1450_, lean_object* v___y_1451_, lean_object* v___y_1452_){
_start:
{
lean_object* v___x_1454_; lean_object* v___x_1455_; 
v___x_1454_ = lean_apply_2(v_runInBase_1448_, lean_box(0), v_k_1445_);
v___x_1455_ = l___private_Lean_Meta_Match_MatcherApp_Transform_0__Lean_Meta_MatcherApp_withUserNamesImpl___redArg(v_fvars_1446_, v_names_1447_, v___x_1454_, v___y_1449_, v___y_1450_, v___y_1451_, v___y_1452_);
return v___x_1455_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_MatcherApp_withUserNames___redArg___lam__0___boxed(lean_object* v_k_1456_, lean_object* v_fvars_1457_, lean_object* v_names_1458_, lean_object* v_runInBase_1459_, lean_object* v___y_1460_, lean_object* v___y_1461_, lean_object* v___y_1462_, lean_object* v___y_1463_, lean_object* v___y_1464_){
_start:
{
lean_object* v_res_1465_; 
v_res_1465_ = l_Lean_Meta_MatcherApp_withUserNames___redArg___lam__0(v_k_1456_, v_fvars_1457_, v_names_1458_, v_runInBase_1459_, v___y_1460_, v___y_1461_, v___y_1462_, v___y_1463_);
lean_dec(v___y_1463_);
lean_dec_ref(v___y_1462_);
lean_dec(v___y_1461_);
lean_dec_ref(v___y_1460_);
lean_dec_ref(v_names_1458_);
lean_dec_ref(v_fvars_1457_);
return v_res_1465_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_MatcherApp_withUserNames___redArg(lean_object* v_inst_1466_, lean_object* v_inst_1467_, lean_object* v_fvars_1468_, lean_object* v_names_1469_, lean_object* v_k_1470_){
_start:
{
lean_object* v_toBind_1471_; lean_object* v_liftWith_1472_; lean_object* v_restoreM_1473_; lean_object* v___f_1474_; lean_object* v___x_1475_; lean_object* v___x_1476_; lean_object* v___x_1477_; 
v_toBind_1471_ = lean_ctor_get(v_inst_1467_, 1);
lean_inc(v_toBind_1471_);
lean_dec_ref(v_inst_1467_);
v_liftWith_1472_ = lean_ctor_get(v_inst_1466_, 0);
lean_inc(v_liftWith_1472_);
v_restoreM_1473_ = lean_ctor_get(v_inst_1466_, 1);
lean_inc(v_restoreM_1473_);
lean_dec_ref(v_inst_1466_);
v___f_1474_ = lean_alloc_closure((void*)(l_Lean_Meta_MatcherApp_withUserNames___redArg___lam__0___boxed), 9, 3);
lean_closure_set(v___f_1474_, 0, v_k_1470_);
lean_closure_set(v___f_1474_, 1, v_fvars_1468_);
lean_closure_set(v___f_1474_, 2, v_names_1469_);
v___x_1475_ = lean_apply_2(v_liftWith_1472_, lean_box(0), v___f_1474_);
v___x_1476_ = lean_apply_1(v_restoreM_1473_, lean_box(0));
v___x_1477_ = lean_apply_4(v_toBind_1471_, lean_box(0), lean_box(0), v___x_1475_, v___x_1476_);
return v___x_1477_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_MatcherApp_withUserNames(lean_object* v_n_1478_, lean_object* v_inst_1479_, lean_object* v_inst_1480_, lean_object* v_00_u03b1_1481_, lean_object* v_fvars_1482_, lean_object* v_names_1483_, lean_object* v_k_1484_){
_start:
{
lean_object* v___x_1485_; 
v___x_1485_ = l_Lean_Meta_MatcherApp_withUserNames___redArg(v_inst_1479_, v_inst_1480_, v_fvars_1482_, v_names_1483_, v_k_1484_);
return v___x_1485_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Match_MatcherApp_Transform_0__Lean_Meta_MatcherApp_forallAltTelescope_x27___redArg___lam__0(lean_object* v_k_1486_, lean_object* v_runInBase_1487_, lean_object* v_ys_1488_, lean_object* v_args_1489_, lean_object* v___mask_1490_, lean_object* v___bodyType_1491_, lean_object* v___y_1492_, lean_object* v___y_1493_, lean_object* v___y_1494_, lean_object* v___y_1495_){
_start:
{
lean_object* v___x_1497_; lean_object* v___x_1498_; 
v___x_1497_ = lean_apply_2(v_k_1486_, v_ys_1488_, v_args_1489_);
lean_inc(v___y_1495_);
lean_inc_ref(v___y_1494_);
lean_inc(v___y_1493_);
lean_inc_ref(v___y_1492_);
v___x_1498_ = lean_apply_7(v_runInBase_1487_, lean_box(0), v___x_1497_, v___y_1492_, v___y_1493_, v___y_1494_, v___y_1495_, lean_box(0));
return v___x_1498_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Match_MatcherApp_Transform_0__Lean_Meta_MatcherApp_forallAltTelescope_x27___redArg___lam__0___boxed(lean_object* v_k_1499_, lean_object* v_runInBase_1500_, lean_object* v_ys_1501_, lean_object* v_args_1502_, lean_object* v___mask_1503_, lean_object* v___bodyType_1504_, lean_object* v___y_1505_, lean_object* v___y_1506_, lean_object* v___y_1507_, lean_object* v___y_1508_, lean_object* v___y_1509_){
_start:
{
lean_object* v_res_1510_; 
v_res_1510_ = l___private_Lean_Meta_Match_MatcherApp_Transform_0__Lean_Meta_MatcherApp_forallAltTelescope_x27___redArg___lam__0(v_k_1499_, v_runInBase_1500_, v_ys_1501_, v_args_1502_, v___mask_1503_, v___bodyType_1504_, v___y_1505_, v___y_1506_, v___y_1507_, v___y_1508_);
lean_dec(v___y_1508_);
lean_dec_ref(v___y_1507_);
lean_dec(v___y_1506_);
lean_dec_ref(v___y_1505_);
lean_dec_ref(v___bodyType_1504_);
lean_dec_ref(v___mask_1503_);
return v_res_1510_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Match_MatcherApp_Transform_0__Lean_Meta_MatcherApp_forallAltTelescope_x27___redArg___lam__1(lean_object* v_k_1511_, lean_object* v_origAltType_1512_, lean_object* v_altInfo_1513_, lean_object* v_runInBase_1514_, lean_object* v___y_1515_, lean_object* v___y_1516_, lean_object* v___y_1517_, lean_object* v___y_1518_){
_start:
{
lean_object* v___f_1520_; lean_object* v___x_1521_; 
v___f_1520_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Match_MatcherApp_Transform_0__Lean_Meta_MatcherApp_forallAltTelescope_x27___redArg___lam__0___boxed), 11, 2);
lean_closure_set(v___f_1520_, 0, v_k_1511_);
lean_closure_set(v___f_1520_, 1, v_runInBase_1514_);
v___x_1521_ = l_Lean_Meta_Match_forallAltVarsTelescope___redArg(v_origAltType_1512_, v_altInfo_1513_, v___f_1520_, v___y_1515_, v___y_1516_, v___y_1517_, v___y_1518_);
return v___x_1521_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Match_MatcherApp_Transform_0__Lean_Meta_MatcherApp_forallAltTelescope_x27___redArg___lam__1___boxed(lean_object* v_k_1522_, lean_object* v_origAltType_1523_, lean_object* v_altInfo_1524_, lean_object* v_runInBase_1525_, lean_object* v___y_1526_, lean_object* v___y_1527_, lean_object* v___y_1528_, lean_object* v___y_1529_, lean_object* v___y_1530_){
_start:
{
lean_object* v_res_1531_; 
v_res_1531_ = l___private_Lean_Meta_Match_MatcherApp_Transform_0__Lean_Meta_MatcherApp_forallAltTelescope_x27___redArg___lam__1(v_k_1522_, v_origAltType_1523_, v_altInfo_1524_, v_runInBase_1525_, v___y_1526_, v___y_1527_, v___y_1528_, v___y_1529_);
lean_dec(v___y_1529_);
lean_dec_ref(v___y_1528_);
lean_dec(v___y_1527_);
lean_dec_ref(v___y_1526_);
return v_res_1531_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Match_MatcherApp_Transform_0__Lean_Meta_MatcherApp_forallAltTelescope_x27___redArg(lean_object* v_inst_1532_, lean_object* v_inst_1533_, lean_object* v_origAltType_1534_, lean_object* v_altInfo_1535_, lean_object* v_k_1536_){
_start:
{
lean_object* v_toBind_1537_; lean_object* v_liftWith_1538_; lean_object* v_restoreM_1539_; lean_object* v___f_1540_; lean_object* v___x_1541_; lean_object* v___x_1542_; lean_object* v___x_1543_; 
v_toBind_1537_ = lean_ctor_get(v_inst_1532_, 1);
lean_inc(v_toBind_1537_);
lean_dec_ref(v_inst_1532_);
v_liftWith_1538_ = lean_ctor_get(v_inst_1533_, 0);
lean_inc(v_liftWith_1538_);
v_restoreM_1539_ = lean_ctor_get(v_inst_1533_, 1);
lean_inc(v_restoreM_1539_);
lean_dec_ref(v_inst_1533_);
v___f_1540_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Match_MatcherApp_Transform_0__Lean_Meta_MatcherApp_forallAltTelescope_x27___redArg___lam__1___boxed), 9, 3);
lean_closure_set(v___f_1540_, 0, v_k_1536_);
lean_closure_set(v___f_1540_, 1, v_origAltType_1534_);
lean_closure_set(v___f_1540_, 2, v_altInfo_1535_);
v___x_1541_ = lean_apply_2(v_liftWith_1538_, lean_box(0), v___f_1540_);
v___x_1542_ = lean_apply_1(v_restoreM_1539_, lean_box(0));
v___x_1543_ = lean_apply_4(v_toBind_1537_, lean_box(0), lean_box(0), v___x_1541_, v___x_1542_);
return v___x_1543_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Match_MatcherApp_Transform_0__Lean_Meta_MatcherApp_forallAltTelescope_x27(lean_object* v_n_1544_, lean_object* v_inst_1545_, lean_object* v_inst_1546_, lean_object* v_00_u03b1_1547_, lean_object* v_origAltType_1548_, lean_object* v_altInfo_1549_, lean_object* v_k_1550_){
_start:
{
lean_object* v___x_1551_; 
v___x_1551_ = l___private_Lean_Meta_Match_MatcherApp_Transform_0__Lean_Meta_MatcherApp_forallAltTelescope_x27___redArg(v_inst_1545_, v_inst_1546_, v_origAltType_1548_, v_altInfo_1549_, v_k_1550_);
return v___x_1551_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_MatcherApp_TransformAltFVars_altParams(lean_object* v_fvars_1552_){
_start:
{
lean_object* v_args_1553_; lean_object* v_discrEqs_1554_; lean_object* v___x_1555_; 
v_args_1553_ = lean_ctor_get(v_fvars_1552_, 0);
lean_inc_ref(v_args_1553_);
v_discrEqs_1554_ = lean_ctor_get(v_fvars_1552_, 3);
lean_inc_ref(v_discrEqs_1554_);
lean_dec_ref(v_fvars_1552_);
v___x_1555_ = l_Array_append___redArg(v_args_1553_, v_discrEqs_1554_);
lean_dec_ref(v_discrEqs_1554_);
return v___x_1555_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_MatcherApp_TransformAltFVars_all(lean_object* v_fvars_1556_){
_start:
{
lean_object* v_fields_1557_; lean_object* v_overlaps_1558_; lean_object* v_discrEqs_1559_; lean_object* v_extraEqs_1560_; lean_object* v___x_1561_; lean_object* v___x_1562_; lean_object* v___x_1563_; 
v_fields_1557_ = lean_ctor_get(v_fvars_1556_, 1);
lean_inc_ref(v_fields_1557_);
v_overlaps_1558_ = lean_ctor_get(v_fvars_1556_, 2);
lean_inc_ref(v_overlaps_1558_);
v_discrEqs_1559_ = lean_ctor_get(v_fvars_1556_, 3);
lean_inc_ref(v_discrEqs_1559_);
v_extraEqs_1560_ = lean_ctor_get(v_fvars_1556_, 4);
lean_inc_ref(v_extraEqs_1560_);
lean_dec_ref(v_fvars_1556_);
v___x_1561_ = l_Array_append___redArg(v_fields_1557_, v_overlaps_1558_);
lean_dec_ref(v_overlaps_1558_);
v___x_1562_ = l_Array_append___redArg(v___x_1561_, v_discrEqs_1559_);
lean_dec_ref(v_discrEqs_1559_);
v___x_1563_ = l_Array_append___redArg(v___x_1562_, v_extraEqs_1560_);
lean_dec_ref(v_extraEqs_1560_);
return v___x_1563_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_MatcherApp_transform___redArg___lam__0(lean_object* v_inst_1564_, lean_object* v_inst_1565_, lean_object* v_x_1566_){
_start:
{
lean_object* v___x_1567_; lean_object* v___x_1568_; 
v___x_1567_ = lean_obj_once(&l___private_Lean_Meta_Match_MatcherApp_Transform_0__Lean_Meta_MatcherApp_updateAlts___lam__1___closed__3, &l___private_Lean_Meta_Match_MatcherApp_Transform_0__Lean_Meta_MatcherApp_updateAlts___lam__1___closed__3_once, _init_l___private_Lean_Meta_Match_MatcherApp_Transform_0__Lean_Meta_MatcherApp_updateAlts___lam__1___closed__3);
v___x_1568_ = l_Lean_throwError___redArg(v_inst_1564_, v_inst_1565_, v___x_1567_);
return v___x_1568_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_MatcherApp_transform___redArg___lam__0___boxed(lean_object* v_inst_1569_, lean_object* v_inst_1570_, lean_object* v_x_1571_){
_start:
{
lean_object* v_res_1572_; 
v_res_1572_ = l_Lean_Meta_MatcherApp_transform___redArg___lam__0(v_inst_1569_, v_inst_1570_, v_x_1571_);
lean_dec_ref(v_x_1571_);
return v_res_1572_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_MatcherApp_transform___redArg___lam__1(lean_object* v_inst_1573_, lean_object* v_x_1574_){
_start:
{
lean_object* v___x_1575_; lean_object* v___x_1576_; lean_object* v___x_1577_; 
v___x_1575_ = l_Lean_Expr_fvarId_x21(v_x_1574_);
v___x_1576_ = lean_alloc_closure((void*)(l_Lean_FVarId_getUserName___boxed), 6, 1);
lean_closure_set(v___x_1576_, 0, v___x_1575_);
v___x_1577_ = lean_apply_2(v_inst_1573_, lean_box(0), v___x_1576_);
return v___x_1577_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_MatcherApp_transform___redArg___lam__1___boxed(lean_object* v_inst_1578_, lean_object* v_x_1579_){
_start:
{
lean_object* v_res_1580_; 
v_res_1580_ = l_Lean_Meta_MatcherApp_transform___redArg___lam__1(v_inst_1578_, v_x_1579_);
lean_dec_ref(v_x_1579_);
return v_res_1580_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_MatcherApp_transform___redArg___lam__2(lean_object* v_inst_1581_, lean_object* v___f_1582_, lean_object* v_xs_1583_, lean_object* v_x_1584_){
_start:
{
size_t v_sz_1585_; size_t v___x_1586_; lean_object* v___x_1587_; 
v_sz_1585_ = lean_array_size(v_xs_1583_);
v___x_1586_ = ((size_t)0ULL);
v___x_1587_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map(lean_box(0), lean_box(0), lean_box(0), v_inst_1581_, v___f_1582_, v_sz_1585_, v___x_1586_, v_xs_1583_);
return v___x_1587_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_MatcherApp_transform___redArg___lam__2___boxed(lean_object* v_inst_1588_, lean_object* v___f_1589_, lean_object* v_xs_1590_, lean_object* v_x_1591_){
_start:
{
lean_object* v_res_1592_; 
v_res_1592_ = l_Lean_Meta_MatcherApp_transform___redArg___lam__2(v_inst_1588_, v___f_1589_, v_xs_1590_, v_x_1591_);
lean_dec_ref(v_x_1591_);
return v_res_1592_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_MatcherApp_transform___redArg___lam__3(lean_object* v_fst_1593_, lean_object* v_fst_1594_, lean_object* v___x_1595_, lean_object* v___x_1596_, lean_object* v_toPure_1597_, lean_object* v_____do__lift_1598_){
_start:
{
lean_object* v___x_1599_; lean_object* v___x_1600_; lean_object* v___x_1601_; lean_object* v___x_1602_; lean_object* v___x_1603_; lean_object* v___x_1604_; 
v___x_1599_ = lean_array_push(v_fst_1593_, v_____do__lift_1598_);
v___x_1600_ = lean_nat_add(v_fst_1594_, v___x_1595_);
v___x_1601_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1601_, 0, v___x_1600_);
lean_ctor_set(v___x_1601_, 1, v___x_1596_);
v___x_1602_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1602_, 0, v___x_1599_);
lean_ctor_set(v___x_1602_, 1, v___x_1601_);
v___x_1603_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1603_, 0, v___x_1602_);
v___x_1604_ = lean_apply_2(v_toPure_1597_, lean_box(0), v___x_1603_);
return v___x_1604_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_MatcherApp_transform___redArg___lam__3___boxed(lean_object* v_fst_1605_, lean_object* v_fst_1606_, lean_object* v___x_1607_, lean_object* v___x_1608_, lean_object* v_toPure_1609_, lean_object* v_____do__lift_1610_){
_start:
{
lean_object* v_res_1611_; 
v_res_1611_ = l_Lean_Meta_MatcherApp_transform___redArg___lam__3(v_fst_1605_, v_fst_1606_, v___x_1607_, v___x_1608_, v_toPure_1609_, v_____do__lift_1610_);
lean_dec(v___x_1607_);
lean_dec(v_fst_1606_);
return v_res_1611_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_MatcherApp_transform___redArg___lam__4(uint8_t v_val_1612_, lean_object* v_a_1613_, lean_object* v___y_1614_, lean_object* v___y_1615_, lean_object* v___y_1616_, lean_object* v___y_1617_){
_start:
{
if (v_val_1612_ == 0)
{
lean_object* v___x_1619_; 
v___x_1619_ = l_Lean_Meta_mkEqRefl(v_a_1613_, v___y_1614_, v___y_1615_, v___y_1616_, v___y_1617_);
return v___x_1619_;
}
else
{
lean_object* v___x_1620_; 
v___x_1620_ = l_Lean_Meta_mkHEqRefl(v_a_1613_, v___y_1614_, v___y_1615_, v___y_1616_, v___y_1617_);
return v___x_1620_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_MatcherApp_transform___redArg___lam__4___boxed(lean_object* v_val_1621_, lean_object* v_a_1622_, lean_object* v___y_1623_, lean_object* v___y_1624_, lean_object* v___y_1625_, lean_object* v___y_1626_, lean_object* v___y_1627_){
_start:
{
uint8_t v_val_12409__boxed_1628_; lean_object* v_res_1629_; 
v_val_12409__boxed_1628_ = lean_unbox(v_val_1621_);
v_res_1629_ = l_Lean_Meta_MatcherApp_transform___redArg___lam__4(v_val_12409__boxed_1628_, v_a_1622_, v___y_1623_, v___y_1624_, v___y_1625_, v___y_1626_);
lean_dec(v___y_1626_);
lean_dec_ref(v___y_1625_);
lean_dec(v___y_1624_);
lean_dec_ref(v___y_1623_);
return v_res_1629_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_MatcherApp_transform___redArg___lam__5(lean_object* v_toPure_1630_, lean_object* v_inst_1631_, lean_object* v_toBind_1632_, lean_object* v_a_1633_, lean_object* v_x_1634_, lean_object* v___y_1635_){
_start:
{
lean_object* v_snd_1636_; lean_object* v_snd_1637_; lean_object* v_fst_1638_; lean_object* v___x_1640_; uint8_t v_isShared_1641_; uint8_t v_isSharedCheck_1686_; 
v_snd_1636_ = lean_ctor_get(v___y_1635_, 1);
lean_inc(v_snd_1636_);
v_snd_1637_ = lean_ctor_get(v_snd_1636_, 1);
lean_inc(v_snd_1637_);
v_fst_1638_ = lean_ctor_get(v___y_1635_, 0);
v_isSharedCheck_1686_ = !lean_is_exclusive(v___y_1635_);
if (v_isSharedCheck_1686_ == 0)
{
lean_object* v_unused_1687_; 
v_unused_1687_ = lean_ctor_get(v___y_1635_, 1);
lean_dec(v_unused_1687_);
v___x_1640_ = v___y_1635_;
v_isShared_1641_ = v_isSharedCheck_1686_;
goto v_resetjp_1639_;
}
else
{
lean_inc(v_fst_1638_);
lean_dec(v___y_1635_);
v___x_1640_ = lean_box(0);
v_isShared_1641_ = v_isSharedCheck_1686_;
goto v_resetjp_1639_;
}
v_resetjp_1639_:
{
lean_object* v_fst_1642_; lean_object* v___x_1644_; uint8_t v_isShared_1645_; uint8_t v_isSharedCheck_1684_; 
v_fst_1642_ = lean_ctor_get(v_snd_1636_, 0);
v_isSharedCheck_1684_ = !lean_is_exclusive(v_snd_1636_);
if (v_isSharedCheck_1684_ == 0)
{
lean_object* v_unused_1685_; 
v_unused_1685_ = lean_ctor_get(v_snd_1636_, 1);
lean_dec(v_unused_1685_);
v___x_1644_ = v_snd_1636_;
v_isShared_1645_ = v_isSharedCheck_1684_;
goto v_resetjp_1643_;
}
else
{
lean_inc(v_fst_1642_);
lean_dec(v_snd_1636_);
v___x_1644_ = lean_box(0);
v_isShared_1645_ = v_isSharedCheck_1684_;
goto v_resetjp_1643_;
}
v_resetjp_1643_:
{
lean_object* v_array_1646_; lean_object* v_start_1647_; lean_object* v_stop_1648_; uint8_t v___x_1649_; 
v_array_1646_ = lean_ctor_get(v_snd_1637_, 0);
v_start_1647_ = lean_ctor_get(v_snd_1637_, 1);
v_stop_1648_ = lean_ctor_get(v_snd_1637_, 2);
v___x_1649_ = lean_nat_dec_lt(v_start_1647_, v_stop_1648_);
if (v___x_1649_ == 0)
{
lean_object* v___x_1651_; 
lean_dec_ref(v_a_1633_);
lean_dec(v_toBind_1632_);
lean_dec(v_inst_1631_);
if (v_isShared_1645_ == 0)
{
v___x_1651_ = v___x_1644_;
goto v_reusejp_1650_;
}
else
{
lean_object* v_reuseFailAlloc_1657_; 
v_reuseFailAlloc_1657_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1657_, 0, v_fst_1642_);
lean_ctor_set(v_reuseFailAlloc_1657_, 1, v_snd_1637_);
v___x_1651_ = v_reuseFailAlloc_1657_;
goto v_reusejp_1650_;
}
v_reusejp_1650_:
{
lean_object* v___x_1653_; 
if (v_isShared_1641_ == 0)
{
lean_ctor_set(v___x_1640_, 1, v___x_1651_);
v___x_1653_ = v___x_1640_;
goto v_reusejp_1652_;
}
else
{
lean_object* v_reuseFailAlloc_1656_; 
v_reuseFailAlloc_1656_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1656_, 0, v_fst_1638_);
lean_ctor_set(v_reuseFailAlloc_1656_, 1, v___x_1651_);
v___x_1653_ = v_reuseFailAlloc_1656_;
goto v_reusejp_1652_;
}
v_reusejp_1652_:
{
lean_object* v___x_1654_; lean_object* v___x_1655_; 
v___x_1654_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1654_, 0, v___x_1653_);
v___x_1655_ = lean_apply_2(v_toPure_1630_, lean_box(0), v___x_1654_);
return v___x_1655_;
}
}
}
else
{
lean_object* v___x_1659_; uint8_t v_isShared_1660_; uint8_t v_isSharedCheck_1680_; 
lean_inc(v_stop_1648_);
lean_inc(v_start_1647_);
lean_inc_ref(v_array_1646_);
v_isSharedCheck_1680_ = !lean_is_exclusive(v_snd_1637_);
if (v_isSharedCheck_1680_ == 0)
{
lean_object* v_unused_1681_; lean_object* v_unused_1682_; lean_object* v_unused_1683_; 
v_unused_1681_ = lean_ctor_get(v_snd_1637_, 2);
lean_dec(v_unused_1681_);
v_unused_1682_ = lean_ctor_get(v_snd_1637_, 1);
lean_dec(v_unused_1682_);
v_unused_1683_ = lean_ctor_get(v_snd_1637_, 0);
lean_dec(v_unused_1683_);
v___x_1659_ = v_snd_1637_;
v_isShared_1660_ = v_isSharedCheck_1680_;
goto v_resetjp_1658_;
}
else
{
lean_dec(v_snd_1637_);
v___x_1659_ = lean_box(0);
v_isShared_1660_ = v_isSharedCheck_1680_;
goto v_resetjp_1658_;
}
v_resetjp_1658_:
{
lean_object* v___x_1661_; lean_object* v___x_1662_; lean_object* v___x_1663_; lean_object* v___x_1665_; 
v___x_1661_ = lean_array_fget(v_array_1646_, v_start_1647_);
v___x_1662_ = lean_unsigned_to_nat(1u);
v___x_1663_ = lean_nat_add(v_start_1647_, v___x_1662_);
lean_dec(v_start_1647_);
if (v_isShared_1660_ == 0)
{
lean_ctor_set(v___x_1659_, 1, v___x_1663_);
v___x_1665_ = v___x_1659_;
goto v_reusejp_1664_;
}
else
{
lean_object* v_reuseFailAlloc_1679_; 
v_reuseFailAlloc_1679_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_1679_, 0, v_array_1646_);
lean_ctor_set(v_reuseFailAlloc_1679_, 1, v___x_1663_);
lean_ctor_set(v_reuseFailAlloc_1679_, 2, v_stop_1648_);
v___x_1665_ = v_reuseFailAlloc_1679_;
goto v_reusejp_1664_;
}
v_reusejp_1664_:
{
if (lean_obj_tag(v___x_1661_) == 0)
{
lean_object* v___x_1667_; 
lean_dec_ref(v_a_1633_);
lean_dec(v_toBind_1632_);
lean_dec(v_inst_1631_);
if (v_isShared_1645_ == 0)
{
lean_ctor_set(v___x_1644_, 1, v___x_1665_);
v___x_1667_ = v___x_1644_;
goto v_reusejp_1666_;
}
else
{
lean_object* v_reuseFailAlloc_1673_; 
v_reuseFailAlloc_1673_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1673_, 0, v_fst_1642_);
lean_ctor_set(v_reuseFailAlloc_1673_, 1, v___x_1665_);
v___x_1667_ = v_reuseFailAlloc_1673_;
goto v_reusejp_1666_;
}
v_reusejp_1666_:
{
lean_object* v___x_1669_; 
if (v_isShared_1641_ == 0)
{
lean_ctor_set(v___x_1640_, 1, v___x_1667_);
v___x_1669_ = v___x_1640_;
goto v_reusejp_1668_;
}
else
{
lean_object* v_reuseFailAlloc_1672_; 
v_reuseFailAlloc_1672_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1672_, 0, v_fst_1638_);
lean_ctor_set(v_reuseFailAlloc_1672_, 1, v___x_1667_);
v___x_1669_ = v_reuseFailAlloc_1672_;
goto v_reusejp_1668_;
}
v_reusejp_1668_:
{
lean_object* v___x_1670_; lean_object* v___x_1671_; 
v___x_1670_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1670_, 0, v___x_1669_);
v___x_1671_ = lean_apply_2(v_toPure_1630_, lean_box(0), v___x_1670_);
return v___x_1671_;
}
}
}
else
{
lean_object* v_val_1674_; lean_object* v___f_1675_; lean_object* v___f_1676_; lean_object* v___x_1677_; lean_object* v___x_1678_; 
lean_del_object(v___x_1644_);
lean_del_object(v___x_1640_);
v_val_1674_ = lean_ctor_get(v___x_1661_, 0);
lean_inc(v_val_1674_);
lean_dec_ref_known(v___x_1661_, 1);
v___f_1675_ = lean_alloc_closure((void*)(l_Lean_Meta_MatcherApp_transform___redArg___lam__3___boxed), 6, 5);
lean_closure_set(v___f_1675_, 0, v_fst_1638_);
lean_closure_set(v___f_1675_, 1, v_fst_1642_);
lean_closure_set(v___f_1675_, 2, v___x_1662_);
lean_closure_set(v___f_1675_, 3, v___x_1665_);
lean_closure_set(v___f_1675_, 4, v_toPure_1630_);
v___f_1676_ = lean_alloc_closure((void*)(l_Lean_Meta_MatcherApp_transform___redArg___lam__4___boxed), 7, 2);
lean_closure_set(v___f_1676_, 0, v_val_1674_);
lean_closure_set(v___f_1676_, 1, v_a_1633_);
v___x_1677_ = lean_apply_2(v_inst_1631_, lean_box(0), v___f_1676_);
v___x_1678_ = lean_apply_4(v_toBind_1632_, lean_box(0), lean_box(0), v___x_1677_, v___f_1675_);
return v___x_1678_;
}
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_MatcherApp_transform___redArg___lam__6(lean_object* v_toPure_1688_, lean_object* v_____do__lift_1689_){
_start:
{
lean_object* v___x_1690_; 
v___x_1690_ = lean_apply_2(v_toPure_1688_, lean_box(0), v_____do__lift_1689_);
return v___x_1690_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_MatcherApp_transform___redArg___lam__7(lean_object* v_toPure_1691_, lean_object* v_____do__lift_1692_){
_start:
{
lean_object* v___x_1693_; 
v___x_1693_ = lean_apply_2(v_toPure_1691_, lean_box(0), v_____do__lift_1692_);
return v___x_1693_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_MatcherApp_transform___redArg___lam__8(lean_object* v_heq_1694_, lean_object* v_fst_1695_, lean_object* v___y_1696_, lean_object* v___y_1697_, lean_object* v___y_1698_, lean_object* v___y_1699_){
_start:
{
lean_object* v___x_1701_; 
v___x_1701_ = l_Lean_mkArrow(v_heq_1694_, v_fst_1695_, v___y_1698_, v___y_1699_);
return v___x_1701_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_MatcherApp_transform___redArg___lam__8___boxed(lean_object* v_heq_1702_, lean_object* v_fst_1703_, lean_object* v___y_1704_, lean_object* v___y_1705_, lean_object* v___y_1706_, lean_object* v___y_1707_, lean_object* v___y_1708_){
_start:
{
lean_object* v_res_1709_; 
v_res_1709_ = l_Lean_Meta_MatcherApp_transform___redArg___lam__8(v_heq_1702_, v_fst_1703_, v___y_1704_, v___y_1705_, v___y_1706_, v___y_1707_);
lean_dec(v___y_1707_);
lean_dec_ref(v___y_1706_);
lean_dec(v___y_1705_);
lean_dec_ref(v___y_1704_);
return v_res_1709_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_MatcherApp_transform___redArg___lam__9(lean_object* v_heq_1712_, lean_object* v_fst_1713_, lean_object* v_fst_1714_, lean_object* v___x_1715_, lean_object* v___x_1716_, lean_object* v_toPure_1717_, lean_object* v_____x_1718_){
_start:
{
uint8_t v___x_1719_; lean_object* v___x_1720_; lean_object* v___x_1721_; lean_object* v___x_1722_; lean_object* v___x_1723_; lean_object* v___x_1724_; lean_object* v___x_1725_; lean_object* v___x_1726_; lean_object* v___x_1727_; lean_object* v___x_1728_; lean_object* v___x_1729_; lean_object* v___x_1730_; 
v___x_1719_ = l_Lean_Expr_isHEq(v_heq_1712_);
v___x_1720_ = lean_box(v___x_1719_);
v___x_1721_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1721_, 0, v___x_1720_);
v___x_1722_ = lean_array_push(v_fst_1713_, v___x_1721_);
v___x_1723_ = ((lean_object*)(l_Lean_Meta_MatcherApp_transform___redArg___lam__9___closed__0));
v___x_1724_ = lean_array_push(v_fst_1714_, v___x_1723_);
v___x_1725_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1725_, 0, v___x_1715_);
lean_ctor_set(v___x_1725_, 1, v___x_1716_);
v___x_1726_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1726_, 0, v___x_1724_);
lean_ctor_set(v___x_1726_, 1, v___x_1725_);
v___x_1727_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1727_, 0, v___x_1722_);
lean_ctor_set(v___x_1727_, 1, v___x_1726_);
v___x_1728_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1728_, 0, v_____x_1718_);
lean_ctor_set(v___x_1728_, 1, v___x_1727_);
v___x_1729_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1729_, 0, v___x_1728_);
v___x_1730_ = lean_apply_2(v_toPure_1717_, lean_box(0), v___x_1729_);
return v___x_1730_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_MatcherApp_transform___redArg___lam__9___boxed(lean_object* v_heq_1731_, lean_object* v_fst_1732_, lean_object* v_fst_1733_, lean_object* v___x_1734_, lean_object* v___x_1735_, lean_object* v_toPure_1736_, lean_object* v_____x_1737_){
_start:
{
lean_object* v_res_1738_; 
v_res_1738_ = l_Lean_Meta_MatcherApp_transform___redArg___lam__9(v_heq_1731_, v_fst_1732_, v_fst_1733_, v___x_1734_, v___x_1735_, v_toPure_1736_, v_____x_1737_);
lean_dec_ref(v_heq_1731_);
return v_res_1738_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_MatcherApp_transform___redArg___lam__10(lean_object* v_fst_1739_, lean_object* v_fst_1740_, lean_object* v_fst_1741_, lean_object* v___x_1742_, lean_object* v___x_1743_, lean_object* v_toPure_1744_, lean_object* v_inst_1745_, lean_object* v_toBind_1746_, lean_object* v_heq_1747_){
_start:
{
lean_object* v___f_1748_; lean_object* v___f_1749_; lean_object* v___x_1750_; lean_object* v___x_1751_; 
lean_inc_ref(v_heq_1747_);
v___f_1748_ = lean_alloc_closure((void*)(l_Lean_Meta_MatcherApp_transform___redArg___lam__8___boxed), 7, 2);
lean_closure_set(v___f_1748_, 0, v_heq_1747_);
lean_closure_set(v___f_1748_, 1, v_fst_1739_);
v___f_1749_ = lean_alloc_closure((void*)(l_Lean_Meta_MatcherApp_transform___redArg___lam__9___boxed), 7, 6);
lean_closure_set(v___f_1749_, 0, v_heq_1747_);
lean_closure_set(v___f_1749_, 1, v_fst_1740_);
lean_closure_set(v___f_1749_, 2, v_fst_1741_);
lean_closure_set(v___f_1749_, 3, v___x_1742_);
lean_closure_set(v___f_1749_, 4, v___x_1743_);
lean_closure_set(v___f_1749_, 5, v_toPure_1744_);
v___x_1750_ = lean_apply_2(v_inst_1745_, lean_box(0), v___f_1748_);
v___x_1751_ = lean_apply_4(v_toBind_1746_, lean_box(0), lean_box(0), v___x_1750_, v___f_1749_);
return v___x_1751_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_MatcherApp_transform___redArg___lam__11(lean_object* v___x_1752_, lean_object* v_a_1753_, lean_object* v_inst_1754_, lean_object* v_toBind_1755_, lean_object* v___f_1756_, lean_object* v_fst_1757_, lean_object* v_fst_1758_, lean_object* v___x_1759_, lean_object* v___x_1760_, lean_object* v___x_1761_, lean_object* v_fst_1762_, lean_object* v_toPure_1763_, uint8_t v_isCasesOn_1764_, uint8_t v_____do__lift_1765_){
_start:
{
if (v_isCasesOn_1764_ == 0)
{
goto v___jp_1770_;
}
else
{
uint8_t v___x_1780_; 
v___x_1780_ = l_Lean_Expr_isFVar(v___x_1752_);
if (v___x_1780_ == 0)
{
goto v___jp_1770_;
}
else
{
lean_dec(v_toPure_1763_);
lean_dec(v_fst_1762_);
lean_dec_ref(v___x_1761_);
lean_dec_ref(v___x_1760_);
lean_dec(v___x_1759_);
lean_dec(v_fst_1758_);
lean_dec(v_fst_1757_);
goto v___jp_1766_;
}
}
v___jp_1766_:
{
lean_object* v___x_1767_; lean_object* v___x_1768_; lean_object* v___x_1769_; 
v___x_1767_ = lean_alloc_closure((void*)(l_Lean_Meta_mkEqHEq___boxed), 7, 2);
lean_closure_set(v___x_1767_, 0, v___x_1752_);
lean_closure_set(v___x_1767_, 1, v_a_1753_);
v___x_1768_ = lean_apply_2(v_inst_1754_, lean_box(0), v___x_1767_);
v___x_1769_ = lean_apply_4(v_toBind_1755_, lean_box(0), lean_box(0), v___x_1768_, v___f_1756_);
return v___x_1769_;
}
v___jp_1770_:
{
if (v_____do__lift_1765_ == 0)
{
lean_dec(v_toPure_1763_);
lean_dec(v_fst_1762_);
lean_dec_ref(v___x_1761_);
lean_dec_ref(v___x_1760_);
lean_dec(v___x_1759_);
lean_dec(v_fst_1758_);
lean_dec(v_fst_1757_);
goto v___jp_1766_;
}
else
{
lean_object* v___x_1771_; lean_object* v___x_1772_; lean_object* v___x_1773_; lean_object* v___x_1774_; lean_object* v___x_1775_; lean_object* v___x_1776_; lean_object* v___x_1777_; lean_object* v___x_1778_; lean_object* v___x_1779_; 
lean_dec(v___f_1756_);
lean_dec(v_toBind_1755_);
lean_dec(v_inst_1754_);
lean_dec_ref(v_a_1753_);
lean_dec_ref(v___x_1752_);
v___x_1771_ = lean_box(0);
v___x_1772_ = lean_array_push(v_fst_1757_, v___x_1771_);
v___x_1773_ = lean_array_push(v_fst_1758_, v___x_1759_);
v___x_1774_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1774_, 0, v___x_1760_);
lean_ctor_set(v___x_1774_, 1, v___x_1761_);
v___x_1775_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1775_, 0, v___x_1773_);
lean_ctor_set(v___x_1775_, 1, v___x_1774_);
v___x_1776_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1776_, 0, v___x_1772_);
lean_ctor_set(v___x_1776_, 1, v___x_1775_);
v___x_1777_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1777_, 0, v_fst_1762_);
lean_ctor_set(v___x_1777_, 1, v___x_1776_);
v___x_1778_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1778_, 0, v___x_1777_);
v___x_1779_ = lean_apply_2(v_toPure_1763_, lean_box(0), v___x_1778_);
return v___x_1779_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_MatcherApp_transform___redArg___lam__11___boxed(lean_object* v___x_1781_, lean_object* v_a_1782_, lean_object* v_inst_1783_, lean_object* v_toBind_1784_, lean_object* v___f_1785_, lean_object* v_fst_1786_, lean_object* v_fst_1787_, lean_object* v___x_1788_, lean_object* v___x_1789_, lean_object* v___x_1790_, lean_object* v_fst_1791_, lean_object* v_toPure_1792_, lean_object* v_isCasesOn_1793_, lean_object* v_____do__lift_1794_){
_start:
{
uint8_t v_isCasesOn_boxed_1795_; uint8_t v_____do__lift_12611__boxed_1796_; lean_object* v_res_1797_; 
v_isCasesOn_boxed_1795_ = lean_unbox(v_isCasesOn_1793_);
v_____do__lift_12611__boxed_1796_ = lean_unbox(v_____do__lift_1794_);
v_res_1797_ = l_Lean_Meta_MatcherApp_transform___redArg___lam__11(v___x_1781_, v_a_1782_, v_inst_1783_, v_toBind_1784_, v___f_1785_, v_fst_1786_, v_fst_1787_, v___x_1788_, v___x_1789_, v___x_1790_, v_fst_1791_, v_toPure_1792_, v_isCasesOn_boxed_1795_, v_____do__lift_12611__boxed_1796_);
return v_res_1797_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_MatcherApp_transform___redArg___lam__12(lean_object* v_toPure_1798_, uint8_t v_addEqualities_1799_, lean_object* v_inst_1800_, lean_object* v_toBind_1801_, uint8_t v_isCasesOn_1802_, lean_object* v_a_1803_, lean_object* v_x_1804_, lean_object* v___y_1805_){
_start:
{
lean_object* v_snd_1806_; lean_object* v_snd_1807_; lean_object* v_snd_1808_; lean_object* v_snd_1809_; lean_object* v_fst_1810_; lean_object* v___x_1812_; uint8_t v_isShared_1813_; uint8_t v_isSharedCheck_1917_; 
v_snd_1806_ = lean_ctor_get(v___y_1805_, 1);
lean_inc(v_snd_1806_);
v_snd_1807_ = lean_ctor_get(v_snd_1806_, 1);
lean_inc(v_snd_1807_);
v_snd_1808_ = lean_ctor_get(v_snd_1807_, 1);
lean_inc(v_snd_1808_);
v_snd_1809_ = lean_ctor_get(v_snd_1808_, 1);
lean_inc(v_snd_1809_);
v_fst_1810_ = lean_ctor_get(v___y_1805_, 0);
v_isSharedCheck_1917_ = !lean_is_exclusive(v___y_1805_);
if (v_isSharedCheck_1917_ == 0)
{
lean_object* v_unused_1918_; 
v_unused_1918_ = lean_ctor_get(v___y_1805_, 1);
lean_dec(v_unused_1918_);
v___x_1812_ = v___y_1805_;
v_isShared_1813_ = v_isSharedCheck_1917_;
goto v_resetjp_1811_;
}
else
{
lean_inc(v_fst_1810_);
lean_dec(v___y_1805_);
v___x_1812_ = lean_box(0);
v_isShared_1813_ = v_isSharedCheck_1917_;
goto v_resetjp_1811_;
}
v_resetjp_1811_:
{
lean_object* v_fst_1814_; lean_object* v___x_1816_; uint8_t v_isShared_1817_; uint8_t v_isSharedCheck_1915_; 
v_fst_1814_ = lean_ctor_get(v_snd_1806_, 0);
v_isSharedCheck_1915_ = !lean_is_exclusive(v_snd_1806_);
if (v_isSharedCheck_1915_ == 0)
{
lean_object* v_unused_1916_; 
v_unused_1916_ = lean_ctor_get(v_snd_1806_, 1);
lean_dec(v_unused_1916_);
v___x_1816_ = v_snd_1806_;
v_isShared_1817_ = v_isSharedCheck_1915_;
goto v_resetjp_1815_;
}
else
{
lean_inc(v_fst_1814_);
lean_dec(v_snd_1806_);
v___x_1816_ = lean_box(0);
v_isShared_1817_ = v_isSharedCheck_1915_;
goto v_resetjp_1815_;
}
v_resetjp_1815_:
{
lean_object* v_fst_1818_; lean_object* v___x_1820_; uint8_t v_isShared_1821_; uint8_t v_isSharedCheck_1913_; 
v_fst_1818_ = lean_ctor_get(v_snd_1807_, 0);
v_isSharedCheck_1913_ = !lean_is_exclusive(v_snd_1807_);
if (v_isSharedCheck_1913_ == 0)
{
lean_object* v_unused_1914_; 
v_unused_1914_ = lean_ctor_get(v_snd_1807_, 1);
lean_dec(v_unused_1914_);
v___x_1820_ = v_snd_1807_;
v_isShared_1821_ = v_isSharedCheck_1913_;
goto v_resetjp_1819_;
}
else
{
lean_inc(v_fst_1818_);
lean_dec(v_snd_1807_);
v___x_1820_ = lean_box(0);
v_isShared_1821_ = v_isSharedCheck_1913_;
goto v_resetjp_1819_;
}
v_resetjp_1819_:
{
lean_object* v_fst_1822_; lean_object* v___x_1824_; uint8_t v_isShared_1825_; uint8_t v_isSharedCheck_1911_; 
v_fst_1822_ = lean_ctor_get(v_snd_1808_, 0);
v_isSharedCheck_1911_ = !lean_is_exclusive(v_snd_1808_);
if (v_isSharedCheck_1911_ == 0)
{
lean_object* v_unused_1912_; 
v_unused_1912_ = lean_ctor_get(v_snd_1808_, 1);
lean_dec(v_unused_1912_);
v___x_1824_ = v_snd_1808_;
v_isShared_1825_ = v_isSharedCheck_1911_;
goto v_resetjp_1823_;
}
else
{
lean_inc(v_fst_1822_);
lean_dec(v_snd_1808_);
v___x_1824_ = lean_box(0);
v_isShared_1825_ = v_isSharedCheck_1911_;
goto v_resetjp_1823_;
}
v_resetjp_1823_:
{
lean_object* v_array_1826_; lean_object* v_start_1827_; lean_object* v_stop_1828_; uint8_t v___x_1829_; 
v_array_1826_ = lean_ctor_get(v_snd_1809_, 0);
v_start_1827_ = lean_ctor_get(v_snd_1809_, 1);
v_stop_1828_ = lean_ctor_get(v_snd_1809_, 2);
v___x_1829_ = lean_nat_dec_lt(v_start_1827_, v_stop_1828_);
if (v___x_1829_ == 0)
{
lean_object* v___x_1831_; 
lean_dec_ref(v_a_1803_);
lean_dec(v_toBind_1801_);
lean_dec(v_inst_1800_);
if (v_isShared_1825_ == 0)
{
v___x_1831_ = v___x_1824_;
goto v_reusejp_1830_;
}
else
{
lean_object* v_reuseFailAlloc_1843_; 
v_reuseFailAlloc_1843_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1843_, 0, v_fst_1822_);
lean_ctor_set(v_reuseFailAlloc_1843_, 1, v_snd_1809_);
v___x_1831_ = v_reuseFailAlloc_1843_;
goto v_reusejp_1830_;
}
v_reusejp_1830_:
{
lean_object* v___x_1833_; 
if (v_isShared_1821_ == 0)
{
lean_ctor_set(v___x_1820_, 1, v___x_1831_);
v___x_1833_ = v___x_1820_;
goto v_reusejp_1832_;
}
else
{
lean_object* v_reuseFailAlloc_1842_; 
v_reuseFailAlloc_1842_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1842_, 0, v_fst_1818_);
lean_ctor_set(v_reuseFailAlloc_1842_, 1, v___x_1831_);
v___x_1833_ = v_reuseFailAlloc_1842_;
goto v_reusejp_1832_;
}
v_reusejp_1832_:
{
lean_object* v___x_1835_; 
if (v_isShared_1817_ == 0)
{
lean_ctor_set(v___x_1816_, 1, v___x_1833_);
v___x_1835_ = v___x_1816_;
goto v_reusejp_1834_;
}
else
{
lean_object* v_reuseFailAlloc_1841_; 
v_reuseFailAlloc_1841_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1841_, 0, v_fst_1814_);
lean_ctor_set(v_reuseFailAlloc_1841_, 1, v___x_1833_);
v___x_1835_ = v_reuseFailAlloc_1841_;
goto v_reusejp_1834_;
}
v_reusejp_1834_:
{
lean_object* v___x_1837_; 
if (v_isShared_1813_ == 0)
{
lean_ctor_set(v___x_1812_, 1, v___x_1835_);
v___x_1837_ = v___x_1812_;
goto v_reusejp_1836_;
}
else
{
lean_object* v_reuseFailAlloc_1840_; 
v_reuseFailAlloc_1840_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1840_, 0, v_fst_1810_);
lean_ctor_set(v_reuseFailAlloc_1840_, 1, v___x_1835_);
v___x_1837_ = v_reuseFailAlloc_1840_;
goto v_reusejp_1836_;
}
v_reusejp_1836_:
{
lean_object* v___x_1838_; lean_object* v___x_1839_; 
v___x_1838_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1838_, 0, v___x_1837_);
v___x_1839_ = lean_apply_2(v_toPure_1798_, lean_box(0), v___x_1838_);
return v___x_1839_;
}
}
}
}
}
else
{
lean_object* v___x_1845_; uint8_t v_isShared_1846_; uint8_t v_isSharedCheck_1907_; 
lean_inc(v_stop_1828_);
lean_inc(v_start_1827_);
lean_inc_ref(v_array_1826_);
v_isSharedCheck_1907_ = !lean_is_exclusive(v_snd_1809_);
if (v_isSharedCheck_1907_ == 0)
{
lean_object* v_unused_1908_; lean_object* v_unused_1909_; lean_object* v_unused_1910_; 
v_unused_1908_ = lean_ctor_get(v_snd_1809_, 2);
lean_dec(v_unused_1908_);
v_unused_1909_ = lean_ctor_get(v_snd_1809_, 1);
lean_dec(v_unused_1909_);
v_unused_1910_ = lean_ctor_get(v_snd_1809_, 0);
lean_dec(v_unused_1910_);
v___x_1845_ = v_snd_1809_;
v_isShared_1846_ = v_isSharedCheck_1907_;
goto v_resetjp_1844_;
}
else
{
lean_dec(v_snd_1809_);
v___x_1845_ = lean_box(0);
v_isShared_1846_ = v_isSharedCheck_1907_;
goto v_resetjp_1844_;
}
v_resetjp_1844_:
{
lean_object* v_array_1847_; lean_object* v_start_1848_; lean_object* v_stop_1849_; lean_object* v___x_1850_; lean_object* v___x_1851_; lean_object* v___x_1852_; lean_object* v___x_1854_; 
v_array_1847_ = lean_ctor_get(v_fst_1822_, 0);
v_start_1848_ = lean_ctor_get(v_fst_1822_, 1);
v_stop_1849_ = lean_ctor_get(v_fst_1822_, 2);
v___x_1850_ = lean_array_fget(v_array_1826_, v_start_1827_);
v___x_1851_ = lean_unsigned_to_nat(1u);
v___x_1852_ = lean_nat_add(v_start_1827_, v___x_1851_);
lean_dec(v_start_1827_);
if (v_isShared_1846_ == 0)
{
lean_ctor_set(v___x_1845_, 1, v___x_1852_);
v___x_1854_ = v___x_1845_;
goto v_reusejp_1853_;
}
else
{
lean_object* v_reuseFailAlloc_1906_; 
v_reuseFailAlloc_1906_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_1906_, 0, v_array_1826_);
lean_ctor_set(v_reuseFailAlloc_1906_, 1, v___x_1852_);
lean_ctor_set(v_reuseFailAlloc_1906_, 2, v_stop_1828_);
v___x_1854_ = v_reuseFailAlloc_1906_;
goto v_reusejp_1853_;
}
v_reusejp_1853_:
{
uint8_t v___x_1855_; 
v___x_1855_ = lean_nat_dec_lt(v_start_1848_, v_stop_1849_);
if (v___x_1855_ == 0)
{
lean_object* v___x_1857_; 
lean_dec(v___x_1850_);
lean_dec_ref(v_a_1803_);
lean_dec(v_toBind_1801_);
lean_dec(v_inst_1800_);
if (v_isShared_1825_ == 0)
{
lean_ctor_set(v___x_1824_, 1, v___x_1854_);
v___x_1857_ = v___x_1824_;
goto v_reusejp_1856_;
}
else
{
lean_object* v_reuseFailAlloc_1869_; 
v_reuseFailAlloc_1869_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1869_, 0, v_fst_1822_);
lean_ctor_set(v_reuseFailAlloc_1869_, 1, v___x_1854_);
v___x_1857_ = v_reuseFailAlloc_1869_;
goto v_reusejp_1856_;
}
v_reusejp_1856_:
{
lean_object* v___x_1859_; 
if (v_isShared_1821_ == 0)
{
lean_ctor_set(v___x_1820_, 1, v___x_1857_);
v___x_1859_ = v___x_1820_;
goto v_reusejp_1858_;
}
else
{
lean_object* v_reuseFailAlloc_1868_; 
v_reuseFailAlloc_1868_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1868_, 0, v_fst_1818_);
lean_ctor_set(v_reuseFailAlloc_1868_, 1, v___x_1857_);
v___x_1859_ = v_reuseFailAlloc_1868_;
goto v_reusejp_1858_;
}
v_reusejp_1858_:
{
lean_object* v___x_1861_; 
if (v_isShared_1817_ == 0)
{
lean_ctor_set(v___x_1816_, 1, v___x_1859_);
v___x_1861_ = v___x_1816_;
goto v_reusejp_1860_;
}
else
{
lean_object* v_reuseFailAlloc_1867_; 
v_reuseFailAlloc_1867_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1867_, 0, v_fst_1814_);
lean_ctor_set(v_reuseFailAlloc_1867_, 1, v___x_1859_);
v___x_1861_ = v_reuseFailAlloc_1867_;
goto v_reusejp_1860_;
}
v_reusejp_1860_:
{
lean_object* v___x_1863_; 
if (v_isShared_1813_ == 0)
{
lean_ctor_set(v___x_1812_, 1, v___x_1861_);
v___x_1863_ = v___x_1812_;
goto v_reusejp_1862_;
}
else
{
lean_object* v_reuseFailAlloc_1866_; 
v_reuseFailAlloc_1866_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1866_, 0, v_fst_1810_);
lean_ctor_set(v_reuseFailAlloc_1866_, 1, v___x_1861_);
v___x_1863_ = v_reuseFailAlloc_1866_;
goto v_reusejp_1862_;
}
v_reusejp_1862_:
{
lean_object* v___x_1864_; lean_object* v___x_1865_; 
v___x_1864_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1864_, 0, v___x_1863_);
v___x_1865_ = lean_apply_2(v_toPure_1798_, lean_box(0), v___x_1864_);
return v___x_1865_;
}
}
}
}
}
else
{
lean_object* v___x_1871_; uint8_t v_isShared_1872_; uint8_t v_isSharedCheck_1902_; 
lean_inc(v_stop_1849_);
lean_inc(v_start_1848_);
lean_inc_ref(v_array_1847_);
v_isSharedCheck_1902_ = !lean_is_exclusive(v_fst_1822_);
if (v_isSharedCheck_1902_ == 0)
{
lean_object* v_unused_1903_; lean_object* v_unused_1904_; lean_object* v_unused_1905_; 
v_unused_1903_ = lean_ctor_get(v_fst_1822_, 2);
lean_dec(v_unused_1903_);
v_unused_1904_ = lean_ctor_get(v_fst_1822_, 1);
lean_dec(v_unused_1904_);
v_unused_1905_ = lean_ctor_get(v_fst_1822_, 0);
lean_dec(v_unused_1905_);
v___x_1871_ = v_fst_1822_;
v_isShared_1872_ = v_isSharedCheck_1902_;
goto v_resetjp_1870_;
}
else
{
lean_dec(v_fst_1822_);
v___x_1871_ = lean_box(0);
v_isShared_1872_ = v_isSharedCheck_1902_;
goto v_resetjp_1870_;
}
v_resetjp_1870_:
{
lean_object* v___x_1873_; lean_object* v___x_1874_; lean_object* v___x_1876_; 
v___x_1873_ = lean_array_fget(v_array_1847_, v_start_1848_);
v___x_1874_ = lean_nat_add(v_start_1848_, v___x_1851_);
lean_dec(v_start_1848_);
if (v_isShared_1872_ == 0)
{
lean_ctor_set(v___x_1871_, 1, v___x_1874_);
v___x_1876_ = v___x_1871_;
goto v_reusejp_1875_;
}
else
{
lean_object* v_reuseFailAlloc_1901_; 
v_reuseFailAlloc_1901_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_1901_, 0, v_array_1847_);
lean_ctor_set(v_reuseFailAlloc_1901_, 1, v___x_1874_);
lean_ctor_set(v_reuseFailAlloc_1901_, 2, v_stop_1849_);
v___x_1876_ = v_reuseFailAlloc_1901_;
goto v_reusejp_1875_;
}
v_reusejp_1875_:
{
if (v_addEqualities_1799_ == 0)
{
lean_dec(v___x_1873_);
lean_dec_ref(v_a_1803_);
lean_dec(v_toBind_1801_);
lean_dec(v_inst_1800_);
goto v___jp_1877_;
}
else
{
if (lean_obj_tag(v___x_1850_) == 0)
{
lean_object* v___f_1895_; lean_object* v___x_1896_; lean_object* v___f_1897_; lean_object* v___x_1898_; lean_object* v___x_1899_; lean_object* v___x_1900_; 
lean_del_object(v___x_1824_);
lean_del_object(v___x_1820_);
lean_del_object(v___x_1816_);
lean_del_object(v___x_1812_);
lean_inc_n(v_toBind_1801_, 2);
lean_inc_n(v_inst_1800_, 2);
lean_inc(v_toPure_1798_);
lean_inc_ref(v___x_1854_);
lean_inc_ref(v___x_1876_);
lean_inc(v_fst_1818_);
lean_inc(v_fst_1814_);
lean_inc(v_fst_1810_);
v___f_1895_ = lean_alloc_closure((void*)(l_Lean_Meta_MatcherApp_transform___redArg___lam__10), 9, 8);
lean_closure_set(v___f_1895_, 0, v_fst_1810_);
lean_closure_set(v___f_1895_, 1, v_fst_1814_);
lean_closure_set(v___f_1895_, 2, v_fst_1818_);
lean_closure_set(v___f_1895_, 3, v___x_1876_);
lean_closure_set(v___f_1895_, 4, v___x_1854_);
lean_closure_set(v___f_1895_, 5, v_toPure_1798_);
lean_closure_set(v___f_1895_, 6, v_inst_1800_);
lean_closure_set(v___f_1895_, 7, v_toBind_1801_);
v___x_1896_ = lean_box(v_isCasesOn_1802_);
lean_inc_ref(v_a_1803_);
v___f_1897_ = lean_alloc_closure((void*)(l_Lean_Meta_MatcherApp_transform___redArg___lam__11___boxed), 14, 13);
lean_closure_set(v___f_1897_, 0, v___x_1873_);
lean_closure_set(v___f_1897_, 1, v_a_1803_);
lean_closure_set(v___f_1897_, 2, v_inst_1800_);
lean_closure_set(v___f_1897_, 3, v_toBind_1801_);
lean_closure_set(v___f_1897_, 4, v___f_1895_);
lean_closure_set(v___f_1897_, 5, v_fst_1814_);
lean_closure_set(v___f_1897_, 6, v_fst_1818_);
lean_closure_set(v___f_1897_, 7, v___x_1850_);
lean_closure_set(v___f_1897_, 8, v___x_1876_);
lean_closure_set(v___f_1897_, 9, v___x_1854_);
lean_closure_set(v___f_1897_, 10, v_fst_1810_);
lean_closure_set(v___f_1897_, 11, v_toPure_1798_);
lean_closure_set(v___f_1897_, 12, v___x_1896_);
v___x_1898_ = lean_alloc_closure((void*)(l_Lean_Meta_isProof___boxed), 6, 1);
lean_closure_set(v___x_1898_, 0, v_a_1803_);
v___x_1899_ = lean_apply_2(v_inst_1800_, lean_box(0), v___x_1898_);
v___x_1900_ = lean_apply_4(v_toBind_1801_, lean_box(0), lean_box(0), v___x_1899_, v___f_1897_);
return v___x_1900_;
}
else
{
lean_dec(v___x_1873_);
lean_dec_ref(v_a_1803_);
lean_dec(v_toBind_1801_);
lean_dec(v_inst_1800_);
goto v___jp_1877_;
}
}
v___jp_1877_:
{
lean_object* v___x_1878_; lean_object* v___x_1879_; lean_object* v___x_1880_; lean_object* v___x_1882_; 
v___x_1878_ = lean_box(0);
v___x_1879_ = lean_array_push(v_fst_1814_, v___x_1878_);
v___x_1880_ = lean_array_push(v_fst_1818_, v___x_1850_);
if (v_isShared_1825_ == 0)
{
lean_ctor_set(v___x_1824_, 1, v___x_1854_);
lean_ctor_set(v___x_1824_, 0, v___x_1876_);
v___x_1882_ = v___x_1824_;
goto v_reusejp_1881_;
}
else
{
lean_object* v_reuseFailAlloc_1894_; 
v_reuseFailAlloc_1894_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1894_, 0, v___x_1876_);
lean_ctor_set(v_reuseFailAlloc_1894_, 1, v___x_1854_);
v___x_1882_ = v_reuseFailAlloc_1894_;
goto v_reusejp_1881_;
}
v_reusejp_1881_:
{
lean_object* v___x_1884_; 
if (v_isShared_1821_ == 0)
{
lean_ctor_set(v___x_1820_, 1, v___x_1882_);
lean_ctor_set(v___x_1820_, 0, v___x_1880_);
v___x_1884_ = v___x_1820_;
goto v_reusejp_1883_;
}
else
{
lean_object* v_reuseFailAlloc_1893_; 
v_reuseFailAlloc_1893_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1893_, 0, v___x_1880_);
lean_ctor_set(v_reuseFailAlloc_1893_, 1, v___x_1882_);
v___x_1884_ = v_reuseFailAlloc_1893_;
goto v_reusejp_1883_;
}
v_reusejp_1883_:
{
lean_object* v___x_1886_; 
if (v_isShared_1817_ == 0)
{
lean_ctor_set(v___x_1816_, 1, v___x_1884_);
lean_ctor_set(v___x_1816_, 0, v___x_1879_);
v___x_1886_ = v___x_1816_;
goto v_reusejp_1885_;
}
else
{
lean_object* v_reuseFailAlloc_1892_; 
v_reuseFailAlloc_1892_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1892_, 0, v___x_1879_);
lean_ctor_set(v_reuseFailAlloc_1892_, 1, v___x_1884_);
v___x_1886_ = v_reuseFailAlloc_1892_;
goto v_reusejp_1885_;
}
v_reusejp_1885_:
{
lean_object* v___x_1888_; 
if (v_isShared_1813_ == 0)
{
lean_ctor_set(v___x_1812_, 1, v___x_1886_);
v___x_1888_ = v___x_1812_;
goto v_reusejp_1887_;
}
else
{
lean_object* v_reuseFailAlloc_1891_; 
v_reuseFailAlloc_1891_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1891_, 0, v_fst_1810_);
lean_ctor_set(v_reuseFailAlloc_1891_, 1, v___x_1886_);
v___x_1888_ = v_reuseFailAlloc_1891_;
goto v_reusejp_1887_;
}
v_reusejp_1887_:
{
lean_object* v___x_1889_; lean_object* v___x_1890_; 
v___x_1889_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1889_, 0, v___x_1888_);
v___x_1890_ = lean_apply_2(v_toPure_1798_, lean_box(0), v___x_1889_);
return v___x_1890_;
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
LEAN_EXPORT lean_object* l_Lean_Meta_MatcherApp_transform___redArg___lam__12___boxed(lean_object* v_toPure_1919_, lean_object* v_addEqualities_1920_, lean_object* v_inst_1921_, lean_object* v_toBind_1922_, lean_object* v_isCasesOn_1923_, lean_object* v_a_1924_, lean_object* v_x_1925_, lean_object* v___y_1926_){
_start:
{
uint8_t v_addEqualities_boxed_1927_; uint8_t v_isCasesOn_boxed_1928_; lean_object* v_res_1929_; 
v_addEqualities_boxed_1927_ = lean_unbox(v_addEqualities_1920_);
v_isCasesOn_boxed_1928_ = lean_unbox(v_isCasesOn_1923_);
v_res_1929_ = l_Lean_Meta_MatcherApp_transform___redArg___lam__12(v_toPure_1919_, v_addEqualities_boxed_1927_, v_inst_1921_, v_toBind_1922_, v_isCasesOn_boxed_1928_, v_a_1924_, v_x_1925_, v___y_1926_);
return v_res_1929_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_MatcherApp_transform___redArg___lam__13(lean_object* v_fst_1930_, lean_object* v_fst_1931_, lean_object* v_____do__lift_1932_, lean_object* v_toPure_1933_, lean_object* v_____do__lift_1934_){
_start:
{
lean_object* v___x_1935_; lean_object* v___x_1936_; lean_object* v___x_1937_; lean_object* v___x_1938_; 
v___x_1935_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1935_, 0, v_fst_1930_);
lean_ctor_set(v___x_1935_, 1, v_fst_1931_);
v___x_1936_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1936_, 0, v_____do__lift_1934_);
lean_ctor_set(v___x_1936_, 1, v___x_1935_);
v___x_1937_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1937_, 0, v_____do__lift_1932_);
lean_ctor_set(v___x_1937_, 1, v___x_1936_);
v___x_1938_ = lean_apply_2(v_toPure_1933_, lean_box(0), v___x_1937_);
return v___x_1938_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_MatcherApp_transform___redArg___lam__14(lean_object* v_fst_1939_, lean_object* v_fst_1940_, lean_object* v_toPure_1941_, lean_object* v_fst_1942_, lean_object* v_inst_1943_, lean_object* v_toBind_1944_, lean_object* v_____do__lift_1945_){
_start:
{
lean_object* v___f_1946_; lean_object* v___x_1947_; lean_object* v___x_1948_; lean_object* v___x_1949_; 
v___f_1946_ = lean_alloc_closure((void*)(l_Lean_Meta_MatcherApp_transform___redArg___lam__13), 5, 4);
lean_closure_set(v___f_1946_, 0, v_fst_1939_);
lean_closure_set(v___f_1946_, 1, v_fst_1940_);
lean_closure_set(v___f_1946_, 2, v_____do__lift_1945_);
lean_closure_set(v___f_1946_, 3, v_toPure_1941_);
v___x_1947_ = lean_alloc_closure((void*)(l_Lean_Meta_getLevel___boxed), 6, 1);
lean_closure_set(v___x_1947_, 0, v_fst_1942_);
v___x_1948_ = lean_apply_2(v_inst_1943_, lean_box(0), v___x_1947_);
v___x_1949_ = lean_apply_4(v_toBind_1944_, lean_box(0), lean_box(0), v___x_1948_, v___f_1946_);
return v___x_1949_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_MatcherApp_transform___redArg___lam__15(lean_object* v_toPure_1950_, lean_object* v_inst_1951_, lean_object* v_toBind_1952_, lean_object* v_motiveArgs_1953_, lean_object* v_____s_1954_){
_start:
{
lean_object* v_snd_1955_; lean_object* v_snd_1956_; lean_object* v_fst_1957_; lean_object* v_fst_1958_; lean_object* v_fst_1959_; lean_object* v___f_1960_; uint8_t v___x_1961_; uint8_t v___x_1962_; uint8_t v___x_1963_; lean_object* v___x_1964_; lean_object* v___x_1965_; lean_object* v___x_1966_; lean_object* v___x_1967_; lean_object* v___x_1968_; lean_object* v___x_1969_; lean_object* v___x_1970_; lean_object* v___x_1971_; 
v_snd_1955_ = lean_ctor_get(v_____s_1954_, 1);
lean_inc(v_snd_1955_);
v_snd_1956_ = lean_ctor_get(v_snd_1955_, 1);
lean_inc(v_snd_1956_);
v_fst_1957_ = lean_ctor_get(v_____s_1954_, 0);
lean_inc_n(v_fst_1957_, 2);
lean_dec_ref(v_____s_1954_);
v_fst_1958_ = lean_ctor_get(v_snd_1955_, 0);
lean_inc(v_fst_1958_);
lean_dec(v_snd_1955_);
v_fst_1959_ = lean_ctor_get(v_snd_1956_, 0);
lean_inc(v_fst_1959_);
lean_dec(v_snd_1956_);
lean_inc(v_toBind_1952_);
lean_inc(v_inst_1951_);
v___f_1960_ = lean_alloc_closure((void*)(l_Lean_Meta_MatcherApp_transform___redArg___lam__14), 7, 6);
lean_closure_set(v___f_1960_, 0, v_fst_1958_);
lean_closure_set(v___f_1960_, 1, v_fst_1959_);
lean_closure_set(v___f_1960_, 2, v_toPure_1950_);
lean_closure_set(v___f_1960_, 3, v_fst_1957_);
lean_closure_set(v___f_1960_, 4, v_inst_1951_);
lean_closure_set(v___f_1960_, 5, v_toBind_1952_);
v___x_1961_ = 0;
v___x_1962_ = 1;
v___x_1963_ = 1;
v___x_1964_ = lean_box(v___x_1961_);
v___x_1965_ = lean_box(v___x_1962_);
v___x_1966_ = lean_box(v___x_1961_);
v___x_1967_ = lean_box(v___x_1962_);
v___x_1968_ = lean_box(v___x_1963_);
v___x_1969_ = lean_alloc_closure((void*)(l_Lean_Meta_mkLambdaFVars___boxed), 12, 7);
lean_closure_set(v___x_1969_, 0, v_motiveArgs_1953_);
lean_closure_set(v___x_1969_, 1, v_fst_1957_);
lean_closure_set(v___x_1969_, 2, v___x_1964_);
lean_closure_set(v___x_1969_, 3, v___x_1965_);
lean_closure_set(v___x_1969_, 4, v___x_1966_);
lean_closure_set(v___x_1969_, 5, v___x_1967_);
lean_closure_set(v___x_1969_, 6, v___x_1968_);
v___x_1970_ = lean_apply_2(v_inst_1951_, lean_box(0), v___x_1969_);
v___x_1971_ = lean_apply_4(v_toBind_1952_, lean_box(0), lean_box(0), v___x_1970_, v___f_1960_);
return v___x_1971_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_MatcherApp_transform___redArg___lam__16(lean_object* v_toMatcherInfo_1974_, lean_object* v_discrs_x27_1975_, lean_object* v_motiveArgs_1976_, lean_object* v_inst_1977_, lean_object* v___f_1978_, lean_object* v_toBind_1979_, lean_object* v___f_1980_, lean_object* v_motiveBody_x27_1981_){
_start:
{
lean_object* v_discrInfos_1982_; lean_object* v___x_1983_; lean_object* v_addHEqualities_1984_; lean_object* v___x_1985_; lean_object* v___x_1986_; lean_object* v___x_1987_; lean_object* v___x_1988_; lean_object* v___x_1989_; lean_object* v___x_1990_; lean_object* v___x_1991_; lean_object* v___x_1992_; size_t v_sz_1993_; size_t v___x_1994_; lean_object* v___x_1995_; lean_object* v___x_1996_; 
v_discrInfos_1982_ = lean_ctor_get(v_toMatcherInfo_1974_, 4);
lean_inc_ref(v_discrInfos_1982_);
lean_dec_ref(v_toMatcherInfo_1974_);
v___x_1983_ = lean_unsigned_to_nat(0u);
v_addHEqualities_1984_ = ((lean_object*)(l_Lean_Meta_MatcherApp_transform___redArg___lam__16___closed__0));
v___x_1985_ = lean_array_get_size(v_discrs_x27_1975_);
v___x_1986_ = l_Array_toSubarray___redArg(v_discrs_x27_1975_, v___x_1983_, v___x_1985_);
v___x_1987_ = lean_array_get_size(v_discrInfos_1982_);
v___x_1988_ = l_Array_toSubarray___redArg(v_discrInfos_1982_, v___x_1983_, v___x_1987_);
v___x_1989_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1989_, 0, v___x_1986_);
lean_ctor_set(v___x_1989_, 1, v___x_1988_);
v___x_1990_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1990_, 0, v_addHEqualities_1984_);
lean_ctor_set(v___x_1990_, 1, v___x_1989_);
v___x_1991_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1991_, 0, v_addHEqualities_1984_);
lean_ctor_set(v___x_1991_, 1, v___x_1990_);
v___x_1992_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1992_, 0, v_motiveBody_x27_1981_);
lean_ctor_set(v___x_1992_, 1, v___x_1991_);
v_sz_1993_ = lean_array_size(v_motiveArgs_1976_);
v___x_1994_ = ((size_t)0ULL);
v___x_1995_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop(lean_box(0), lean_box(0), lean_box(0), v_inst_1977_, v_motiveArgs_1976_, v___f_1978_, v_sz_1993_, v___x_1994_, v___x_1992_);
v___x_1996_ = lean_apply_4(v_toBind_1979_, lean_box(0), lean_box(0), v___x_1995_, v___f_1980_);
return v___x_1996_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_MatcherApp_transform___redArg___lam__17(lean_object* v_onMotive_1997_, lean_object* v_motiveArgs_1998_, lean_object* v_motiveBody_1999_, lean_object* v_toBind_2000_, lean_object* v___f_2001_, lean_object* v_____r_2002_){
_start:
{
lean_object* v___x_2003_; lean_object* v___x_2004_; 
v___x_2003_ = lean_apply_2(v_onMotive_1997_, v_motiveArgs_1998_, v_motiveBody_1999_);
v___x_2004_ = lean_apply_4(v_toBind_2000_, lean_box(0), lean_box(0), v___x_2003_, v___f_2001_);
return v___x_2004_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_MatcherApp_transform___redArg___lam__18(lean_object* v___f_2005_, lean_object* v_____r_2006_){
_start:
{
lean_object* v___x_2007_; 
v___x_2007_ = lean_apply_1(v___f_2005_, v_____r_2006_);
return v___x_2007_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_MatcherApp_transform___redArg___lam__19(lean_object* v_toPure_2008_, lean_object* v_inst_2009_, lean_object* v_toBind_2010_, lean_object* v_toMatcherInfo_2011_, lean_object* v_discrs_x27_2012_, lean_object* v_inst_2013_, lean_object* v___f_2014_, lean_object* v_onMotive_2015_, lean_object* v_discrs_2016_, lean_object* v_inst_2017_, lean_object* v_motiveArgs_2018_, lean_object* v_motiveBody_2019_){
_start:
{
lean_object* v___f_2020_; lean_object* v___f_2021_; lean_object* v___f_2022_; lean_object* v___x_2023_; lean_object* v___x_2024_; uint8_t v___x_2025_; 
lean_inc_ref_n(v_motiveArgs_2018_, 3);
lean_inc_n(v_toBind_2010_, 3);
v___f_2020_ = lean_alloc_closure((void*)(l_Lean_Meta_MatcherApp_transform___redArg___lam__15), 5, 4);
lean_closure_set(v___f_2020_, 0, v_toPure_2008_);
lean_closure_set(v___f_2020_, 1, v_inst_2009_);
lean_closure_set(v___f_2020_, 2, v_toBind_2010_);
lean_closure_set(v___f_2020_, 3, v_motiveArgs_2018_);
lean_inc_ref(v_inst_2013_);
v___f_2021_ = lean_alloc_closure((void*)(l_Lean_Meta_MatcherApp_transform___redArg___lam__16), 8, 7);
lean_closure_set(v___f_2021_, 0, v_toMatcherInfo_2011_);
lean_closure_set(v___f_2021_, 1, v_discrs_x27_2012_);
lean_closure_set(v___f_2021_, 2, v_motiveArgs_2018_);
lean_closure_set(v___f_2021_, 3, v_inst_2013_);
lean_closure_set(v___f_2021_, 4, v___f_2014_);
lean_closure_set(v___f_2021_, 5, v_toBind_2010_);
lean_closure_set(v___f_2021_, 6, v___f_2020_);
lean_inc_ref(v___f_2021_);
lean_inc_ref(v_motiveBody_2019_);
lean_inc(v_onMotive_2015_);
v___f_2022_ = lean_alloc_closure((void*)(l_Lean_Meta_MatcherApp_transform___redArg___lam__17), 6, 5);
lean_closure_set(v___f_2022_, 0, v_onMotive_2015_);
lean_closure_set(v___f_2022_, 1, v_motiveArgs_2018_);
lean_closure_set(v___f_2022_, 2, v_motiveBody_2019_);
lean_closure_set(v___f_2022_, 3, v_toBind_2010_);
lean_closure_set(v___f_2022_, 4, v___f_2021_);
v___x_2023_ = lean_array_get_size(v_motiveArgs_2018_);
v___x_2024_ = lean_array_get_size(v_discrs_2016_);
v___x_2025_ = lean_nat_dec_eq(v___x_2023_, v___x_2024_);
if (v___x_2025_ == 0)
{
lean_object* v___f_2026_; lean_object* v___x_2027_; lean_object* v___x_2028_; lean_object* v___x_2029_; lean_object* v___x_2030_; lean_object* v___x_2031_; lean_object* v___x_2032_; lean_object* v___x_2033_; lean_object* v___x_2034_; lean_object* v___x_2035_; 
lean_dec_ref(v___f_2021_);
lean_dec_ref(v_motiveBody_2019_);
lean_dec_ref(v_motiveArgs_2018_);
lean_dec(v_onMotive_2015_);
v___f_2026_ = lean_alloc_closure((void*)(l_Lean_Meta_MatcherApp_transform___redArg___lam__18), 2, 1);
lean_closure_set(v___f_2026_, 0, v___f_2022_);
v___x_2027_ = lean_obj_once(&l_Lean_Meta_MatcherApp_addArg___lam__0___closed__3, &l_Lean_Meta_MatcherApp_addArg___lam__0___closed__3_once, _init_l_Lean_Meta_MatcherApp_addArg___lam__0___closed__3);
v___x_2028_ = l_Nat_reprFast(v___x_2024_);
v___x_2029_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_2029_, 0, v___x_2028_);
v___x_2030_ = l_Lean_MessageData_ofFormat(v___x_2029_);
v___x_2031_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_2031_, 0, v___x_2027_);
lean_ctor_set(v___x_2031_, 1, v___x_2030_);
v___x_2032_ = lean_obj_once(&l_Lean_Meta_MatcherApp_addArg___lam__0___closed__5, &l_Lean_Meta_MatcherApp_addArg___lam__0___closed__5_once, _init_l_Lean_Meta_MatcherApp_addArg___lam__0___closed__5);
v___x_2033_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_2033_, 0, v___x_2031_);
lean_ctor_set(v___x_2033_, 1, v___x_2032_);
v___x_2034_ = l_Lean_throwError___redArg(v_inst_2013_, v_inst_2017_, v___x_2033_);
v___x_2035_ = lean_apply_4(v_toBind_2010_, lean_box(0), lean_box(0), v___x_2034_, v___f_2026_);
return v___x_2035_;
}
else
{
lean_object* v___x_2036_; lean_object* v___x_2037_; 
lean_dec_ref(v___f_2022_);
lean_dec_ref(v_inst_2017_);
lean_dec_ref(v_inst_2013_);
v___x_2036_ = lean_box(0);
v___x_2037_ = l_Lean_Meta_MatcherApp_transform___redArg___lam__17(v_onMotive_2015_, v_motiveArgs_2018_, v_motiveBody_2019_, v_toBind_2010_, v___f_2021_, v___x_2036_);
return v___x_2037_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_MatcherApp_transform___redArg___lam__19___boxed(lean_object* v_toPure_2038_, lean_object* v_inst_2039_, lean_object* v_toBind_2040_, lean_object* v_toMatcherInfo_2041_, lean_object* v_discrs_x27_2042_, lean_object* v_inst_2043_, lean_object* v___f_2044_, lean_object* v_onMotive_2045_, lean_object* v_discrs_2046_, lean_object* v_inst_2047_, lean_object* v_motiveArgs_2048_, lean_object* v_motiveBody_2049_){
_start:
{
lean_object* v_res_2050_; 
v_res_2050_ = l_Lean_Meta_MatcherApp_transform___redArg___lam__19(v_toPure_2038_, v_inst_2039_, v_toBind_2040_, v_toMatcherInfo_2041_, v_discrs_x27_2042_, v_inst_2043_, v___f_2044_, v_onMotive_2045_, v_discrs_2046_, v_inst_2047_, v_motiveArgs_2048_, v_motiveBody_2049_);
lean_dec_ref(v_discrs_2046_);
return v_res_2050_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_MatcherApp_transform___redArg___lam__20(lean_object* v_fst_2051_, lean_object* v_numParams_2052_, lean_object* v_numDiscrs_2053_, lean_object* v_altInfos_2054_, lean_object* v_uElimPos_x3f_2055_, lean_object* v_snd_2056_, lean_object* v_overlaps_2057_, lean_object* v_matcherName_2058_, lean_object* v_matcherLevels_2059_, lean_object* v_params_x27_2060_, lean_object* v_fst_2061_, lean_object* v_discrs_x27_2062_, lean_object* v_fst_2063_, lean_object* v_toPure_2064_, lean_object* v_____do__lift_2065_){
_start:
{
lean_object* v_remaining_x27_2066_; lean_object* v___x_2067_; lean_object* v___x_2068_; lean_object* v___x_2069_; 
v_remaining_x27_2066_ = l_Array_append___redArg(v_fst_2051_, v_____do__lift_2065_);
v___x_2067_ = lean_alloc_ctor(0, 6, 0);
lean_ctor_set(v___x_2067_, 0, v_numParams_2052_);
lean_ctor_set(v___x_2067_, 1, v_numDiscrs_2053_);
lean_ctor_set(v___x_2067_, 2, v_altInfos_2054_);
lean_ctor_set(v___x_2067_, 3, v_uElimPos_x3f_2055_);
lean_ctor_set(v___x_2067_, 4, v_snd_2056_);
lean_ctor_set(v___x_2067_, 5, v_overlaps_2057_);
v___x_2068_ = lean_alloc_ctor(0, 8, 0);
lean_ctor_set(v___x_2068_, 0, v___x_2067_);
lean_ctor_set(v___x_2068_, 1, v_matcherName_2058_);
lean_ctor_set(v___x_2068_, 2, v_matcherLevels_2059_);
lean_ctor_set(v___x_2068_, 3, v_params_x27_2060_);
lean_ctor_set(v___x_2068_, 4, v_fst_2061_);
lean_ctor_set(v___x_2068_, 5, v_discrs_x27_2062_);
lean_ctor_set(v___x_2068_, 6, v_fst_2063_);
lean_ctor_set(v___x_2068_, 7, v_remaining_x27_2066_);
v___x_2069_ = lean_apply_2(v_toPure_2064_, lean_box(0), v___x_2068_);
return v___x_2069_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_MatcherApp_transform___redArg___lam__20___boxed(lean_object* v_fst_2070_, lean_object* v_numParams_2071_, lean_object* v_numDiscrs_2072_, lean_object* v_altInfos_2073_, lean_object* v_uElimPos_x3f_2074_, lean_object* v_snd_2075_, lean_object* v_overlaps_2076_, lean_object* v_matcherName_2077_, lean_object* v_matcherLevels_2078_, lean_object* v_params_x27_2079_, lean_object* v_fst_2080_, lean_object* v_discrs_x27_2081_, lean_object* v_fst_2082_, lean_object* v_toPure_2083_, lean_object* v_____do__lift_2084_){
_start:
{
lean_object* v_res_2085_; 
v_res_2085_ = l_Lean_Meta_MatcherApp_transform___redArg___lam__20(v_fst_2070_, v_numParams_2071_, v_numDiscrs_2072_, v_altInfos_2073_, v_uElimPos_x3f_2074_, v_snd_2075_, v_overlaps_2076_, v_matcherName_2077_, v_matcherLevels_2078_, v_params_x27_2079_, v_fst_2080_, v_discrs_x27_2081_, v_fst_2082_, v_toPure_2083_, v_____do__lift_2084_);
lean_dec_ref(v_____do__lift_2084_);
return v_res_2085_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_MatcherApp_transform___redArg___lam__21(lean_object* v_fst_2086_, lean_object* v_numParams_2087_, lean_object* v_numDiscrs_2088_, lean_object* v_altInfos_2089_, lean_object* v_uElimPos_x3f_2090_, lean_object* v_snd_2091_, lean_object* v_overlaps_2092_, lean_object* v_matcherName_2093_, lean_object* v_matcherLevels_2094_, lean_object* v_params_x27_2095_, lean_object* v_fst_2096_, lean_object* v_discrs_x27_2097_, lean_object* v_toPure_2098_, lean_object* v_onRemaining_2099_, lean_object* v_remaining_2100_, lean_object* v_toBind_2101_, lean_object* v_____s_2102_){
_start:
{
lean_object* v_fst_2103_; lean_object* v___f_2104_; lean_object* v___x_2105_; lean_object* v___x_2106_; 
v_fst_2103_ = lean_ctor_get(v_____s_2102_, 0);
lean_inc(v_fst_2103_);
lean_dec_ref(v_____s_2102_);
v___f_2104_ = lean_alloc_closure((void*)(l_Lean_Meta_MatcherApp_transform___redArg___lam__20___boxed), 15, 14);
lean_closure_set(v___f_2104_, 0, v_fst_2086_);
lean_closure_set(v___f_2104_, 1, v_numParams_2087_);
lean_closure_set(v___f_2104_, 2, v_numDiscrs_2088_);
lean_closure_set(v___f_2104_, 3, v_altInfos_2089_);
lean_closure_set(v___f_2104_, 4, v_uElimPos_x3f_2090_);
lean_closure_set(v___f_2104_, 5, v_snd_2091_);
lean_closure_set(v___f_2104_, 6, v_overlaps_2092_);
lean_closure_set(v___f_2104_, 7, v_matcherName_2093_);
lean_closure_set(v___f_2104_, 8, v_matcherLevels_2094_);
lean_closure_set(v___f_2104_, 9, v_params_x27_2095_);
lean_closure_set(v___f_2104_, 10, v_fst_2096_);
lean_closure_set(v___f_2104_, 11, v_discrs_x27_2097_);
lean_closure_set(v___f_2104_, 12, v_fst_2103_);
lean_closure_set(v___f_2104_, 13, v_toPure_2098_);
v___x_2105_ = lean_apply_1(v_onRemaining_2099_, v_remaining_2100_);
v___x_2106_ = lean_apply_4(v_toBind_2101_, lean_box(0), lean_box(0), v___x_2105_, v___f_2104_);
return v___x_2106_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_MatcherApp_transform___redArg___lam__21___boxed(lean_object** _args){
lean_object* v_fst_2107_ = _args[0];
lean_object* v_numParams_2108_ = _args[1];
lean_object* v_numDiscrs_2109_ = _args[2];
lean_object* v_altInfos_2110_ = _args[3];
lean_object* v_uElimPos_x3f_2111_ = _args[4];
lean_object* v_snd_2112_ = _args[5];
lean_object* v_overlaps_2113_ = _args[6];
lean_object* v_matcherName_2114_ = _args[7];
lean_object* v_matcherLevels_2115_ = _args[8];
lean_object* v_params_x27_2116_ = _args[9];
lean_object* v_fst_2117_ = _args[10];
lean_object* v_discrs_x27_2118_ = _args[11];
lean_object* v_toPure_2119_ = _args[12];
lean_object* v_onRemaining_2120_ = _args[13];
lean_object* v_remaining_2121_ = _args[14];
lean_object* v_toBind_2122_ = _args[15];
lean_object* v_____s_2123_ = _args[16];
_start:
{
lean_object* v_res_2124_; 
v_res_2124_ = l_Lean_Meta_MatcherApp_transform___redArg___lam__21(v_fst_2107_, v_numParams_2108_, v_numDiscrs_2109_, v_altInfos_2110_, v_uElimPos_x3f_2111_, v_snd_2112_, v_overlaps_2113_, v_matcherName_2114_, v_matcherLevels_2115_, v_params_x27_2116_, v_fst_2117_, v_discrs_x27_2118_, v_toPure_2119_, v_onRemaining_2120_, v_remaining_2121_, v_toBind_2122_, v_____s_2123_);
return v_res_2124_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_MatcherApp_transform___redArg___lam__22(lean_object* v_toPure_2125_, lean_object* v_next_2126_, lean_object* v_G_2127_, lean_object* v_____do__lift_2128_){
_start:
{
if (lean_obj_tag(v_____do__lift_2128_) == 0)
{
lean_object* v_a_2129_; lean_object* v___x_2130_; 
lean_dec(v_G_2127_);
v_a_2129_ = lean_ctor_get(v_____do__lift_2128_, 0);
lean_inc(v_a_2129_);
lean_dec_ref_known(v_____do__lift_2128_, 1);
v___x_2130_ = lean_apply_2(v_toPure_2125_, lean_box(0), v_a_2129_);
return v___x_2130_;
}
else
{
lean_object* v_a_2131_; lean_object* v___x_2132_; lean_object* v___x_2133_; lean_object* v___x_2134_; 
lean_dec(v_toPure_2125_);
v_a_2131_ = lean_ctor_get(v_____do__lift_2128_, 0);
lean_inc(v_a_2131_);
lean_dec_ref_known(v_____do__lift_2128_, 1);
v___x_2132_ = lean_unsigned_to_nat(1u);
v___x_2133_ = lean_nat_add(v_next_2126_, v___x_2132_);
v___x_2134_ = lean_apply_4(v_G_2127_, v___x_2133_, v_a_2131_, lean_box(0), lean_box(0));
return v___x_2134_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_MatcherApp_transform___redArg___lam__22___boxed(lean_object* v_toPure_2135_, lean_object* v_next_2136_, lean_object* v_G_2137_, lean_object* v_____do__lift_2138_){
_start:
{
lean_object* v_res_2139_; 
v_res_2139_ = l_Lean_Meta_MatcherApp_transform___redArg___lam__22(v_toPure_2135_, v_next_2136_, v_G_2137_, v_____do__lift_2138_);
lean_dec(v_next_2136_);
return v_res_2139_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_MatcherApp_transform___redArg___lam__23(lean_object* v_xs_2140_, lean_object* v_ys4_2141_, uint8_t v___x_2142_, uint8_t v___x_2143_, lean_object* v_inst_2144_, lean_object* v_alt_x27_2145_){
_start:
{
lean_object* v___x_2146_; uint8_t v___x_2147_; lean_object* v___x_2148_; lean_object* v___x_2149_; lean_object* v___x_2150_; lean_object* v___x_2151_; lean_object* v___x_2152_; lean_object* v___x_2153_; lean_object* v___x_2154_; 
v___x_2146_ = l_Array_append___redArg(v_xs_2140_, v_ys4_2141_);
v___x_2147_ = 1;
v___x_2148_ = lean_box(v___x_2142_);
v___x_2149_ = lean_box(v___x_2143_);
v___x_2150_ = lean_box(v___x_2142_);
v___x_2151_ = lean_box(v___x_2143_);
v___x_2152_ = lean_box(v___x_2147_);
v___x_2153_ = lean_alloc_closure((void*)(l_Lean_Meta_mkLambdaFVars___boxed), 12, 7);
lean_closure_set(v___x_2153_, 0, v___x_2146_);
lean_closure_set(v___x_2153_, 1, v_alt_x27_2145_);
lean_closure_set(v___x_2153_, 2, v___x_2148_);
lean_closure_set(v___x_2153_, 3, v___x_2149_);
lean_closure_set(v___x_2153_, 4, v___x_2150_);
lean_closure_set(v___x_2153_, 5, v___x_2151_);
lean_closure_set(v___x_2153_, 6, v___x_2152_);
v___x_2154_ = lean_apply_2(v_inst_2144_, lean_box(0), v___x_2153_);
return v___x_2154_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_MatcherApp_transform___redArg___lam__23___boxed(lean_object* v_xs_2155_, lean_object* v_ys4_2156_, lean_object* v___x_2157_, lean_object* v___x_2158_, lean_object* v_inst_2159_, lean_object* v_alt_x27_2160_){
_start:
{
uint8_t v___x_13064__boxed_2161_; uint8_t v___x_13065__boxed_2162_; lean_object* v_res_2163_; 
v___x_13064__boxed_2161_ = lean_unbox(v___x_2157_);
v___x_13065__boxed_2162_ = lean_unbox(v___x_2158_);
v_res_2163_ = l_Lean_Meta_MatcherApp_transform___redArg___lam__23(v_xs_2155_, v_ys4_2156_, v___x_13064__boxed_2161_, v___x_13065__boxed_2162_, v_inst_2159_, v_alt_x27_2160_);
lean_dec_ref(v_ys4_2156_);
return v_res_2163_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_MatcherApp_transform___redArg___lam__24(lean_object* v_xs_2164_, lean_object* v_remaining_x27_2165_, lean_object* v_ys4_2166_, lean_object* v_onAlt_2167_, lean_object* v_next_2168_, lean_object* v_altType_2169_, lean_object* v_toBind_2170_, lean_object* v___f_2171_, lean_object* v_alt_2172_){
_start:
{
lean_object* v___x_2173_; lean_object* v___x_2174_; lean_object* v___x_2175_; 
lean_inc_ref(v_remaining_x27_2165_);
lean_inc_ref(v_xs_2164_);
v___x_2173_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_2173_, 0, v_xs_2164_);
lean_ctor_set(v___x_2173_, 1, v_xs_2164_);
lean_ctor_set(v___x_2173_, 2, v_remaining_x27_2165_);
lean_ctor_set(v___x_2173_, 3, v_remaining_x27_2165_);
lean_ctor_set(v___x_2173_, 4, v_ys4_2166_);
v___x_2174_ = lean_apply_4(v_onAlt_2167_, v_next_2168_, v_altType_2169_, v___x_2173_, v_alt_2172_);
v___x_2175_ = lean_apply_4(v_toBind_2170_, lean_box(0), lean_box(0), v___x_2174_, v___f_2171_);
return v___x_2175_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_MatcherApp_transform___redArg___lam__25(lean_object* v___x_2176_, lean_object* v_xs_2177_, lean_object* v_inst_2178_, lean_object* v_toBind_2179_, lean_object* v___f_2180_, lean_object* v_inst_2181_, lean_object* v_inst_2182_, lean_object* v_names_2183_){
_start:
{
lean_object* v___x_2184_; lean_object* v___x_2185_; lean_object* v___x_2186_; lean_object* v___x_2187_; 
lean_inc_ref(v_xs_2177_);
v___x_2184_ = lean_alloc_closure((void*)(l_Lean_Meta_instantiateLambda___boxed), 7, 2);
lean_closure_set(v___x_2184_, 0, v___x_2176_);
lean_closure_set(v___x_2184_, 1, v_xs_2177_);
v___x_2185_ = lean_apply_2(v_inst_2178_, lean_box(0), v___x_2184_);
v___x_2186_ = lean_apply_4(v_toBind_2179_, lean_box(0), lean_box(0), v___x_2185_, v___f_2180_);
v___x_2187_ = l_Lean_Meta_MatcherApp_withUserNames___redArg(v_inst_2181_, v_inst_2182_, v_xs_2177_, v_names_2183_, v___x_2186_);
return v___x_2187_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_MatcherApp_transform___redArg___lam__26(lean_object* v_xs_2188_, uint8_t v___x_2189_, uint8_t v___x_2190_, lean_object* v_inst_2191_, lean_object* v_remaining_x27_2192_, lean_object* v_onAlt_2193_, lean_object* v_next_2194_, lean_object* v_toBind_2195_, lean_object* v___x_2196_, lean_object* v_inst_2197_, lean_object* v_inst_2198_, lean_object* v___f_2199_, lean_object* v_ys4_2200_, lean_object* v_altType_2201_){
_start:
{
lean_object* v___x_2202_; lean_object* v___x_2203_; lean_object* v___f_2204_; lean_object* v___f_2205_; lean_object* v___f_2206_; lean_object* v___x_2207_; lean_object* v___x_2208_; 
v___x_2202_ = lean_box(v___x_2189_);
v___x_2203_ = lean_box(v___x_2190_);
lean_inc(v_inst_2191_);
lean_inc_ref(v_ys4_2200_);
lean_inc_ref_n(v_xs_2188_, 2);
v___f_2204_ = lean_alloc_closure((void*)(l_Lean_Meta_MatcherApp_transform___redArg___lam__23___boxed), 6, 5);
lean_closure_set(v___f_2204_, 0, v_xs_2188_);
lean_closure_set(v___f_2204_, 1, v_ys4_2200_);
lean_closure_set(v___f_2204_, 2, v___x_2202_);
lean_closure_set(v___f_2204_, 3, v___x_2203_);
lean_closure_set(v___f_2204_, 4, v_inst_2191_);
lean_inc_n(v_toBind_2195_, 2);
v___f_2205_ = lean_alloc_closure((void*)(l_Lean_Meta_MatcherApp_transform___redArg___lam__24), 9, 8);
lean_closure_set(v___f_2205_, 0, v_xs_2188_);
lean_closure_set(v___f_2205_, 1, v_remaining_x27_2192_);
lean_closure_set(v___f_2205_, 2, v_ys4_2200_);
lean_closure_set(v___f_2205_, 3, v_onAlt_2193_);
lean_closure_set(v___f_2205_, 4, v_next_2194_);
lean_closure_set(v___f_2205_, 5, v_altType_2201_);
lean_closure_set(v___f_2205_, 6, v_toBind_2195_);
lean_closure_set(v___f_2205_, 7, v___f_2204_);
lean_inc_ref(v_inst_2198_);
lean_inc_ref(v_inst_2197_);
lean_inc_ref(v___x_2196_);
v___f_2206_ = lean_alloc_closure((void*)(l_Lean_Meta_MatcherApp_transform___redArg___lam__25), 8, 7);
lean_closure_set(v___f_2206_, 0, v___x_2196_);
lean_closure_set(v___f_2206_, 1, v_xs_2188_);
lean_closure_set(v___f_2206_, 2, v_inst_2191_);
lean_closure_set(v___f_2206_, 3, v_toBind_2195_);
lean_closure_set(v___f_2206_, 4, v___f_2205_);
lean_closure_set(v___f_2206_, 5, v_inst_2197_);
lean_closure_set(v___f_2206_, 6, v_inst_2198_);
v___x_2207_ = l_Lean_Meta_lambdaTelescope___redArg(v_inst_2197_, v_inst_2198_, v___x_2196_, v___f_2199_, v___x_2189_);
v___x_2208_ = lean_apply_4(v_toBind_2195_, lean_box(0), lean_box(0), v___x_2207_, v___f_2206_);
return v___x_2208_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_MatcherApp_transform___redArg___lam__26___boxed(lean_object* v_xs_2209_, lean_object* v___x_2210_, lean_object* v___x_2211_, lean_object* v_inst_2212_, lean_object* v_remaining_x27_2213_, lean_object* v_onAlt_2214_, lean_object* v_next_2215_, lean_object* v_toBind_2216_, lean_object* v___x_2217_, lean_object* v_inst_2218_, lean_object* v_inst_2219_, lean_object* v___f_2220_, lean_object* v_ys4_2221_, lean_object* v_altType_2222_){
_start:
{
uint8_t v___x_13117__boxed_2223_; uint8_t v___x_13118__boxed_2224_; lean_object* v_res_2225_; 
v___x_13117__boxed_2223_ = lean_unbox(v___x_2210_);
v___x_13118__boxed_2224_ = lean_unbox(v___x_2211_);
v_res_2225_ = l_Lean_Meta_MatcherApp_transform___redArg___lam__26(v_xs_2209_, v___x_13117__boxed_2223_, v___x_13118__boxed_2224_, v_inst_2212_, v_remaining_x27_2213_, v_onAlt_2214_, v_next_2215_, v_toBind_2216_, v___x_2217_, v_inst_2218_, v_inst_2219_, v___f_2220_, v_ys4_2221_, v_altType_2222_);
return v_res_2225_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_MatcherApp_transform___redArg___lam__27(uint8_t v___x_2226_, uint8_t v___x_2227_, lean_object* v_inst_2228_, lean_object* v_remaining_x27_2229_, lean_object* v_onAlt_2230_, lean_object* v_next_2231_, lean_object* v_toBind_2232_, lean_object* v___x_2233_, lean_object* v_inst_2234_, lean_object* v_inst_2235_, lean_object* v___f_2236_, lean_object* v_fst_2237_, lean_object* v_xs_2238_, lean_object* v_altType_2239_){
_start:
{
lean_object* v___x_2240_; lean_object* v___x_2241_; lean_object* v___f_2242_; lean_object* v___x_2243_; lean_object* v___x_2244_; 
v___x_2240_ = lean_box(v___x_2226_);
v___x_2241_ = lean_box(v___x_2227_);
lean_inc_ref(v_inst_2235_);
lean_inc_ref(v_inst_2234_);
v___f_2242_ = lean_alloc_closure((void*)(l_Lean_Meta_MatcherApp_transform___redArg___lam__26___boxed), 14, 12);
lean_closure_set(v___f_2242_, 0, v_xs_2238_);
lean_closure_set(v___f_2242_, 1, v___x_2240_);
lean_closure_set(v___f_2242_, 2, v___x_2241_);
lean_closure_set(v___f_2242_, 3, v_inst_2228_);
lean_closure_set(v___f_2242_, 4, v_remaining_x27_2229_);
lean_closure_set(v___f_2242_, 5, v_onAlt_2230_);
lean_closure_set(v___f_2242_, 6, v_next_2231_);
lean_closure_set(v___f_2242_, 7, v_toBind_2232_);
lean_closure_set(v___f_2242_, 8, v___x_2233_);
lean_closure_set(v___f_2242_, 9, v_inst_2234_);
lean_closure_set(v___f_2242_, 10, v_inst_2235_);
lean_closure_set(v___f_2242_, 11, v___f_2236_);
v___x_2243_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2243_, 0, v_fst_2237_);
v___x_2244_ = l_Lean_Meta_forallBoundedTelescope___redArg(v_inst_2234_, v_inst_2235_, v_altType_2239_, v___x_2243_, v___f_2242_, v___x_2226_, v___x_2226_);
return v___x_2244_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_MatcherApp_transform___redArg___lam__27___boxed(lean_object* v___x_2245_, lean_object* v___x_2246_, lean_object* v_inst_2247_, lean_object* v_remaining_x27_2248_, lean_object* v_onAlt_2249_, lean_object* v_next_2250_, lean_object* v_toBind_2251_, lean_object* v___x_2252_, lean_object* v_inst_2253_, lean_object* v_inst_2254_, lean_object* v___f_2255_, lean_object* v_fst_2256_, lean_object* v_xs_2257_, lean_object* v_altType_2258_){
_start:
{
uint8_t v___x_13152__boxed_2259_; uint8_t v___x_13153__boxed_2260_; lean_object* v_res_2261_; 
v___x_13152__boxed_2259_ = lean_unbox(v___x_2245_);
v___x_13153__boxed_2260_ = lean_unbox(v___x_2246_);
v_res_2261_ = l_Lean_Meta_MatcherApp_transform___redArg___lam__27(v___x_13152__boxed_2259_, v___x_13153__boxed_2260_, v_inst_2247_, v_remaining_x27_2248_, v_onAlt_2249_, v_next_2250_, v_toBind_2251_, v___x_2252_, v_inst_2253_, v_inst_2254_, v___f_2255_, v_fst_2256_, v_xs_2257_, v_altType_2258_);
return v_res_2261_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_MatcherApp_transform___redArg___lam__28(lean_object* v_fst_2262_, lean_object* v___x_2263_, lean_object* v___x_2264_, lean_object* v___x_2265_, lean_object* v_toPure_2266_, lean_object* v_alt_x27_2267_){
_start:
{
lean_object* v___x_2268_; lean_object* v___x_2269_; lean_object* v___x_2270_; lean_object* v___x_2271_; lean_object* v___x_2272_; lean_object* v___x_2273_; 
v___x_2268_ = lean_array_push(v_fst_2262_, v_alt_x27_2267_);
v___x_2269_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2269_, 0, v___x_2263_);
lean_ctor_set(v___x_2269_, 1, v___x_2264_);
v___x_2270_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2270_, 0, v___x_2265_);
lean_ctor_set(v___x_2270_, 1, v___x_2269_);
v___x_2271_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2271_, 0, v___x_2268_);
lean_ctor_set(v___x_2271_, 1, v___x_2270_);
v___x_2272_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2272_, 0, v___x_2271_);
v___x_2273_ = lean_apply_2(v_toPure_2266_, lean_box(0), v___x_2272_);
return v___x_2273_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_MatcherApp_transform___redArg___lam__29(lean_object* v___x_2274_, lean_object* v_toPure_2275_, lean_object* v_toBind_2276_, lean_object* v___f_2277_, uint8_t v___x_2278_, uint8_t v___x_2279_, lean_object* v_inst_2280_, lean_object* v_remaining_x27_2281_, lean_object* v_onAlt_2282_, lean_object* v_inst_2283_, lean_object* v_inst_2284_, lean_object* v___f_2285_, lean_object* v_fst_2286_, lean_object* v_next_2287_, lean_object* v_acc_2288_, lean_object* v_h_2289_, lean_object* v_G_2290_){
_start:
{
uint8_t v___x_2291_; 
v___x_2291_ = lean_nat_dec_lt(v_next_2287_, v___x_2274_);
if (v___x_2291_ == 0)
{
lean_object* v___x_2292_; 
lean_dec(v_G_2290_);
lean_dec(v_next_2287_);
lean_dec(v_fst_2286_);
lean_dec(v___f_2285_);
lean_dec_ref(v_inst_2284_);
lean_dec_ref(v_inst_2283_);
lean_dec(v_onAlt_2282_);
lean_dec_ref(v_remaining_x27_2281_);
lean_dec(v_inst_2280_);
lean_dec(v___f_2277_);
lean_dec(v_toBind_2276_);
v___x_2292_ = lean_apply_2(v_toPure_2275_, lean_box(0), v_acc_2288_);
return v___x_2292_;
}
else
{
lean_object* v_snd_2293_; lean_object* v_snd_2294_; lean_object* v_snd_2295_; lean_object* v_fst_2296_; lean_object* v___x_2298_; uint8_t v_isShared_2299_; uint8_t v_isSharedCheck_2406_; 
v_snd_2293_ = lean_ctor_get(v_acc_2288_, 1);
lean_inc(v_snd_2293_);
v_snd_2294_ = lean_ctor_get(v_snd_2293_, 1);
lean_inc(v_snd_2294_);
v_snd_2295_ = lean_ctor_get(v_snd_2294_, 1);
lean_inc(v_snd_2295_);
v_fst_2296_ = lean_ctor_get(v_acc_2288_, 0);
v_isSharedCheck_2406_ = !lean_is_exclusive(v_acc_2288_);
if (v_isSharedCheck_2406_ == 0)
{
lean_object* v_unused_2407_; 
v_unused_2407_ = lean_ctor_get(v_acc_2288_, 1);
lean_dec(v_unused_2407_);
v___x_2298_ = v_acc_2288_;
v_isShared_2299_ = v_isSharedCheck_2406_;
goto v_resetjp_2297_;
}
else
{
lean_inc(v_fst_2296_);
lean_dec(v_acc_2288_);
v___x_2298_ = lean_box(0);
v_isShared_2299_ = v_isSharedCheck_2406_;
goto v_resetjp_2297_;
}
v_resetjp_2297_:
{
lean_object* v_fst_2300_; lean_object* v___x_2302_; uint8_t v_isShared_2303_; uint8_t v_isSharedCheck_2404_; 
v_fst_2300_ = lean_ctor_get(v_snd_2293_, 0);
v_isSharedCheck_2404_ = !lean_is_exclusive(v_snd_2293_);
if (v_isSharedCheck_2404_ == 0)
{
lean_object* v_unused_2405_; 
v_unused_2405_ = lean_ctor_get(v_snd_2293_, 1);
lean_dec(v_unused_2405_);
v___x_2302_ = v_snd_2293_;
v_isShared_2303_ = v_isSharedCheck_2404_;
goto v_resetjp_2301_;
}
else
{
lean_inc(v_fst_2300_);
lean_dec(v_snd_2293_);
v___x_2302_ = lean_box(0);
v_isShared_2303_ = v_isSharedCheck_2404_;
goto v_resetjp_2301_;
}
v_resetjp_2301_:
{
lean_object* v_fst_2304_; lean_object* v___x_2306_; uint8_t v_isShared_2307_; uint8_t v_isSharedCheck_2402_; 
v_fst_2304_ = lean_ctor_get(v_snd_2294_, 0);
v_isSharedCheck_2402_ = !lean_is_exclusive(v_snd_2294_);
if (v_isSharedCheck_2402_ == 0)
{
lean_object* v_unused_2403_; 
v_unused_2403_ = lean_ctor_get(v_snd_2294_, 1);
lean_dec(v_unused_2403_);
v___x_2306_ = v_snd_2294_;
v_isShared_2307_ = v_isSharedCheck_2402_;
goto v_resetjp_2305_;
}
else
{
lean_inc(v_fst_2304_);
lean_dec(v_snd_2294_);
v___x_2306_ = lean_box(0);
v_isShared_2307_ = v_isSharedCheck_2402_;
goto v_resetjp_2305_;
}
v_resetjp_2305_:
{
lean_object* v_array_2308_; lean_object* v_start_2309_; lean_object* v_stop_2310_; lean_object* v___f_2311_; lean_object* v___y_2313_; uint8_t v___x_2316_; 
v_array_2308_ = lean_ctor_get(v_snd_2295_, 0);
v_start_2309_ = lean_ctor_get(v_snd_2295_, 1);
v_stop_2310_ = lean_ctor_get(v_snd_2295_, 2);
lean_inc(v_next_2287_);
lean_inc(v_toPure_2275_);
v___f_2311_ = lean_alloc_closure((void*)(l_Lean_Meta_MatcherApp_transform___redArg___lam__22___boxed), 4, 3);
lean_closure_set(v___f_2311_, 0, v_toPure_2275_);
lean_closure_set(v___f_2311_, 1, v_next_2287_);
lean_closure_set(v___f_2311_, 2, v_G_2290_);
v___x_2316_ = lean_nat_dec_lt(v_start_2309_, v_stop_2310_);
if (v___x_2316_ == 0)
{
lean_object* v___x_2318_; 
lean_dec(v_next_2287_);
lean_dec(v_fst_2286_);
lean_dec(v___f_2285_);
lean_dec_ref(v_inst_2284_);
lean_dec_ref(v_inst_2283_);
lean_dec(v_onAlt_2282_);
lean_dec_ref(v_remaining_x27_2281_);
lean_dec(v_inst_2280_);
if (v_isShared_2307_ == 0)
{
v___x_2318_ = v___x_2306_;
goto v_reusejp_2317_;
}
else
{
lean_object* v_reuseFailAlloc_2327_; 
v_reuseFailAlloc_2327_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2327_, 0, v_fst_2304_);
lean_ctor_set(v_reuseFailAlloc_2327_, 1, v_snd_2295_);
v___x_2318_ = v_reuseFailAlloc_2327_;
goto v_reusejp_2317_;
}
v_reusejp_2317_:
{
lean_object* v___x_2320_; 
if (v_isShared_2303_ == 0)
{
lean_ctor_set(v___x_2302_, 1, v___x_2318_);
v___x_2320_ = v___x_2302_;
goto v_reusejp_2319_;
}
else
{
lean_object* v_reuseFailAlloc_2326_; 
v_reuseFailAlloc_2326_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2326_, 0, v_fst_2300_);
lean_ctor_set(v_reuseFailAlloc_2326_, 1, v___x_2318_);
v___x_2320_ = v_reuseFailAlloc_2326_;
goto v_reusejp_2319_;
}
v_reusejp_2319_:
{
lean_object* v___x_2322_; 
if (v_isShared_2299_ == 0)
{
lean_ctor_set(v___x_2298_, 1, v___x_2320_);
v___x_2322_ = v___x_2298_;
goto v_reusejp_2321_;
}
else
{
lean_object* v_reuseFailAlloc_2325_; 
v_reuseFailAlloc_2325_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2325_, 0, v_fst_2296_);
lean_ctor_set(v_reuseFailAlloc_2325_, 1, v___x_2320_);
v___x_2322_ = v_reuseFailAlloc_2325_;
goto v_reusejp_2321_;
}
v_reusejp_2321_:
{
lean_object* v___x_2323_; lean_object* v___x_2324_; 
v___x_2323_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2323_, 0, v___x_2322_);
v___x_2324_ = lean_apply_2(v_toPure_2275_, lean_box(0), v___x_2323_);
v___y_2313_ = v___x_2324_;
goto v___jp_2312_;
}
}
}
}
else
{
lean_object* v___x_2329_; uint8_t v_isShared_2330_; uint8_t v_isSharedCheck_2398_; 
lean_inc(v_stop_2310_);
lean_inc(v_start_2309_);
lean_inc_ref(v_array_2308_);
v_isSharedCheck_2398_ = !lean_is_exclusive(v_snd_2295_);
if (v_isSharedCheck_2398_ == 0)
{
lean_object* v_unused_2399_; lean_object* v_unused_2400_; lean_object* v_unused_2401_; 
v_unused_2399_ = lean_ctor_get(v_snd_2295_, 2);
lean_dec(v_unused_2399_);
v_unused_2400_ = lean_ctor_get(v_snd_2295_, 1);
lean_dec(v_unused_2400_);
v_unused_2401_ = lean_ctor_get(v_snd_2295_, 0);
lean_dec(v_unused_2401_);
v___x_2329_ = v_snd_2295_;
v_isShared_2330_ = v_isSharedCheck_2398_;
goto v_resetjp_2328_;
}
else
{
lean_dec(v_snd_2295_);
v___x_2329_ = lean_box(0);
v_isShared_2330_ = v_isSharedCheck_2398_;
goto v_resetjp_2328_;
}
v_resetjp_2328_:
{
lean_object* v_array_2331_; lean_object* v_start_2332_; lean_object* v_stop_2333_; lean_object* v___x_2334_; lean_object* v___x_2335_; lean_object* v___x_2336_; lean_object* v___x_2338_; 
v_array_2331_ = lean_ctor_get(v_fst_2304_, 0);
v_start_2332_ = lean_ctor_get(v_fst_2304_, 1);
v_stop_2333_ = lean_ctor_get(v_fst_2304_, 2);
v___x_2334_ = lean_array_fget(v_array_2308_, v_start_2309_);
v___x_2335_ = lean_unsigned_to_nat(1u);
v___x_2336_ = lean_nat_add(v_start_2309_, v___x_2335_);
lean_dec(v_start_2309_);
if (v_isShared_2330_ == 0)
{
lean_ctor_set(v___x_2329_, 1, v___x_2336_);
v___x_2338_ = v___x_2329_;
goto v_reusejp_2337_;
}
else
{
lean_object* v_reuseFailAlloc_2397_; 
v_reuseFailAlloc_2397_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_2397_, 0, v_array_2308_);
lean_ctor_set(v_reuseFailAlloc_2397_, 1, v___x_2336_);
lean_ctor_set(v_reuseFailAlloc_2397_, 2, v_stop_2310_);
v___x_2338_ = v_reuseFailAlloc_2397_;
goto v_reusejp_2337_;
}
v_reusejp_2337_:
{
uint8_t v___x_2339_; 
v___x_2339_ = lean_nat_dec_lt(v_start_2332_, v_stop_2333_);
if (v___x_2339_ == 0)
{
lean_object* v___x_2341_; 
lean_dec(v___x_2334_);
lean_dec(v_next_2287_);
lean_dec(v_fst_2286_);
lean_dec(v___f_2285_);
lean_dec_ref(v_inst_2284_);
lean_dec_ref(v_inst_2283_);
lean_dec(v_onAlt_2282_);
lean_dec_ref(v_remaining_x27_2281_);
lean_dec(v_inst_2280_);
if (v_isShared_2307_ == 0)
{
lean_ctor_set(v___x_2306_, 1, v___x_2338_);
v___x_2341_ = v___x_2306_;
goto v_reusejp_2340_;
}
else
{
lean_object* v_reuseFailAlloc_2350_; 
v_reuseFailAlloc_2350_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2350_, 0, v_fst_2304_);
lean_ctor_set(v_reuseFailAlloc_2350_, 1, v___x_2338_);
v___x_2341_ = v_reuseFailAlloc_2350_;
goto v_reusejp_2340_;
}
v_reusejp_2340_:
{
lean_object* v___x_2343_; 
if (v_isShared_2303_ == 0)
{
lean_ctor_set(v___x_2302_, 1, v___x_2341_);
v___x_2343_ = v___x_2302_;
goto v_reusejp_2342_;
}
else
{
lean_object* v_reuseFailAlloc_2349_; 
v_reuseFailAlloc_2349_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2349_, 0, v_fst_2300_);
lean_ctor_set(v_reuseFailAlloc_2349_, 1, v___x_2341_);
v___x_2343_ = v_reuseFailAlloc_2349_;
goto v_reusejp_2342_;
}
v_reusejp_2342_:
{
lean_object* v___x_2345_; 
if (v_isShared_2299_ == 0)
{
lean_ctor_set(v___x_2298_, 1, v___x_2343_);
v___x_2345_ = v___x_2298_;
goto v_reusejp_2344_;
}
else
{
lean_object* v_reuseFailAlloc_2348_; 
v_reuseFailAlloc_2348_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2348_, 0, v_fst_2296_);
lean_ctor_set(v_reuseFailAlloc_2348_, 1, v___x_2343_);
v___x_2345_ = v_reuseFailAlloc_2348_;
goto v_reusejp_2344_;
}
v_reusejp_2344_:
{
lean_object* v___x_2346_; lean_object* v___x_2347_; 
v___x_2346_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2346_, 0, v___x_2345_);
v___x_2347_ = lean_apply_2(v_toPure_2275_, lean_box(0), v___x_2346_);
v___y_2313_ = v___x_2347_;
goto v___jp_2312_;
}
}
}
}
else
{
lean_object* v___x_2352_; uint8_t v_isShared_2353_; uint8_t v_isSharedCheck_2393_; 
lean_inc(v_stop_2333_);
lean_inc(v_start_2332_);
lean_inc_ref(v_array_2331_);
v_isSharedCheck_2393_ = !lean_is_exclusive(v_fst_2304_);
if (v_isSharedCheck_2393_ == 0)
{
lean_object* v_unused_2394_; lean_object* v_unused_2395_; lean_object* v_unused_2396_; 
v_unused_2394_ = lean_ctor_get(v_fst_2304_, 2);
lean_dec(v_unused_2394_);
v_unused_2395_ = lean_ctor_get(v_fst_2304_, 1);
lean_dec(v_unused_2395_);
v_unused_2396_ = lean_ctor_get(v_fst_2304_, 0);
lean_dec(v_unused_2396_);
v___x_2352_ = v_fst_2304_;
v_isShared_2353_ = v_isSharedCheck_2393_;
goto v_resetjp_2351_;
}
else
{
lean_dec(v_fst_2304_);
v___x_2352_ = lean_box(0);
v_isShared_2353_ = v_isSharedCheck_2393_;
goto v_resetjp_2351_;
}
v_resetjp_2351_:
{
lean_object* v_array_2354_; lean_object* v_start_2355_; lean_object* v_stop_2356_; lean_object* v___x_2357_; lean_object* v___x_2358_; lean_object* v___x_2360_; 
v_array_2354_ = lean_ctor_get(v_fst_2300_, 0);
v_start_2355_ = lean_ctor_get(v_fst_2300_, 1);
v_stop_2356_ = lean_ctor_get(v_fst_2300_, 2);
v___x_2357_ = lean_array_fget(v_array_2331_, v_start_2332_);
v___x_2358_ = lean_nat_add(v_start_2332_, v___x_2335_);
lean_dec(v_start_2332_);
if (v_isShared_2353_ == 0)
{
lean_ctor_set(v___x_2352_, 1, v___x_2358_);
v___x_2360_ = v___x_2352_;
goto v_reusejp_2359_;
}
else
{
lean_object* v_reuseFailAlloc_2392_; 
v_reuseFailAlloc_2392_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_2392_, 0, v_array_2331_);
lean_ctor_set(v_reuseFailAlloc_2392_, 1, v___x_2358_);
lean_ctor_set(v_reuseFailAlloc_2392_, 2, v_stop_2333_);
v___x_2360_ = v_reuseFailAlloc_2392_;
goto v_reusejp_2359_;
}
v_reusejp_2359_:
{
uint8_t v___x_2361_; 
v___x_2361_ = lean_nat_dec_lt(v_start_2355_, v_stop_2356_);
if (v___x_2361_ == 0)
{
lean_object* v___x_2363_; 
lean_dec(v___x_2357_);
lean_dec(v___x_2334_);
lean_dec(v_next_2287_);
lean_dec(v_fst_2286_);
lean_dec(v___f_2285_);
lean_dec_ref(v_inst_2284_);
lean_dec_ref(v_inst_2283_);
lean_dec(v_onAlt_2282_);
lean_dec_ref(v_remaining_x27_2281_);
lean_dec(v_inst_2280_);
if (v_isShared_2307_ == 0)
{
lean_ctor_set(v___x_2306_, 1, v___x_2338_);
lean_ctor_set(v___x_2306_, 0, v___x_2360_);
v___x_2363_ = v___x_2306_;
goto v_reusejp_2362_;
}
else
{
lean_object* v_reuseFailAlloc_2372_; 
v_reuseFailAlloc_2372_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2372_, 0, v___x_2360_);
lean_ctor_set(v_reuseFailAlloc_2372_, 1, v___x_2338_);
v___x_2363_ = v_reuseFailAlloc_2372_;
goto v_reusejp_2362_;
}
v_reusejp_2362_:
{
lean_object* v___x_2365_; 
if (v_isShared_2303_ == 0)
{
lean_ctor_set(v___x_2302_, 1, v___x_2363_);
v___x_2365_ = v___x_2302_;
goto v_reusejp_2364_;
}
else
{
lean_object* v_reuseFailAlloc_2371_; 
v_reuseFailAlloc_2371_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2371_, 0, v_fst_2300_);
lean_ctor_set(v_reuseFailAlloc_2371_, 1, v___x_2363_);
v___x_2365_ = v_reuseFailAlloc_2371_;
goto v_reusejp_2364_;
}
v_reusejp_2364_:
{
lean_object* v___x_2367_; 
if (v_isShared_2299_ == 0)
{
lean_ctor_set(v___x_2298_, 1, v___x_2365_);
v___x_2367_ = v___x_2298_;
goto v_reusejp_2366_;
}
else
{
lean_object* v_reuseFailAlloc_2370_; 
v_reuseFailAlloc_2370_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2370_, 0, v_fst_2296_);
lean_ctor_set(v_reuseFailAlloc_2370_, 1, v___x_2365_);
v___x_2367_ = v_reuseFailAlloc_2370_;
goto v_reusejp_2366_;
}
v_reusejp_2366_:
{
lean_object* v___x_2368_; lean_object* v___x_2369_; 
v___x_2368_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2368_, 0, v___x_2367_);
v___x_2369_ = lean_apply_2(v_toPure_2275_, lean_box(0), v___x_2368_);
v___y_2313_ = v___x_2369_;
goto v___jp_2312_;
}
}
}
}
else
{
lean_object* v___x_2374_; uint8_t v_isShared_2375_; uint8_t v_isSharedCheck_2388_; 
lean_inc(v_stop_2356_);
lean_inc(v_start_2355_);
lean_inc_ref(v_array_2354_);
lean_del_object(v___x_2306_);
lean_del_object(v___x_2302_);
lean_del_object(v___x_2298_);
v_isSharedCheck_2388_ = !lean_is_exclusive(v_fst_2300_);
if (v_isSharedCheck_2388_ == 0)
{
lean_object* v_unused_2389_; lean_object* v_unused_2390_; lean_object* v_unused_2391_; 
v_unused_2389_ = lean_ctor_get(v_fst_2300_, 2);
lean_dec(v_unused_2389_);
v_unused_2390_ = lean_ctor_get(v_fst_2300_, 1);
lean_dec(v_unused_2390_);
v_unused_2391_ = lean_ctor_get(v_fst_2300_, 0);
lean_dec(v_unused_2391_);
v___x_2374_ = v_fst_2300_;
v_isShared_2375_ = v_isSharedCheck_2388_;
goto v_resetjp_2373_;
}
else
{
lean_dec(v_fst_2300_);
v___x_2374_ = lean_box(0);
v_isShared_2375_ = v_isSharedCheck_2388_;
goto v_resetjp_2373_;
}
v_resetjp_2373_:
{
lean_object* v___x_2376_; lean_object* v___x_2377_; lean_object* v___x_2378_; lean_object* v___f_2379_; lean_object* v___x_2380_; lean_object* v___x_2382_; 
v___x_2376_ = lean_array_fget_borrowed(v_array_2354_, v_start_2355_);
v___x_2377_ = lean_box(v___x_2278_);
v___x_2378_ = lean_box(v___x_2279_);
lean_inc_ref(v_inst_2284_);
lean_inc_ref(v_inst_2283_);
lean_inc(v___x_2376_);
lean_inc(v_toBind_2276_);
v___f_2379_ = lean_alloc_closure((void*)(l_Lean_Meta_MatcherApp_transform___redArg___lam__27___boxed), 14, 12);
lean_closure_set(v___f_2379_, 0, v___x_2377_);
lean_closure_set(v___f_2379_, 1, v___x_2378_);
lean_closure_set(v___f_2379_, 2, v_inst_2280_);
lean_closure_set(v___f_2379_, 3, v_remaining_x27_2281_);
lean_closure_set(v___f_2379_, 4, v_onAlt_2282_);
lean_closure_set(v___f_2379_, 5, v_next_2287_);
lean_closure_set(v___f_2379_, 6, v_toBind_2276_);
lean_closure_set(v___f_2379_, 7, v___x_2376_);
lean_closure_set(v___f_2379_, 8, v_inst_2283_);
lean_closure_set(v___f_2379_, 9, v_inst_2284_);
lean_closure_set(v___f_2379_, 10, v___f_2285_);
lean_closure_set(v___f_2379_, 11, v_fst_2286_);
v___x_2380_ = lean_nat_add(v_start_2355_, v___x_2335_);
lean_dec(v_start_2355_);
if (v_isShared_2375_ == 0)
{
lean_ctor_set(v___x_2374_, 1, v___x_2380_);
v___x_2382_ = v___x_2374_;
goto v_reusejp_2381_;
}
else
{
lean_object* v_reuseFailAlloc_2387_; 
v_reuseFailAlloc_2387_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_2387_, 0, v_array_2354_);
lean_ctor_set(v_reuseFailAlloc_2387_, 1, v___x_2380_);
lean_ctor_set(v_reuseFailAlloc_2387_, 2, v_stop_2356_);
v___x_2382_ = v_reuseFailAlloc_2387_;
goto v_reusejp_2381_;
}
v_reusejp_2381_:
{
lean_object* v___f_2383_; lean_object* v___x_2384_; lean_object* v___x_2385_; lean_object* v___x_2386_; 
v___f_2383_ = lean_alloc_closure((void*)(l_Lean_Meta_MatcherApp_transform___redArg___lam__28), 6, 5);
lean_closure_set(v___f_2383_, 0, v_fst_2296_);
lean_closure_set(v___f_2383_, 1, v___x_2360_);
lean_closure_set(v___f_2383_, 2, v___x_2338_);
lean_closure_set(v___f_2383_, 3, v___x_2382_);
lean_closure_set(v___f_2383_, 4, v_toPure_2275_);
v___x_2384_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2384_, 0, v___x_2357_);
v___x_2385_ = l_Lean_Meta_forallBoundedTelescope___redArg(v_inst_2283_, v_inst_2284_, v___x_2334_, v___x_2384_, v___f_2379_, v___x_2278_, v___x_2278_);
lean_inc(v_toBind_2276_);
v___x_2386_ = lean_apply_4(v_toBind_2276_, lean_box(0), lean_box(0), v___x_2385_, v___f_2383_);
v___y_2313_ = v___x_2386_;
goto v___jp_2312_;
}
}
}
}
}
}
}
}
}
v___jp_2312_:
{
lean_object* v___x_2314_; lean_object* v___x_2315_; 
lean_inc(v_toBind_2276_);
v___x_2314_ = lean_apply_4(v_toBind_2276_, lean_box(0), lean_box(0), v___y_2313_, v___f_2277_);
v___x_2315_ = lean_apply_4(v_toBind_2276_, lean_box(0), lean_box(0), v___x_2314_, v___f_2311_);
return v___x_2315_;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_MatcherApp_transform___redArg___lam__29___boxed(lean_object** _args){
lean_object* v___x_2408_ = _args[0];
lean_object* v_toPure_2409_ = _args[1];
lean_object* v_toBind_2410_ = _args[2];
lean_object* v___f_2411_ = _args[3];
lean_object* v___x_2412_ = _args[4];
lean_object* v___x_2413_ = _args[5];
lean_object* v_inst_2414_ = _args[6];
lean_object* v_remaining_x27_2415_ = _args[7];
lean_object* v_onAlt_2416_ = _args[8];
lean_object* v_inst_2417_ = _args[9];
lean_object* v_inst_2418_ = _args[10];
lean_object* v___f_2419_ = _args[11];
lean_object* v_fst_2420_ = _args[12];
lean_object* v_next_2421_ = _args[13];
lean_object* v_acc_2422_ = _args[14];
lean_object* v_h_2423_ = _args[15];
lean_object* v_G_2424_ = _args[16];
_start:
{
uint8_t v___x_13203__boxed_2425_; uint8_t v___x_13204__boxed_2426_; lean_object* v_res_2427_; 
v___x_13203__boxed_2425_ = lean_unbox(v___x_2412_);
v___x_13204__boxed_2426_ = lean_unbox(v___x_2413_);
v_res_2427_ = l_Lean_Meta_MatcherApp_transform___redArg___lam__29(v___x_2408_, v_toPure_2409_, v_toBind_2410_, v___f_2411_, v___x_13203__boxed_2425_, v___x_13204__boxed_2426_, v_inst_2414_, v_remaining_x27_2415_, v_onAlt_2416_, v_inst_2417_, v_inst_2418_, v___f_2419_, v_fst_2420_, v_next_2421_, v_acc_2422_, v_h_2423_, v_G_2424_);
lean_dec(v___x_2408_);
return v_res_2427_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_MatcherApp_transform___redArg___lam__30(lean_object* v_matcherApp_2428_, lean_object* v_alts_2429_, lean_object* v___x_2430_, lean_object* v___x_2431_, lean_object* v_remaining_x27_2432_, lean_object* v___f_2433_, lean_object* v_toBind_2434_, lean_object* v___f_2435_, lean_object* v_altTypes_2436_){
_start:
{
lean_object* v___x_2437_; lean_object* v___x_2438_; lean_object* v___x_2439_; lean_object* v___x_2440_; lean_object* v___x_2441_; lean_object* v___x_2442_; lean_object* v___x_2443_; lean_object* v___x_2444_; lean_object* v___x_2445_; lean_object* v___x_2446_; lean_object* v___x_2447_; 
v___x_2437_ = l_Lean_Meta_MatcherApp_altNumParams(v_matcherApp_2428_);
v___x_2438_ = lean_array_get_size(v___x_2437_);
v___x_2439_ = lean_array_get_size(v_altTypes_2436_);
lean_inc_n(v___x_2430_, 3);
v___x_2440_ = l_Array_toSubarray___redArg(v_alts_2429_, v___x_2430_, v___x_2431_);
v___x_2441_ = l_Array_toSubarray___redArg(v___x_2437_, v___x_2430_, v___x_2438_);
v___x_2442_ = l_Array_toSubarray___redArg(v_altTypes_2436_, v___x_2430_, v___x_2439_);
v___x_2443_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2443_, 0, v___x_2441_);
lean_ctor_set(v___x_2443_, 1, v___x_2442_);
v___x_2444_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2444_, 0, v___x_2440_);
lean_ctor_set(v___x_2444_, 1, v___x_2443_);
v___x_2445_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2445_, 0, v_remaining_x27_2432_);
lean_ctor_set(v___x_2445_, 1, v___x_2444_);
v___x_2446_ = l_WellFounded_opaqueFix_u2083___redArg(v___f_2433_, v___x_2430_, v___x_2445_, lean_box(0));
v___x_2447_ = lean_apply_4(v_toBind_2434_, lean_box(0), lean_box(0), v___x_2446_, v___f_2435_);
return v___x_2447_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_MatcherApp_transform___redArg___lam__31(lean_object* v_alts_2448_, lean_object* v_toPure_2449_, lean_object* v_toBind_2450_, lean_object* v___f_2451_, uint8_t v___x_2452_, uint8_t v___x_2453_, lean_object* v_inst_2454_, lean_object* v_remaining_x27_2455_, lean_object* v_onAlt_2456_, lean_object* v_inst_2457_, lean_object* v_inst_2458_, lean_object* v___f_2459_, lean_object* v_fst_2460_, lean_object* v_matcherApp_2461_, lean_object* v___x_2462_, lean_object* v___f_2463_, lean_object* v_aux_2464_, lean_object* v_____r_2465_){
_start:
{
lean_object* v___x_2466_; lean_object* v___x_2467_; lean_object* v___x_2468_; lean_object* v___f_2469_; lean_object* v___f_2470_; lean_object* v___x_2471_; lean_object* v___x_2472_; lean_object* v___x_2473_; 
v___x_2466_ = lean_array_get_size(v_alts_2448_);
v___x_2467_ = lean_box(v___x_2452_);
v___x_2468_ = lean_box(v___x_2453_);
lean_inc_ref(v_remaining_x27_2455_);
lean_inc(v_inst_2454_);
lean_inc_n(v_toBind_2450_, 2);
v___f_2469_ = lean_alloc_closure((void*)(l_Lean_Meta_MatcherApp_transform___redArg___lam__29___boxed), 17, 13);
lean_closure_set(v___f_2469_, 0, v___x_2466_);
lean_closure_set(v___f_2469_, 1, v_toPure_2449_);
lean_closure_set(v___f_2469_, 2, v_toBind_2450_);
lean_closure_set(v___f_2469_, 3, v___f_2451_);
lean_closure_set(v___f_2469_, 4, v___x_2467_);
lean_closure_set(v___f_2469_, 5, v___x_2468_);
lean_closure_set(v___f_2469_, 6, v_inst_2454_);
lean_closure_set(v___f_2469_, 7, v_remaining_x27_2455_);
lean_closure_set(v___f_2469_, 8, v_onAlt_2456_);
lean_closure_set(v___f_2469_, 9, v_inst_2457_);
lean_closure_set(v___f_2469_, 10, v_inst_2458_);
lean_closure_set(v___f_2469_, 11, v___f_2459_);
lean_closure_set(v___f_2469_, 12, v_fst_2460_);
v___f_2470_ = lean_alloc_closure((void*)(l_Lean_Meta_MatcherApp_transform___redArg___lam__30), 9, 8);
lean_closure_set(v___f_2470_, 0, v_matcherApp_2461_);
lean_closure_set(v___f_2470_, 1, v_alts_2448_);
lean_closure_set(v___f_2470_, 2, v___x_2462_);
lean_closure_set(v___f_2470_, 3, v___x_2466_);
lean_closure_set(v___f_2470_, 4, v_remaining_x27_2455_);
lean_closure_set(v___f_2470_, 5, v___f_2469_);
lean_closure_set(v___f_2470_, 6, v_toBind_2450_);
lean_closure_set(v___f_2470_, 7, v___f_2463_);
v___x_2471_ = lean_alloc_closure((void*)(l_Lean_Meta_inferArgumentTypesN___boxed), 7, 2);
lean_closure_set(v___x_2471_, 0, v___x_2466_);
lean_closure_set(v___x_2471_, 1, v_aux_2464_);
v___x_2472_ = lean_apply_2(v_inst_2454_, lean_box(0), v___x_2471_);
v___x_2473_ = lean_apply_4(v_toBind_2450_, lean_box(0), lean_box(0), v___x_2472_, v___f_2470_);
return v___x_2473_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_MatcherApp_transform___redArg___lam__31___boxed(lean_object** _args){
lean_object* v_alts_2474_ = _args[0];
lean_object* v_toPure_2475_ = _args[1];
lean_object* v_toBind_2476_ = _args[2];
lean_object* v___f_2477_ = _args[3];
lean_object* v___x_2478_ = _args[4];
lean_object* v___x_2479_ = _args[5];
lean_object* v_inst_2480_ = _args[6];
lean_object* v_remaining_x27_2481_ = _args[7];
lean_object* v_onAlt_2482_ = _args[8];
lean_object* v_inst_2483_ = _args[9];
lean_object* v_inst_2484_ = _args[10];
lean_object* v___f_2485_ = _args[11];
lean_object* v_fst_2486_ = _args[12];
lean_object* v_matcherApp_2487_ = _args[13];
lean_object* v___x_2488_ = _args[14];
lean_object* v___f_2489_ = _args[15];
lean_object* v_aux_2490_ = _args[16];
lean_object* v_____r_2491_ = _args[17];
_start:
{
uint8_t v___x_13460__boxed_2492_; uint8_t v___x_13461__boxed_2493_; lean_object* v_res_2494_; 
v___x_13460__boxed_2492_ = lean_unbox(v___x_2478_);
v___x_13461__boxed_2493_ = lean_unbox(v___x_2479_);
v_res_2494_ = l_Lean_Meta_MatcherApp_transform___redArg___lam__31(v_alts_2474_, v_toPure_2475_, v_toBind_2476_, v___f_2477_, v___x_13460__boxed_2492_, v___x_13461__boxed_2493_, v_inst_2480_, v_remaining_x27_2481_, v_onAlt_2482_, v_inst_2483_, v_inst_2484_, v___f_2485_, v_fst_2486_, v_matcherApp_2487_, v___x_2488_, v___f_2489_, v_aux_2490_, v_____r_2491_);
return v_res_2494_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_MatcherApp_transform___redArg___lam__32(lean_object* v___x_2495_, lean_object* v_e_2496_){
_start:
{
lean_object* v___x_2497_; lean_object* v___x_2498_; 
v___x_2497_ = l_Lean_indentD(v_e_2496_);
v___x_2498_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_2498_, 0, v___x_2495_);
lean_ctor_set(v___x_2498_, 1, v___x_2497_);
return v___x_2498_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_MatcherApp_transform___redArg___lam__33(lean_object* v___x_2499_, lean_object* v___f_2500_, lean_object* v_runInBase_2501_, lean_object* v___y_2502_, lean_object* v___y_2503_, lean_object* v___y_2504_, lean_object* v___y_2505_){
_start:
{
lean_object* v___x_2507_; lean_object* v___x_2508_; 
v___x_2507_ = lean_apply_2(v_runInBase_2501_, lean_box(0), v___x_2499_);
v___x_2508_ = l_Lean_Meta_mapErrorImp___redArg(v___x_2507_, v___f_2500_, v___y_2502_, v___y_2503_, v___y_2504_, v___y_2505_);
return v___x_2508_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_MatcherApp_transform___redArg___lam__33___boxed(lean_object* v___x_2509_, lean_object* v___f_2510_, lean_object* v_runInBase_2511_, lean_object* v___y_2512_, lean_object* v___y_2513_, lean_object* v___y_2514_, lean_object* v___y_2515_, lean_object* v___y_2516_){
_start:
{
lean_object* v_res_2517_; 
v_res_2517_ = l_Lean_Meta_MatcherApp_transform___redArg___lam__33(v___x_2509_, v___f_2510_, v_runInBase_2511_, v___y_2512_, v___y_2513_, v___y_2514_, v___y_2515_);
lean_dec(v___y_2515_);
lean_dec_ref(v___y_2514_);
lean_dec(v___y_2513_);
lean_dec_ref(v___y_2512_);
return v_res_2517_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_MatcherApp_transform___redArg___lam__35(lean_object* v_toPure_2518_, lean_object* v_next_2519_, lean_object* v_G_2520_, lean_object* v_____do__lift_2521_){
_start:
{
if (lean_obj_tag(v_____do__lift_2521_) == 0)
{
lean_object* v_a_2522_; lean_object* v___x_2523_; 
lean_dec(v_G_2520_);
v_a_2522_ = lean_ctor_get(v_____do__lift_2521_, 0);
lean_inc(v_a_2522_);
lean_dec_ref_known(v_____do__lift_2521_, 1);
v___x_2523_ = lean_apply_2(v_toPure_2518_, lean_box(0), v_a_2522_);
return v___x_2523_;
}
else
{
lean_object* v_a_2524_; lean_object* v___x_2525_; lean_object* v___x_2526_; lean_object* v___x_2527_; 
lean_dec(v_toPure_2518_);
v_a_2524_ = lean_ctor_get(v_____do__lift_2521_, 0);
lean_inc(v_a_2524_);
lean_dec_ref_known(v_____do__lift_2521_, 1);
v___x_2525_ = lean_unsigned_to_nat(1u);
v___x_2526_ = lean_nat_add(v_next_2519_, v___x_2525_);
v___x_2527_ = lean_apply_4(v_G_2520_, v___x_2526_, v_a_2524_, lean_box(0), lean_box(0));
return v___x_2527_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_MatcherApp_transform___redArg___lam__35___boxed(lean_object* v_toPure_2528_, lean_object* v_next_2529_, lean_object* v_G_2530_, lean_object* v_____do__lift_2531_){
_start:
{
lean_object* v_res_2532_; 
v_res_2532_ = l_Lean_Meta_MatcherApp_transform___redArg___lam__35(v_toPure_2528_, v_next_2529_, v_G_2530_, v_____do__lift_2531_);
lean_dec(v_next_2529_);
return v_res_2532_;
}
}
static lean_object* _init_l_Lean_Meta_MatcherApp_transform___redArg___lam__34___closed__5(void){
_start:
{
lean_object* v___x_2541_; lean_object* v___x_2542_; lean_object* v___x_2543_; 
v___x_2541_ = lean_box(0);
v___x_2542_ = ((lean_object*)(l_Lean_Meta_MatcherApp_transform___redArg___lam__34___closed__4));
v___x_2543_ = l_Lean_mkConst(v___x_2542_, v___x_2541_);
return v___x_2543_;
}
}
static lean_object* _init_l_Lean_Meta_MatcherApp_transform___redArg___lam__34___closed__6(void){
_start:
{
lean_object* v___x_2544_; lean_object* v___x_2545_; lean_object* v___x_2546_; lean_object* v___x_2547_; 
v___x_2544_ = lean_obj_once(&l_Lean_Meta_MatcherApp_transform___redArg___lam__34___closed__5, &l_Lean_Meta_MatcherApp_transform___redArg___lam__34___closed__5_once, _init_l_Lean_Meta_MatcherApp_transform___redArg___lam__34___closed__5);
v___x_2545_ = lean_unsigned_to_nat(2u);
v___x_2546_ = lean_mk_empty_array_with_capacity(v___x_2545_);
v___x_2547_ = lean_array_push(v___x_2546_, v___x_2544_);
return v___x_2547_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_MatcherApp_transform___redArg___lam__34(lean_object* v___x_2548_, lean_object* v_toPure_2549_, lean_object* v_inst_2550_, lean_object* v_alt_x27_2551_){
_start:
{
uint8_t v_hasUnitThunk_2552_; 
v_hasUnitThunk_2552_ = lean_ctor_get_uint8(v___x_2548_, sizeof(void*)*2);
if (v_hasUnitThunk_2552_ == 0)
{
lean_object* v___x_2553_; 
lean_dec(v_inst_2550_);
v___x_2553_ = lean_apply_2(v_toPure_2549_, lean_box(0), v_alt_x27_2551_);
return v___x_2553_;
}
else
{
lean_object* v___x_2554_; lean_object* v___x_2555_; lean_object* v___x_2556_; lean_object* v___x_2557_; lean_object* v___x_2558_; 
lean_dec(v_toPure_2549_);
v___x_2554_ = ((lean_object*)(l_Lean_Meta_MatcherApp_transform___redArg___lam__34___closed__2));
v___x_2555_ = lean_obj_once(&l_Lean_Meta_MatcherApp_transform___redArg___lam__34___closed__6, &l_Lean_Meta_MatcherApp_transform___redArg___lam__34___closed__6_once, _init_l_Lean_Meta_MatcherApp_transform___redArg___lam__34___closed__6);
v___x_2556_ = lean_array_push(v___x_2555_, v_alt_x27_2551_);
v___x_2557_ = lean_alloc_closure((void*)(l_Lean_Meta_mkAppM___boxed), 7, 2);
lean_closure_set(v___x_2557_, 0, v___x_2554_);
lean_closure_set(v___x_2557_, 1, v___x_2556_);
v___x_2558_ = lean_apply_2(v_inst_2550_, lean_box(0), v___x_2557_);
return v___x_2558_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_MatcherApp_transform___redArg___lam__34___boxed(lean_object* v___x_2559_, lean_object* v_toPure_2560_, lean_object* v_inst_2561_, lean_object* v_alt_x27_2562_){
_start:
{
lean_object* v_res_2563_; 
v_res_2563_ = l_Lean_Meta_MatcherApp_transform___redArg___lam__34(v___x_2559_, v_toPure_2560_, v_inst_2561_, v_alt_x27_2562_);
lean_dec_ref(v___x_2559_);
return v_res_2563_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_MatcherApp_transform___redArg___lam__36(lean_object* v_ys_2564_, lean_object* v_ys2_2565_, lean_object* v_ys3_2566_, lean_object* v_ys4_2567_, uint8_t v___x_2568_, uint8_t v_useSplitter_2569_, lean_object* v_inst_2570_, lean_object* v_alt_x27_2571_){
_start:
{
lean_object* v___x_2572_; lean_object* v___x_2573_; lean_object* v___x_2574_; uint8_t v___x_2575_; lean_object* v___x_2576_; lean_object* v___x_2577_; lean_object* v___x_2578_; lean_object* v___x_2579_; lean_object* v___x_2580_; lean_object* v___x_2581_; lean_object* v___x_2582_; 
v___x_2572_ = l_Array_append___redArg(v_ys_2564_, v_ys2_2565_);
v___x_2573_ = l_Array_append___redArg(v___x_2572_, v_ys3_2566_);
v___x_2574_ = l_Array_append___redArg(v___x_2573_, v_ys4_2567_);
v___x_2575_ = 1;
v___x_2576_ = lean_box(v___x_2568_);
v___x_2577_ = lean_box(v_useSplitter_2569_);
v___x_2578_ = lean_box(v___x_2568_);
v___x_2579_ = lean_box(v_useSplitter_2569_);
v___x_2580_ = lean_box(v___x_2575_);
v___x_2581_ = lean_alloc_closure((void*)(l_Lean_Meta_mkLambdaFVars___boxed), 12, 7);
lean_closure_set(v___x_2581_, 0, v___x_2574_);
lean_closure_set(v___x_2581_, 1, v_alt_x27_2571_);
lean_closure_set(v___x_2581_, 2, v___x_2576_);
lean_closure_set(v___x_2581_, 3, v___x_2577_);
lean_closure_set(v___x_2581_, 4, v___x_2578_);
lean_closure_set(v___x_2581_, 5, v___x_2579_);
lean_closure_set(v___x_2581_, 6, v___x_2580_);
v___x_2582_ = lean_apply_2(v_inst_2570_, lean_box(0), v___x_2581_);
return v___x_2582_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_MatcherApp_transform___redArg___lam__36___boxed(lean_object* v_ys_2583_, lean_object* v_ys2_2584_, lean_object* v_ys3_2585_, lean_object* v_ys4_2586_, lean_object* v___x_2587_, lean_object* v_useSplitter_2588_, lean_object* v_inst_2589_, lean_object* v_alt_x27_2590_){
_start:
{
uint8_t v___x_13614__boxed_2591_; uint8_t v_useSplitter_boxed_2592_; lean_object* v_res_2593_; 
v___x_13614__boxed_2591_ = lean_unbox(v___x_2587_);
v_useSplitter_boxed_2592_ = lean_unbox(v_useSplitter_2588_);
v_res_2593_ = l_Lean_Meta_MatcherApp_transform___redArg___lam__36(v_ys_2583_, v_ys2_2584_, v_ys3_2585_, v_ys4_2586_, v___x_13614__boxed_2591_, v_useSplitter_boxed_2592_, v_inst_2589_, v_alt_x27_2590_);
lean_dec_ref(v_ys4_2586_);
lean_dec_ref(v_ys3_2585_);
lean_dec_ref(v_ys2_2584_);
return v_res_2593_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_MatcherApp_transform___redArg___lam__37(lean_object* v_args_2594_, lean_object* v_ys_2595_, lean_object* v_ys2_2596_, lean_object* v_ys3_2597_, lean_object* v_ys4_2598_, lean_object* v_onAlt_2599_, lean_object* v_next_2600_, lean_object* v_altType_2601_, lean_object* v_toBind_2602_, lean_object* v___f_2603_, lean_object* v_alt_2604_){
_start:
{
lean_object* v___x_2605_; lean_object* v___x_2606_; lean_object* v___x_2607_; 
v___x_2605_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_2605_, 0, v_args_2594_);
lean_ctor_set(v___x_2605_, 1, v_ys_2595_);
lean_ctor_set(v___x_2605_, 2, v_ys2_2596_);
lean_ctor_set(v___x_2605_, 3, v_ys3_2597_);
lean_ctor_set(v___x_2605_, 4, v_ys4_2598_);
v___x_2606_ = lean_apply_4(v_onAlt_2599_, v_next_2600_, v_altType_2601_, v___x_2605_, v_alt_2604_);
v___x_2607_ = lean_apply_4(v_toBind_2602_, lean_box(0), lean_box(0), v___x_2606_, v___f_2603_);
return v___x_2607_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_MatcherApp_transform___redArg___lam__38(lean_object* v_toMonadExceptOf_2608_, lean_object* v_ys_2609_, lean_object* v_ys2_2610_, lean_object* v_ys3_2611_, uint8_t v___x_2612_, uint8_t v_useSplitter_2613_, lean_object* v_inst_2614_, lean_object* v_args_2615_, lean_object* v_onAlt_2616_, lean_object* v_next_2617_, lean_object* v_toBind_2618_, lean_object* v___x_2619_, lean_object* v___f_2620_, lean_object* v_ys4_2621_, lean_object* v_altType_2622_){
_start:
{
lean_object* v_tryCatch_2623_; lean_object* v___x_2624_; lean_object* v___x_2625_; lean_object* v___f_2626_; lean_object* v___f_2627_; lean_object* v___x_2628_; lean_object* v___x_2629_; lean_object* v___x_2630_; lean_object* v___x_2631_; lean_object* v___x_2632_; 
v_tryCatch_2623_ = lean_ctor_get(v_toMonadExceptOf_2608_, 1);
lean_inc(v_tryCatch_2623_);
lean_dec_ref(v_toMonadExceptOf_2608_);
v___x_2624_ = lean_box(v___x_2612_);
v___x_2625_ = lean_box(v_useSplitter_2613_);
lean_inc(v_inst_2614_);
lean_inc_ref(v_ys4_2621_);
lean_inc_ref_n(v_ys3_2611_, 2);
lean_inc_ref(v_ys2_2610_);
lean_inc_ref(v_ys_2609_);
v___f_2626_ = lean_alloc_closure((void*)(l_Lean_Meta_MatcherApp_transform___redArg___lam__36___boxed), 8, 7);
lean_closure_set(v___f_2626_, 0, v_ys_2609_);
lean_closure_set(v___f_2626_, 1, v_ys2_2610_);
lean_closure_set(v___f_2626_, 2, v_ys3_2611_);
lean_closure_set(v___f_2626_, 3, v_ys4_2621_);
lean_closure_set(v___f_2626_, 4, v___x_2624_);
lean_closure_set(v___f_2626_, 5, v___x_2625_);
lean_closure_set(v___f_2626_, 6, v_inst_2614_);
lean_inc(v_toBind_2618_);
lean_inc_ref(v_args_2615_);
v___f_2627_ = lean_alloc_closure((void*)(l_Lean_Meta_MatcherApp_transform___redArg___lam__37), 11, 10);
lean_closure_set(v___f_2627_, 0, v_args_2615_);
lean_closure_set(v___f_2627_, 1, v_ys_2609_);
lean_closure_set(v___f_2627_, 2, v_ys2_2610_);
lean_closure_set(v___f_2627_, 3, v_ys3_2611_);
lean_closure_set(v___f_2627_, 4, v_ys4_2621_);
lean_closure_set(v___f_2627_, 5, v_onAlt_2616_);
lean_closure_set(v___f_2627_, 6, v_next_2617_);
lean_closure_set(v___f_2627_, 7, v_altType_2622_);
lean_closure_set(v___f_2627_, 8, v_toBind_2618_);
lean_closure_set(v___f_2627_, 9, v___f_2626_);
v___x_2628_ = l_Array_append___redArg(v_args_2615_, v_ys3_2611_);
lean_dec_ref(v_ys3_2611_);
v___x_2629_ = lean_alloc_closure((void*)(l_Lean_Meta_instantiateLambda___boxed), 7, 2);
lean_closure_set(v___x_2629_, 0, v___x_2619_);
lean_closure_set(v___x_2629_, 1, v___x_2628_);
v___x_2630_ = lean_apply_2(v_inst_2614_, lean_box(0), v___x_2629_);
v___x_2631_ = lean_apply_3(v_tryCatch_2623_, lean_box(0), v___x_2630_, v___f_2620_);
v___x_2632_ = lean_apply_4(v_toBind_2618_, lean_box(0), lean_box(0), v___x_2631_, v___f_2627_);
return v___x_2632_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_MatcherApp_transform___redArg___lam__38___boxed(lean_object* v_toMonadExceptOf_2633_, lean_object* v_ys_2634_, lean_object* v_ys2_2635_, lean_object* v_ys3_2636_, lean_object* v___x_2637_, lean_object* v_useSplitter_2638_, lean_object* v_inst_2639_, lean_object* v_args_2640_, lean_object* v_onAlt_2641_, lean_object* v_next_2642_, lean_object* v_toBind_2643_, lean_object* v___x_2644_, lean_object* v___f_2645_, lean_object* v_ys4_2646_, lean_object* v_altType_2647_){
_start:
{
uint8_t v___x_13650__boxed_2648_; uint8_t v_useSplitter_boxed_2649_; lean_object* v_res_2650_; 
v___x_13650__boxed_2648_ = lean_unbox(v___x_2637_);
v_useSplitter_boxed_2649_ = lean_unbox(v_useSplitter_2638_);
v_res_2650_ = l_Lean_Meta_MatcherApp_transform___redArg___lam__38(v_toMonadExceptOf_2633_, v_ys_2634_, v_ys2_2635_, v_ys3_2636_, v___x_13650__boxed_2648_, v_useSplitter_boxed_2649_, v_inst_2639_, v_args_2640_, v_onAlt_2641_, v_next_2642_, v_toBind_2643_, v___x_2644_, v___f_2645_, v_ys4_2646_, v_altType_2647_);
return v_res_2650_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_MatcherApp_transform___redArg___lam__39(lean_object* v_toMonadExceptOf_2651_, lean_object* v_ys_2652_, lean_object* v_ys2_2653_, uint8_t v___x_2654_, uint8_t v_useSplitter_2655_, lean_object* v_inst_2656_, lean_object* v_args_2657_, lean_object* v_onAlt_2658_, lean_object* v_next_2659_, lean_object* v_toBind_2660_, lean_object* v___x_2661_, lean_object* v___f_2662_, lean_object* v_fst_2663_, lean_object* v_inst_2664_, lean_object* v_inst_2665_, lean_object* v_ys3_2666_, lean_object* v_altType_2667_){
_start:
{
lean_object* v___x_2668_; lean_object* v___x_2669_; lean_object* v___f_2670_; lean_object* v___x_2671_; lean_object* v___x_2672_; 
v___x_2668_ = lean_box(v___x_2654_);
v___x_2669_ = lean_box(v_useSplitter_2655_);
v___f_2670_ = lean_alloc_closure((void*)(l_Lean_Meta_MatcherApp_transform___redArg___lam__38___boxed), 15, 13);
lean_closure_set(v___f_2670_, 0, v_toMonadExceptOf_2651_);
lean_closure_set(v___f_2670_, 1, v_ys_2652_);
lean_closure_set(v___f_2670_, 2, v_ys2_2653_);
lean_closure_set(v___f_2670_, 3, v_ys3_2666_);
lean_closure_set(v___f_2670_, 4, v___x_2668_);
lean_closure_set(v___f_2670_, 5, v___x_2669_);
lean_closure_set(v___f_2670_, 6, v_inst_2656_);
lean_closure_set(v___f_2670_, 7, v_args_2657_);
lean_closure_set(v___f_2670_, 8, v_onAlt_2658_);
lean_closure_set(v___f_2670_, 9, v_next_2659_);
lean_closure_set(v___f_2670_, 10, v_toBind_2660_);
lean_closure_set(v___f_2670_, 11, v___x_2661_);
lean_closure_set(v___f_2670_, 12, v___f_2662_);
v___x_2671_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2671_, 0, v_fst_2663_);
v___x_2672_ = l_Lean_Meta_forallBoundedTelescope___redArg(v_inst_2664_, v_inst_2665_, v_altType_2667_, v___x_2671_, v___f_2670_, v___x_2654_, v___x_2654_);
return v___x_2672_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_MatcherApp_transform___redArg___lam__39___boxed(lean_object** _args){
lean_object* v_toMonadExceptOf_2673_ = _args[0];
lean_object* v_ys_2674_ = _args[1];
lean_object* v_ys2_2675_ = _args[2];
lean_object* v___x_2676_ = _args[3];
lean_object* v_useSplitter_2677_ = _args[4];
lean_object* v_inst_2678_ = _args[5];
lean_object* v_args_2679_ = _args[6];
lean_object* v_onAlt_2680_ = _args[7];
lean_object* v_next_2681_ = _args[8];
lean_object* v_toBind_2682_ = _args[9];
lean_object* v___x_2683_ = _args[10];
lean_object* v___f_2684_ = _args[11];
lean_object* v_fst_2685_ = _args[12];
lean_object* v_inst_2686_ = _args[13];
lean_object* v_inst_2687_ = _args[14];
lean_object* v_ys3_2688_ = _args[15];
lean_object* v_altType_2689_ = _args[16];
_start:
{
uint8_t v___x_13680__boxed_2690_; uint8_t v_useSplitter_boxed_2691_; lean_object* v_res_2692_; 
v___x_13680__boxed_2690_ = lean_unbox(v___x_2676_);
v_useSplitter_boxed_2691_ = lean_unbox(v_useSplitter_2677_);
v_res_2692_ = l_Lean_Meta_MatcherApp_transform___redArg___lam__39(v_toMonadExceptOf_2673_, v_ys_2674_, v_ys2_2675_, v___x_13680__boxed_2690_, v_useSplitter_boxed_2691_, v_inst_2678_, v_args_2679_, v_onAlt_2680_, v_next_2681_, v_toBind_2682_, v___x_2683_, v___f_2684_, v_fst_2685_, v_inst_2686_, v_inst_2687_, v_ys3_2688_, v_altType_2689_);
return v_res_2692_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_MatcherApp_transform___redArg___lam__40(lean_object* v_toMonadExceptOf_2693_, lean_object* v_ys_2694_, uint8_t v___x_2695_, uint8_t v_useSplitter_2696_, lean_object* v_inst_2697_, lean_object* v_args_2698_, lean_object* v_onAlt_2699_, lean_object* v_next_2700_, lean_object* v_toBind_2701_, lean_object* v___x_2702_, lean_object* v___f_2703_, lean_object* v_fst_2704_, lean_object* v_inst_2705_, lean_object* v_inst_2706_, lean_object* v_numDiscrEqs_2707_, lean_object* v_ys2_2708_, lean_object* v_altType_2709_){
_start:
{
lean_object* v___x_2710_; lean_object* v___x_2711_; lean_object* v___f_2712_; lean_object* v___x_2713_; lean_object* v___x_2714_; 
v___x_2710_ = lean_box(v___x_2695_);
v___x_2711_ = lean_box(v_useSplitter_2696_);
lean_inc_ref(v_inst_2706_);
lean_inc_ref(v_inst_2705_);
v___f_2712_ = lean_alloc_closure((void*)(l_Lean_Meta_MatcherApp_transform___redArg___lam__39___boxed), 17, 15);
lean_closure_set(v___f_2712_, 0, v_toMonadExceptOf_2693_);
lean_closure_set(v___f_2712_, 1, v_ys_2694_);
lean_closure_set(v___f_2712_, 2, v_ys2_2708_);
lean_closure_set(v___f_2712_, 3, v___x_2710_);
lean_closure_set(v___f_2712_, 4, v___x_2711_);
lean_closure_set(v___f_2712_, 5, v_inst_2697_);
lean_closure_set(v___f_2712_, 6, v_args_2698_);
lean_closure_set(v___f_2712_, 7, v_onAlt_2699_);
lean_closure_set(v___f_2712_, 8, v_next_2700_);
lean_closure_set(v___f_2712_, 9, v_toBind_2701_);
lean_closure_set(v___f_2712_, 10, v___x_2702_);
lean_closure_set(v___f_2712_, 11, v___f_2703_);
lean_closure_set(v___f_2712_, 12, v_fst_2704_);
lean_closure_set(v___f_2712_, 13, v_inst_2705_);
lean_closure_set(v___f_2712_, 14, v_inst_2706_);
v___x_2713_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2713_, 0, v_numDiscrEqs_2707_);
v___x_2714_ = l_Lean_Meta_forallBoundedTelescope___redArg(v_inst_2705_, v_inst_2706_, v_altType_2709_, v___x_2713_, v___f_2712_, v___x_2695_, v___x_2695_);
return v___x_2714_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_MatcherApp_transform___redArg___lam__40___boxed(lean_object** _args){
lean_object* v_toMonadExceptOf_2715_ = _args[0];
lean_object* v_ys_2716_ = _args[1];
lean_object* v___x_2717_ = _args[2];
lean_object* v_useSplitter_2718_ = _args[3];
lean_object* v_inst_2719_ = _args[4];
lean_object* v_args_2720_ = _args[5];
lean_object* v_onAlt_2721_ = _args[6];
lean_object* v_next_2722_ = _args[7];
lean_object* v_toBind_2723_ = _args[8];
lean_object* v___x_2724_ = _args[9];
lean_object* v___f_2725_ = _args[10];
lean_object* v_fst_2726_ = _args[11];
lean_object* v_inst_2727_ = _args[12];
lean_object* v_inst_2728_ = _args[13];
lean_object* v_numDiscrEqs_2729_ = _args[14];
lean_object* v_ys2_2730_ = _args[15];
lean_object* v_altType_2731_ = _args[16];
_start:
{
uint8_t v___x_13708__boxed_2732_; uint8_t v_useSplitter_boxed_2733_; lean_object* v_res_2734_; 
v___x_13708__boxed_2732_ = lean_unbox(v___x_2717_);
v_useSplitter_boxed_2733_ = lean_unbox(v_useSplitter_2718_);
v_res_2734_ = l_Lean_Meta_MatcherApp_transform___redArg___lam__40(v_toMonadExceptOf_2715_, v_ys_2716_, v___x_13708__boxed_2732_, v_useSplitter_boxed_2733_, v_inst_2719_, v_args_2720_, v_onAlt_2721_, v_next_2722_, v_toBind_2723_, v___x_2724_, v___f_2725_, v_fst_2726_, v_inst_2727_, v_inst_2728_, v_numDiscrEqs_2729_, v_ys2_2730_, v_altType_2731_);
return v_res_2734_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_MatcherApp_transform___redArg___lam__41(lean_object* v_numOverlaps_2735_, lean_object* v_inst_2736_, lean_object* v_inst_2737_, lean_object* v___f_2738_, uint8_t v___x_2739_, lean_object* v_toBind_2740_, lean_object* v___f_2741_, lean_object* v_altType_2742_){
_start:
{
lean_object* v___x_2743_; lean_object* v___x_2744_; lean_object* v___x_2745_; 
v___x_2743_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2743_, 0, v_numOverlaps_2735_);
v___x_2744_ = l_Lean_Meta_forallBoundedTelescope___redArg(v_inst_2736_, v_inst_2737_, v_altType_2742_, v___x_2743_, v___f_2738_, v___x_2739_, v___x_2739_);
v___x_2745_ = lean_apply_4(v_toBind_2740_, lean_box(0), lean_box(0), v___x_2744_, v___f_2741_);
return v___x_2745_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_MatcherApp_transform___redArg___lam__41___boxed(lean_object* v_numOverlaps_2746_, lean_object* v_inst_2747_, lean_object* v_inst_2748_, lean_object* v___f_2749_, lean_object* v___x_2750_, lean_object* v_toBind_2751_, lean_object* v___f_2752_, lean_object* v_altType_2753_){
_start:
{
uint8_t v___x_13739__boxed_2754_; lean_object* v_res_2755_; 
v___x_13739__boxed_2754_ = lean_unbox(v___x_2750_);
v_res_2755_ = l_Lean_Meta_MatcherApp_transform___redArg___lam__41(v_numOverlaps_2746_, v_inst_2747_, v_inst_2748_, v___f_2749_, v___x_13739__boxed_2754_, v_toBind_2751_, v___f_2752_, v_altType_2753_);
return v_res_2755_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_MatcherApp_transform___redArg___lam__42(lean_object* v___f_2756_, lean_object* v_altType_2757_){
_start:
{
lean_object* v___x_2758_; 
v___x_2758_ = lean_apply_1(v___f_2756_, v_altType_2757_);
return v___x_2758_;
}
}
static lean_object* _init_l_Lean_Meta_MatcherApp_transform___redArg___lam__44___closed__2(void){
_start:
{
lean_object* v___x_2763_; lean_object* v___x_2764_; lean_object* v___x_2765_; 
v___x_2763_ = lean_box(0);
v___x_2764_ = ((lean_object*)(l_Lean_Meta_MatcherApp_transform___redArg___lam__44___closed__1));
v___x_2765_ = l_Lean_mkConst(v___x_2764_, v___x_2763_);
return v___x_2765_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_MatcherApp_transform___redArg___lam__44(uint8_t v_hasUnitThunk_2766_, lean_object* v_toPure_2767_, lean_object* v_toBind_2768_, lean_object* v___f_2769_, lean_object* v___x_2770_, lean_object* v_inst_2771_, lean_object* v___f_2772_, lean_object* v_altType_2773_){
_start:
{
if (v_hasUnitThunk_2766_ == 0)
{
lean_object* v___x_2774_; lean_object* v___x_2775_; 
lean_dec(v___f_2772_);
lean_dec(v_inst_2771_);
v___x_2774_ = lean_apply_2(v_toPure_2767_, lean_box(0), v_altType_2773_);
v___x_2775_ = lean_apply_4(v_toBind_2768_, lean_box(0), lean_box(0), v___x_2774_, v___f_2769_);
return v___x_2775_;
}
else
{
lean_object* v___x_2776_; lean_object* v___x_2777_; lean_object* v___x_2778_; lean_object* v___x_2779_; lean_object* v___x_2780_; lean_object* v___x_2781_; 
lean_dec(v___f_2769_);
lean_dec(v_toPure_2767_);
v___x_2776_ = lean_obj_once(&l_Lean_Meta_MatcherApp_transform___redArg___lam__44___closed__2, &l_Lean_Meta_MatcherApp_transform___redArg___lam__44___closed__2_once, _init_l_Lean_Meta_MatcherApp_transform___redArg___lam__44___closed__2);
v___x_2777_ = lean_mk_empty_array_with_capacity(v___x_2770_);
v___x_2778_ = lean_array_push(v___x_2777_, v___x_2776_);
v___x_2779_ = lean_alloc_closure((void*)(l_Lean_Meta_instantiateForall___boxed), 7, 2);
lean_closure_set(v___x_2779_, 0, v_altType_2773_);
lean_closure_set(v___x_2779_, 1, v___x_2778_);
v___x_2780_ = lean_apply_2(v_inst_2771_, lean_box(0), v___x_2779_);
v___x_2781_ = lean_apply_4(v_toBind_2768_, lean_box(0), lean_box(0), v___x_2780_, v___f_2772_);
return v___x_2781_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_MatcherApp_transform___redArg___lam__44___boxed(lean_object* v_hasUnitThunk_2782_, lean_object* v_toPure_2783_, lean_object* v_toBind_2784_, lean_object* v___f_2785_, lean_object* v___x_2786_, lean_object* v_inst_2787_, lean_object* v___f_2788_, lean_object* v_altType_2789_){
_start:
{
uint8_t v_hasUnitThunk_boxed_2790_; lean_object* v_res_2791_; 
v_hasUnitThunk_boxed_2790_ = lean_unbox(v_hasUnitThunk_2782_);
v_res_2791_ = l_Lean_Meta_MatcherApp_transform___redArg___lam__44(v_hasUnitThunk_boxed_2790_, v_toPure_2783_, v_toBind_2784_, v___f_2785_, v___x_2786_, v_inst_2787_, v___f_2788_, v_altType_2789_);
lean_dec(v___x_2786_);
return v_res_2791_;
}
}
static lean_object* _init_l_Lean_Meta_MatcherApp_transform___redArg___lam__43___closed__3(void){
_start:
{
lean_object* v___x_2795_; lean_object* v___x_2796_; lean_object* v___x_2797_; lean_object* v___x_2798_; lean_object* v___x_2799_; lean_object* v___x_2800_; 
v___x_2795_ = ((lean_object*)(l_Lean_Meta_MatcherApp_transform___redArg___lam__43___closed__2));
v___x_2796_ = lean_unsigned_to_nat(8u);
v___x_2797_ = lean_unsigned_to_nat(366u);
v___x_2798_ = ((lean_object*)(l_Lean_Meta_MatcherApp_transform___redArg___lam__43___closed__1));
v___x_2799_ = ((lean_object*)(l_Lean_Meta_MatcherApp_transform___redArg___lam__43___closed__0));
v___x_2800_ = l_mkPanicMessageWithDecl(v___x_2799_, v___x_2798_, v___x_2797_, v___x_2796_, v___x_2795_);
return v___x_2800_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_MatcherApp_transform___redArg___lam__43(lean_object* v___x_2801_, lean_object* v___x_2802_, lean_object* v_toMonadExceptOf_2803_, uint8_t v___x_2804_, uint8_t v_useSplitter_2805_, lean_object* v_inst_2806_, lean_object* v_onAlt_2807_, lean_object* v_next_2808_, lean_object* v_toBind_2809_, lean_object* v___x_2810_, lean_object* v___f_2811_, lean_object* v_fst_2812_, lean_object* v_inst_2813_, lean_object* v_inst_2814_, lean_object* v_numDiscrEqs_2815_, lean_object* v___f_2816_, lean_object* v_toPure_2817_, lean_object* v___x_2818_, lean_object* v___x_2819_, lean_object* v_ys_2820_, lean_object* v_args_2821_){
_start:
{
lean_object* v_numFields_2822_; lean_object* v_numOverlaps_2823_; uint8_t v_hasUnitThunk_2824_; lean_object* v___x_2825_; uint8_t v___x_2826_; 
v_numFields_2822_ = lean_ctor_get(v___x_2801_, 0);
lean_inc(v_numFields_2822_);
v_numOverlaps_2823_ = lean_ctor_get(v___x_2801_, 1);
lean_inc(v_numOverlaps_2823_);
v_hasUnitThunk_2824_ = lean_ctor_get_uint8(v___x_2801_, sizeof(void*)*2);
lean_dec_ref(v___x_2801_);
v___x_2825_ = lean_array_get_size(v_ys_2820_);
v___x_2826_ = lean_nat_dec_eq(v___x_2825_, v_numFields_2822_);
lean_dec(v_numFields_2822_);
if (v___x_2826_ == 0)
{
lean_object* v___x_2827_; lean_object* v___x_2828_; 
lean_dec(v_numOverlaps_2823_);
lean_dec_ref(v_args_2821_);
lean_dec_ref(v_ys_2820_);
lean_dec_ref(v___x_2819_);
lean_dec(v___x_2818_);
lean_dec(v_toPure_2817_);
lean_dec(v___f_2816_);
lean_dec(v_numDiscrEqs_2815_);
lean_dec_ref(v_inst_2814_);
lean_dec_ref(v_inst_2813_);
lean_dec(v_fst_2812_);
lean_dec(v___f_2811_);
lean_dec_ref(v___x_2810_);
lean_dec(v_toBind_2809_);
lean_dec(v_next_2808_);
lean_dec(v_onAlt_2807_);
lean_dec(v_inst_2806_);
lean_dec_ref(v_toMonadExceptOf_2803_);
v___x_2827_ = lean_obj_once(&l_Lean_Meta_MatcherApp_transform___redArg___lam__43___closed__3, &l_Lean_Meta_MatcherApp_transform___redArg___lam__43___closed__3_once, _init_l_Lean_Meta_MatcherApp_transform___redArg___lam__43___closed__3);
v___x_2828_ = l_panic___redArg(v___x_2802_, v___x_2827_);
return v___x_2828_;
}
else
{
lean_object* v___x_2829_; lean_object* v___x_2830_; lean_object* v___f_2831_; lean_object* v___x_2832_; lean_object* v___f_2833_; lean_object* v___f_2834_; lean_object* v___x_2835_; lean_object* v___f_2836_; lean_object* v___x_2837_; lean_object* v___x_2838_; lean_object* v___x_2839_; 
v___x_2829_ = lean_box(v___x_2804_);
v___x_2830_ = lean_box(v_useSplitter_2805_);
lean_inc_ref(v_inst_2814_);
lean_inc_ref(v_inst_2813_);
lean_inc_n(v_toBind_2809_, 3);
lean_inc_n(v_inst_2806_, 2);
lean_inc_ref(v_ys_2820_);
v___f_2831_ = lean_alloc_closure((void*)(l_Lean_Meta_MatcherApp_transform___redArg___lam__40___boxed), 17, 15);
lean_closure_set(v___f_2831_, 0, v_toMonadExceptOf_2803_);
lean_closure_set(v___f_2831_, 1, v_ys_2820_);
lean_closure_set(v___f_2831_, 2, v___x_2829_);
lean_closure_set(v___f_2831_, 3, v___x_2830_);
lean_closure_set(v___f_2831_, 4, v_inst_2806_);
lean_closure_set(v___f_2831_, 5, v_args_2821_);
lean_closure_set(v___f_2831_, 6, v_onAlt_2807_);
lean_closure_set(v___f_2831_, 7, v_next_2808_);
lean_closure_set(v___f_2831_, 8, v_toBind_2809_);
lean_closure_set(v___f_2831_, 9, v___x_2810_);
lean_closure_set(v___f_2831_, 10, v___f_2811_);
lean_closure_set(v___f_2831_, 11, v_fst_2812_);
lean_closure_set(v___f_2831_, 12, v_inst_2813_);
lean_closure_set(v___f_2831_, 13, v_inst_2814_);
lean_closure_set(v___f_2831_, 14, v_numDiscrEqs_2815_);
v___x_2832_ = lean_box(v___x_2804_);
v___f_2833_ = lean_alloc_closure((void*)(l_Lean_Meta_MatcherApp_transform___redArg___lam__41___boxed), 8, 7);
lean_closure_set(v___f_2833_, 0, v_numOverlaps_2823_);
lean_closure_set(v___f_2833_, 1, v_inst_2813_);
lean_closure_set(v___f_2833_, 2, v_inst_2814_);
lean_closure_set(v___f_2833_, 3, v___f_2831_);
lean_closure_set(v___f_2833_, 4, v___x_2832_);
lean_closure_set(v___f_2833_, 5, v_toBind_2809_);
lean_closure_set(v___f_2833_, 6, v___f_2816_);
v___f_2834_ = lean_alloc_closure((void*)(l_Lean_Meta_MatcherApp_transform___redArg___lam__42), 2, 1);
lean_closure_set(v___f_2834_, 0, v___f_2833_);
v___x_2835_ = lean_box(v_hasUnitThunk_2824_);
lean_inc_ref(v___f_2834_);
v___f_2836_ = lean_alloc_closure((void*)(l_Lean_Meta_MatcherApp_transform___redArg___lam__44___boxed), 8, 7);
lean_closure_set(v___f_2836_, 0, v___x_2835_);
lean_closure_set(v___f_2836_, 1, v_toPure_2817_);
lean_closure_set(v___f_2836_, 2, v_toBind_2809_);
lean_closure_set(v___f_2836_, 3, v___f_2834_);
lean_closure_set(v___f_2836_, 4, v___x_2818_);
lean_closure_set(v___f_2836_, 5, v_inst_2806_);
lean_closure_set(v___f_2836_, 6, v___f_2834_);
v___x_2837_ = lean_alloc_closure((void*)(l_Lean_Meta_instantiateForall___boxed), 7, 2);
lean_closure_set(v___x_2837_, 0, v___x_2819_);
lean_closure_set(v___x_2837_, 1, v_ys_2820_);
v___x_2838_ = lean_apply_2(v_inst_2806_, lean_box(0), v___x_2837_);
v___x_2839_ = lean_apply_4(v_toBind_2809_, lean_box(0), lean_box(0), v___x_2838_, v___f_2836_);
return v___x_2839_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_MatcherApp_transform___redArg___lam__43___boxed(lean_object** _args){
lean_object* v___x_2840_ = _args[0];
lean_object* v___x_2841_ = _args[1];
lean_object* v_toMonadExceptOf_2842_ = _args[2];
lean_object* v___x_2843_ = _args[3];
lean_object* v_useSplitter_2844_ = _args[4];
lean_object* v_inst_2845_ = _args[5];
lean_object* v_onAlt_2846_ = _args[6];
lean_object* v_next_2847_ = _args[7];
lean_object* v_toBind_2848_ = _args[8];
lean_object* v___x_2849_ = _args[9];
lean_object* v___f_2850_ = _args[10];
lean_object* v_fst_2851_ = _args[11];
lean_object* v_inst_2852_ = _args[12];
lean_object* v_inst_2853_ = _args[13];
lean_object* v_numDiscrEqs_2854_ = _args[14];
lean_object* v___f_2855_ = _args[15];
lean_object* v_toPure_2856_ = _args[16];
lean_object* v___x_2857_ = _args[17];
lean_object* v___x_2858_ = _args[18];
lean_object* v_ys_2859_ = _args[19];
lean_object* v_args_2860_ = _args[20];
_start:
{
uint8_t v___x_13831__boxed_2861_; uint8_t v_useSplitter_boxed_2862_; lean_object* v_res_2863_; 
v___x_13831__boxed_2861_ = lean_unbox(v___x_2843_);
v_useSplitter_boxed_2862_ = lean_unbox(v_useSplitter_2844_);
v_res_2863_ = l_Lean_Meta_MatcherApp_transform___redArg___lam__43(v___x_2840_, v___x_2841_, v_toMonadExceptOf_2842_, v___x_13831__boxed_2861_, v_useSplitter_boxed_2862_, v_inst_2845_, v_onAlt_2846_, v_next_2847_, v_toBind_2848_, v___x_2849_, v___f_2850_, v_fst_2851_, v_inst_2852_, v_inst_2853_, v_numDiscrEqs_2854_, v___f_2855_, v_toPure_2856_, v___x_2857_, v___x_2858_, v_ys_2859_, v_args_2860_);
lean_dec(v___x_2841_);
return v_res_2863_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_MatcherApp_transform___redArg___lam__45(lean_object* v_fst_2864_, lean_object* v___x_2865_, lean_object* v___x_2866_, lean_object* v___x_2867_, lean_object* v___x_2868_, lean_object* v___x_2869_, lean_object* v_toPure_2870_, lean_object* v_alt_x27_2871_){
_start:
{
lean_object* v___x_2872_; lean_object* v___x_2873_; lean_object* v___x_2874_; lean_object* v___x_2875_; lean_object* v___x_2876_; lean_object* v___x_2877_; lean_object* v___x_2878_; lean_object* v___x_2879_; 
v___x_2872_ = lean_array_push(v_fst_2864_, v_alt_x27_2871_);
v___x_2873_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2873_, 0, v___x_2865_);
lean_ctor_set(v___x_2873_, 1, v___x_2866_);
v___x_2874_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2874_, 0, v___x_2867_);
lean_ctor_set(v___x_2874_, 1, v___x_2873_);
v___x_2875_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2875_, 0, v___x_2868_);
lean_ctor_set(v___x_2875_, 1, v___x_2874_);
v___x_2876_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2876_, 0, v___x_2869_);
lean_ctor_set(v___x_2876_, 1, v___x_2875_);
v___x_2877_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2877_, 0, v___x_2872_);
lean_ctor_set(v___x_2877_, 1, v___x_2876_);
v___x_2878_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2878_, 0, v___x_2877_);
v___x_2879_ = lean_apply_2(v_toPure_2870_, lean_box(0), v___x_2878_);
return v___x_2879_;
}
}
static lean_object* _init_l_Lean_Meta_MatcherApp_transform___redArg___lam__46___closed__1(void){
_start:
{
lean_object* v___x_2881_; lean_object* v___x_2882_; lean_object* v___x_2883_; lean_object* v___x_2884_; lean_object* v___x_2885_; lean_object* v___x_2886_; 
v___x_2881_ = ((lean_object*)(l_Lean_Meta_MatcherApp_transform___redArg___lam__46___closed__0));
v___x_2882_ = lean_unsigned_to_nat(6u);
v___x_2883_ = lean_unsigned_to_nat(364u);
v___x_2884_ = ((lean_object*)(l_Lean_Meta_MatcherApp_transform___redArg___lam__43___closed__1));
v___x_2885_ = ((lean_object*)(l_Lean_Meta_MatcherApp_transform___redArg___lam__43___closed__0));
v___x_2886_ = l_mkPanicMessageWithDecl(v___x_2885_, v___x_2884_, v___x_2883_, v___x_2882_, v___x_2881_);
return v___x_2886_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_MatcherApp_transform___redArg___lam__46(lean_object* v___x_2887_, lean_object* v_toPure_2888_, lean_object* v_toBind_2889_, lean_object* v___f_2890_, lean_object* v___x_2891_, lean_object* v___x_2892_, lean_object* v_inst_2893_, lean_object* v___x_2894_, lean_object* v_toMonadExceptOf_2895_, uint8_t v___x_2896_, uint8_t v_useSplitter_2897_, lean_object* v_onAlt_2898_, lean_object* v___f_2899_, lean_object* v_fst_2900_, lean_object* v_inst_2901_, lean_object* v_inst_2902_, lean_object* v_numDiscrEqs_2903_, lean_object* v_next_2904_, lean_object* v_acc_2905_, lean_object* v_h_2906_, lean_object* v_G_2907_){
_start:
{
uint8_t v___x_2908_; 
v___x_2908_ = lean_nat_dec_lt(v_next_2904_, v___x_2887_);
if (v___x_2908_ == 0)
{
lean_object* v___x_2909_; 
lean_dec(v_G_2907_);
lean_dec(v_next_2904_);
lean_dec(v_numDiscrEqs_2903_);
lean_dec_ref(v_inst_2902_);
lean_dec_ref(v_inst_2901_);
lean_dec(v_fst_2900_);
lean_dec(v___f_2899_);
lean_dec(v_onAlt_2898_);
lean_dec_ref(v_toMonadExceptOf_2895_);
lean_dec(v___x_2894_);
lean_dec(v_inst_2893_);
lean_dec(v___f_2890_);
lean_dec(v_toBind_2889_);
v___x_2909_ = lean_apply_2(v_toPure_2888_, lean_box(0), v_acc_2905_);
return v___x_2909_;
}
else
{
lean_object* v_snd_2910_; lean_object* v_snd_2911_; lean_object* v_snd_2912_; lean_object* v_snd_2913_; lean_object* v_snd_2914_; lean_object* v_fst_2915_; lean_object* v___x_2917_; uint8_t v_isShared_2918_; uint8_t v_isSharedCheck_3125_; 
v_snd_2910_ = lean_ctor_get(v_acc_2905_, 1);
lean_inc(v_snd_2910_);
v_snd_2911_ = lean_ctor_get(v_snd_2910_, 1);
lean_inc(v_snd_2911_);
v_snd_2912_ = lean_ctor_get(v_snd_2911_, 1);
lean_inc(v_snd_2912_);
v_snd_2913_ = lean_ctor_get(v_snd_2912_, 1);
lean_inc(v_snd_2913_);
v_snd_2914_ = lean_ctor_get(v_snd_2913_, 1);
lean_inc(v_snd_2914_);
v_fst_2915_ = lean_ctor_get(v_acc_2905_, 0);
v_isSharedCheck_3125_ = !lean_is_exclusive(v_acc_2905_);
if (v_isSharedCheck_3125_ == 0)
{
lean_object* v_unused_3126_; 
v_unused_3126_ = lean_ctor_get(v_acc_2905_, 1);
lean_dec(v_unused_3126_);
v___x_2917_ = v_acc_2905_;
v_isShared_2918_ = v_isSharedCheck_3125_;
goto v_resetjp_2916_;
}
else
{
lean_inc(v_fst_2915_);
lean_dec(v_acc_2905_);
v___x_2917_ = lean_box(0);
v_isShared_2918_ = v_isSharedCheck_3125_;
goto v_resetjp_2916_;
}
v_resetjp_2916_:
{
lean_object* v_fst_2919_; lean_object* v___x_2921_; uint8_t v_isShared_2922_; uint8_t v_isSharedCheck_3123_; 
v_fst_2919_ = lean_ctor_get(v_snd_2910_, 0);
v_isSharedCheck_3123_ = !lean_is_exclusive(v_snd_2910_);
if (v_isSharedCheck_3123_ == 0)
{
lean_object* v_unused_3124_; 
v_unused_3124_ = lean_ctor_get(v_snd_2910_, 1);
lean_dec(v_unused_3124_);
v___x_2921_ = v_snd_2910_;
v_isShared_2922_ = v_isSharedCheck_3123_;
goto v_resetjp_2920_;
}
else
{
lean_inc(v_fst_2919_);
lean_dec(v_snd_2910_);
v___x_2921_ = lean_box(0);
v_isShared_2922_ = v_isSharedCheck_3123_;
goto v_resetjp_2920_;
}
v_resetjp_2920_:
{
lean_object* v_fst_2923_; lean_object* v___x_2925_; uint8_t v_isShared_2926_; uint8_t v_isSharedCheck_3121_; 
v_fst_2923_ = lean_ctor_get(v_snd_2911_, 0);
v_isSharedCheck_3121_ = !lean_is_exclusive(v_snd_2911_);
if (v_isSharedCheck_3121_ == 0)
{
lean_object* v_unused_3122_; 
v_unused_3122_ = lean_ctor_get(v_snd_2911_, 1);
lean_dec(v_unused_3122_);
v___x_2925_ = v_snd_2911_;
v_isShared_2926_ = v_isSharedCheck_3121_;
goto v_resetjp_2924_;
}
else
{
lean_inc(v_fst_2923_);
lean_dec(v_snd_2911_);
v___x_2925_ = lean_box(0);
v_isShared_2926_ = v_isSharedCheck_3121_;
goto v_resetjp_2924_;
}
v_resetjp_2924_:
{
lean_object* v_fst_2927_; lean_object* v___x_2929_; uint8_t v_isShared_2930_; uint8_t v_isSharedCheck_3119_; 
v_fst_2927_ = lean_ctor_get(v_snd_2912_, 0);
v_isSharedCheck_3119_ = !lean_is_exclusive(v_snd_2912_);
if (v_isSharedCheck_3119_ == 0)
{
lean_object* v_unused_3120_; 
v_unused_3120_ = lean_ctor_get(v_snd_2912_, 1);
lean_dec(v_unused_3120_);
v___x_2929_ = v_snd_2912_;
v_isShared_2930_ = v_isSharedCheck_3119_;
goto v_resetjp_2928_;
}
else
{
lean_inc(v_fst_2927_);
lean_dec(v_snd_2912_);
v___x_2929_ = lean_box(0);
v_isShared_2930_ = v_isSharedCheck_3119_;
goto v_resetjp_2928_;
}
v_resetjp_2928_:
{
lean_object* v_fst_2931_; lean_object* v___x_2933_; uint8_t v_isShared_2934_; uint8_t v_isSharedCheck_3117_; 
v_fst_2931_ = lean_ctor_get(v_snd_2913_, 0);
v_isSharedCheck_3117_ = !lean_is_exclusive(v_snd_2913_);
if (v_isSharedCheck_3117_ == 0)
{
lean_object* v_unused_3118_; 
v_unused_3118_ = lean_ctor_get(v_snd_2913_, 1);
lean_dec(v_unused_3118_);
v___x_2933_ = v_snd_2913_;
v_isShared_2934_ = v_isSharedCheck_3117_;
goto v_resetjp_2932_;
}
else
{
lean_inc(v_fst_2931_);
lean_dec(v_snd_2913_);
v___x_2933_ = lean_box(0);
v_isShared_2934_ = v_isSharedCheck_3117_;
goto v_resetjp_2932_;
}
v_resetjp_2932_:
{
lean_object* v_array_2935_; lean_object* v_start_2936_; lean_object* v_stop_2937_; lean_object* v___f_2938_; lean_object* v___y_2940_; uint8_t v___x_2943_; 
v_array_2935_ = lean_ctor_get(v_snd_2914_, 0);
v_start_2936_ = lean_ctor_get(v_snd_2914_, 1);
v_stop_2937_ = lean_ctor_get(v_snd_2914_, 2);
lean_inc(v_next_2904_);
lean_inc(v_toPure_2888_);
v___f_2938_ = lean_alloc_closure((void*)(l_Lean_Meta_MatcherApp_transform___redArg___lam__35___boxed), 4, 3);
lean_closure_set(v___f_2938_, 0, v_toPure_2888_);
lean_closure_set(v___f_2938_, 1, v_next_2904_);
lean_closure_set(v___f_2938_, 2, v_G_2907_);
v___x_2943_ = lean_nat_dec_lt(v_start_2936_, v_stop_2937_);
if (v___x_2943_ == 0)
{
lean_object* v___x_2945_; 
lean_dec(v_next_2904_);
lean_dec(v_numDiscrEqs_2903_);
lean_dec_ref(v_inst_2902_);
lean_dec_ref(v_inst_2901_);
lean_dec(v_fst_2900_);
lean_dec(v___f_2899_);
lean_dec(v_onAlt_2898_);
lean_dec_ref(v_toMonadExceptOf_2895_);
lean_dec(v___x_2894_);
lean_dec(v_inst_2893_);
if (v_isShared_2934_ == 0)
{
v___x_2945_ = v___x_2933_;
goto v_reusejp_2944_;
}
else
{
lean_object* v_reuseFailAlloc_2960_; 
v_reuseFailAlloc_2960_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2960_, 0, v_fst_2931_);
lean_ctor_set(v_reuseFailAlloc_2960_, 1, v_snd_2914_);
v___x_2945_ = v_reuseFailAlloc_2960_;
goto v_reusejp_2944_;
}
v_reusejp_2944_:
{
lean_object* v___x_2947_; 
if (v_isShared_2930_ == 0)
{
lean_ctor_set(v___x_2929_, 1, v___x_2945_);
v___x_2947_ = v___x_2929_;
goto v_reusejp_2946_;
}
else
{
lean_object* v_reuseFailAlloc_2959_; 
v_reuseFailAlloc_2959_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2959_, 0, v_fst_2927_);
lean_ctor_set(v_reuseFailAlloc_2959_, 1, v___x_2945_);
v___x_2947_ = v_reuseFailAlloc_2959_;
goto v_reusejp_2946_;
}
v_reusejp_2946_:
{
lean_object* v___x_2949_; 
if (v_isShared_2926_ == 0)
{
lean_ctor_set(v___x_2925_, 1, v___x_2947_);
v___x_2949_ = v___x_2925_;
goto v_reusejp_2948_;
}
else
{
lean_object* v_reuseFailAlloc_2958_; 
v_reuseFailAlloc_2958_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2958_, 0, v_fst_2923_);
lean_ctor_set(v_reuseFailAlloc_2958_, 1, v___x_2947_);
v___x_2949_ = v_reuseFailAlloc_2958_;
goto v_reusejp_2948_;
}
v_reusejp_2948_:
{
lean_object* v___x_2951_; 
if (v_isShared_2922_ == 0)
{
lean_ctor_set(v___x_2921_, 1, v___x_2949_);
v___x_2951_ = v___x_2921_;
goto v_reusejp_2950_;
}
else
{
lean_object* v_reuseFailAlloc_2957_; 
v_reuseFailAlloc_2957_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2957_, 0, v_fst_2919_);
lean_ctor_set(v_reuseFailAlloc_2957_, 1, v___x_2949_);
v___x_2951_ = v_reuseFailAlloc_2957_;
goto v_reusejp_2950_;
}
v_reusejp_2950_:
{
lean_object* v___x_2953_; 
if (v_isShared_2918_ == 0)
{
lean_ctor_set(v___x_2917_, 1, v___x_2951_);
v___x_2953_ = v___x_2917_;
goto v_reusejp_2952_;
}
else
{
lean_object* v_reuseFailAlloc_2956_; 
v_reuseFailAlloc_2956_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2956_, 0, v_fst_2915_);
lean_ctor_set(v_reuseFailAlloc_2956_, 1, v___x_2951_);
v___x_2953_ = v_reuseFailAlloc_2956_;
goto v_reusejp_2952_;
}
v_reusejp_2952_:
{
lean_object* v___x_2954_; lean_object* v___x_2955_; 
v___x_2954_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2954_, 0, v___x_2953_);
v___x_2955_ = lean_apply_2(v_toPure_2888_, lean_box(0), v___x_2954_);
v___y_2940_ = v___x_2955_;
goto v___jp_2939_;
}
}
}
}
}
}
else
{
lean_object* v___x_2962_; uint8_t v_isShared_2963_; uint8_t v_isSharedCheck_3113_; 
lean_inc(v_stop_2937_);
lean_inc(v_start_2936_);
lean_inc_ref(v_array_2935_);
v_isSharedCheck_3113_ = !lean_is_exclusive(v_snd_2914_);
if (v_isSharedCheck_3113_ == 0)
{
lean_object* v_unused_3114_; lean_object* v_unused_3115_; lean_object* v_unused_3116_; 
v_unused_3114_ = lean_ctor_get(v_snd_2914_, 2);
lean_dec(v_unused_3114_);
v_unused_3115_ = lean_ctor_get(v_snd_2914_, 1);
lean_dec(v_unused_3115_);
v_unused_3116_ = lean_ctor_get(v_snd_2914_, 0);
lean_dec(v_unused_3116_);
v___x_2962_ = v_snd_2914_;
v_isShared_2963_ = v_isSharedCheck_3113_;
goto v_resetjp_2961_;
}
else
{
lean_dec(v_snd_2914_);
v___x_2962_ = lean_box(0);
v_isShared_2963_ = v_isSharedCheck_3113_;
goto v_resetjp_2961_;
}
v_resetjp_2961_:
{
lean_object* v_array_2964_; lean_object* v_start_2965_; lean_object* v_stop_2966_; lean_object* v___x_2967_; lean_object* v___x_2968_; lean_object* v___x_2969_; lean_object* v___x_2971_; 
v_array_2964_ = lean_ctor_get(v_fst_2931_, 0);
v_start_2965_ = lean_ctor_get(v_fst_2931_, 1);
v_stop_2966_ = lean_ctor_get(v_fst_2931_, 2);
v___x_2967_ = lean_array_fget(v_array_2935_, v_start_2936_);
v___x_2968_ = lean_unsigned_to_nat(1u);
v___x_2969_ = lean_nat_add(v_start_2936_, v___x_2968_);
lean_dec(v_start_2936_);
if (v_isShared_2963_ == 0)
{
lean_ctor_set(v___x_2962_, 1, v___x_2969_);
v___x_2971_ = v___x_2962_;
goto v_reusejp_2970_;
}
else
{
lean_object* v_reuseFailAlloc_3112_; 
v_reuseFailAlloc_3112_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_3112_, 0, v_array_2935_);
lean_ctor_set(v_reuseFailAlloc_3112_, 1, v___x_2969_);
lean_ctor_set(v_reuseFailAlloc_3112_, 2, v_stop_2937_);
v___x_2971_ = v_reuseFailAlloc_3112_;
goto v_reusejp_2970_;
}
v_reusejp_2970_:
{
uint8_t v___x_2972_; 
v___x_2972_ = lean_nat_dec_lt(v_start_2965_, v_stop_2966_);
if (v___x_2972_ == 0)
{
lean_object* v___x_2974_; 
lean_dec(v___x_2967_);
lean_dec(v_next_2904_);
lean_dec(v_numDiscrEqs_2903_);
lean_dec_ref(v_inst_2902_);
lean_dec_ref(v_inst_2901_);
lean_dec(v_fst_2900_);
lean_dec(v___f_2899_);
lean_dec(v_onAlt_2898_);
lean_dec_ref(v_toMonadExceptOf_2895_);
lean_dec(v___x_2894_);
lean_dec(v_inst_2893_);
if (v_isShared_2934_ == 0)
{
lean_ctor_set(v___x_2933_, 1, v___x_2971_);
v___x_2974_ = v___x_2933_;
goto v_reusejp_2973_;
}
else
{
lean_object* v_reuseFailAlloc_2989_; 
v_reuseFailAlloc_2989_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2989_, 0, v_fst_2931_);
lean_ctor_set(v_reuseFailAlloc_2989_, 1, v___x_2971_);
v___x_2974_ = v_reuseFailAlloc_2989_;
goto v_reusejp_2973_;
}
v_reusejp_2973_:
{
lean_object* v___x_2976_; 
if (v_isShared_2930_ == 0)
{
lean_ctor_set(v___x_2929_, 1, v___x_2974_);
v___x_2976_ = v___x_2929_;
goto v_reusejp_2975_;
}
else
{
lean_object* v_reuseFailAlloc_2988_; 
v_reuseFailAlloc_2988_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2988_, 0, v_fst_2927_);
lean_ctor_set(v_reuseFailAlloc_2988_, 1, v___x_2974_);
v___x_2976_ = v_reuseFailAlloc_2988_;
goto v_reusejp_2975_;
}
v_reusejp_2975_:
{
lean_object* v___x_2978_; 
if (v_isShared_2926_ == 0)
{
lean_ctor_set(v___x_2925_, 1, v___x_2976_);
v___x_2978_ = v___x_2925_;
goto v_reusejp_2977_;
}
else
{
lean_object* v_reuseFailAlloc_2987_; 
v_reuseFailAlloc_2987_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2987_, 0, v_fst_2923_);
lean_ctor_set(v_reuseFailAlloc_2987_, 1, v___x_2976_);
v___x_2978_ = v_reuseFailAlloc_2987_;
goto v_reusejp_2977_;
}
v_reusejp_2977_:
{
lean_object* v___x_2980_; 
if (v_isShared_2922_ == 0)
{
lean_ctor_set(v___x_2921_, 1, v___x_2978_);
v___x_2980_ = v___x_2921_;
goto v_reusejp_2979_;
}
else
{
lean_object* v_reuseFailAlloc_2986_; 
v_reuseFailAlloc_2986_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2986_, 0, v_fst_2919_);
lean_ctor_set(v_reuseFailAlloc_2986_, 1, v___x_2978_);
v___x_2980_ = v_reuseFailAlloc_2986_;
goto v_reusejp_2979_;
}
v_reusejp_2979_:
{
lean_object* v___x_2982_; 
if (v_isShared_2918_ == 0)
{
lean_ctor_set(v___x_2917_, 1, v___x_2980_);
v___x_2982_ = v___x_2917_;
goto v_reusejp_2981_;
}
else
{
lean_object* v_reuseFailAlloc_2985_; 
v_reuseFailAlloc_2985_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2985_, 0, v_fst_2915_);
lean_ctor_set(v_reuseFailAlloc_2985_, 1, v___x_2980_);
v___x_2982_ = v_reuseFailAlloc_2985_;
goto v_reusejp_2981_;
}
v_reusejp_2981_:
{
lean_object* v___x_2983_; lean_object* v___x_2984_; 
v___x_2983_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2983_, 0, v___x_2982_);
v___x_2984_ = lean_apply_2(v_toPure_2888_, lean_box(0), v___x_2983_);
v___y_2940_ = v___x_2984_;
goto v___jp_2939_;
}
}
}
}
}
}
else
{
lean_object* v___x_2991_; uint8_t v_isShared_2992_; uint8_t v_isSharedCheck_3108_; 
lean_inc(v_stop_2966_);
lean_inc(v_start_2965_);
lean_inc_ref(v_array_2964_);
v_isSharedCheck_3108_ = !lean_is_exclusive(v_fst_2931_);
if (v_isSharedCheck_3108_ == 0)
{
lean_object* v_unused_3109_; lean_object* v_unused_3110_; lean_object* v_unused_3111_; 
v_unused_3109_ = lean_ctor_get(v_fst_2931_, 2);
lean_dec(v_unused_3109_);
v_unused_3110_ = lean_ctor_get(v_fst_2931_, 1);
lean_dec(v_unused_3110_);
v_unused_3111_ = lean_ctor_get(v_fst_2931_, 0);
lean_dec(v_unused_3111_);
v___x_2991_ = v_fst_2931_;
v_isShared_2992_ = v_isSharedCheck_3108_;
goto v_resetjp_2990_;
}
else
{
lean_dec(v_fst_2931_);
v___x_2991_ = lean_box(0);
v_isShared_2992_ = v_isSharedCheck_3108_;
goto v_resetjp_2990_;
}
v_resetjp_2990_:
{
lean_object* v_array_2993_; lean_object* v_start_2994_; lean_object* v_stop_2995_; lean_object* v___x_2996_; lean_object* v___x_2997_; lean_object* v___x_2999_; 
v_array_2993_ = lean_ctor_get(v_fst_2927_, 0);
v_start_2994_ = lean_ctor_get(v_fst_2927_, 1);
v_stop_2995_ = lean_ctor_get(v_fst_2927_, 2);
v___x_2996_ = lean_array_fget(v_array_2964_, v_start_2965_);
v___x_2997_ = lean_nat_add(v_start_2965_, v___x_2968_);
lean_dec(v_start_2965_);
if (v_isShared_2992_ == 0)
{
lean_ctor_set(v___x_2991_, 1, v___x_2997_);
v___x_2999_ = v___x_2991_;
goto v_reusejp_2998_;
}
else
{
lean_object* v_reuseFailAlloc_3107_; 
v_reuseFailAlloc_3107_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_3107_, 0, v_array_2964_);
lean_ctor_set(v_reuseFailAlloc_3107_, 1, v___x_2997_);
lean_ctor_set(v_reuseFailAlloc_3107_, 2, v_stop_2966_);
v___x_2999_ = v_reuseFailAlloc_3107_;
goto v_reusejp_2998_;
}
v_reusejp_2998_:
{
uint8_t v___x_3000_; 
v___x_3000_ = lean_nat_dec_lt(v_start_2994_, v_stop_2995_);
if (v___x_3000_ == 0)
{
lean_object* v___x_3002_; 
lean_dec(v___x_2996_);
lean_dec(v___x_2967_);
lean_dec(v_next_2904_);
lean_dec(v_numDiscrEqs_2903_);
lean_dec_ref(v_inst_2902_);
lean_dec_ref(v_inst_2901_);
lean_dec(v_fst_2900_);
lean_dec(v___f_2899_);
lean_dec(v_onAlt_2898_);
lean_dec_ref(v_toMonadExceptOf_2895_);
lean_dec(v___x_2894_);
lean_dec(v_inst_2893_);
if (v_isShared_2934_ == 0)
{
lean_ctor_set(v___x_2933_, 1, v___x_2971_);
lean_ctor_set(v___x_2933_, 0, v___x_2999_);
v___x_3002_ = v___x_2933_;
goto v_reusejp_3001_;
}
else
{
lean_object* v_reuseFailAlloc_3017_; 
v_reuseFailAlloc_3017_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3017_, 0, v___x_2999_);
lean_ctor_set(v_reuseFailAlloc_3017_, 1, v___x_2971_);
v___x_3002_ = v_reuseFailAlloc_3017_;
goto v_reusejp_3001_;
}
v_reusejp_3001_:
{
lean_object* v___x_3004_; 
if (v_isShared_2930_ == 0)
{
lean_ctor_set(v___x_2929_, 1, v___x_3002_);
v___x_3004_ = v___x_2929_;
goto v_reusejp_3003_;
}
else
{
lean_object* v_reuseFailAlloc_3016_; 
v_reuseFailAlloc_3016_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3016_, 0, v_fst_2927_);
lean_ctor_set(v_reuseFailAlloc_3016_, 1, v___x_3002_);
v___x_3004_ = v_reuseFailAlloc_3016_;
goto v_reusejp_3003_;
}
v_reusejp_3003_:
{
lean_object* v___x_3006_; 
if (v_isShared_2926_ == 0)
{
lean_ctor_set(v___x_2925_, 1, v___x_3004_);
v___x_3006_ = v___x_2925_;
goto v_reusejp_3005_;
}
else
{
lean_object* v_reuseFailAlloc_3015_; 
v_reuseFailAlloc_3015_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3015_, 0, v_fst_2923_);
lean_ctor_set(v_reuseFailAlloc_3015_, 1, v___x_3004_);
v___x_3006_ = v_reuseFailAlloc_3015_;
goto v_reusejp_3005_;
}
v_reusejp_3005_:
{
lean_object* v___x_3008_; 
if (v_isShared_2922_ == 0)
{
lean_ctor_set(v___x_2921_, 1, v___x_3006_);
v___x_3008_ = v___x_2921_;
goto v_reusejp_3007_;
}
else
{
lean_object* v_reuseFailAlloc_3014_; 
v_reuseFailAlloc_3014_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3014_, 0, v_fst_2919_);
lean_ctor_set(v_reuseFailAlloc_3014_, 1, v___x_3006_);
v___x_3008_ = v_reuseFailAlloc_3014_;
goto v_reusejp_3007_;
}
v_reusejp_3007_:
{
lean_object* v___x_3010_; 
if (v_isShared_2918_ == 0)
{
lean_ctor_set(v___x_2917_, 1, v___x_3008_);
v___x_3010_ = v___x_2917_;
goto v_reusejp_3009_;
}
else
{
lean_object* v_reuseFailAlloc_3013_; 
v_reuseFailAlloc_3013_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3013_, 0, v_fst_2915_);
lean_ctor_set(v_reuseFailAlloc_3013_, 1, v___x_3008_);
v___x_3010_ = v_reuseFailAlloc_3013_;
goto v_reusejp_3009_;
}
v_reusejp_3009_:
{
lean_object* v___x_3011_; lean_object* v___x_3012_; 
v___x_3011_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3011_, 0, v___x_3010_);
v___x_3012_ = lean_apply_2(v_toPure_2888_, lean_box(0), v___x_3011_);
v___y_2940_ = v___x_3012_;
goto v___jp_2939_;
}
}
}
}
}
}
else
{
lean_object* v___x_3019_; uint8_t v_isShared_3020_; uint8_t v_isSharedCheck_3103_; 
lean_inc(v_stop_2995_);
lean_inc(v_start_2994_);
lean_inc_ref(v_array_2993_);
v_isSharedCheck_3103_ = !lean_is_exclusive(v_fst_2927_);
if (v_isSharedCheck_3103_ == 0)
{
lean_object* v_unused_3104_; lean_object* v_unused_3105_; lean_object* v_unused_3106_; 
v_unused_3104_ = lean_ctor_get(v_fst_2927_, 2);
lean_dec(v_unused_3104_);
v_unused_3105_ = lean_ctor_get(v_fst_2927_, 1);
lean_dec(v_unused_3105_);
v_unused_3106_ = lean_ctor_get(v_fst_2927_, 0);
lean_dec(v_unused_3106_);
v___x_3019_ = v_fst_2927_;
v_isShared_3020_ = v_isSharedCheck_3103_;
goto v_resetjp_3018_;
}
else
{
lean_dec(v_fst_2927_);
v___x_3019_ = lean_box(0);
v_isShared_3020_ = v_isSharedCheck_3103_;
goto v_resetjp_3018_;
}
v_resetjp_3018_:
{
lean_object* v_array_3021_; lean_object* v_start_3022_; lean_object* v_stop_3023_; lean_object* v___x_3024_; lean_object* v___x_3025_; lean_object* v___x_3027_; 
v_array_3021_ = lean_ctor_get(v_fst_2923_, 0);
v_start_3022_ = lean_ctor_get(v_fst_2923_, 1);
v_stop_3023_ = lean_ctor_get(v_fst_2923_, 2);
v___x_3024_ = lean_array_fget(v_array_2993_, v_start_2994_);
v___x_3025_ = lean_nat_add(v_start_2994_, v___x_2968_);
lean_dec(v_start_2994_);
if (v_isShared_3020_ == 0)
{
lean_ctor_set(v___x_3019_, 1, v___x_3025_);
v___x_3027_ = v___x_3019_;
goto v_reusejp_3026_;
}
else
{
lean_object* v_reuseFailAlloc_3102_; 
v_reuseFailAlloc_3102_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_3102_, 0, v_array_2993_);
lean_ctor_set(v_reuseFailAlloc_3102_, 1, v___x_3025_);
lean_ctor_set(v_reuseFailAlloc_3102_, 2, v_stop_2995_);
v___x_3027_ = v_reuseFailAlloc_3102_;
goto v_reusejp_3026_;
}
v_reusejp_3026_:
{
uint8_t v___x_3028_; 
v___x_3028_ = lean_nat_dec_lt(v_start_3022_, v_stop_3023_);
if (v___x_3028_ == 0)
{
lean_object* v___x_3030_; 
lean_dec(v___x_3024_);
lean_dec(v___x_2996_);
lean_dec(v___x_2967_);
lean_dec(v_next_2904_);
lean_dec(v_numDiscrEqs_2903_);
lean_dec_ref(v_inst_2902_);
lean_dec_ref(v_inst_2901_);
lean_dec(v_fst_2900_);
lean_dec(v___f_2899_);
lean_dec(v_onAlt_2898_);
lean_dec_ref(v_toMonadExceptOf_2895_);
lean_dec(v___x_2894_);
lean_dec(v_inst_2893_);
if (v_isShared_2934_ == 0)
{
lean_ctor_set(v___x_2933_, 1, v___x_2971_);
lean_ctor_set(v___x_2933_, 0, v___x_2999_);
v___x_3030_ = v___x_2933_;
goto v_reusejp_3029_;
}
else
{
lean_object* v_reuseFailAlloc_3045_; 
v_reuseFailAlloc_3045_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3045_, 0, v___x_2999_);
lean_ctor_set(v_reuseFailAlloc_3045_, 1, v___x_2971_);
v___x_3030_ = v_reuseFailAlloc_3045_;
goto v_reusejp_3029_;
}
v_reusejp_3029_:
{
lean_object* v___x_3032_; 
if (v_isShared_2930_ == 0)
{
lean_ctor_set(v___x_2929_, 1, v___x_3030_);
lean_ctor_set(v___x_2929_, 0, v___x_3027_);
v___x_3032_ = v___x_2929_;
goto v_reusejp_3031_;
}
else
{
lean_object* v_reuseFailAlloc_3044_; 
v_reuseFailAlloc_3044_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3044_, 0, v___x_3027_);
lean_ctor_set(v_reuseFailAlloc_3044_, 1, v___x_3030_);
v___x_3032_ = v_reuseFailAlloc_3044_;
goto v_reusejp_3031_;
}
v_reusejp_3031_:
{
lean_object* v___x_3034_; 
if (v_isShared_2926_ == 0)
{
lean_ctor_set(v___x_2925_, 1, v___x_3032_);
v___x_3034_ = v___x_2925_;
goto v_reusejp_3033_;
}
else
{
lean_object* v_reuseFailAlloc_3043_; 
v_reuseFailAlloc_3043_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3043_, 0, v_fst_2923_);
lean_ctor_set(v_reuseFailAlloc_3043_, 1, v___x_3032_);
v___x_3034_ = v_reuseFailAlloc_3043_;
goto v_reusejp_3033_;
}
v_reusejp_3033_:
{
lean_object* v___x_3036_; 
if (v_isShared_2922_ == 0)
{
lean_ctor_set(v___x_2921_, 1, v___x_3034_);
v___x_3036_ = v___x_2921_;
goto v_reusejp_3035_;
}
else
{
lean_object* v_reuseFailAlloc_3042_; 
v_reuseFailAlloc_3042_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3042_, 0, v_fst_2919_);
lean_ctor_set(v_reuseFailAlloc_3042_, 1, v___x_3034_);
v___x_3036_ = v_reuseFailAlloc_3042_;
goto v_reusejp_3035_;
}
v_reusejp_3035_:
{
lean_object* v___x_3038_; 
if (v_isShared_2918_ == 0)
{
lean_ctor_set(v___x_2917_, 1, v___x_3036_);
v___x_3038_ = v___x_2917_;
goto v_reusejp_3037_;
}
else
{
lean_object* v_reuseFailAlloc_3041_; 
v_reuseFailAlloc_3041_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3041_, 0, v_fst_2915_);
lean_ctor_set(v_reuseFailAlloc_3041_, 1, v___x_3036_);
v___x_3038_ = v_reuseFailAlloc_3041_;
goto v_reusejp_3037_;
}
v_reusejp_3037_:
{
lean_object* v___x_3039_; lean_object* v___x_3040_; 
v___x_3039_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3039_, 0, v___x_3038_);
v___x_3040_ = lean_apply_2(v_toPure_2888_, lean_box(0), v___x_3039_);
v___y_2940_ = v___x_3040_;
goto v___jp_2939_;
}
}
}
}
}
}
else
{
lean_object* v___x_3047_; uint8_t v_isShared_3048_; uint8_t v_isSharedCheck_3098_; 
lean_inc(v_stop_3023_);
lean_inc(v_start_3022_);
lean_inc_ref(v_array_3021_);
v_isSharedCheck_3098_ = !lean_is_exclusive(v_fst_2923_);
if (v_isSharedCheck_3098_ == 0)
{
lean_object* v_unused_3099_; lean_object* v_unused_3100_; lean_object* v_unused_3101_; 
v_unused_3099_ = lean_ctor_get(v_fst_2923_, 2);
lean_dec(v_unused_3099_);
v_unused_3100_ = lean_ctor_get(v_fst_2923_, 1);
lean_dec(v_unused_3100_);
v_unused_3101_ = lean_ctor_get(v_fst_2923_, 0);
lean_dec(v_unused_3101_);
v___x_3047_ = v_fst_2923_;
v_isShared_3048_ = v_isSharedCheck_3098_;
goto v_resetjp_3046_;
}
else
{
lean_dec(v_fst_2923_);
v___x_3047_ = lean_box(0);
v_isShared_3048_ = v_isSharedCheck_3098_;
goto v_resetjp_3046_;
}
v_resetjp_3046_:
{
lean_object* v_array_3049_; lean_object* v_start_3050_; lean_object* v_stop_3051_; lean_object* v___x_3052_; lean_object* v___x_3053_; lean_object* v___x_3055_; 
v_array_3049_ = lean_ctor_get(v_fst_2919_, 0);
v_start_3050_ = lean_ctor_get(v_fst_2919_, 1);
v_stop_3051_ = lean_ctor_get(v_fst_2919_, 2);
v___x_3052_ = lean_array_fget(v_array_3021_, v_start_3022_);
v___x_3053_ = lean_nat_add(v_start_3022_, v___x_2968_);
lean_dec(v_start_3022_);
if (v_isShared_3048_ == 0)
{
lean_ctor_set(v___x_3047_, 1, v___x_3053_);
v___x_3055_ = v___x_3047_;
goto v_reusejp_3054_;
}
else
{
lean_object* v_reuseFailAlloc_3097_; 
v_reuseFailAlloc_3097_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_3097_, 0, v_array_3021_);
lean_ctor_set(v_reuseFailAlloc_3097_, 1, v___x_3053_);
lean_ctor_set(v_reuseFailAlloc_3097_, 2, v_stop_3023_);
v___x_3055_ = v_reuseFailAlloc_3097_;
goto v_reusejp_3054_;
}
v_reusejp_3054_:
{
uint8_t v___x_3056_; 
v___x_3056_ = lean_nat_dec_lt(v_start_3050_, v_stop_3051_);
if (v___x_3056_ == 0)
{
lean_object* v___x_3058_; 
lean_dec(v___x_3052_);
lean_dec(v___x_3024_);
lean_dec(v___x_2996_);
lean_dec(v___x_2967_);
lean_dec(v_next_2904_);
lean_dec(v_numDiscrEqs_2903_);
lean_dec_ref(v_inst_2902_);
lean_dec_ref(v_inst_2901_);
lean_dec(v_fst_2900_);
lean_dec(v___f_2899_);
lean_dec(v_onAlt_2898_);
lean_dec_ref(v_toMonadExceptOf_2895_);
lean_dec(v___x_2894_);
lean_dec(v_inst_2893_);
if (v_isShared_2934_ == 0)
{
lean_ctor_set(v___x_2933_, 1, v___x_2971_);
lean_ctor_set(v___x_2933_, 0, v___x_2999_);
v___x_3058_ = v___x_2933_;
goto v_reusejp_3057_;
}
else
{
lean_object* v_reuseFailAlloc_3073_; 
v_reuseFailAlloc_3073_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3073_, 0, v___x_2999_);
lean_ctor_set(v_reuseFailAlloc_3073_, 1, v___x_2971_);
v___x_3058_ = v_reuseFailAlloc_3073_;
goto v_reusejp_3057_;
}
v_reusejp_3057_:
{
lean_object* v___x_3060_; 
if (v_isShared_2930_ == 0)
{
lean_ctor_set(v___x_2929_, 1, v___x_3058_);
lean_ctor_set(v___x_2929_, 0, v___x_3027_);
v___x_3060_ = v___x_2929_;
goto v_reusejp_3059_;
}
else
{
lean_object* v_reuseFailAlloc_3072_; 
v_reuseFailAlloc_3072_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3072_, 0, v___x_3027_);
lean_ctor_set(v_reuseFailAlloc_3072_, 1, v___x_3058_);
v___x_3060_ = v_reuseFailAlloc_3072_;
goto v_reusejp_3059_;
}
v_reusejp_3059_:
{
lean_object* v___x_3062_; 
if (v_isShared_2926_ == 0)
{
lean_ctor_set(v___x_2925_, 1, v___x_3060_);
lean_ctor_set(v___x_2925_, 0, v___x_3055_);
v___x_3062_ = v___x_2925_;
goto v_reusejp_3061_;
}
else
{
lean_object* v_reuseFailAlloc_3071_; 
v_reuseFailAlloc_3071_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3071_, 0, v___x_3055_);
lean_ctor_set(v_reuseFailAlloc_3071_, 1, v___x_3060_);
v___x_3062_ = v_reuseFailAlloc_3071_;
goto v_reusejp_3061_;
}
v_reusejp_3061_:
{
lean_object* v___x_3064_; 
if (v_isShared_2922_ == 0)
{
lean_ctor_set(v___x_2921_, 1, v___x_3062_);
v___x_3064_ = v___x_2921_;
goto v_reusejp_3063_;
}
else
{
lean_object* v_reuseFailAlloc_3070_; 
v_reuseFailAlloc_3070_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3070_, 0, v_fst_2919_);
lean_ctor_set(v_reuseFailAlloc_3070_, 1, v___x_3062_);
v___x_3064_ = v_reuseFailAlloc_3070_;
goto v_reusejp_3063_;
}
v_reusejp_3063_:
{
lean_object* v___x_3066_; 
if (v_isShared_2918_ == 0)
{
lean_ctor_set(v___x_2917_, 1, v___x_3064_);
v___x_3066_ = v___x_2917_;
goto v_reusejp_3065_;
}
else
{
lean_object* v_reuseFailAlloc_3069_; 
v_reuseFailAlloc_3069_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3069_, 0, v_fst_2915_);
lean_ctor_set(v_reuseFailAlloc_3069_, 1, v___x_3064_);
v___x_3066_ = v_reuseFailAlloc_3069_;
goto v_reusejp_3065_;
}
v_reusejp_3065_:
{
lean_object* v___x_3067_; lean_object* v___x_3068_; 
v___x_3067_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3067_, 0, v___x_3066_);
v___x_3068_ = lean_apply_2(v_toPure_2888_, lean_box(0), v___x_3067_);
v___y_2940_ = v___x_3068_;
goto v___jp_2939_;
}
}
}
}
}
}
else
{
lean_object* v___x_3075_; uint8_t v_isShared_3076_; uint8_t v_isSharedCheck_3093_; 
lean_inc(v_stop_3051_);
lean_inc(v_start_3050_);
lean_inc_ref(v_array_3049_);
lean_del_object(v___x_2933_);
lean_del_object(v___x_2929_);
lean_del_object(v___x_2925_);
lean_del_object(v___x_2921_);
lean_del_object(v___x_2917_);
v_isSharedCheck_3093_ = !lean_is_exclusive(v_fst_2919_);
if (v_isSharedCheck_3093_ == 0)
{
lean_object* v_unused_3094_; lean_object* v_unused_3095_; lean_object* v_unused_3096_; 
v_unused_3094_ = lean_ctor_get(v_fst_2919_, 2);
lean_dec(v_unused_3094_);
v_unused_3095_ = lean_ctor_get(v_fst_2919_, 1);
lean_dec(v_unused_3095_);
v_unused_3096_ = lean_ctor_get(v_fst_2919_, 0);
lean_dec(v_unused_3096_);
v___x_3075_ = v_fst_2919_;
v_isShared_3076_ = v_isSharedCheck_3093_;
goto v_resetjp_3074_;
}
else
{
lean_dec(v_fst_2919_);
v___x_3075_ = lean_box(0);
v_isShared_3076_ = v_isSharedCheck_3093_;
goto v_resetjp_3074_;
}
v_resetjp_3074_:
{
lean_object* v_numOverlaps_3077_; uint8_t v___x_3078_; 
v_numOverlaps_3077_ = lean_ctor_get(v___x_3052_, 1);
v___x_3078_ = lean_nat_dec_eq(v_numOverlaps_3077_, v___x_2891_);
if (v___x_3078_ == 0)
{
lean_object* v___x_3079_; lean_object* v___x_3080_; 
lean_del_object(v___x_3075_);
lean_dec_ref(v___x_3055_);
lean_dec(v___x_3052_);
lean_dec(v_stop_3051_);
lean_dec(v_start_3050_);
lean_dec_ref(v_array_3049_);
lean_dec_ref(v___x_3027_);
lean_dec(v___x_3024_);
lean_dec_ref(v___x_2999_);
lean_dec(v___x_2996_);
lean_dec_ref(v___x_2971_);
lean_dec(v___x_2967_);
lean_dec(v_fst_2915_);
lean_dec(v_next_2904_);
lean_dec(v_numDiscrEqs_2903_);
lean_dec_ref(v_inst_2902_);
lean_dec_ref(v_inst_2901_);
lean_dec(v_fst_2900_);
lean_dec(v___f_2899_);
lean_dec(v_onAlt_2898_);
lean_dec_ref(v_toMonadExceptOf_2895_);
lean_dec(v___x_2894_);
lean_dec(v_inst_2893_);
lean_dec(v_toPure_2888_);
v___x_3079_ = lean_obj_once(&l_Lean_Meta_MatcherApp_transform___redArg___lam__46___closed__1, &l_Lean_Meta_MatcherApp_transform___redArg___lam__46___closed__1_once, _init_l_Lean_Meta_MatcherApp_transform___redArg___lam__46___closed__1);
v___x_3080_ = l_panic___redArg(v___x_2892_, v___x_3079_);
v___y_2940_ = v___x_3080_;
goto v___jp_2939_;
}
else
{
lean_object* v___f_3081_; lean_object* v___x_3082_; lean_object* v___x_3083_; lean_object* v___x_3084_; lean_object* v___f_3085_; lean_object* v___x_3086_; lean_object* v___x_3088_; 
lean_inc(v_inst_2893_);
lean_inc_n(v_toPure_2888_, 2);
lean_inc(v___x_3024_);
v___f_3081_ = lean_alloc_closure((void*)(l_Lean_Meta_MatcherApp_transform___redArg___lam__34___boxed), 4, 3);
lean_closure_set(v___f_3081_, 0, v___x_3024_);
lean_closure_set(v___f_3081_, 1, v_toPure_2888_);
lean_closure_set(v___f_3081_, 2, v_inst_2893_);
v___x_3082_ = lean_array_fget_borrowed(v_array_3049_, v_start_3050_);
v___x_3083_ = lean_box(v___x_2896_);
v___x_3084_ = lean_box(v_useSplitter_2897_);
lean_inc_ref(v_inst_2902_);
lean_inc_ref(v_inst_2901_);
lean_inc(v___x_3082_);
lean_inc(v_toBind_2889_);
v___f_3085_ = lean_alloc_closure((void*)(l_Lean_Meta_MatcherApp_transform___redArg___lam__43___boxed), 21, 19);
lean_closure_set(v___f_3085_, 0, v___x_3024_);
lean_closure_set(v___f_3085_, 1, v___x_2894_);
lean_closure_set(v___f_3085_, 2, v_toMonadExceptOf_2895_);
lean_closure_set(v___f_3085_, 3, v___x_3083_);
lean_closure_set(v___f_3085_, 4, v___x_3084_);
lean_closure_set(v___f_3085_, 5, v_inst_2893_);
lean_closure_set(v___f_3085_, 6, v_onAlt_2898_);
lean_closure_set(v___f_3085_, 7, v_next_2904_);
lean_closure_set(v___f_3085_, 8, v_toBind_2889_);
lean_closure_set(v___f_3085_, 9, v___x_3082_);
lean_closure_set(v___f_3085_, 10, v___f_2899_);
lean_closure_set(v___f_3085_, 11, v_fst_2900_);
lean_closure_set(v___f_3085_, 12, v_inst_2901_);
lean_closure_set(v___f_3085_, 13, v_inst_2902_);
lean_closure_set(v___f_3085_, 14, v_numDiscrEqs_2903_);
lean_closure_set(v___f_3085_, 15, v___f_3081_);
lean_closure_set(v___f_3085_, 16, v_toPure_2888_);
lean_closure_set(v___f_3085_, 17, v___x_2968_);
lean_closure_set(v___f_3085_, 18, v___x_2967_);
v___x_3086_ = lean_nat_add(v_start_3050_, v___x_2968_);
lean_dec(v_start_3050_);
if (v_isShared_3076_ == 0)
{
lean_ctor_set(v___x_3075_, 1, v___x_3086_);
v___x_3088_ = v___x_3075_;
goto v_reusejp_3087_;
}
else
{
lean_object* v_reuseFailAlloc_3092_; 
v_reuseFailAlloc_3092_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_3092_, 0, v_array_3049_);
lean_ctor_set(v_reuseFailAlloc_3092_, 1, v___x_3086_);
lean_ctor_set(v_reuseFailAlloc_3092_, 2, v_stop_3051_);
v___x_3088_ = v_reuseFailAlloc_3092_;
goto v_reusejp_3087_;
}
v_reusejp_3087_:
{
lean_object* v___f_3089_; lean_object* v___x_3090_; lean_object* v___x_3091_; 
v___f_3089_ = lean_alloc_closure((void*)(l_Lean_Meta_MatcherApp_transform___redArg___lam__45), 8, 7);
lean_closure_set(v___f_3089_, 0, v_fst_2915_);
lean_closure_set(v___f_3089_, 1, v___x_2999_);
lean_closure_set(v___f_3089_, 2, v___x_2971_);
lean_closure_set(v___f_3089_, 3, v___x_3027_);
lean_closure_set(v___f_3089_, 4, v___x_3055_);
lean_closure_set(v___f_3089_, 5, v___x_3088_);
lean_closure_set(v___f_3089_, 6, v_toPure_2888_);
v___x_3090_ = l___private_Lean_Meta_Match_MatcherApp_Transform_0__Lean_Meta_MatcherApp_forallAltTelescope_x27___redArg(v_inst_2902_, v_inst_2901_, v___x_2996_, v___x_3052_, v___f_3085_);
lean_inc(v_toBind_2889_);
v___x_3091_ = lean_apply_4(v_toBind_2889_, lean_box(0), lean_box(0), v___x_3090_, v___f_3089_);
v___y_2940_ = v___x_3091_;
goto v___jp_2939_;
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
v___jp_2939_:
{
lean_object* v___x_2941_; lean_object* v___x_2942_; 
lean_inc(v_toBind_2889_);
v___x_2941_ = lean_apply_4(v_toBind_2889_, lean_box(0), lean_box(0), v___y_2940_, v___f_2890_);
v___x_2942_ = lean_apply_4(v_toBind_2889_, lean_box(0), lean_box(0), v___x_2941_, v___f_2938_);
return v___x_2942_;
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
lean_object* v___x_3127_ = _args[0];
lean_object* v_toPure_3128_ = _args[1];
lean_object* v_toBind_3129_ = _args[2];
lean_object* v___f_3130_ = _args[3];
lean_object* v___x_3131_ = _args[4];
lean_object* v___x_3132_ = _args[5];
lean_object* v_inst_3133_ = _args[6];
lean_object* v___x_3134_ = _args[7];
lean_object* v_toMonadExceptOf_3135_ = _args[8];
lean_object* v___x_3136_ = _args[9];
lean_object* v_useSplitter_3137_ = _args[10];
lean_object* v_onAlt_3138_ = _args[11];
lean_object* v___f_3139_ = _args[12];
lean_object* v_fst_3140_ = _args[13];
lean_object* v_inst_3141_ = _args[14];
lean_object* v_inst_3142_ = _args[15];
lean_object* v_numDiscrEqs_3143_ = _args[16];
lean_object* v_next_3144_ = _args[17];
lean_object* v_acc_3145_ = _args[18];
lean_object* v_h_3146_ = _args[19];
lean_object* v_G_3147_ = _args[20];
_start:
{
uint8_t v___x_13949__boxed_3148_; uint8_t v_useSplitter_boxed_3149_; lean_object* v_res_3150_; 
v___x_13949__boxed_3148_ = lean_unbox(v___x_3136_);
v_useSplitter_boxed_3149_ = lean_unbox(v_useSplitter_3137_);
v_res_3150_ = l_Lean_Meta_MatcherApp_transform___redArg___lam__46(v___x_3127_, v_toPure_3128_, v_toBind_3129_, v___f_3130_, v___x_3131_, v___x_3132_, v_inst_3133_, v___x_3134_, v_toMonadExceptOf_3135_, v___x_13949__boxed_3148_, v_useSplitter_boxed_3149_, v_onAlt_3138_, v___f_3139_, v_fst_3140_, v_inst_3141_, v_inst_3142_, v_numDiscrEqs_3143_, v_next_3144_, v_acc_3145_, v_h_3146_, v_G_3147_);
lean_dec(v___x_3132_);
lean_dec(v___x_3131_);
lean_dec(v___x_3127_);
return v_res_3150_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_MatcherApp_transform___redArg___lam__47(lean_object* v_fst_3151_, lean_object* v_numParams_3152_, lean_object* v_numDiscrs_3153_, lean_object* v_altInfos_3154_, lean_object* v_uElimPos_x3f_3155_, lean_object* v_snd_3156_, lean_object* v_overlaps_3157_, lean_object* v_splitterName_3158_, lean_object* v_matcherLevels_3159_, lean_object* v_params_x27_3160_, lean_object* v_fst_3161_, lean_object* v_discrs_x27_3162_, lean_object* v_fst_3163_, lean_object* v_toPure_3164_, lean_object* v_____do__lift_3165_){
_start:
{
lean_object* v_remaining_x27_3166_; lean_object* v___x_3167_; lean_object* v___x_3168_; lean_object* v___x_3169_; 
v_remaining_x27_3166_ = l_Array_append___redArg(v_fst_3151_, v_____do__lift_3165_);
v___x_3167_ = lean_alloc_ctor(0, 6, 0);
lean_ctor_set(v___x_3167_, 0, v_numParams_3152_);
lean_ctor_set(v___x_3167_, 1, v_numDiscrs_3153_);
lean_ctor_set(v___x_3167_, 2, v_altInfos_3154_);
lean_ctor_set(v___x_3167_, 3, v_uElimPos_x3f_3155_);
lean_ctor_set(v___x_3167_, 4, v_snd_3156_);
lean_ctor_set(v___x_3167_, 5, v_overlaps_3157_);
v___x_3168_ = lean_alloc_ctor(0, 8, 0);
lean_ctor_set(v___x_3168_, 0, v___x_3167_);
lean_ctor_set(v___x_3168_, 1, v_splitterName_3158_);
lean_ctor_set(v___x_3168_, 2, v_matcherLevels_3159_);
lean_ctor_set(v___x_3168_, 3, v_params_x27_3160_);
lean_ctor_set(v___x_3168_, 4, v_fst_3161_);
lean_ctor_set(v___x_3168_, 5, v_discrs_x27_3162_);
lean_ctor_set(v___x_3168_, 6, v_fst_3163_);
lean_ctor_set(v___x_3168_, 7, v_remaining_x27_3166_);
v___x_3169_ = lean_apply_2(v_toPure_3164_, lean_box(0), v___x_3168_);
return v___x_3169_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_MatcherApp_transform___redArg___lam__47___boxed(lean_object* v_fst_3170_, lean_object* v_numParams_3171_, lean_object* v_numDiscrs_3172_, lean_object* v_altInfos_3173_, lean_object* v_uElimPos_x3f_3174_, lean_object* v_snd_3175_, lean_object* v_overlaps_3176_, lean_object* v_splitterName_3177_, lean_object* v_matcherLevels_3178_, lean_object* v_params_x27_3179_, lean_object* v_fst_3180_, lean_object* v_discrs_x27_3181_, lean_object* v_fst_3182_, lean_object* v_toPure_3183_, lean_object* v_____do__lift_3184_){
_start:
{
lean_object* v_res_3185_; 
v_res_3185_ = l_Lean_Meta_MatcherApp_transform___redArg___lam__47(v_fst_3170_, v_numParams_3171_, v_numDiscrs_3172_, v_altInfos_3173_, v_uElimPos_x3f_3174_, v_snd_3175_, v_overlaps_3176_, v_splitterName_3177_, v_matcherLevels_3178_, v_params_x27_3179_, v_fst_3180_, v_discrs_x27_3181_, v_fst_3182_, v_toPure_3183_, v_____do__lift_3184_);
lean_dec_ref(v_____do__lift_3184_);
return v_res_3185_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_MatcherApp_transform___redArg___lam__48(lean_object* v_fst_3186_, lean_object* v_numParams_3187_, lean_object* v_numDiscrs_3188_, lean_object* v_altInfos_3189_, lean_object* v_uElimPos_x3f_3190_, lean_object* v_snd_3191_, lean_object* v_overlaps_3192_, lean_object* v_splitterName_3193_, lean_object* v_matcherLevels_3194_, lean_object* v_params_x27_3195_, lean_object* v_fst_3196_, lean_object* v_discrs_x27_3197_, lean_object* v_toPure_3198_, lean_object* v_onRemaining_3199_, lean_object* v_remaining_3200_, lean_object* v_toBind_3201_, lean_object* v_____s_3202_){
_start:
{
lean_object* v_fst_3203_; lean_object* v___f_3204_; lean_object* v___x_3205_; lean_object* v___x_3206_; 
v_fst_3203_ = lean_ctor_get(v_____s_3202_, 0);
lean_inc(v_fst_3203_);
lean_dec_ref(v_____s_3202_);
v___f_3204_ = lean_alloc_closure((void*)(l_Lean_Meta_MatcherApp_transform___redArg___lam__47___boxed), 15, 14);
lean_closure_set(v___f_3204_, 0, v_fst_3186_);
lean_closure_set(v___f_3204_, 1, v_numParams_3187_);
lean_closure_set(v___f_3204_, 2, v_numDiscrs_3188_);
lean_closure_set(v___f_3204_, 3, v_altInfos_3189_);
lean_closure_set(v___f_3204_, 4, v_uElimPos_x3f_3190_);
lean_closure_set(v___f_3204_, 5, v_snd_3191_);
lean_closure_set(v___f_3204_, 6, v_overlaps_3192_);
lean_closure_set(v___f_3204_, 7, v_splitterName_3193_);
lean_closure_set(v___f_3204_, 8, v_matcherLevels_3194_);
lean_closure_set(v___f_3204_, 9, v_params_x27_3195_);
lean_closure_set(v___f_3204_, 10, v_fst_3196_);
lean_closure_set(v___f_3204_, 11, v_discrs_x27_3197_);
lean_closure_set(v___f_3204_, 12, v_fst_3203_);
lean_closure_set(v___f_3204_, 13, v_toPure_3198_);
v___x_3205_ = lean_apply_1(v_onRemaining_3199_, v_remaining_3200_);
v___x_3206_ = lean_apply_4(v_toBind_3201_, lean_box(0), lean_box(0), v___x_3205_, v___f_3204_);
return v___x_3206_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_MatcherApp_transform___redArg___lam__48___boxed(lean_object** _args){
lean_object* v_fst_3207_ = _args[0];
lean_object* v_numParams_3208_ = _args[1];
lean_object* v_numDiscrs_3209_ = _args[2];
lean_object* v_altInfos_3210_ = _args[3];
lean_object* v_uElimPos_x3f_3211_ = _args[4];
lean_object* v_snd_3212_ = _args[5];
lean_object* v_overlaps_3213_ = _args[6];
lean_object* v_splitterName_3214_ = _args[7];
lean_object* v_matcherLevels_3215_ = _args[8];
lean_object* v_params_x27_3216_ = _args[9];
lean_object* v_fst_3217_ = _args[10];
lean_object* v_discrs_x27_3218_ = _args[11];
lean_object* v_toPure_3219_ = _args[12];
lean_object* v_onRemaining_3220_ = _args[13];
lean_object* v_remaining_3221_ = _args[14];
lean_object* v_toBind_3222_ = _args[15];
lean_object* v_____s_3223_ = _args[16];
_start:
{
lean_object* v_res_3224_; 
v_res_3224_ = l_Lean_Meta_MatcherApp_transform___redArg___lam__48(v_fst_3207_, v_numParams_3208_, v_numDiscrs_3209_, v_altInfos_3210_, v_uElimPos_x3f_3211_, v_snd_3212_, v_overlaps_3213_, v_splitterName_3214_, v_matcherLevels_3215_, v_params_x27_3216_, v_fst_3217_, v_discrs_x27_3218_, v_toPure_3219_, v_onRemaining_3220_, v_remaining_3221_, v_toBind_3222_, v_____s_3223_);
return v_res_3224_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_MatcherApp_transform___redArg___lam__49(lean_object* v_splitterMatchInfo_3225_, lean_object* v_fst_3226_, lean_object* v_numParams_3227_, lean_object* v_numDiscrs_3228_, lean_object* v_altInfos_3229_, lean_object* v_uElimPos_x3f_3230_, lean_object* v_snd_3231_, lean_object* v_overlaps_3232_, lean_object* v_splitterName_3233_, lean_object* v_matcherLevels_3234_, lean_object* v_params_x27_3235_, lean_object* v_fst_3236_, lean_object* v_discrs_x27_3237_, lean_object* v_toPure_3238_, lean_object* v_onRemaining_3239_, lean_object* v_remaining_3240_, lean_object* v_toBind_3241_, lean_object* v_origAltTypes_3242_, lean_object* v_alts_3243_, lean_object* v___x_3244_, lean_object* v___x_3245_, lean_object* v_remaining_x27_3246_, lean_object* v___f_3247_, lean_object* v_altTypes_3248_){
_start:
{
lean_object* v_altInfos_3249_; lean_object* v___f_3250_; lean_object* v___x_3251_; lean_object* v___x_3252_; lean_object* v___x_3253_; lean_object* v___x_3254_; lean_object* v___x_3255_; lean_object* v___x_3256_; lean_object* v___x_3257_; lean_object* v___x_3258_; lean_object* v___x_3259_; lean_object* v___x_3260_; lean_object* v___x_3261_; lean_object* v___x_3262_; lean_object* v___x_3263_; lean_object* v___x_3264_; lean_object* v___x_3265_; lean_object* v___x_3266_; 
v_altInfos_3249_ = lean_ctor_get(v_splitterMatchInfo_3225_, 2);
lean_inc_ref(v_altInfos_3249_);
lean_dec_ref(v_splitterMatchInfo_3225_);
lean_inc(v_toBind_3241_);
lean_inc_ref(v_altInfos_3229_);
v___f_3250_ = lean_alloc_closure((void*)(l_Lean_Meta_MatcherApp_transform___redArg___lam__48___boxed), 17, 16);
lean_closure_set(v___f_3250_, 0, v_fst_3226_);
lean_closure_set(v___f_3250_, 1, v_numParams_3227_);
lean_closure_set(v___f_3250_, 2, v_numDiscrs_3228_);
lean_closure_set(v___f_3250_, 3, v_altInfos_3229_);
lean_closure_set(v___f_3250_, 4, v_uElimPos_x3f_3230_);
lean_closure_set(v___f_3250_, 5, v_snd_3231_);
lean_closure_set(v___f_3250_, 6, v_overlaps_3232_);
lean_closure_set(v___f_3250_, 7, v_splitterName_3233_);
lean_closure_set(v___f_3250_, 8, v_matcherLevels_3234_);
lean_closure_set(v___f_3250_, 9, v_params_x27_3235_);
lean_closure_set(v___f_3250_, 10, v_fst_3236_);
lean_closure_set(v___f_3250_, 11, v_discrs_x27_3237_);
lean_closure_set(v___f_3250_, 12, v_toPure_3238_);
lean_closure_set(v___f_3250_, 13, v_onRemaining_3239_);
lean_closure_set(v___f_3250_, 14, v_remaining_3240_);
lean_closure_set(v___f_3250_, 15, v_toBind_3241_);
v___x_3251_ = lean_array_get_size(v_altInfos_3229_);
v___x_3252_ = lean_array_get_size(v_altInfos_3249_);
v___x_3253_ = lean_array_get_size(v_origAltTypes_3242_);
v___x_3254_ = lean_array_get_size(v_altTypes_3248_);
lean_inc_n(v___x_3244_, 5);
v___x_3255_ = l_Array_toSubarray___redArg(v_alts_3243_, v___x_3244_, v___x_3245_);
v___x_3256_ = l_Array_toSubarray___redArg(v_altInfos_3229_, v___x_3244_, v___x_3251_);
v___x_3257_ = l_Array_toSubarray___redArg(v_altInfos_3249_, v___x_3244_, v___x_3252_);
v___x_3258_ = l_Array_toSubarray___redArg(v_origAltTypes_3242_, v___x_3244_, v___x_3253_);
v___x_3259_ = l_Array_toSubarray___redArg(v_altTypes_3248_, v___x_3244_, v___x_3254_);
v___x_3260_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3260_, 0, v___x_3258_);
lean_ctor_set(v___x_3260_, 1, v___x_3259_);
v___x_3261_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3261_, 0, v___x_3257_);
lean_ctor_set(v___x_3261_, 1, v___x_3260_);
v___x_3262_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3262_, 0, v___x_3256_);
lean_ctor_set(v___x_3262_, 1, v___x_3261_);
v___x_3263_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3263_, 0, v___x_3255_);
lean_ctor_set(v___x_3263_, 1, v___x_3262_);
v___x_3264_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3264_, 0, v_remaining_x27_3246_);
lean_ctor_set(v___x_3264_, 1, v___x_3263_);
v___x_3265_ = l_WellFounded_opaqueFix_u2083___redArg(v___f_3247_, v___x_3244_, v___x_3264_, lean_box(0));
v___x_3266_ = lean_apply_4(v_toBind_3241_, lean_box(0), lean_box(0), v___x_3265_, v___f_3250_);
return v___x_3266_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_MatcherApp_transform___redArg___lam__49___boxed(lean_object** _args){
lean_object* v_splitterMatchInfo_3267_ = _args[0];
lean_object* v_fst_3268_ = _args[1];
lean_object* v_numParams_3269_ = _args[2];
lean_object* v_numDiscrs_3270_ = _args[3];
lean_object* v_altInfos_3271_ = _args[4];
lean_object* v_uElimPos_x3f_3272_ = _args[5];
lean_object* v_snd_3273_ = _args[6];
lean_object* v_overlaps_3274_ = _args[7];
lean_object* v_splitterName_3275_ = _args[8];
lean_object* v_matcherLevels_3276_ = _args[9];
lean_object* v_params_x27_3277_ = _args[10];
lean_object* v_fst_3278_ = _args[11];
lean_object* v_discrs_x27_3279_ = _args[12];
lean_object* v_toPure_3280_ = _args[13];
lean_object* v_onRemaining_3281_ = _args[14];
lean_object* v_remaining_3282_ = _args[15];
lean_object* v_toBind_3283_ = _args[16];
lean_object* v_origAltTypes_3284_ = _args[17];
lean_object* v_alts_3285_ = _args[18];
lean_object* v___x_3286_ = _args[19];
lean_object* v___x_3287_ = _args[20];
lean_object* v_remaining_x27_3288_ = _args[21];
lean_object* v___f_3289_ = _args[22];
lean_object* v_altTypes_3290_ = _args[23];
_start:
{
lean_object* v_res_3291_; 
v_res_3291_ = l_Lean_Meta_MatcherApp_transform___redArg___lam__49(v_splitterMatchInfo_3267_, v_fst_3268_, v_numParams_3269_, v_numDiscrs_3270_, v_altInfos_3271_, v_uElimPos_x3f_3272_, v_snd_3273_, v_overlaps_3274_, v_splitterName_3275_, v_matcherLevels_3276_, v_params_x27_3277_, v_fst_3278_, v_discrs_x27_3279_, v_toPure_3280_, v_onRemaining_3281_, v_remaining_3282_, v_toBind_3283_, v_origAltTypes_3284_, v_alts_3285_, v___x_3286_, v___x_3287_, v_remaining_x27_3288_, v___f_3289_, v_altTypes_3290_);
return v_res_3291_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_MatcherApp_transform___redArg___lam__50(lean_object* v___x_3292_, lean_object* v_aux2_3293_, lean_object* v_inst_3294_, lean_object* v_toBind_3295_, lean_object* v___f_3296_, lean_object* v_____r_3297_){
_start:
{
lean_object* v___x_3298_; lean_object* v___x_3299_; lean_object* v___x_3300_; 
v___x_3298_ = lean_alloc_closure((void*)(l_Lean_Meta_inferArgumentTypesN___boxed), 7, 2);
lean_closure_set(v___x_3298_, 0, v___x_3292_);
lean_closure_set(v___x_3298_, 1, v_aux2_3293_);
v___x_3299_ = lean_apply_2(v_inst_3294_, lean_box(0), v___x_3298_);
v___x_3300_ = lean_apply_4(v_toBind_3295_, lean_box(0), lean_box(0), v___x_3299_, v___f_3296_);
return v___x_3300_;
}
}
static lean_object* _init_l_Lean_Meta_MatcherApp_transform___redArg___lam__53___closed__1(void){
_start:
{
lean_object* v___x_3302_; lean_object* v___x_3303_; 
v___x_3302_ = ((lean_object*)(l_Lean_Meta_MatcherApp_transform___redArg___lam__53___closed__0));
v___x_3303_ = l_Lean_stringToMessageData(v___x_3302_);
return v___x_3303_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_MatcherApp_transform___redArg___lam__53(lean_object* v___x_3304_, lean_object* v_params_x27_3305_, lean_object* v_fst_3306_, lean_object* v_discrs_x27_3307_, lean_object* v_fst_3308_, lean_object* v_numParams_3309_, lean_object* v_numDiscrs_3310_, lean_object* v_altInfos_3311_, lean_object* v_uElimPos_x3f_3312_, lean_object* v_snd_3313_, lean_object* v_overlaps_3314_, lean_object* v_matcherLevels_3315_, lean_object* v_toPure_3316_, lean_object* v_onRemaining_3317_, lean_object* v_remaining_3318_, lean_object* v_toBind_3319_, lean_object* v_origAltTypes_3320_, lean_object* v_alts_3321_, lean_object* v___x_3322_, lean_object* v___x_3323_, lean_object* v_remaining_x27_3324_, lean_object* v___f_3325_, lean_object* v_inst_3326_, lean_object* v___x_3327_, uint8_t v___x_3328_, lean_object* v_liftWith_3329_, lean_object* v_restoreM_3330_, lean_object* v_matchEqns_3331_){
_start:
{
lean_object* v_splitterName_3332_; lean_object* v_splitterMatchInfo_3333_; lean_object* v___x_3334_; lean_object* v_aux2_3335_; lean_object* v_aux2_3336_; lean_object* v_aux2_3337_; lean_object* v___x_3338_; lean_object* v___f_3339_; lean_object* v___f_3340_; lean_object* v___x_3341_; lean_object* v___x_3342_; lean_object* v___x_3343_; lean_object* v___f_3344_; lean_object* v___x_3345_; lean_object* v___x_3346_; lean_object* v___x_3347_; lean_object* v___f_3348_; lean_object* v___x_3349_; lean_object* v___x_3350_; lean_object* v___x_3351_; lean_object* v___x_3352_; 
v_splitterName_3332_ = lean_ctor_get(v_matchEqns_3331_, 1);
lean_inc_n(v_splitterName_3332_, 2);
v_splitterMatchInfo_3333_ = lean_ctor_get(v_matchEqns_3331_, 2);
lean_inc_ref(v_splitterMatchInfo_3333_);
lean_dec_ref(v_matchEqns_3331_);
v___x_3334_ = l_Lean_mkConst(v_splitterName_3332_, v___x_3304_);
v_aux2_3335_ = l_Lean_mkAppN(v___x_3334_, v_params_x27_3305_);
lean_inc_ref(v_fst_3306_);
v_aux2_3336_ = l_Lean_Expr_app___override(v_aux2_3335_, v_fst_3306_);
v_aux2_3337_ = l_Lean_mkAppN(v_aux2_3336_, v_discrs_x27_3307_);
lean_inc_ref_n(v_aux2_3337_, 2);
v___x_3338_ = l_Lean_indentExpr(v_aux2_3337_);
lean_inc(v___x_3323_);
lean_inc_n(v_toBind_3319_, 3);
v___f_3339_ = lean_alloc_closure((void*)(l_Lean_Meta_MatcherApp_transform___redArg___lam__49___boxed), 24, 23);
lean_closure_set(v___f_3339_, 0, v_splitterMatchInfo_3333_);
lean_closure_set(v___f_3339_, 1, v_fst_3308_);
lean_closure_set(v___f_3339_, 2, v_numParams_3309_);
lean_closure_set(v___f_3339_, 3, v_numDiscrs_3310_);
lean_closure_set(v___f_3339_, 4, v_altInfos_3311_);
lean_closure_set(v___f_3339_, 5, v_uElimPos_x3f_3312_);
lean_closure_set(v___f_3339_, 6, v_snd_3313_);
lean_closure_set(v___f_3339_, 7, v_overlaps_3314_);
lean_closure_set(v___f_3339_, 8, v_splitterName_3332_);
lean_closure_set(v___f_3339_, 9, v_matcherLevels_3315_);
lean_closure_set(v___f_3339_, 10, v_params_x27_3305_);
lean_closure_set(v___f_3339_, 11, v_fst_3306_);
lean_closure_set(v___f_3339_, 12, v_discrs_x27_3307_);
lean_closure_set(v___f_3339_, 13, v_toPure_3316_);
lean_closure_set(v___f_3339_, 14, v_onRemaining_3317_);
lean_closure_set(v___f_3339_, 15, v_remaining_3318_);
lean_closure_set(v___f_3339_, 16, v_toBind_3319_);
lean_closure_set(v___f_3339_, 17, v_origAltTypes_3320_);
lean_closure_set(v___f_3339_, 18, v_alts_3321_);
lean_closure_set(v___f_3339_, 19, v___x_3322_);
lean_closure_set(v___f_3339_, 20, v___x_3323_);
lean_closure_set(v___f_3339_, 21, v_remaining_x27_3324_);
lean_closure_set(v___f_3339_, 22, v___f_3325_);
lean_inc(v_inst_3326_);
v___f_3340_ = lean_alloc_closure((void*)(l_Lean_Meta_MatcherApp_transform___redArg___lam__50), 6, 5);
lean_closure_set(v___f_3340_, 0, v___x_3323_);
lean_closure_set(v___f_3340_, 1, v_aux2_3337_);
lean_closure_set(v___f_3340_, 2, v_inst_3326_);
lean_closure_set(v___f_3340_, 3, v_toBind_3319_);
lean_closure_set(v___f_3340_, 4, v___f_3339_);
v___x_3341_ = lean_obj_once(&l_Lean_Meta_MatcherApp_transform___redArg___lam__53___closed__1, &l_Lean_Meta_MatcherApp_transform___redArg___lam__53___closed__1_once, _init_l_Lean_Meta_MatcherApp_transform___redArg___lam__53___closed__1);
v___x_3342_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_3342_, 0, v___x_3341_);
lean_ctor_set(v___x_3342_, 1, v___x_3338_);
v___x_3343_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_3343_, 0, v___x_3342_);
lean_ctor_set(v___x_3343_, 1, v___x_3327_);
v___f_3344_ = lean_alloc_closure((void*)(l_Lean_Meta_MatcherApp_transform___redArg___lam__32), 2, 1);
lean_closure_set(v___f_3344_, 0, v___x_3343_);
v___x_3345_ = lean_box(v___x_3328_);
v___x_3346_ = lean_alloc_closure((void*)(l_Lean_Meta_check___boxed), 7, 2);
lean_closure_set(v___x_3346_, 0, v_aux2_3337_);
lean_closure_set(v___x_3346_, 1, v___x_3345_);
v___x_3347_ = lean_apply_2(v_inst_3326_, lean_box(0), v___x_3346_);
v___f_3348_ = lean_alloc_closure((void*)(l_Lean_Meta_MatcherApp_transform___redArg___lam__33___boxed), 8, 2);
lean_closure_set(v___f_3348_, 0, v___x_3347_);
lean_closure_set(v___f_3348_, 1, v___f_3344_);
v___x_3349_ = lean_apply_2(v_liftWith_3329_, lean_box(0), v___f_3348_);
v___x_3350_ = lean_apply_1(v_restoreM_3330_, lean_box(0));
v___x_3351_ = lean_apply_4(v_toBind_3319_, lean_box(0), lean_box(0), v___x_3349_, v___x_3350_);
v___x_3352_ = lean_apply_4(v_toBind_3319_, lean_box(0), lean_box(0), v___x_3351_, v___f_3340_);
return v___x_3352_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_MatcherApp_transform___redArg___lam__53___boxed(lean_object** _args){
lean_object* v___x_3353_ = _args[0];
lean_object* v_params_x27_3354_ = _args[1];
lean_object* v_fst_3355_ = _args[2];
lean_object* v_discrs_x27_3356_ = _args[3];
lean_object* v_fst_3357_ = _args[4];
lean_object* v_numParams_3358_ = _args[5];
lean_object* v_numDiscrs_3359_ = _args[6];
lean_object* v_altInfos_3360_ = _args[7];
lean_object* v_uElimPos_x3f_3361_ = _args[8];
lean_object* v_snd_3362_ = _args[9];
lean_object* v_overlaps_3363_ = _args[10];
lean_object* v_matcherLevels_3364_ = _args[11];
lean_object* v_toPure_3365_ = _args[12];
lean_object* v_onRemaining_3366_ = _args[13];
lean_object* v_remaining_3367_ = _args[14];
lean_object* v_toBind_3368_ = _args[15];
lean_object* v_origAltTypes_3369_ = _args[16];
lean_object* v_alts_3370_ = _args[17];
lean_object* v___x_3371_ = _args[18];
lean_object* v___x_3372_ = _args[19];
lean_object* v_remaining_x27_3373_ = _args[20];
lean_object* v___f_3374_ = _args[21];
lean_object* v_inst_3375_ = _args[22];
lean_object* v___x_3376_ = _args[23];
lean_object* v___x_3377_ = _args[24];
lean_object* v_liftWith_3378_ = _args[25];
lean_object* v_restoreM_3379_ = _args[26];
lean_object* v_matchEqns_3380_ = _args[27];
_start:
{
uint8_t v___x_14473__boxed_3381_; lean_object* v_res_3382_; 
v___x_14473__boxed_3381_ = lean_unbox(v___x_3377_);
v_res_3382_ = l_Lean_Meta_MatcherApp_transform___redArg___lam__53(v___x_3353_, v_params_x27_3354_, v_fst_3355_, v_discrs_x27_3356_, v_fst_3357_, v_numParams_3358_, v_numDiscrs_3359_, v_altInfos_3360_, v_uElimPos_x3f_3361_, v_snd_3362_, v_overlaps_3363_, v_matcherLevels_3364_, v_toPure_3365_, v_onRemaining_3366_, v_remaining_3367_, v_toBind_3368_, v_origAltTypes_3369_, v_alts_3370_, v___x_3371_, v___x_3372_, v_remaining_x27_3373_, v___f_3374_, v_inst_3375_, v___x_3376_, v___x_14473__boxed_3381_, v_liftWith_3378_, v_restoreM_3379_, v_matchEqns_3380_);
return v_res_3382_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_MatcherApp_transform___redArg___lam__51(lean_object* v___x_3383_, lean_object* v_params_x27_3384_, lean_object* v_fst_3385_, lean_object* v_discrs_x27_3386_, lean_object* v_fst_3387_, lean_object* v_numParams_3388_, lean_object* v_numDiscrs_3389_, lean_object* v_altInfos_3390_, lean_object* v_uElimPos_x3f_3391_, lean_object* v_snd_3392_, lean_object* v_overlaps_3393_, lean_object* v_matcherLevels_3394_, lean_object* v_toPure_3395_, lean_object* v_onRemaining_3396_, lean_object* v_remaining_3397_, lean_object* v_toBind_3398_, lean_object* v_alts_3399_, lean_object* v___x_3400_, lean_object* v___x_3401_, lean_object* v_remaining_x27_3402_, lean_object* v___f_3403_, lean_object* v_inst_3404_, lean_object* v___x_3405_, uint8_t v___x_3406_, lean_object* v_liftWith_3407_, lean_object* v_restoreM_3408_, lean_object* v_matcherName_3409_, lean_object* v_origAltTypes_3410_){
_start:
{
lean_object* v___x_3411_; lean_object* v___f_3412_; lean_object* v___x_3413_; lean_object* v___x_3414_; lean_object* v___x_3415_; 
v___x_3411_ = lean_box(v___x_3406_);
lean_inc(v_inst_3404_);
lean_inc(v_toBind_3398_);
v___f_3412_ = lean_alloc_closure((void*)(l_Lean_Meta_MatcherApp_transform___redArg___lam__53___boxed), 28, 27);
lean_closure_set(v___f_3412_, 0, v___x_3383_);
lean_closure_set(v___f_3412_, 1, v_params_x27_3384_);
lean_closure_set(v___f_3412_, 2, v_fst_3385_);
lean_closure_set(v___f_3412_, 3, v_discrs_x27_3386_);
lean_closure_set(v___f_3412_, 4, v_fst_3387_);
lean_closure_set(v___f_3412_, 5, v_numParams_3388_);
lean_closure_set(v___f_3412_, 6, v_numDiscrs_3389_);
lean_closure_set(v___f_3412_, 7, v_altInfos_3390_);
lean_closure_set(v___f_3412_, 8, v_uElimPos_x3f_3391_);
lean_closure_set(v___f_3412_, 9, v_snd_3392_);
lean_closure_set(v___f_3412_, 10, v_overlaps_3393_);
lean_closure_set(v___f_3412_, 11, v_matcherLevels_3394_);
lean_closure_set(v___f_3412_, 12, v_toPure_3395_);
lean_closure_set(v___f_3412_, 13, v_onRemaining_3396_);
lean_closure_set(v___f_3412_, 14, v_remaining_3397_);
lean_closure_set(v___f_3412_, 15, v_toBind_3398_);
lean_closure_set(v___f_3412_, 16, v_origAltTypes_3410_);
lean_closure_set(v___f_3412_, 17, v_alts_3399_);
lean_closure_set(v___f_3412_, 18, v___x_3400_);
lean_closure_set(v___f_3412_, 19, v___x_3401_);
lean_closure_set(v___f_3412_, 20, v_remaining_x27_3402_);
lean_closure_set(v___f_3412_, 21, v___f_3403_);
lean_closure_set(v___f_3412_, 22, v_inst_3404_);
lean_closure_set(v___f_3412_, 23, v___x_3405_);
lean_closure_set(v___f_3412_, 24, v___x_3411_);
lean_closure_set(v___f_3412_, 25, v_liftWith_3407_);
lean_closure_set(v___f_3412_, 26, v_restoreM_3408_);
v___x_3413_ = lean_alloc_closure((void*)(l_Lean_Meta_Match_getEquationsFor___boxed), 6, 1);
lean_closure_set(v___x_3413_, 0, v_matcherName_3409_);
v___x_3414_ = lean_apply_2(v_inst_3404_, lean_box(0), v___x_3413_);
v___x_3415_ = lean_apply_4(v_toBind_3398_, lean_box(0), lean_box(0), v___x_3414_, v___f_3412_);
return v___x_3415_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_MatcherApp_transform___redArg___lam__51___boxed(lean_object** _args){
lean_object* v___x_3416_ = _args[0];
lean_object* v_params_x27_3417_ = _args[1];
lean_object* v_fst_3418_ = _args[2];
lean_object* v_discrs_x27_3419_ = _args[3];
lean_object* v_fst_3420_ = _args[4];
lean_object* v_numParams_3421_ = _args[5];
lean_object* v_numDiscrs_3422_ = _args[6];
lean_object* v_altInfos_3423_ = _args[7];
lean_object* v_uElimPos_x3f_3424_ = _args[8];
lean_object* v_snd_3425_ = _args[9];
lean_object* v_overlaps_3426_ = _args[10];
lean_object* v_matcherLevels_3427_ = _args[11];
lean_object* v_toPure_3428_ = _args[12];
lean_object* v_onRemaining_3429_ = _args[13];
lean_object* v_remaining_3430_ = _args[14];
lean_object* v_toBind_3431_ = _args[15];
lean_object* v_alts_3432_ = _args[16];
lean_object* v___x_3433_ = _args[17];
lean_object* v___x_3434_ = _args[18];
lean_object* v_remaining_x27_3435_ = _args[19];
lean_object* v___f_3436_ = _args[20];
lean_object* v_inst_3437_ = _args[21];
lean_object* v___x_3438_ = _args[22];
lean_object* v___x_3439_ = _args[23];
lean_object* v_liftWith_3440_ = _args[24];
lean_object* v_restoreM_3441_ = _args[25];
lean_object* v_matcherName_3442_ = _args[26];
lean_object* v_origAltTypes_3443_ = _args[27];
_start:
{
uint8_t v___x_14535__boxed_3444_; lean_object* v_res_3445_; 
v___x_14535__boxed_3444_ = lean_unbox(v___x_3439_);
v_res_3445_ = l_Lean_Meta_MatcherApp_transform___redArg___lam__51(v___x_3416_, v_params_x27_3417_, v_fst_3418_, v_discrs_x27_3419_, v_fst_3420_, v_numParams_3421_, v_numDiscrs_3422_, v_altInfos_3423_, v_uElimPos_x3f_3424_, v_snd_3425_, v_overlaps_3426_, v_matcherLevels_3427_, v_toPure_3428_, v_onRemaining_3429_, v_remaining_3430_, v_toBind_3431_, v_alts_3432_, v___x_3433_, v___x_3434_, v_remaining_x27_3435_, v___f_3436_, v_inst_3437_, v___x_3438_, v___x_14535__boxed_3444_, v_liftWith_3440_, v_restoreM_3441_, v_matcherName_3442_, v_origAltTypes_3443_);
return v_res_3445_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_MatcherApp_transform___redArg___lam__52(lean_object* v_alts_3446_, lean_object* v_toPure_3447_, lean_object* v_toBind_3448_, lean_object* v___f_3449_, lean_object* v___x_3450_, lean_object* v___x_3451_, lean_object* v_inst_3452_, lean_object* v___x_3453_, lean_object* v_toMonadExceptOf_3454_, uint8_t v___x_3455_, uint8_t v_useSplitter_3456_, lean_object* v_onAlt_3457_, lean_object* v___f_3458_, lean_object* v_fst_3459_, lean_object* v_inst_3460_, lean_object* v_inst_3461_, lean_object* v_numDiscrEqs_3462_, lean_object* v___x_3463_, lean_object* v_params_x27_3464_, lean_object* v_fst_3465_, lean_object* v_discrs_x27_3466_, lean_object* v_fst_3467_, lean_object* v_numParams_3468_, lean_object* v_numDiscrs_3469_, lean_object* v_altInfos_3470_, lean_object* v_uElimPos_x3f_3471_, lean_object* v_snd_3472_, lean_object* v_overlaps_3473_, lean_object* v_matcherLevels_3474_, lean_object* v_onRemaining_3475_, lean_object* v_remaining_3476_, lean_object* v_remaining_x27_3477_, lean_object* v___x_3478_, uint8_t v___x_3479_, lean_object* v_liftWith_3480_, lean_object* v_restoreM_3481_, lean_object* v_matcherName_3482_, lean_object* v_aux1_3483_, lean_object* v_____r_3484_){
_start:
{
lean_object* v___x_3485_; lean_object* v___x_3486_; lean_object* v___x_3487_; lean_object* v___f_3488_; lean_object* v___x_3489_; lean_object* v___f_3490_; lean_object* v___x_3491_; lean_object* v___x_3492_; lean_object* v___x_3493_; 
v___x_3485_ = lean_array_get_size(v_alts_3446_);
v___x_3486_ = lean_box(v___x_3455_);
v___x_3487_ = lean_box(v_useSplitter_3456_);
lean_inc_n(v_inst_3452_, 2);
lean_inc(v___x_3450_);
lean_inc_n(v_toBind_3448_, 2);
lean_inc(v_toPure_3447_);
v___f_3488_ = lean_alloc_closure((void*)(l_Lean_Meta_MatcherApp_transform___redArg___lam__46___boxed), 21, 17);
lean_closure_set(v___f_3488_, 0, v___x_3485_);
lean_closure_set(v___f_3488_, 1, v_toPure_3447_);
lean_closure_set(v___f_3488_, 2, v_toBind_3448_);
lean_closure_set(v___f_3488_, 3, v___f_3449_);
lean_closure_set(v___f_3488_, 4, v___x_3450_);
lean_closure_set(v___f_3488_, 5, v___x_3451_);
lean_closure_set(v___f_3488_, 6, v_inst_3452_);
lean_closure_set(v___f_3488_, 7, v___x_3453_);
lean_closure_set(v___f_3488_, 8, v_toMonadExceptOf_3454_);
lean_closure_set(v___f_3488_, 9, v___x_3486_);
lean_closure_set(v___f_3488_, 10, v___x_3487_);
lean_closure_set(v___f_3488_, 11, v_onAlt_3457_);
lean_closure_set(v___f_3488_, 12, v___f_3458_);
lean_closure_set(v___f_3488_, 13, v_fst_3459_);
lean_closure_set(v___f_3488_, 14, v_inst_3460_);
lean_closure_set(v___f_3488_, 15, v_inst_3461_);
lean_closure_set(v___f_3488_, 16, v_numDiscrEqs_3462_);
v___x_3489_ = lean_box(v___x_3479_);
v___f_3490_ = lean_alloc_closure((void*)(l_Lean_Meta_MatcherApp_transform___redArg___lam__51___boxed), 28, 27);
lean_closure_set(v___f_3490_, 0, v___x_3463_);
lean_closure_set(v___f_3490_, 1, v_params_x27_3464_);
lean_closure_set(v___f_3490_, 2, v_fst_3465_);
lean_closure_set(v___f_3490_, 3, v_discrs_x27_3466_);
lean_closure_set(v___f_3490_, 4, v_fst_3467_);
lean_closure_set(v___f_3490_, 5, v_numParams_3468_);
lean_closure_set(v___f_3490_, 6, v_numDiscrs_3469_);
lean_closure_set(v___f_3490_, 7, v_altInfos_3470_);
lean_closure_set(v___f_3490_, 8, v_uElimPos_x3f_3471_);
lean_closure_set(v___f_3490_, 9, v_snd_3472_);
lean_closure_set(v___f_3490_, 10, v_overlaps_3473_);
lean_closure_set(v___f_3490_, 11, v_matcherLevels_3474_);
lean_closure_set(v___f_3490_, 12, v_toPure_3447_);
lean_closure_set(v___f_3490_, 13, v_onRemaining_3475_);
lean_closure_set(v___f_3490_, 14, v_remaining_3476_);
lean_closure_set(v___f_3490_, 15, v_toBind_3448_);
lean_closure_set(v___f_3490_, 16, v_alts_3446_);
lean_closure_set(v___f_3490_, 17, v___x_3450_);
lean_closure_set(v___f_3490_, 18, v___x_3485_);
lean_closure_set(v___f_3490_, 19, v_remaining_x27_3477_);
lean_closure_set(v___f_3490_, 20, v___f_3488_);
lean_closure_set(v___f_3490_, 21, v_inst_3452_);
lean_closure_set(v___f_3490_, 22, v___x_3478_);
lean_closure_set(v___f_3490_, 23, v___x_3489_);
lean_closure_set(v___f_3490_, 24, v_liftWith_3480_);
lean_closure_set(v___f_3490_, 25, v_restoreM_3481_);
lean_closure_set(v___f_3490_, 26, v_matcherName_3482_);
v___x_3491_ = lean_alloc_closure((void*)(l_Lean_Meta_inferArgumentTypesN___boxed), 7, 2);
lean_closure_set(v___x_3491_, 0, v___x_3485_);
lean_closure_set(v___x_3491_, 1, v_aux1_3483_);
v___x_3492_ = lean_apply_2(v_inst_3452_, lean_box(0), v___x_3491_);
v___x_3493_ = lean_apply_4(v_toBind_3448_, lean_box(0), lean_box(0), v___x_3492_, v___f_3490_);
return v___x_3493_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_MatcherApp_transform___redArg___lam__52___boxed(lean_object** _args){
lean_object* v_alts_3494_ = _args[0];
lean_object* v_toPure_3495_ = _args[1];
lean_object* v_toBind_3496_ = _args[2];
lean_object* v___f_3497_ = _args[3];
lean_object* v___x_3498_ = _args[4];
lean_object* v___x_3499_ = _args[5];
lean_object* v_inst_3500_ = _args[6];
lean_object* v___x_3501_ = _args[7];
lean_object* v_toMonadExceptOf_3502_ = _args[8];
lean_object* v___x_3503_ = _args[9];
lean_object* v_useSplitter_3504_ = _args[10];
lean_object* v_onAlt_3505_ = _args[11];
lean_object* v___f_3506_ = _args[12];
lean_object* v_fst_3507_ = _args[13];
lean_object* v_inst_3508_ = _args[14];
lean_object* v_inst_3509_ = _args[15];
lean_object* v_numDiscrEqs_3510_ = _args[16];
lean_object* v___x_3511_ = _args[17];
lean_object* v_params_x27_3512_ = _args[18];
lean_object* v_fst_3513_ = _args[19];
lean_object* v_discrs_x27_3514_ = _args[20];
lean_object* v_fst_3515_ = _args[21];
lean_object* v_numParams_3516_ = _args[22];
lean_object* v_numDiscrs_3517_ = _args[23];
lean_object* v_altInfos_3518_ = _args[24];
lean_object* v_uElimPos_x3f_3519_ = _args[25];
lean_object* v_snd_3520_ = _args[26];
lean_object* v_overlaps_3521_ = _args[27];
lean_object* v_matcherLevels_3522_ = _args[28];
lean_object* v_onRemaining_3523_ = _args[29];
lean_object* v_remaining_3524_ = _args[30];
lean_object* v_remaining_x27_3525_ = _args[31];
lean_object* v___x_3526_ = _args[32];
lean_object* v___x_3527_ = _args[33];
lean_object* v_liftWith_3528_ = _args[34];
lean_object* v_restoreM_3529_ = _args[35];
lean_object* v_matcherName_3530_ = _args[36];
lean_object* v_aux1_3531_ = _args[37];
lean_object* v_____r_3532_ = _args[38];
_start:
{
uint8_t v___x_14569__boxed_3533_; uint8_t v_useSplitter_boxed_3534_; uint8_t v___x_14577__boxed_3535_; lean_object* v_res_3536_; 
v___x_14569__boxed_3533_ = lean_unbox(v___x_3503_);
v_useSplitter_boxed_3534_ = lean_unbox(v_useSplitter_3504_);
v___x_14577__boxed_3535_ = lean_unbox(v___x_3527_);
v_res_3536_ = l_Lean_Meta_MatcherApp_transform___redArg___lam__52(v_alts_3494_, v_toPure_3495_, v_toBind_3496_, v___f_3497_, v___x_3498_, v___x_3499_, v_inst_3500_, v___x_3501_, v_toMonadExceptOf_3502_, v___x_14569__boxed_3533_, v_useSplitter_boxed_3534_, v_onAlt_3505_, v___f_3506_, v_fst_3507_, v_inst_3508_, v_inst_3509_, v_numDiscrEqs_3510_, v___x_3511_, v_params_x27_3512_, v_fst_3513_, v_discrs_x27_3514_, v_fst_3515_, v_numParams_3516_, v_numDiscrs_3517_, v_altInfos_3518_, v_uElimPos_x3f_3519_, v_snd_3520_, v_overlaps_3521_, v_matcherLevels_3522_, v_onRemaining_3523_, v_remaining_3524_, v_remaining_x27_3525_, v___x_3526_, v___x_14577__boxed_3535_, v_liftWith_3528_, v_restoreM_3529_, v_matcherName_3530_, v_aux1_3531_, v_____r_3532_);
return v_res_3536_;
}
}
static lean_object* _init_l_Lean_Meta_MatcherApp_transform___redArg___lam__55___closed__1(void){
_start:
{
lean_object* v___x_3538_; lean_object* v___x_3539_; 
v___x_3538_ = ((lean_object*)(l_Lean_Meta_MatcherApp_transform___redArg___lam__55___closed__0));
v___x_3539_ = l_Lean_stringToMessageData(v___x_3538_);
return v___x_3539_;
}
}
static lean_object* _init_l_Lean_Meta_MatcherApp_transform___redArg___lam__55___closed__3(void){
_start:
{
lean_object* v___x_3541_; lean_object* v___x_3542_; 
v___x_3541_ = ((lean_object*)(l_Lean_Meta_MatcherApp_transform___redArg___lam__55___closed__2));
v___x_3542_ = l_Lean_stringToMessageData(v___x_3541_);
return v___x_3542_;
}
}
static lean_object* _init_l_Lean_Meta_MatcherApp_transform___redArg___lam__55___closed__5(void){
_start:
{
lean_object* v___x_3544_; lean_object* v___x_3545_; 
v___x_3544_ = ((lean_object*)(l_Lean_Meta_MatcherApp_transform___redArg___lam__55___closed__4));
v___x_3545_ = l_Lean_stringToMessageData(v___x_3544_);
return v___x_3545_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_MatcherApp_transform___redArg___lam__55(lean_object* v_numParams_3546_, lean_object* v_numDiscrs_3547_, lean_object* v_altInfos_3548_, lean_object* v_uElimPos_x3f_3549_, lean_object* v_snd_3550_, lean_object* v_overlaps_3551_, lean_object* v_matcherName_3552_, lean_object* v_matcherLevels_3553_, lean_object* v_params_x27_3554_, lean_object* v_fst_3555_, lean_object* v_discrs_x27_3556_, lean_object* v_toPure_3557_, lean_object* v_onRemaining_3558_, lean_object* v_remaining_3559_, lean_object* v_toBind_3560_, lean_object* v_inst_3561_, lean_object* v_alts_3562_, lean_object* v___f_3563_, uint8_t v___x_3564_, lean_object* v_inst_3565_, lean_object* v_remaining_x27_3566_, lean_object* v_onAlt_3567_, lean_object* v_inst_3568_, lean_object* v___f_3569_, lean_object* v_matcherApp_3570_, lean_object* v___x_3571_, uint8_t v_useSplitter_3572_, uint8_t v_isCasesOn_3573_, lean_object* v___f_3574_, lean_object* v___x_3575_, lean_object* v___x_3576_, lean_object* v_toMonadExceptOf_3577_, lean_object* v___f_3578_, lean_object* v_numDiscrEqs_3579_, lean_object* v_____s_3580_){
_start:
{
lean_object* v_snd_3581_; lean_object* v_fst_3582_; lean_object* v___x_3584_; uint8_t v_isShared_3585_; uint8_t v_isSharedCheck_3648_; 
v_snd_3581_ = lean_ctor_get(v_____s_3580_, 1);
v_fst_3582_ = lean_ctor_get(v_____s_3580_, 0);
v_isSharedCheck_3648_ = !lean_is_exclusive(v_____s_3580_);
if (v_isSharedCheck_3648_ == 0)
{
v___x_3584_ = v_____s_3580_;
v_isShared_3585_ = v_isSharedCheck_3648_;
goto v_resetjp_3583_;
}
else
{
lean_inc(v_snd_3581_);
lean_inc(v_fst_3582_);
lean_dec(v_____s_3580_);
v___x_3584_ = lean_box(0);
v_isShared_3585_ = v_isSharedCheck_3648_;
goto v_resetjp_3583_;
}
v_resetjp_3583_:
{
lean_object* v_fst_3586_; lean_object* v___x_3588_; uint8_t v_isShared_3589_; uint8_t v_isSharedCheck_3646_; 
v_fst_3586_ = lean_ctor_get(v_snd_3581_, 0);
v_isSharedCheck_3646_ = !lean_is_exclusive(v_snd_3581_);
if (v_isSharedCheck_3646_ == 0)
{
lean_object* v_unused_3647_; 
v_unused_3647_ = lean_ctor_get(v_snd_3581_, 1);
lean_dec(v_unused_3647_);
v___x_3588_ = v_snd_3581_;
v_isShared_3589_ = v_isSharedCheck_3646_;
goto v_resetjp_3587_;
}
else
{
lean_inc(v_fst_3586_);
lean_dec(v_snd_3581_);
v___x_3588_ = lean_box(0);
v_isShared_3589_ = v_isSharedCheck_3646_;
goto v_resetjp_3587_;
}
v_resetjp_3587_:
{
lean_object* v___f_3590_; 
lean_inc(v_toBind_3560_);
lean_inc_ref(v_remaining_3559_);
lean_inc(v_onRemaining_3558_);
lean_inc(v_toPure_3557_);
lean_inc_ref(v_discrs_x27_3556_);
lean_inc_ref(v_fst_3555_);
lean_inc_ref(v_params_x27_3554_);
lean_inc_ref(v_matcherLevels_3553_);
lean_inc(v_matcherName_3552_);
lean_inc_ref(v_overlaps_3551_);
lean_inc_ref(v_snd_3550_);
lean_inc(v_uElimPos_x3f_3549_);
lean_inc_ref(v_altInfos_3548_);
lean_inc(v_numDiscrs_3547_);
lean_inc(v_numParams_3546_);
lean_inc(v_fst_3582_);
v___f_3590_ = lean_alloc_closure((void*)(l_Lean_Meta_MatcherApp_transform___redArg___lam__21___boxed), 17, 16);
lean_closure_set(v___f_3590_, 0, v_fst_3582_);
lean_closure_set(v___f_3590_, 1, v_numParams_3546_);
lean_closure_set(v___f_3590_, 2, v_numDiscrs_3547_);
lean_closure_set(v___f_3590_, 3, v_altInfos_3548_);
lean_closure_set(v___f_3590_, 4, v_uElimPos_x3f_3549_);
lean_closure_set(v___f_3590_, 5, v_snd_3550_);
lean_closure_set(v___f_3590_, 6, v_overlaps_3551_);
lean_closure_set(v___f_3590_, 7, v_matcherName_3552_);
lean_closure_set(v___f_3590_, 8, v_matcherLevels_3553_);
lean_closure_set(v___f_3590_, 9, v_params_x27_3554_);
lean_closure_set(v___f_3590_, 10, v_fst_3555_);
lean_closure_set(v___f_3590_, 11, v_discrs_x27_3556_);
lean_closure_set(v___f_3590_, 12, v_toPure_3557_);
lean_closure_set(v___f_3590_, 13, v_onRemaining_3558_);
lean_closure_set(v___f_3590_, 14, v_remaining_3559_);
lean_closure_set(v___f_3590_, 15, v_toBind_3560_);
if (v_useSplitter_3572_ == 0)
{
lean_del_object(v___x_3584_);
lean_dec(v_fst_3582_);
lean_dec(v_numDiscrEqs_3579_);
lean_dec(v___f_3578_);
lean_dec_ref(v_toMonadExceptOf_3577_);
lean_dec(v___x_3576_);
lean_dec(v___x_3575_);
lean_dec(v___f_3574_);
lean_dec_ref(v_remaining_3559_);
lean_dec(v_onRemaining_3558_);
lean_dec_ref(v_overlaps_3551_);
lean_dec_ref(v_snd_3550_);
lean_dec(v_uElimPos_x3f_3549_);
lean_dec_ref(v_altInfos_3548_);
lean_dec(v_numDiscrs_3547_);
lean_dec(v_numParams_3546_);
goto v___jp_3591_;
}
else
{
if (v_isCasesOn_3573_ == 0)
{
lean_object* v_liftWith_3618_; lean_object* v_restoreM_3619_; lean_object* v___x_3620_; lean_object* v___x_3621_; lean_object* v_aux1_3622_; lean_object* v_aux1_3623_; lean_object* v_aux1_3624_; lean_object* v___x_3625_; lean_object* v___x_3626_; lean_object* v___x_3628_; 
lean_dec_ref(v___f_3590_);
lean_del_object(v___x_3588_);
lean_dec_ref(v_matcherApp_3570_);
lean_dec(v___f_3569_);
lean_dec(v___f_3563_);
v_liftWith_3618_ = lean_ctor_get(v_inst_3561_, 0);
lean_inc(v_liftWith_3618_);
v_restoreM_3619_ = lean_ctor_get(v_inst_3561_, 1);
lean_inc(v_restoreM_3619_);
lean_inc_ref(v_matcherLevels_3553_);
v___x_3620_ = lean_array_to_list(v_matcherLevels_3553_);
lean_inc(v___x_3620_);
lean_inc(v_matcherName_3552_);
v___x_3621_ = l_Lean_mkConst(v_matcherName_3552_, v___x_3620_);
v_aux1_3622_ = l_Lean_mkAppN(v___x_3621_, v_params_x27_3554_);
lean_inc_ref(v_fst_3555_);
v_aux1_3623_ = l_Lean_Expr_app___override(v_aux1_3622_, v_fst_3555_);
v_aux1_3624_ = l_Lean_mkAppN(v_aux1_3623_, v_discrs_x27_3556_);
lean_inc_ref(v_aux1_3624_);
v___x_3625_ = l_Lean_indentExpr(v_aux1_3624_);
v___x_3626_ = lean_obj_once(&l_Lean_Meta_MatcherApp_transform___redArg___lam__55___closed__3, &l_Lean_Meta_MatcherApp_transform___redArg___lam__55___closed__3_once, _init_l_Lean_Meta_MatcherApp_transform___redArg___lam__55___closed__3);
if (v_isShared_3585_ == 0)
{
lean_ctor_set_tag(v___x_3584_, 7);
lean_ctor_set(v___x_3584_, 1, v___x_3625_);
lean_ctor_set(v___x_3584_, 0, v___x_3626_);
v___x_3628_ = v___x_3584_;
goto v_reusejp_3627_;
}
else
{
lean_object* v_reuseFailAlloc_3645_; 
v_reuseFailAlloc_3645_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3645_, 0, v___x_3626_);
lean_ctor_set(v_reuseFailAlloc_3645_, 1, v___x_3625_);
v___x_3628_ = v_reuseFailAlloc_3645_;
goto v_reusejp_3627_;
}
v_reusejp_3627_:
{
lean_object* v___x_3629_; lean_object* v___x_3630_; lean_object* v___f_3631_; uint8_t v___x_3632_; lean_object* v___x_3633_; lean_object* v___x_3634_; lean_object* v___x_3635_; lean_object* v___f_3636_; lean_object* v___x_3637_; lean_object* v___x_3638_; lean_object* v___x_3639_; lean_object* v___f_3640_; lean_object* v___x_3641_; lean_object* v___x_3642_; lean_object* v___x_3643_; lean_object* v___x_3644_; 
v___x_3629_ = lean_obj_once(&l_Lean_Meta_MatcherApp_transform___redArg___lam__55___closed__5, &l_Lean_Meta_MatcherApp_transform___redArg___lam__55___closed__5_once, _init_l_Lean_Meta_MatcherApp_transform___redArg___lam__55___closed__5);
v___x_3630_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_3630_, 0, v___x_3628_);
lean_ctor_set(v___x_3630_, 1, v___x_3629_);
v___f_3631_ = lean_alloc_closure((void*)(l_Lean_Meta_MatcherApp_transform___redArg___lam__32), 2, 1);
lean_closure_set(v___f_3631_, 0, v___x_3630_);
v___x_3632_ = 0;
v___x_3633_ = lean_box(v___x_3564_);
v___x_3634_ = lean_box(v_useSplitter_3572_);
v___x_3635_ = lean_box(v___x_3632_);
lean_inc_ref(v_aux1_3624_);
lean_inc(v_restoreM_3619_);
lean_inc(v_liftWith_3618_);
lean_inc(v_inst_3565_);
lean_inc_n(v_toBind_3560_, 2);
v___f_3636_ = lean_alloc_closure((void*)(l_Lean_Meta_MatcherApp_transform___redArg___lam__52___boxed), 39, 38);
lean_closure_set(v___f_3636_, 0, v_alts_3562_);
lean_closure_set(v___f_3636_, 1, v_toPure_3557_);
lean_closure_set(v___f_3636_, 2, v_toBind_3560_);
lean_closure_set(v___f_3636_, 3, v___f_3574_);
lean_closure_set(v___f_3636_, 4, v___x_3571_);
lean_closure_set(v___f_3636_, 5, v___x_3575_);
lean_closure_set(v___f_3636_, 6, v_inst_3565_);
lean_closure_set(v___f_3636_, 7, v___x_3576_);
lean_closure_set(v___f_3636_, 8, v_toMonadExceptOf_3577_);
lean_closure_set(v___f_3636_, 9, v___x_3633_);
lean_closure_set(v___f_3636_, 10, v___x_3634_);
lean_closure_set(v___f_3636_, 11, v_onAlt_3567_);
lean_closure_set(v___f_3636_, 12, v___f_3578_);
lean_closure_set(v___f_3636_, 13, v_fst_3586_);
lean_closure_set(v___f_3636_, 14, v_inst_3561_);
lean_closure_set(v___f_3636_, 15, v_inst_3568_);
lean_closure_set(v___f_3636_, 16, v_numDiscrEqs_3579_);
lean_closure_set(v___f_3636_, 17, v___x_3620_);
lean_closure_set(v___f_3636_, 18, v_params_x27_3554_);
lean_closure_set(v___f_3636_, 19, v_fst_3555_);
lean_closure_set(v___f_3636_, 20, v_discrs_x27_3556_);
lean_closure_set(v___f_3636_, 21, v_fst_3582_);
lean_closure_set(v___f_3636_, 22, v_numParams_3546_);
lean_closure_set(v___f_3636_, 23, v_numDiscrs_3547_);
lean_closure_set(v___f_3636_, 24, v_altInfos_3548_);
lean_closure_set(v___f_3636_, 25, v_uElimPos_x3f_3549_);
lean_closure_set(v___f_3636_, 26, v_snd_3550_);
lean_closure_set(v___f_3636_, 27, v_overlaps_3551_);
lean_closure_set(v___f_3636_, 28, v_matcherLevels_3553_);
lean_closure_set(v___f_3636_, 29, v_onRemaining_3558_);
lean_closure_set(v___f_3636_, 30, v_remaining_3559_);
lean_closure_set(v___f_3636_, 31, v_remaining_x27_3566_);
lean_closure_set(v___f_3636_, 32, v___x_3629_);
lean_closure_set(v___f_3636_, 33, v___x_3635_);
lean_closure_set(v___f_3636_, 34, v_liftWith_3618_);
lean_closure_set(v___f_3636_, 35, v_restoreM_3619_);
lean_closure_set(v___f_3636_, 36, v_matcherName_3552_);
lean_closure_set(v___f_3636_, 37, v_aux1_3624_);
v___x_3637_ = lean_box(v___x_3632_);
v___x_3638_ = lean_alloc_closure((void*)(l_Lean_Meta_check___boxed), 7, 2);
lean_closure_set(v___x_3638_, 0, v_aux1_3624_);
lean_closure_set(v___x_3638_, 1, v___x_3637_);
v___x_3639_ = lean_apply_2(v_inst_3565_, lean_box(0), v___x_3638_);
v___f_3640_ = lean_alloc_closure((void*)(l_Lean_Meta_MatcherApp_transform___redArg___lam__33___boxed), 8, 2);
lean_closure_set(v___f_3640_, 0, v___x_3639_);
lean_closure_set(v___f_3640_, 1, v___f_3631_);
v___x_3641_ = lean_apply_2(v_liftWith_3618_, lean_box(0), v___f_3640_);
v___x_3642_ = lean_apply_1(v_restoreM_3619_, lean_box(0));
v___x_3643_ = lean_apply_4(v_toBind_3560_, lean_box(0), lean_box(0), v___x_3641_, v___x_3642_);
v___x_3644_ = lean_apply_4(v_toBind_3560_, lean_box(0), lean_box(0), v___x_3643_, v___f_3636_);
return v___x_3644_;
}
}
else
{
lean_del_object(v___x_3584_);
lean_dec(v_fst_3582_);
lean_dec(v_numDiscrEqs_3579_);
lean_dec(v___f_3578_);
lean_dec_ref(v_toMonadExceptOf_3577_);
lean_dec(v___x_3576_);
lean_dec(v___x_3575_);
lean_dec(v___f_3574_);
lean_dec_ref(v_remaining_3559_);
lean_dec(v_onRemaining_3558_);
lean_dec_ref(v_overlaps_3551_);
lean_dec_ref(v_snd_3550_);
lean_dec(v_uElimPos_x3f_3549_);
lean_dec_ref(v_altInfos_3548_);
lean_dec(v_numDiscrs_3547_);
lean_dec(v_numParams_3546_);
goto v___jp_3591_;
}
}
v___jp_3591_:
{
lean_object* v_liftWith_3592_; lean_object* v_restoreM_3593_; lean_object* v___x_3594_; lean_object* v___x_3595_; lean_object* v_aux_3596_; lean_object* v_aux_3597_; lean_object* v_aux_3598_; lean_object* v___x_3599_; uint8_t v___x_3600_; lean_object* v___x_3601_; lean_object* v___x_3602_; lean_object* v___f_3603_; lean_object* v___x_3604_; lean_object* v___x_3606_; 
v_liftWith_3592_ = lean_ctor_get(v_inst_3561_, 0);
lean_inc(v_liftWith_3592_);
v_restoreM_3593_ = lean_ctor_get(v_inst_3561_, 1);
lean_inc(v_restoreM_3593_);
v___x_3594_ = lean_array_to_list(v_matcherLevels_3553_);
v___x_3595_ = l_Lean_mkConst(v_matcherName_3552_, v___x_3594_);
v_aux_3596_ = l_Lean_mkAppN(v___x_3595_, v_params_x27_3554_);
lean_dec_ref(v_params_x27_3554_);
v_aux_3597_ = l_Lean_Expr_app___override(v_aux_3596_, v_fst_3555_);
v_aux_3598_ = l_Lean_mkAppN(v_aux_3597_, v_discrs_x27_3556_);
lean_dec_ref(v_discrs_x27_3556_);
lean_inc_ref_n(v_aux_3598_, 2);
v___x_3599_ = l_Lean_indentExpr(v_aux_3598_);
v___x_3600_ = 1;
v___x_3601_ = lean_box(v___x_3564_);
v___x_3602_ = lean_box(v___x_3600_);
lean_inc(v_inst_3565_);
lean_inc(v_toBind_3560_);
v___f_3603_ = lean_alloc_closure((void*)(l_Lean_Meta_MatcherApp_transform___redArg___lam__31___boxed), 18, 17);
lean_closure_set(v___f_3603_, 0, v_alts_3562_);
lean_closure_set(v___f_3603_, 1, v_toPure_3557_);
lean_closure_set(v___f_3603_, 2, v_toBind_3560_);
lean_closure_set(v___f_3603_, 3, v___f_3563_);
lean_closure_set(v___f_3603_, 4, v___x_3601_);
lean_closure_set(v___f_3603_, 5, v___x_3602_);
lean_closure_set(v___f_3603_, 6, v_inst_3565_);
lean_closure_set(v___f_3603_, 7, v_remaining_x27_3566_);
lean_closure_set(v___f_3603_, 8, v_onAlt_3567_);
lean_closure_set(v___f_3603_, 9, v_inst_3561_);
lean_closure_set(v___f_3603_, 10, v_inst_3568_);
lean_closure_set(v___f_3603_, 11, v___f_3569_);
lean_closure_set(v___f_3603_, 12, v_fst_3586_);
lean_closure_set(v___f_3603_, 13, v_matcherApp_3570_);
lean_closure_set(v___f_3603_, 14, v___x_3571_);
lean_closure_set(v___f_3603_, 15, v___f_3590_);
lean_closure_set(v___f_3603_, 16, v_aux_3598_);
v___x_3604_ = lean_obj_once(&l_Lean_Meta_MatcherApp_transform___redArg___lam__55___closed__1, &l_Lean_Meta_MatcherApp_transform___redArg___lam__55___closed__1_once, _init_l_Lean_Meta_MatcherApp_transform___redArg___lam__55___closed__1);
if (v_isShared_3589_ == 0)
{
lean_ctor_set_tag(v___x_3588_, 7);
lean_ctor_set(v___x_3588_, 1, v___x_3599_);
lean_ctor_set(v___x_3588_, 0, v___x_3604_);
v___x_3606_ = v___x_3588_;
goto v_reusejp_3605_;
}
else
{
lean_object* v_reuseFailAlloc_3617_; 
v_reuseFailAlloc_3617_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3617_, 0, v___x_3604_);
lean_ctor_set(v_reuseFailAlloc_3617_, 1, v___x_3599_);
v___x_3606_ = v_reuseFailAlloc_3617_;
goto v_reusejp_3605_;
}
v_reusejp_3605_:
{
lean_object* v___f_3607_; uint8_t v___x_3608_; lean_object* v___x_3609_; lean_object* v___x_3610_; lean_object* v___x_3611_; lean_object* v___f_3612_; lean_object* v___x_3613_; lean_object* v___x_3614_; lean_object* v___x_3615_; lean_object* v___x_3616_; 
v___f_3607_ = lean_alloc_closure((void*)(l_Lean_Meta_MatcherApp_transform___redArg___lam__32), 2, 1);
lean_closure_set(v___f_3607_, 0, v___x_3606_);
v___x_3608_ = 0;
v___x_3609_ = lean_box(v___x_3608_);
v___x_3610_ = lean_alloc_closure((void*)(l_Lean_Meta_check___boxed), 7, 2);
lean_closure_set(v___x_3610_, 0, v_aux_3598_);
lean_closure_set(v___x_3610_, 1, v___x_3609_);
v___x_3611_ = lean_apply_2(v_inst_3565_, lean_box(0), v___x_3610_);
v___f_3612_ = lean_alloc_closure((void*)(l_Lean_Meta_MatcherApp_transform___redArg___lam__33___boxed), 8, 2);
lean_closure_set(v___f_3612_, 0, v___x_3611_);
lean_closure_set(v___f_3612_, 1, v___f_3607_);
v___x_3613_ = lean_apply_2(v_liftWith_3592_, lean_box(0), v___f_3612_);
v___x_3614_ = lean_apply_1(v_restoreM_3593_, lean_box(0));
lean_inc(v_toBind_3560_);
v___x_3615_ = lean_apply_4(v_toBind_3560_, lean_box(0), lean_box(0), v___x_3613_, v___x_3614_);
v___x_3616_ = lean_apply_4(v_toBind_3560_, lean_box(0), lean_box(0), v___x_3615_, v___f_3603_);
return v___x_3616_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_MatcherApp_transform___redArg___lam__55___boxed(lean_object** _args){
lean_object* v_numParams_3649_ = _args[0];
lean_object* v_numDiscrs_3650_ = _args[1];
lean_object* v_altInfos_3651_ = _args[2];
lean_object* v_uElimPos_x3f_3652_ = _args[3];
lean_object* v_snd_3653_ = _args[4];
lean_object* v_overlaps_3654_ = _args[5];
lean_object* v_matcherName_3655_ = _args[6];
lean_object* v_matcherLevels_3656_ = _args[7];
lean_object* v_params_x27_3657_ = _args[8];
lean_object* v_fst_3658_ = _args[9];
lean_object* v_discrs_x27_3659_ = _args[10];
lean_object* v_toPure_3660_ = _args[11];
lean_object* v_onRemaining_3661_ = _args[12];
lean_object* v_remaining_3662_ = _args[13];
lean_object* v_toBind_3663_ = _args[14];
lean_object* v_inst_3664_ = _args[15];
lean_object* v_alts_3665_ = _args[16];
lean_object* v___f_3666_ = _args[17];
lean_object* v___x_3667_ = _args[18];
lean_object* v_inst_3668_ = _args[19];
lean_object* v_remaining_x27_3669_ = _args[20];
lean_object* v_onAlt_3670_ = _args[21];
lean_object* v_inst_3671_ = _args[22];
lean_object* v___f_3672_ = _args[23];
lean_object* v_matcherApp_3673_ = _args[24];
lean_object* v___x_3674_ = _args[25];
lean_object* v_useSplitter_3675_ = _args[26];
lean_object* v_isCasesOn_3676_ = _args[27];
lean_object* v___f_3677_ = _args[28];
lean_object* v___x_3678_ = _args[29];
lean_object* v___x_3679_ = _args[30];
lean_object* v_toMonadExceptOf_3680_ = _args[31];
lean_object* v___f_3681_ = _args[32];
lean_object* v_numDiscrEqs_3682_ = _args[33];
lean_object* v_____s_3683_ = _args[34];
_start:
{
uint8_t v___x_14649__boxed_3684_; uint8_t v_useSplitter_boxed_3685_; uint8_t v_isCasesOn_boxed_3686_; lean_object* v_res_3687_; 
v___x_14649__boxed_3684_ = lean_unbox(v___x_3667_);
v_useSplitter_boxed_3685_ = lean_unbox(v_useSplitter_3675_);
v_isCasesOn_boxed_3686_ = lean_unbox(v_isCasesOn_3676_);
v_res_3687_ = l_Lean_Meta_MatcherApp_transform___redArg___lam__55(v_numParams_3649_, v_numDiscrs_3650_, v_altInfos_3651_, v_uElimPos_x3f_3652_, v_snd_3653_, v_overlaps_3654_, v_matcherName_3655_, v_matcherLevels_3656_, v_params_x27_3657_, v_fst_3658_, v_discrs_x27_3659_, v_toPure_3660_, v_onRemaining_3661_, v_remaining_3662_, v_toBind_3663_, v_inst_3664_, v_alts_3665_, v___f_3666_, v___x_14649__boxed_3684_, v_inst_3668_, v_remaining_x27_3669_, v_onAlt_3670_, v_inst_3671_, v___f_3672_, v_matcherApp_3673_, v___x_3674_, v_useSplitter_boxed_3685_, v_isCasesOn_boxed_3686_, v___f_3677_, v___x_3678_, v___x_3679_, v_toMonadExceptOf_3680_, v___f_3681_, v_numDiscrEqs_3682_, v_____s_3683_);
return v_res_3687_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_MatcherApp_transform___redArg___lam__54(lean_object* v_numParams_3688_, lean_object* v_numDiscrs_3689_, lean_object* v_altInfos_3690_, lean_object* v_uElimPos_x3f_3691_, lean_object* v_snd_3692_, lean_object* v_overlaps_3693_, lean_object* v_matcherName_3694_, lean_object* v_params_x27_3695_, lean_object* v_fst_3696_, lean_object* v_discrs_x27_3697_, lean_object* v_toPure_3698_, lean_object* v_onRemaining_3699_, lean_object* v_remaining_3700_, lean_object* v_toBind_3701_, lean_object* v_inst_3702_, lean_object* v_alts_3703_, lean_object* v___f_3704_, uint8_t v___x_3705_, lean_object* v_inst_3706_, lean_object* v_onAlt_3707_, lean_object* v_inst_3708_, lean_object* v___f_3709_, lean_object* v_matcherApp_3710_, uint8_t v_useSplitter_3711_, uint8_t v_isCasesOn_3712_, lean_object* v___f_3713_, lean_object* v___x_3714_, lean_object* v___x_3715_, lean_object* v_toMonadExceptOf_3716_, lean_object* v___f_3717_, lean_object* v_numDiscrEqs_3718_, lean_object* v_fst_3719_, lean_object* v___f_3720_, lean_object* v_matcherLevels_3721_){
_start:
{
lean_object* v___x_3722_; lean_object* v_remaining_x27_3723_; lean_object* v___x_3724_; lean_object* v___x_3725_; lean_object* v___x_3726_; lean_object* v___f_3727_; lean_object* v___x_3728_; lean_object* v___x_3729_; lean_object* v___x_3730_; lean_object* v___x_3731_; lean_object* v___x_3732_; lean_object* v___x_3733_; size_t v_sz_3734_; size_t v___x_3735_; lean_object* v___x_3736_; lean_object* v___x_3737_; 
v___x_3722_ = lean_unsigned_to_nat(0u);
v_remaining_x27_3723_ = ((lean_object*)(l_Lean_Meta_MatcherApp_refineThrough___lam__0___closed__0));
v___x_3724_ = lean_box(v___x_3705_);
v___x_3725_ = lean_box(v_useSplitter_3711_);
v___x_3726_ = lean_box(v_isCasesOn_3712_);
lean_inc_ref(v_inst_3708_);
lean_inc(v_toBind_3701_);
lean_inc_ref(v_discrs_x27_3697_);
v___f_3727_ = lean_alloc_closure((void*)(l_Lean_Meta_MatcherApp_transform___redArg___lam__55___boxed), 35, 34);
lean_closure_set(v___f_3727_, 0, v_numParams_3688_);
lean_closure_set(v___f_3727_, 1, v_numDiscrs_3689_);
lean_closure_set(v___f_3727_, 2, v_altInfos_3690_);
lean_closure_set(v___f_3727_, 3, v_uElimPos_x3f_3691_);
lean_closure_set(v___f_3727_, 4, v_snd_3692_);
lean_closure_set(v___f_3727_, 5, v_overlaps_3693_);
lean_closure_set(v___f_3727_, 6, v_matcherName_3694_);
lean_closure_set(v___f_3727_, 7, v_matcherLevels_3721_);
lean_closure_set(v___f_3727_, 8, v_params_x27_3695_);
lean_closure_set(v___f_3727_, 9, v_fst_3696_);
lean_closure_set(v___f_3727_, 10, v_discrs_x27_3697_);
lean_closure_set(v___f_3727_, 11, v_toPure_3698_);
lean_closure_set(v___f_3727_, 12, v_onRemaining_3699_);
lean_closure_set(v___f_3727_, 13, v_remaining_3700_);
lean_closure_set(v___f_3727_, 14, v_toBind_3701_);
lean_closure_set(v___f_3727_, 15, v_inst_3702_);
lean_closure_set(v___f_3727_, 16, v_alts_3703_);
lean_closure_set(v___f_3727_, 17, v___f_3704_);
lean_closure_set(v___f_3727_, 18, v___x_3724_);
lean_closure_set(v___f_3727_, 19, v_inst_3706_);
lean_closure_set(v___f_3727_, 20, v_remaining_x27_3723_);
lean_closure_set(v___f_3727_, 21, v_onAlt_3707_);
lean_closure_set(v___f_3727_, 22, v_inst_3708_);
lean_closure_set(v___f_3727_, 23, v___f_3709_);
lean_closure_set(v___f_3727_, 24, v_matcherApp_3710_);
lean_closure_set(v___f_3727_, 25, v___x_3722_);
lean_closure_set(v___f_3727_, 26, v___x_3725_);
lean_closure_set(v___f_3727_, 27, v___x_3726_);
lean_closure_set(v___f_3727_, 28, v___f_3713_);
lean_closure_set(v___f_3727_, 29, v___x_3714_);
lean_closure_set(v___f_3727_, 30, v___x_3715_);
lean_closure_set(v___f_3727_, 31, v_toMonadExceptOf_3716_);
lean_closure_set(v___f_3727_, 32, v___f_3717_);
lean_closure_set(v___f_3727_, 33, v_numDiscrEqs_3718_);
v___x_3728_ = l_Array_reverse___redArg(v_fst_3719_);
v___x_3729_ = lean_array_get_size(v___x_3728_);
v___x_3730_ = l_Array_toSubarray___redArg(v___x_3728_, v___x_3722_, v___x_3729_);
v___x_3731_ = l_Array_reverse___redArg(v_discrs_x27_3697_);
v___x_3732_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3732_, 0, v___x_3722_);
lean_ctor_set(v___x_3732_, 1, v___x_3730_);
v___x_3733_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3733_, 0, v_remaining_x27_3723_);
lean_ctor_set(v___x_3733_, 1, v___x_3732_);
v_sz_3734_ = lean_array_size(v___x_3731_);
v___x_3735_ = ((size_t)0ULL);
v___x_3736_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop(lean_box(0), lean_box(0), lean_box(0), v_inst_3708_, v___x_3731_, v___f_3720_, v_sz_3734_, v___x_3735_, v___x_3733_);
v___x_3737_ = lean_apply_4(v_toBind_3701_, lean_box(0), lean_box(0), v___x_3736_, v___f_3727_);
return v___x_3737_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_MatcherApp_transform___redArg___lam__54___boxed(lean_object** _args){
lean_object* v_numParams_3738_ = _args[0];
lean_object* v_numDiscrs_3739_ = _args[1];
lean_object* v_altInfos_3740_ = _args[2];
lean_object* v_uElimPos_x3f_3741_ = _args[3];
lean_object* v_snd_3742_ = _args[4];
lean_object* v_overlaps_3743_ = _args[5];
lean_object* v_matcherName_3744_ = _args[6];
lean_object* v_params_x27_3745_ = _args[7];
lean_object* v_fst_3746_ = _args[8];
lean_object* v_discrs_x27_3747_ = _args[9];
lean_object* v_toPure_3748_ = _args[10];
lean_object* v_onRemaining_3749_ = _args[11];
lean_object* v_remaining_3750_ = _args[12];
lean_object* v_toBind_3751_ = _args[13];
lean_object* v_inst_3752_ = _args[14];
lean_object* v_alts_3753_ = _args[15];
lean_object* v___f_3754_ = _args[16];
lean_object* v___x_3755_ = _args[17];
lean_object* v_inst_3756_ = _args[18];
lean_object* v_onAlt_3757_ = _args[19];
lean_object* v_inst_3758_ = _args[20];
lean_object* v___f_3759_ = _args[21];
lean_object* v_matcherApp_3760_ = _args[22];
lean_object* v_useSplitter_3761_ = _args[23];
lean_object* v_isCasesOn_3762_ = _args[24];
lean_object* v___f_3763_ = _args[25];
lean_object* v___x_3764_ = _args[26];
lean_object* v___x_3765_ = _args[27];
lean_object* v_toMonadExceptOf_3766_ = _args[28];
lean_object* v___f_3767_ = _args[29];
lean_object* v_numDiscrEqs_3768_ = _args[30];
lean_object* v_fst_3769_ = _args[31];
lean_object* v___f_3770_ = _args[32];
lean_object* v_matcherLevels_3771_ = _args[33];
_start:
{
uint8_t v___x_14811__boxed_3772_; uint8_t v_useSplitter_boxed_3773_; uint8_t v_isCasesOn_boxed_3774_; lean_object* v_res_3775_; 
v___x_14811__boxed_3772_ = lean_unbox(v___x_3755_);
v_useSplitter_boxed_3773_ = lean_unbox(v_useSplitter_3761_);
v_isCasesOn_boxed_3774_ = lean_unbox(v_isCasesOn_3762_);
v_res_3775_ = l_Lean_Meta_MatcherApp_transform___redArg___lam__54(v_numParams_3738_, v_numDiscrs_3739_, v_altInfos_3740_, v_uElimPos_x3f_3741_, v_snd_3742_, v_overlaps_3743_, v_matcherName_3744_, v_params_x27_3745_, v_fst_3746_, v_discrs_x27_3747_, v_toPure_3748_, v_onRemaining_3749_, v_remaining_3750_, v_toBind_3751_, v_inst_3752_, v_alts_3753_, v___f_3754_, v___x_14811__boxed_3772_, v_inst_3756_, v_onAlt_3757_, v_inst_3758_, v___f_3759_, v_matcherApp_3760_, v_useSplitter_boxed_3773_, v_isCasesOn_boxed_3774_, v___f_3763_, v___x_3764_, v___x_3765_, v_toMonadExceptOf_3766_, v___f_3767_, v_numDiscrEqs_3768_, v_fst_3769_, v___f_3770_, v_matcherLevels_3771_);
return v_res_3775_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_MatcherApp_transform___redArg___lam__56(lean_object* v___f_3776_, lean_object* v_matcherLevels_3777_){
_start:
{
lean_object* v___x_3778_; 
v___x_3778_ = lean_apply_1(v___f_3776_, v_matcherLevels_3777_);
return v___x_3778_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_MatcherApp_transform___redArg___lam__58(lean_object* v_toMatcherInfo_3779_, lean_object* v_matcherName_3780_, lean_object* v_params_x27_3781_, lean_object* v_discrs_x27_3782_, lean_object* v_toPure_3783_, lean_object* v_onRemaining_3784_, lean_object* v_remaining_3785_, lean_object* v_toBind_3786_, lean_object* v_inst_3787_, lean_object* v_alts_3788_, lean_object* v___f_3789_, uint8_t v___x_3790_, lean_object* v_inst_3791_, lean_object* v_onAlt_3792_, lean_object* v_inst_3793_, lean_object* v___f_3794_, lean_object* v_matcherApp_3795_, uint8_t v_useSplitter_3796_, uint8_t v_isCasesOn_3797_, lean_object* v___f_3798_, lean_object* v___x_3799_, lean_object* v___x_3800_, lean_object* v_toMonadExceptOf_3801_, lean_object* v___f_3802_, lean_object* v_numDiscrEqs_3803_, lean_object* v___f_3804_, lean_object* v_matcherLevels_3805_, lean_object* v_____x_3806_){
_start:
{
lean_object* v_snd_3807_; lean_object* v_snd_3808_; lean_object* v_fst_3809_; lean_object* v_fst_3810_; lean_object* v_fst_3811_; lean_object* v_snd_3812_; lean_object* v_numParams_3813_; lean_object* v_numDiscrs_3814_; lean_object* v_altInfos_3815_; lean_object* v_uElimPos_x3f_3816_; lean_object* v_overlaps_3817_; lean_object* v___x_3818_; lean_object* v___x_3819_; lean_object* v___x_3820_; lean_object* v___f_3821_; 
v_snd_3807_ = lean_ctor_get(v_____x_3806_, 1);
lean_inc(v_snd_3807_);
v_snd_3808_ = lean_ctor_get(v_snd_3807_, 1);
lean_inc(v_snd_3808_);
v_fst_3809_ = lean_ctor_get(v_____x_3806_, 0);
lean_inc(v_fst_3809_);
lean_dec_ref(v_____x_3806_);
v_fst_3810_ = lean_ctor_get(v_snd_3807_, 0);
lean_inc(v_fst_3810_);
lean_dec(v_snd_3807_);
v_fst_3811_ = lean_ctor_get(v_snd_3808_, 0);
lean_inc(v_fst_3811_);
v_snd_3812_ = lean_ctor_get(v_snd_3808_, 1);
lean_inc(v_snd_3812_);
lean_dec(v_snd_3808_);
v_numParams_3813_ = lean_ctor_get(v_toMatcherInfo_3779_, 0);
lean_inc(v_numParams_3813_);
v_numDiscrs_3814_ = lean_ctor_get(v_toMatcherInfo_3779_, 1);
lean_inc(v_numDiscrs_3814_);
v_altInfos_3815_ = lean_ctor_get(v_toMatcherInfo_3779_, 2);
lean_inc_ref(v_altInfos_3815_);
v_uElimPos_x3f_3816_ = lean_ctor_get(v_toMatcherInfo_3779_, 3);
lean_inc_n(v_uElimPos_x3f_3816_, 2);
v_overlaps_3817_ = lean_ctor_get(v_toMatcherInfo_3779_, 5);
lean_inc_ref(v_overlaps_3817_);
lean_dec_ref(v_toMatcherInfo_3779_);
v___x_3818_ = lean_box(v___x_3790_);
v___x_3819_ = lean_box(v_useSplitter_3796_);
v___x_3820_ = lean_box(v_isCasesOn_3797_);
lean_inc(v_toBind_3786_);
lean_inc(v_toPure_3783_);
v___f_3821_ = lean_alloc_closure((void*)(l_Lean_Meta_MatcherApp_transform___redArg___lam__54___boxed), 34, 33);
lean_closure_set(v___f_3821_, 0, v_numParams_3813_);
lean_closure_set(v___f_3821_, 1, v_numDiscrs_3814_);
lean_closure_set(v___f_3821_, 2, v_altInfos_3815_);
lean_closure_set(v___f_3821_, 3, v_uElimPos_x3f_3816_);
lean_closure_set(v___f_3821_, 4, v_snd_3812_);
lean_closure_set(v___f_3821_, 5, v_overlaps_3817_);
lean_closure_set(v___f_3821_, 6, v_matcherName_3780_);
lean_closure_set(v___f_3821_, 7, v_params_x27_3781_);
lean_closure_set(v___f_3821_, 8, v_fst_3809_);
lean_closure_set(v___f_3821_, 9, v_discrs_x27_3782_);
lean_closure_set(v___f_3821_, 10, v_toPure_3783_);
lean_closure_set(v___f_3821_, 11, v_onRemaining_3784_);
lean_closure_set(v___f_3821_, 12, v_remaining_3785_);
lean_closure_set(v___f_3821_, 13, v_toBind_3786_);
lean_closure_set(v___f_3821_, 14, v_inst_3787_);
lean_closure_set(v___f_3821_, 15, v_alts_3788_);
lean_closure_set(v___f_3821_, 16, v___f_3789_);
lean_closure_set(v___f_3821_, 17, v___x_3818_);
lean_closure_set(v___f_3821_, 18, v_inst_3791_);
lean_closure_set(v___f_3821_, 19, v_onAlt_3792_);
lean_closure_set(v___f_3821_, 20, v_inst_3793_);
lean_closure_set(v___f_3821_, 21, v___f_3794_);
lean_closure_set(v___f_3821_, 22, v_matcherApp_3795_);
lean_closure_set(v___f_3821_, 23, v___x_3819_);
lean_closure_set(v___f_3821_, 24, v___x_3820_);
lean_closure_set(v___f_3821_, 25, v___f_3798_);
lean_closure_set(v___f_3821_, 26, v___x_3799_);
lean_closure_set(v___f_3821_, 27, v___x_3800_);
lean_closure_set(v___f_3821_, 28, v_toMonadExceptOf_3801_);
lean_closure_set(v___f_3821_, 29, v___f_3802_);
lean_closure_set(v___f_3821_, 30, v_numDiscrEqs_3803_);
lean_closure_set(v___f_3821_, 31, v_fst_3811_);
lean_closure_set(v___f_3821_, 32, v___f_3804_);
if (lean_obj_tag(v_uElimPos_x3f_3816_) == 0)
{
lean_object* v___f_3822_; lean_object* v___x_3823_; lean_object* v___x_3824_; 
lean_dec(v_fst_3810_);
v___f_3822_ = lean_alloc_closure((void*)(l_Lean_Meta_MatcherApp_transform___redArg___lam__56), 2, 1);
lean_closure_set(v___f_3822_, 0, v___f_3821_);
v___x_3823_ = lean_apply_2(v_toPure_3783_, lean_box(0), v_matcherLevels_3805_);
v___x_3824_ = lean_apply_4(v_toBind_3786_, lean_box(0), lean_box(0), v___x_3823_, v___f_3822_);
return v___x_3824_;
}
else
{
lean_object* v_val_3825_; lean_object* v___f_3826_; lean_object* v___x_3827_; lean_object* v___x_3828_; lean_object* v___x_3829_; 
v_val_3825_ = lean_ctor_get(v_uElimPos_x3f_3816_, 0);
lean_inc(v_val_3825_);
lean_dec_ref_known(v_uElimPos_x3f_3816_, 1);
v___f_3826_ = lean_alloc_closure((void*)(l_Lean_Meta_MatcherApp_transform___redArg___lam__56), 2, 1);
lean_closure_set(v___f_3826_, 0, v___f_3821_);
v___x_3827_ = lean_array_set(v_matcherLevels_3805_, v_val_3825_, v_fst_3810_);
lean_dec(v_val_3825_);
v___x_3828_ = lean_apply_2(v_toPure_3783_, lean_box(0), v___x_3827_);
v___x_3829_ = lean_apply_4(v_toBind_3786_, lean_box(0), lean_box(0), v___x_3828_, v___f_3826_);
return v___x_3829_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_MatcherApp_transform___redArg___lam__58___boxed(lean_object** _args){
lean_object* v_toMatcherInfo_3830_ = _args[0];
lean_object* v_matcherName_3831_ = _args[1];
lean_object* v_params_x27_3832_ = _args[2];
lean_object* v_discrs_x27_3833_ = _args[3];
lean_object* v_toPure_3834_ = _args[4];
lean_object* v_onRemaining_3835_ = _args[5];
lean_object* v_remaining_3836_ = _args[6];
lean_object* v_toBind_3837_ = _args[7];
lean_object* v_inst_3838_ = _args[8];
lean_object* v_alts_3839_ = _args[9];
lean_object* v___f_3840_ = _args[10];
lean_object* v___x_3841_ = _args[11];
lean_object* v_inst_3842_ = _args[12];
lean_object* v_onAlt_3843_ = _args[13];
lean_object* v_inst_3844_ = _args[14];
lean_object* v___f_3845_ = _args[15];
lean_object* v_matcherApp_3846_ = _args[16];
lean_object* v_useSplitter_3847_ = _args[17];
lean_object* v_isCasesOn_3848_ = _args[18];
lean_object* v___f_3849_ = _args[19];
lean_object* v___x_3850_ = _args[20];
lean_object* v___x_3851_ = _args[21];
lean_object* v_toMonadExceptOf_3852_ = _args[22];
lean_object* v___f_3853_ = _args[23];
lean_object* v_numDiscrEqs_3854_ = _args[24];
lean_object* v___f_3855_ = _args[25];
lean_object* v_matcherLevels_3856_ = _args[26];
lean_object* v_____x_3857_ = _args[27];
_start:
{
uint8_t v___x_14883__boxed_3858_; uint8_t v_useSplitter_boxed_3859_; uint8_t v_isCasesOn_boxed_3860_; lean_object* v_res_3861_; 
v___x_14883__boxed_3858_ = lean_unbox(v___x_3841_);
v_useSplitter_boxed_3859_ = lean_unbox(v_useSplitter_3847_);
v_isCasesOn_boxed_3860_ = lean_unbox(v_isCasesOn_3848_);
v_res_3861_ = l_Lean_Meta_MatcherApp_transform___redArg___lam__58(v_toMatcherInfo_3830_, v_matcherName_3831_, v_params_x27_3832_, v_discrs_x27_3833_, v_toPure_3834_, v_onRemaining_3835_, v_remaining_3836_, v_toBind_3837_, v_inst_3838_, v_alts_3839_, v___f_3840_, v___x_14883__boxed_3858_, v_inst_3842_, v_onAlt_3843_, v_inst_3844_, v___f_3845_, v_matcherApp_3846_, v_useSplitter_boxed_3859_, v_isCasesOn_boxed_3860_, v___f_3849_, v___x_3850_, v___x_3851_, v_toMonadExceptOf_3852_, v___f_3853_, v_numDiscrEqs_3854_, v___f_3855_, v_matcherLevels_3856_, v_____x_3857_);
return v_res_3861_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_MatcherApp_transform___redArg___lam__57(lean_object* v_toPure_3862_, lean_object* v_inst_3863_, lean_object* v_toBind_3864_, lean_object* v_toMatcherInfo_3865_, lean_object* v_inst_3866_, lean_object* v___f_3867_, lean_object* v_onMotive_3868_, lean_object* v_discrs_3869_, lean_object* v_inst_3870_, lean_object* v_matcherName_3871_, lean_object* v_params_x27_3872_, lean_object* v_onRemaining_3873_, lean_object* v_remaining_3874_, lean_object* v_inst_3875_, lean_object* v_alts_3876_, lean_object* v___f_3877_, lean_object* v_onAlt_3878_, lean_object* v___f_3879_, lean_object* v_matcherApp_3880_, uint8_t v_useSplitter_3881_, uint8_t v_isCasesOn_3882_, lean_object* v___f_3883_, lean_object* v___x_3884_, lean_object* v___x_3885_, lean_object* v_toMonadExceptOf_3886_, lean_object* v___f_3887_, lean_object* v_numDiscrEqs_3888_, lean_object* v___f_3889_, lean_object* v_matcherLevels_3890_, lean_object* v_motive_3891_, lean_object* v_discrs_x27_3892_){
_start:
{
lean_object* v___f_3893_; uint8_t v___x_3894_; lean_object* v___x_3895_; lean_object* v___x_3896_; lean_object* v___x_3897_; lean_object* v___f_3898_; lean_object* v___x_3899_; lean_object* v___x_3900_; 
lean_inc_ref_n(v_inst_3866_, 2);
lean_inc_ref(v_discrs_x27_3892_);
lean_inc_ref(v_toMatcherInfo_3865_);
lean_inc_n(v_toBind_3864_, 2);
lean_inc(v_inst_3863_);
lean_inc(v_toPure_3862_);
v___f_3893_ = lean_alloc_closure((void*)(l_Lean_Meta_MatcherApp_transform___redArg___lam__19___boxed), 12, 10);
lean_closure_set(v___f_3893_, 0, v_toPure_3862_);
lean_closure_set(v___f_3893_, 1, v_inst_3863_);
lean_closure_set(v___f_3893_, 2, v_toBind_3864_);
lean_closure_set(v___f_3893_, 3, v_toMatcherInfo_3865_);
lean_closure_set(v___f_3893_, 4, v_discrs_x27_3892_);
lean_closure_set(v___f_3893_, 5, v_inst_3866_);
lean_closure_set(v___f_3893_, 6, v___f_3867_);
lean_closure_set(v___f_3893_, 7, v_onMotive_3868_);
lean_closure_set(v___f_3893_, 8, v_discrs_3869_);
lean_closure_set(v___f_3893_, 9, v_inst_3870_);
v___x_3894_ = 0;
v___x_3895_ = lean_box(v___x_3894_);
v___x_3896_ = lean_box(v_useSplitter_3881_);
v___x_3897_ = lean_box(v_isCasesOn_3882_);
lean_inc_ref(v_inst_3875_);
v___f_3898_ = lean_alloc_closure((void*)(l_Lean_Meta_MatcherApp_transform___redArg___lam__58___boxed), 28, 27);
lean_closure_set(v___f_3898_, 0, v_toMatcherInfo_3865_);
lean_closure_set(v___f_3898_, 1, v_matcherName_3871_);
lean_closure_set(v___f_3898_, 2, v_params_x27_3872_);
lean_closure_set(v___f_3898_, 3, v_discrs_x27_3892_);
lean_closure_set(v___f_3898_, 4, v_toPure_3862_);
lean_closure_set(v___f_3898_, 5, v_onRemaining_3873_);
lean_closure_set(v___f_3898_, 6, v_remaining_3874_);
lean_closure_set(v___f_3898_, 7, v_toBind_3864_);
lean_closure_set(v___f_3898_, 8, v_inst_3875_);
lean_closure_set(v___f_3898_, 9, v_alts_3876_);
lean_closure_set(v___f_3898_, 10, v___f_3877_);
lean_closure_set(v___f_3898_, 11, v___x_3895_);
lean_closure_set(v___f_3898_, 12, v_inst_3863_);
lean_closure_set(v___f_3898_, 13, v_onAlt_3878_);
lean_closure_set(v___f_3898_, 14, v_inst_3866_);
lean_closure_set(v___f_3898_, 15, v___f_3879_);
lean_closure_set(v___f_3898_, 16, v_matcherApp_3880_);
lean_closure_set(v___f_3898_, 17, v___x_3896_);
lean_closure_set(v___f_3898_, 18, v___x_3897_);
lean_closure_set(v___f_3898_, 19, v___f_3883_);
lean_closure_set(v___f_3898_, 20, v___x_3884_);
lean_closure_set(v___f_3898_, 21, v___x_3885_);
lean_closure_set(v___f_3898_, 22, v_toMonadExceptOf_3886_);
lean_closure_set(v___f_3898_, 23, v___f_3887_);
lean_closure_set(v___f_3898_, 24, v_numDiscrEqs_3888_);
lean_closure_set(v___f_3898_, 25, v___f_3889_);
lean_closure_set(v___f_3898_, 26, v_matcherLevels_3890_);
v___x_3899_ = l_Lean_Meta_lambdaTelescope___redArg(v_inst_3875_, v_inst_3866_, v_motive_3891_, v___f_3893_, v___x_3894_);
v___x_3900_ = lean_apply_4(v_toBind_3864_, lean_box(0), lean_box(0), v___x_3899_, v___f_3898_);
return v___x_3900_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_MatcherApp_transform___redArg___lam__57___boxed(lean_object** _args){
lean_object* v_toPure_3901_ = _args[0];
lean_object* v_inst_3902_ = _args[1];
lean_object* v_toBind_3903_ = _args[2];
lean_object* v_toMatcherInfo_3904_ = _args[3];
lean_object* v_inst_3905_ = _args[4];
lean_object* v___f_3906_ = _args[5];
lean_object* v_onMotive_3907_ = _args[6];
lean_object* v_discrs_3908_ = _args[7];
lean_object* v_inst_3909_ = _args[8];
lean_object* v_matcherName_3910_ = _args[9];
lean_object* v_params_x27_3911_ = _args[10];
lean_object* v_onRemaining_3912_ = _args[11];
lean_object* v_remaining_3913_ = _args[12];
lean_object* v_inst_3914_ = _args[13];
lean_object* v_alts_3915_ = _args[14];
lean_object* v___f_3916_ = _args[15];
lean_object* v_onAlt_3917_ = _args[16];
lean_object* v___f_3918_ = _args[17];
lean_object* v_matcherApp_3919_ = _args[18];
lean_object* v_useSplitter_3920_ = _args[19];
lean_object* v_isCasesOn_3921_ = _args[20];
lean_object* v___f_3922_ = _args[21];
lean_object* v___x_3923_ = _args[22];
lean_object* v___x_3924_ = _args[23];
lean_object* v_toMonadExceptOf_3925_ = _args[24];
lean_object* v___f_3926_ = _args[25];
lean_object* v_numDiscrEqs_3927_ = _args[26];
lean_object* v___f_3928_ = _args[27];
lean_object* v_matcherLevels_3929_ = _args[28];
lean_object* v_motive_3930_ = _args[29];
lean_object* v_discrs_x27_3931_ = _args[30];
_start:
{
uint8_t v_useSplitter_boxed_3932_; uint8_t v_isCasesOn_boxed_3933_; lean_object* v_res_3934_; 
v_useSplitter_boxed_3932_ = lean_unbox(v_useSplitter_3920_);
v_isCasesOn_boxed_3933_ = lean_unbox(v_isCasesOn_3921_);
v_res_3934_ = l_Lean_Meta_MatcherApp_transform___redArg___lam__57(v_toPure_3901_, v_inst_3902_, v_toBind_3903_, v_toMatcherInfo_3904_, v_inst_3905_, v___f_3906_, v_onMotive_3907_, v_discrs_3908_, v_inst_3909_, v_matcherName_3910_, v_params_x27_3911_, v_onRemaining_3912_, v_remaining_3913_, v_inst_3914_, v_alts_3915_, v___f_3916_, v_onAlt_3917_, v___f_3918_, v_matcherApp_3919_, v_useSplitter_boxed_3932_, v_isCasesOn_boxed_3933_, v___f_3922_, v___x_3923_, v___x_3924_, v_toMonadExceptOf_3925_, v___f_3926_, v_numDiscrEqs_3927_, v___f_3928_, v_matcherLevels_3929_, v_motive_3930_, v_discrs_x27_3931_);
return v_res_3934_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_MatcherApp_transform___redArg___lam__59(lean_object* v_toPure_3935_, lean_object* v_inst_3936_, lean_object* v_toBind_3937_, lean_object* v_toMatcherInfo_3938_, lean_object* v_inst_3939_, lean_object* v___f_3940_, lean_object* v_onMotive_3941_, lean_object* v_discrs_3942_, lean_object* v_inst_3943_, lean_object* v_matcherName_3944_, lean_object* v_onRemaining_3945_, lean_object* v_remaining_3946_, lean_object* v_inst_3947_, lean_object* v_alts_3948_, lean_object* v___f_3949_, lean_object* v_onAlt_3950_, lean_object* v___f_3951_, lean_object* v_matcherApp_3952_, uint8_t v_useSplitter_3953_, uint8_t v_isCasesOn_3954_, lean_object* v___f_3955_, lean_object* v___x_3956_, lean_object* v___x_3957_, lean_object* v_toMonadExceptOf_3958_, lean_object* v___f_3959_, lean_object* v_numDiscrEqs_3960_, lean_object* v___f_3961_, lean_object* v_matcherLevels_3962_, lean_object* v_motive_3963_, lean_object* v_onParams_3964_, lean_object* v_params_x27_3965_){
_start:
{
lean_object* v___x_3966_; lean_object* v___x_3967_; lean_object* v___f_3968_; size_t v_sz_3969_; size_t v___x_3970_; lean_object* v___x_3971_; lean_object* v___x_3972_; 
v___x_3966_ = lean_box(v_useSplitter_3953_);
v___x_3967_ = lean_box(v_isCasesOn_3954_);
lean_inc_ref(v_discrs_3942_);
lean_inc_ref(v_inst_3939_);
lean_inc(v_toBind_3937_);
v___f_3968_ = lean_alloc_closure((void*)(l_Lean_Meta_MatcherApp_transform___redArg___lam__57___boxed), 31, 30);
lean_closure_set(v___f_3968_, 0, v_toPure_3935_);
lean_closure_set(v___f_3968_, 1, v_inst_3936_);
lean_closure_set(v___f_3968_, 2, v_toBind_3937_);
lean_closure_set(v___f_3968_, 3, v_toMatcherInfo_3938_);
lean_closure_set(v___f_3968_, 4, v_inst_3939_);
lean_closure_set(v___f_3968_, 5, v___f_3940_);
lean_closure_set(v___f_3968_, 6, v_onMotive_3941_);
lean_closure_set(v___f_3968_, 7, v_discrs_3942_);
lean_closure_set(v___f_3968_, 8, v_inst_3943_);
lean_closure_set(v___f_3968_, 9, v_matcherName_3944_);
lean_closure_set(v___f_3968_, 10, v_params_x27_3965_);
lean_closure_set(v___f_3968_, 11, v_onRemaining_3945_);
lean_closure_set(v___f_3968_, 12, v_remaining_3946_);
lean_closure_set(v___f_3968_, 13, v_inst_3947_);
lean_closure_set(v___f_3968_, 14, v_alts_3948_);
lean_closure_set(v___f_3968_, 15, v___f_3949_);
lean_closure_set(v___f_3968_, 16, v_onAlt_3950_);
lean_closure_set(v___f_3968_, 17, v___f_3951_);
lean_closure_set(v___f_3968_, 18, v_matcherApp_3952_);
lean_closure_set(v___f_3968_, 19, v___x_3966_);
lean_closure_set(v___f_3968_, 20, v___x_3967_);
lean_closure_set(v___f_3968_, 21, v___f_3955_);
lean_closure_set(v___f_3968_, 22, v___x_3956_);
lean_closure_set(v___f_3968_, 23, v___x_3957_);
lean_closure_set(v___f_3968_, 24, v_toMonadExceptOf_3958_);
lean_closure_set(v___f_3968_, 25, v___f_3959_);
lean_closure_set(v___f_3968_, 26, v_numDiscrEqs_3960_);
lean_closure_set(v___f_3968_, 27, v___f_3961_);
lean_closure_set(v___f_3968_, 28, v_matcherLevels_3962_);
lean_closure_set(v___f_3968_, 29, v_motive_3963_);
v_sz_3969_ = lean_array_size(v_discrs_3942_);
v___x_3970_ = ((size_t)0ULL);
v___x_3971_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map(lean_box(0), lean_box(0), lean_box(0), v_inst_3939_, v_onParams_3964_, v_sz_3969_, v___x_3970_, v_discrs_3942_);
v___x_3972_ = lean_apply_4(v_toBind_3937_, lean_box(0), lean_box(0), v___x_3971_, v___f_3968_);
return v___x_3972_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_MatcherApp_transform___redArg___lam__59___boxed(lean_object** _args){
lean_object* v_toPure_3973_ = _args[0];
lean_object* v_inst_3974_ = _args[1];
lean_object* v_toBind_3975_ = _args[2];
lean_object* v_toMatcherInfo_3976_ = _args[3];
lean_object* v_inst_3977_ = _args[4];
lean_object* v___f_3978_ = _args[5];
lean_object* v_onMotive_3979_ = _args[6];
lean_object* v_discrs_3980_ = _args[7];
lean_object* v_inst_3981_ = _args[8];
lean_object* v_matcherName_3982_ = _args[9];
lean_object* v_onRemaining_3983_ = _args[10];
lean_object* v_remaining_3984_ = _args[11];
lean_object* v_inst_3985_ = _args[12];
lean_object* v_alts_3986_ = _args[13];
lean_object* v___f_3987_ = _args[14];
lean_object* v_onAlt_3988_ = _args[15];
lean_object* v___f_3989_ = _args[16];
lean_object* v_matcherApp_3990_ = _args[17];
lean_object* v_useSplitter_3991_ = _args[18];
lean_object* v_isCasesOn_3992_ = _args[19];
lean_object* v___f_3993_ = _args[20];
lean_object* v___x_3994_ = _args[21];
lean_object* v___x_3995_ = _args[22];
lean_object* v_toMonadExceptOf_3996_ = _args[23];
lean_object* v___f_3997_ = _args[24];
lean_object* v_numDiscrEqs_3998_ = _args[25];
lean_object* v___f_3999_ = _args[26];
lean_object* v_matcherLevels_4000_ = _args[27];
lean_object* v_motive_4001_ = _args[28];
lean_object* v_onParams_4002_ = _args[29];
lean_object* v_params_x27_4003_ = _args[30];
_start:
{
uint8_t v_useSplitter_boxed_4004_; uint8_t v_isCasesOn_boxed_4005_; lean_object* v_res_4006_; 
v_useSplitter_boxed_4004_ = lean_unbox(v_useSplitter_3991_);
v_isCasesOn_boxed_4005_ = lean_unbox(v_isCasesOn_3992_);
v_res_4006_ = l_Lean_Meta_MatcherApp_transform___redArg___lam__59(v_toPure_3973_, v_inst_3974_, v_toBind_3975_, v_toMatcherInfo_3976_, v_inst_3977_, v___f_3978_, v_onMotive_3979_, v_discrs_3980_, v_inst_3981_, v_matcherName_3982_, v_onRemaining_3983_, v_remaining_3984_, v_inst_3985_, v_alts_3986_, v___f_3987_, v_onAlt_3988_, v___f_3989_, v_matcherApp_3990_, v_useSplitter_boxed_4004_, v_isCasesOn_boxed_4005_, v___f_3993_, v___x_3994_, v___x_3995_, v_toMonadExceptOf_3996_, v___f_3997_, v_numDiscrEqs_3998_, v___f_3999_, v_matcherLevels_4000_, v_motive_4001_, v_onParams_4002_, v_params_x27_4003_);
return v_res_4006_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_MatcherApp_transform___redArg___lam__60(lean_object* v_toPure_4007_, lean_object* v_inst_4008_, lean_object* v_toBind_4009_, lean_object* v_toMatcherInfo_4010_, lean_object* v_inst_4011_, lean_object* v___f_4012_, lean_object* v_onMotive_4013_, lean_object* v_discrs_4014_, lean_object* v_inst_4015_, lean_object* v_matcherName_4016_, lean_object* v_onRemaining_4017_, lean_object* v_remaining_4018_, lean_object* v_inst_4019_, lean_object* v_alts_4020_, lean_object* v___f_4021_, lean_object* v_onAlt_4022_, lean_object* v___f_4023_, lean_object* v_matcherApp_4024_, uint8_t v_useSplitter_4025_, uint8_t v_isCasesOn_4026_, lean_object* v___f_4027_, lean_object* v___x_4028_, lean_object* v___x_4029_, lean_object* v_toMonadExceptOf_4030_, lean_object* v___f_4031_, lean_object* v___f_4032_, lean_object* v_matcherLevels_4033_, lean_object* v_motive_4034_, lean_object* v_onParams_4035_, lean_object* v_params_4036_, lean_object* v_numDiscrEqs_4037_){
_start:
{
lean_object* v___x_4038_; lean_object* v___x_4039_; lean_object* v___f_4040_; size_t v_sz_4041_; size_t v___x_4042_; lean_object* v___x_4043_; lean_object* v___x_4044_; 
v___x_4038_ = lean_box(v_useSplitter_4025_);
v___x_4039_ = lean_box(v_isCasesOn_4026_);
lean_inc(v_onParams_4035_);
lean_inc_ref(v_inst_4011_);
lean_inc(v_toBind_4009_);
v___f_4040_ = lean_alloc_closure((void*)(l_Lean_Meta_MatcherApp_transform___redArg___lam__59___boxed), 31, 30);
lean_closure_set(v___f_4040_, 0, v_toPure_4007_);
lean_closure_set(v___f_4040_, 1, v_inst_4008_);
lean_closure_set(v___f_4040_, 2, v_toBind_4009_);
lean_closure_set(v___f_4040_, 3, v_toMatcherInfo_4010_);
lean_closure_set(v___f_4040_, 4, v_inst_4011_);
lean_closure_set(v___f_4040_, 5, v___f_4012_);
lean_closure_set(v___f_4040_, 6, v_onMotive_4013_);
lean_closure_set(v___f_4040_, 7, v_discrs_4014_);
lean_closure_set(v___f_4040_, 8, v_inst_4015_);
lean_closure_set(v___f_4040_, 9, v_matcherName_4016_);
lean_closure_set(v___f_4040_, 10, v_onRemaining_4017_);
lean_closure_set(v___f_4040_, 11, v_remaining_4018_);
lean_closure_set(v___f_4040_, 12, v_inst_4019_);
lean_closure_set(v___f_4040_, 13, v_alts_4020_);
lean_closure_set(v___f_4040_, 14, v___f_4021_);
lean_closure_set(v___f_4040_, 15, v_onAlt_4022_);
lean_closure_set(v___f_4040_, 16, v___f_4023_);
lean_closure_set(v___f_4040_, 17, v_matcherApp_4024_);
lean_closure_set(v___f_4040_, 18, v___x_4038_);
lean_closure_set(v___f_4040_, 19, v___x_4039_);
lean_closure_set(v___f_4040_, 20, v___f_4027_);
lean_closure_set(v___f_4040_, 21, v___x_4028_);
lean_closure_set(v___f_4040_, 22, v___x_4029_);
lean_closure_set(v___f_4040_, 23, v_toMonadExceptOf_4030_);
lean_closure_set(v___f_4040_, 24, v___f_4031_);
lean_closure_set(v___f_4040_, 25, v_numDiscrEqs_4037_);
lean_closure_set(v___f_4040_, 26, v___f_4032_);
lean_closure_set(v___f_4040_, 27, v_matcherLevels_4033_);
lean_closure_set(v___f_4040_, 28, v_motive_4034_);
lean_closure_set(v___f_4040_, 29, v_onParams_4035_);
v_sz_4041_ = lean_array_size(v_params_4036_);
v___x_4042_ = ((size_t)0ULL);
v___x_4043_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map(lean_box(0), lean_box(0), lean_box(0), v_inst_4011_, v_onParams_4035_, v_sz_4041_, v___x_4042_, v_params_4036_);
v___x_4044_ = lean_apply_4(v_toBind_4009_, lean_box(0), lean_box(0), v___x_4043_, v___f_4040_);
return v___x_4044_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_MatcherApp_transform___redArg___lam__60___boxed(lean_object** _args){
lean_object* v_toPure_4045_ = _args[0];
lean_object* v_inst_4046_ = _args[1];
lean_object* v_toBind_4047_ = _args[2];
lean_object* v_toMatcherInfo_4048_ = _args[3];
lean_object* v_inst_4049_ = _args[4];
lean_object* v___f_4050_ = _args[5];
lean_object* v_onMotive_4051_ = _args[6];
lean_object* v_discrs_4052_ = _args[7];
lean_object* v_inst_4053_ = _args[8];
lean_object* v_matcherName_4054_ = _args[9];
lean_object* v_onRemaining_4055_ = _args[10];
lean_object* v_remaining_4056_ = _args[11];
lean_object* v_inst_4057_ = _args[12];
lean_object* v_alts_4058_ = _args[13];
lean_object* v___f_4059_ = _args[14];
lean_object* v_onAlt_4060_ = _args[15];
lean_object* v___f_4061_ = _args[16];
lean_object* v_matcherApp_4062_ = _args[17];
lean_object* v_useSplitter_4063_ = _args[18];
lean_object* v_isCasesOn_4064_ = _args[19];
lean_object* v___f_4065_ = _args[20];
lean_object* v___x_4066_ = _args[21];
lean_object* v___x_4067_ = _args[22];
lean_object* v_toMonadExceptOf_4068_ = _args[23];
lean_object* v___f_4069_ = _args[24];
lean_object* v___f_4070_ = _args[25];
lean_object* v_matcherLevels_4071_ = _args[26];
lean_object* v_motive_4072_ = _args[27];
lean_object* v_onParams_4073_ = _args[28];
lean_object* v_params_4074_ = _args[29];
lean_object* v_numDiscrEqs_4075_ = _args[30];
_start:
{
uint8_t v_useSplitter_boxed_4076_; uint8_t v_isCasesOn_boxed_4077_; lean_object* v_res_4078_; 
v_useSplitter_boxed_4076_ = lean_unbox(v_useSplitter_4063_);
v_isCasesOn_boxed_4077_ = lean_unbox(v_isCasesOn_4064_);
v_res_4078_ = l_Lean_Meta_MatcherApp_transform___redArg___lam__60(v_toPure_4045_, v_inst_4046_, v_toBind_4047_, v_toMatcherInfo_4048_, v_inst_4049_, v___f_4050_, v_onMotive_4051_, v_discrs_4052_, v_inst_4053_, v_matcherName_4054_, v_onRemaining_4055_, v_remaining_4056_, v_inst_4057_, v_alts_4058_, v___f_4059_, v_onAlt_4060_, v___f_4061_, v_matcherApp_4062_, v_useSplitter_boxed_4076_, v_isCasesOn_boxed_4077_, v___f_4065_, v___x_4066_, v___x_4067_, v_toMonadExceptOf_4068_, v___f_4069_, v___f_4070_, v_matcherLevels_4071_, v_motive_4072_, v_onParams_4073_, v_params_4074_, v_numDiscrEqs_4075_);
return v_res_4078_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_MatcherApp_transform___redArg___lam__61(lean_object* v___f_4079_, lean_object* v_numDiscrEqs_4080_){
_start:
{
lean_object* v___x_4081_; 
v___x_4081_ = lean_apply_1(v___f_4079_, v_numDiscrEqs_4080_);
return v___x_4081_;
}
}
static lean_object* _init_l_Lean_Meta_MatcherApp_transform___redArg___lam__63___closed__1(void){
_start:
{
lean_object* v___x_4083_; lean_object* v___x_4084_; 
v___x_4083_ = ((lean_object*)(l_Lean_Meta_MatcherApp_transform___redArg___lam__63___closed__0));
v___x_4084_ = l_Lean_stringToMessageData(v___x_4083_);
return v___x_4084_;
}
}
static lean_object* _init_l_Lean_Meta_MatcherApp_transform___redArg___lam__63___closed__3(void){
_start:
{
lean_object* v___x_4086_; lean_object* v___x_4087_; 
v___x_4086_ = ((lean_object*)(l_Lean_Meta_MatcherApp_transform___redArg___lam__63___closed__2));
v___x_4087_ = l_Lean_stringToMessageData(v___x_4086_);
return v___x_4087_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_MatcherApp_transform___redArg___lam__63(lean_object* v_matcherName_4088_, lean_object* v_inst_4089_, lean_object* v_inst_4090_, lean_object* v_toBind_4091_, lean_object* v___f_4092_, lean_object* v_toPure_4093_, lean_object* v___f_4094_, lean_object* v_____do__lift_4095_){
_start:
{
if (lean_obj_tag(v_____do__lift_4095_) == 0)
{
lean_object* v___x_4096_; lean_object* v___x_4097_; lean_object* v___x_4098_; lean_object* v___x_4099_; lean_object* v___x_4100_; lean_object* v___x_4101_; lean_object* v___x_4102_; 
lean_dec(v___f_4094_);
lean_dec(v_toPure_4093_);
v___x_4096_ = lean_obj_once(&l_Lean_Meta_MatcherApp_transform___redArg___lam__63___closed__1, &l_Lean_Meta_MatcherApp_transform___redArg___lam__63___closed__1_once, _init_l_Lean_Meta_MatcherApp_transform___redArg___lam__63___closed__1);
v___x_4097_ = l_Lean_MessageData_ofName(v_matcherName_4088_);
v___x_4098_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_4098_, 0, v___x_4096_);
lean_ctor_set(v___x_4098_, 1, v___x_4097_);
v___x_4099_ = lean_obj_once(&l_Lean_Meta_MatcherApp_transform___redArg___lam__63___closed__3, &l_Lean_Meta_MatcherApp_transform___redArg___lam__63___closed__3_once, _init_l_Lean_Meta_MatcherApp_transform___redArg___lam__63___closed__3);
v___x_4100_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_4100_, 0, v___x_4098_);
lean_ctor_set(v___x_4100_, 1, v___x_4099_);
v___x_4101_ = l_Lean_throwError___redArg(v_inst_4089_, v_inst_4090_, v___x_4100_);
v___x_4102_ = lean_apply_4(v_toBind_4091_, lean_box(0), lean_box(0), v___x_4101_, v___f_4092_);
return v___x_4102_;
}
else
{
lean_object* v_val_4103_; lean_object* v___x_4104_; lean_object* v___x_4105_; lean_object* v___x_4106_; 
lean_dec(v___f_4092_);
lean_dec_ref(v_inst_4090_);
lean_dec_ref(v_inst_4089_);
lean_dec(v_matcherName_4088_);
v_val_4103_ = lean_ctor_get(v_____do__lift_4095_, 0);
v___x_4104_ = l_Lean_Meta_Match_MatcherInfo_getNumDiscrEqs(v_val_4103_);
v___x_4105_ = lean_apply_2(v_toPure_4093_, lean_box(0), v___x_4104_);
v___x_4106_ = lean_apply_4(v_toBind_4091_, lean_box(0), lean_box(0), v___x_4105_, v___f_4094_);
return v___x_4106_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_MatcherApp_transform___redArg___lam__63___boxed(lean_object* v_matcherName_4107_, lean_object* v_inst_4108_, lean_object* v_inst_4109_, lean_object* v_toBind_4110_, lean_object* v___f_4111_, lean_object* v_toPure_4112_, lean_object* v___f_4113_, lean_object* v_____do__lift_4114_){
_start:
{
lean_object* v_res_4115_; 
v_res_4115_ = l_Lean_Meta_MatcherApp_transform___redArg___lam__63(v_matcherName_4107_, v_inst_4108_, v_inst_4109_, v_toBind_4110_, v___f_4111_, v_toPure_4112_, v___f_4113_, v_____do__lift_4114_);
lean_dec(v_____do__lift_4114_);
return v_res_4115_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_MatcherApp_transform___redArg___lam__64(lean_object* v_matcherApp_4116_, lean_object* v_toPure_4117_, uint8_t v_addEqualities_4118_, lean_object* v_inst_4119_, lean_object* v_toBind_4120_, lean_object* v_inst_4121_, lean_object* v_onMotive_4122_, lean_object* v_inst_4123_, lean_object* v_onRemaining_4124_, lean_object* v_inst_4125_, lean_object* v___f_4126_, lean_object* v_onAlt_4127_, lean_object* v___f_4128_, uint8_t v_useSplitter_4129_, lean_object* v___f_4130_, lean_object* v___x_4131_, lean_object* v___x_4132_, lean_object* v_toMonadExceptOf_4133_, lean_object* v___f_4134_, lean_object* v___f_4135_, lean_object* v_onParams_4136_, lean_object* v_inst_4137_, lean_object* v_____do__lift_4138_){
_start:
{
lean_object* v_toMatcherInfo_4139_; lean_object* v_matcherName_4140_; lean_object* v_matcherLevels_4141_; lean_object* v_params_4142_; lean_object* v_motive_4143_; lean_object* v_discrs_4144_; lean_object* v_alts_4145_; lean_object* v_remaining_4146_; uint8_t v_isCasesOn_4147_; lean_object* v___x_4148_; lean_object* v___x_4149_; lean_object* v___f_4150_; lean_object* v___x_4151_; lean_object* v___x_4152_; lean_object* v___f_4153_; 
v_toMatcherInfo_4139_ = lean_ctor_get(v_matcherApp_4116_, 0);
lean_inc_ref(v_toMatcherInfo_4139_);
v_matcherName_4140_ = lean_ctor_get(v_matcherApp_4116_, 1);
lean_inc_n(v_matcherName_4140_, 3);
v_matcherLevels_4141_ = lean_ctor_get(v_matcherApp_4116_, 2);
lean_inc_ref(v_matcherLevels_4141_);
v_params_4142_ = lean_ctor_get(v_matcherApp_4116_, 3);
lean_inc_ref(v_params_4142_);
v_motive_4143_ = lean_ctor_get(v_matcherApp_4116_, 4);
lean_inc_ref(v_motive_4143_);
v_discrs_4144_ = lean_ctor_get(v_matcherApp_4116_, 5);
lean_inc_ref(v_discrs_4144_);
v_alts_4145_ = lean_ctor_get(v_matcherApp_4116_, 6);
lean_inc_ref(v_alts_4145_);
v_remaining_4146_ = lean_ctor_get(v_matcherApp_4116_, 7);
lean_inc_ref(v_remaining_4146_);
v_isCasesOn_4147_ = l_Lean_isCasesOnRecursor(v_____do__lift_4138_, v_matcherName_4140_);
v___x_4148_ = lean_box(v_addEqualities_4118_);
v___x_4149_ = lean_box(v_isCasesOn_4147_);
lean_inc_n(v_toBind_4120_, 2);
lean_inc(v_inst_4119_);
lean_inc_n(v_toPure_4117_, 2);
v___f_4150_ = lean_alloc_closure((void*)(l_Lean_Meta_MatcherApp_transform___redArg___lam__12___boxed), 8, 5);
lean_closure_set(v___f_4150_, 0, v_toPure_4117_);
lean_closure_set(v___f_4150_, 1, v___x_4148_);
lean_closure_set(v___f_4150_, 2, v_inst_4119_);
lean_closure_set(v___f_4150_, 3, v_toBind_4120_);
lean_closure_set(v___f_4150_, 4, v___x_4149_);
v___x_4151_ = lean_box(v_useSplitter_4129_);
v___x_4152_ = lean_box(v_isCasesOn_4147_);
lean_inc_ref(v_inst_4123_);
lean_inc_ref(v_inst_4121_);
v___f_4153_ = lean_alloc_closure((void*)(l_Lean_Meta_MatcherApp_transform___redArg___lam__60___boxed), 31, 30);
lean_closure_set(v___f_4153_, 0, v_toPure_4117_);
lean_closure_set(v___f_4153_, 1, v_inst_4119_);
lean_closure_set(v___f_4153_, 2, v_toBind_4120_);
lean_closure_set(v___f_4153_, 3, v_toMatcherInfo_4139_);
lean_closure_set(v___f_4153_, 4, v_inst_4121_);
lean_closure_set(v___f_4153_, 5, v___f_4150_);
lean_closure_set(v___f_4153_, 6, v_onMotive_4122_);
lean_closure_set(v___f_4153_, 7, v_discrs_4144_);
lean_closure_set(v___f_4153_, 8, v_inst_4123_);
lean_closure_set(v___f_4153_, 9, v_matcherName_4140_);
lean_closure_set(v___f_4153_, 10, v_onRemaining_4124_);
lean_closure_set(v___f_4153_, 11, v_remaining_4146_);
lean_closure_set(v___f_4153_, 12, v_inst_4125_);
lean_closure_set(v___f_4153_, 13, v_alts_4145_);
lean_closure_set(v___f_4153_, 14, v___f_4126_);
lean_closure_set(v___f_4153_, 15, v_onAlt_4127_);
lean_closure_set(v___f_4153_, 16, v___f_4128_);
lean_closure_set(v___f_4153_, 17, v_matcherApp_4116_);
lean_closure_set(v___f_4153_, 18, v___x_4151_);
lean_closure_set(v___f_4153_, 19, v___x_4152_);
lean_closure_set(v___f_4153_, 20, v___f_4130_);
lean_closure_set(v___f_4153_, 21, v___x_4131_);
lean_closure_set(v___f_4153_, 22, v___x_4132_);
lean_closure_set(v___f_4153_, 23, v_toMonadExceptOf_4133_);
lean_closure_set(v___f_4153_, 24, v___f_4134_);
lean_closure_set(v___f_4153_, 25, v___f_4135_);
lean_closure_set(v___f_4153_, 26, v_matcherLevels_4141_);
lean_closure_set(v___f_4153_, 27, v_motive_4143_);
lean_closure_set(v___f_4153_, 28, v_onParams_4136_);
lean_closure_set(v___f_4153_, 29, v_params_4142_);
if (v_isCasesOn_4147_ == 0)
{
lean_object* v___f_4154_; lean_object* v___f_4155_; lean_object* v___x_4156_; lean_object* v___x_4157_; 
v___f_4154_ = lean_alloc_closure((void*)(l_Lean_Meta_MatcherApp_transform___redArg___lam__61), 2, 1);
lean_closure_set(v___f_4154_, 0, v___f_4153_);
lean_inc_ref(v___f_4154_);
lean_inc(v_toBind_4120_);
lean_inc_ref(v_inst_4121_);
lean_inc(v_matcherName_4140_);
v___f_4155_ = lean_alloc_closure((void*)(l_Lean_Meta_MatcherApp_transform___redArg___lam__63___boxed), 8, 7);
lean_closure_set(v___f_4155_, 0, v_matcherName_4140_);
lean_closure_set(v___f_4155_, 1, v_inst_4121_);
lean_closure_set(v___f_4155_, 2, v_inst_4123_);
lean_closure_set(v___f_4155_, 3, v_toBind_4120_);
lean_closure_set(v___f_4155_, 4, v___f_4154_);
lean_closure_set(v___f_4155_, 5, v_toPure_4117_);
lean_closure_set(v___f_4155_, 6, v___f_4154_);
v___x_4156_ = l_Lean_Meta_getMatcherInfo_x3f___redArg(v_inst_4121_, v_inst_4137_, v_matcherName_4140_);
v___x_4157_ = lean_apply_4(v_toBind_4120_, lean_box(0), lean_box(0), v___x_4156_, v___f_4155_);
return v___x_4157_;
}
else
{
lean_object* v___f_4158_; lean_object* v___x_4159_; lean_object* v___x_4160_; lean_object* v___x_4161_; 
lean_dec(v_matcherName_4140_);
lean_dec_ref(v_inst_4137_);
lean_dec_ref(v_inst_4123_);
lean_dec_ref(v_inst_4121_);
v___f_4158_ = lean_alloc_closure((void*)(l_Lean_Meta_MatcherApp_transform___redArg___lam__61), 2, 1);
lean_closure_set(v___f_4158_, 0, v___f_4153_);
v___x_4159_ = lean_unsigned_to_nat(0u);
v___x_4160_ = lean_apply_2(v_toPure_4117_, lean_box(0), v___x_4159_);
v___x_4161_ = lean_apply_4(v_toBind_4120_, lean_box(0), lean_box(0), v___x_4160_, v___f_4158_);
return v___x_4161_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_MatcherApp_transform___redArg___lam__64___boxed(lean_object** _args){
lean_object* v_matcherApp_4162_ = _args[0];
lean_object* v_toPure_4163_ = _args[1];
lean_object* v_addEqualities_4164_ = _args[2];
lean_object* v_inst_4165_ = _args[3];
lean_object* v_toBind_4166_ = _args[4];
lean_object* v_inst_4167_ = _args[5];
lean_object* v_onMotive_4168_ = _args[6];
lean_object* v_inst_4169_ = _args[7];
lean_object* v_onRemaining_4170_ = _args[8];
lean_object* v_inst_4171_ = _args[9];
lean_object* v___f_4172_ = _args[10];
lean_object* v_onAlt_4173_ = _args[11];
lean_object* v___f_4174_ = _args[12];
lean_object* v_useSplitter_4175_ = _args[13];
lean_object* v___f_4176_ = _args[14];
lean_object* v___x_4177_ = _args[15];
lean_object* v___x_4178_ = _args[16];
lean_object* v_toMonadExceptOf_4179_ = _args[17];
lean_object* v___f_4180_ = _args[18];
lean_object* v___f_4181_ = _args[19];
lean_object* v_onParams_4182_ = _args[20];
lean_object* v_inst_4183_ = _args[21];
lean_object* v_____do__lift_4184_ = _args[22];
_start:
{
uint8_t v_addEqualities_boxed_4185_; uint8_t v_useSplitter_boxed_4186_; lean_object* v_res_4187_; 
v_addEqualities_boxed_4185_ = lean_unbox(v_addEqualities_4164_);
v_useSplitter_boxed_4186_ = lean_unbox(v_useSplitter_4175_);
v_res_4187_ = l_Lean_Meta_MatcherApp_transform___redArg___lam__64(v_matcherApp_4162_, v_toPure_4163_, v_addEqualities_boxed_4185_, v_inst_4165_, v_toBind_4166_, v_inst_4167_, v_onMotive_4168_, v_inst_4169_, v_onRemaining_4170_, v_inst_4171_, v___f_4172_, v_onAlt_4173_, v___f_4174_, v_useSplitter_boxed_4186_, v___f_4176_, v___x_4177_, v___x_4178_, v_toMonadExceptOf_4179_, v___f_4180_, v___f_4181_, v_onParams_4182_, v_inst_4183_, v_____do__lift_4184_);
return v_res_4187_;
}
}
static lean_object* _init_l_Lean_Meta_MatcherApp_transform___redArg___closed__0(void){
_start:
{
lean_object* v___x_4188_; 
v___x_4188_ = l_Subarray_empty___redArg();
return v___x_4188_;
}
}
static lean_object* _init_l_Lean_Meta_MatcherApp_transform___redArg___closed__1(void){
_start:
{
lean_object* v___x_4189_; lean_object* v___x_4190_; 
v___x_4189_ = lean_obj_once(&l_Lean_Meta_MatcherApp_transform___redArg___closed__0, &l_Lean_Meta_MatcherApp_transform___redArg___closed__0_once, _init_l_Lean_Meta_MatcherApp_transform___redArg___closed__0);
v___x_4190_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4190_, 0, v___x_4189_);
lean_ctor_set(v___x_4190_, 1, v___x_4189_);
return v___x_4190_;
}
}
static lean_object* _init_l_Lean_Meta_MatcherApp_transform___redArg___closed__2(void){
_start:
{
lean_object* v___x_4191_; lean_object* v___x_4192_; lean_object* v___x_4193_; 
v___x_4191_ = lean_obj_once(&l_Lean_Meta_MatcherApp_transform___redArg___closed__1, &l_Lean_Meta_MatcherApp_transform___redArg___closed__1_once, _init_l_Lean_Meta_MatcherApp_transform___redArg___closed__1);
v___x_4192_ = lean_obj_once(&l_Lean_Meta_MatcherApp_transform___redArg___closed__0, &l_Lean_Meta_MatcherApp_transform___redArg___closed__0_once, _init_l_Lean_Meta_MatcherApp_transform___redArg___closed__0);
v___x_4193_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4193_, 0, v___x_4192_);
lean_ctor_set(v___x_4193_, 1, v___x_4191_);
return v___x_4193_;
}
}
static lean_object* _init_l_Lean_Meta_MatcherApp_transform___redArg___closed__3(void){
_start:
{
lean_object* v___x_4194_; 
v___x_4194_ = l_Array_instInhabited___redArg();
return v___x_4194_;
}
}
static lean_object* _init_l_Lean_Meta_MatcherApp_transform___redArg___closed__4(void){
_start:
{
lean_object* v___x_4195_; lean_object* v___x_4196_; lean_object* v___x_4197_; 
v___x_4195_ = lean_obj_once(&l_Lean_Meta_MatcherApp_transform___redArg___closed__2, &l_Lean_Meta_MatcherApp_transform___redArg___closed__2_once, _init_l_Lean_Meta_MatcherApp_transform___redArg___closed__2);
v___x_4196_ = lean_obj_once(&l_Lean_Meta_MatcherApp_transform___redArg___closed__0, &l_Lean_Meta_MatcherApp_transform___redArg___closed__0_once, _init_l_Lean_Meta_MatcherApp_transform___redArg___closed__0);
v___x_4197_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4197_, 0, v___x_4196_);
lean_ctor_set(v___x_4197_, 1, v___x_4195_);
return v___x_4197_;
}
}
static lean_object* _init_l_Lean_Meta_MatcherApp_transform___redArg___closed__5(void){
_start:
{
lean_object* v___x_4198_; lean_object* v___x_4199_; lean_object* v___x_4200_; 
v___x_4198_ = lean_obj_once(&l_Lean_Meta_MatcherApp_transform___redArg___closed__4, &l_Lean_Meta_MatcherApp_transform___redArg___closed__4_once, _init_l_Lean_Meta_MatcherApp_transform___redArg___closed__4);
v___x_4199_ = lean_obj_once(&l_Lean_Meta_MatcherApp_transform___redArg___closed__0, &l_Lean_Meta_MatcherApp_transform___redArg___closed__0_once, _init_l_Lean_Meta_MatcherApp_transform___redArg___closed__0);
v___x_4200_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4200_, 0, v___x_4199_);
lean_ctor_set(v___x_4200_, 1, v___x_4198_);
return v___x_4200_;
}
}
static lean_object* _init_l_Lean_Meta_MatcherApp_transform___redArg___closed__6(void){
_start:
{
lean_object* v___x_4201_; lean_object* v___x_4202_; lean_object* v___x_4203_; 
v___x_4201_ = lean_obj_once(&l_Lean_Meta_MatcherApp_transform___redArg___closed__5, &l_Lean_Meta_MatcherApp_transform___redArg___closed__5_once, _init_l_Lean_Meta_MatcherApp_transform___redArg___closed__5);
v___x_4202_ = lean_obj_once(&l_Lean_Meta_MatcherApp_transform___redArg___closed__3, &l_Lean_Meta_MatcherApp_transform___redArg___closed__3_once, _init_l_Lean_Meta_MatcherApp_transform___redArg___closed__3);
v___x_4203_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4203_, 0, v___x_4202_);
lean_ctor_set(v___x_4203_, 1, v___x_4201_);
return v___x_4203_;
}
}
static lean_object* _init_l_Lean_Meta_MatcherApp_transform___redArg___closed__7(void){
_start:
{
lean_object* v___x_4204_; lean_object* v___x_4205_; 
v___x_4204_ = lean_obj_once(&l_Lean_Meta_MatcherApp_transform___redArg___closed__6, &l_Lean_Meta_MatcherApp_transform___redArg___closed__6_once, _init_l_Lean_Meta_MatcherApp_transform___redArg___closed__6);
v___x_4205_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4205_, 0, v___x_4204_);
return v___x_4205_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_MatcherApp_transform___redArg(lean_object* v_inst_4206_, lean_object* v_inst_4207_, lean_object* v_inst_4208_, lean_object* v_inst_4209_, lean_object* v_inst_4210_, lean_object* v_matcherApp_4211_, uint8_t v_useSplitter_4212_, uint8_t v_addEqualities_4213_, lean_object* v_onParams_4214_, lean_object* v_onMotive_4215_, lean_object* v_onAlt_4216_, lean_object* v_onRemaining_4217_){
_start:
{
lean_object* v_toApplicative_4218_; lean_object* v_toBind_4219_; lean_object* v_getEnv_4220_; lean_object* v_toPure_4221_; lean_object* v_toMonadExceptOf_4222_; lean_object* v___x_4223_; lean_object* v___x_4224_; lean_object* v___f_4225_; lean_object* v___f_4226_; lean_object* v___f_4227_; lean_object* v___x_4228_; lean_object* v___f_4229_; lean_object* v___f_4230_; lean_object* v___f_4231_; lean_object* v___x_4232_; lean_object* v___x_4233_; lean_object* v___x_4234_; lean_object* v___f_4235_; lean_object* v___x_4236_; 
v_toApplicative_4218_ = lean_ctor_get(v_inst_4208_, 0);
v_toBind_4219_ = lean_ctor_get(v_inst_4208_, 1);
lean_inc_n(v_toBind_4219_, 3);
v_getEnv_4220_ = lean_ctor_get(v_inst_4210_, 0);
lean_inc(v_getEnv_4220_);
v_toPure_4221_ = lean_ctor_get(v_toApplicative_4218_, 1);
lean_inc_n(v_toPure_4221_, 4);
v_toMonadExceptOf_4222_ = lean_ctor_get(v_inst_4209_, 0);
lean_inc_ref(v_toMonadExceptOf_4222_);
v___x_4223_ = lean_obj_once(&l_Lean_Meta_MatcherApp_transform___redArg___closed__7, &l_Lean_Meta_MatcherApp_transform___redArg___closed__7_once, _init_l_Lean_Meta_MatcherApp_transform___redArg___closed__7);
lean_inc_ref_n(v_inst_4208_, 4);
v___x_4224_ = l_instInhabitedOfMonad___redArg(v_inst_4208_, v___x_4223_);
lean_inc_ref(v_inst_4209_);
v___f_4225_ = lean_alloc_closure((void*)(l_Lean_Meta_MatcherApp_transform___redArg___lam__0___boxed), 3, 2);
lean_closure_set(v___f_4225_, 0, v_inst_4208_);
lean_closure_set(v___f_4225_, 1, v_inst_4209_);
lean_inc_n(v_inst_4206_, 2);
v___f_4226_ = lean_alloc_closure((void*)(l_Lean_Meta_MatcherApp_transform___redArg___lam__1___boxed), 2, 1);
lean_closure_set(v___f_4226_, 0, v_inst_4206_);
v___f_4227_ = lean_alloc_closure((void*)(l_Lean_Meta_MatcherApp_transform___redArg___lam__2___boxed), 4, 2);
lean_closure_set(v___f_4227_, 0, v_inst_4208_);
lean_closure_set(v___f_4227_, 1, v___f_4226_);
v___x_4228_ = l_Lean_instInhabitedExpr;
v___f_4229_ = lean_alloc_closure((void*)(l_Lean_Meta_MatcherApp_transform___redArg___lam__5), 6, 3);
lean_closure_set(v___f_4229_, 0, v_toPure_4221_);
lean_closure_set(v___f_4229_, 1, v_inst_4206_);
lean_closure_set(v___f_4229_, 2, v_toBind_4219_);
v___f_4230_ = lean_alloc_closure((void*)(l_Lean_Meta_MatcherApp_transform___redArg___lam__6), 2, 1);
lean_closure_set(v___f_4230_, 0, v_toPure_4221_);
v___f_4231_ = lean_alloc_closure((void*)(l_Lean_Meta_MatcherApp_transform___redArg___lam__7), 2, 1);
lean_closure_set(v___f_4231_, 0, v_toPure_4221_);
v___x_4232_ = l_instInhabitedOfMonad___redArg(v_inst_4208_, v___x_4228_);
v___x_4233_ = lean_box(v_addEqualities_4213_);
v___x_4234_ = lean_box(v_useSplitter_4212_);
v___f_4235_ = lean_alloc_closure((void*)(l_Lean_Meta_MatcherApp_transform___redArg___lam__64___boxed), 23, 22);
lean_closure_set(v___f_4235_, 0, v_matcherApp_4211_);
lean_closure_set(v___f_4235_, 1, v_toPure_4221_);
lean_closure_set(v___f_4235_, 2, v___x_4233_);
lean_closure_set(v___f_4235_, 3, v_inst_4206_);
lean_closure_set(v___f_4235_, 4, v_toBind_4219_);
lean_closure_set(v___f_4235_, 5, v_inst_4208_);
lean_closure_set(v___f_4235_, 6, v_onMotive_4215_);
lean_closure_set(v___f_4235_, 7, v_inst_4209_);
lean_closure_set(v___f_4235_, 8, v_onRemaining_4217_);
lean_closure_set(v___f_4235_, 9, v_inst_4207_);
lean_closure_set(v___f_4235_, 10, v___f_4231_);
lean_closure_set(v___f_4235_, 11, v_onAlt_4216_);
lean_closure_set(v___f_4235_, 12, v___f_4227_);
lean_closure_set(v___f_4235_, 13, v___x_4234_);
lean_closure_set(v___f_4235_, 14, v___f_4230_);
lean_closure_set(v___f_4235_, 15, v___x_4224_);
lean_closure_set(v___f_4235_, 16, v___x_4232_);
lean_closure_set(v___f_4235_, 17, v_toMonadExceptOf_4222_);
lean_closure_set(v___f_4235_, 18, v___f_4225_);
lean_closure_set(v___f_4235_, 19, v___f_4229_);
lean_closure_set(v___f_4235_, 20, v_onParams_4214_);
lean_closure_set(v___f_4235_, 21, v_inst_4210_);
v___x_4236_ = lean_apply_4(v_toBind_4219_, lean_box(0), lean_box(0), v_getEnv_4220_, v___f_4235_);
return v___x_4236_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_MatcherApp_transform___redArg___boxed(lean_object* v_inst_4237_, lean_object* v_inst_4238_, lean_object* v_inst_4239_, lean_object* v_inst_4240_, lean_object* v_inst_4241_, lean_object* v_matcherApp_4242_, lean_object* v_useSplitter_4243_, lean_object* v_addEqualities_4244_, lean_object* v_onParams_4245_, lean_object* v_onMotive_4246_, lean_object* v_onAlt_4247_, lean_object* v_onRemaining_4248_){
_start:
{
uint8_t v_useSplitter_boxed_4249_; uint8_t v_addEqualities_boxed_4250_; lean_object* v_res_4251_; 
v_useSplitter_boxed_4249_ = lean_unbox(v_useSplitter_4243_);
v_addEqualities_boxed_4250_ = lean_unbox(v_addEqualities_4244_);
v_res_4251_ = l_Lean_Meta_MatcherApp_transform___redArg(v_inst_4237_, v_inst_4238_, v_inst_4239_, v_inst_4240_, v_inst_4241_, v_matcherApp_4242_, v_useSplitter_boxed_4249_, v_addEqualities_boxed_4250_, v_onParams_4245_, v_onMotive_4246_, v_onAlt_4247_, v_onRemaining_4248_);
return v_res_4251_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_MatcherApp_transform(lean_object* v_n_4252_, lean_object* v_inst_4253_, lean_object* v_inst_4254_, lean_object* v_inst_4255_, lean_object* v_inst_4256_, lean_object* v_inst_4257_, lean_object* v_inst_4258_, lean_object* v_inst_4259_, lean_object* v_inst_4260_, lean_object* v_matcherApp_4261_, uint8_t v_useSplitter_4262_, uint8_t v_addEqualities_4263_, lean_object* v_onParams_4264_, lean_object* v_onMotive_4265_, lean_object* v_onAlt_4266_, lean_object* v_onRemaining_4267_){
_start:
{
lean_object* v___x_4268_; 
v___x_4268_ = l_Lean_Meta_MatcherApp_transform___redArg(v_inst_4253_, v_inst_4254_, v_inst_4255_, v_inst_4256_, v_inst_4257_, v_matcherApp_4261_, v_useSplitter_4262_, v_addEqualities_4263_, v_onParams_4264_, v_onMotive_4265_, v_onAlt_4266_, v_onRemaining_4267_);
return v___x_4268_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_MatcherApp_transform___boxed(lean_object* v_n_4269_, lean_object* v_inst_4270_, lean_object* v_inst_4271_, lean_object* v_inst_4272_, lean_object* v_inst_4273_, lean_object* v_inst_4274_, lean_object* v_inst_4275_, lean_object* v_inst_4276_, lean_object* v_inst_4277_, lean_object* v_matcherApp_4278_, lean_object* v_useSplitter_4279_, lean_object* v_addEqualities_4280_, lean_object* v_onParams_4281_, lean_object* v_onMotive_4282_, lean_object* v_onAlt_4283_, lean_object* v_onRemaining_4284_){
_start:
{
uint8_t v_useSplitter_boxed_4285_; uint8_t v_addEqualities_boxed_4286_; lean_object* v_res_4287_; 
v_useSplitter_boxed_4285_ = lean_unbox(v_useSplitter_4279_);
v_addEqualities_boxed_4286_ = lean_unbox(v_addEqualities_4280_);
v_res_4287_ = l_Lean_Meta_MatcherApp_transform(v_n_4269_, v_inst_4270_, v_inst_4271_, v_inst_4272_, v_inst_4273_, v_inst_4274_, v_inst_4275_, v_inst_4276_, v_inst_4277_, v_matcherApp_4278_, v_useSplitter_boxed_4285_, v_addEqualities_boxed_4286_, v_onParams_4281_, v_onMotive_4282_, v_onAlt_4283_, v_onRemaining_4284_);
lean_dec_ref(v_inst_4277_);
lean_dec(v_inst_4276_);
lean_dec_ref(v_inst_4275_);
return v_res_4287_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_MatcherApp_inferMatchType___lam__0(lean_object* v___y_4288_, lean_object* v___y_4289_, lean_object* v___y_4290_, lean_object* v___y_4291_, lean_object* v___y_4292_){
_start:
{
lean_object* v___x_4294_; 
v___x_4294_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4294_, 0, v___y_4288_);
return v___x_4294_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_MatcherApp_inferMatchType___lam__0___boxed(lean_object* v___y_4295_, lean_object* v___y_4296_, lean_object* v___y_4297_, lean_object* v___y_4298_, lean_object* v___y_4299_, lean_object* v___y_4300_){
_start:
{
lean_object* v_res_4301_; 
v_res_4301_ = l_Lean_Meta_MatcherApp_inferMatchType___lam__0(v___y_4295_, v___y_4296_, v___y_4297_, v___y_4298_, v___y_4299_);
lean_dec(v___y_4299_);
lean_dec_ref(v___y_4298_);
lean_dec(v___y_4297_);
lean_dec_ref(v___y_4296_);
return v_res_4301_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_MatcherApp_inferMatchType___lam__1(lean_object* v___y_4302_, lean_object* v___y_4303_, lean_object* v___y_4304_, lean_object* v___y_4305_, lean_object* v___y_4306_){
_start:
{
lean_object* v___x_4308_; 
v___x_4308_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4308_, 0, v___y_4302_);
return v___x_4308_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_MatcherApp_inferMatchType___lam__1___boxed(lean_object* v___y_4309_, lean_object* v___y_4310_, lean_object* v___y_4311_, lean_object* v___y_4312_, lean_object* v___y_4313_, lean_object* v___y_4314_){
_start:
{
lean_object* v_res_4315_; 
v_res_4315_ = l_Lean_Meta_MatcherApp_inferMatchType___lam__1(v___y_4309_, v___y_4310_, v___y_4311_, v___y_4312_, v___y_4313_);
lean_dec(v___y_4313_);
lean_dec_ref(v___y_4312_);
lean_dec(v___y_4311_);
lean_dec_ref(v___y_4310_);
return v_res_4315_;
}
}
LEAN_EXPORT uint8_t l_Lean_Option_get___at___00Lean_logAt___at___00Lean_log___at___00Lean_logInfo___at___00Lean_Meta_MatcherApp_inferMatchType_spec__0_spec__0_spec__1_spec__11(lean_object* v_opts_4316_, lean_object* v_opt_4317_){
_start:
{
lean_object* v_name_4318_; lean_object* v_defValue_4319_; lean_object* v_map_4320_; lean_object* v___x_4321_; 
v_name_4318_ = lean_ctor_get(v_opt_4317_, 0);
v_defValue_4319_ = lean_ctor_get(v_opt_4317_, 1);
v_map_4320_ = lean_ctor_get(v_opts_4316_, 0);
v___x_4321_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(v_map_4320_, v_name_4318_);
if (lean_obj_tag(v___x_4321_) == 0)
{
uint8_t v___x_4322_; 
v___x_4322_ = lean_unbox(v_defValue_4319_);
return v___x_4322_;
}
else
{
lean_object* v_val_4323_; 
v_val_4323_ = lean_ctor_get(v___x_4321_, 0);
lean_inc(v_val_4323_);
lean_dec_ref_known(v___x_4321_, 1);
if (lean_obj_tag(v_val_4323_) == 1)
{
uint8_t v_v_4324_; 
v_v_4324_ = lean_ctor_get_uint8(v_val_4323_, 0);
lean_dec_ref_known(v_val_4323_, 0);
return v_v_4324_;
}
else
{
uint8_t v___x_4325_; 
lean_dec(v_val_4323_);
v___x_4325_ = lean_unbox(v_defValue_4319_);
return v___x_4325_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00Lean_logAt___at___00Lean_log___at___00Lean_logInfo___at___00Lean_Meta_MatcherApp_inferMatchType_spec__0_spec__0_spec__1_spec__11___boxed(lean_object* v_opts_4326_, lean_object* v_opt_4327_){
_start:
{
uint8_t v_res_4328_; lean_object* v_r_4329_; 
v_res_4328_ = l_Lean_Option_get___at___00Lean_logAt___at___00Lean_log___at___00Lean_logInfo___at___00Lean_Meta_MatcherApp_inferMatchType_spec__0_spec__0_spec__1_spec__11(v_opts_4326_, v_opt_4327_);
lean_dec_ref(v_opt_4327_);
lean_dec_ref(v_opts_4326_);
v_r_4329_ = lean_box(v_res_4328_);
return v_r_4329_;
}
}
LEAN_EXPORT uint8_t l_Lean_logAt___at___00Lean_log___at___00Lean_logInfo___at___00Lean_Meta_MatcherApp_inferMatchType_spec__0_spec__0_spec__1___lam__0(uint8_t v_suppressElabErrors_4338_, lean_object* v_x_4339_){
_start:
{
if (lean_obj_tag(v_x_4339_) == 1)
{
lean_object* v_pre_4340_; 
v_pre_4340_ = lean_ctor_get(v_x_4339_, 0);
switch(lean_obj_tag(v_pre_4340_))
{
case 1:
{
lean_object* v_pre_4341_; 
v_pre_4341_ = lean_ctor_get(v_pre_4340_, 0);
switch(lean_obj_tag(v_pre_4341_))
{
case 0:
{
lean_object* v_str_4342_; lean_object* v_str_4343_; lean_object* v___x_4344_; uint8_t v___x_4345_; 
v_str_4342_ = lean_ctor_get(v_x_4339_, 1);
v_str_4343_ = lean_ctor_get(v_pre_4340_, 1);
v___x_4344_ = ((lean_object*)(l_Lean_logAt___at___00Lean_log___at___00Lean_logInfo___at___00Lean_Meta_MatcherApp_inferMatchType_spec__0_spec__0_spec__1___lam__0___closed__0));
v___x_4345_ = lean_string_dec_eq(v_str_4343_, v___x_4344_);
if (v___x_4345_ == 0)
{
lean_object* v___x_4346_; uint8_t v___x_4347_; 
v___x_4346_ = ((lean_object*)(l_Lean_logAt___at___00Lean_log___at___00Lean_logInfo___at___00Lean_Meta_MatcherApp_inferMatchType_spec__0_spec__0_spec__1___lam__0___closed__1));
v___x_4347_ = lean_string_dec_eq(v_str_4343_, v___x_4346_);
if (v___x_4347_ == 0)
{
return v___x_4347_;
}
else
{
lean_object* v___x_4348_; uint8_t v___x_4349_; 
v___x_4348_ = ((lean_object*)(l_Lean_logAt___at___00Lean_log___at___00Lean_logInfo___at___00Lean_Meta_MatcherApp_inferMatchType_spec__0_spec__0_spec__1___lam__0___closed__2));
v___x_4349_ = lean_string_dec_eq(v_str_4342_, v___x_4348_);
if (v___x_4349_ == 0)
{
return v___x_4349_;
}
else
{
return v_suppressElabErrors_4338_;
}
}
}
else
{
lean_object* v___x_4350_; uint8_t v___x_4351_; 
v___x_4350_ = ((lean_object*)(l_Lean_logAt___at___00Lean_log___at___00Lean_logInfo___at___00Lean_Meta_MatcherApp_inferMatchType_spec__0_spec__0_spec__1___lam__0___closed__3));
v___x_4351_ = lean_string_dec_eq(v_str_4342_, v___x_4350_);
if (v___x_4351_ == 0)
{
return v___x_4351_;
}
else
{
return v_suppressElabErrors_4338_;
}
}
}
case 1:
{
lean_object* v_pre_4352_; 
v_pre_4352_ = lean_ctor_get(v_pre_4341_, 0);
if (lean_obj_tag(v_pre_4352_) == 0)
{
lean_object* v_str_4353_; lean_object* v_str_4354_; lean_object* v_str_4355_; lean_object* v___x_4356_; uint8_t v___x_4357_; 
v_str_4353_ = lean_ctor_get(v_x_4339_, 1);
v_str_4354_ = lean_ctor_get(v_pre_4340_, 1);
v_str_4355_ = lean_ctor_get(v_pre_4341_, 1);
v___x_4356_ = ((lean_object*)(l_Lean_logAt___at___00Lean_log___at___00Lean_logInfo___at___00Lean_Meta_MatcherApp_inferMatchType_spec__0_spec__0_spec__1___lam__0___closed__4));
v___x_4357_ = lean_string_dec_eq(v_str_4355_, v___x_4356_);
if (v___x_4357_ == 0)
{
return v___x_4357_;
}
else
{
lean_object* v___x_4358_; uint8_t v___x_4359_; 
v___x_4358_ = ((lean_object*)(l_Lean_logAt___at___00Lean_log___at___00Lean_logInfo___at___00Lean_Meta_MatcherApp_inferMatchType_spec__0_spec__0_spec__1___lam__0___closed__5));
v___x_4359_ = lean_string_dec_eq(v_str_4354_, v___x_4358_);
if (v___x_4359_ == 0)
{
return v___x_4359_;
}
else
{
lean_object* v___x_4360_; uint8_t v___x_4361_; 
v___x_4360_ = ((lean_object*)(l_Lean_logAt___at___00Lean_log___at___00Lean_logInfo___at___00Lean_Meta_MatcherApp_inferMatchType_spec__0_spec__0_spec__1___lam__0___closed__6));
v___x_4361_ = lean_string_dec_eq(v_str_4353_, v___x_4360_);
if (v___x_4361_ == 0)
{
return v___x_4361_;
}
else
{
return v_suppressElabErrors_4338_;
}
}
}
}
else
{
uint8_t v___x_4362_; 
v___x_4362_ = 0;
return v___x_4362_;
}
}
default: 
{
uint8_t v___x_4363_; 
v___x_4363_ = 0;
return v___x_4363_;
}
}
}
case 0:
{
lean_object* v_str_4364_; lean_object* v___x_4365_; uint8_t v___x_4366_; 
v_str_4364_ = lean_ctor_get(v_x_4339_, 1);
v___x_4365_ = ((lean_object*)(l_Lean_logAt___at___00Lean_log___at___00Lean_logInfo___at___00Lean_Meta_MatcherApp_inferMatchType_spec__0_spec__0_spec__1___lam__0___closed__7));
v___x_4366_ = lean_string_dec_eq(v_str_4364_, v___x_4365_);
if (v___x_4366_ == 0)
{
return v___x_4366_;
}
else
{
return v_suppressElabErrors_4338_;
}
}
default: 
{
uint8_t v___x_4367_; 
v___x_4367_ = 0;
return v___x_4367_;
}
}
}
else
{
uint8_t v___x_4368_; 
v___x_4368_ = 0;
return v___x_4368_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_logAt___at___00Lean_log___at___00Lean_logInfo___at___00Lean_Meta_MatcherApp_inferMatchType_spec__0_spec__0_spec__1___lam__0___boxed(lean_object* v_suppressElabErrors_4369_, lean_object* v_x_4370_){
_start:
{
uint8_t v_suppressElabErrors_boxed_4371_; uint8_t v_res_4372_; lean_object* v_r_4373_; 
v_suppressElabErrors_boxed_4371_ = lean_unbox(v_suppressElabErrors_4369_);
v_res_4372_ = l_Lean_logAt___at___00Lean_log___at___00Lean_logInfo___at___00Lean_Meta_MatcherApp_inferMatchType_spec__0_spec__0_spec__1___lam__0(v_suppressElabErrors_boxed_4371_, v_x_4370_);
lean_dec(v_x_4370_);
v_r_4373_ = lean_box(v_res_4372_);
return v_r_4373_;
}
}
LEAN_EXPORT lean_object* l_Lean_logAt___at___00Lean_log___at___00Lean_logInfo___at___00Lean_Meta_MatcherApp_inferMatchType_spec__0_spec__0_spec__1(lean_object* v_ref_4375_, lean_object* v_msgData_4376_, uint8_t v_severity_4377_, uint8_t v_isSilent_4378_, lean_object* v___y_4379_, lean_object* v___y_4380_, lean_object* v___y_4381_, lean_object* v___y_4382_){
_start:
{
uint8_t v___y_4385_; lean_object* v___y_4386_; uint8_t v___y_4387_; lean_object* v___y_4388_; lean_object* v___y_4389_; lean_object* v___y_4390_; lean_object* v___y_4391_; lean_object* v_toCold_4392_; lean_object* v___y_4393_; lean_object* v___y_4422_; lean_object* v___y_4423_; lean_object* v___y_4424_; uint8_t v___y_4425_; uint8_t v___y_4426_; lean_object* v___y_4427_; uint8_t v___y_4428_; lean_object* v___y_4429_; lean_object* v___y_4449_; lean_object* v___y_4450_; uint8_t v___y_4451_; uint8_t v___y_4452_; lean_object* v___y_4453_; uint8_t v___y_4454_; lean_object* v___y_4455_; uint8_t v___y_4459_; uint8_t v___y_4460_; uint8_t v___x_4470_; uint8_t v___y_4472_; uint8_t v___x_4478_; 
v___x_4470_ = 2;
v___x_4478_ = l_Lean_instBEqMessageSeverity_beq(v_severity_4377_, v___x_4470_);
if (v___x_4478_ == 0)
{
v___y_4472_ = v___x_4478_;
goto v___jp_4471_;
}
else
{
uint8_t v___x_4479_; 
lean_inc_ref(v_msgData_4376_);
v___x_4479_ = l_Lean_MessageData_hasSyntheticSorry(v_msgData_4376_);
if (v___x_4479_ == 0)
{
v___y_4472_ = v___x_4479_;
goto v___jp_4471_;
}
else
{
lean_object* v___x_4480_; lean_object* v___x_4481_; 
lean_dec_ref(v_msgData_4376_);
v___x_4480_ = lean_box(0);
v___x_4481_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4481_, 0, v___x_4480_);
return v___x_4481_;
}
}
v___jp_4384_:
{
lean_object* v_currNamespace_4394_; lean_object* v_openDecls_4395_; lean_object* v___x_4396_; lean_object* v___x_4397_; lean_object* v___x_4398_; lean_object* v___x_4399_; lean_object* v_env_4400_; lean_object* v_nextMacroScope_4401_; lean_object* v_ngen_4402_; lean_object* v_auxDeclNGen_4403_; lean_object* v_traceState_4404_; lean_object* v_cache_4405_; lean_object* v_recordedDeps_4406_; lean_object* v_messages_4407_; lean_object* v_infoState_4408_; lean_object* v_snapshotTasks_4409_; lean_object* v___x_4411_; uint8_t v_isShared_4412_; uint8_t v_isSharedCheck_4420_; 
v_currNamespace_4394_ = lean_ctor_get(v_toCold_4392_, 4);
v_openDecls_4395_ = lean_ctor_get(v_toCold_4392_, 5);
lean_inc(v_openDecls_4395_);
lean_inc(v_currNamespace_4394_);
v___x_4396_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4396_, 0, v_currNamespace_4394_);
lean_ctor_set(v___x_4396_, 1, v_openDecls_4395_);
v___x_4397_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_4397_, 0, v___x_4396_);
lean_ctor_set(v___x_4397_, 1, v___y_4389_);
lean_inc_ref(v___y_4386_);
lean_inc_ref(v___y_4388_);
v___x_4398_ = lean_alloc_ctor(0, 5, 3);
lean_ctor_set(v___x_4398_, 0, v___y_4388_);
lean_ctor_set(v___x_4398_, 1, v___y_4390_);
lean_ctor_set(v___x_4398_, 2, v___y_4391_);
lean_ctor_set(v___x_4398_, 3, v___y_4386_);
lean_ctor_set(v___x_4398_, 4, v___x_4397_);
lean_ctor_set_uint8(v___x_4398_, sizeof(void*)*5, v___y_4387_);
lean_ctor_set_uint8(v___x_4398_, sizeof(void*)*5 + 1, v___y_4385_);
lean_ctor_set_uint8(v___x_4398_, sizeof(void*)*5 + 2, v_isSilent_4378_);
v___x_4399_ = lean_st_ref_take(v___y_4393_);
v_env_4400_ = lean_ctor_get(v___x_4399_, 0);
v_nextMacroScope_4401_ = lean_ctor_get(v___x_4399_, 1);
v_ngen_4402_ = lean_ctor_get(v___x_4399_, 2);
v_auxDeclNGen_4403_ = lean_ctor_get(v___x_4399_, 3);
v_traceState_4404_ = lean_ctor_get(v___x_4399_, 4);
v_cache_4405_ = lean_ctor_get(v___x_4399_, 5);
v_recordedDeps_4406_ = lean_ctor_get(v___x_4399_, 6);
v_messages_4407_ = lean_ctor_get(v___x_4399_, 7);
v_infoState_4408_ = lean_ctor_get(v___x_4399_, 8);
v_snapshotTasks_4409_ = lean_ctor_get(v___x_4399_, 9);
v_isSharedCheck_4420_ = !lean_is_exclusive(v___x_4399_);
if (v_isSharedCheck_4420_ == 0)
{
v___x_4411_ = v___x_4399_;
v_isShared_4412_ = v_isSharedCheck_4420_;
goto v_resetjp_4410_;
}
else
{
lean_inc(v_snapshotTasks_4409_);
lean_inc(v_infoState_4408_);
lean_inc(v_messages_4407_);
lean_inc(v_recordedDeps_4406_);
lean_inc(v_cache_4405_);
lean_inc(v_traceState_4404_);
lean_inc(v_auxDeclNGen_4403_);
lean_inc(v_ngen_4402_);
lean_inc(v_nextMacroScope_4401_);
lean_inc(v_env_4400_);
lean_dec(v___x_4399_);
v___x_4411_ = lean_box(0);
v_isShared_4412_ = v_isSharedCheck_4420_;
goto v_resetjp_4410_;
}
v_resetjp_4410_:
{
lean_object* v___x_4413_; lean_object* v___x_4414_; lean_object* v___x_4416_; 
v___x_4413_ = lean_box(0);
v___x_4414_ = l_Lean_MessageLog_add(v___x_4398_, v_messages_4407_);
if (v_isShared_4412_ == 0)
{
lean_ctor_set(v___x_4411_, 7, v___x_4414_);
v___x_4416_ = v___x_4411_;
goto v_reusejp_4415_;
}
else
{
lean_object* v_reuseFailAlloc_4419_; 
v_reuseFailAlloc_4419_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_4419_, 0, v_env_4400_);
lean_ctor_set(v_reuseFailAlloc_4419_, 1, v_nextMacroScope_4401_);
lean_ctor_set(v_reuseFailAlloc_4419_, 2, v_ngen_4402_);
lean_ctor_set(v_reuseFailAlloc_4419_, 3, v_auxDeclNGen_4403_);
lean_ctor_set(v_reuseFailAlloc_4419_, 4, v_traceState_4404_);
lean_ctor_set(v_reuseFailAlloc_4419_, 5, v_cache_4405_);
lean_ctor_set(v_reuseFailAlloc_4419_, 6, v_recordedDeps_4406_);
lean_ctor_set(v_reuseFailAlloc_4419_, 7, v___x_4414_);
lean_ctor_set(v_reuseFailAlloc_4419_, 8, v_infoState_4408_);
lean_ctor_set(v_reuseFailAlloc_4419_, 9, v_snapshotTasks_4409_);
v___x_4416_ = v_reuseFailAlloc_4419_;
goto v_reusejp_4415_;
}
v_reusejp_4415_:
{
lean_object* v___x_4417_; lean_object* v___x_4418_; 
v___x_4417_ = lean_st_ref_put(v___y_4393_, v___x_4416_);
v___x_4418_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4418_, 0, v___x_4413_);
return v___x_4418_;
}
}
}
v___jp_4421_:
{
lean_object* v_fileName_4430_; lean_object* v_fileMap_4431_; lean_object* v___x_4432_; lean_object* v___x_4433_; lean_object* v_a_4434_; lean_object* v___x_4436_; uint8_t v_isShared_4437_; uint8_t v_isSharedCheck_4447_; 
v_fileName_4430_ = lean_ctor_get(v___y_4427_, 0);
v_fileMap_4431_ = lean_ctor_get(v___y_4427_, 1);
v___x_4432_ = l___private_Lean_Log_0__Lean_MessageData_appendDescriptionWidgetIfNamed(v_msgData_4376_);
v___x_4433_ = l_Lean_addMessageContextFull___at___00Lean_throwError___at___00__private_Lean_Meta_Match_MatcherApp_Transform_0__Lean_Meta_MatcherApp_updateAlts_spec__0_spec__0(v___x_4432_, v___y_4379_, v___y_4380_, v___y_4381_, v___y_4382_);
v_a_4434_ = lean_ctor_get(v___x_4433_, 0);
v_isSharedCheck_4447_ = !lean_is_exclusive(v___x_4433_);
if (v_isSharedCheck_4447_ == 0)
{
v___x_4436_ = v___x_4433_;
v_isShared_4437_ = v_isSharedCheck_4447_;
goto v_resetjp_4435_;
}
else
{
lean_inc(v_a_4434_);
lean_dec(v___x_4433_);
v___x_4436_ = lean_box(0);
v_isShared_4437_ = v_isSharedCheck_4447_;
goto v_resetjp_4435_;
}
v_resetjp_4435_:
{
lean_object* v___x_4438_; lean_object* v___x_4439_; lean_object* v___x_4440_; lean_object* v___x_4441_; 
lean_inc_ref_n(v_fileMap_4431_, 2);
v___x_4438_ = l_Lean_FileMap_toPosition(v_fileMap_4431_, v___y_4424_);
lean_dec(v___y_4424_);
v___x_4439_ = l_Lean_FileMap_toPosition(v_fileMap_4431_, v___y_4429_);
lean_dec(v___y_4429_);
v___x_4440_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4440_, 0, v___x_4439_);
v___x_4441_ = ((lean_object*)(l_Lean_logAt___at___00Lean_log___at___00Lean_logInfo___at___00Lean_Meta_MatcherApp_inferMatchType_spec__0_spec__0_spec__1___closed__0));
if (v___y_4428_ == 0)
{
lean_del_object(v___x_4436_);
lean_dec_ref(v___y_4422_);
v___y_4385_ = v___y_4425_;
v___y_4386_ = v___x_4441_;
v___y_4387_ = v___y_4426_;
v___y_4388_ = v_fileName_4430_;
v___y_4389_ = v_a_4434_;
v___y_4390_ = v___x_4438_;
v___y_4391_ = v___x_4440_;
v_toCold_4392_ = v___y_4423_;
v___y_4393_ = v___y_4382_;
goto v___jp_4384_;
}
else
{
uint8_t v___x_4442_; 
lean_inc(v_a_4434_);
v___x_4442_ = l_Lean_MessageData_hasTag(v___y_4422_, v_a_4434_);
if (v___x_4442_ == 0)
{
lean_object* v___x_4443_; lean_object* v___x_4445_; 
lean_dec_ref_known(v___x_4440_, 1);
lean_dec_ref(v___x_4438_);
lean_dec(v_a_4434_);
v___x_4443_ = lean_box(0);
if (v_isShared_4437_ == 0)
{
lean_ctor_set(v___x_4436_, 0, v___x_4443_);
v___x_4445_ = v___x_4436_;
goto v_reusejp_4444_;
}
else
{
lean_object* v_reuseFailAlloc_4446_; 
v_reuseFailAlloc_4446_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4446_, 0, v___x_4443_);
v___x_4445_ = v_reuseFailAlloc_4446_;
goto v_reusejp_4444_;
}
v_reusejp_4444_:
{
return v___x_4445_;
}
}
else
{
lean_del_object(v___x_4436_);
v___y_4385_ = v___y_4425_;
v___y_4386_ = v___x_4441_;
v___y_4387_ = v___y_4426_;
v___y_4388_ = v_fileName_4430_;
v___y_4389_ = v_a_4434_;
v___y_4390_ = v___x_4438_;
v___y_4391_ = v___x_4440_;
v_toCold_4392_ = v___y_4423_;
v___y_4393_ = v___y_4382_;
goto v___jp_4384_;
}
}
}
}
v___jp_4448_:
{
lean_object* v___x_4456_; 
v___x_4456_ = l_Lean_Syntax_getTailPos_x3f(v___y_4453_, v___y_4454_);
lean_dec(v___y_4453_);
if (lean_obj_tag(v___x_4456_) == 0)
{
lean_inc(v___y_4455_);
v___y_4422_ = v___y_4449_;
v___y_4423_ = v___y_4450_;
v___y_4424_ = v___y_4455_;
v___y_4425_ = v___y_4452_;
v___y_4426_ = v___y_4454_;
v___y_4427_ = v___y_4450_;
v___y_4428_ = v___y_4451_;
v___y_4429_ = v___y_4455_;
goto v___jp_4421_;
}
else
{
lean_object* v_val_4457_; 
v_val_4457_ = lean_ctor_get(v___x_4456_, 0);
lean_inc(v_val_4457_);
lean_dec_ref_known(v___x_4456_, 1);
v___y_4422_ = v___y_4449_;
v___y_4423_ = v___y_4450_;
v___y_4424_ = v___y_4455_;
v___y_4425_ = v___y_4452_;
v___y_4426_ = v___y_4454_;
v___y_4427_ = v___y_4450_;
v___y_4428_ = v___y_4451_;
v___y_4429_ = v_val_4457_;
goto v___jp_4421_;
}
}
v___jp_4458_:
{
lean_object* v_toCold_4461_; lean_object* v_ref_4462_; uint8_t v_suppressElabErrors_4463_; lean_object* v___x_4464_; lean_object* v___f_4465_; lean_object* v_ref_4466_; lean_object* v___x_4467_; 
v_toCold_4461_ = lean_ctor_get(v___y_4381_, 0);
v_ref_4462_ = lean_ctor_get(v___y_4381_, 2);
v_suppressElabErrors_4463_ = lean_ctor_get_uint8(v___y_4381_, sizeof(void*)*3 + 2);
v___x_4464_ = lean_box(v_suppressElabErrors_4463_);
v___f_4465_ = lean_alloc_closure((void*)(l_Lean_logAt___at___00Lean_log___at___00Lean_logInfo___at___00Lean_Meta_MatcherApp_inferMatchType_spec__0_spec__0_spec__1___lam__0___boxed), 2, 1);
lean_closure_set(v___f_4465_, 0, v___x_4464_);
v_ref_4466_ = l_Lean_replaceRef(v_ref_4375_, v_ref_4462_);
v___x_4467_ = l_Lean_Syntax_getPos_x3f(v_ref_4466_, v___y_4459_);
if (lean_obj_tag(v___x_4467_) == 0)
{
lean_object* v___x_4468_; 
v___x_4468_ = lean_unsigned_to_nat(0u);
v___y_4449_ = v___f_4465_;
v___y_4450_ = v_toCold_4461_;
v___y_4451_ = v_suppressElabErrors_4463_;
v___y_4452_ = v___y_4460_;
v___y_4453_ = v_ref_4466_;
v___y_4454_ = v___y_4459_;
v___y_4455_ = v___x_4468_;
goto v___jp_4448_;
}
else
{
lean_object* v_val_4469_; 
v_val_4469_ = lean_ctor_get(v___x_4467_, 0);
lean_inc(v_val_4469_);
lean_dec_ref_known(v___x_4467_, 1);
v___y_4449_ = v___f_4465_;
v___y_4450_ = v_toCold_4461_;
v___y_4451_ = v_suppressElabErrors_4463_;
v___y_4452_ = v___y_4460_;
v___y_4453_ = v_ref_4466_;
v___y_4454_ = v___y_4459_;
v___y_4455_ = v_val_4469_;
goto v___jp_4448_;
}
}
v___jp_4471_:
{
uint8_t v___x_4473_; uint8_t v___x_4474_; 
v___x_4473_ = 1;
v___x_4474_ = l_Lean_instBEqMessageSeverity_beq(v_severity_4377_, v___x_4473_);
if (v___x_4474_ == 0)
{
v___y_4459_ = v___y_4472_;
v___y_4460_ = v_severity_4377_;
goto v___jp_4458_;
}
else
{
lean_object* v___x_4475_; lean_object* v___x_4476_; uint8_t v___x_4477_; 
v___x_4475_ = l_Lean_Core_instMonadOptionsCoreM_checkedOptions(v___y_4381_);
v___x_4476_ = l_Lean_warningAsError;
v___x_4477_ = l_Lean_Option_get___at___00Lean_logAt___at___00Lean_log___at___00Lean_logInfo___at___00Lean_Meta_MatcherApp_inferMatchType_spec__0_spec__0_spec__1_spec__11(v___x_4475_, v___x_4476_);
lean_dec_ref(v___x_4475_);
if (v___x_4477_ == 0)
{
v___y_4459_ = v___y_4472_;
v___y_4460_ = v_severity_4377_;
goto v___jp_4458_;
}
else
{
v___y_4459_ = v___y_4472_;
v___y_4460_ = v___x_4470_;
goto v___jp_4458_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_logAt___at___00Lean_log___at___00Lean_logInfo___at___00Lean_Meta_MatcherApp_inferMatchType_spec__0_spec__0_spec__1___boxed(lean_object* v_ref_4482_, lean_object* v_msgData_4483_, lean_object* v_severity_4484_, lean_object* v_isSilent_4485_, lean_object* v___y_4486_, lean_object* v___y_4487_, lean_object* v___y_4488_, lean_object* v___y_4489_, lean_object* v___y_4490_){
_start:
{
uint8_t v_severity_boxed_4491_; uint8_t v_isSilent_boxed_4492_; lean_object* v_res_4493_; 
v_severity_boxed_4491_ = lean_unbox(v_severity_4484_);
v_isSilent_boxed_4492_ = lean_unbox(v_isSilent_4485_);
v_res_4493_ = l_Lean_logAt___at___00Lean_log___at___00Lean_logInfo___at___00Lean_Meta_MatcherApp_inferMatchType_spec__0_spec__0_spec__1(v_ref_4482_, v_msgData_4483_, v_severity_boxed_4491_, v_isSilent_boxed_4492_, v___y_4486_, v___y_4487_, v___y_4488_, v___y_4489_);
lean_dec(v___y_4489_);
lean_dec_ref(v___y_4488_);
lean_dec(v___y_4487_);
lean_dec_ref(v___y_4486_);
lean_dec(v_ref_4482_);
return v_res_4493_;
}
}
LEAN_EXPORT lean_object* l_Lean_log___at___00Lean_logInfo___at___00Lean_Meta_MatcherApp_inferMatchType_spec__0_spec__0(lean_object* v_msgData_4494_, uint8_t v_severity_4495_, uint8_t v_isSilent_4496_, lean_object* v___y_4497_, lean_object* v___y_4498_, lean_object* v___y_4499_, lean_object* v___y_4500_){
_start:
{
lean_object* v_ref_4502_; lean_object* v___x_4503_; 
v_ref_4502_ = lean_ctor_get(v___y_4499_, 2);
v___x_4503_ = l_Lean_logAt___at___00Lean_log___at___00Lean_logInfo___at___00Lean_Meta_MatcherApp_inferMatchType_spec__0_spec__0_spec__1(v_ref_4502_, v_msgData_4494_, v_severity_4495_, v_isSilent_4496_, v___y_4497_, v___y_4498_, v___y_4499_, v___y_4500_);
return v___x_4503_;
}
}
LEAN_EXPORT lean_object* l_Lean_log___at___00Lean_logInfo___at___00Lean_Meta_MatcherApp_inferMatchType_spec__0_spec__0___boxed(lean_object* v_msgData_4504_, lean_object* v_severity_4505_, lean_object* v_isSilent_4506_, lean_object* v___y_4507_, lean_object* v___y_4508_, lean_object* v___y_4509_, lean_object* v___y_4510_, lean_object* v___y_4511_){
_start:
{
uint8_t v_severity_boxed_4512_; uint8_t v_isSilent_boxed_4513_; lean_object* v_res_4514_; 
v_severity_boxed_4512_ = lean_unbox(v_severity_4505_);
v_isSilent_boxed_4513_ = lean_unbox(v_isSilent_4506_);
v_res_4514_ = l_Lean_log___at___00Lean_logInfo___at___00Lean_Meta_MatcherApp_inferMatchType_spec__0_spec__0(v_msgData_4504_, v_severity_boxed_4512_, v_isSilent_boxed_4513_, v___y_4507_, v___y_4508_, v___y_4509_, v___y_4510_);
lean_dec(v___y_4510_);
lean_dec_ref(v___y_4509_);
lean_dec(v___y_4508_);
lean_dec_ref(v___y_4507_);
return v_res_4514_;
}
}
LEAN_EXPORT lean_object* l_Lean_logInfo___at___00Lean_Meta_MatcherApp_inferMatchType_spec__0(lean_object* v_msgData_4515_, lean_object* v___y_4516_, lean_object* v___y_4517_, lean_object* v___y_4518_, lean_object* v___y_4519_){
_start:
{
uint8_t v___x_4521_; uint8_t v___x_4522_; lean_object* v___x_4523_; 
v___x_4521_ = 0;
v___x_4522_ = 0;
v___x_4523_ = l_Lean_log___at___00Lean_logInfo___at___00Lean_Meta_MatcherApp_inferMatchType_spec__0_spec__0(v_msgData_4515_, v___x_4521_, v___x_4522_, v___y_4516_, v___y_4517_, v___y_4518_, v___y_4519_);
return v___x_4523_;
}
}
LEAN_EXPORT lean_object* l_Lean_logInfo___at___00Lean_Meta_MatcherApp_inferMatchType_spec__0___boxed(lean_object* v_msgData_4524_, lean_object* v___y_4525_, lean_object* v___y_4526_, lean_object* v___y_4527_, lean_object* v___y_4528_, lean_object* v___y_4529_){
_start:
{
lean_object* v_res_4530_; 
v_res_4530_ = l_Lean_logInfo___at___00Lean_Meta_MatcherApp_inferMatchType_spec__0(v_msgData_4524_, v___y_4525_, v___y_4526_, v___y_4527_, v___y_4528_);
lean_dec(v___y_4528_);
lean_dec_ref(v___y_4527_);
lean_dec(v___y_4526_);
lean_dec_ref(v___y_4525_);
return v_res_4530_;
}
}
static lean_object* _init_l_Lean_Meta_MatcherApp_inferMatchType___lam__2___closed__1(void){
_start:
{
lean_object* v___x_4532_; lean_object* v___x_4533_; 
v___x_4532_ = ((lean_object*)(l_Lean_Meta_MatcherApp_inferMatchType___lam__2___closed__0));
v___x_4533_ = l_Lean_stringToMessageData(v___x_4532_);
return v___x_4533_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_MatcherApp_inferMatchType___lam__2(uint8_t v___x_4534_, lean_object* v___altIdx_4535_, lean_object* v_expAltType_4536_, lean_object* v___altFVars_4537_, lean_object* v_alt_4538_, lean_object* v___y_4539_, lean_object* v___y_4540_, lean_object* v___y_4541_, lean_object* v___y_4542_){
_start:
{
lean_object* v___x_4544_; 
lean_inc(v___y_4542_);
lean_inc_ref(v___y_4541_);
lean_inc(v___y_4540_);
lean_inc_ref(v___y_4539_);
lean_inc_ref(v_alt_4538_);
v___x_4544_ = lean_infer_type(v_alt_4538_, v___y_4539_, v___y_4540_, v___y_4541_, v___y_4542_);
if (lean_obj_tag(v___x_4544_) == 0)
{
lean_object* v_a_4545_; lean_object* v___x_4546_; 
v_a_4545_ = lean_ctor_get(v___x_4544_, 0);
lean_inc(v_a_4545_);
lean_dec_ref_known(v___x_4544_, 1);
v___x_4546_ = l_Lean_Meta_mkEq(v_expAltType_4536_, v_a_4545_, v___y_4539_, v___y_4540_, v___y_4541_, v___y_4542_);
if (lean_obj_tag(v___x_4546_) == 0)
{
lean_object* v_a_4547_; lean_object* v___x_4548_; lean_object* v___x_4549_; 
v_a_4547_ = lean_ctor_get(v___x_4546_, 0);
lean_inc(v_a_4547_);
lean_dec_ref_known(v___x_4546_, 1);
v___x_4548_ = lean_box(0);
v___x_4549_ = l_Lean_Meta_mkFreshExprSyntheticOpaqueMVar(v_a_4547_, v___x_4548_, v___y_4539_, v___y_4540_, v___y_4541_, v___y_4542_);
if (lean_obj_tag(v___x_4549_) == 0)
{
lean_object* v_a_4550_; lean_object* v___x_4552_; uint8_t v_isShared_4553_; uint8_t v_isSharedCheck_4604_; 
v_a_4550_ = lean_ctor_get(v___x_4549_, 0);
v_isSharedCheck_4604_ = !lean_is_exclusive(v___x_4549_);
if (v_isSharedCheck_4604_ == 0)
{
v___x_4552_ = v___x_4549_;
v_isShared_4553_ = v_isSharedCheck_4604_;
goto v_resetjp_4551_;
}
else
{
lean_inc(v_a_4550_);
lean_dec(v___x_4549_);
v___x_4552_ = lean_box(0);
v_isShared_4553_ = v_isSharedCheck_4604_;
goto v_resetjp_4551_;
}
v_resetjp_4551_:
{
lean_object* v___x_4554_; lean_object* v___x_4555_; 
v___x_4554_ = l_Lean_Expr_mvarId_x21(v_a_4550_);
v___x_4555_ = l_Lean_Meta_Split_simpMatchTarget(v___x_4554_, v___y_4539_, v___y_4540_, v___y_4541_, v___y_4542_);
if (lean_obj_tag(v___x_4555_) == 0)
{
lean_object* v_a_4556_; lean_object* v___x_4557_; 
v_a_4556_ = lean_ctor_get(v___x_4555_, 0);
lean_inc_n(v_a_4556_, 2);
lean_dec_ref_known(v___x_4555_, 1);
v___x_4557_ = l_Lean_MVarId_refl(v_a_4556_, v___x_4534_, v___y_4539_, v___y_4540_, v___y_4541_, v___y_4542_);
if (lean_obj_tag(v___x_4557_) == 0)
{
lean_object* v___x_4558_; 
lean_dec_ref_known(v___x_4557_, 1);
lean_dec(v_a_4556_);
lean_del_object(v___x_4552_);
v___x_4558_ = l_Lean_Meta_mkEqMPR(v_a_4550_, v_alt_4538_, v___y_4539_, v___y_4540_, v___y_4541_, v___y_4542_);
return v___x_4558_;
}
else
{
lean_object* v_a_4559_; lean_object* v___x_4561_; uint8_t v_isShared_4562_; uint8_t v_isSharedCheck_4595_; 
v_a_4559_ = lean_ctor_get(v___x_4557_, 0);
v_isSharedCheck_4595_ = !lean_is_exclusive(v___x_4557_);
if (v_isSharedCheck_4595_ == 0)
{
v___x_4561_ = v___x_4557_;
v_isShared_4562_ = v_isSharedCheck_4595_;
goto v_resetjp_4560_;
}
else
{
lean_inc(v_a_4559_);
lean_dec(v___x_4557_);
v___x_4561_ = lean_box(0);
v_isShared_4562_ = v_isSharedCheck_4595_;
goto v_resetjp_4560_;
}
v_resetjp_4560_:
{
uint8_t v___x_4563_; 
v___x_4563_ = l_Lean_Exception_isInterrupt(v_a_4559_);
if (v___x_4563_ == 0)
{
uint8_t v___x_4564_; 
lean_inc(v_a_4559_);
v___x_4564_ = l_Lean_Exception_isRuntime(v_a_4559_);
if (v___x_4564_ == 0)
{
lean_object* v___x_4565_; lean_object* v___x_4567_; 
lean_del_object(v___x_4561_);
lean_dec(v_a_4559_);
v___x_4565_ = lean_obj_once(&l_Lean_Meta_MatcherApp_inferMatchType___lam__2___closed__1, &l_Lean_Meta_MatcherApp_inferMatchType___lam__2___closed__1_once, _init_l_Lean_Meta_MatcherApp_inferMatchType___lam__2___closed__1);
lean_inc(v_a_4556_);
if (v_isShared_4553_ == 0)
{
lean_ctor_set_tag(v___x_4552_, 1);
lean_ctor_set(v___x_4552_, 0, v_a_4556_);
v___x_4567_ = v___x_4552_;
goto v_reusejp_4566_;
}
else
{
lean_object* v_reuseFailAlloc_4588_; 
v_reuseFailAlloc_4588_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4588_, 0, v_a_4556_);
v___x_4567_ = v_reuseFailAlloc_4588_;
goto v_reusejp_4566_;
}
v_reusejp_4566_:
{
lean_object* v___x_4568_; lean_object* v___x_4569_; 
v___x_4568_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_4568_, 0, v___x_4565_);
lean_ctor_set(v___x_4568_, 1, v___x_4567_);
v___x_4569_ = l_Lean_logInfo___at___00Lean_Meta_MatcherApp_inferMatchType_spec__0(v___x_4568_, v___y_4539_, v___y_4540_, v___y_4541_, v___y_4542_);
if (lean_obj_tag(v___x_4569_) == 0)
{
lean_object* v___x_4570_; 
lean_dec_ref_known(v___x_4569_, 1);
v___x_4570_ = l_Lean_MVarId_admit(v_a_4556_, v___x_4534_, v___y_4539_, v___y_4540_, v___y_4541_, v___y_4542_);
if (lean_obj_tag(v___x_4570_) == 0)
{
lean_object* v___x_4571_; 
lean_dec_ref_known(v___x_4570_, 1);
v___x_4571_ = l_Lean_Meta_mkEqMPR(v_a_4550_, v_alt_4538_, v___y_4539_, v___y_4540_, v___y_4541_, v___y_4542_);
return v___x_4571_;
}
else
{
lean_object* v_a_4572_; lean_object* v___x_4574_; uint8_t v_isShared_4575_; uint8_t v_isSharedCheck_4579_; 
lean_dec(v_a_4550_);
lean_dec_ref(v_alt_4538_);
v_a_4572_ = lean_ctor_get(v___x_4570_, 0);
v_isSharedCheck_4579_ = !lean_is_exclusive(v___x_4570_);
if (v_isSharedCheck_4579_ == 0)
{
v___x_4574_ = v___x_4570_;
v_isShared_4575_ = v_isSharedCheck_4579_;
goto v_resetjp_4573_;
}
else
{
lean_inc(v_a_4572_);
lean_dec(v___x_4570_);
v___x_4574_ = lean_box(0);
v_isShared_4575_ = v_isSharedCheck_4579_;
goto v_resetjp_4573_;
}
v_resetjp_4573_:
{
lean_object* v___x_4577_; 
if (v_isShared_4575_ == 0)
{
v___x_4577_ = v___x_4574_;
goto v_reusejp_4576_;
}
else
{
lean_object* v_reuseFailAlloc_4578_; 
v_reuseFailAlloc_4578_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4578_, 0, v_a_4572_);
v___x_4577_ = v_reuseFailAlloc_4578_;
goto v_reusejp_4576_;
}
v_reusejp_4576_:
{
return v___x_4577_;
}
}
}
}
else
{
lean_object* v_a_4580_; lean_object* v___x_4582_; uint8_t v_isShared_4583_; uint8_t v_isSharedCheck_4587_; 
lean_dec(v_a_4556_);
lean_dec(v_a_4550_);
lean_dec_ref(v_alt_4538_);
v_a_4580_ = lean_ctor_get(v___x_4569_, 0);
v_isSharedCheck_4587_ = !lean_is_exclusive(v___x_4569_);
if (v_isSharedCheck_4587_ == 0)
{
v___x_4582_ = v___x_4569_;
v_isShared_4583_ = v_isSharedCheck_4587_;
goto v_resetjp_4581_;
}
else
{
lean_inc(v_a_4580_);
lean_dec(v___x_4569_);
v___x_4582_ = lean_box(0);
v_isShared_4583_ = v_isSharedCheck_4587_;
goto v_resetjp_4581_;
}
v_resetjp_4581_:
{
lean_object* v___x_4585_; 
if (v_isShared_4583_ == 0)
{
v___x_4585_ = v___x_4582_;
goto v_reusejp_4584_;
}
else
{
lean_object* v_reuseFailAlloc_4586_; 
v_reuseFailAlloc_4586_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4586_, 0, v_a_4580_);
v___x_4585_ = v_reuseFailAlloc_4586_;
goto v_reusejp_4584_;
}
v_reusejp_4584_:
{
return v___x_4585_;
}
}
}
}
}
else
{
lean_object* v___x_4590_; 
lean_dec(v_a_4556_);
lean_del_object(v___x_4552_);
lean_dec(v_a_4550_);
lean_dec_ref(v_alt_4538_);
if (v_isShared_4562_ == 0)
{
v___x_4590_ = v___x_4561_;
goto v_reusejp_4589_;
}
else
{
lean_object* v_reuseFailAlloc_4591_; 
v_reuseFailAlloc_4591_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4591_, 0, v_a_4559_);
v___x_4590_ = v_reuseFailAlloc_4591_;
goto v_reusejp_4589_;
}
v_reusejp_4589_:
{
return v___x_4590_;
}
}
}
else
{
lean_object* v___x_4593_; 
lean_dec(v_a_4556_);
lean_del_object(v___x_4552_);
lean_dec(v_a_4550_);
lean_dec_ref(v_alt_4538_);
if (v_isShared_4562_ == 0)
{
v___x_4593_ = v___x_4561_;
goto v_reusejp_4592_;
}
else
{
lean_object* v_reuseFailAlloc_4594_; 
v_reuseFailAlloc_4594_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4594_, 0, v_a_4559_);
v___x_4593_ = v_reuseFailAlloc_4594_;
goto v_reusejp_4592_;
}
v_reusejp_4592_:
{
return v___x_4593_;
}
}
}
}
}
else
{
lean_object* v_a_4596_; lean_object* v___x_4598_; uint8_t v_isShared_4599_; uint8_t v_isSharedCheck_4603_; 
lean_del_object(v___x_4552_);
lean_dec(v_a_4550_);
lean_dec_ref(v_alt_4538_);
v_a_4596_ = lean_ctor_get(v___x_4555_, 0);
v_isSharedCheck_4603_ = !lean_is_exclusive(v___x_4555_);
if (v_isSharedCheck_4603_ == 0)
{
v___x_4598_ = v___x_4555_;
v_isShared_4599_ = v_isSharedCheck_4603_;
goto v_resetjp_4597_;
}
else
{
lean_inc(v_a_4596_);
lean_dec(v___x_4555_);
v___x_4598_ = lean_box(0);
v_isShared_4599_ = v_isSharedCheck_4603_;
goto v_resetjp_4597_;
}
v_resetjp_4597_:
{
lean_object* v___x_4601_; 
if (v_isShared_4599_ == 0)
{
v___x_4601_ = v___x_4598_;
goto v_reusejp_4600_;
}
else
{
lean_object* v_reuseFailAlloc_4602_; 
v_reuseFailAlloc_4602_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4602_, 0, v_a_4596_);
v___x_4601_ = v_reuseFailAlloc_4602_;
goto v_reusejp_4600_;
}
v_reusejp_4600_:
{
return v___x_4601_;
}
}
}
}
}
else
{
lean_dec_ref(v_alt_4538_);
return v___x_4549_;
}
}
else
{
lean_dec_ref(v_alt_4538_);
return v___x_4546_;
}
}
else
{
lean_dec_ref(v_alt_4538_);
lean_dec_ref(v_expAltType_4536_);
return v___x_4544_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_MatcherApp_inferMatchType___lam__2___boxed(lean_object* v___x_4605_, lean_object* v___altIdx_4606_, lean_object* v_expAltType_4607_, lean_object* v___altFVars_4608_, lean_object* v_alt_4609_, lean_object* v___y_4610_, lean_object* v___y_4611_, lean_object* v___y_4612_, lean_object* v___y_4613_, lean_object* v___y_4614_){
_start:
{
uint8_t v___x_33017__boxed_4615_; lean_object* v_res_4616_; 
v___x_33017__boxed_4615_ = lean_unbox(v___x_4605_);
v_res_4616_ = l_Lean_Meta_MatcherApp_inferMatchType___lam__2(v___x_33017__boxed_4615_, v___altIdx_4606_, v_expAltType_4607_, v___altFVars_4608_, v_alt_4609_, v___y_4610_, v___y_4611_, v___y_4612_, v___y_4613_);
lean_dec(v___y_4613_);
lean_dec_ref(v___y_4612_);
lean_dec(v___y_4611_);
lean_dec_ref(v___y_4610_);
lean_dec_ref(v___altFVars_4608_);
lean_dec(v___altIdx_4606_);
return v_res_4616_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_Expr_0__Lean_Expr_hasAnyFVar_visit___at___00Lean_Meta_MatcherApp_inferMatchType_spec__1(lean_object* v___x_4617_, lean_object* v_e_4618_){
_start:
{
uint8_t v___x_4619_; lean_object* v_d_4621_; lean_object* v_b_4622_; 
v___x_4619_ = l_Lean_Expr_hasFVar(v_e_4618_);
if (v___x_4619_ == 0)
{
return v___x_4619_;
}
else
{
switch(lean_obj_tag(v_e_4618_))
{
case 7:
{
lean_object* v_binderType_4625_; lean_object* v_body_4626_; 
v_binderType_4625_ = lean_ctor_get(v_e_4618_, 1);
v_body_4626_ = lean_ctor_get(v_e_4618_, 2);
v_d_4621_ = v_binderType_4625_;
v_b_4622_ = v_body_4626_;
goto v___jp_4620_;
}
case 6:
{
lean_object* v_binderType_4627_; lean_object* v_body_4628_; 
v_binderType_4627_ = lean_ctor_get(v_e_4618_, 1);
v_body_4628_ = lean_ctor_get(v_e_4618_, 2);
v_d_4621_ = v_binderType_4627_;
v_b_4622_ = v_body_4628_;
goto v___jp_4620_;
}
case 10:
{
lean_object* v_expr_4629_; 
v_expr_4629_ = lean_ctor_get(v_e_4618_, 1);
v_e_4618_ = v_expr_4629_;
goto _start;
}
case 8:
{
lean_object* v_type_4631_; lean_object* v_value_4632_; lean_object* v_body_4633_; uint8_t v___x_4634_; 
v_type_4631_ = lean_ctor_get(v_e_4618_, 1);
v_value_4632_ = lean_ctor_get(v_e_4618_, 2);
v_body_4633_ = lean_ctor_get(v_e_4618_, 3);
v___x_4634_ = l___private_Lean_Expr_0__Lean_Expr_hasAnyFVar_visit___at___00Lean_Meta_MatcherApp_inferMatchType_spec__1(v___x_4617_, v_type_4631_);
if (v___x_4634_ == 0)
{
uint8_t v___x_4635_; 
v___x_4635_ = l___private_Lean_Expr_0__Lean_Expr_hasAnyFVar_visit___at___00Lean_Meta_MatcherApp_inferMatchType_spec__1(v___x_4617_, v_value_4632_);
if (v___x_4635_ == 0)
{
v_e_4618_ = v_body_4633_;
goto _start;
}
else
{
return v___x_4619_;
}
}
else
{
return v___x_4619_;
}
}
case 5:
{
lean_object* v_fn_4637_; lean_object* v_arg_4638_; uint8_t v___x_4639_; 
v_fn_4637_ = lean_ctor_get(v_e_4618_, 0);
v_arg_4638_ = lean_ctor_get(v_e_4618_, 1);
v___x_4639_ = l___private_Lean_Expr_0__Lean_Expr_hasAnyFVar_visit___at___00Lean_Meta_MatcherApp_inferMatchType_spec__1(v___x_4617_, v_fn_4637_);
if (v___x_4639_ == 0)
{
v_e_4618_ = v_arg_4638_;
goto _start;
}
else
{
return v___x_4619_;
}
}
case 11:
{
lean_object* v_struct_4641_; 
v_struct_4641_ = lean_ctor_get(v_e_4618_, 2);
v_e_4618_ = v_struct_4641_;
goto _start;
}
case 1:
{
lean_object* v_fvarId_4643_; lean_object* v___x_4644_; uint8_t v___x_4645_; 
v_fvarId_4643_ = lean_ctor_get(v_e_4618_, 0);
v___x_4644_ = l_Lean_Expr_fvarId_x21(v___x_4617_);
v___x_4645_ = l_Lean_instBEqFVarId_beq(v_fvarId_4643_, v___x_4644_);
lean_dec(v___x_4644_);
return v___x_4645_;
}
default: 
{
uint8_t v___x_4646_; 
v___x_4646_ = 0;
return v___x_4646_;
}
}
}
v___jp_4620_:
{
uint8_t v___x_4623_; 
v___x_4623_ = l___private_Lean_Expr_0__Lean_Expr_hasAnyFVar_visit___at___00Lean_Meta_MatcherApp_inferMatchType_spec__1(v___x_4617_, v_d_4621_);
if (v___x_4623_ == 0)
{
v_e_4618_ = v_b_4622_;
goto _start;
}
else
{
return v___x_4619_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Expr_0__Lean_Expr_hasAnyFVar_visit___at___00Lean_Meta_MatcherApp_inferMatchType_spec__1___boxed(lean_object* v___x_4647_, lean_object* v_e_4648_){
_start:
{
uint8_t v_res_4649_; lean_object* v_r_4650_; 
v_res_4649_ = l___private_Lean_Expr_0__Lean_Expr_hasAnyFVar_visit___at___00Lean_Meta_MatcherApp_inferMatchType_spec__1(v___x_4647_, v_e_4648_);
lean_dec_ref(v_e_4648_);
lean_dec_ref(v___x_4647_);
v_r_4650_ = lean_box(v_res_4649_);
return v_r_4650_;
}
}
static lean_object* _init_l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_MatcherApp_inferMatchType_spec__2___redArg___closed__1(void){
_start:
{
lean_object* v___x_4652_; lean_object* v___x_4653_; 
v___x_4652_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_MatcherApp_inferMatchType_spec__2___redArg___closed__0));
v___x_4653_ = l_Lean_stringToMessageData(v___x_4652_);
return v___x_4653_;
}
}
static lean_object* _init_l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_MatcherApp_inferMatchType_spec__2___redArg___closed__3(void){
_start:
{
lean_object* v___x_4655_; lean_object* v___x_4656_; 
v___x_4655_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_MatcherApp_inferMatchType_spec__2___redArg___closed__2));
v___x_4656_ = l_Lean_stringToMessageData(v___x_4655_);
return v___x_4656_;
}
}
static lean_object* _init_l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_MatcherApp_inferMatchType_spec__2___redArg___closed__5(void){
_start:
{
lean_object* v___x_4658_; lean_object* v___x_4659_; 
v___x_4658_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_MatcherApp_inferMatchType_spec__2___redArg___closed__4));
v___x_4659_ = l_Lean_stringToMessageData(v___x_4658_);
return v___x_4659_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_MatcherApp_inferMatchType_spec__2___redArg(lean_object* v_a_4660_, lean_object* v_a_4661_, lean_object* v_a_4662_, lean_object* v_b_4663_, lean_object* v___y_4664_, lean_object* v___y_4665_, lean_object* v___y_4666_, lean_object* v___y_4667_){
_start:
{
lean_object* v_array_4669_; lean_object* v_start_4670_; lean_object* v_stop_4671_; lean_object* v___x_4673_; uint8_t v_isShared_4674_; uint8_t v_isSharedCheck_4699_; 
v_array_4669_ = lean_ctor_get(v_a_4662_, 0);
v_start_4670_ = lean_ctor_get(v_a_4662_, 1);
v_stop_4671_ = lean_ctor_get(v_a_4662_, 2);
v_isSharedCheck_4699_ = !lean_is_exclusive(v_a_4662_);
if (v_isSharedCheck_4699_ == 0)
{
v___x_4673_ = v_a_4662_;
v_isShared_4674_ = v_isSharedCheck_4699_;
goto v_resetjp_4672_;
}
else
{
lean_inc(v_stop_4671_);
lean_inc(v_start_4670_);
lean_inc(v_array_4669_);
lean_dec(v_a_4662_);
v___x_4673_ = lean_box(0);
v_isShared_4674_ = v_isSharedCheck_4699_;
goto v_resetjp_4672_;
}
v_resetjp_4672_:
{
uint8_t v___x_4675_; 
v___x_4675_ = lean_nat_dec_lt(v_start_4670_, v_stop_4671_);
if (v___x_4675_ == 0)
{
lean_object* v___x_4676_; 
lean_del_object(v___x_4673_);
lean_dec(v_stop_4671_);
lean_dec(v_start_4670_);
lean_dec_ref(v_array_4669_);
lean_dec_ref(v_a_4661_);
lean_dec_ref(v_a_4660_);
v___x_4676_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4676_, 0, v_b_4663_);
return v___x_4676_;
}
else
{
lean_object* v___x_4677_; lean_object* v___x_4678_; lean_object* v___x_4679_; lean_object* v___x_4681_; 
v___x_4677_ = lean_box(0);
v___x_4678_ = lean_unsigned_to_nat(1u);
v___x_4679_ = lean_nat_add(v_start_4670_, v___x_4678_);
lean_inc_ref(v_array_4669_);
if (v_isShared_4674_ == 0)
{
lean_ctor_set(v___x_4673_, 1, v___x_4679_);
v___x_4681_ = v___x_4673_;
goto v_reusejp_4680_;
}
else
{
lean_object* v_reuseFailAlloc_4698_; 
v_reuseFailAlloc_4698_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_4698_, 0, v_array_4669_);
lean_ctor_set(v_reuseFailAlloc_4698_, 1, v___x_4679_);
lean_ctor_set(v_reuseFailAlloc_4698_, 2, v_stop_4671_);
v___x_4681_ = v_reuseFailAlloc_4698_;
goto v_reusejp_4680_;
}
v_reusejp_4680_:
{
lean_object* v___x_4682_; uint8_t v___x_4683_; 
v___x_4682_ = lean_array_fget(v_array_4669_, v_start_4670_);
lean_dec(v_start_4670_);
lean_dec_ref(v_array_4669_);
v___x_4683_ = l___private_Lean_Expr_0__Lean_Expr_hasAnyFVar_visit___at___00Lean_Meta_MatcherApp_inferMatchType_spec__1(v___x_4682_, v_a_4660_);
if (v___x_4683_ == 0)
{
lean_dec(v___x_4682_);
v_a_4662_ = v___x_4681_;
v_b_4663_ = v___x_4677_;
goto _start;
}
else
{
lean_object* v___x_4685_; lean_object* v___x_4686_; lean_object* v___x_4687_; lean_object* v___x_4688_; lean_object* v___x_4689_; lean_object* v___x_4690_; lean_object* v___x_4691_; lean_object* v___x_4692_; lean_object* v___x_4693_; lean_object* v___x_4694_; lean_object* v___x_4695_; lean_object* v___x_4696_; 
v___x_4685_ = lean_obj_once(&l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_MatcherApp_inferMatchType_spec__2___redArg___closed__1, &l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_MatcherApp_inferMatchType_spec__2___redArg___closed__1_once, _init_l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_MatcherApp_inferMatchType_spec__2___redArg___closed__1);
lean_inc_ref(v_a_4660_);
v___x_4686_ = l_Lean_MessageData_ofExpr(v_a_4660_);
v___x_4687_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_4687_, 0, v___x_4685_);
lean_ctor_set(v___x_4687_, 1, v___x_4686_);
v___x_4688_ = lean_obj_once(&l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_MatcherApp_inferMatchType_spec__2___redArg___closed__3, &l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_MatcherApp_inferMatchType_spec__2___redArg___closed__3_once, _init_l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_MatcherApp_inferMatchType_spec__2___redArg___closed__3);
v___x_4689_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_4689_, 0, v___x_4687_);
lean_ctor_set(v___x_4689_, 1, v___x_4688_);
lean_inc_ref(v_a_4661_);
v___x_4690_ = l_Lean_MessageData_ofExpr(v_a_4661_);
v___x_4691_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_4691_, 0, v___x_4689_);
lean_ctor_set(v___x_4691_, 1, v___x_4690_);
v___x_4692_ = lean_obj_once(&l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_MatcherApp_inferMatchType_spec__2___redArg___closed__5, &l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_MatcherApp_inferMatchType_spec__2___redArg___closed__5_once, _init_l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_MatcherApp_inferMatchType_spec__2___redArg___closed__5);
v___x_4693_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_4693_, 0, v___x_4691_);
lean_ctor_set(v___x_4693_, 1, v___x_4692_);
v___x_4694_ = l_Lean_MessageData_ofExpr(v___x_4682_);
v___x_4695_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_4695_, 0, v___x_4693_);
lean_ctor_set(v___x_4695_, 1, v___x_4694_);
v___x_4696_ = l_Lean_throwError___at___00__private_Lean_Meta_Match_MatcherApp_Transform_0__Lean_Meta_MatcherApp_updateAlts_spec__0___redArg(v___x_4695_, v___y_4664_, v___y_4665_, v___y_4666_, v___y_4667_);
if (lean_obj_tag(v___x_4696_) == 0)
{
lean_dec_ref_known(v___x_4696_, 1);
v_a_4662_ = v___x_4681_;
v_b_4663_ = v___x_4677_;
goto _start;
}
else
{
lean_dec_ref(v___x_4681_);
lean_dec_ref(v_a_4661_);
lean_dec_ref(v_a_4660_);
return v___x_4696_;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_MatcherApp_inferMatchType_spec__2___redArg___boxed(lean_object* v_a_4700_, lean_object* v_a_4701_, lean_object* v_a_4702_, lean_object* v_b_4703_, lean_object* v___y_4704_, lean_object* v___y_4705_, lean_object* v___y_4706_, lean_object* v___y_4707_, lean_object* v___y_4708_){
_start:
{
lean_object* v_res_4709_; 
v_res_4709_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_MatcherApp_inferMatchType_spec__2___redArg(v_a_4700_, v_a_4701_, v_a_4702_, v_b_4703_, v___y_4704_, v___y_4705_, v___y_4706_, v___y_4707_);
lean_dec(v___y_4707_);
lean_dec_ref(v___y_4706_);
lean_dec(v___y_4705_);
lean_dec_ref(v___y_4704_);
return v_res_4709_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_Meta_MatcherApp_inferMatchType_spec__3___redArg___lam__0(lean_object* v_nExtra_4710_, lean_object* v_v_4711_, uint8_t v___x_4712_, uint8_t v___x_4713_, uint8_t v___x_4714_, lean_object* v_xs_4715_, lean_object* v_termAltBody_4716_, lean_object* v___y_4717_, lean_object* v___y_4718_, lean_object* v___y_4719_, lean_object* v___y_4720_){
_start:
{
lean_object* v___x_4722_; lean_object* v___x_4723_; lean_object* v___x_4724_; lean_object* v___x_4725_; lean_object* v___x_4726_; lean_object* v___x_4727_; 
v___x_4722_ = lean_array_get_size(v_xs_4715_);
v___x_4723_ = lean_nat_sub(v___x_4722_, v_nExtra_4710_);
v___x_4724_ = lean_unsigned_to_nat(0u);
lean_inc(v___x_4723_);
lean_inc_ref(v_xs_4715_);
v___x_4725_ = l_Array_toSubarray___redArg(v_xs_4715_, v___x_4724_, v___x_4723_);
v___x_4726_ = l_Array_toSubarray___redArg(v_xs_4715_, v___x_4723_, v___x_4722_);
lean_inc(v___y_4720_);
lean_inc_ref(v___y_4719_);
lean_inc(v___y_4718_);
lean_inc_ref(v___y_4717_);
v___x_4727_ = lean_infer_type(v_termAltBody_4716_, v___y_4717_, v___y_4718_, v___y_4719_, v___y_4720_);
if (lean_obj_tag(v___x_4727_) == 0)
{
lean_object* v_a_4728_; lean_object* v___x_4729_; lean_object* v___x_4730_; 
v_a_4728_ = lean_ctor_get(v___x_4727_, 0);
lean_inc_n(v_a_4728_, 2);
lean_dec_ref_known(v___x_4727_, 1);
v___x_4729_ = lean_box(0);
v___x_4730_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_MatcherApp_inferMatchType_spec__2___redArg(v_a_4728_, v_v_4711_, v___x_4726_, v___x_4729_, v___y_4717_, v___y_4718_, v___y_4719_, v___y_4720_);
if (lean_obj_tag(v___x_4730_) == 0)
{
lean_object* v___x_4731_; lean_object* v___x_4732_; 
lean_dec_ref_known(v___x_4730_, 1);
v___x_4731_ = l_Subarray_copy___redArg(v___x_4725_);
v___x_4732_ = l_Lean_Meta_mkLambdaFVars(v___x_4731_, v_a_4728_, v___x_4712_, v___x_4713_, v___x_4712_, v___x_4713_, v___x_4714_, v___y_4717_, v___y_4718_, v___y_4719_, v___y_4720_);
lean_dec_ref(v___x_4731_);
return v___x_4732_;
}
else
{
lean_object* v_a_4733_; lean_object* v___x_4735_; uint8_t v_isShared_4736_; uint8_t v_isSharedCheck_4740_; 
lean_dec(v_a_4728_);
lean_dec_ref(v___x_4725_);
v_a_4733_ = lean_ctor_get(v___x_4730_, 0);
v_isSharedCheck_4740_ = !lean_is_exclusive(v___x_4730_);
if (v_isSharedCheck_4740_ == 0)
{
v___x_4735_ = v___x_4730_;
v_isShared_4736_ = v_isSharedCheck_4740_;
goto v_resetjp_4734_;
}
else
{
lean_inc(v_a_4733_);
lean_dec(v___x_4730_);
v___x_4735_ = lean_box(0);
v_isShared_4736_ = v_isSharedCheck_4740_;
goto v_resetjp_4734_;
}
v_resetjp_4734_:
{
lean_object* v___x_4738_; 
if (v_isShared_4736_ == 0)
{
v___x_4738_ = v___x_4735_;
goto v_reusejp_4737_;
}
else
{
lean_object* v_reuseFailAlloc_4739_; 
v_reuseFailAlloc_4739_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4739_, 0, v_a_4733_);
v___x_4738_ = v_reuseFailAlloc_4739_;
goto v_reusejp_4737_;
}
v_reusejp_4737_:
{
return v___x_4738_;
}
}
}
}
else
{
lean_dec_ref(v___x_4726_);
lean_dec_ref(v___x_4725_);
lean_dec(v_v_4711_);
return v___x_4727_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_Meta_MatcherApp_inferMatchType_spec__3___redArg___lam__0___boxed(lean_object* v_nExtra_4741_, lean_object* v_v_4742_, lean_object* v___x_4743_, lean_object* v___x_4744_, lean_object* v___x_4745_, lean_object* v_xs_4746_, lean_object* v_termAltBody_4747_, lean_object* v___y_4748_, lean_object* v___y_4749_, lean_object* v___y_4750_, lean_object* v___y_4751_, lean_object* v___y_4752_){
_start:
{
uint8_t v___x_33333__boxed_4753_; uint8_t v___x_33334__boxed_4754_; uint8_t v___x_33335__boxed_4755_; lean_object* v_res_4756_; 
v___x_33333__boxed_4753_ = lean_unbox(v___x_4743_);
v___x_33334__boxed_4754_ = lean_unbox(v___x_4744_);
v___x_33335__boxed_4755_ = lean_unbox(v___x_4745_);
v_res_4756_ = l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_Meta_MatcherApp_inferMatchType_spec__3___redArg___lam__0(v_nExtra_4741_, v_v_4742_, v___x_33333__boxed_4753_, v___x_33334__boxed_4754_, v___x_33335__boxed_4755_, v_xs_4746_, v_termAltBody_4747_, v___y_4748_, v___y_4749_, v___y_4750_, v___y_4751_);
lean_dec(v___y_4751_);
lean_dec_ref(v___y_4750_);
lean_dec(v___y_4749_);
lean_dec_ref(v___y_4748_);
lean_dec(v_nExtra_4741_);
return v_res_4756_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_Meta_MatcherApp_inferMatchType_spec__3___redArg(lean_object* v_nExtra_4757_, lean_object* v_matcherApp_4758_, size_t v_sz_4759_, size_t v_i_4760_, lean_object* v_bs_4761_, lean_object* v___y_4762_, lean_object* v___y_4763_, lean_object* v___y_4764_, lean_object* v___y_4765_){
_start:
{
uint8_t v___x_4767_; 
v___x_4767_ = lean_usize_dec_lt(v_i_4760_, v_sz_4759_);
if (v___x_4767_ == 0)
{
lean_object* v___x_4768_; 
lean_dec_ref(v_matcherApp_4758_);
lean_dec(v_nExtra_4757_);
v___x_4768_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4768_, 0, v_bs_4761_);
return v___x_4768_;
}
else
{
uint8_t v___x_4769_; uint8_t v___x_4770_; lean_object* v___x_4771_; lean_object* v_v_4772_; lean_object* v___x_4773_; lean_object* v___x_4774_; lean_object* v___x_4775_; lean_object* v___f_4776_; lean_object* v_bs_x27_4777_; lean_object* v___x_4778_; lean_object* v___x_4779_; lean_object* v___x_4780_; lean_object* v___x_4781_; lean_object* v___x_4782_; 
v___x_4769_ = 0;
v___x_4770_ = 1;
v___x_4771_ = lean_unsigned_to_nat(0u);
v_v_4772_ = lean_array_uget(v_bs_4761_, v_i_4760_);
v___x_4773_ = lean_box(v___x_4769_);
v___x_4774_ = lean_box(v___x_4767_);
v___x_4775_ = lean_box(v___x_4770_);
lean_inc(v_v_4772_);
lean_inc(v_nExtra_4757_);
v___f_4776_ = lean_alloc_closure((void*)(l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_Meta_MatcherApp_inferMatchType_spec__3___redArg___lam__0___boxed), 12, 5);
lean_closure_set(v___f_4776_, 0, v_nExtra_4757_);
lean_closure_set(v___f_4776_, 1, v_v_4772_);
lean_closure_set(v___f_4776_, 2, v___x_4773_);
lean_closure_set(v___f_4776_, 3, v___x_4774_);
lean_closure_set(v___f_4776_, 4, v___x_4775_);
v_bs_x27_4777_ = lean_array_uset(v_bs_4761_, v_i_4760_, v___x_4771_);
v___x_4778_ = lean_usize_to_nat(v_i_4760_);
lean_inc_ref(v_matcherApp_4758_);
v___x_4779_ = l_Lean_Meta_MatcherApp_altNumParams(v_matcherApp_4758_);
v___x_4780_ = lean_array_get(v___x_4771_, v___x_4779_, v___x_4778_);
lean_dec(v___x_4778_);
lean_dec_ref(v___x_4779_);
v___x_4781_ = lean_nat_add(v___x_4780_, v_nExtra_4757_);
lean_dec(v___x_4780_);
v___x_4782_ = l_Lean_Meta_lambdaBoundedTelescope___at___00__private_Lean_Meta_Match_MatcherApp_Transform_0__Lean_Meta_MatcherApp_updateAlts_spec__1___redArg(v_v_4772_, v___x_4781_, v___f_4776_, v___x_4769_, v___y_4762_, v___y_4763_, v___y_4764_, v___y_4765_);
if (lean_obj_tag(v___x_4782_) == 0)
{
lean_object* v_a_4783_; size_t v___x_4784_; size_t v___x_4785_; lean_object* v___x_4786_; 
v_a_4783_ = lean_ctor_get(v___x_4782_, 0);
lean_inc(v_a_4783_);
lean_dec_ref_known(v___x_4782_, 1);
v___x_4784_ = ((size_t)1ULL);
v___x_4785_ = lean_usize_add(v_i_4760_, v___x_4784_);
v___x_4786_ = lean_array_uset(v_bs_x27_4777_, v_i_4760_, v_a_4783_);
v_i_4760_ = v___x_4785_;
v_bs_4761_ = v___x_4786_;
goto _start;
}
else
{
lean_object* v_a_4788_; lean_object* v___x_4790_; uint8_t v_isShared_4791_; uint8_t v_isSharedCheck_4795_; 
lean_dec_ref(v_bs_x27_4777_);
lean_dec_ref(v_matcherApp_4758_);
lean_dec(v_nExtra_4757_);
v_a_4788_ = lean_ctor_get(v___x_4782_, 0);
v_isSharedCheck_4795_ = !lean_is_exclusive(v___x_4782_);
if (v_isSharedCheck_4795_ == 0)
{
v___x_4790_ = v___x_4782_;
v_isShared_4791_ = v_isSharedCheck_4795_;
goto v_resetjp_4789_;
}
else
{
lean_inc(v_a_4788_);
lean_dec(v___x_4782_);
v___x_4790_ = lean_box(0);
v_isShared_4791_ = v_isSharedCheck_4795_;
goto v_resetjp_4789_;
}
v_resetjp_4789_:
{
lean_object* v___x_4793_; 
if (v_isShared_4791_ == 0)
{
v___x_4793_ = v___x_4790_;
goto v_reusejp_4792_;
}
else
{
lean_object* v_reuseFailAlloc_4794_; 
v_reuseFailAlloc_4794_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4794_, 0, v_a_4788_);
v___x_4793_ = v_reuseFailAlloc_4794_;
goto v_reusejp_4792_;
}
v_reusejp_4792_:
{
return v___x_4793_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_Meta_MatcherApp_inferMatchType_spec__3___redArg___boxed(lean_object* v_nExtra_4796_, lean_object* v_matcherApp_4797_, lean_object* v_sz_4798_, lean_object* v_i_4799_, lean_object* v_bs_4800_, lean_object* v___y_4801_, lean_object* v___y_4802_, lean_object* v___y_4803_, lean_object* v___y_4804_, lean_object* v___y_4805_){
_start:
{
size_t v_sz_boxed_4806_; size_t v_i_boxed_4807_; lean_object* v_res_4808_; 
v_sz_boxed_4806_ = lean_unbox_usize(v_sz_4798_);
lean_dec(v_sz_4798_);
v_i_boxed_4807_ = lean_unbox_usize(v_i_4799_);
lean_dec(v_i_4799_);
v_res_4808_ = l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_Meta_MatcherApp_inferMatchType_spec__3___redArg(v_nExtra_4796_, v_matcherApp_4797_, v_sz_boxed_4806_, v_i_boxed_4807_, v_bs_4800_, v___y_4801_, v___y_4802_, v___y_4803_, v___y_4804_);
lean_dec(v___y_4804_);
lean_dec_ref(v___y_4803_);
lean_dec(v___y_4802_);
lean_dec_ref(v___y_4801_);
return v_res_4808_;
}
}
static lean_object* _init_l_Lean_Meta_MatcherApp_inferMatchType___lam__3___closed__0(void){
_start:
{
lean_object* v___x_4809_; lean_object* v___x_4810_; 
v___x_4809_ = lean_box(0);
v___x_4810_ = l_Lean_Expr_sort___override(v___x_4809_);
return v___x_4810_;
}
}
static lean_object* _init_l_Lean_Meta_MatcherApp_inferMatchType___lam__3___closed__1(void){
_start:
{
lean_object* v___x_4811_; lean_object* v___x_4812_; 
v___x_4811_ = lean_box(0);
v___x_4812_ = l_Lean_Level_succ___override(v___x_4811_);
return v___x_4812_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_MatcherApp_inferMatchType___lam__3(lean_object* v_nExtra_4813_, uint8_t v___x_4814_, uint8_t v___x_4815_, lean_object* v_alts_4816_, lean_object* v_matcherApp_4817_, lean_object* v_toMatcherInfo_4818_, lean_object* v_matcherName_4819_, lean_object* v_params_4820_, lean_object* v_matcherLevels_4821_, lean_object* v_motiveArgs_4822_, lean_object* v_body_4823_, lean_object* v___y_4824_, lean_object* v___y_4825_, lean_object* v___y_4826_, lean_object* v___y_4827_){
_start:
{
lean_object* v___x_4829_; 
lean_inc(v_nExtra_4813_);
v___x_4829_ = l_Lean_Meta_arrowDomainsN(v_nExtra_4813_, v_body_4823_, v___y_4824_, v___y_4825_, v___y_4826_, v___y_4827_);
if (lean_obj_tag(v___x_4829_) == 0)
{
lean_object* v_a_4830_; lean_object* v___x_4831_; uint8_t v___x_4832_; lean_object* v___x_4833_; 
v_a_4830_ = lean_ctor_get(v___x_4829_, 0);
lean_inc(v_a_4830_);
lean_dec_ref_known(v___x_4829_, 1);
v___x_4831_ = lean_obj_once(&l_Lean_Meta_MatcherApp_inferMatchType___lam__3___closed__0, &l_Lean_Meta_MatcherApp_inferMatchType___lam__3___closed__0_once, _init_l_Lean_Meta_MatcherApp_inferMatchType___lam__3___closed__0);
v___x_4832_ = 1;
v___x_4833_ = l_Lean_Meta_mkLambdaFVars(v_motiveArgs_4822_, v___x_4831_, v___x_4814_, v___x_4815_, v___x_4814_, v___x_4815_, v___x_4832_, v___y_4824_, v___y_4825_, v___y_4826_, v___y_4827_);
if (lean_obj_tag(v___x_4833_) == 0)
{
lean_object* v_a_4834_; size_t v_sz_4835_; size_t v___x_4836_; lean_object* v___x_4837_; 
v_a_4834_ = lean_ctor_get(v___x_4833_, 0);
lean_inc(v_a_4834_);
lean_dec_ref_known(v___x_4833_, 1);
v_sz_4835_ = lean_array_size(v_alts_4816_);
v___x_4836_ = ((size_t)0ULL);
v___x_4837_ = l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_Meta_MatcherApp_inferMatchType_spec__3___redArg(v_nExtra_4813_, v_matcherApp_4817_, v_sz_4835_, v___x_4836_, v_alts_4816_, v___y_4824_, v___y_4825_, v___y_4826_, v___y_4827_);
if (lean_obj_tag(v___x_4837_) == 0)
{
lean_object* v_a_4838_; lean_object* v_matcherLevels_4840_; lean_object* v___y_4841_; lean_object* v___y_4842_; lean_object* v_uElimPos_x3f_4847_; 
v_a_4838_ = lean_ctor_get(v___x_4837_, 0);
lean_inc(v_a_4838_);
lean_dec_ref_known(v___x_4837_, 1);
v_uElimPos_x3f_4847_ = lean_ctor_get(v_toMatcherInfo_4818_, 3);
if (lean_obj_tag(v_uElimPos_x3f_4847_) == 0)
{
v_matcherLevels_4840_ = v_matcherLevels_4821_;
v___y_4841_ = v___y_4826_;
v___y_4842_ = v___y_4827_;
goto v___jp_4839_;
}
else
{
lean_object* v_val_4848_; lean_object* v___x_4849_; lean_object* v___x_4850_; 
v_val_4848_ = lean_ctor_get(v_uElimPos_x3f_4847_, 0);
v___x_4849_ = lean_obj_once(&l_Lean_Meta_MatcherApp_inferMatchType___lam__3___closed__1, &l_Lean_Meta_MatcherApp_inferMatchType___lam__3___closed__1_once, _init_l_Lean_Meta_MatcherApp_inferMatchType___lam__3___closed__1);
v___x_4850_ = lean_array_set(v_matcherLevels_4821_, v_val_4848_, v___x_4849_);
v_matcherLevels_4840_ = v___x_4850_;
v___y_4841_ = v___y_4826_;
v___y_4842_ = v___y_4827_;
goto v___jp_4839_;
}
v___jp_4839_:
{
lean_object* v___x_4843_; lean_object* v___x_4844_; lean_object* v___x_4845_; lean_object* v___x_4846_; 
v___x_4843_ = ((lean_object*)(l_Lean_Meta_MatcherApp_refineThrough___lam__0___closed__0));
v___x_4844_ = lean_alloc_ctor(0, 8, 0);
lean_ctor_set(v___x_4844_, 0, v_toMatcherInfo_4818_);
lean_ctor_set(v___x_4844_, 1, v_matcherName_4819_);
lean_ctor_set(v___x_4844_, 2, v_matcherLevels_4840_);
lean_ctor_set(v___x_4844_, 3, v_params_4820_);
lean_ctor_set(v___x_4844_, 4, v_a_4834_);
lean_ctor_set(v___x_4844_, 5, v_motiveArgs_4822_);
lean_ctor_set(v___x_4844_, 6, v_a_4838_);
lean_ctor_set(v___x_4844_, 7, v___x_4843_);
v___x_4845_ = l_Lean_Meta_MatcherApp_toExpr(v___x_4844_);
v___x_4846_ = l_Lean_mkArrowN(v_a_4830_, v___x_4845_, v___y_4841_, v___y_4842_);
lean_dec(v_a_4830_);
return v___x_4846_;
}
}
else
{
lean_object* v_a_4851_; lean_object* v___x_4853_; uint8_t v_isShared_4854_; uint8_t v_isSharedCheck_4858_; 
lean_dec(v_a_4834_);
lean_dec(v_a_4830_);
lean_dec_ref(v_motiveArgs_4822_);
lean_dec_ref(v_matcherLevels_4821_);
lean_dec_ref(v_params_4820_);
lean_dec(v_matcherName_4819_);
lean_dec_ref(v_toMatcherInfo_4818_);
v_a_4851_ = lean_ctor_get(v___x_4837_, 0);
v_isSharedCheck_4858_ = !lean_is_exclusive(v___x_4837_);
if (v_isSharedCheck_4858_ == 0)
{
v___x_4853_ = v___x_4837_;
v_isShared_4854_ = v_isSharedCheck_4858_;
goto v_resetjp_4852_;
}
else
{
lean_inc(v_a_4851_);
lean_dec(v___x_4837_);
v___x_4853_ = lean_box(0);
v_isShared_4854_ = v_isSharedCheck_4858_;
goto v_resetjp_4852_;
}
v_resetjp_4852_:
{
lean_object* v___x_4856_; 
if (v_isShared_4854_ == 0)
{
v___x_4856_ = v___x_4853_;
goto v_reusejp_4855_;
}
else
{
lean_object* v_reuseFailAlloc_4857_; 
v_reuseFailAlloc_4857_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4857_, 0, v_a_4851_);
v___x_4856_ = v_reuseFailAlloc_4857_;
goto v_reusejp_4855_;
}
v_reusejp_4855_:
{
return v___x_4856_;
}
}
}
}
else
{
lean_dec(v_a_4830_);
lean_dec_ref(v_motiveArgs_4822_);
lean_dec_ref(v_matcherLevels_4821_);
lean_dec_ref(v_params_4820_);
lean_dec(v_matcherName_4819_);
lean_dec_ref(v_toMatcherInfo_4818_);
lean_dec_ref(v_matcherApp_4817_);
lean_dec_ref(v_alts_4816_);
lean_dec(v_nExtra_4813_);
return v___x_4833_;
}
}
else
{
lean_object* v_a_4859_; lean_object* v___x_4861_; uint8_t v_isShared_4862_; uint8_t v_isSharedCheck_4866_; 
lean_dec_ref(v_motiveArgs_4822_);
lean_dec_ref(v_matcherLevels_4821_);
lean_dec_ref(v_params_4820_);
lean_dec(v_matcherName_4819_);
lean_dec_ref(v_toMatcherInfo_4818_);
lean_dec_ref(v_matcherApp_4817_);
lean_dec_ref(v_alts_4816_);
lean_dec(v_nExtra_4813_);
v_a_4859_ = lean_ctor_get(v___x_4829_, 0);
v_isSharedCheck_4866_ = !lean_is_exclusive(v___x_4829_);
if (v_isSharedCheck_4866_ == 0)
{
v___x_4861_ = v___x_4829_;
v_isShared_4862_ = v_isSharedCheck_4866_;
goto v_resetjp_4860_;
}
else
{
lean_inc(v_a_4859_);
lean_dec(v___x_4829_);
v___x_4861_ = lean_box(0);
v_isShared_4862_ = v_isSharedCheck_4866_;
goto v_resetjp_4860_;
}
v_resetjp_4860_:
{
lean_object* v___x_4864_; 
if (v_isShared_4862_ == 0)
{
v___x_4864_ = v___x_4861_;
goto v_reusejp_4863_;
}
else
{
lean_object* v_reuseFailAlloc_4865_; 
v_reuseFailAlloc_4865_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4865_, 0, v_a_4859_);
v___x_4864_ = v_reuseFailAlloc_4865_;
goto v_reusejp_4863_;
}
v_reusejp_4863_:
{
return v___x_4864_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_MatcherApp_inferMatchType___lam__3___boxed(lean_object* v_nExtra_4867_, lean_object* v___x_4868_, lean_object* v___x_4869_, lean_object* v_alts_4870_, lean_object* v_matcherApp_4871_, lean_object* v_toMatcherInfo_4872_, lean_object* v_matcherName_4873_, lean_object* v_params_4874_, lean_object* v_matcherLevels_4875_, lean_object* v_motiveArgs_4876_, lean_object* v_body_4877_, lean_object* v___y_4878_, lean_object* v___y_4879_, lean_object* v___y_4880_, lean_object* v___y_4881_, lean_object* v___y_4882_){
_start:
{
uint8_t v___x_33476__boxed_4883_; uint8_t v___x_33477__boxed_4884_; lean_object* v_res_4885_; 
v___x_33476__boxed_4883_ = lean_unbox(v___x_4868_);
v___x_33477__boxed_4884_ = lean_unbox(v___x_4869_);
v_res_4885_ = l_Lean_Meta_MatcherApp_inferMatchType___lam__3(v_nExtra_4867_, v___x_33476__boxed_4883_, v___x_33477__boxed_4884_, v_alts_4870_, v_matcherApp_4871_, v_toMatcherInfo_4872_, v_matcherName_4873_, v_params_4874_, v_matcherLevels_4875_, v_motiveArgs_4876_, v_body_4877_, v___y_4878_, v___y_4879_, v___y_4880_, v___y_4881_);
lean_dec(v___y_4881_);
lean_dec_ref(v___y_4880_);
lean_dec(v___y_4879_);
lean_dec_ref(v___y_4878_);
return v_res_4885_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Match_MatcherApp_Transform_0__Lean_Meta_MatcherApp_forallAltTelescope_x27___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__13___redArg___lam__0(lean_object* v_k_4886_, lean_object* v_ys_4887_, lean_object* v_args_4888_, lean_object* v___mask_4889_, lean_object* v___bodyType_4890_, lean_object* v___y_4891_, lean_object* v___y_4892_, lean_object* v___y_4893_, lean_object* v___y_4894_){
_start:
{
lean_object* v___x_4896_; 
lean_inc(v___y_4894_);
lean_inc_ref(v___y_4893_);
lean_inc(v___y_4892_);
lean_inc_ref(v___y_4891_);
v___x_4896_ = lean_apply_7(v_k_4886_, v_ys_4887_, v_args_4888_, v___y_4891_, v___y_4892_, v___y_4893_, v___y_4894_, lean_box(0));
return v___x_4896_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Match_MatcherApp_Transform_0__Lean_Meta_MatcherApp_forallAltTelescope_x27___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__13___redArg___lam__0___boxed(lean_object* v_k_4897_, lean_object* v_ys_4898_, lean_object* v_args_4899_, lean_object* v___mask_4900_, lean_object* v___bodyType_4901_, lean_object* v___y_4902_, lean_object* v___y_4903_, lean_object* v___y_4904_, lean_object* v___y_4905_, lean_object* v___y_4906_){
_start:
{
lean_object* v_res_4907_; 
v_res_4907_ = l___private_Lean_Meta_Match_MatcherApp_Transform_0__Lean_Meta_MatcherApp_forallAltTelescope_x27___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__13___redArg___lam__0(v_k_4897_, v_ys_4898_, v_args_4899_, v___mask_4900_, v___bodyType_4901_, v___y_4902_, v___y_4903_, v___y_4904_, v___y_4905_);
lean_dec(v___y_4905_);
lean_dec_ref(v___y_4904_);
lean_dec(v___y_4903_);
lean_dec_ref(v___y_4902_);
lean_dec_ref(v___bodyType_4901_);
lean_dec_ref(v___mask_4900_);
return v_res_4907_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Match_MatcherApp_Transform_0__Lean_Meta_MatcherApp_forallAltTelescope_x27___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__13___redArg(lean_object* v_origAltType_4908_, lean_object* v_altInfo_4909_, lean_object* v_k_4910_, lean_object* v___y_4911_, lean_object* v___y_4912_, lean_object* v___y_4913_, lean_object* v___y_4914_){
_start:
{
lean_object* v___f_4916_; lean_object* v___x_4917_; 
v___f_4916_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Match_MatcherApp_Transform_0__Lean_Meta_MatcherApp_forallAltTelescope_x27___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__13___redArg___lam__0___boxed), 10, 1);
lean_closure_set(v___f_4916_, 0, v_k_4910_);
v___x_4917_ = l_Lean_Meta_Match_forallAltVarsTelescope___redArg(v_origAltType_4908_, v_altInfo_4909_, v___f_4916_, v___y_4911_, v___y_4912_, v___y_4913_, v___y_4914_);
if (lean_obj_tag(v___x_4917_) == 0)
{
lean_object* v_a_4918_; lean_object* v___x_4920_; uint8_t v_isShared_4921_; uint8_t v_isSharedCheck_4925_; 
v_a_4918_ = lean_ctor_get(v___x_4917_, 0);
v_isSharedCheck_4925_ = !lean_is_exclusive(v___x_4917_);
if (v_isSharedCheck_4925_ == 0)
{
v___x_4920_ = v___x_4917_;
v_isShared_4921_ = v_isSharedCheck_4925_;
goto v_resetjp_4919_;
}
else
{
lean_inc(v_a_4918_);
lean_dec(v___x_4917_);
v___x_4920_ = lean_box(0);
v_isShared_4921_ = v_isSharedCheck_4925_;
goto v_resetjp_4919_;
}
v_resetjp_4919_:
{
lean_object* v___x_4923_; 
if (v_isShared_4921_ == 0)
{
v___x_4923_ = v___x_4920_;
goto v_reusejp_4922_;
}
else
{
lean_object* v_reuseFailAlloc_4924_; 
v_reuseFailAlloc_4924_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4924_, 0, v_a_4918_);
v___x_4923_ = v_reuseFailAlloc_4924_;
goto v_reusejp_4922_;
}
v_reusejp_4922_:
{
return v___x_4923_;
}
}
}
else
{
lean_object* v_a_4926_; lean_object* v___x_4928_; uint8_t v_isShared_4929_; uint8_t v_isSharedCheck_4933_; 
v_a_4926_ = lean_ctor_get(v___x_4917_, 0);
v_isSharedCheck_4933_ = !lean_is_exclusive(v___x_4917_);
if (v_isSharedCheck_4933_ == 0)
{
v___x_4928_ = v___x_4917_;
v_isShared_4929_ = v_isSharedCheck_4933_;
goto v_resetjp_4927_;
}
else
{
lean_inc(v_a_4926_);
lean_dec(v___x_4917_);
v___x_4928_ = lean_box(0);
v_isShared_4929_ = v_isSharedCheck_4933_;
goto v_resetjp_4927_;
}
v_resetjp_4927_:
{
lean_object* v___x_4931_; 
if (v_isShared_4929_ == 0)
{
v___x_4931_ = v___x_4928_;
goto v_reusejp_4930_;
}
else
{
lean_object* v_reuseFailAlloc_4932_; 
v_reuseFailAlloc_4932_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4932_, 0, v_a_4926_);
v___x_4931_ = v_reuseFailAlloc_4932_;
goto v_reusejp_4930_;
}
v_reusejp_4930_:
{
return v___x_4931_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Match_MatcherApp_Transform_0__Lean_Meta_MatcherApp_forallAltTelescope_x27___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__13___redArg___boxed(lean_object* v_origAltType_4934_, lean_object* v_altInfo_4935_, lean_object* v_k_4936_, lean_object* v___y_4937_, lean_object* v___y_4938_, lean_object* v___y_4939_, lean_object* v___y_4940_, lean_object* v___y_4941_){
_start:
{
lean_object* v_res_4942_; 
v_res_4942_ = l___private_Lean_Meta_Match_MatcherApp_Transform_0__Lean_Meta_MatcherApp_forallAltTelescope_x27___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__13___redArg(v_origAltType_4934_, v_altInfo_4935_, v_k_4936_, v___y_4937_, v___y_4938_, v___y_4939_, v___y_4940_);
lean_dec(v___y_4940_);
lean_dec_ref(v___y_4939_);
lean_dec(v___y_4938_);
lean_dec_ref(v___y_4937_);
return v_res_4942_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__14___redArg___lam__4(lean_object* v___x_4943_, lean_object* v___x_4944_, lean_object* v___f_4945_, lean_object* v_fst_4946_, lean_object* v___x_4947_, lean_object* v___x_4948_, lean_object* v___x_4949_, lean_object* v___x_4950_, lean_object* v___x_4951_, lean_object* v___y_4952_, lean_object* v___y_4953_, lean_object* v___y_4954_, lean_object* v___y_4955_){
_start:
{
lean_object* v___x_4957_; 
v___x_4957_ = l___private_Lean_Meta_Match_MatcherApp_Transform_0__Lean_Meta_MatcherApp_forallAltTelescope_x27___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__13___redArg(v___x_4943_, v___x_4944_, v___f_4945_, v___y_4952_, v___y_4953_, v___y_4954_, v___y_4955_);
if (lean_obj_tag(v___x_4957_) == 0)
{
lean_object* v_a_4958_; lean_object* v___x_4960_; uint8_t v_isShared_4961_; uint8_t v_isSharedCheck_4972_; 
v_a_4958_ = lean_ctor_get(v___x_4957_, 0);
v_isSharedCheck_4972_ = !lean_is_exclusive(v___x_4957_);
if (v_isSharedCheck_4972_ == 0)
{
v___x_4960_ = v___x_4957_;
v_isShared_4961_ = v_isSharedCheck_4972_;
goto v_resetjp_4959_;
}
else
{
lean_inc(v_a_4958_);
lean_dec(v___x_4957_);
v___x_4960_ = lean_box(0);
v_isShared_4961_ = v_isSharedCheck_4972_;
goto v_resetjp_4959_;
}
v_resetjp_4959_:
{
lean_object* v___x_4962_; lean_object* v___x_4963_; lean_object* v___x_4964_; lean_object* v___x_4965_; lean_object* v___x_4966_; lean_object* v___x_4967_; lean_object* v___x_4968_; lean_object* v___x_4970_; 
v___x_4962_ = lean_array_push(v_fst_4946_, v_a_4958_);
v___x_4963_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4963_, 0, v___x_4947_);
lean_ctor_set(v___x_4963_, 1, v___x_4948_);
v___x_4964_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4964_, 0, v___x_4949_);
lean_ctor_set(v___x_4964_, 1, v___x_4963_);
v___x_4965_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4965_, 0, v___x_4950_);
lean_ctor_set(v___x_4965_, 1, v___x_4964_);
v___x_4966_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4966_, 0, v___x_4951_);
lean_ctor_set(v___x_4966_, 1, v___x_4965_);
v___x_4967_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4967_, 0, v___x_4962_);
lean_ctor_set(v___x_4967_, 1, v___x_4966_);
v___x_4968_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4968_, 0, v___x_4967_);
if (v_isShared_4961_ == 0)
{
lean_ctor_set(v___x_4960_, 0, v___x_4968_);
v___x_4970_ = v___x_4960_;
goto v_reusejp_4969_;
}
else
{
lean_object* v_reuseFailAlloc_4971_; 
v_reuseFailAlloc_4971_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4971_, 0, v___x_4968_);
v___x_4970_ = v_reuseFailAlloc_4971_;
goto v_reusejp_4969_;
}
v_reusejp_4969_:
{
return v___x_4970_;
}
}
}
else
{
lean_object* v_a_4973_; lean_object* v___x_4975_; uint8_t v_isShared_4976_; uint8_t v_isSharedCheck_4980_; 
lean_dec_ref(v___x_4951_);
lean_dec_ref(v___x_4950_);
lean_dec_ref(v___x_4949_);
lean_dec_ref(v___x_4948_);
lean_dec_ref(v___x_4947_);
lean_dec(v_fst_4946_);
v_a_4973_ = lean_ctor_get(v___x_4957_, 0);
v_isSharedCheck_4980_ = !lean_is_exclusive(v___x_4957_);
if (v_isSharedCheck_4980_ == 0)
{
v___x_4975_ = v___x_4957_;
v_isShared_4976_ = v_isSharedCheck_4980_;
goto v_resetjp_4974_;
}
else
{
lean_inc(v_a_4973_);
lean_dec(v___x_4957_);
v___x_4975_ = lean_box(0);
v_isShared_4976_ = v_isSharedCheck_4980_;
goto v_resetjp_4974_;
}
v_resetjp_4974_:
{
lean_object* v___x_4978_; 
if (v_isShared_4976_ == 0)
{
v___x_4978_ = v___x_4975_;
goto v_reusejp_4977_;
}
else
{
lean_object* v_reuseFailAlloc_4979_; 
v_reuseFailAlloc_4979_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4979_, 0, v_a_4973_);
v___x_4978_ = v_reuseFailAlloc_4979_;
goto v_reusejp_4977_;
}
v_reusejp_4977_:
{
return v___x_4978_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__14___redArg___lam__4___boxed(lean_object* v___x_4981_, lean_object* v___x_4982_, lean_object* v___f_4983_, lean_object* v_fst_4984_, lean_object* v___x_4985_, lean_object* v___x_4986_, lean_object* v___x_4987_, lean_object* v___x_4988_, lean_object* v___x_4989_, lean_object* v___y_4990_, lean_object* v___y_4991_, lean_object* v___y_4992_, lean_object* v___y_4993_, lean_object* v___y_4994_){
_start:
{
lean_object* v_res_4995_; 
v_res_4995_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__14___redArg___lam__4(v___x_4981_, v___x_4982_, v___f_4983_, v_fst_4984_, v___x_4985_, v___x_4986_, v___x_4987_, v___x_4988_, v___x_4989_, v___y_4990_, v___y_4991_, v___y_4992_, v___y_4993_);
lean_dec(v___y_4993_);
lean_dec_ref(v___y_4992_);
lean_dec(v___y_4991_);
lean_dec_ref(v___y_4990_);
return v_res_4995_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__14___redArg___lam__5(lean_object* v_args_4996_, lean_object* v_ys_4997_, lean_object* v_ys2_4998_, lean_object* v_ys3_4999_, lean_object* v_onAlt_5000_, lean_object* v_a_5001_, uint8_t v___x_5002_, uint8_t v_useSplitter_5003_, lean_object* v___x_5004_, lean_object* v_ys4_5005_, lean_object* v_altType_5006_, lean_object* v___y_5007_, lean_object* v___y_5008_, lean_object* v___y_5009_, lean_object* v___y_5010_){
_start:
{
lean_object* v_a_5013_; lean_object* v___x_5022_; lean_object* v___x_5023_; 
lean_inc_ref(v_args_4996_);
v___x_5022_ = l_Array_append___redArg(v_args_4996_, v_ys3_4999_);
v___x_5023_ = l_Lean_Meta_instantiateLambda(v___x_5004_, v___x_5022_, v___y_5007_, v___y_5008_, v___y_5009_, v___y_5010_);
lean_dec_ref(v___x_5022_);
if (lean_obj_tag(v___x_5023_) == 0)
{
lean_object* v_a_5024_; 
v_a_5024_ = lean_ctor_get(v___x_5023_, 0);
lean_inc(v_a_5024_);
lean_dec_ref_known(v___x_5023_, 1);
v_a_5013_ = v_a_5024_;
goto v___jp_5012_;
}
else
{
lean_object* v_a_5025_; uint8_t v___x_5026_; 
v_a_5025_ = lean_ctor_get(v___x_5023_, 0);
v___x_5026_ = l_Lean_Exception_isInterrupt(v_a_5025_);
if (v___x_5026_ == 0)
{
uint8_t v___x_5027_; 
lean_inc(v_a_5025_);
v___x_5027_ = l_Lean_Exception_isRuntime(v_a_5025_);
if (v___x_5027_ == 0)
{
lean_object* v___x_5028_; lean_object* v___x_5029_; 
lean_dec_ref_known(v___x_5023_, 1);
v___x_5028_ = lean_obj_once(&l___private_Lean_Meta_Match_MatcherApp_Transform_0__Lean_Meta_MatcherApp_updateAlts___lam__1___closed__3, &l___private_Lean_Meta_Match_MatcherApp_Transform_0__Lean_Meta_MatcherApp_updateAlts___lam__1___closed__3_once, _init_l___private_Lean_Meta_Match_MatcherApp_Transform_0__Lean_Meta_MatcherApp_updateAlts___lam__1___closed__3);
v___x_5029_ = l_Lean_throwError___at___00__private_Lean_Meta_Match_MatcherApp_Transform_0__Lean_Meta_MatcherApp_updateAlts_spec__0___redArg(v___x_5028_, v___y_5007_, v___y_5008_, v___y_5009_, v___y_5010_);
if (lean_obj_tag(v___x_5029_) == 0)
{
lean_object* v_a_5030_; 
v_a_5030_ = lean_ctor_get(v___x_5029_, 0);
lean_inc(v_a_5030_);
lean_dec_ref_known(v___x_5029_, 1);
v_a_5013_ = v_a_5030_;
goto v___jp_5012_;
}
else
{
lean_dec_ref(v_altType_5006_);
lean_dec_ref(v_ys4_5005_);
lean_dec(v_a_5001_);
lean_dec_ref(v_onAlt_5000_);
lean_dec_ref(v_ys3_4999_);
lean_dec_ref(v_ys2_4998_);
lean_dec_ref(v_ys_4997_);
lean_dec_ref(v_args_4996_);
return v___x_5029_;
}
}
else
{
lean_dec_ref(v_altType_5006_);
lean_dec_ref(v_ys4_5005_);
lean_dec(v_a_5001_);
lean_dec_ref(v_onAlt_5000_);
lean_dec_ref(v_ys3_4999_);
lean_dec_ref(v_ys2_4998_);
lean_dec_ref(v_ys_4997_);
lean_dec_ref(v_args_4996_);
return v___x_5023_;
}
}
else
{
lean_dec_ref(v_altType_5006_);
lean_dec_ref(v_ys4_5005_);
lean_dec(v_a_5001_);
lean_dec_ref(v_onAlt_5000_);
lean_dec_ref(v_ys3_4999_);
lean_dec_ref(v_ys2_4998_);
lean_dec_ref(v_ys_4997_);
lean_dec_ref(v_args_4996_);
return v___x_5023_;
}
}
v___jp_5012_:
{
lean_object* v___x_5014_; lean_object* v___x_5015_; 
lean_inc_ref(v_ys4_5005_);
lean_inc_ref(v_ys3_4999_);
lean_inc_ref(v_ys2_4998_);
lean_inc_ref(v_ys_4997_);
v___x_5014_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_5014_, 0, v_args_4996_);
lean_ctor_set(v___x_5014_, 1, v_ys_4997_);
lean_ctor_set(v___x_5014_, 2, v_ys2_4998_);
lean_ctor_set(v___x_5014_, 3, v_ys3_4999_);
lean_ctor_set(v___x_5014_, 4, v_ys4_5005_);
lean_inc(v___y_5010_);
lean_inc_ref(v___y_5009_);
lean_inc(v___y_5008_);
lean_inc_ref(v___y_5007_);
v___x_5015_ = lean_apply_9(v_onAlt_5000_, v_a_5001_, v_altType_5006_, v___x_5014_, v_a_5013_, v___y_5007_, v___y_5008_, v___y_5009_, v___y_5010_, lean_box(0));
if (lean_obj_tag(v___x_5015_) == 0)
{
lean_object* v_a_5016_; lean_object* v___x_5017_; lean_object* v___x_5018_; lean_object* v___x_5019_; uint8_t v___x_5020_; lean_object* v___x_5021_; 
v_a_5016_ = lean_ctor_get(v___x_5015_, 0);
lean_inc(v_a_5016_);
lean_dec_ref_known(v___x_5015_, 1);
v___x_5017_ = l_Array_append___redArg(v_ys_4997_, v_ys2_4998_);
lean_dec_ref(v_ys2_4998_);
v___x_5018_ = l_Array_append___redArg(v___x_5017_, v_ys3_4999_);
lean_dec_ref(v_ys3_4999_);
v___x_5019_ = l_Array_append___redArg(v___x_5018_, v_ys4_5005_);
lean_dec_ref(v_ys4_5005_);
v___x_5020_ = 1;
v___x_5021_ = l_Lean_Meta_mkLambdaFVars(v___x_5019_, v_a_5016_, v___x_5002_, v_useSplitter_5003_, v___x_5002_, v_useSplitter_5003_, v___x_5020_, v___y_5007_, v___y_5008_, v___y_5009_, v___y_5010_);
lean_dec_ref(v___x_5019_);
return v___x_5021_;
}
else
{
lean_dec_ref(v_ys4_5005_);
lean_dec_ref(v_ys3_4999_);
lean_dec_ref(v_ys2_4998_);
lean_dec_ref(v_ys_4997_);
return v___x_5015_;
}
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__14___redArg___lam__5___boxed(lean_object* v_args_5031_, lean_object* v_ys_5032_, lean_object* v_ys2_5033_, lean_object* v_ys3_5034_, lean_object* v_onAlt_5035_, lean_object* v_a_5036_, lean_object* v___x_5037_, lean_object* v_useSplitter_5038_, lean_object* v___x_5039_, lean_object* v_ys4_5040_, lean_object* v_altType_5041_, lean_object* v___y_5042_, lean_object* v___y_5043_, lean_object* v___y_5044_, lean_object* v___y_5045_, lean_object* v___y_5046_){
_start:
{
uint8_t v___x_33730__boxed_5047_; uint8_t v_useSplitter_boxed_5048_; lean_object* v_res_5049_; 
v___x_33730__boxed_5047_ = lean_unbox(v___x_5037_);
v_useSplitter_boxed_5048_ = lean_unbox(v_useSplitter_5038_);
v_res_5049_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__14___redArg___lam__5(v_args_5031_, v_ys_5032_, v_ys2_5033_, v_ys3_5034_, v_onAlt_5035_, v_a_5036_, v___x_33730__boxed_5047_, v_useSplitter_boxed_5048_, v___x_5039_, v_ys4_5040_, v_altType_5041_, v___y_5042_, v___y_5043_, v___y_5044_, v___y_5045_);
lean_dec(v___y_5045_);
lean_dec_ref(v___y_5044_);
lean_dec(v___y_5043_);
lean_dec_ref(v___y_5042_);
return v_res_5049_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__14___redArg___lam__1(lean_object* v_args_5050_, lean_object* v_ys_5051_, lean_object* v_ys2_5052_, lean_object* v_onAlt_5053_, lean_object* v_a_5054_, uint8_t v___x_5055_, uint8_t v_useSplitter_5056_, lean_object* v___x_5057_, lean_object* v_extraEqualities_5058_, lean_object* v_ys3_5059_, lean_object* v_altType_5060_, lean_object* v___y_5061_, lean_object* v___y_5062_, lean_object* v___y_5063_, lean_object* v___y_5064_){
_start:
{
lean_object* v___x_5066_; lean_object* v___x_5067_; lean_object* v___f_5068_; lean_object* v___x_5069_; lean_object* v___x_5070_; 
v___x_5066_ = lean_box(v___x_5055_);
v___x_5067_ = lean_box(v_useSplitter_5056_);
v___f_5068_ = lean_alloc_closure((void*)(l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__14___redArg___lam__5___boxed), 16, 9);
lean_closure_set(v___f_5068_, 0, v_args_5050_);
lean_closure_set(v___f_5068_, 1, v_ys_5051_);
lean_closure_set(v___f_5068_, 2, v_ys2_5052_);
lean_closure_set(v___f_5068_, 3, v_ys3_5059_);
lean_closure_set(v___f_5068_, 4, v_onAlt_5053_);
lean_closure_set(v___f_5068_, 5, v_a_5054_);
lean_closure_set(v___f_5068_, 6, v___x_5066_);
lean_closure_set(v___f_5068_, 7, v___x_5067_);
lean_closure_set(v___f_5068_, 8, v___x_5057_);
v___x_5069_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_5069_, 0, v_extraEqualities_5058_);
v___x_5070_ = l_Lean_Meta_forallBoundedTelescope___at___00Lean_Meta_MatcherApp_refineThrough_spec__1___redArg(v_altType_5060_, v___x_5069_, v___f_5068_, v___x_5055_, v___x_5055_, v___y_5061_, v___y_5062_, v___y_5063_, v___y_5064_);
return v___x_5070_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__14___redArg___lam__1___boxed(lean_object* v_args_5071_, lean_object* v_ys_5072_, lean_object* v_ys2_5073_, lean_object* v_onAlt_5074_, lean_object* v_a_5075_, lean_object* v___x_5076_, lean_object* v_useSplitter_5077_, lean_object* v___x_5078_, lean_object* v_extraEqualities_5079_, lean_object* v_ys3_5080_, lean_object* v_altType_5081_, lean_object* v___y_5082_, lean_object* v___y_5083_, lean_object* v___y_5084_, lean_object* v___y_5085_, lean_object* v___y_5086_){
_start:
{
uint8_t v___x_33792__boxed_5087_; uint8_t v_useSplitter_boxed_5088_; lean_object* v_res_5089_; 
v___x_33792__boxed_5087_ = lean_unbox(v___x_5076_);
v_useSplitter_boxed_5088_ = lean_unbox(v_useSplitter_5077_);
v_res_5089_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__14___redArg___lam__1(v_args_5071_, v_ys_5072_, v_ys2_5073_, v_onAlt_5074_, v_a_5075_, v___x_33792__boxed_5087_, v_useSplitter_boxed_5088_, v___x_5078_, v_extraEqualities_5079_, v_ys3_5080_, v_altType_5081_, v___y_5082_, v___y_5083_, v___y_5084_, v___y_5085_);
lean_dec(v___y_5085_);
lean_dec_ref(v___y_5084_);
lean_dec(v___y_5083_);
lean_dec_ref(v___y_5082_);
return v_res_5089_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__14___redArg___lam__2(lean_object* v_args_5090_, lean_object* v_ys_5091_, lean_object* v_onAlt_5092_, lean_object* v_a_5093_, uint8_t v___x_5094_, uint8_t v_useSplitter_5095_, lean_object* v___x_5096_, lean_object* v_extraEqualities_5097_, lean_object* v_numDiscrEqs_5098_, lean_object* v_ys2_5099_, lean_object* v_altType_5100_, lean_object* v___y_5101_, lean_object* v___y_5102_, lean_object* v___y_5103_, lean_object* v___y_5104_){
_start:
{
lean_object* v___x_5106_; lean_object* v___x_5107_; lean_object* v___f_5108_; lean_object* v___x_5109_; lean_object* v___x_5110_; 
v___x_5106_ = lean_box(v___x_5094_);
v___x_5107_ = lean_box(v_useSplitter_5095_);
v___f_5108_ = lean_alloc_closure((void*)(l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__14___redArg___lam__1___boxed), 16, 9);
lean_closure_set(v___f_5108_, 0, v_args_5090_);
lean_closure_set(v___f_5108_, 1, v_ys_5091_);
lean_closure_set(v___f_5108_, 2, v_ys2_5099_);
lean_closure_set(v___f_5108_, 3, v_onAlt_5092_);
lean_closure_set(v___f_5108_, 4, v_a_5093_);
lean_closure_set(v___f_5108_, 5, v___x_5106_);
lean_closure_set(v___f_5108_, 6, v___x_5107_);
lean_closure_set(v___f_5108_, 7, v___x_5096_);
lean_closure_set(v___f_5108_, 8, v_extraEqualities_5097_);
v___x_5109_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_5109_, 0, v_numDiscrEqs_5098_);
v___x_5110_ = l_Lean_Meta_forallBoundedTelescope___at___00Lean_Meta_MatcherApp_refineThrough_spec__1___redArg(v_altType_5100_, v___x_5109_, v___f_5108_, v___x_5094_, v___x_5094_, v___y_5101_, v___y_5102_, v___y_5103_, v___y_5104_);
return v___x_5110_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__14___redArg___lam__2___boxed(lean_object* v_args_5111_, lean_object* v_ys_5112_, lean_object* v_onAlt_5113_, lean_object* v_a_5114_, lean_object* v___x_5115_, lean_object* v_useSplitter_5116_, lean_object* v___x_5117_, lean_object* v_extraEqualities_5118_, lean_object* v_numDiscrEqs_5119_, lean_object* v_ys2_5120_, lean_object* v_altType_5121_, lean_object* v___y_5122_, lean_object* v___y_5123_, lean_object* v___y_5124_, lean_object* v___y_5125_, lean_object* v___y_5126_){
_start:
{
uint8_t v___x_33823__boxed_5127_; uint8_t v_useSplitter_boxed_5128_; lean_object* v_res_5129_; 
v___x_33823__boxed_5127_ = lean_unbox(v___x_5115_);
v_useSplitter_boxed_5128_ = lean_unbox(v_useSplitter_5116_);
v_res_5129_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__14___redArg___lam__2(v_args_5111_, v_ys_5112_, v_onAlt_5113_, v_a_5114_, v___x_33823__boxed_5127_, v_useSplitter_boxed_5128_, v___x_5117_, v_extraEqualities_5118_, v_numDiscrEqs_5119_, v_ys2_5120_, v_altType_5121_, v___y_5122_, v___y_5123_, v___y_5124_, v___y_5125_);
lean_dec(v___y_5125_);
lean_dec_ref(v___y_5124_);
lean_dec(v___y_5123_);
lean_dec_ref(v___y_5122_);
return v_res_5129_;
}
}
static lean_object* _init_l_panic___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__11___closed__0(void){
_start:
{
lean_object* v___x_5130_; 
v___x_5130_ = l_instMonadEIO___redArg();
return v___x_5130_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__11(lean_object* v_msg_5135_, lean_object* v___y_5136_, lean_object* v___y_5137_, lean_object* v___y_5138_, lean_object* v___y_5139_){
_start:
{
lean_object* v___x_5141_; lean_object* v___x_5142_; lean_object* v_toApplicative_5143_; lean_object* v___x_5145_; uint8_t v_isShared_5146_; uint8_t v_isSharedCheck_5204_; 
v___x_5141_ = lean_obj_once(&l_panic___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__11___closed__0, &l_panic___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__11___closed__0_once, _init_l_panic___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__11___closed__0);
v___x_5142_ = l_StateRefT_x27_instMonad___redArg(v___x_5141_);
v_toApplicative_5143_ = lean_ctor_get(v___x_5142_, 0);
v_isSharedCheck_5204_ = !lean_is_exclusive(v___x_5142_);
if (v_isSharedCheck_5204_ == 0)
{
lean_object* v_unused_5205_; 
v_unused_5205_ = lean_ctor_get(v___x_5142_, 1);
lean_dec(v_unused_5205_);
v___x_5145_ = v___x_5142_;
v_isShared_5146_ = v_isSharedCheck_5204_;
goto v_resetjp_5144_;
}
else
{
lean_inc(v_toApplicative_5143_);
lean_dec(v___x_5142_);
v___x_5145_ = lean_box(0);
v_isShared_5146_ = v_isSharedCheck_5204_;
goto v_resetjp_5144_;
}
v_resetjp_5144_:
{
lean_object* v_toFunctor_5147_; lean_object* v_toSeq_5148_; lean_object* v_toSeqLeft_5149_; lean_object* v_toSeqRight_5150_; lean_object* v___x_5152_; uint8_t v_isShared_5153_; uint8_t v_isSharedCheck_5202_; 
v_toFunctor_5147_ = lean_ctor_get(v_toApplicative_5143_, 0);
v_toSeq_5148_ = lean_ctor_get(v_toApplicative_5143_, 2);
v_toSeqLeft_5149_ = lean_ctor_get(v_toApplicative_5143_, 3);
v_toSeqRight_5150_ = lean_ctor_get(v_toApplicative_5143_, 4);
v_isSharedCheck_5202_ = !lean_is_exclusive(v_toApplicative_5143_);
if (v_isSharedCheck_5202_ == 0)
{
lean_object* v_unused_5203_; 
v_unused_5203_ = lean_ctor_get(v_toApplicative_5143_, 1);
lean_dec(v_unused_5203_);
v___x_5152_ = v_toApplicative_5143_;
v_isShared_5153_ = v_isSharedCheck_5202_;
goto v_resetjp_5151_;
}
else
{
lean_inc(v_toSeqRight_5150_);
lean_inc(v_toSeqLeft_5149_);
lean_inc(v_toSeq_5148_);
lean_inc(v_toFunctor_5147_);
lean_dec(v_toApplicative_5143_);
v___x_5152_ = lean_box(0);
v_isShared_5153_ = v_isSharedCheck_5202_;
goto v_resetjp_5151_;
}
v_resetjp_5151_:
{
lean_object* v___f_5154_; lean_object* v___f_5155_; lean_object* v___f_5156_; lean_object* v___f_5157_; lean_object* v___x_5158_; lean_object* v___f_5159_; lean_object* v___f_5160_; lean_object* v___f_5161_; lean_object* v___x_5163_; 
v___f_5154_ = ((lean_object*)(l_panic___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__11___closed__1));
v___f_5155_ = ((lean_object*)(l_panic___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__11___closed__2));
lean_inc_ref(v_toFunctor_5147_);
v___f_5156_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__0), 6, 1);
lean_closure_set(v___f_5156_, 0, v_toFunctor_5147_);
v___f_5157_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_5157_, 0, v_toFunctor_5147_);
v___x_5158_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5158_, 0, v___f_5156_);
lean_ctor_set(v___x_5158_, 1, v___f_5157_);
v___f_5159_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_5159_, 0, v_toSeqRight_5150_);
v___f_5160_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__3), 6, 1);
lean_closure_set(v___f_5160_, 0, v_toSeqLeft_5149_);
v___f_5161_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__4), 6, 1);
lean_closure_set(v___f_5161_, 0, v_toSeq_5148_);
if (v_isShared_5153_ == 0)
{
lean_ctor_set(v___x_5152_, 4, v___f_5159_);
lean_ctor_set(v___x_5152_, 3, v___f_5160_);
lean_ctor_set(v___x_5152_, 2, v___f_5161_);
lean_ctor_set(v___x_5152_, 1, v___f_5154_);
lean_ctor_set(v___x_5152_, 0, v___x_5158_);
v___x_5163_ = v___x_5152_;
goto v_reusejp_5162_;
}
else
{
lean_object* v_reuseFailAlloc_5201_; 
v_reuseFailAlloc_5201_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_5201_, 0, v___x_5158_);
lean_ctor_set(v_reuseFailAlloc_5201_, 1, v___f_5154_);
lean_ctor_set(v_reuseFailAlloc_5201_, 2, v___f_5161_);
lean_ctor_set(v_reuseFailAlloc_5201_, 3, v___f_5160_);
lean_ctor_set(v_reuseFailAlloc_5201_, 4, v___f_5159_);
v___x_5163_ = v_reuseFailAlloc_5201_;
goto v_reusejp_5162_;
}
v_reusejp_5162_:
{
lean_object* v___x_5165_; 
if (v_isShared_5146_ == 0)
{
lean_ctor_set(v___x_5145_, 1, v___f_5155_);
lean_ctor_set(v___x_5145_, 0, v___x_5163_);
v___x_5165_ = v___x_5145_;
goto v_reusejp_5164_;
}
else
{
lean_object* v_reuseFailAlloc_5200_; 
v_reuseFailAlloc_5200_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5200_, 0, v___x_5163_);
lean_ctor_set(v_reuseFailAlloc_5200_, 1, v___f_5155_);
v___x_5165_ = v_reuseFailAlloc_5200_;
goto v_reusejp_5164_;
}
v_reusejp_5164_:
{
lean_object* v___x_5166_; lean_object* v_toApplicative_5167_; lean_object* v___x_5169_; uint8_t v_isShared_5170_; uint8_t v_isSharedCheck_5198_; 
v___x_5166_ = l_StateRefT_x27_instMonad___redArg(v___x_5165_);
v_toApplicative_5167_ = lean_ctor_get(v___x_5166_, 0);
v_isSharedCheck_5198_ = !lean_is_exclusive(v___x_5166_);
if (v_isSharedCheck_5198_ == 0)
{
lean_object* v_unused_5199_; 
v_unused_5199_ = lean_ctor_get(v___x_5166_, 1);
lean_dec(v_unused_5199_);
v___x_5169_ = v___x_5166_;
v_isShared_5170_ = v_isSharedCheck_5198_;
goto v_resetjp_5168_;
}
else
{
lean_inc(v_toApplicative_5167_);
lean_dec(v___x_5166_);
v___x_5169_ = lean_box(0);
v_isShared_5170_ = v_isSharedCheck_5198_;
goto v_resetjp_5168_;
}
v_resetjp_5168_:
{
lean_object* v_toFunctor_5171_; lean_object* v_toSeq_5172_; lean_object* v_toSeqLeft_5173_; lean_object* v_toSeqRight_5174_; lean_object* v___x_5176_; uint8_t v_isShared_5177_; uint8_t v_isSharedCheck_5196_; 
v_toFunctor_5171_ = lean_ctor_get(v_toApplicative_5167_, 0);
v_toSeq_5172_ = lean_ctor_get(v_toApplicative_5167_, 2);
v_toSeqLeft_5173_ = lean_ctor_get(v_toApplicative_5167_, 3);
v_toSeqRight_5174_ = lean_ctor_get(v_toApplicative_5167_, 4);
v_isSharedCheck_5196_ = !lean_is_exclusive(v_toApplicative_5167_);
if (v_isSharedCheck_5196_ == 0)
{
lean_object* v_unused_5197_; 
v_unused_5197_ = lean_ctor_get(v_toApplicative_5167_, 1);
lean_dec(v_unused_5197_);
v___x_5176_ = v_toApplicative_5167_;
v_isShared_5177_ = v_isSharedCheck_5196_;
goto v_resetjp_5175_;
}
else
{
lean_inc(v_toSeqRight_5174_);
lean_inc(v_toSeqLeft_5173_);
lean_inc(v_toSeq_5172_);
lean_inc(v_toFunctor_5171_);
lean_dec(v_toApplicative_5167_);
v___x_5176_ = lean_box(0);
v_isShared_5177_ = v_isSharedCheck_5196_;
goto v_resetjp_5175_;
}
v_resetjp_5175_:
{
lean_object* v___f_5178_; lean_object* v___f_5179_; lean_object* v___f_5180_; lean_object* v___f_5181_; lean_object* v___x_5182_; lean_object* v___f_5183_; lean_object* v___f_5184_; lean_object* v___f_5185_; lean_object* v___x_5187_; 
v___f_5178_ = ((lean_object*)(l_panic___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__11___closed__3));
v___f_5179_ = ((lean_object*)(l_panic___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__11___closed__4));
lean_inc_ref(v_toFunctor_5171_);
v___f_5180_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__0), 6, 1);
lean_closure_set(v___f_5180_, 0, v_toFunctor_5171_);
v___f_5181_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_5181_, 0, v_toFunctor_5171_);
v___x_5182_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5182_, 0, v___f_5180_);
lean_ctor_set(v___x_5182_, 1, v___f_5181_);
v___f_5183_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_5183_, 0, v_toSeqRight_5174_);
v___f_5184_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__3), 6, 1);
lean_closure_set(v___f_5184_, 0, v_toSeqLeft_5173_);
v___f_5185_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__4), 6, 1);
lean_closure_set(v___f_5185_, 0, v_toSeq_5172_);
if (v_isShared_5177_ == 0)
{
lean_ctor_set(v___x_5176_, 4, v___f_5183_);
lean_ctor_set(v___x_5176_, 3, v___f_5184_);
lean_ctor_set(v___x_5176_, 2, v___f_5185_);
lean_ctor_set(v___x_5176_, 1, v___f_5178_);
lean_ctor_set(v___x_5176_, 0, v___x_5182_);
v___x_5187_ = v___x_5176_;
goto v_reusejp_5186_;
}
else
{
lean_object* v_reuseFailAlloc_5195_; 
v_reuseFailAlloc_5195_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_5195_, 0, v___x_5182_);
lean_ctor_set(v_reuseFailAlloc_5195_, 1, v___f_5178_);
lean_ctor_set(v_reuseFailAlloc_5195_, 2, v___f_5185_);
lean_ctor_set(v_reuseFailAlloc_5195_, 3, v___f_5184_);
lean_ctor_set(v_reuseFailAlloc_5195_, 4, v___f_5183_);
v___x_5187_ = v_reuseFailAlloc_5195_;
goto v_reusejp_5186_;
}
v_reusejp_5186_:
{
lean_object* v___x_5189_; 
if (v_isShared_5170_ == 0)
{
lean_ctor_set(v___x_5169_, 1, v___f_5179_);
lean_ctor_set(v___x_5169_, 0, v___x_5187_);
v___x_5189_ = v___x_5169_;
goto v_reusejp_5188_;
}
else
{
lean_object* v_reuseFailAlloc_5194_; 
v_reuseFailAlloc_5194_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5194_, 0, v___x_5187_);
lean_ctor_set(v_reuseFailAlloc_5194_, 1, v___f_5179_);
v___x_5189_ = v_reuseFailAlloc_5194_;
goto v_reusejp_5188_;
}
v_reusejp_5188_:
{
lean_object* v___x_5190_; lean_object* v___x_5191_; lean_object* v___x_27750__overap_5192_; lean_object* v___x_5193_; 
v___x_5190_ = l_Lean_instInhabitedExpr;
v___x_5191_ = l_instInhabitedOfMonad___redArg(v___x_5189_, v___x_5190_);
v___x_27750__overap_5192_ = lean_panic_fn_borrowed(v___x_5191_, v_msg_5135_);
lean_dec(v___x_5191_);
lean_inc(v___y_5139_);
lean_inc_ref(v___y_5138_);
lean_inc(v___y_5137_);
lean_inc_ref(v___y_5136_);
v___x_5193_ = lean_apply_5(v___x_27750__overap_5192_, v___y_5136_, v___y_5137_, v___y_5138_, v___y_5139_, lean_box(0));
return v___x_5193_;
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
LEAN_EXPORT lean_object* l_panic___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__11___boxed(lean_object* v_msg_5206_, lean_object* v___y_5207_, lean_object* v___y_5208_, lean_object* v___y_5209_, lean_object* v___y_5210_, lean_object* v___y_5211_){
_start:
{
lean_object* v_res_5212_; 
v_res_5212_ = l_panic___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__11(v_msg_5206_, v___y_5207_, v___y_5208_, v___y_5209_, v___y_5210_);
lean_dec(v___y_5210_);
lean_dec_ref(v___y_5209_);
lean_dec(v___y_5208_);
lean_dec_ref(v___y_5207_);
return v_res_5212_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__14___redArg___lam__3(lean_object* v___x_5213_, lean_object* v_onAlt_5214_, lean_object* v_a_5215_, uint8_t v___x_5216_, uint8_t v_useSplitter_5217_, lean_object* v___x_5218_, lean_object* v_extraEqualities_5219_, lean_object* v_numDiscrEqs_5220_, lean_object* v___x_5221_, lean_object* v___x_5222_, lean_object* v_ys_5223_, lean_object* v_args_5224_, lean_object* v___y_5225_, lean_object* v___y_5226_, lean_object* v___y_5227_, lean_object* v___y_5228_){
_start:
{
lean_object* v_numFields_5230_; lean_object* v_numOverlaps_5231_; uint8_t v_hasUnitThunk_5232_; lean_object* v___x_5233_; uint8_t v___x_5234_; 
v_numFields_5230_ = lean_ctor_get(v___x_5213_, 0);
v_numOverlaps_5231_ = lean_ctor_get(v___x_5213_, 1);
v_hasUnitThunk_5232_ = lean_ctor_get_uint8(v___x_5213_, sizeof(void*)*2);
v___x_5233_ = lean_array_get_size(v_ys_5223_);
v___x_5234_ = lean_nat_dec_eq(v___x_5233_, v_numFields_5230_);
if (v___x_5234_ == 0)
{
lean_object* v___x_5235_; lean_object* v___x_5236_; 
lean_dec_ref(v_args_5224_);
lean_dec_ref(v_ys_5223_);
lean_dec_ref(v___x_5221_);
lean_dec(v_numDiscrEqs_5220_);
lean_dec(v_extraEqualities_5219_);
lean_dec_ref(v___x_5218_);
lean_dec(v_a_5215_);
lean_dec_ref(v_onAlt_5214_);
v___x_5235_ = lean_obj_once(&l_Lean_Meta_MatcherApp_transform___redArg___lam__43___closed__3, &l_Lean_Meta_MatcherApp_transform___redArg___lam__43___closed__3_once, _init_l_Lean_Meta_MatcherApp_transform___redArg___lam__43___closed__3);
v___x_5236_ = l_panic___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__11(v___x_5235_, v___y_5225_, v___y_5226_, v___y_5227_, v___y_5228_);
return v___x_5236_;
}
else
{
lean_object* v___x_5237_; lean_object* v___x_5238_; lean_object* v___f_5239_; lean_object* v_altType_5241_; lean_object* v___y_5242_; lean_object* v___y_5243_; lean_object* v___y_5244_; lean_object* v___y_5245_; lean_object* v___x_5255_; 
v___x_5237_ = lean_box(v___x_5216_);
v___x_5238_ = lean_box(v_useSplitter_5217_);
lean_inc_ref(v_ys_5223_);
v___f_5239_ = lean_alloc_closure((void*)(l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__14___redArg___lam__2___boxed), 16, 9);
lean_closure_set(v___f_5239_, 0, v_args_5224_);
lean_closure_set(v___f_5239_, 1, v_ys_5223_);
lean_closure_set(v___f_5239_, 2, v_onAlt_5214_);
lean_closure_set(v___f_5239_, 3, v_a_5215_);
lean_closure_set(v___f_5239_, 4, v___x_5237_);
lean_closure_set(v___f_5239_, 5, v___x_5238_);
lean_closure_set(v___f_5239_, 6, v___x_5218_);
lean_closure_set(v___f_5239_, 7, v_extraEqualities_5219_);
lean_closure_set(v___f_5239_, 8, v_numDiscrEqs_5220_);
v___x_5255_ = l_Lean_Meta_instantiateForall(v___x_5221_, v_ys_5223_, v___y_5225_, v___y_5226_, v___y_5227_, v___y_5228_);
lean_dec_ref(v_ys_5223_);
if (lean_obj_tag(v___x_5255_) == 0)
{
if (v_hasUnitThunk_5232_ == 0)
{
lean_object* v_a_5256_; 
v_a_5256_ = lean_ctor_get(v___x_5255_, 0);
lean_inc(v_a_5256_);
lean_dec_ref_known(v___x_5255_, 1);
v_altType_5241_ = v_a_5256_;
v___y_5242_ = v___y_5225_;
v___y_5243_ = v___y_5226_;
v___y_5244_ = v___y_5227_;
v___y_5245_ = v___y_5228_;
goto v___jp_5240_;
}
else
{
lean_object* v_a_5257_; lean_object* v___x_5258_; lean_object* v___x_5259_; lean_object* v___x_5260_; lean_object* v___x_5261_; 
v_a_5257_ = lean_ctor_get(v___x_5255_, 0);
lean_inc(v_a_5257_);
lean_dec_ref_known(v___x_5255_, 1);
v___x_5258_ = lean_obj_once(&l_Lean_Meta_MatcherApp_transform___redArg___lam__44___closed__2, &l_Lean_Meta_MatcherApp_transform___redArg___lam__44___closed__2_once, _init_l_Lean_Meta_MatcherApp_transform___redArg___lam__44___closed__2);
v___x_5259_ = lean_mk_empty_array_with_capacity(v___x_5222_);
v___x_5260_ = lean_array_push(v___x_5259_, v___x_5258_);
v___x_5261_ = l_Lean_Meta_instantiateForall(v_a_5257_, v___x_5260_, v___y_5225_, v___y_5226_, v___y_5227_, v___y_5228_);
lean_dec_ref(v___x_5260_);
if (lean_obj_tag(v___x_5261_) == 0)
{
lean_object* v_a_5262_; 
v_a_5262_ = lean_ctor_get(v___x_5261_, 0);
lean_inc(v_a_5262_);
lean_dec_ref_known(v___x_5261_, 1);
v_altType_5241_ = v_a_5262_;
v___y_5242_ = v___y_5225_;
v___y_5243_ = v___y_5226_;
v___y_5244_ = v___y_5227_;
v___y_5245_ = v___y_5228_;
goto v___jp_5240_;
}
else
{
lean_dec_ref(v___f_5239_);
return v___x_5261_;
}
}
}
else
{
lean_dec_ref(v___f_5239_);
return v___x_5255_;
}
v___jp_5240_:
{
lean_object* v___x_5246_; lean_object* v___x_5247_; 
lean_inc(v_numOverlaps_5231_);
v___x_5246_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_5246_, 0, v_numOverlaps_5231_);
v___x_5247_ = l_Lean_Meta_forallBoundedTelescope___at___00Lean_Meta_MatcherApp_refineThrough_spec__1___redArg(v_altType_5241_, v___x_5246_, v___f_5239_, v___x_5216_, v___x_5216_, v___y_5242_, v___y_5243_, v___y_5244_, v___y_5245_);
if (lean_obj_tag(v___x_5247_) == 0)
{
if (v_hasUnitThunk_5232_ == 0)
{
return v___x_5247_;
}
else
{
lean_object* v_a_5248_; lean_object* v___x_5249_; lean_object* v___x_5250_; lean_object* v___x_5251_; lean_object* v___x_5252_; lean_object* v___x_5253_; lean_object* v___x_5254_; 
v_a_5248_ = lean_ctor_get(v___x_5247_, 0);
lean_inc(v_a_5248_);
lean_dec_ref_known(v___x_5247_, 1);
v___x_5249_ = ((lean_object*)(l_Lean_Meta_MatcherApp_transform___redArg___lam__34___closed__2));
v___x_5250_ = lean_unsigned_to_nat(2u);
v___x_5251_ = lean_mk_empty_array_with_capacity(v___x_5250_);
lean_dec_ref(v___x_5251_);
v___x_5252_ = lean_obj_once(&l_Lean_Meta_MatcherApp_transform___redArg___lam__34___closed__6, &l_Lean_Meta_MatcherApp_transform___redArg___lam__34___closed__6_once, _init_l_Lean_Meta_MatcherApp_transform___redArg___lam__34___closed__6);
v___x_5253_ = lean_array_push(v___x_5252_, v_a_5248_);
v___x_5254_ = l_Lean_Meta_mkAppM(v___x_5249_, v___x_5253_, v___y_5242_, v___y_5243_, v___y_5244_, v___y_5245_);
return v___x_5254_;
}
}
else
{
return v___x_5247_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__14___redArg___lam__3___boxed(lean_object** _args){
lean_object* v___x_5263_ = _args[0];
lean_object* v_onAlt_5264_ = _args[1];
lean_object* v_a_5265_ = _args[2];
lean_object* v___x_5266_ = _args[3];
lean_object* v_useSplitter_5267_ = _args[4];
lean_object* v___x_5268_ = _args[5];
lean_object* v_extraEqualities_5269_ = _args[6];
lean_object* v_numDiscrEqs_5270_ = _args[7];
lean_object* v___x_5271_ = _args[8];
lean_object* v___x_5272_ = _args[9];
lean_object* v_ys_5273_ = _args[10];
lean_object* v_args_5274_ = _args[11];
lean_object* v___y_5275_ = _args[12];
lean_object* v___y_5276_ = _args[13];
lean_object* v___y_5277_ = _args[14];
lean_object* v___y_5278_ = _args[15];
lean_object* v___y_5279_ = _args[16];
_start:
{
uint8_t v___x_34025__boxed_5280_; uint8_t v_useSplitter_boxed_5281_; lean_object* v_res_5282_; 
v___x_34025__boxed_5280_ = lean_unbox(v___x_5266_);
v_useSplitter_boxed_5281_ = lean_unbox(v_useSplitter_5267_);
v_res_5282_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__14___redArg___lam__3(v___x_5263_, v_onAlt_5264_, v_a_5265_, v___x_34025__boxed_5280_, v_useSplitter_boxed_5281_, v___x_5268_, v_extraEqualities_5269_, v_numDiscrEqs_5270_, v___x_5271_, v___x_5272_, v_ys_5273_, v_args_5274_, v___y_5275_, v___y_5276_, v___y_5277_, v___y_5278_);
lean_dec(v___y_5278_);
lean_dec_ref(v___y_5277_);
lean_dec(v___y_5276_);
lean_dec_ref(v___y_5275_);
lean_dec(v___x_5272_);
lean_dec_ref(v___x_5263_);
return v_res_5282_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__12(lean_object* v_msg_5283_, lean_object* v___y_5284_, lean_object* v___y_5285_, lean_object* v___y_5286_, lean_object* v___y_5287_){
_start:
{
lean_object* v___x_5289_; lean_object* v___x_5290_; lean_object* v_toApplicative_5291_; lean_object* v___x_5293_; uint8_t v_isShared_5294_; uint8_t v_isSharedCheck_5352_; 
v___x_5289_ = lean_obj_once(&l_panic___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__11___closed__0, &l_panic___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__11___closed__0_once, _init_l_panic___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__11___closed__0);
v___x_5290_ = l_StateRefT_x27_instMonad___redArg(v___x_5289_);
v_toApplicative_5291_ = lean_ctor_get(v___x_5290_, 0);
v_isSharedCheck_5352_ = !lean_is_exclusive(v___x_5290_);
if (v_isSharedCheck_5352_ == 0)
{
lean_object* v_unused_5353_; 
v_unused_5353_ = lean_ctor_get(v___x_5290_, 1);
lean_dec(v_unused_5353_);
v___x_5293_ = v___x_5290_;
v_isShared_5294_ = v_isSharedCheck_5352_;
goto v_resetjp_5292_;
}
else
{
lean_inc(v_toApplicative_5291_);
lean_dec(v___x_5290_);
v___x_5293_ = lean_box(0);
v_isShared_5294_ = v_isSharedCheck_5352_;
goto v_resetjp_5292_;
}
v_resetjp_5292_:
{
lean_object* v_toFunctor_5295_; lean_object* v_toSeq_5296_; lean_object* v_toSeqLeft_5297_; lean_object* v_toSeqRight_5298_; lean_object* v___x_5300_; uint8_t v_isShared_5301_; uint8_t v_isSharedCheck_5350_; 
v_toFunctor_5295_ = lean_ctor_get(v_toApplicative_5291_, 0);
v_toSeq_5296_ = lean_ctor_get(v_toApplicative_5291_, 2);
v_toSeqLeft_5297_ = lean_ctor_get(v_toApplicative_5291_, 3);
v_toSeqRight_5298_ = lean_ctor_get(v_toApplicative_5291_, 4);
v_isSharedCheck_5350_ = !lean_is_exclusive(v_toApplicative_5291_);
if (v_isSharedCheck_5350_ == 0)
{
lean_object* v_unused_5351_; 
v_unused_5351_ = lean_ctor_get(v_toApplicative_5291_, 1);
lean_dec(v_unused_5351_);
v___x_5300_ = v_toApplicative_5291_;
v_isShared_5301_ = v_isSharedCheck_5350_;
goto v_resetjp_5299_;
}
else
{
lean_inc(v_toSeqRight_5298_);
lean_inc(v_toSeqLeft_5297_);
lean_inc(v_toSeq_5296_);
lean_inc(v_toFunctor_5295_);
lean_dec(v_toApplicative_5291_);
v___x_5300_ = lean_box(0);
v_isShared_5301_ = v_isSharedCheck_5350_;
goto v_resetjp_5299_;
}
v_resetjp_5299_:
{
lean_object* v___f_5302_; lean_object* v___f_5303_; lean_object* v___f_5304_; lean_object* v___f_5305_; lean_object* v___x_5306_; lean_object* v___f_5307_; lean_object* v___f_5308_; lean_object* v___f_5309_; lean_object* v___x_5311_; 
v___f_5302_ = ((lean_object*)(l_panic___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__11___closed__1));
v___f_5303_ = ((lean_object*)(l_panic___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__11___closed__2));
lean_inc_ref(v_toFunctor_5295_);
v___f_5304_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__0), 6, 1);
lean_closure_set(v___f_5304_, 0, v_toFunctor_5295_);
v___f_5305_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_5305_, 0, v_toFunctor_5295_);
v___x_5306_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5306_, 0, v___f_5304_);
lean_ctor_set(v___x_5306_, 1, v___f_5305_);
v___f_5307_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_5307_, 0, v_toSeqRight_5298_);
v___f_5308_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__3), 6, 1);
lean_closure_set(v___f_5308_, 0, v_toSeqLeft_5297_);
v___f_5309_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__4), 6, 1);
lean_closure_set(v___f_5309_, 0, v_toSeq_5296_);
if (v_isShared_5301_ == 0)
{
lean_ctor_set(v___x_5300_, 4, v___f_5307_);
lean_ctor_set(v___x_5300_, 3, v___f_5308_);
lean_ctor_set(v___x_5300_, 2, v___f_5309_);
lean_ctor_set(v___x_5300_, 1, v___f_5302_);
lean_ctor_set(v___x_5300_, 0, v___x_5306_);
v___x_5311_ = v___x_5300_;
goto v_reusejp_5310_;
}
else
{
lean_object* v_reuseFailAlloc_5349_; 
v_reuseFailAlloc_5349_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_5349_, 0, v___x_5306_);
lean_ctor_set(v_reuseFailAlloc_5349_, 1, v___f_5302_);
lean_ctor_set(v_reuseFailAlloc_5349_, 2, v___f_5309_);
lean_ctor_set(v_reuseFailAlloc_5349_, 3, v___f_5308_);
lean_ctor_set(v_reuseFailAlloc_5349_, 4, v___f_5307_);
v___x_5311_ = v_reuseFailAlloc_5349_;
goto v_reusejp_5310_;
}
v_reusejp_5310_:
{
lean_object* v___x_5313_; 
if (v_isShared_5294_ == 0)
{
lean_ctor_set(v___x_5293_, 1, v___f_5303_);
lean_ctor_set(v___x_5293_, 0, v___x_5311_);
v___x_5313_ = v___x_5293_;
goto v_reusejp_5312_;
}
else
{
lean_object* v_reuseFailAlloc_5348_; 
v_reuseFailAlloc_5348_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5348_, 0, v___x_5311_);
lean_ctor_set(v_reuseFailAlloc_5348_, 1, v___f_5303_);
v___x_5313_ = v_reuseFailAlloc_5348_;
goto v_reusejp_5312_;
}
v_reusejp_5312_:
{
lean_object* v___x_5314_; lean_object* v_toApplicative_5315_; lean_object* v___x_5317_; uint8_t v_isShared_5318_; uint8_t v_isSharedCheck_5346_; 
v___x_5314_ = l_StateRefT_x27_instMonad___redArg(v___x_5313_);
v_toApplicative_5315_ = lean_ctor_get(v___x_5314_, 0);
v_isSharedCheck_5346_ = !lean_is_exclusive(v___x_5314_);
if (v_isSharedCheck_5346_ == 0)
{
lean_object* v_unused_5347_; 
v_unused_5347_ = lean_ctor_get(v___x_5314_, 1);
lean_dec(v_unused_5347_);
v___x_5317_ = v___x_5314_;
v_isShared_5318_ = v_isSharedCheck_5346_;
goto v_resetjp_5316_;
}
else
{
lean_inc(v_toApplicative_5315_);
lean_dec(v___x_5314_);
v___x_5317_ = lean_box(0);
v_isShared_5318_ = v_isSharedCheck_5346_;
goto v_resetjp_5316_;
}
v_resetjp_5316_:
{
lean_object* v_toFunctor_5319_; lean_object* v_toSeq_5320_; lean_object* v_toSeqLeft_5321_; lean_object* v_toSeqRight_5322_; lean_object* v___x_5324_; uint8_t v_isShared_5325_; uint8_t v_isSharedCheck_5344_; 
v_toFunctor_5319_ = lean_ctor_get(v_toApplicative_5315_, 0);
v_toSeq_5320_ = lean_ctor_get(v_toApplicative_5315_, 2);
v_toSeqLeft_5321_ = lean_ctor_get(v_toApplicative_5315_, 3);
v_toSeqRight_5322_ = lean_ctor_get(v_toApplicative_5315_, 4);
v_isSharedCheck_5344_ = !lean_is_exclusive(v_toApplicative_5315_);
if (v_isSharedCheck_5344_ == 0)
{
lean_object* v_unused_5345_; 
v_unused_5345_ = lean_ctor_get(v_toApplicative_5315_, 1);
lean_dec(v_unused_5345_);
v___x_5324_ = v_toApplicative_5315_;
v_isShared_5325_ = v_isSharedCheck_5344_;
goto v_resetjp_5323_;
}
else
{
lean_inc(v_toSeqRight_5322_);
lean_inc(v_toSeqLeft_5321_);
lean_inc(v_toSeq_5320_);
lean_inc(v_toFunctor_5319_);
lean_dec(v_toApplicative_5315_);
v___x_5324_ = lean_box(0);
v_isShared_5325_ = v_isSharedCheck_5344_;
goto v_resetjp_5323_;
}
v_resetjp_5323_:
{
lean_object* v___f_5326_; lean_object* v___f_5327_; lean_object* v___f_5328_; lean_object* v___f_5329_; lean_object* v___x_5330_; lean_object* v___f_5331_; lean_object* v___f_5332_; lean_object* v___f_5333_; lean_object* v___x_5335_; 
v___f_5326_ = ((lean_object*)(l_panic___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__11___closed__3));
v___f_5327_ = ((lean_object*)(l_panic___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__11___closed__4));
lean_inc_ref(v_toFunctor_5319_);
v___f_5328_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__0), 6, 1);
lean_closure_set(v___f_5328_, 0, v_toFunctor_5319_);
v___f_5329_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_5329_, 0, v_toFunctor_5319_);
v___x_5330_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5330_, 0, v___f_5328_);
lean_ctor_set(v___x_5330_, 1, v___f_5329_);
v___f_5331_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_5331_, 0, v_toSeqRight_5322_);
v___f_5332_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__3), 6, 1);
lean_closure_set(v___f_5332_, 0, v_toSeqLeft_5321_);
v___f_5333_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__4), 6, 1);
lean_closure_set(v___f_5333_, 0, v_toSeq_5320_);
if (v_isShared_5325_ == 0)
{
lean_ctor_set(v___x_5324_, 4, v___f_5331_);
lean_ctor_set(v___x_5324_, 3, v___f_5332_);
lean_ctor_set(v___x_5324_, 2, v___f_5333_);
lean_ctor_set(v___x_5324_, 1, v___f_5326_);
lean_ctor_set(v___x_5324_, 0, v___x_5330_);
v___x_5335_ = v___x_5324_;
goto v_reusejp_5334_;
}
else
{
lean_object* v_reuseFailAlloc_5343_; 
v_reuseFailAlloc_5343_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_5343_, 0, v___x_5330_);
lean_ctor_set(v_reuseFailAlloc_5343_, 1, v___f_5326_);
lean_ctor_set(v_reuseFailAlloc_5343_, 2, v___f_5333_);
lean_ctor_set(v_reuseFailAlloc_5343_, 3, v___f_5332_);
lean_ctor_set(v_reuseFailAlloc_5343_, 4, v___f_5331_);
v___x_5335_ = v_reuseFailAlloc_5343_;
goto v_reusejp_5334_;
}
v_reusejp_5334_:
{
lean_object* v___x_5337_; 
if (v_isShared_5318_ == 0)
{
lean_ctor_set(v___x_5317_, 1, v___f_5327_);
lean_ctor_set(v___x_5317_, 0, v___x_5335_);
v___x_5337_ = v___x_5317_;
goto v_reusejp_5336_;
}
else
{
lean_object* v_reuseFailAlloc_5342_; 
v_reuseFailAlloc_5342_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5342_, 0, v___x_5335_);
lean_ctor_set(v_reuseFailAlloc_5342_, 1, v___f_5327_);
v___x_5337_ = v_reuseFailAlloc_5342_;
goto v_reusejp_5336_;
}
v_reusejp_5336_:
{
lean_object* v___x_5338_; lean_object* v___x_5339_; lean_object* v___x_27770__overap_5340_; lean_object* v___x_5341_; 
v___x_5338_ = lean_obj_once(&l_Lean_Meta_MatcherApp_transform___redArg___closed__7, &l_Lean_Meta_MatcherApp_transform___redArg___closed__7_once, _init_l_Lean_Meta_MatcherApp_transform___redArg___closed__7);
v___x_5339_ = l_instInhabitedOfMonad___redArg(v___x_5337_, v___x_5338_);
v___x_27770__overap_5340_ = lean_panic_fn_borrowed(v___x_5339_, v_msg_5283_);
lean_dec(v___x_5339_);
lean_inc(v___y_5287_);
lean_inc_ref(v___y_5286_);
lean_inc(v___y_5285_);
lean_inc_ref(v___y_5284_);
v___x_5341_ = lean_apply_5(v___x_27770__overap_5340_, v___y_5284_, v___y_5285_, v___y_5286_, v___y_5287_, lean_box(0));
return v___x_5341_;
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
LEAN_EXPORT lean_object* l_panic___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__12___boxed(lean_object* v_msg_5354_, lean_object* v___y_5355_, lean_object* v___y_5356_, lean_object* v___y_5357_, lean_object* v___y_5358_, lean_object* v___y_5359_){
_start:
{
lean_object* v_res_5360_; 
v_res_5360_ = l_panic___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__12(v_msg_5354_, v___y_5355_, v___y_5356_, v___y_5357_, v___y_5358_);
lean_dec(v___y_5358_);
lean_dec_ref(v___y_5357_);
lean_dec(v___y_5356_);
lean_dec_ref(v___y_5355_);
return v_res_5360_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__14___redArg___lam__0(lean_object* v___x_5361_, lean_object* v___y_5362_, lean_object* v___y_5363_, lean_object* v___y_5364_, lean_object* v___y_5365_){
_start:
{
lean_object* v___x_5367_; 
v___x_5367_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_5367_, 0, v___x_5361_);
return v___x_5367_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__14___redArg___lam__0___boxed(lean_object* v___x_5368_, lean_object* v___y_5369_, lean_object* v___y_5370_, lean_object* v___y_5371_, lean_object* v___y_5372_, lean_object* v___y_5373_){
_start:
{
lean_object* v_res_5374_; 
v_res_5374_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__14___redArg___lam__0(v___x_5368_, v___y_5369_, v___y_5370_, v___y_5371_, v___y_5372_);
lean_dec(v___y_5372_);
lean_dec_ref(v___y_5371_);
lean_dec(v___y_5370_);
lean_dec_ref(v___y_5369_);
return v_res_5374_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__14___redArg(lean_object* v_upperBound_5375_, lean_object* v_onAlt_5376_, uint8_t v_useSplitter_5377_, lean_object* v_extraEqualities_5378_, lean_object* v_numDiscrEqs_5379_, lean_object* v_a_5380_, lean_object* v_b_5381_, lean_object* v___y_5382_, lean_object* v___y_5383_, lean_object* v___y_5384_, lean_object* v___y_5385_){
_start:
{
lean_object* v___y_5388_; uint8_t v___x_5411_; 
v___x_5411_ = lean_nat_dec_lt(v_a_5380_, v_upperBound_5375_);
if (v___x_5411_ == 0)
{
lean_object* v___x_5412_; 
lean_dec(v_a_5380_);
lean_dec(v_numDiscrEqs_5379_);
lean_dec(v_extraEqualities_5378_);
lean_dec_ref(v_onAlt_5376_);
v___x_5412_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_5412_, 0, v_b_5381_);
return v___x_5412_;
}
else
{
lean_object* v_snd_5413_; lean_object* v_snd_5414_; lean_object* v_snd_5415_; lean_object* v_snd_5416_; lean_object* v_snd_5417_; lean_object* v_fst_5418_; lean_object* v___x_5420_; uint8_t v_isShared_5421_; uint8_t v_isSharedCheck_5622_; 
v_snd_5413_ = lean_ctor_get(v_b_5381_, 1);
lean_inc(v_snd_5413_);
v_snd_5414_ = lean_ctor_get(v_snd_5413_, 1);
lean_inc(v_snd_5414_);
v_snd_5415_ = lean_ctor_get(v_snd_5414_, 1);
lean_inc(v_snd_5415_);
v_snd_5416_ = lean_ctor_get(v_snd_5415_, 1);
lean_inc(v_snd_5416_);
v_snd_5417_ = lean_ctor_get(v_snd_5416_, 1);
lean_inc(v_snd_5417_);
v_fst_5418_ = lean_ctor_get(v_b_5381_, 0);
v_isSharedCheck_5622_ = !lean_is_exclusive(v_b_5381_);
if (v_isSharedCheck_5622_ == 0)
{
lean_object* v_unused_5623_; 
v_unused_5623_ = lean_ctor_get(v_b_5381_, 1);
lean_dec(v_unused_5623_);
v___x_5420_ = v_b_5381_;
v_isShared_5421_ = v_isSharedCheck_5622_;
goto v_resetjp_5419_;
}
else
{
lean_inc(v_fst_5418_);
lean_dec(v_b_5381_);
v___x_5420_ = lean_box(0);
v_isShared_5421_ = v_isSharedCheck_5622_;
goto v_resetjp_5419_;
}
v_resetjp_5419_:
{
lean_object* v_fst_5422_; lean_object* v___x_5424_; uint8_t v_isShared_5425_; uint8_t v_isSharedCheck_5620_; 
v_fst_5422_ = lean_ctor_get(v_snd_5413_, 0);
v_isSharedCheck_5620_ = !lean_is_exclusive(v_snd_5413_);
if (v_isSharedCheck_5620_ == 0)
{
lean_object* v_unused_5621_; 
v_unused_5621_ = lean_ctor_get(v_snd_5413_, 1);
lean_dec(v_unused_5621_);
v___x_5424_ = v_snd_5413_;
v_isShared_5425_ = v_isSharedCheck_5620_;
goto v_resetjp_5423_;
}
else
{
lean_inc(v_fst_5422_);
lean_dec(v_snd_5413_);
v___x_5424_ = lean_box(0);
v_isShared_5425_ = v_isSharedCheck_5620_;
goto v_resetjp_5423_;
}
v_resetjp_5423_:
{
lean_object* v_fst_5426_; lean_object* v___x_5428_; uint8_t v_isShared_5429_; uint8_t v_isSharedCheck_5618_; 
v_fst_5426_ = lean_ctor_get(v_snd_5414_, 0);
v_isSharedCheck_5618_ = !lean_is_exclusive(v_snd_5414_);
if (v_isSharedCheck_5618_ == 0)
{
lean_object* v_unused_5619_; 
v_unused_5619_ = lean_ctor_get(v_snd_5414_, 1);
lean_dec(v_unused_5619_);
v___x_5428_ = v_snd_5414_;
v_isShared_5429_ = v_isSharedCheck_5618_;
goto v_resetjp_5427_;
}
else
{
lean_inc(v_fst_5426_);
lean_dec(v_snd_5414_);
v___x_5428_ = lean_box(0);
v_isShared_5429_ = v_isSharedCheck_5618_;
goto v_resetjp_5427_;
}
v_resetjp_5427_:
{
lean_object* v_fst_5430_; lean_object* v___x_5432_; uint8_t v_isShared_5433_; uint8_t v_isSharedCheck_5616_; 
v_fst_5430_ = lean_ctor_get(v_snd_5415_, 0);
v_isSharedCheck_5616_ = !lean_is_exclusive(v_snd_5415_);
if (v_isSharedCheck_5616_ == 0)
{
lean_object* v_unused_5617_; 
v_unused_5617_ = lean_ctor_get(v_snd_5415_, 1);
lean_dec(v_unused_5617_);
v___x_5432_ = v_snd_5415_;
v_isShared_5433_ = v_isSharedCheck_5616_;
goto v_resetjp_5431_;
}
else
{
lean_inc(v_fst_5430_);
lean_dec(v_snd_5415_);
v___x_5432_ = lean_box(0);
v_isShared_5433_ = v_isSharedCheck_5616_;
goto v_resetjp_5431_;
}
v_resetjp_5431_:
{
lean_object* v_fst_5434_; lean_object* v___x_5436_; uint8_t v_isShared_5437_; uint8_t v_isSharedCheck_5614_; 
v_fst_5434_ = lean_ctor_get(v_snd_5416_, 0);
v_isSharedCheck_5614_ = !lean_is_exclusive(v_snd_5416_);
if (v_isSharedCheck_5614_ == 0)
{
lean_object* v_unused_5615_; 
v_unused_5615_ = lean_ctor_get(v_snd_5416_, 1);
lean_dec(v_unused_5615_);
v___x_5436_ = v_snd_5416_;
v_isShared_5437_ = v_isSharedCheck_5614_;
goto v_resetjp_5435_;
}
else
{
lean_inc(v_fst_5434_);
lean_dec(v_snd_5416_);
v___x_5436_ = lean_box(0);
v_isShared_5437_ = v_isSharedCheck_5614_;
goto v_resetjp_5435_;
}
v_resetjp_5435_:
{
lean_object* v_array_5438_; lean_object* v_start_5439_; lean_object* v_stop_5440_; uint8_t v___x_5441_; 
v_array_5438_ = lean_ctor_get(v_snd_5417_, 0);
v_start_5439_ = lean_ctor_get(v_snd_5417_, 1);
v_stop_5440_ = lean_ctor_get(v_snd_5417_, 2);
v___x_5441_ = lean_nat_dec_lt(v_start_5439_, v_stop_5440_);
if (v___x_5441_ == 0)
{
lean_object* v___x_5443_; 
if (v_isShared_5437_ == 0)
{
v___x_5443_ = v___x_5436_;
goto v_reusejp_5442_;
}
else
{
lean_object* v_reuseFailAlloc_5458_; 
v_reuseFailAlloc_5458_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5458_, 0, v_fst_5434_);
lean_ctor_set(v_reuseFailAlloc_5458_, 1, v_snd_5417_);
v___x_5443_ = v_reuseFailAlloc_5458_;
goto v_reusejp_5442_;
}
v_reusejp_5442_:
{
lean_object* v___x_5445_; 
if (v_isShared_5433_ == 0)
{
lean_ctor_set(v___x_5432_, 1, v___x_5443_);
v___x_5445_ = v___x_5432_;
goto v_reusejp_5444_;
}
else
{
lean_object* v_reuseFailAlloc_5457_; 
v_reuseFailAlloc_5457_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5457_, 0, v_fst_5430_);
lean_ctor_set(v_reuseFailAlloc_5457_, 1, v___x_5443_);
v___x_5445_ = v_reuseFailAlloc_5457_;
goto v_reusejp_5444_;
}
v_reusejp_5444_:
{
lean_object* v___x_5447_; 
if (v_isShared_5429_ == 0)
{
lean_ctor_set(v___x_5428_, 1, v___x_5445_);
v___x_5447_ = v___x_5428_;
goto v_reusejp_5446_;
}
else
{
lean_object* v_reuseFailAlloc_5456_; 
v_reuseFailAlloc_5456_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5456_, 0, v_fst_5426_);
lean_ctor_set(v_reuseFailAlloc_5456_, 1, v___x_5445_);
v___x_5447_ = v_reuseFailAlloc_5456_;
goto v_reusejp_5446_;
}
v_reusejp_5446_:
{
lean_object* v___x_5449_; 
if (v_isShared_5425_ == 0)
{
lean_ctor_set(v___x_5424_, 1, v___x_5447_);
v___x_5449_ = v___x_5424_;
goto v_reusejp_5448_;
}
else
{
lean_object* v_reuseFailAlloc_5455_; 
v_reuseFailAlloc_5455_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5455_, 0, v_fst_5422_);
lean_ctor_set(v_reuseFailAlloc_5455_, 1, v___x_5447_);
v___x_5449_ = v_reuseFailAlloc_5455_;
goto v_reusejp_5448_;
}
v_reusejp_5448_:
{
lean_object* v___x_5451_; 
if (v_isShared_5421_ == 0)
{
lean_ctor_set(v___x_5420_, 1, v___x_5449_);
v___x_5451_ = v___x_5420_;
goto v_reusejp_5450_;
}
else
{
lean_object* v_reuseFailAlloc_5454_; 
v_reuseFailAlloc_5454_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5454_, 0, v_fst_5418_);
lean_ctor_set(v_reuseFailAlloc_5454_, 1, v___x_5449_);
v___x_5451_ = v_reuseFailAlloc_5454_;
goto v_reusejp_5450_;
}
v_reusejp_5450_:
{
lean_object* v___x_5452_; lean_object* v___f_5453_; 
v___x_5452_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_5452_, 0, v___x_5451_);
v___f_5453_ = lean_alloc_closure((void*)(l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__14___redArg___lam__0___boxed), 6, 1);
lean_closure_set(v___f_5453_, 0, v___x_5452_);
v___y_5388_ = v___f_5453_;
goto v___jp_5387_;
}
}
}
}
}
}
else
{
lean_object* v___x_5460_; uint8_t v_isShared_5461_; uint8_t v_isSharedCheck_5610_; 
lean_inc(v_stop_5440_);
lean_inc(v_start_5439_);
lean_inc_ref(v_array_5438_);
v_isSharedCheck_5610_ = !lean_is_exclusive(v_snd_5417_);
if (v_isSharedCheck_5610_ == 0)
{
lean_object* v_unused_5611_; lean_object* v_unused_5612_; lean_object* v_unused_5613_; 
v_unused_5611_ = lean_ctor_get(v_snd_5417_, 2);
lean_dec(v_unused_5611_);
v_unused_5612_ = lean_ctor_get(v_snd_5417_, 1);
lean_dec(v_unused_5612_);
v_unused_5613_ = lean_ctor_get(v_snd_5417_, 0);
lean_dec(v_unused_5613_);
v___x_5460_ = v_snd_5417_;
v_isShared_5461_ = v_isSharedCheck_5610_;
goto v_resetjp_5459_;
}
else
{
lean_dec(v_snd_5417_);
v___x_5460_ = lean_box(0);
v_isShared_5461_ = v_isSharedCheck_5610_;
goto v_resetjp_5459_;
}
v_resetjp_5459_:
{
lean_object* v_array_5462_; lean_object* v_start_5463_; lean_object* v_stop_5464_; lean_object* v___x_5465_; lean_object* v___x_5466_; lean_object* v___x_5467_; lean_object* v___x_5469_; 
v_array_5462_ = lean_ctor_get(v_fst_5434_, 0);
v_start_5463_ = lean_ctor_get(v_fst_5434_, 1);
v_stop_5464_ = lean_ctor_get(v_fst_5434_, 2);
v___x_5465_ = lean_array_fget(v_array_5438_, v_start_5439_);
v___x_5466_ = lean_unsigned_to_nat(1u);
v___x_5467_ = lean_nat_add(v_start_5439_, v___x_5466_);
lean_dec(v_start_5439_);
if (v_isShared_5461_ == 0)
{
lean_ctor_set(v___x_5460_, 1, v___x_5467_);
v___x_5469_ = v___x_5460_;
goto v_reusejp_5468_;
}
else
{
lean_object* v_reuseFailAlloc_5609_; 
v_reuseFailAlloc_5609_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_5609_, 0, v_array_5438_);
lean_ctor_set(v_reuseFailAlloc_5609_, 1, v___x_5467_);
lean_ctor_set(v_reuseFailAlloc_5609_, 2, v_stop_5440_);
v___x_5469_ = v_reuseFailAlloc_5609_;
goto v_reusejp_5468_;
}
v_reusejp_5468_:
{
uint8_t v___x_5470_; 
v___x_5470_ = lean_nat_dec_lt(v_start_5463_, v_stop_5464_);
if (v___x_5470_ == 0)
{
lean_object* v___x_5472_; 
lean_dec(v___x_5465_);
if (v_isShared_5437_ == 0)
{
lean_ctor_set(v___x_5436_, 1, v___x_5469_);
v___x_5472_ = v___x_5436_;
goto v_reusejp_5471_;
}
else
{
lean_object* v_reuseFailAlloc_5487_; 
v_reuseFailAlloc_5487_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5487_, 0, v_fst_5434_);
lean_ctor_set(v_reuseFailAlloc_5487_, 1, v___x_5469_);
v___x_5472_ = v_reuseFailAlloc_5487_;
goto v_reusejp_5471_;
}
v_reusejp_5471_:
{
lean_object* v___x_5474_; 
if (v_isShared_5433_ == 0)
{
lean_ctor_set(v___x_5432_, 1, v___x_5472_);
v___x_5474_ = v___x_5432_;
goto v_reusejp_5473_;
}
else
{
lean_object* v_reuseFailAlloc_5486_; 
v_reuseFailAlloc_5486_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5486_, 0, v_fst_5430_);
lean_ctor_set(v_reuseFailAlloc_5486_, 1, v___x_5472_);
v___x_5474_ = v_reuseFailAlloc_5486_;
goto v_reusejp_5473_;
}
v_reusejp_5473_:
{
lean_object* v___x_5476_; 
if (v_isShared_5429_ == 0)
{
lean_ctor_set(v___x_5428_, 1, v___x_5474_);
v___x_5476_ = v___x_5428_;
goto v_reusejp_5475_;
}
else
{
lean_object* v_reuseFailAlloc_5485_; 
v_reuseFailAlloc_5485_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5485_, 0, v_fst_5426_);
lean_ctor_set(v_reuseFailAlloc_5485_, 1, v___x_5474_);
v___x_5476_ = v_reuseFailAlloc_5485_;
goto v_reusejp_5475_;
}
v_reusejp_5475_:
{
lean_object* v___x_5478_; 
if (v_isShared_5425_ == 0)
{
lean_ctor_set(v___x_5424_, 1, v___x_5476_);
v___x_5478_ = v___x_5424_;
goto v_reusejp_5477_;
}
else
{
lean_object* v_reuseFailAlloc_5484_; 
v_reuseFailAlloc_5484_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5484_, 0, v_fst_5422_);
lean_ctor_set(v_reuseFailAlloc_5484_, 1, v___x_5476_);
v___x_5478_ = v_reuseFailAlloc_5484_;
goto v_reusejp_5477_;
}
v_reusejp_5477_:
{
lean_object* v___x_5480_; 
if (v_isShared_5421_ == 0)
{
lean_ctor_set(v___x_5420_, 1, v___x_5478_);
v___x_5480_ = v___x_5420_;
goto v_reusejp_5479_;
}
else
{
lean_object* v_reuseFailAlloc_5483_; 
v_reuseFailAlloc_5483_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5483_, 0, v_fst_5418_);
lean_ctor_set(v_reuseFailAlloc_5483_, 1, v___x_5478_);
v___x_5480_ = v_reuseFailAlloc_5483_;
goto v_reusejp_5479_;
}
v_reusejp_5479_:
{
lean_object* v___x_5481_; lean_object* v___f_5482_; 
v___x_5481_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_5481_, 0, v___x_5480_);
v___f_5482_ = lean_alloc_closure((void*)(l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__14___redArg___lam__0___boxed), 6, 1);
lean_closure_set(v___f_5482_, 0, v___x_5481_);
v___y_5388_ = v___f_5482_;
goto v___jp_5387_;
}
}
}
}
}
}
else
{
lean_object* v___x_5489_; uint8_t v_isShared_5490_; uint8_t v_isSharedCheck_5605_; 
lean_inc(v_stop_5464_);
lean_inc(v_start_5463_);
lean_inc_ref(v_array_5462_);
v_isSharedCheck_5605_ = !lean_is_exclusive(v_fst_5434_);
if (v_isSharedCheck_5605_ == 0)
{
lean_object* v_unused_5606_; lean_object* v_unused_5607_; lean_object* v_unused_5608_; 
v_unused_5606_ = lean_ctor_get(v_fst_5434_, 2);
lean_dec(v_unused_5606_);
v_unused_5607_ = lean_ctor_get(v_fst_5434_, 1);
lean_dec(v_unused_5607_);
v_unused_5608_ = lean_ctor_get(v_fst_5434_, 0);
lean_dec(v_unused_5608_);
v___x_5489_ = v_fst_5434_;
v_isShared_5490_ = v_isSharedCheck_5605_;
goto v_resetjp_5488_;
}
else
{
lean_dec(v_fst_5434_);
v___x_5489_ = lean_box(0);
v_isShared_5490_ = v_isSharedCheck_5605_;
goto v_resetjp_5488_;
}
v_resetjp_5488_:
{
lean_object* v_array_5491_; lean_object* v_start_5492_; lean_object* v_stop_5493_; lean_object* v___x_5494_; lean_object* v___x_5495_; lean_object* v___x_5497_; 
v_array_5491_ = lean_ctor_get(v_fst_5430_, 0);
v_start_5492_ = lean_ctor_get(v_fst_5430_, 1);
v_stop_5493_ = lean_ctor_get(v_fst_5430_, 2);
v___x_5494_ = lean_array_fget(v_array_5462_, v_start_5463_);
v___x_5495_ = lean_nat_add(v_start_5463_, v___x_5466_);
lean_dec(v_start_5463_);
if (v_isShared_5490_ == 0)
{
lean_ctor_set(v___x_5489_, 1, v___x_5495_);
v___x_5497_ = v___x_5489_;
goto v_reusejp_5496_;
}
else
{
lean_object* v_reuseFailAlloc_5604_; 
v_reuseFailAlloc_5604_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_5604_, 0, v_array_5462_);
lean_ctor_set(v_reuseFailAlloc_5604_, 1, v___x_5495_);
lean_ctor_set(v_reuseFailAlloc_5604_, 2, v_stop_5464_);
v___x_5497_ = v_reuseFailAlloc_5604_;
goto v_reusejp_5496_;
}
v_reusejp_5496_:
{
uint8_t v___x_5498_; 
v___x_5498_ = lean_nat_dec_lt(v_start_5492_, v_stop_5493_);
if (v___x_5498_ == 0)
{
lean_object* v___x_5500_; 
lean_dec(v___x_5494_);
lean_dec(v___x_5465_);
if (v_isShared_5437_ == 0)
{
lean_ctor_set(v___x_5436_, 1, v___x_5469_);
lean_ctor_set(v___x_5436_, 0, v___x_5497_);
v___x_5500_ = v___x_5436_;
goto v_reusejp_5499_;
}
else
{
lean_object* v_reuseFailAlloc_5515_; 
v_reuseFailAlloc_5515_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5515_, 0, v___x_5497_);
lean_ctor_set(v_reuseFailAlloc_5515_, 1, v___x_5469_);
v___x_5500_ = v_reuseFailAlloc_5515_;
goto v_reusejp_5499_;
}
v_reusejp_5499_:
{
lean_object* v___x_5502_; 
if (v_isShared_5433_ == 0)
{
lean_ctor_set(v___x_5432_, 1, v___x_5500_);
v___x_5502_ = v___x_5432_;
goto v_reusejp_5501_;
}
else
{
lean_object* v_reuseFailAlloc_5514_; 
v_reuseFailAlloc_5514_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5514_, 0, v_fst_5430_);
lean_ctor_set(v_reuseFailAlloc_5514_, 1, v___x_5500_);
v___x_5502_ = v_reuseFailAlloc_5514_;
goto v_reusejp_5501_;
}
v_reusejp_5501_:
{
lean_object* v___x_5504_; 
if (v_isShared_5429_ == 0)
{
lean_ctor_set(v___x_5428_, 1, v___x_5502_);
v___x_5504_ = v___x_5428_;
goto v_reusejp_5503_;
}
else
{
lean_object* v_reuseFailAlloc_5513_; 
v_reuseFailAlloc_5513_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5513_, 0, v_fst_5426_);
lean_ctor_set(v_reuseFailAlloc_5513_, 1, v___x_5502_);
v___x_5504_ = v_reuseFailAlloc_5513_;
goto v_reusejp_5503_;
}
v_reusejp_5503_:
{
lean_object* v___x_5506_; 
if (v_isShared_5425_ == 0)
{
lean_ctor_set(v___x_5424_, 1, v___x_5504_);
v___x_5506_ = v___x_5424_;
goto v_reusejp_5505_;
}
else
{
lean_object* v_reuseFailAlloc_5512_; 
v_reuseFailAlloc_5512_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5512_, 0, v_fst_5422_);
lean_ctor_set(v_reuseFailAlloc_5512_, 1, v___x_5504_);
v___x_5506_ = v_reuseFailAlloc_5512_;
goto v_reusejp_5505_;
}
v_reusejp_5505_:
{
lean_object* v___x_5508_; 
if (v_isShared_5421_ == 0)
{
lean_ctor_set(v___x_5420_, 1, v___x_5506_);
v___x_5508_ = v___x_5420_;
goto v_reusejp_5507_;
}
else
{
lean_object* v_reuseFailAlloc_5511_; 
v_reuseFailAlloc_5511_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5511_, 0, v_fst_5418_);
lean_ctor_set(v_reuseFailAlloc_5511_, 1, v___x_5506_);
v___x_5508_ = v_reuseFailAlloc_5511_;
goto v_reusejp_5507_;
}
v_reusejp_5507_:
{
lean_object* v___x_5509_; lean_object* v___f_5510_; 
v___x_5509_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_5509_, 0, v___x_5508_);
v___f_5510_ = lean_alloc_closure((void*)(l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__14___redArg___lam__0___boxed), 6, 1);
lean_closure_set(v___f_5510_, 0, v___x_5509_);
v___y_5388_ = v___f_5510_;
goto v___jp_5387_;
}
}
}
}
}
}
else
{
lean_object* v___x_5517_; uint8_t v_isShared_5518_; uint8_t v_isSharedCheck_5600_; 
lean_inc(v_stop_5493_);
lean_inc(v_start_5492_);
lean_inc_ref(v_array_5491_);
v_isSharedCheck_5600_ = !lean_is_exclusive(v_fst_5430_);
if (v_isSharedCheck_5600_ == 0)
{
lean_object* v_unused_5601_; lean_object* v_unused_5602_; lean_object* v_unused_5603_; 
v_unused_5601_ = lean_ctor_get(v_fst_5430_, 2);
lean_dec(v_unused_5601_);
v_unused_5602_ = lean_ctor_get(v_fst_5430_, 1);
lean_dec(v_unused_5602_);
v_unused_5603_ = lean_ctor_get(v_fst_5430_, 0);
lean_dec(v_unused_5603_);
v___x_5517_ = v_fst_5430_;
v_isShared_5518_ = v_isSharedCheck_5600_;
goto v_resetjp_5516_;
}
else
{
lean_dec(v_fst_5430_);
v___x_5517_ = lean_box(0);
v_isShared_5518_ = v_isSharedCheck_5600_;
goto v_resetjp_5516_;
}
v_resetjp_5516_:
{
lean_object* v_array_5519_; lean_object* v_start_5520_; lean_object* v_stop_5521_; lean_object* v___x_5522_; lean_object* v___x_5523_; lean_object* v___x_5525_; 
v_array_5519_ = lean_ctor_get(v_fst_5426_, 0);
v_start_5520_ = lean_ctor_get(v_fst_5426_, 1);
v_stop_5521_ = lean_ctor_get(v_fst_5426_, 2);
v___x_5522_ = lean_array_fget(v_array_5491_, v_start_5492_);
v___x_5523_ = lean_nat_add(v_start_5492_, v___x_5466_);
lean_dec(v_start_5492_);
if (v_isShared_5518_ == 0)
{
lean_ctor_set(v___x_5517_, 1, v___x_5523_);
v___x_5525_ = v___x_5517_;
goto v_reusejp_5524_;
}
else
{
lean_object* v_reuseFailAlloc_5599_; 
v_reuseFailAlloc_5599_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_5599_, 0, v_array_5491_);
lean_ctor_set(v_reuseFailAlloc_5599_, 1, v___x_5523_);
lean_ctor_set(v_reuseFailAlloc_5599_, 2, v_stop_5493_);
v___x_5525_ = v_reuseFailAlloc_5599_;
goto v_reusejp_5524_;
}
v_reusejp_5524_:
{
uint8_t v___x_5526_; 
v___x_5526_ = lean_nat_dec_lt(v_start_5520_, v_stop_5521_);
if (v___x_5526_ == 0)
{
lean_object* v___x_5528_; 
lean_dec(v___x_5522_);
lean_dec(v___x_5494_);
lean_dec(v___x_5465_);
if (v_isShared_5437_ == 0)
{
lean_ctor_set(v___x_5436_, 1, v___x_5469_);
lean_ctor_set(v___x_5436_, 0, v___x_5497_);
v___x_5528_ = v___x_5436_;
goto v_reusejp_5527_;
}
else
{
lean_object* v_reuseFailAlloc_5543_; 
v_reuseFailAlloc_5543_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5543_, 0, v___x_5497_);
lean_ctor_set(v_reuseFailAlloc_5543_, 1, v___x_5469_);
v___x_5528_ = v_reuseFailAlloc_5543_;
goto v_reusejp_5527_;
}
v_reusejp_5527_:
{
lean_object* v___x_5530_; 
if (v_isShared_5433_ == 0)
{
lean_ctor_set(v___x_5432_, 1, v___x_5528_);
lean_ctor_set(v___x_5432_, 0, v___x_5525_);
v___x_5530_ = v___x_5432_;
goto v_reusejp_5529_;
}
else
{
lean_object* v_reuseFailAlloc_5542_; 
v_reuseFailAlloc_5542_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5542_, 0, v___x_5525_);
lean_ctor_set(v_reuseFailAlloc_5542_, 1, v___x_5528_);
v___x_5530_ = v_reuseFailAlloc_5542_;
goto v_reusejp_5529_;
}
v_reusejp_5529_:
{
lean_object* v___x_5532_; 
if (v_isShared_5429_ == 0)
{
lean_ctor_set(v___x_5428_, 1, v___x_5530_);
v___x_5532_ = v___x_5428_;
goto v_reusejp_5531_;
}
else
{
lean_object* v_reuseFailAlloc_5541_; 
v_reuseFailAlloc_5541_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5541_, 0, v_fst_5426_);
lean_ctor_set(v_reuseFailAlloc_5541_, 1, v___x_5530_);
v___x_5532_ = v_reuseFailAlloc_5541_;
goto v_reusejp_5531_;
}
v_reusejp_5531_:
{
lean_object* v___x_5534_; 
if (v_isShared_5425_ == 0)
{
lean_ctor_set(v___x_5424_, 1, v___x_5532_);
v___x_5534_ = v___x_5424_;
goto v_reusejp_5533_;
}
else
{
lean_object* v_reuseFailAlloc_5540_; 
v_reuseFailAlloc_5540_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5540_, 0, v_fst_5422_);
lean_ctor_set(v_reuseFailAlloc_5540_, 1, v___x_5532_);
v___x_5534_ = v_reuseFailAlloc_5540_;
goto v_reusejp_5533_;
}
v_reusejp_5533_:
{
lean_object* v___x_5536_; 
if (v_isShared_5421_ == 0)
{
lean_ctor_set(v___x_5420_, 1, v___x_5534_);
v___x_5536_ = v___x_5420_;
goto v_reusejp_5535_;
}
else
{
lean_object* v_reuseFailAlloc_5539_; 
v_reuseFailAlloc_5539_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5539_, 0, v_fst_5418_);
lean_ctor_set(v_reuseFailAlloc_5539_, 1, v___x_5534_);
v___x_5536_ = v_reuseFailAlloc_5539_;
goto v_reusejp_5535_;
}
v_reusejp_5535_:
{
lean_object* v___x_5537_; lean_object* v___f_5538_; 
v___x_5537_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_5537_, 0, v___x_5536_);
v___f_5538_ = lean_alloc_closure((void*)(l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__14___redArg___lam__0___boxed), 6, 1);
lean_closure_set(v___f_5538_, 0, v___x_5537_);
v___y_5388_ = v___f_5538_;
goto v___jp_5387_;
}
}
}
}
}
}
else
{
lean_object* v___x_5545_; uint8_t v_isShared_5546_; uint8_t v_isSharedCheck_5595_; 
lean_inc(v_stop_5521_);
lean_inc(v_start_5520_);
lean_inc_ref(v_array_5519_);
v_isSharedCheck_5595_ = !lean_is_exclusive(v_fst_5426_);
if (v_isSharedCheck_5595_ == 0)
{
lean_object* v_unused_5596_; lean_object* v_unused_5597_; lean_object* v_unused_5598_; 
v_unused_5596_ = lean_ctor_get(v_fst_5426_, 2);
lean_dec(v_unused_5596_);
v_unused_5597_ = lean_ctor_get(v_fst_5426_, 1);
lean_dec(v_unused_5597_);
v_unused_5598_ = lean_ctor_get(v_fst_5426_, 0);
lean_dec(v_unused_5598_);
v___x_5545_ = v_fst_5426_;
v_isShared_5546_ = v_isSharedCheck_5595_;
goto v_resetjp_5544_;
}
else
{
lean_dec(v_fst_5426_);
v___x_5545_ = lean_box(0);
v_isShared_5546_ = v_isSharedCheck_5595_;
goto v_resetjp_5544_;
}
v_resetjp_5544_:
{
lean_object* v_array_5547_; lean_object* v_start_5548_; lean_object* v_stop_5549_; lean_object* v___x_5550_; lean_object* v___x_5551_; lean_object* v___x_5553_; 
v_array_5547_ = lean_ctor_get(v_fst_5422_, 0);
v_start_5548_ = lean_ctor_get(v_fst_5422_, 1);
v_stop_5549_ = lean_ctor_get(v_fst_5422_, 2);
v___x_5550_ = lean_array_fget(v_array_5519_, v_start_5520_);
v___x_5551_ = lean_nat_add(v_start_5520_, v___x_5466_);
lean_dec(v_start_5520_);
if (v_isShared_5546_ == 0)
{
lean_ctor_set(v___x_5545_, 1, v___x_5551_);
v___x_5553_ = v___x_5545_;
goto v_reusejp_5552_;
}
else
{
lean_object* v_reuseFailAlloc_5594_; 
v_reuseFailAlloc_5594_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_5594_, 0, v_array_5519_);
lean_ctor_set(v_reuseFailAlloc_5594_, 1, v___x_5551_);
lean_ctor_set(v_reuseFailAlloc_5594_, 2, v_stop_5521_);
v___x_5553_ = v_reuseFailAlloc_5594_;
goto v_reusejp_5552_;
}
v_reusejp_5552_:
{
uint8_t v___x_5554_; 
v___x_5554_ = lean_nat_dec_lt(v_start_5548_, v_stop_5549_);
if (v___x_5554_ == 0)
{
lean_object* v___x_5556_; 
lean_dec(v___x_5550_);
lean_dec(v___x_5522_);
lean_dec(v___x_5494_);
lean_dec(v___x_5465_);
if (v_isShared_5437_ == 0)
{
lean_ctor_set(v___x_5436_, 1, v___x_5469_);
lean_ctor_set(v___x_5436_, 0, v___x_5497_);
v___x_5556_ = v___x_5436_;
goto v_reusejp_5555_;
}
else
{
lean_object* v_reuseFailAlloc_5571_; 
v_reuseFailAlloc_5571_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5571_, 0, v___x_5497_);
lean_ctor_set(v_reuseFailAlloc_5571_, 1, v___x_5469_);
v___x_5556_ = v_reuseFailAlloc_5571_;
goto v_reusejp_5555_;
}
v_reusejp_5555_:
{
lean_object* v___x_5558_; 
if (v_isShared_5433_ == 0)
{
lean_ctor_set(v___x_5432_, 1, v___x_5556_);
lean_ctor_set(v___x_5432_, 0, v___x_5525_);
v___x_5558_ = v___x_5432_;
goto v_reusejp_5557_;
}
else
{
lean_object* v_reuseFailAlloc_5570_; 
v_reuseFailAlloc_5570_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5570_, 0, v___x_5525_);
lean_ctor_set(v_reuseFailAlloc_5570_, 1, v___x_5556_);
v___x_5558_ = v_reuseFailAlloc_5570_;
goto v_reusejp_5557_;
}
v_reusejp_5557_:
{
lean_object* v___x_5560_; 
if (v_isShared_5429_ == 0)
{
lean_ctor_set(v___x_5428_, 1, v___x_5558_);
lean_ctor_set(v___x_5428_, 0, v___x_5553_);
v___x_5560_ = v___x_5428_;
goto v_reusejp_5559_;
}
else
{
lean_object* v_reuseFailAlloc_5569_; 
v_reuseFailAlloc_5569_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5569_, 0, v___x_5553_);
lean_ctor_set(v_reuseFailAlloc_5569_, 1, v___x_5558_);
v___x_5560_ = v_reuseFailAlloc_5569_;
goto v_reusejp_5559_;
}
v_reusejp_5559_:
{
lean_object* v___x_5562_; 
if (v_isShared_5425_ == 0)
{
lean_ctor_set(v___x_5424_, 1, v___x_5560_);
v___x_5562_ = v___x_5424_;
goto v_reusejp_5561_;
}
else
{
lean_object* v_reuseFailAlloc_5568_; 
v_reuseFailAlloc_5568_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5568_, 0, v_fst_5422_);
lean_ctor_set(v_reuseFailAlloc_5568_, 1, v___x_5560_);
v___x_5562_ = v_reuseFailAlloc_5568_;
goto v_reusejp_5561_;
}
v_reusejp_5561_:
{
lean_object* v___x_5564_; 
if (v_isShared_5421_ == 0)
{
lean_ctor_set(v___x_5420_, 1, v___x_5562_);
v___x_5564_ = v___x_5420_;
goto v_reusejp_5563_;
}
else
{
lean_object* v_reuseFailAlloc_5567_; 
v_reuseFailAlloc_5567_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5567_, 0, v_fst_5418_);
lean_ctor_set(v_reuseFailAlloc_5567_, 1, v___x_5562_);
v___x_5564_ = v_reuseFailAlloc_5567_;
goto v_reusejp_5563_;
}
v_reusejp_5563_:
{
lean_object* v___x_5565_; lean_object* v___f_5566_; 
v___x_5565_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_5565_, 0, v___x_5564_);
v___f_5566_ = lean_alloc_closure((void*)(l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__14___redArg___lam__0___boxed), 6, 1);
lean_closure_set(v___f_5566_, 0, v___x_5565_);
v___y_5388_ = v___f_5566_;
goto v___jp_5387_;
}
}
}
}
}
}
else
{
lean_object* v___x_5573_; uint8_t v_isShared_5574_; uint8_t v_isSharedCheck_5590_; 
lean_inc(v_stop_5549_);
lean_inc(v_start_5548_);
lean_inc_ref(v_array_5547_);
lean_del_object(v___x_5436_);
lean_del_object(v___x_5432_);
lean_del_object(v___x_5428_);
lean_del_object(v___x_5424_);
lean_del_object(v___x_5420_);
v_isSharedCheck_5590_ = !lean_is_exclusive(v_fst_5422_);
if (v_isSharedCheck_5590_ == 0)
{
lean_object* v_unused_5591_; lean_object* v_unused_5592_; lean_object* v_unused_5593_; 
v_unused_5591_ = lean_ctor_get(v_fst_5422_, 2);
lean_dec(v_unused_5591_);
v_unused_5592_ = lean_ctor_get(v_fst_5422_, 1);
lean_dec(v_unused_5592_);
v_unused_5593_ = lean_ctor_get(v_fst_5422_, 0);
lean_dec(v_unused_5593_);
v___x_5573_ = v_fst_5422_;
v_isShared_5574_ = v_isSharedCheck_5590_;
goto v_resetjp_5572_;
}
else
{
lean_dec(v_fst_5422_);
v___x_5573_ = lean_box(0);
v_isShared_5574_ = v_isSharedCheck_5590_;
goto v_resetjp_5572_;
}
v_resetjp_5572_:
{
lean_object* v_numOverlaps_5575_; lean_object* v___x_5576_; uint8_t v___x_5577_; 
v_numOverlaps_5575_ = lean_ctor_get(v___x_5550_, 1);
v___x_5576_ = lean_unsigned_to_nat(0u);
v___x_5577_ = lean_nat_dec_eq(v_numOverlaps_5575_, v___x_5576_);
if (v___x_5577_ == 0)
{
lean_object* v___x_5578_; lean_object* v___x_5579_; 
lean_del_object(v___x_5573_);
lean_dec_ref(v___x_5553_);
lean_dec(v___x_5550_);
lean_dec(v_stop_5549_);
lean_dec(v_start_5548_);
lean_dec_ref(v_array_5547_);
lean_dec_ref(v___x_5525_);
lean_dec(v___x_5522_);
lean_dec_ref(v___x_5497_);
lean_dec(v___x_5494_);
lean_dec_ref(v___x_5469_);
lean_dec(v___x_5465_);
lean_dec(v_fst_5418_);
v___x_5578_ = lean_obj_once(&l_Lean_Meta_MatcherApp_transform___redArg___lam__46___closed__1, &l_Lean_Meta_MatcherApp_transform___redArg___lam__46___closed__1_once, _init_l_Lean_Meta_MatcherApp_transform___redArg___lam__46___closed__1);
v___x_5579_ = lean_alloc_closure((void*)(l_panic___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__12___boxed), 6, 1);
lean_closure_set(v___x_5579_, 0, v___x_5578_);
v___y_5388_ = v___x_5579_;
goto v___jp_5387_;
}
else
{
uint8_t v___x_5580_; lean_object* v___x_5581_; lean_object* v___x_5582_; lean_object* v___x_5583_; lean_object* v___f_5584_; lean_object* v___x_5585_; lean_object* v___x_5587_; 
v___x_5580_ = 0;
v___x_5581_ = lean_array_fget_borrowed(v_array_5547_, v_start_5548_);
v___x_5582_ = lean_box(v___x_5580_);
v___x_5583_ = lean_box(v_useSplitter_5377_);
lean_inc(v_numDiscrEqs_5379_);
lean_inc(v_extraEqualities_5378_);
lean_inc(v___x_5581_);
lean_inc(v_a_5380_);
lean_inc_ref(v_onAlt_5376_);
v___f_5584_ = lean_alloc_closure((void*)(l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__14___redArg___lam__3___boxed), 17, 10);
lean_closure_set(v___f_5584_, 0, v___x_5522_);
lean_closure_set(v___f_5584_, 1, v_onAlt_5376_);
lean_closure_set(v___f_5584_, 2, v_a_5380_);
lean_closure_set(v___f_5584_, 3, v___x_5582_);
lean_closure_set(v___f_5584_, 4, v___x_5583_);
lean_closure_set(v___f_5584_, 5, v___x_5581_);
lean_closure_set(v___f_5584_, 6, v_extraEqualities_5378_);
lean_closure_set(v___f_5584_, 7, v_numDiscrEqs_5379_);
lean_closure_set(v___f_5584_, 8, v___x_5465_);
lean_closure_set(v___f_5584_, 9, v___x_5466_);
v___x_5585_ = lean_nat_add(v_start_5548_, v___x_5466_);
lean_dec(v_start_5548_);
if (v_isShared_5574_ == 0)
{
lean_ctor_set(v___x_5573_, 1, v___x_5585_);
v___x_5587_ = v___x_5573_;
goto v_reusejp_5586_;
}
else
{
lean_object* v_reuseFailAlloc_5589_; 
v_reuseFailAlloc_5589_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_5589_, 0, v_array_5547_);
lean_ctor_set(v_reuseFailAlloc_5589_, 1, v___x_5585_);
lean_ctor_set(v_reuseFailAlloc_5589_, 2, v_stop_5549_);
v___x_5587_ = v_reuseFailAlloc_5589_;
goto v_reusejp_5586_;
}
v_reusejp_5586_:
{
lean_object* v___f_5588_; 
v___f_5588_ = lean_alloc_closure((void*)(l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__14___redArg___lam__4___boxed), 14, 9);
lean_closure_set(v___f_5588_, 0, v___x_5494_);
lean_closure_set(v___f_5588_, 1, v___x_5550_);
lean_closure_set(v___f_5588_, 2, v___f_5584_);
lean_closure_set(v___f_5588_, 3, v_fst_5418_);
lean_closure_set(v___f_5588_, 4, v___x_5497_);
lean_closure_set(v___f_5588_, 5, v___x_5469_);
lean_closure_set(v___f_5588_, 6, v___x_5525_);
lean_closure_set(v___f_5588_, 7, v___x_5553_);
lean_closure_set(v___f_5588_, 8, v___x_5587_);
v___y_5388_ = v___f_5588_;
goto v___jp_5387_;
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
v___jp_5387_:
{
lean_object* v___x_5389_; 
lean_inc(v___y_5385_);
lean_inc_ref(v___y_5384_);
lean_inc(v___y_5383_);
lean_inc_ref(v___y_5382_);
v___x_5389_ = lean_apply_5(v___y_5388_, v___y_5382_, v___y_5383_, v___y_5384_, v___y_5385_, lean_box(0));
if (lean_obj_tag(v___x_5389_) == 0)
{
lean_object* v_a_5390_; lean_object* v___x_5392_; uint8_t v_isShared_5393_; uint8_t v_isSharedCheck_5402_; 
v_a_5390_ = lean_ctor_get(v___x_5389_, 0);
v_isSharedCheck_5402_ = !lean_is_exclusive(v___x_5389_);
if (v_isSharedCheck_5402_ == 0)
{
v___x_5392_ = v___x_5389_;
v_isShared_5393_ = v_isSharedCheck_5402_;
goto v_resetjp_5391_;
}
else
{
lean_inc(v_a_5390_);
lean_dec(v___x_5389_);
v___x_5392_ = lean_box(0);
v_isShared_5393_ = v_isSharedCheck_5402_;
goto v_resetjp_5391_;
}
v_resetjp_5391_:
{
if (lean_obj_tag(v_a_5390_) == 0)
{
lean_object* v_a_5394_; lean_object* v___x_5396_; 
lean_dec(v_a_5380_);
lean_dec(v_numDiscrEqs_5379_);
lean_dec(v_extraEqualities_5378_);
lean_dec_ref(v_onAlt_5376_);
v_a_5394_ = lean_ctor_get(v_a_5390_, 0);
lean_inc(v_a_5394_);
lean_dec_ref_known(v_a_5390_, 1);
if (v_isShared_5393_ == 0)
{
lean_ctor_set(v___x_5392_, 0, v_a_5394_);
v___x_5396_ = v___x_5392_;
goto v_reusejp_5395_;
}
else
{
lean_object* v_reuseFailAlloc_5397_; 
v_reuseFailAlloc_5397_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5397_, 0, v_a_5394_);
v___x_5396_ = v_reuseFailAlloc_5397_;
goto v_reusejp_5395_;
}
v_reusejp_5395_:
{
return v___x_5396_;
}
}
else
{
lean_object* v_a_5398_; lean_object* v___x_5399_; lean_object* v___x_5400_; 
lean_del_object(v___x_5392_);
v_a_5398_ = lean_ctor_get(v_a_5390_, 0);
lean_inc(v_a_5398_);
lean_dec_ref_known(v_a_5390_, 1);
v___x_5399_ = lean_unsigned_to_nat(1u);
v___x_5400_ = lean_nat_add(v_a_5380_, v___x_5399_);
lean_dec(v_a_5380_);
v_a_5380_ = v___x_5400_;
v_b_5381_ = v_a_5398_;
goto _start;
}
}
}
else
{
lean_object* v_a_5403_; lean_object* v___x_5405_; uint8_t v_isShared_5406_; uint8_t v_isSharedCheck_5410_; 
lean_dec(v_a_5380_);
lean_dec(v_numDiscrEqs_5379_);
lean_dec(v_extraEqualities_5378_);
lean_dec_ref(v_onAlt_5376_);
v_a_5403_ = lean_ctor_get(v___x_5389_, 0);
v_isSharedCheck_5410_ = !lean_is_exclusive(v___x_5389_);
if (v_isSharedCheck_5410_ == 0)
{
v___x_5405_ = v___x_5389_;
v_isShared_5406_ = v_isSharedCheck_5410_;
goto v_resetjp_5404_;
}
else
{
lean_inc(v_a_5403_);
lean_dec(v___x_5389_);
v___x_5405_ = lean_box(0);
v_isShared_5406_ = v_isSharedCheck_5410_;
goto v_resetjp_5404_;
}
v_resetjp_5404_:
{
lean_object* v___x_5408_; 
if (v_isShared_5406_ == 0)
{
v___x_5408_ = v___x_5405_;
goto v_reusejp_5407_;
}
else
{
lean_object* v_reuseFailAlloc_5409_; 
v_reuseFailAlloc_5409_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5409_, 0, v_a_5403_);
v___x_5408_ = v_reuseFailAlloc_5409_;
goto v_reusejp_5407_;
}
v_reusejp_5407_:
{
return v___x_5408_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__14___redArg___boxed(lean_object* v_upperBound_5624_, lean_object* v_onAlt_5625_, lean_object* v_useSplitter_5626_, lean_object* v_extraEqualities_5627_, lean_object* v_numDiscrEqs_5628_, lean_object* v_a_5629_, lean_object* v_b_5630_, lean_object* v___y_5631_, lean_object* v___y_5632_, lean_object* v___y_5633_, lean_object* v___y_5634_, lean_object* v___y_5635_){
_start:
{
uint8_t v_useSplitter_boxed_5636_; lean_object* v_res_5637_; 
v_useSplitter_boxed_5636_ = lean_unbox(v_useSplitter_5626_);
v_res_5637_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__14___redArg(v_upperBound_5624_, v_onAlt_5625_, v_useSplitter_boxed_5636_, v_extraEqualities_5627_, v_numDiscrEqs_5628_, v_a_5629_, v_b_5630_, v___y_5631_, v___y_5632_, v___y_5633_, v___y_5634_);
lean_dec(v___y_5634_);
lean_dec_ref(v___y_5633_);
lean_dec(v___y_5632_);
lean_dec_ref(v___y_5631_);
lean_dec(v_upperBound_5624_);
return v_res_5637_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__7(uint8_t v_addEqualities_5638_, uint8_t v_isCasesOn_5639_, lean_object* v_as_5640_, size_t v_sz_5641_, size_t v_i_5642_, lean_object* v_b_5643_, lean_object* v___y_5644_, lean_object* v___y_5645_, lean_object* v___y_5646_, lean_object* v___y_5647_){
_start:
{
lean_object* v_a_5650_; uint8_t v___x_5654_; 
v___x_5654_ = lean_usize_dec_lt(v_i_5642_, v_sz_5641_);
if (v___x_5654_ == 0)
{
lean_object* v___x_5655_; 
v___x_5655_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_5655_, 0, v_b_5643_);
return v___x_5655_;
}
else
{
lean_object* v_snd_5656_; lean_object* v_snd_5657_; lean_object* v_snd_5658_; lean_object* v_snd_5659_; lean_object* v_fst_5660_; lean_object* v___x_5662_; uint8_t v_isShared_5663_; uint8_t v_isSharedCheck_5809_; 
v_snd_5656_ = lean_ctor_get(v_b_5643_, 1);
lean_inc(v_snd_5656_);
v_snd_5657_ = lean_ctor_get(v_snd_5656_, 1);
lean_inc(v_snd_5657_);
v_snd_5658_ = lean_ctor_get(v_snd_5657_, 1);
lean_inc(v_snd_5658_);
v_snd_5659_ = lean_ctor_get(v_snd_5658_, 1);
lean_inc(v_snd_5659_);
v_fst_5660_ = lean_ctor_get(v_b_5643_, 0);
v_isSharedCheck_5809_ = !lean_is_exclusive(v_b_5643_);
if (v_isSharedCheck_5809_ == 0)
{
lean_object* v_unused_5810_; 
v_unused_5810_ = lean_ctor_get(v_b_5643_, 1);
lean_dec(v_unused_5810_);
v___x_5662_ = v_b_5643_;
v_isShared_5663_ = v_isSharedCheck_5809_;
goto v_resetjp_5661_;
}
else
{
lean_inc(v_fst_5660_);
lean_dec(v_b_5643_);
v___x_5662_ = lean_box(0);
v_isShared_5663_ = v_isSharedCheck_5809_;
goto v_resetjp_5661_;
}
v_resetjp_5661_:
{
lean_object* v_fst_5664_; lean_object* v___x_5666_; uint8_t v_isShared_5667_; uint8_t v_isSharedCheck_5807_; 
v_fst_5664_ = lean_ctor_get(v_snd_5656_, 0);
v_isSharedCheck_5807_ = !lean_is_exclusive(v_snd_5656_);
if (v_isSharedCheck_5807_ == 0)
{
lean_object* v_unused_5808_; 
v_unused_5808_ = lean_ctor_get(v_snd_5656_, 1);
lean_dec(v_unused_5808_);
v___x_5666_ = v_snd_5656_;
v_isShared_5667_ = v_isSharedCheck_5807_;
goto v_resetjp_5665_;
}
else
{
lean_inc(v_fst_5664_);
lean_dec(v_snd_5656_);
v___x_5666_ = lean_box(0);
v_isShared_5667_ = v_isSharedCheck_5807_;
goto v_resetjp_5665_;
}
v_resetjp_5665_:
{
lean_object* v_fst_5668_; lean_object* v___x_5670_; uint8_t v_isShared_5671_; uint8_t v_isSharedCheck_5805_; 
v_fst_5668_ = lean_ctor_get(v_snd_5657_, 0);
v_isSharedCheck_5805_ = !lean_is_exclusive(v_snd_5657_);
if (v_isSharedCheck_5805_ == 0)
{
lean_object* v_unused_5806_; 
v_unused_5806_ = lean_ctor_get(v_snd_5657_, 1);
lean_dec(v_unused_5806_);
v___x_5670_ = v_snd_5657_;
v_isShared_5671_ = v_isSharedCheck_5805_;
goto v_resetjp_5669_;
}
else
{
lean_inc(v_fst_5668_);
lean_dec(v_snd_5657_);
v___x_5670_ = lean_box(0);
v_isShared_5671_ = v_isSharedCheck_5805_;
goto v_resetjp_5669_;
}
v_resetjp_5669_:
{
lean_object* v_fst_5672_; lean_object* v___x_5674_; uint8_t v_isShared_5675_; uint8_t v_isSharedCheck_5803_; 
v_fst_5672_ = lean_ctor_get(v_snd_5658_, 0);
v_isSharedCheck_5803_ = !lean_is_exclusive(v_snd_5658_);
if (v_isSharedCheck_5803_ == 0)
{
lean_object* v_unused_5804_; 
v_unused_5804_ = lean_ctor_get(v_snd_5658_, 1);
lean_dec(v_unused_5804_);
v___x_5674_ = v_snd_5658_;
v_isShared_5675_ = v_isSharedCheck_5803_;
goto v_resetjp_5673_;
}
else
{
lean_inc(v_fst_5672_);
lean_dec(v_snd_5658_);
v___x_5674_ = lean_box(0);
v_isShared_5675_ = v_isSharedCheck_5803_;
goto v_resetjp_5673_;
}
v_resetjp_5673_:
{
lean_object* v_array_5676_; lean_object* v_start_5677_; lean_object* v_stop_5678_; uint8_t v___x_5679_; 
v_array_5676_ = lean_ctor_get(v_snd_5659_, 0);
v_start_5677_ = lean_ctor_get(v_snd_5659_, 1);
v_stop_5678_ = lean_ctor_get(v_snd_5659_, 2);
v___x_5679_ = lean_nat_dec_lt(v_start_5677_, v_stop_5678_);
if (v___x_5679_ == 0)
{
lean_object* v___x_5681_; 
if (v_isShared_5675_ == 0)
{
v___x_5681_ = v___x_5674_;
goto v_reusejp_5680_;
}
else
{
lean_object* v_reuseFailAlloc_5692_; 
v_reuseFailAlloc_5692_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5692_, 0, v_fst_5672_);
lean_ctor_set(v_reuseFailAlloc_5692_, 1, v_snd_5659_);
v___x_5681_ = v_reuseFailAlloc_5692_;
goto v_reusejp_5680_;
}
v_reusejp_5680_:
{
lean_object* v___x_5683_; 
if (v_isShared_5671_ == 0)
{
lean_ctor_set(v___x_5670_, 1, v___x_5681_);
v___x_5683_ = v___x_5670_;
goto v_reusejp_5682_;
}
else
{
lean_object* v_reuseFailAlloc_5691_; 
v_reuseFailAlloc_5691_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5691_, 0, v_fst_5668_);
lean_ctor_set(v_reuseFailAlloc_5691_, 1, v___x_5681_);
v___x_5683_ = v_reuseFailAlloc_5691_;
goto v_reusejp_5682_;
}
v_reusejp_5682_:
{
lean_object* v___x_5685_; 
if (v_isShared_5667_ == 0)
{
lean_ctor_set(v___x_5666_, 1, v___x_5683_);
v___x_5685_ = v___x_5666_;
goto v_reusejp_5684_;
}
else
{
lean_object* v_reuseFailAlloc_5690_; 
v_reuseFailAlloc_5690_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5690_, 0, v_fst_5664_);
lean_ctor_set(v_reuseFailAlloc_5690_, 1, v___x_5683_);
v___x_5685_ = v_reuseFailAlloc_5690_;
goto v_reusejp_5684_;
}
v_reusejp_5684_:
{
lean_object* v___x_5687_; 
if (v_isShared_5663_ == 0)
{
lean_ctor_set(v___x_5662_, 1, v___x_5685_);
v___x_5687_ = v___x_5662_;
goto v_reusejp_5686_;
}
else
{
lean_object* v_reuseFailAlloc_5689_; 
v_reuseFailAlloc_5689_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5689_, 0, v_fst_5660_);
lean_ctor_set(v_reuseFailAlloc_5689_, 1, v___x_5685_);
v___x_5687_ = v_reuseFailAlloc_5689_;
goto v_reusejp_5686_;
}
v_reusejp_5686_:
{
lean_object* v___x_5688_; 
v___x_5688_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_5688_, 0, v___x_5687_);
return v___x_5688_;
}
}
}
}
}
else
{
lean_object* v___x_5694_; uint8_t v_isShared_5695_; uint8_t v_isSharedCheck_5799_; 
lean_inc(v_stop_5678_);
lean_inc(v_start_5677_);
lean_inc_ref(v_array_5676_);
v_isSharedCheck_5799_ = !lean_is_exclusive(v_snd_5659_);
if (v_isSharedCheck_5799_ == 0)
{
lean_object* v_unused_5800_; lean_object* v_unused_5801_; lean_object* v_unused_5802_; 
v_unused_5800_ = lean_ctor_get(v_snd_5659_, 2);
lean_dec(v_unused_5800_);
v_unused_5801_ = lean_ctor_get(v_snd_5659_, 1);
lean_dec(v_unused_5801_);
v_unused_5802_ = lean_ctor_get(v_snd_5659_, 0);
lean_dec(v_unused_5802_);
v___x_5694_ = v_snd_5659_;
v_isShared_5695_ = v_isSharedCheck_5799_;
goto v_resetjp_5693_;
}
else
{
lean_dec(v_snd_5659_);
v___x_5694_ = lean_box(0);
v_isShared_5695_ = v_isSharedCheck_5799_;
goto v_resetjp_5693_;
}
v_resetjp_5693_:
{
lean_object* v_array_5696_; lean_object* v_start_5697_; lean_object* v_stop_5698_; lean_object* v___x_5699_; lean_object* v___x_5700_; lean_object* v___x_5701_; lean_object* v___x_5703_; 
v_array_5696_ = lean_ctor_get(v_fst_5672_, 0);
v_start_5697_ = lean_ctor_get(v_fst_5672_, 1);
v_stop_5698_ = lean_ctor_get(v_fst_5672_, 2);
v___x_5699_ = lean_array_fget(v_array_5676_, v_start_5677_);
v___x_5700_ = lean_unsigned_to_nat(1u);
v___x_5701_ = lean_nat_add(v_start_5677_, v___x_5700_);
lean_dec(v_start_5677_);
if (v_isShared_5695_ == 0)
{
lean_ctor_set(v___x_5694_, 1, v___x_5701_);
v___x_5703_ = v___x_5694_;
goto v_reusejp_5702_;
}
else
{
lean_object* v_reuseFailAlloc_5798_; 
v_reuseFailAlloc_5798_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_5798_, 0, v_array_5676_);
lean_ctor_set(v_reuseFailAlloc_5798_, 1, v___x_5701_);
lean_ctor_set(v_reuseFailAlloc_5798_, 2, v_stop_5678_);
v___x_5703_ = v_reuseFailAlloc_5798_;
goto v_reusejp_5702_;
}
v_reusejp_5702_:
{
uint8_t v___x_5704_; 
v___x_5704_ = lean_nat_dec_lt(v_start_5697_, v_stop_5698_);
if (v___x_5704_ == 0)
{
lean_object* v___x_5706_; 
lean_dec(v___x_5699_);
if (v_isShared_5675_ == 0)
{
lean_ctor_set(v___x_5674_, 1, v___x_5703_);
v___x_5706_ = v___x_5674_;
goto v_reusejp_5705_;
}
else
{
lean_object* v_reuseFailAlloc_5717_; 
v_reuseFailAlloc_5717_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5717_, 0, v_fst_5672_);
lean_ctor_set(v_reuseFailAlloc_5717_, 1, v___x_5703_);
v___x_5706_ = v_reuseFailAlloc_5717_;
goto v_reusejp_5705_;
}
v_reusejp_5705_:
{
lean_object* v___x_5708_; 
if (v_isShared_5671_ == 0)
{
lean_ctor_set(v___x_5670_, 1, v___x_5706_);
v___x_5708_ = v___x_5670_;
goto v_reusejp_5707_;
}
else
{
lean_object* v_reuseFailAlloc_5716_; 
v_reuseFailAlloc_5716_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5716_, 0, v_fst_5668_);
lean_ctor_set(v_reuseFailAlloc_5716_, 1, v___x_5706_);
v___x_5708_ = v_reuseFailAlloc_5716_;
goto v_reusejp_5707_;
}
v_reusejp_5707_:
{
lean_object* v___x_5710_; 
if (v_isShared_5667_ == 0)
{
lean_ctor_set(v___x_5666_, 1, v___x_5708_);
v___x_5710_ = v___x_5666_;
goto v_reusejp_5709_;
}
else
{
lean_object* v_reuseFailAlloc_5715_; 
v_reuseFailAlloc_5715_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5715_, 0, v_fst_5664_);
lean_ctor_set(v_reuseFailAlloc_5715_, 1, v___x_5708_);
v___x_5710_ = v_reuseFailAlloc_5715_;
goto v_reusejp_5709_;
}
v_reusejp_5709_:
{
lean_object* v___x_5712_; 
if (v_isShared_5663_ == 0)
{
lean_ctor_set(v___x_5662_, 1, v___x_5710_);
v___x_5712_ = v___x_5662_;
goto v_reusejp_5711_;
}
else
{
lean_object* v_reuseFailAlloc_5714_; 
v_reuseFailAlloc_5714_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5714_, 0, v_fst_5660_);
lean_ctor_set(v_reuseFailAlloc_5714_, 1, v___x_5710_);
v___x_5712_ = v_reuseFailAlloc_5714_;
goto v_reusejp_5711_;
}
v_reusejp_5711_:
{
lean_object* v___x_5713_; 
v___x_5713_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_5713_, 0, v___x_5712_);
return v___x_5713_;
}
}
}
}
}
else
{
lean_object* v___x_5719_; uint8_t v_isShared_5720_; uint8_t v_isSharedCheck_5794_; 
lean_inc(v_stop_5698_);
lean_inc(v_start_5697_);
lean_inc_ref(v_array_5696_);
v_isSharedCheck_5794_ = !lean_is_exclusive(v_fst_5672_);
if (v_isSharedCheck_5794_ == 0)
{
lean_object* v_unused_5795_; lean_object* v_unused_5796_; lean_object* v_unused_5797_; 
v_unused_5795_ = lean_ctor_get(v_fst_5672_, 2);
lean_dec(v_unused_5795_);
v_unused_5796_ = lean_ctor_get(v_fst_5672_, 1);
lean_dec(v_unused_5796_);
v_unused_5797_ = lean_ctor_get(v_fst_5672_, 0);
lean_dec(v_unused_5797_);
v___x_5719_ = v_fst_5672_;
v_isShared_5720_ = v_isSharedCheck_5794_;
goto v_resetjp_5718_;
}
else
{
lean_dec(v_fst_5672_);
v___x_5719_ = lean_box(0);
v_isShared_5720_ = v_isSharedCheck_5794_;
goto v_resetjp_5718_;
}
v_resetjp_5718_:
{
lean_object* v___x_5721_; lean_object* v___x_5722_; lean_object* v___x_5724_; 
v___x_5721_ = lean_array_fget(v_array_5696_, v_start_5697_);
v___x_5722_ = lean_nat_add(v_start_5697_, v___x_5700_);
lean_dec(v_start_5697_);
if (v_isShared_5720_ == 0)
{
lean_ctor_set(v___x_5719_, 1, v___x_5722_);
v___x_5724_ = v___x_5719_;
goto v_reusejp_5723_;
}
else
{
lean_object* v_reuseFailAlloc_5793_; 
v_reuseFailAlloc_5793_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_5793_, 0, v_array_5696_);
lean_ctor_set(v_reuseFailAlloc_5793_, 1, v___x_5722_);
lean_ctor_set(v_reuseFailAlloc_5793_, 2, v_stop_5698_);
v___x_5724_ = v_reuseFailAlloc_5793_;
goto v_reusejp_5723_;
}
v_reusejp_5723_:
{
if (v_addEqualities_5638_ == 0)
{
lean_dec(v___x_5721_);
goto v___jp_5725_;
}
else
{
if (lean_obj_tag(v___x_5699_) == 0)
{
lean_object* v_a_5741_; lean_object* v___x_5742_; 
lean_del_object(v___x_5674_);
lean_del_object(v___x_5670_);
lean_del_object(v___x_5666_);
lean_del_object(v___x_5662_);
v_a_5741_ = lean_array_uget_borrowed(v_as_5640_, v_i_5642_);
lean_inc(v_a_5741_);
v___x_5742_ = l_Lean_Meta_isProof(v_a_5741_, v___y_5644_, v___y_5645_, v___y_5646_, v___y_5647_);
if (lean_obj_tag(v___x_5742_) == 0)
{
lean_object* v_a_5743_; 
v_a_5743_ = lean_ctor_get(v___x_5742_, 0);
lean_inc(v_a_5743_);
lean_dec_ref_known(v___x_5742_, 1);
if (v_isCasesOn_5639_ == 0)
{
goto v___jp_5775_;
}
else
{
uint8_t v___x_5784_; 
v___x_5784_ = l_Lean_Expr_isFVar(v___x_5721_);
if (v___x_5784_ == 0)
{
goto v___jp_5775_;
}
else
{
lean_dec(v_a_5743_);
goto v___jp_5744_;
}
}
v___jp_5744_:
{
lean_object* v___x_5745_; 
lean_inc(v_a_5741_);
v___x_5745_ = l_Lean_Meta_mkEqHEq(v___x_5721_, v_a_5741_, v___y_5644_, v___y_5645_, v___y_5646_, v___y_5647_);
if (lean_obj_tag(v___x_5745_) == 0)
{
lean_object* v_a_5746_; lean_object* v___x_5747_; 
v_a_5746_ = lean_ctor_get(v___x_5745_, 0);
lean_inc_n(v_a_5746_, 2);
lean_dec_ref_known(v___x_5745_, 1);
v___x_5747_ = l_Lean_mkArrow(v_a_5746_, v_fst_5660_, v___y_5646_, v___y_5647_);
if (lean_obj_tag(v___x_5747_) == 0)
{
lean_object* v_a_5748_; uint8_t v___x_5749_; lean_object* v___x_5750_; lean_object* v___x_5751_; lean_object* v___x_5752_; lean_object* v___x_5753_; lean_object* v___x_5754_; lean_object* v___x_5755_; lean_object* v___x_5756_; lean_object* v___x_5757_; lean_object* v___x_5758_; 
v_a_5748_ = lean_ctor_get(v___x_5747_, 0);
lean_inc(v_a_5748_);
lean_dec_ref_known(v___x_5747_, 1);
v___x_5749_ = l_Lean_Expr_isHEq(v_a_5746_);
lean_dec(v_a_5746_);
v___x_5750_ = lean_box(v___x_5749_);
v___x_5751_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_5751_, 0, v___x_5750_);
v___x_5752_ = lean_array_push(v_fst_5664_, v___x_5751_);
v___x_5753_ = ((lean_object*)(l_Lean_Meta_MatcherApp_transform___redArg___lam__9___closed__0));
v___x_5754_ = lean_array_push(v_fst_5668_, v___x_5753_);
v___x_5755_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5755_, 0, v___x_5724_);
lean_ctor_set(v___x_5755_, 1, v___x_5703_);
v___x_5756_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5756_, 0, v___x_5754_);
lean_ctor_set(v___x_5756_, 1, v___x_5755_);
v___x_5757_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5757_, 0, v___x_5752_);
lean_ctor_set(v___x_5757_, 1, v___x_5756_);
v___x_5758_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5758_, 0, v_a_5748_);
lean_ctor_set(v___x_5758_, 1, v___x_5757_);
v_a_5650_ = v___x_5758_;
goto v___jp_5649_;
}
else
{
lean_object* v_a_5759_; lean_object* v___x_5761_; uint8_t v_isShared_5762_; uint8_t v_isSharedCheck_5766_; 
lean_dec(v_a_5746_);
lean_dec_ref(v___x_5724_);
lean_dec_ref(v___x_5703_);
lean_dec(v_fst_5668_);
lean_dec(v_fst_5664_);
v_a_5759_ = lean_ctor_get(v___x_5747_, 0);
v_isSharedCheck_5766_ = !lean_is_exclusive(v___x_5747_);
if (v_isSharedCheck_5766_ == 0)
{
v___x_5761_ = v___x_5747_;
v_isShared_5762_ = v_isSharedCheck_5766_;
goto v_resetjp_5760_;
}
else
{
lean_inc(v_a_5759_);
lean_dec(v___x_5747_);
v___x_5761_ = lean_box(0);
v_isShared_5762_ = v_isSharedCheck_5766_;
goto v_resetjp_5760_;
}
v_resetjp_5760_:
{
lean_object* v___x_5764_; 
if (v_isShared_5762_ == 0)
{
v___x_5764_ = v___x_5761_;
goto v_reusejp_5763_;
}
else
{
lean_object* v_reuseFailAlloc_5765_; 
v_reuseFailAlloc_5765_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5765_, 0, v_a_5759_);
v___x_5764_ = v_reuseFailAlloc_5765_;
goto v_reusejp_5763_;
}
v_reusejp_5763_:
{
return v___x_5764_;
}
}
}
}
else
{
lean_object* v_a_5767_; lean_object* v___x_5769_; uint8_t v_isShared_5770_; uint8_t v_isSharedCheck_5774_; 
lean_dec_ref(v___x_5724_);
lean_dec_ref(v___x_5703_);
lean_dec(v_fst_5668_);
lean_dec(v_fst_5664_);
lean_dec(v_fst_5660_);
v_a_5767_ = lean_ctor_get(v___x_5745_, 0);
v_isSharedCheck_5774_ = !lean_is_exclusive(v___x_5745_);
if (v_isSharedCheck_5774_ == 0)
{
v___x_5769_ = v___x_5745_;
v_isShared_5770_ = v_isSharedCheck_5774_;
goto v_resetjp_5768_;
}
else
{
lean_inc(v_a_5767_);
lean_dec(v___x_5745_);
v___x_5769_ = lean_box(0);
v_isShared_5770_ = v_isSharedCheck_5774_;
goto v_resetjp_5768_;
}
v_resetjp_5768_:
{
lean_object* v___x_5772_; 
if (v_isShared_5770_ == 0)
{
v___x_5772_ = v___x_5769_;
goto v_reusejp_5771_;
}
else
{
lean_object* v_reuseFailAlloc_5773_; 
v_reuseFailAlloc_5773_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5773_, 0, v_a_5767_);
v___x_5772_ = v_reuseFailAlloc_5773_;
goto v_reusejp_5771_;
}
v_reusejp_5771_:
{
return v___x_5772_;
}
}
}
}
v___jp_5775_:
{
uint8_t v___x_5776_; 
v___x_5776_ = lean_unbox(v_a_5743_);
lean_dec(v_a_5743_);
if (v___x_5776_ == 0)
{
goto v___jp_5744_;
}
else
{
lean_object* v___x_5777_; lean_object* v___x_5778_; lean_object* v___x_5779_; lean_object* v___x_5780_; lean_object* v___x_5781_; lean_object* v___x_5782_; lean_object* v___x_5783_; 
lean_dec(v___x_5721_);
v___x_5777_ = lean_box(0);
v___x_5778_ = lean_array_push(v_fst_5664_, v___x_5777_);
v___x_5779_ = lean_array_push(v_fst_5668_, v___x_5699_);
v___x_5780_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5780_, 0, v___x_5724_);
lean_ctor_set(v___x_5780_, 1, v___x_5703_);
v___x_5781_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5781_, 0, v___x_5779_);
lean_ctor_set(v___x_5781_, 1, v___x_5780_);
v___x_5782_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5782_, 0, v___x_5778_);
lean_ctor_set(v___x_5782_, 1, v___x_5781_);
v___x_5783_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5783_, 0, v_fst_5660_);
lean_ctor_set(v___x_5783_, 1, v___x_5782_);
v_a_5650_ = v___x_5783_;
goto v___jp_5649_;
}
}
}
else
{
lean_object* v_a_5785_; lean_object* v___x_5787_; uint8_t v_isShared_5788_; uint8_t v_isSharedCheck_5792_; 
lean_dec_ref(v___x_5724_);
lean_dec(v___x_5721_);
lean_dec_ref(v___x_5703_);
lean_dec(v_fst_5668_);
lean_dec(v_fst_5664_);
lean_dec(v_fst_5660_);
v_a_5785_ = lean_ctor_get(v___x_5742_, 0);
v_isSharedCheck_5792_ = !lean_is_exclusive(v___x_5742_);
if (v_isSharedCheck_5792_ == 0)
{
v___x_5787_ = v___x_5742_;
v_isShared_5788_ = v_isSharedCheck_5792_;
goto v_resetjp_5786_;
}
else
{
lean_inc(v_a_5785_);
lean_dec(v___x_5742_);
v___x_5787_ = lean_box(0);
v_isShared_5788_ = v_isSharedCheck_5792_;
goto v_resetjp_5786_;
}
v_resetjp_5786_:
{
lean_object* v___x_5790_; 
if (v_isShared_5788_ == 0)
{
v___x_5790_ = v___x_5787_;
goto v_reusejp_5789_;
}
else
{
lean_object* v_reuseFailAlloc_5791_; 
v_reuseFailAlloc_5791_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5791_, 0, v_a_5785_);
v___x_5790_ = v_reuseFailAlloc_5791_;
goto v_reusejp_5789_;
}
v_reusejp_5789_:
{
return v___x_5790_;
}
}
}
}
else
{
lean_dec(v___x_5721_);
goto v___jp_5725_;
}
}
v___jp_5725_:
{
lean_object* v___x_5726_; lean_object* v___x_5727_; lean_object* v___x_5728_; lean_object* v___x_5730_; 
v___x_5726_ = lean_box(0);
v___x_5727_ = lean_array_push(v_fst_5664_, v___x_5726_);
v___x_5728_ = lean_array_push(v_fst_5668_, v___x_5699_);
if (v_isShared_5675_ == 0)
{
lean_ctor_set(v___x_5674_, 1, v___x_5703_);
lean_ctor_set(v___x_5674_, 0, v___x_5724_);
v___x_5730_ = v___x_5674_;
goto v_reusejp_5729_;
}
else
{
lean_object* v_reuseFailAlloc_5740_; 
v_reuseFailAlloc_5740_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5740_, 0, v___x_5724_);
lean_ctor_set(v_reuseFailAlloc_5740_, 1, v___x_5703_);
v___x_5730_ = v_reuseFailAlloc_5740_;
goto v_reusejp_5729_;
}
v_reusejp_5729_:
{
lean_object* v___x_5732_; 
if (v_isShared_5671_ == 0)
{
lean_ctor_set(v___x_5670_, 1, v___x_5730_);
lean_ctor_set(v___x_5670_, 0, v___x_5728_);
v___x_5732_ = v___x_5670_;
goto v_reusejp_5731_;
}
else
{
lean_object* v_reuseFailAlloc_5739_; 
v_reuseFailAlloc_5739_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5739_, 0, v___x_5728_);
lean_ctor_set(v_reuseFailAlloc_5739_, 1, v___x_5730_);
v___x_5732_ = v_reuseFailAlloc_5739_;
goto v_reusejp_5731_;
}
v_reusejp_5731_:
{
lean_object* v___x_5734_; 
if (v_isShared_5667_ == 0)
{
lean_ctor_set(v___x_5666_, 1, v___x_5732_);
lean_ctor_set(v___x_5666_, 0, v___x_5727_);
v___x_5734_ = v___x_5666_;
goto v_reusejp_5733_;
}
else
{
lean_object* v_reuseFailAlloc_5738_; 
v_reuseFailAlloc_5738_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5738_, 0, v___x_5727_);
lean_ctor_set(v_reuseFailAlloc_5738_, 1, v___x_5732_);
v___x_5734_ = v_reuseFailAlloc_5738_;
goto v_reusejp_5733_;
}
v_reusejp_5733_:
{
lean_object* v___x_5736_; 
if (v_isShared_5663_ == 0)
{
lean_ctor_set(v___x_5662_, 1, v___x_5734_);
v___x_5736_ = v___x_5662_;
goto v_reusejp_5735_;
}
else
{
lean_object* v_reuseFailAlloc_5737_; 
v_reuseFailAlloc_5737_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5737_, 0, v_fst_5660_);
lean_ctor_set(v_reuseFailAlloc_5737_, 1, v___x_5734_);
v___x_5736_ = v_reuseFailAlloc_5737_;
goto v_reusejp_5735_;
}
v_reusejp_5735_:
{
v_a_5650_ = v___x_5736_;
goto v___jp_5649_;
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
v___jp_5649_:
{
size_t v___x_5651_; size_t v___x_5652_; 
v___x_5651_ = ((size_t)1ULL);
v___x_5652_ = lean_usize_add(v_i_5642_, v___x_5651_);
v_i_5642_ = v___x_5652_;
v_b_5643_ = v_a_5650_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__7___boxed(lean_object* v_addEqualities_5811_, lean_object* v_isCasesOn_5812_, lean_object* v_as_5813_, lean_object* v_sz_5814_, lean_object* v_i_5815_, lean_object* v_b_5816_, lean_object* v___y_5817_, lean_object* v___y_5818_, lean_object* v___y_5819_, lean_object* v___y_5820_, lean_object* v___y_5821_){
_start:
{
uint8_t v_addEqualities_boxed_5822_; uint8_t v_isCasesOn_boxed_5823_; size_t v_sz_boxed_5824_; size_t v_i_boxed_5825_; lean_object* v_res_5826_; 
v_addEqualities_boxed_5822_ = lean_unbox(v_addEqualities_5811_);
v_isCasesOn_boxed_5823_ = lean_unbox(v_isCasesOn_5812_);
v_sz_boxed_5824_ = lean_unbox_usize(v_sz_5814_);
lean_dec(v_sz_5814_);
v_i_boxed_5825_ = lean_unbox_usize(v_i_5815_);
lean_dec(v_i_5815_);
v_res_5826_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__7(v_addEqualities_boxed_5822_, v_isCasesOn_boxed_5823_, v_as_5813_, v_sz_boxed_5824_, v_i_boxed_5825_, v_b_5816_, v___y_5817_, v___y_5818_, v___y_5819_, v___y_5820_);
lean_dec(v___y_5820_);
lean_dec_ref(v___y_5819_);
lean_dec(v___y_5818_);
lean_dec_ref(v___y_5817_);
lean_dec_ref(v_as_5813_);
return v_res_5826_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4___lam__3(lean_object* v_onMotive_5827_, lean_object* v_toMatcherInfo_5828_, lean_object* v_a_5829_, uint8_t v_addEqualities_5830_, uint8_t v_isCasesOn_5831_, size_t v___x_5832_, lean_object* v_discrs_5833_, lean_object* v_motiveArgs_5834_, lean_object* v_motiveBody_5835_, lean_object* v___y_5836_, lean_object* v___y_5837_, lean_object* v___y_5838_, lean_object* v___y_5839_){
_start:
{
lean_object* v___x_5933_; lean_object* v___x_5934_; uint8_t v___x_5935_; 
v___x_5933_ = lean_array_get_size(v_motiveArgs_5834_);
v___x_5934_ = lean_array_get_size(v_discrs_5833_);
v___x_5935_ = lean_nat_dec_eq(v___x_5933_, v___x_5934_);
if (v___x_5935_ == 0)
{
lean_object* v___x_5936_; lean_object* v___x_5937_; lean_object* v___x_5938_; lean_object* v___x_5939_; lean_object* v___x_5940_; lean_object* v___x_5941_; lean_object* v___x_5942_; lean_object* v___x_5943_; lean_object* v_a_5944_; lean_object* v___x_5946_; uint8_t v_isShared_5947_; uint8_t v_isSharedCheck_5951_; 
lean_dec_ref(v_motiveBody_5835_);
lean_dec_ref(v_motiveArgs_5834_);
lean_dec_ref(v_a_5829_);
lean_dec_ref(v_toMatcherInfo_5828_);
lean_dec_ref(v_onMotive_5827_);
v___x_5936_ = lean_obj_once(&l_Lean_Meta_MatcherApp_addArg___lam__0___closed__3, &l_Lean_Meta_MatcherApp_addArg___lam__0___closed__3_once, _init_l_Lean_Meta_MatcherApp_addArg___lam__0___closed__3);
v___x_5937_ = l_Nat_reprFast(v___x_5934_);
v___x_5938_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_5938_, 0, v___x_5937_);
v___x_5939_ = l_Lean_MessageData_ofFormat(v___x_5938_);
v___x_5940_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_5940_, 0, v___x_5936_);
lean_ctor_set(v___x_5940_, 1, v___x_5939_);
v___x_5941_ = lean_obj_once(&l_Lean_Meta_MatcherApp_addArg___lam__0___closed__5, &l_Lean_Meta_MatcherApp_addArg___lam__0___closed__5_once, _init_l_Lean_Meta_MatcherApp_addArg___lam__0___closed__5);
v___x_5942_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_5942_, 0, v___x_5940_);
lean_ctor_set(v___x_5942_, 1, v___x_5941_);
v___x_5943_ = l_Lean_throwError___at___00__private_Lean_Meta_Match_MatcherApp_Transform_0__Lean_Meta_MatcherApp_updateAlts_spec__0___redArg(v___x_5942_, v___y_5836_, v___y_5837_, v___y_5838_, v___y_5839_);
v_a_5944_ = lean_ctor_get(v___x_5943_, 0);
v_isSharedCheck_5951_ = !lean_is_exclusive(v___x_5943_);
if (v_isSharedCheck_5951_ == 0)
{
v___x_5946_ = v___x_5943_;
v_isShared_5947_ = v_isSharedCheck_5951_;
goto v_resetjp_5945_;
}
else
{
lean_inc(v_a_5944_);
lean_dec(v___x_5943_);
v___x_5946_ = lean_box(0);
v_isShared_5947_ = v_isSharedCheck_5951_;
goto v_resetjp_5945_;
}
v_resetjp_5945_:
{
lean_object* v___x_5949_; 
if (v_isShared_5947_ == 0)
{
v___x_5949_ = v___x_5946_;
goto v_reusejp_5948_;
}
else
{
lean_object* v_reuseFailAlloc_5950_; 
v_reuseFailAlloc_5950_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5950_, 0, v_a_5944_);
v___x_5949_ = v_reuseFailAlloc_5950_;
goto v_reusejp_5948_;
}
v_reusejp_5948_:
{
return v___x_5949_;
}
}
}
else
{
goto v___jp_5841_;
}
v___jp_5841_:
{
lean_object* v___x_5842_; 
lean_inc(v___y_5839_);
lean_inc_ref(v___y_5838_);
lean_inc(v___y_5837_);
lean_inc_ref(v___y_5836_);
lean_inc_ref(v_motiveArgs_5834_);
v___x_5842_ = lean_apply_7(v_onMotive_5827_, v_motiveArgs_5834_, v_motiveBody_5835_, v___y_5836_, v___y_5837_, v___y_5838_, v___y_5839_, lean_box(0));
if (lean_obj_tag(v___x_5842_) == 0)
{
lean_object* v_a_5843_; lean_object* v_discrInfos_5844_; lean_object* v___x_5845_; lean_object* v_addHEqualities_5846_; lean_object* v___x_5847_; lean_object* v___x_5848_; lean_object* v___x_5849_; lean_object* v___x_5850_; lean_object* v___x_5851_; lean_object* v___x_5852_; lean_object* v___x_5853_; lean_object* v___x_5854_; size_t v_sz_5855_; lean_object* v___x_5856_; 
v_a_5843_ = lean_ctor_get(v___x_5842_, 0);
lean_inc(v_a_5843_);
lean_dec_ref_known(v___x_5842_, 1);
v_discrInfos_5844_ = lean_ctor_get(v_toMatcherInfo_5828_, 4);
lean_inc_ref(v_discrInfos_5844_);
lean_dec_ref(v_toMatcherInfo_5828_);
v___x_5845_ = lean_unsigned_to_nat(0u);
v_addHEqualities_5846_ = ((lean_object*)(l_Lean_Meta_MatcherApp_transform___redArg___lam__16___closed__0));
v___x_5847_ = lean_array_get_size(v_a_5829_);
v___x_5848_ = l_Array_toSubarray___redArg(v_a_5829_, v___x_5845_, v___x_5847_);
v___x_5849_ = lean_array_get_size(v_discrInfos_5844_);
v___x_5850_ = l_Array_toSubarray___redArg(v_discrInfos_5844_, v___x_5845_, v___x_5849_);
v___x_5851_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5851_, 0, v___x_5848_);
lean_ctor_set(v___x_5851_, 1, v___x_5850_);
v___x_5852_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5852_, 0, v_addHEqualities_5846_);
lean_ctor_set(v___x_5852_, 1, v___x_5851_);
v___x_5853_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5853_, 0, v_addHEqualities_5846_);
lean_ctor_set(v___x_5853_, 1, v___x_5852_);
v___x_5854_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5854_, 0, v_a_5843_);
lean_ctor_set(v___x_5854_, 1, v___x_5853_);
v_sz_5855_ = lean_array_size(v_motiveArgs_5834_);
v___x_5856_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__7(v_addEqualities_5830_, v_isCasesOn_5831_, v_motiveArgs_5834_, v_sz_5855_, v___x_5832_, v___x_5854_, v___y_5836_, v___y_5837_, v___y_5838_, v___y_5839_);
if (lean_obj_tag(v___x_5856_) == 0)
{
lean_object* v_a_5857_; lean_object* v_snd_5858_; lean_object* v_snd_5859_; lean_object* v_fst_5860_; lean_object* v___x_5862_; uint8_t v_isShared_5863_; uint8_t v_isSharedCheck_5915_; 
v_a_5857_ = lean_ctor_get(v___x_5856_, 0);
lean_inc(v_a_5857_);
lean_dec_ref_known(v___x_5856_, 1);
v_snd_5858_ = lean_ctor_get(v_a_5857_, 1);
lean_inc(v_snd_5858_);
v_snd_5859_ = lean_ctor_get(v_snd_5858_, 1);
lean_inc(v_snd_5859_);
v_fst_5860_ = lean_ctor_get(v_a_5857_, 0);
v_isSharedCheck_5915_ = !lean_is_exclusive(v_a_5857_);
if (v_isSharedCheck_5915_ == 0)
{
lean_object* v_unused_5916_; 
v_unused_5916_ = lean_ctor_get(v_a_5857_, 1);
lean_dec(v_unused_5916_);
v___x_5862_ = v_a_5857_;
v_isShared_5863_ = v_isSharedCheck_5915_;
goto v_resetjp_5861_;
}
else
{
lean_inc(v_fst_5860_);
lean_dec(v_a_5857_);
v___x_5862_ = lean_box(0);
v_isShared_5863_ = v_isSharedCheck_5915_;
goto v_resetjp_5861_;
}
v_resetjp_5861_:
{
lean_object* v_fst_5864_; lean_object* v___x_5866_; uint8_t v_isShared_5867_; uint8_t v_isSharedCheck_5913_; 
v_fst_5864_ = lean_ctor_get(v_snd_5858_, 0);
v_isSharedCheck_5913_ = !lean_is_exclusive(v_snd_5858_);
if (v_isSharedCheck_5913_ == 0)
{
lean_object* v_unused_5914_; 
v_unused_5914_ = lean_ctor_get(v_snd_5858_, 1);
lean_dec(v_unused_5914_);
v___x_5866_ = v_snd_5858_;
v_isShared_5867_ = v_isSharedCheck_5913_;
goto v_resetjp_5865_;
}
else
{
lean_inc(v_fst_5864_);
lean_dec(v_snd_5858_);
v___x_5866_ = lean_box(0);
v_isShared_5867_ = v_isSharedCheck_5913_;
goto v_resetjp_5865_;
}
v_resetjp_5865_:
{
lean_object* v_fst_5868_; lean_object* v___x_5870_; uint8_t v_isShared_5871_; uint8_t v_isSharedCheck_5911_; 
v_fst_5868_ = lean_ctor_get(v_snd_5859_, 0);
v_isSharedCheck_5911_ = !lean_is_exclusive(v_snd_5859_);
if (v_isSharedCheck_5911_ == 0)
{
lean_object* v_unused_5912_; 
v_unused_5912_ = lean_ctor_get(v_snd_5859_, 1);
lean_dec(v_unused_5912_);
v___x_5870_ = v_snd_5859_;
v_isShared_5871_ = v_isSharedCheck_5911_;
goto v_resetjp_5869_;
}
else
{
lean_inc(v_fst_5868_);
lean_dec(v_snd_5859_);
v___x_5870_ = lean_box(0);
v_isShared_5871_ = v_isSharedCheck_5911_;
goto v_resetjp_5869_;
}
v_resetjp_5869_:
{
uint8_t v___x_5872_; uint8_t v___x_5873_; uint8_t v___x_5874_; lean_object* v___x_5875_; 
v___x_5872_ = 0;
v___x_5873_ = 1;
v___x_5874_ = 1;
lean_inc(v_fst_5860_);
v___x_5875_ = l_Lean_Meta_mkLambdaFVars(v_motiveArgs_5834_, v_fst_5860_, v___x_5872_, v___x_5873_, v___x_5872_, v___x_5873_, v___x_5874_, v___y_5836_, v___y_5837_, v___y_5838_, v___y_5839_);
lean_dec_ref(v_motiveArgs_5834_);
if (lean_obj_tag(v___x_5875_) == 0)
{
lean_object* v_a_5876_; lean_object* v___x_5877_; 
v_a_5876_ = lean_ctor_get(v___x_5875_, 0);
lean_inc(v_a_5876_);
lean_dec_ref_known(v___x_5875_, 1);
v___x_5877_ = l_Lean_Meta_getLevel(v_fst_5860_, v___y_5836_, v___y_5837_, v___y_5838_, v___y_5839_);
if (lean_obj_tag(v___x_5877_) == 0)
{
lean_object* v_a_5878_; lean_object* v___x_5880_; uint8_t v_isShared_5881_; uint8_t v_isSharedCheck_5894_; 
v_a_5878_ = lean_ctor_get(v___x_5877_, 0);
v_isSharedCheck_5894_ = !lean_is_exclusive(v___x_5877_);
if (v_isSharedCheck_5894_ == 0)
{
v___x_5880_ = v___x_5877_;
v_isShared_5881_ = v_isSharedCheck_5894_;
goto v_resetjp_5879_;
}
else
{
lean_inc(v_a_5878_);
lean_dec(v___x_5877_);
v___x_5880_ = lean_box(0);
v_isShared_5881_ = v_isSharedCheck_5894_;
goto v_resetjp_5879_;
}
v_resetjp_5879_:
{
lean_object* v___x_5883_; 
if (v_isShared_5871_ == 0)
{
lean_ctor_set(v___x_5870_, 1, v_fst_5868_);
lean_ctor_set(v___x_5870_, 0, v_fst_5864_);
v___x_5883_ = v___x_5870_;
goto v_reusejp_5882_;
}
else
{
lean_object* v_reuseFailAlloc_5893_; 
v_reuseFailAlloc_5893_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5893_, 0, v_fst_5864_);
lean_ctor_set(v_reuseFailAlloc_5893_, 1, v_fst_5868_);
v___x_5883_ = v_reuseFailAlloc_5893_;
goto v_reusejp_5882_;
}
v_reusejp_5882_:
{
lean_object* v___x_5885_; 
if (v_isShared_5867_ == 0)
{
lean_ctor_set(v___x_5866_, 1, v___x_5883_);
lean_ctor_set(v___x_5866_, 0, v_a_5878_);
v___x_5885_ = v___x_5866_;
goto v_reusejp_5884_;
}
else
{
lean_object* v_reuseFailAlloc_5892_; 
v_reuseFailAlloc_5892_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5892_, 0, v_a_5878_);
lean_ctor_set(v_reuseFailAlloc_5892_, 1, v___x_5883_);
v___x_5885_ = v_reuseFailAlloc_5892_;
goto v_reusejp_5884_;
}
v_reusejp_5884_:
{
lean_object* v___x_5887_; 
if (v_isShared_5863_ == 0)
{
lean_ctor_set(v___x_5862_, 1, v___x_5885_);
lean_ctor_set(v___x_5862_, 0, v_a_5876_);
v___x_5887_ = v___x_5862_;
goto v_reusejp_5886_;
}
else
{
lean_object* v_reuseFailAlloc_5891_; 
v_reuseFailAlloc_5891_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5891_, 0, v_a_5876_);
lean_ctor_set(v_reuseFailAlloc_5891_, 1, v___x_5885_);
v___x_5887_ = v_reuseFailAlloc_5891_;
goto v_reusejp_5886_;
}
v_reusejp_5886_:
{
lean_object* v___x_5889_; 
if (v_isShared_5881_ == 0)
{
lean_ctor_set(v___x_5880_, 0, v___x_5887_);
v___x_5889_ = v___x_5880_;
goto v_reusejp_5888_;
}
else
{
lean_object* v_reuseFailAlloc_5890_; 
v_reuseFailAlloc_5890_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5890_, 0, v___x_5887_);
v___x_5889_ = v_reuseFailAlloc_5890_;
goto v_reusejp_5888_;
}
v_reusejp_5888_:
{
return v___x_5889_;
}
}
}
}
}
}
else
{
lean_object* v_a_5895_; lean_object* v___x_5897_; uint8_t v_isShared_5898_; uint8_t v_isSharedCheck_5902_; 
lean_dec(v_a_5876_);
lean_del_object(v___x_5870_);
lean_dec(v_fst_5868_);
lean_del_object(v___x_5866_);
lean_dec(v_fst_5864_);
lean_del_object(v___x_5862_);
v_a_5895_ = lean_ctor_get(v___x_5877_, 0);
v_isSharedCheck_5902_ = !lean_is_exclusive(v___x_5877_);
if (v_isSharedCheck_5902_ == 0)
{
v___x_5897_ = v___x_5877_;
v_isShared_5898_ = v_isSharedCheck_5902_;
goto v_resetjp_5896_;
}
else
{
lean_inc(v_a_5895_);
lean_dec(v___x_5877_);
v___x_5897_ = lean_box(0);
v_isShared_5898_ = v_isSharedCheck_5902_;
goto v_resetjp_5896_;
}
v_resetjp_5896_:
{
lean_object* v___x_5900_; 
if (v_isShared_5898_ == 0)
{
v___x_5900_ = v___x_5897_;
goto v_reusejp_5899_;
}
else
{
lean_object* v_reuseFailAlloc_5901_; 
v_reuseFailAlloc_5901_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5901_, 0, v_a_5895_);
v___x_5900_ = v_reuseFailAlloc_5901_;
goto v_reusejp_5899_;
}
v_reusejp_5899_:
{
return v___x_5900_;
}
}
}
}
else
{
lean_object* v_a_5903_; lean_object* v___x_5905_; uint8_t v_isShared_5906_; uint8_t v_isSharedCheck_5910_; 
lean_del_object(v___x_5870_);
lean_dec(v_fst_5868_);
lean_del_object(v___x_5866_);
lean_dec(v_fst_5864_);
lean_del_object(v___x_5862_);
lean_dec(v_fst_5860_);
v_a_5903_ = lean_ctor_get(v___x_5875_, 0);
v_isSharedCheck_5910_ = !lean_is_exclusive(v___x_5875_);
if (v_isSharedCheck_5910_ == 0)
{
v___x_5905_ = v___x_5875_;
v_isShared_5906_ = v_isSharedCheck_5910_;
goto v_resetjp_5904_;
}
else
{
lean_inc(v_a_5903_);
lean_dec(v___x_5875_);
v___x_5905_ = lean_box(0);
v_isShared_5906_ = v_isSharedCheck_5910_;
goto v_resetjp_5904_;
}
v_resetjp_5904_:
{
lean_object* v___x_5908_; 
if (v_isShared_5906_ == 0)
{
v___x_5908_ = v___x_5905_;
goto v_reusejp_5907_;
}
else
{
lean_object* v_reuseFailAlloc_5909_; 
v_reuseFailAlloc_5909_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5909_, 0, v_a_5903_);
v___x_5908_ = v_reuseFailAlloc_5909_;
goto v_reusejp_5907_;
}
v_reusejp_5907_:
{
return v___x_5908_;
}
}
}
}
}
}
}
else
{
lean_object* v_a_5917_; lean_object* v___x_5919_; uint8_t v_isShared_5920_; uint8_t v_isSharedCheck_5924_; 
lean_dec_ref(v_motiveArgs_5834_);
v_a_5917_ = lean_ctor_get(v___x_5856_, 0);
v_isSharedCheck_5924_ = !lean_is_exclusive(v___x_5856_);
if (v_isSharedCheck_5924_ == 0)
{
v___x_5919_ = v___x_5856_;
v_isShared_5920_ = v_isSharedCheck_5924_;
goto v_resetjp_5918_;
}
else
{
lean_inc(v_a_5917_);
lean_dec(v___x_5856_);
v___x_5919_ = lean_box(0);
v_isShared_5920_ = v_isSharedCheck_5924_;
goto v_resetjp_5918_;
}
v_resetjp_5918_:
{
lean_object* v___x_5922_; 
if (v_isShared_5920_ == 0)
{
v___x_5922_ = v___x_5919_;
goto v_reusejp_5921_;
}
else
{
lean_object* v_reuseFailAlloc_5923_; 
v_reuseFailAlloc_5923_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5923_, 0, v_a_5917_);
v___x_5922_ = v_reuseFailAlloc_5923_;
goto v_reusejp_5921_;
}
v_reusejp_5921_:
{
return v___x_5922_;
}
}
}
}
else
{
lean_object* v_a_5925_; lean_object* v___x_5927_; uint8_t v_isShared_5928_; uint8_t v_isSharedCheck_5932_; 
lean_dec_ref(v_motiveArgs_5834_);
lean_dec_ref(v_a_5829_);
lean_dec_ref(v_toMatcherInfo_5828_);
v_a_5925_ = lean_ctor_get(v___x_5842_, 0);
v_isSharedCheck_5932_ = !lean_is_exclusive(v___x_5842_);
if (v_isSharedCheck_5932_ == 0)
{
v___x_5927_ = v___x_5842_;
v_isShared_5928_ = v_isSharedCheck_5932_;
goto v_resetjp_5926_;
}
else
{
lean_inc(v_a_5925_);
lean_dec(v___x_5842_);
v___x_5927_ = lean_box(0);
v_isShared_5928_ = v_isSharedCheck_5932_;
goto v_resetjp_5926_;
}
v_resetjp_5926_:
{
lean_object* v___x_5930_; 
if (v_isShared_5928_ == 0)
{
v___x_5930_ = v___x_5927_;
goto v_reusejp_5929_;
}
else
{
lean_object* v_reuseFailAlloc_5931_; 
v_reuseFailAlloc_5931_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5931_, 0, v_a_5925_);
v___x_5930_ = v_reuseFailAlloc_5931_;
goto v_reusejp_5929_;
}
v_reusejp_5929_:
{
return v___x_5930_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4___lam__3___boxed(lean_object* v_onMotive_5952_, lean_object* v_toMatcherInfo_5953_, lean_object* v_a_5954_, lean_object* v_addEqualities_5955_, lean_object* v_isCasesOn_5956_, lean_object* v___x_5957_, lean_object* v_discrs_5958_, lean_object* v_motiveArgs_5959_, lean_object* v_motiveBody_5960_, lean_object* v___y_5961_, lean_object* v___y_5962_, lean_object* v___y_5963_, lean_object* v___y_5964_, lean_object* v___y_5965_){
_start:
{
uint8_t v_addEqualities_boxed_5966_; uint8_t v_isCasesOn_boxed_5967_; size_t v___x_35079__boxed_5968_; lean_object* v_res_5969_; 
v_addEqualities_boxed_5966_ = lean_unbox(v_addEqualities_5955_);
v_isCasesOn_boxed_5967_ = lean_unbox(v_isCasesOn_5956_);
v___x_35079__boxed_5968_ = lean_unbox_usize(v___x_5957_);
lean_dec(v___x_5957_);
v_res_5969_ = l_Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4___lam__3(v_onMotive_5952_, v_toMatcherInfo_5953_, v_a_5954_, v_addEqualities_boxed_5966_, v_isCasesOn_boxed_5967_, v___x_35079__boxed_5968_, v_discrs_5958_, v_motiveArgs_5959_, v_motiveBody_5960_, v___y_5961_, v___y_5962_, v___y_5963_, v___y_5964_);
lean_dec(v___y_5964_);
lean_dec_ref(v___y_5963_);
lean_dec(v___y_5962_);
lean_dec_ref(v___y_5961_);
lean_dec_ref(v_discrs_5958_);
return v_res_5969_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__8(lean_object* v_as_5970_, size_t v_sz_5971_, size_t v_i_5972_, lean_object* v_b_5973_, lean_object* v___y_5974_, lean_object* v___y_5975_, lean_object* v___y_5976_, lean_object* v___y_5977_){
_start:
{
lean_object* v_a_5980_; uint8_t v___x_5984_; 
v___x_5984_ = lean_usize_dec_lt(v_i_5972_, v_sz_5971_);
if (v___x_5984_ == 0)
{
lean_object* v___x_5985_; 
v___x_5985_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_5985_, 0, v_b_5973_);
return v___x_5985_;
}
else
{
lean_object* v_snd_5986_; lean_object* v_snd_5987_; lean_object* v_fst_5988_; lean_object* v___x_5990_; uint8_t v_isShared_5991_; uint8_t v_isSharedCheck_6048_; 
v_snd_5986_ = lean_ctor_get(v_b_5973_, 1);
lean_inc(v_snd_5986_);
v_snd_5987_ = lean_ctor_get(v_snd_5986_, 1);
lean_inc(v_snd_5987_);
v_fst_5988_ = lean_ctor_get(v_b_5973_, 0);
v_isSharedCheck_6048_ = !lean_is_exclusive(v_b_5973_);
if (v_isSharedCheck_6048_ == 0)
{
lean_object* v_unused_6049_; 
v_unused_6049_ = lean_ctor_get(v_b_5973_, 1);
lean_dec(v_unused_6049_);
v___x_5990_ = v_b_5973_;
v_isShared_5991_ = v_isSharedCheck_6048_;
goto v_resetjp_5989_;
}
else
{
lean_inc(v_fst_5988_);
lean_dec(v_b_5973_);
v___x_5990_ = lean_box(0);
v_isShared_5991_ = v_isSharedCheck_6048_;
goto v_resetjp_5989_;
}
v_resetjp_5989_:
{
lean_object* v_fst_5992_; lean_object* v___x_5994_; uint8_t v_isShared_5995_; uint8_t v_isSharedCheck_6046_; 
v_fst_5992_ = lean_ctor_get(v_snd_5986_, 0);
v_isSharedCheck_6046_ = !lean_is_exclusive(v_snd_5986_);
if (v_isSharedCheck_6046_ == 0)
{
lean_object* v_unused_6047_; 
v_unused_6047_ = lean_ctor_get(v_snd_5986_, 1);
lean_dec(v_unused_6047_);
v___x_5994_ = v_snd_5986_;
v_isShared_5995_ = v_isSharedCheck_6046_;
goto v_resetjp_5993_;
}
else
{
lean_inc(v_fst_5992_);
lean_dec(v_snd_5986_);
v___x_5994_ = lean_box(0);
v_isShared_5995_ = v_isSharedCheck_6046_;
goto v_resetjp_5993_;
}
v_resetjp_5993_:
{
lean_object* v_array_5996_; lean_object* v_start_5997_; lean_object* v_stop_5998_; uint8_t v___x_5999_; 
v_array_5996_ = lean_ctor_get(v_snd_5987_, 0);
v_start_5997_ = lean_ctor_get(v_snd_5987_, 1);
v_stop_5998_ = lean_ctor_get(v_snd_5987_, 2);
v___x_5999_ = lean_nat_dec_lt(v_start_5997_, v_stop_5998_);
if (v___x_5999_ == 0)
{
lean_object* v___x_6001_; 
if (v_isShared_5995_ == 0)
{
v___x_6001_ = v___x_5994_;
goto v_reusejp_6000_;
}
else
{
lean_object* v_reuseFailAlloc_6006_; 
v_reuseFailAlloc_6006_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_6006_, 0, v_fst_5992_);
lean_ctor_set(v_reuseFailAlloc_6006_, 1, v_snd_5987_);
v___x_6001_ = v_reuseFailAlloc_6006_;
goto v_reusejp_6000_;
}
v_reusejp_6000_:
{
lean_object* v___x_6003_; 
if (v_isShared_5991_ == 0)
{
lean_ctor_set(v___x_5990_, 1, v___x_6001_);
v___x_6003_ = v___x_5990_;
goto v_reusejp_6002_;
}
else
{
lean_object* v_reuseFailAlloc_6005_; 
v_reuseFailAlloc_6005_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_6005_, 0, v_fst_5988_);
lean_ctor_set(v_reuseFailAlloc_6005_, 1, v___x_6001_);
v___x_6003_ = v_reuseFailAlloc_6005_;
goto v_reusejp_6002_;
}
v_reusejp_6002_:
{
lean_object* v___x_6004_; 
v___x_6004_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_6004_, 0, v___x_6003_);
return v___x_6004_;
}
}
}
else
{
lean_object* v___x_6008_; uint8_t v_isShared_6009_; uint8_t v_isSharedCheck_6042_; 
lean_inc(v_stop_5998_);
lean_inc(v_start_5997_);
lean_inc_ref(v_array_5996_);
v_isSharedCheck_6042_ = !lean_is_exclusive(v_snd_5987_);
if (v_isSharedCheck_6042_ == 0)
{
lean_object* v_unused_6043_; lean_object* v_unused_6044_; lean_object* v_unused_6045_; 
v_unused_6043_ = lean_ctor_get(v_snd_5987_, 2);
lean_dec(v_unused_6043_);
v_unused_6044_ = lean_ctor_get(v_snd_5987_, 1);
lean_dec(v_unused_6044_);
v_unused_6045_ = lean_ctor_get(v_snd_5987_, 0);
lean_dec(v_unused_6045_);
v___x_6008_ = v_snd_5987_;
v_isShared_6009_ = v_isSharedCheck_6042_;
goto v_resetjp_6007_;
}
else
{
lean_dec(v_snd_5987_);
v___x_6008_ = lean_box(0);
v_isShared_6009_ = v_isSharedCheck_6042_;
goto v_resetjp_6007_;
}
v_resetjp_6007_:
{
lean_object* v___x_6010_; lean_object* v___x_6011_; lean_object* v___x_6012_; lean_object* v___x_6014_; 
v___x_6010_ = lean_array_fget(v_array_5996_, v_start_5997_);
v___x_6011_ = lean_unsigned_to_nat(1u);
v___x_6012_ = lean_nat_add(v_start_5997_, v___x_6011_);
lean_dec(v_start_5997_);
if (v_isShared_6009_ == 0)
{
lean_ctor_set(v___x_6008_, 1, v___x_6012_);
v___x_6014_ = v___x_6008_;
goto v_reusejp_6013_;
}
else
{
lean_object* v_reuseFailAlloc_6041_; 
v_reuseFailAlloc_6041_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_6041_, 0, v_array_5996_);
lean_ctor_set(v_reuseFailAlloc_6041_, 1, v___x_6012_);
lean_ctor_set(v_reuseFailAlloc_6041_, 2, v_stop_5998_);
v___x_6014_ = v_reuseFailAlloc_6041_;
goto v_reusejp_6013_;
}
v_reusejp_6013_:
{
lean_object* v___y_6016_; 
if (lean_obj_tag(v___x_6010_) == 0)
{
lean_object* v___x_6034_; lean_object* v___x_6035_; 
lean_del_object(v___x_5994_);
lean_del_object(v___x_5990_);
v___x_6034_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_6034_, 0, v_fst_5992_);
lean_ctor_set(v___x_6034_, 1, v___x_6014_);
v___x_6035_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_6035_, 0, v_fst_5988_);
lean_ctor_set(v___x_6035_, 1, v___x_6034_);
v_a_5980_ = v___x_6035_;
goto v___jp_5979_;
}
else
{
lean_object* v_val_6036_; lean_object* v_a_6037_; uint8_t v___x_6038_; 
v_val_6036_ = lean_ctor_get(v___x_6010_, 0);
lean_inc(v_val_6036_);
lean_dec_ref_known(v___x_6010_, 1);
v_a_6037_ = lean_array_uget_borrowed(v_as_5970_, v_i_5972_);
v___x_6038_ = lean_unbox(v_val_6036_);
lean_dec(v_val_6036_);
if (v___x_6038_ == 0)
{
lean_object* v___x_6039_; 
lean_inc(v_a_6037_);
v___x_6039_ = l_Lean_Meta_mkEqRefl(v_a_6037_, v___y_5974_, v___y_5975_, v___y_5976_, v___y_5977_);
v___y_6016_ = v___x_6039_;
goto v___jp_6015_;
}
else
{
lean_object* v___x_6040_; 
lean_inc(v_a_6037_);
v___x_6040_ = l_Lean_Meta_mkHEqRefl(v_a_6037_, v___y_5974_, v___y_5975_, v___y_5976_, v___y_5977_);
v___y_6016_ = v___x_6040_;
goto v___jp_6015_;
}
}
v___jp_6015_:
{
if (lean_obj_tag(v___y_6016_) == 0)
{
lean_object* v_a_6017_; lean_object* v___x_6018_; lean_object* v___x_6019_; lean_object* v___x_6021_; 
v_a_6017_ = lean_ctor_get(v___y_6016_, 0);
lean_inc(v_a_6017_);
lean_dec_ref_known(v___y_6016_, 1);
v___x_6018_ = lean_array_push(v_fst_5988_, v_a_6017_);
v___x_6019_ = lean_nat_add(v_fst_5992_, v___x_6011_);
lean_dec(v_fst_5992_);
if (v_isShared_5995_ == 0)
{
lean_ctor_set(v___x_5994_, 1, v___x_6014_);
lean_ctor_set(v___x_5994_, 0, v___x_6019_);
v___x_6021_ = v___x_5994_;
goto v_reusejp_6020_;
}
else
{
lean_object* v_reuseFailAlloc_6025_; 
v_reuseFailAlloc_6025_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_6025_, 0, v___x_6019_);
lean_ctor_set(v_reuseFailAlloc_6025_, 1, v___x_6014_);
v___x_6021_ = v_reuseFailAlloc_6025_;
goto v_reusejp_6020_;
}
v_reusejp_6020_:
{
lean_object* v___x_6023_; 
if (v_isShared_5991_ == 0)
{
lean_ctor_set(v___x_5990_, 1, v___x_6021_);
lean_ctor_set(v___x_5990_, 0, v___x_6018_);
v___x_6023_ = v___x_5990_;
goto v_reusejp_6022_;
}
else
{
lean_object* v_reuseFailAlloc_6024_; 
v_reuseFailAlloc_6024_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_6024_, 0, v___x_6018_);
lean_ctor_set(v_reuseFailAlloc_6024_, 1, v___x_6021_);
v___x_6023_ = v_reuseFailAlloc_6024_;
goto v_reusejp_6022_;
}
v_reusejp_6022_:
{
v_a_5980_ = v___x_6023_;
goto v___jp_5979_;
}
}
}
else
{
lean_object* v_a_6026_; lean_object* v___x_6028_; uint8_t v_isShared_6029_; uint8_t v_isSharedCheck_6033_; 
lean_dec_ref(v___x_6014_);
lean_del_object(v___x_5994_);
lean_dec(v_fst_5992_);
lean_del_object(v___x_5990_);
lean_dec(v_fst_5988_);
v_a_6026_ = lean_ctor_get(v___y_6016_, 0);
v_isSharedCheck_6033_ = !lean_is_exclusive(v___y_6016_);
if (v_isSharedCheck_6033_ == 0)
{
v___x_6028_ = v___y_6016_;
v_isShared_6029_ = v_isSharedCheck_6033_;
goto v_resetjp_6027_;
}
else
{
lean_inc(v_a_6026_);
lean_dec(v___y_6016_);
v___x_6028_ = lean_box(0);
v_isShared_6029_ = v_isSharedCheck_6033_;
goto v_resetjp_6027_;
}
v_resetjp_6027_:
{
lean_object* v___x_6031_; 
if (v_isShared_6029_ == 0)
{
v___x_6031_ = v___x_6028_;
goto v_reusejp_6030_;
}
else
{
lean_object* v_reuseFailAlloc_6032_; 
v_reuseFailAlloc_6032_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_6032_, 0, v_a_6026_);
v___x_6031_ = v_reuseFailAlloc_6032_;
goto v_reusejp_6030_;
}
v_reusejp_6030_:
{
return v___x_6031_;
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
v___jp_5979_:
{
size_t v___x_5981_; size_t v___x_5982_; 
v___x_5981_ = ((size_t)1ULL);
v___x_5982_ = lean_usize_add(v_i_5972_, v___x_5981_);
v_i_5972_ = v___x_5982_;
v_b_5973_ = v_a_5980_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__8___boxed(lean_object* v_as_6050_, lean_object* v_sz_6051_, lean_object* v_i_6052_, lean_object* v_b_6053_, lean_object* v___y_6054_, lean_object* v___y_6055_, lean_object* v___y_6056_, lean_object* v___y_6057_, lean_object* v___y_6058_){
_start:
{
size_t v_sz_boxed_6059_; size_t v_i_boxed_6060_; lean_object* v_res_6061_; 
v_sz_boxed_6059_ = lean_unbox_usize(v_sz_6051_);
lean_dec(v_sz_6051_);
v_i_boxed_6060_ = lean_unbox_usize(v_i_6052_);
lean_dec(v_i_6052_);
v_res_6061_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__8(v_as_6050_, v_sz_boxed_6059_, v_i_boxed_6060_, v_b_6053_, v___y_6054_, v___y_6055_, v___y_6056_, v___y_6057_);
lean_dec(v___y_6057_);
lean_dec_ref(v___y_6056_);
lean_dec(v___y_6055_);
lean_dec_ref(v___y_6054_);
lean_dec_ref(v_as_6050_);
return v_res_6061_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__10___redArg___lam__0(lean_object* v___x_6062_, lean_object* v___y_6063_, lean_object* v___y_6064_, lean_object* v___y_6065_, lean_object* v___y_6066_){
_start:
{
lean_object* v___x_6068_; 
v___x_6068_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_6068_, 0, v___x_6062_);
return v___x_6068_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__10___redArg___lam__0___boxed(lean_object* v___x_6069_, lean_object* v___y_6070_, lean_object* v___y_6071_, lean_object* v___y_6072_, lean_object* v___y_6073_, lean_object* v___y_6074_){
_start:
{
lean_object* v_res_6075_; 
v_res_6075_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__10___redArg___lam__0(v___x_6069_, v___y_6070_, v___y_6071_, v___y_6072_, v___y_6073_);
lean_dec(v___y_6073_);
lean_dec_ref(v___y_6072_);
lean_dec(v___y_6071_);
lean_dec_ref(v___y_6070_);
return v_res_6075_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__5___redArg(size_t v_sz_6076_, size_t v_i_6077_, lean_object* v_bs_6078_, lean_object* v___y_6079_, lean_object* v___y_6080_, lean_object* v___y_6081_){
_start:
{
uint8_t v___x_6083_; 
v___x_6083_ = lean_usize_dec_lt(v_i_6077_, v_sz_6076_);
if (v___x_6083_ == 0)
{
lean_object* v___x_6084_; 
v___x_6084_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_6084_, 0, v_bs_6078_);
return v___x_6084_;
}
else
{
lean_object* v_v_6085_; lean_object* v___x_6086_; lean_object* v_bs_x27_6087_; lean_object* v___x_6088_; lean_object* v___x_6089_; 
v_v_6085_ = lean_array_uget(v_bs_6078_, v_i_6077_);
v___x_6086_ = lean_unsigned_to_nat(0u);
v_bs_x27_6087_ = lean_array_uset(v_bs_6078_, v_i_6077_, v___x_6086_);
v___x_6088_ = l_Lean_Expr_fvarId_x21(v_v_6085_);
lean_dec(v_v_6085_);
v___x_6089_ = l_Lean_FVarId_getUserName___redArg(v___x_6088_, v___y_6079_, v___y_6080_, v___y_6081_);
if (lean_obj_tag(v___x_6089_) == 0)
{
lean_object* v_a_6090_; size_t v___x_6091_; size_t v___x_6092_; lean_object* v___x_6093_; 
v_a_6090_ = lean_ctor_get(v___x_6089_, 0);
lean_inc(v_a_6090_);
lean_dec_ref_known(v___x_6089_, 1);
v___x_6091_ = ((size_t)1ULL);
v___x_6092_ = lean_usize_add(v_i_6077_, v___x_6091_);
v___x_6093_ = lean_array_uset(v_bs_x27_6087_, v_i_6077_, v_a_6090_);
v_i_6077_ = v___x_6092_;
v_bs_6078_ = v___x_6093_;
goto _start;
}
else
{
lean_object* v_a_6095_; lean_object* v___x_6097_; uint8_t v_isShared_6098_; uint8_t v_isSharedCheck_6102_; 
lean_dec_ref(v_bs_x27_6087_);
v_a_6095_ = lean_ctor_get(v___x_6089_, 0);
v_isSharedCheck_6102_ = !lean_is_exclusive(v___x_6089_);
if (v_isSharedCheck_6102_ == 0)
{
v___x_6097_ = v___x_6089_;
v_isShared_6098_ = v_isSharedCheck_6102_;
goto v_resetjp_6096_;
}
else
{
lean_inc(v_a_6095_);
lean_dec(v___x_6089_);
v___x_6097_ = lean_box(0);
v_isShared_6098_ = v_isSharedCheck_6102_;
goto v_resetjp_6096_;
}
v_resetjp_6096_:
{
lean_object* v___x_6100_; 
if (v_isShared_6098_ == 0)
{
v___x_6100_ = v___x_6097_;
goto v_reusejp_6099_;
}
else
{
lean_object* v_reuseFailAlloc_6101_; 
v_reuseFailAlloc_6101_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_6101_, 0, v_a_6095_);
v___x_6100_ = v_reuseFailAlloc_6101_;
goto v_reusejp_6099_;
}
v_reusejp_6099_:
{
return v___x_6100_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__5___redArg___boxed(lean_object* v_sz_6103_, lean_object* v_i_6104_, lean_object* v_bs_6105_, lean_object* v___y_6106_, lean_object* v___y_6107_, lean_object* v___y_6108_, lean_object* v___y_6109_){
_start:
{
size_t v_sz_boxed_6110_; size_t v_i_boxed_6111_; lean_object* v_res_6112_; 
v_sz_boxed_6110_ = lean_unbox_usize(v_sz_6103_);
lean_dec(v_sz_6103_);
v_i_boxed_6111_ = lean_unbox_usize(v_i_6104_);
lean_dec(v_i_6104_);
v_res_6112_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__5___redArg(v_sz_boxed_6110_, v_i_boxed_6111_, v_bs_6105_, v___y_6106_, v___y_6107_, v___y_6108_);
lean_dec(v___y_6108_);
lean_dec_ref(v___y_6107_);
lean_dec_ref(v___y_6106_);
return v_res_6112_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__10___redArg___lam__3(lean_object* v_xs_6113_, lean_object* v_x_6114_, lean_object* v___y_6115_, lean_object* v___y_6116_, lean_object* v___y_6117_, lean_object* v___y_6118_){
_start:
{
size_t v_sz_6120_; size_t v___x_6121_; lean_object* v___x_6122_; 
v_sz_6120_ = lean_array_size(v_xs_6113_);
v___x_6121_ = ((size_t)0ULL);
v___x_6122_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__5___redArg(v_sz_6120_, v___x_6121_, v_xs_6113_, v___y_6115_, v___y_6117_, v___y_6118_);
return v___x_6122_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__10___redArg___lam__3___boxed(lean_object* v_xs_6123_, lean_object* v_x_6124_, lean_object* v___y_6125_, lean_object* v___y_6126_, lean_object* v___y_6127_, lean_object* v___y_6128_, lean_object* v___y_6129_){
_start:
{
lean_object* v_res_6130_; 
v_res_6130_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__10___redArg___lam__3(v_xs_6123_, v_x_6124_, v___y_6125_, v___y_6126_, v___y_6127_, v___y_6128_);
lean_dec(v___y_6128_);
lean_dec_ref(v___y_6127_);
lean_dec(v___y_6126_);
lean_dec_ref(v___y_6125_);
lean_dec_ref(v_x_6124_);
return v_res_6130_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__10___redArg___lam__5(lean_object* v___x_6131_, lean_object* v___x_6132_, lean_object* v___f_6133_, uint8_t v___x_6134_, lean_object* v_fst_6135_, lean_object* v___x_6136_, lean_object* v___x_6137_, lean_object* v___x_6138_, lean_object* v___y_6139_, lean_object* v___y_6140_, lean_object* v___y_6141_, lean_object* v___y_6142_){
_start:
{
lean_object* v___x_6144_; 
v___x_6144_ = l_Lean_Meta_forallBoundedTelescope___at___00Lean_Meta_MatcherApp_refineThrough_spec__1___redArg(v___x_6131_, v___x_6132_, v___f_6133_, v___x_6134_, v___x_6134_, v___y_6139_, v___y_6140_, v___y_6141_, v___y_6142_);
if (lean_obj_tag(v___x_6144_) == 0)
{
lean_object* v_a_6145_; lean_object* v___x_6147_; uint8_t v_isShared_6148_; uint8_t v_isSharedCheck_6157_; 
v_a_6145_ = lean_ctor_get(v___x_6144_, 0);
v_isSharedCheck_6157_ = !lean_is_exclusive(v___x_6144_);
if (v_isSharedCheck_6157_ == 0)
{
v___x_6147_ = v___x_6144_;
v_isShared_6148_ = v_isSharedCheck_6157_;
goto v_resetjp_6146_;
}
else
{
lean_inc(v_a_6145_);
lean_dec(v___x_6144_);
v___x_6147_ = lean_box(0);
v_isShared_6148_ = v_isSharedCheck_6157_;
goto v_resetjp_6146_;
}
v_resetjp_6146_:
{
lean_object* v___x_6149_; lean_object* v___x_6150_; lean_object* v___x_6151_; lean_object* v___x_6152_; lean_object* v___x_6153_; lean_object* v___x_6155_; 
v___x_6149_ = lean_array_push(v_fst_6135_, v_a_6145_);
v___x_6150_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_6150_, 0, v___x_6136_);
lean_ctor_set(v___x_6150_, 1, v___x_6137_);
v___x_6151_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_6151_, 0, v___x_6138_);
lean_ctor_set(v___x_6151_, 1, v___x_6150_);
v___x_6152_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_6152_, 0, v___x_6149_);
lean_ctor_set(v___x_6152_, 1, v___x_6151_);
v___x_6153_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_6153_, 0, v___x_6152_);
if (v_isShared_6148_ == 0)
{
lean_ctor_set(v___x_6147_, 0, v___x_6153_);
v___x_6155_ = v___x_6147_;
goto v_reusejp_6154_;
}
else
{
lean_object* v_reuseFailAlloc_6156_; 
v_reuseFailAlloc_6156_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_6156_, 0, v___x_6153_);
v___x_6155_ = v_reuseFailAlloc_6156_;
goto v_reusejp_6154_;
}
v_reusejp_6154_:
{
return v___x_6155_;
}
}
}
else
{
lean_object* v_a_6158_; lean_object* v___x_6160_; uint8_t v_isShared_6161_; uint8_t v_isSharedCheck_6165_; 
lean_dec_ref(v___x_6138_);
lean_dec_ref(v___x_6137_);
lean_dec_ref(v___x_6136_);
lean_dec(v_fst_6135_);
v_a_6158_ = lean_ctor_get(v___x_6144_, 0);
v_isSharedCheck_6165_ = !lean_is_exclusive(v___x_6144_);
if (v_isSharedCheck_6165_ == 0)
{
v___x_6160_ = v___x_6144_;
v_isShared_6161_ = v_isSharedCheck_6165_;
goto v_resetjp_6159_;
}
else
{
lean_inc(v_a_6158_);
lean_dec(v___x_6144_);
v___x_6160_ = lean_box(0);
v_isShared_6161_ = v_isSharedCheck_6165_;
goto v_resetjp_6159_;
}
v_resetjp_6159_:
{
lean_object* v___x_6163_; 
if (v_isShared_6161_ == 0)
{
v___x_6163_ = v___x_6160_;
goto v_reusejp_6162_;
}
else
{
lean_object* v_reuseFailAlloc_6164_; 
v_reuseFailAlloc_6164_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_6164_, 0, v_a_6158_);
v___x_6163_ = v_reuseFailAlloc_6164_;
goto v_reusejp_6162_;
}
v_reusejp_6162_:
{
return v___x_6163_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__10___redArg___lam__5___boxed(lean_object* v___x_6166_, lean_object* v___x_6167_, lean_object* v___f_6168_, lean_object* v___x_6169_, lean_object* v_fst_6170_, lean_object* v___x_6171_, lean_object* v___x_6172_, lean_object* v___x_6173_, lean_object* v___y_6174_, lean_object* v___y_6175_, lean_object* v___y_6176_, lean_object* v___y_6177_, lean_object* v___y_6178_){
_start:
{
uint8_t v___x_35542__boxed_6179_; lean_object* v_res_6180_; 
v___x_35542__boxed_6179_ = lean_unbox(v___x_6169_);
v_res_6180_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__10___redArg___lam__5(v___x_6166_, v___x_6167_, v___f_6168_, v___x_35542__boxed_6179_, v_fst_6170_, v___x_6171_, v___x_6172_, v___x_6173_, v___y_6174_, v___y_6175_, v___y_6176_, v___y_6177_);
lean_dec(v___y_6177_);
lean_dec_ref(v___y_6176_);
lean_dec(v___y_6175_);
lean_dec_ref(v___y_6174_);
return v_res_6180_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_MatcherApp_withUserNames___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__9___redArg(lean_object* v_fvars_6181_, lean_object* v_names_6182_, lean_object* v_k_6183_, lean_object* v___y_6184_, lean_object* v___y_6185_, lean_object* v___y_6186_, lean_object* v___y_6187_){
_start:
{
lean_object* v___x_6189_; 
v___x_6189_ = l___private_Lean_Meta_Match_MatcherApp_Transform_0__Lean_Meta_MatcherApp_withUserNamesImpl___redArg(v_fvars_6181_, v_names_6182_, v_k_6183_, v___y_6184_, v___y_6185_, v___y_6186_, v___y_6187_);
if (lean_obj_tag(v___x_6189_) == 0)
{
lean_object* v_a_6190_; lean_object* v___x_6192_; uint8_t v_isShared_6193_; uint8_t v_isSharedCheck_6197_; 
v_a_6190_ = lean_ctor_get(v___x_6189_, 0);
v_isSharedCheck_6197_ = !lean_is_exclusive(v___x_6189_);
if (v_isSharedCheck_6197_ == 0)
{
v___x_6192_ = v___x_6189_;
v_isShared_6193_ = v_isSharedCheck_6197_;
goto v_resetjp_6191_;
}
else
{
lean_inc(v_a_6190_);
lean_dec(v___x_6189_);
v___x_6192_ = lean_box(0);
v_isShared_6193_ = v_isSharedCheck_6197_;
goto v_resetjp_6191_;
}
v_resetjp_6191_:
{
lean_object* v___x_6195_; 
if (v_isShared_6193_ == 0)
{
v___x_6195_ = v___x_6192_;
goto v_reusejp_6194_;
}
else
{
lean_object* v_reuseFailAlloc_6196_; 
v_reuseFailAlloc_6196_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_6196_, 0, v_a_6190_);
v___x_6195_ = v_reuseFailAlloc_6196_;
goto v_reusejp_6194_;
}
v_reusejp_6194_:
{
return v___x_6195_;
}
}
}
else
{
lean_object* v_a_6198_; lean_object* v___x_6200_; uint8_t v_isShared_6201_; uint8_t v_isSharedCheck_6205_; 
v_a_6198_ = lean_ctor_get(v___x_6189_, 0);
v_isSharedCheck_6205_ = !lean_is_exclusive(v___x_6189_);
if (v_isSharedCheck_6205_ == 0)
{
v___x_6200_ = v___x_6189_;
v_isShared_6201_ = v_isSharedCheck_6205_;
goto v_resetjp_6199_;
}
else
{
lean_inc(v_a_6198_);
lean_dec(v___x_6189_);
v___x_6200_ = lean_box(0);
v_isShared_6201_ = v_isSharedCheck_6205_;
goto v_resetjp_6199_;
}
v_resetjp_6199_:
{
lean_object* v___x_6203_; 
if (v_isShared_6201_ == 0)
{
v___x_6203_ = v___x_6200_;
goto v_reusejp_6202_;
}
else
{
lean_object* v_reuseFailAlloc_6204_; 
v_reuseFailAlloc_6204_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_6204_, 0, v_a_6198_);
v___x_6203_ = v_reuseFailAlloc_6204_;
goto v_reusejp_6202_;
}
v_reusejp_6202_:
{
return v___x_6203_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_MatcherApp_withUserNames___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__9___redArg___boxed(lean_object* v_fvars_6206_, lean_object* v_names_6207_, lean_object* v_k_6208_, lean_object* v___y_6209_, lean_object* v___y_6210_, lean_object* v___y_6211_, lean_object* v___y_6212_, lean_object* v___y_6213_){
_start:
{
lean_object* v_res_6214_; 
v_res_6214_ = l_Lean_Meta_MatcherApp_withUserNames___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__9___redArg(v_fvars_6206_, v_names_6207_, v_k_6208_, v___y_6209_, v___y_6210_, v___y_6211_, v___y_6212_);
lean_dec(v___y_6212_);
lean_dec_ref(v___y_6211_);
lean_dec(v___y_6210_);
lean_dec_ref(v___y_6209_);
lean_dec_ref(v_names_6207_);
lean_dec_ref(v_fvars_6206_);
return v_res_6214_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__10___redArg___lam__1(lean_object* v___x_6215_, lean_object* v_xs_6216_, lean_object* v_remaining_x27_6217_, lean_object* v_ys4_6218_, lean_object* v_onAlt_6219_, lean_object* v_a_6220_, lean_object* v_altType_6221_, uint8_t v___x_6222_, uint8_t v___x_6223_, lean_object* v___y_6224_, lean_object* v___y_6225_, lean_object* v___y_6226_, lean_object* v___y_6227_){
_start:
{
lean_object* v___x_6229_; 
v___x_6229_ = l_Lean_Meta_instantiateLambda(v___x_6215_, v_xs_6216_, v___y_6224_, v___y_6225_, v___y_6226_, v___y_6227_);
if (lean_obj_tag(v___x_6229_) == 0)
{
lean_object* v_a_6230_; lean_object* v___x_6231_; lean_object* v___x_6232_; 
v_a_6230_ = lean_ctor_get(v___x_6229_, 0);
lean_inc(v_a_6230_);
lean_dec_ref_known(v___x_6229_, 1);
lean_inc_ref(v_ys4_6218_);
lean_inc_ref(v_remaining_x27_6217_);
lean_inc_ref_n(v_xs_6216_, 2);
v___x_6231_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_6231_, 0, v_xs_6216_);
lean_ctor_set(v___x_6231_, 1, v_xs_6216_);
lean_ctor_set(v___x_6231_, 2, v_remaining_x27_6217_);
lean_ctor_set(v___x_6231_, 3, v_remaining_x27_6217_);
lean_ctor_set(v___x_6231_, 4, v_ys4_6218_);
lean_inc(v___y_6227_);
lean_inc_ref(v___y_6226_);
lean_inc(v___y_6225_);
lean_inc_ref(v___y_6224_);
v___x_6232_ = lean_apply_9(v_onAlt_6219_, v_a_6220_, v_altType_6221_, v___x_6231_, v_a_6230_, v___y_6224_, v___y_6225_, v___y_6226_, v___y_6227_, lean_box(0));
if (lean_obj_tag(v___x_6232_) == 0)
{
lean_object* v_a_6233_; lean_object* v___x_6234_; uint8_t v___x_6235_; lean_object* v___x_6236_; 
v_a_6233_ = lean_ctor_get(v___x_6232_, 0);
lean_inc(v_a_6233_);
lean_dec_ref_known(v___x_6232_, 1);
v___x_6234_ = l_Array_append___redArg(v_xs_6216_, v_ys4_6218_);
lean_dec_ref(v_ys4_6218_);
v___x_6235_ = 1;
v___x_6236_ = l_Lean_Meta_mkLambdaFVars(v___x_6234_, v_a_6233_, v___x_6222_, v___x_6223_, v___x_6222_, v___x_6223_, v___x_6235_, v___y_6224_, v___y_6225_, v___y_6226_, v___y_6227_);
lean_dec(v___y_6227_);
lean_dec_ref(v___y_6226_);
lean_dec(v___y_6225_);
lean_dec_ref(v___y_6224_);
lean_dec_ref(v___x_6234_);
return v___x_6236_;
}
else
{
lean_dec(v___y_6227_);
lean_dec_ref(v___y_6226_);
lean_dec(v___y_6225_);
lean_dec_ref(v___y_6224_);
lean_dec_ref(v_ys4_6218_);
lean_dec_ref(v_xs_6216_);
return v___x_6232_;
}
}
else
{
lean_dec(v___y_6227_);
lean_dec_ref(v___y_6226_);
lean_dec(v___y_6225_);
lean_dec_ref(v___y_6224_);
lean_dec_ref(v_altType_6221_);
lean_dec(v_a_6220_);
lean_dec_ref(v_onAlt_6219_);
lean_dec_ref(v_ys4_6218_);
lean_dec_ref(v_remaining_x27_6217_);
lean_dec_ref(v_xs_6216_);
return v___x_6229_;
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__10___redArg___lam__1___boxed(lean_object* v___x_6237_, lean_object* v_xs_6238_, lean_object* v_remaining_x27_6239_, lean_object* v_ys4_6240_, lean_object* v_onAlt_6241_, lean_object* v_a_6242_, lean_object* v_altType_6243_, lean_object* v___x_6244_, lean_object* v___x_6245_, lean_object* v___y_6246_, lean_object* v___y_6247_, lean_object* v___y_6248_, lean_object* v___y_6249_, lean_object* v___y_6250_){
_start:
{
uint8_t v___x_35669__boxed_6251_; uint8_t v___x_35670__boxed_6252_; lean_object* v_res_6253_; 
v___x_35669__boxed_6251_ = lean_unbox(v___x_6244_);
v___x_35670__boxed_6252_ = lean_unbox(v___x_6245_);
v_res_6253_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__10___redArg___lam__1(v___x_6237_, v_xs_6238_, v_remaining_x27_6239_, v_ys4_6240_, v_onAlt_6241_, v_a_6242_, v_altType_6243_, v___x_35669__boxed_6251_, v___x_35670__boxed_6252_, v___y_6246_, v___y_6247_, v___y_6248_, v___y_6249_);
return v_res_6253_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__10___redArg___lam__2(lean_object* v___x_6254_, lean_object* v_xs_6255_, lean_object* v_remaining_x27_6256_, lean_object* v_onAlt_6257_, lean_object* v_a_6258_, uint8_t v___x_6259_, uint8_t v___x_6260_, lean_object* v___f_6261_, lean_object* v_ys4_6262_, lean_object* v_altType_6263_, lean_object* v___y_6264_, lean_object* v___y_6265_, lean_object* v___y_6266_, lean_object* v___y_6267_){
_start:
{
lean_object* v___x_6269_; lean_object* v___x_6270_; lean_object* v___f_6271_; lean_object* v___x_6272_; 
v___x_6269_ = lean_box(v___x_6259_);
v___x_6270_ = lean_box(v___x_6260_);
lean_inc_ref(v_xs_6255_);
lean_inc_ref(v___x_6254_);
v___f_6271_ = lean_alloc_closure((void*)(l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__10___redArg___lam__1___boxed), 14, 9);
lean_closure_set(v___f_6271_, 0, v___x_6254_);
lean_closure_set(v___f_6271_, 1, v_xs_6255_);
lean_closure_set(v___f_6271_, 2, v_remaining_x27_6256_);
lean_closure_set(v___f_6271_, 3, v_ys4_6262_);
lean_closure_set(v___f_6271_, 4, v_onAlt_6257_);
lean_closure_set(v___f_6271_, 5, v_a_6258_);
lean_closure_set(v___f_6271_, 6, v_altType_6263_);
lean_closure_set(v___f_6271_, 7, v___x_6269_);
lean_closure_set(v___f_6271_, 8, v___x_6270_);
v___x_6272_ = l_Lean_Meta_lambdaTelescope___at___00Lean_Meta_MatcherApp_addArg_spec__1___redArg(v___x_6254_, v___f_6261_, v___x_6259_, v___y_6264_, v___y_6265_, v___y_6266_, v___y_6267_);
if (lean_obj_tag(v___x_6272_) == 0)
{
lean_object* v_a_6273_; lean_object* v___x_6274_; 
v_a_6273_ = lean_ctor_get(v___x_6272_, 0);
lean_inc(v_a_6273_);
lean_dec_ref_known(v___x_6272_, 1);
v___x_6274_ = l_Lean_Meta_MatcherApp_withUserNames___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__9___redArg(v_xs_6255_, v_a_6273_, v___f_6271_, v___y_6264_, v___y_6265_, v___y_6266_, v___y_6267_);
lean_dec(v_a_6273_);
lean_dec_ref(v_xs_6255_);
return v___x_6274_;
}
else
{
lean_object* v_a_6275_; lean_object* v___x_6277_; uint8_t v_isShared_6278_; uint8_t v_isSharedCheck_6282_; 
lean_dec_ref(v___f_6271_);
lean_dec_ref(v_xs_6255_);
v_a_6275_ = lean_ctor_get(v___x_6272_, 0);
v_isSharedCheck_6282_ = !lean_is_exclusive(v___x_6272_);
if (v_isSharedCheck_6282_ == 0)
{
v___x_6277_ = v___x_6272_;
v_isShared_6278_ = v_isSharedCheck_6282_;
goto v_resetjp_6276_;
}
else
{
lean_inc(v_a_6275_);
lean_dec(v___x_6272_);
v___x_6277_ = lean_box(0);
v_isShared_6278_ = v_isSharedCheck_6282_;
goto v_resetjp_6276_;
}
v_resetjp_6276_:
{
lean_object* v___x_6280_; 
if (v_isShared_6278_ == 0)
{
v___x_6280_ = v___x_6277_;
goto v_reusejp_6279_;
}
else
{
lean_object* v_reuseFailAlloc_6281_; 
v_reuseFailAlloc_6281_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_6281_, 0, v_a_6275_);
v___x_6280_ = v_reuseFailAlloc_6281_;
goto v_reusejp_6279_;
}
v_reusejp_6279_:
{
return v___x_6280_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__10___redArg___lam__2___boxed(lean_object* v___x_6283_, lean_object* v_xs_6284_, lean_object* v_remaining_x27_6285_, lean_object* v_onAlt_6286_, lean_object* v_a_6287_, lean_object* v___x_6288_, lean_object* v___x_6289_, lean_object* v___f_6290_, lean_object* v_ys4_6291_, lean_object* v_altType_6292_, lean_object* v___y_6293_, lean_object* v___y_6294_, lean_object* v___y_6295_, lean_object* v___y_6296_, lean_object* v___y_6297_){
_start:
{
uint8_t v___x_35711__boxed_6298_; uint8_t v___x_35712__boxed_6299_; lean_object* v_res_6300_; 
v___x_35711__boxed_6298_ = lean_unbox(v___x_6288_);
v___x_35712__boxed_6299_ = lean_unbox(v___x_6289_);
v_res_6300_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__10___redArg___lam__2(v___x_6283_, v_xs_6284_, v_remaining_x27_6285_, v_onAlt_6286_, v_a_6287_, v___x_35711__boxed_6298_, v___x_35712__boxed_6299_, v___f_6290_, v_ys4_6291_, v_altType_6292_, v___y_6293_, v___y_6294_, v___y_6295_, v___y_6296_);
lean_dec(v___y_6296_);
lean_dec_ref(v___y_6295_);
lean_dec(v___y_6294_);
lean_dec_ref(v___y_6293_);
return v_res_6300_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__10___redArg___lam__4(lean_object* v___x_6301_, lean_object* v_remaining_x27_6302_, lean_object* v_onAlt_6303_, lean_object* v_a_6304_, uint8_t v___x_6305_, uint8_t v___x_6306_, lean_object* v___f_6307_, lean_object* v_extraEqualities_6308_, lean_object* v_xs_6309_, lean_object* v_altType_6310_, lean_object* v___y_6311_, lean_object* v___y_6312_, lean_object* v___y_6313_, lean_object* v___y_6314_){
_start:
{
lean_object* v___x_6316_; lean_object* v___x_6317_; lean_object* v___f_6318_; lean_object* v___x_6319_; lean_object* v___x_6320_; 
v___x_6316_ = lean_box(v___x_6305_);
v___x_6317_ = lean_box(v___x_6306_);
v___f_6318_ = lean_alloc_closure((void*)(l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__10___redArg___lam__2___boxed), 15, 8);
lean_closure_set(v___f_6318_, 0, v___x_6301_);
lean_closure_set(v___f_6318_, 1, v_xs_6309_);
lean_closure_set(v___f_6318_, 2, v_remaining_x27_6302_);
lean_closure_set(v___f_6318_, 3, v_onAlt_6303_);
lean_closure_set(v___f_6318_, 4, v_a_6304_);
lean_closure_set(v___f_6318_, 5, v___x_6316_);
lean_closure_set(v___f_6318_, 6, v___x_6317_);
lean_closure_set(v___f_6318_, 7, v___f_6307_);
v___x_6319_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_6319_, 0, v_extraEqualities_6308_);
v___x_6320_ = l_Lean_Meta_forallBoundedTelescope___at___00Lean_Meta_MatcherApp_refineThrough_spec__1___redArg(v_altType_6310_, v___x_6319_, v___f_6318_, v___x_6305_, v___x_6305_, v___y_6311_, v___y_6312_, v___y_6313_, v___y_6314_);
return v___x_6320_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__10___redArg___lam__4___boxed(lean_object* v___x_6321_, lean_object* v_remaining_x27_6322_, lean_object* v_onAlt_6323_, lean_object* v_a_6324_, lean_object* v___x_6325_, lean_object* v___x_6326_, lean_object* v___f_6327_, lean_object* v_extraEqualities_6328_, lean_object* v_xs_6329_, lean_object* v_altType_6330_, lean_object* v___y_6331_, lean_object* v___y_6332_, lean_object* v___y_6333_, lean_object* v___y_6334_, lean_object* v___y_6335_){
_start:
{
uint8_t v___x_35766__boxed_6336_; uint8_t v___x_35767__boxed_6337_; lean_object* v_res_6338_; 
v___x_35766__boxed_6336_ = lean_unbox(v___x_6325_);
v___x_35767__boxed_6337_ = lean_unbox(v___x_6326_);
v_res_6338_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__10___redArg___lam__4(v___x_6321_, v_remaining_x27_6322_, v_onAlt_6323_, v_a_6324_, v___x_35766__boxed_6336_, v___x_35767__boxed_6337_, v___f_6327_, v_extraEqualities_6328_, v_xs_6329_, v_altType_6330_, v___y_6331_, v___y_6332_, v___y_6333_, v___y_6334_);
lean_dec(v___y_6334_);
lean_dec_ref(v___y_6333_);
lean_dec(v___y_6332_);
lean_dec_ref(v___y_6331_);
return v_res_6338_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__10___redArg(lean_object* v_upperBound_6340_, lean_object* v_onAlt_6341_, lean_object* v_extraEqualities_6342_, lean_object* v_a_6343_, lean_object* v_b_6344_, lean_object* v___y_6345_, lean_object* v___y_6346_, lean_object* v___y_6347_, lean_object* v___y_6348_){
_start:
{
lean_object* v___y_6351_; uint8_t v___x_6374_; 
v___x_6374_ = lean_nat_dec_lt(v_a_6343_, v_upperBound_6340_);
if (v___x_6374_ == 0)
{
lean_object* v___x_6375_; 
lean_dec(v_a_6343_);
lean_dec(v_extraEqualities_6342_);
lean_dec_ref(v_onAlt_6341_);
v___x_6375_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_6375_, 0, v_b_6344_);
return v___x_6375_;
}
else
{
lean_object* v_snd_6376_; lean_object* v_snd_6377_; lean_object* v_snd_6378_; lean_object* v_fst_6379_; lean_object* v___x_6381_; uint8_t v_isShared_6382_; uint8_t v_isSharedCheck_6486_; 
v_snd_6376_ = lean_ctor_get(v_b_6344_, 1);
lean_inc(v_snd_6376_);
v_snd_6377_ = lean_ctor_get(v_snd_6376_, 1);
lean_inc(v_snd_6377_);
v_snd_6378_ = lean_ctor_get(v_snd_6377_, 1);
lean_inc(v_snd_6378_);
v_fst_6379_ = lean_ctor_get(v_b_6344_, 0);
v_isSharedCheck_6486_ = !lean_is_exclusive(v_b_6344_);
if (v_isSharedCheck_6486_ == 0)
{
lean_object* v_unused_6487_; 
v_unused_6487_ = lean_ctor_get(v_b_6344_, 1);
lean_dec(v_unused_6487_);
v___x_6381_ = v_b_6344_;
v_isShared_6382_ = v_isSharedCheck_6486_;
goto v_resetjp_6380_;
}
else
{
lean_inc(v_fst_6379_);
lean_dec(v_b_6344_);
v___x_6381_ = lean_box(0);
v_isShared_6382_ = v_isSharedCheck_6486_;
goto v_resetjp_6380_;
}
v_resetjp_6380_:
{
lean_object* v_fst_6383_; lean_object* v___x_6385_; uint8_t v_isShared_6386_; uint8_t v_isSharedCheck_6484_; 
v_fst_6383_ = lean_ctor_get(v_snd_6376_, 0);
v_isSharedCheck_6484_ = !lean_is_exclusive(v_snd_6376_);
if (v_isSharedCheck_6484_ == 0)
{
lean_object* v_unused_6485_; 
v_unused_6485_ = lean_ctor_get(v_snd_6376_, 1);
lean_dec(v_unused_6485_);
v___x_6385_ = v_snd_6376_;
v_isShared_6386_ = v_isSharedCheck_6484_;
goto v_resetjp_6384_;
}
else
{
lean_inc(v_fst_6383_);
lean_dec(v_snd_6376_);
v___x_6385_ = lean_box(0);
v_isShared_6386_ = v_isSharedCheck_6484_;
goto v_resetjp_6384_;
}
v_resetjp_6384_:
{
lean_object* v_fst_6387_; lean_object* v___x_6389_; uint8_t v_isShared_6390_; uint8_t v_isSharedCheck_6482_; 
v_fst_6387_ = lean_ctor_get(v_snd_6377_, 0);
v_isSharedCheck_6482_ = !lean_is_exclusive(v_snd_6377_);
if (v_isSharedCheck_6482_ == 0)
{
lean_object* v_unused_6483_; 
v_unused_6483_ = lean_ctor_get(v_snd_6377_, 1);
lean_dec(v_unused_6483_);
v___x_6389_ = v_snd_6377_;
v_isShared_6390_ = v_isSharedCheck_6482_;
goto v_resetjp_6388_;
}
else
{
lean_inc(v_fst_6387_);
lean_dec(v_snd_6377_);
v___x_6389_ = lean_box(0);
v_isShared_6390_ = v_isSharedCheck_6482_;
goto v_resetjp_6388_;
}
v_resetjp_6388_:
{
lean_object* v_array_6391_; lean_object* v_start_6392_; lean_object* v_stop_6393_; uint8_t v___x_6394_; 
v_array_6391_ = lean_ctor_get(v_snd_6378_, 0);
v_start_6392_ = lean_ctor_get(v_snd_6378_, 1);
v_stop_6393_ = lean_ctor_get(v_snd_6378_, 2);
v___x_6394_ = lean_nat_dec_lt(v_start_6392_, v_stop_6393_);
if (v___x_6394_ == 0)
{
lean_object* v___x_6396_; 
if (v_isShared_6390_ == 0)
{
v___x_6396_ = v___x_6389_;
goto v_reusejp_6395_;
}
else
{
lean_object* v_reuseFailAlloc_6405_; 
v_reuseFailAlloc_6405_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_6405_, 0, v_fst_6387_);
lean_ctor_set(v_reuseFailAlloc_6405_, 1, v_snd_6378_);
v___x_6396_ = v_reuseFailAlloc_6405_;
goto v_reusejp_6395_;
}
v_reusejp_6395_:
{
lean_object* v___x_6398_; 
if (v_isShared_6386_ == 0)
{
lean_ctor_set(v___x_6385_, 1, v___x_6396_);
v___x_6398_ = v___x_6385_;
goto v_reusejp_6397_;
}
else
{
lean_object* v_reuseFailAlloc_6404_; 
v_reuseFailAlloc_6404_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_6404_, 0, v_fst_6383_);
lean_ctor_set(v_reuseFailAlloc_6404_, 1, v___x_6396_);
v___x_6398_ = v_reuseFailAlloc_6404_;
goto v_reusejp_6397_;
}
v_reusejp_6397_:
{
lean_object* v___x_6400_; 
if (v_isShared_6382_ == 0)
{
lean_ctor_set(v___x_6381_, 1, v___x_6398_);
v___x_6400_ = v___x_6381_;
goto v_reusejp_6399_;
}
else
{
lean_object* v_reuseFailAlloc_6403_; 
v_reuseFailAlloc_6403_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_6403_, 0, v_fst_6379_);
lean_ctor_set(v_reuseFailAlloc_6403_, 1, v___x_6398_);
v___x_6400_ = v_reuseFailAlloc_6403_;
goto v_reusejp_6399_;
}
v_reusejp_6399_:
{
lean_object* v___x_6401_; lean_object* v___f_6402_; 
v___x_6401_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_6401_, 0, v___x_6400_);
v___f_6402_ = lean_alloc_closure((void*)(l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__10___redArg___lam__0___boxed), 6, 1);
lean_closure_set(v___f_6402_, 0, v___x_6401_);
v___y_6351_ = v___f_6402_;
goto v___jp_6350_;
}
}
}
}
else
{
lean_object* v___x_6407_; uint8_t v_isShared_6408_; uint8_t v_isSharedCheck_6478_; 
lean_inc(v_stop_6393_);
lean_inc(v_start_6392_);
lean_inc_ref(v_array_6391_);
v_isSharedCheck_6478_ = !lean_is_exclusive(v_snd_6378_);
if (v_isSharedCheck_6478_ == 0)
{
lean_object* v_unused_6479_; lean_object* v_unused_6480_; lean_object* v_unused_6481_; 
v_unused_6479_ = lean_ctor_get(v_snd_6378_, 2);
lean_dec(v_unused_6479_);
v_unused_6480_ = lean_ctor_get(v_snd_6378_, 1);
lean_dec(v_unused_6480_);
v_unused_6481_ = lean_ctor_get(v_snd_6378_, 0);
lean_dec(v_unused_6481_);
v___x_6407_ = v_snd_6378_;
v_isShared_6408_ = v_isSharedCheck_6478_;
goto v_resetjp_6406_;
}
else
{
lean_dec(v_snd_6378_);
v___x_6407_ = lean_box(0);
v_isShared_6408_ = v_isSharedCheck_6478_;
goto v_resetjp_6406_;
}
v_resetjp_6406_:
{
lean_object* v_array_6409_; lean_object* v_start_6410_; lean_object* v_stop_6411_; lean_object* v___x_6412_; lean_object* v___x_6413_; lean_object* v___x_6414_; lean_object* v___x_6416_; 
v_array_6409_ = lean_ctor_get(v_fst_6387_, 0);
v_start_6410_ = lean_ctor_get(v_fst_6387_, 1);
v_stop_6411_ = lean_ctor_get(v_fst_6387_, 2);
v___x_6412_ = lean_array_fget(v_array_6391_, v_start_6392_);
v___x_6413_ = lean_unsigned_to_nat(1u);
v___x_6414_ = lean_nat_add(v_start_6392_, v___x_6413_);
lean_dec(v_start_6392_);
if (v_isShared_6408_ == 0)
{
lean_ctor_set(v___x_6407_, 1, v___x_6414_);
v___x_6416_ = v___x_6407_;
goto v_reusejp_6415_;
}
else
{
lean_object* v_reuseFailAlloc_6477_; 
v_reuseFailAlloc_6477_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_6477_, 0, v_array_6391_);
lean_ctor_set(v_reuseFailAlloc_6477_, 1, v___x_6414_);
lean_ctor_set(v_reuseFailAlloc_6477_, 2, v_stop_6393_);
v___x_6416_ = v_reuseFailAlloc_6477_;
goto v_reusejp_6415_;
}
v_reusejp_6415_:
{
uint8_t v___x_6417_; 
v___x_6417_ = lean_nat_dec_lt(v_start_6410_, v_stop_6411_);
if (v___x_6417_ == 0)
{
lean_object* v___x_6419_; 
lean_dec(v___x_6412_);
if (v_isShared_6390_ == 0)
{
lean_ctor_set(v___x_6389_, 1, v___x_6416_);
v___x_6419_ = v___x_6389_;
goto v_reusejp_6418_;
}
else
{
lean_object* v_reuseFailAlloc_6428_; 
v_reuseFailAlloc_6428_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_6428_, 0, v_fst_6387_);
lean_ctor_set(v_reuseFailAlloc_6428_, 1, v___x_6416_);
v___x_6419_ = v_reuseFailAlloc_6428_;
goto v_reusejp_6418_;
}
v_reusejp_6418_:
{
lean_object* v___x_6421_; 
if (v_isShared_6386_ == 0)
{
lean_ctor_set(v___x_6385_, 1, v___x_6419_);
v___x_6421_ = v___x_6385_;
goto v_reusejp_6420_;
}
else
{
lean_object* v_reuseFailAlloc_6427_; 
v_reuseFailAlloc_6427_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_6427_, 0, v_fst_6383_);
lean_ctor_set(v_reuseFailAlloc_6427_, 1, v___x_6419_);
v___x_6421_ = v_reuseFailAlloc_6427_;
goto v_reusejp_6420_;
}
v_reusejp_6420_:
{
lean_object* v___x_6423_; 
if (v_isShared_6382_ == 0)
{
lean_ctor_set(v___x_6381_, 1, v___x_6421_);
v___x_6423_ = v___x_6381_;
goto v_reusejp_6422_;
}
else
{
lean_object* v_reuseFailAlloc_6426_; 
v_reuseFailAlloc_6426_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_6426_, 0, v_fst_6379_);
lean_ctor_set(v_reuseFailAlloc_6426_, 1, v___x_6421_);
v___x_6423_ = v_reuseFailAlloc_6426_;
goto v_reusejp_6422_;
}
v_reusejp_6422_:
{
lean_object* v___x_6424_; lean_object* v___f_6425_; 
v___x_6424_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_6424_, 0, v___x_6423_);
v___f_6425_ = lean_alloc_closure((void*)(l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__10___redArg___lam__0___boxed), 6, 1);
lean_closure_set(v___f_6425_, 0, v___x_6424_);
v___y_6351_ = v___f_6425_;
goto v___jp_6350_;
}
}
}
}
else
{
lean_object* v___x_6430_; uint8_t v_isShared_6431_; uint8_t v_isSharedCheck_6473_; 
lean_inc(v_stop_6411_);
lean_inc(v_start_6410_);
lean_inc_ref(v_array_6409_);
v_isSharedCheck_6473_ = !lean_is_exclusive(v_fst_6387_);
if (v_isSharedCheck_6473_ == 0)
{
lean_object* v_unused_6474_; lean_object* v_unused_6475_; lean_object* v_unused_6476_; 
v_unused_6474_ = lean_ctor_get(v_fst_6387_, 2);
lean_dec(v_unused_6474_);
v_unused_6475_ = lean_ctor_get(v_fst_6387_, 1);
lean_dec(v_unused_6475_);
v_unused_6476_ = lean_ctor_get(v_fst_6387_, 0);
lean_dec(v_unused_6476_);
v___x_6430_ = v_fst_6387_;
v_isShared_6431_ = v_isSharedCheck_6473_;
goto v_resetjp_6429_;
}
else
{
lean_dec(v_fst_6387_);
v___x_6430_ = lean_box(0);
v_isShared_6431_ = v_isSharedCheck_6473_;
goto v_resetjp_6429_;
}
v_resetjp_6429_:
{
lean_object* v_array_6432_; lean_object* v_start_6433_; lean_object* v_stop_6434_; lean_object* v___x_6435_; lean_object* v___x_6436_; lean_object* v___x_6438_; 
v_array_6432_ = lean_ctor_get(v_fst_6383_, 0);
v_start_6433_ = lean_ctor_get(v_fst_6383_, 1);
v_stop_6434_ = lean_ctor_get(v_fst_6383_, 2);
v___x_6435_ = lean_array_fget(v_array_6409_, v_start_6410_);
v___x_6436_ = lean_nat_add(v_start_6410_, v___x_6413_);
lean_dec(v_start_6410_);
if (v_isShared_6431_ == 0)
{
lean_ctor_set(v___x_6430_, 1, v___x_6436_);
v___x_6438_ = v___x_6430_;
goto v_reusejp_6437_;
}
else
{
lean_object* v_reuseFailAlloc_6472_; 
v_reuseFailAlloc_6472_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_6472_, 0, v_array_6409_);
lean_ctor_set(v_reuseFailAlloc_6472_, 1, v___x_6436_);
lean_ctor_set(v_reuseFailAlloc_6472_, 2, v_stop_6411_);
v___x_6438_ = v_reuseFailAlloc_6472_;
goto v_reusejp_6437_;
}
v_reusejp_6437_:
{
uint8_t v___x_6439_; 
v___x_6439_ = lean_nat_dec_lt(v_start_6433_, v_stop_6434_);
if (v___x_6439_ == 0)
{
lean_object* v___x_6441_; 
lean_dec(v___x_6435_);
lean_dec(v___x_6412_);
if (v_isShared_6390_ == 0)
{
lean_ctor_set(v___x_6389_, 1, v___x_6416_);
lean_ctor_set(v___x_6389_, 0, v___x_6438_);
v___x_6441_ = v___x_6389_;
goto v_reusejp_6440_;
}
else
{
lean_object* v_reuseFailAlloc_6450_; 
v_reuseFailAlloc_6450_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_6450_, 0, v___x_6438_);
lean_ctor_set(v_reuseFailAlloc_6450_, 1, v___x_6416_);
v___x_6441_ = v_reuseFailAlloc_6450_;
goto v_reusejp_6440_;
}
v_reusejp_6440_:
{
lean_object* v___x_6443_; 
if (v_isShared_6386_ == 0)
{
lean_ctor_set(v___x_6385_, 1, v___x_6441_);
v___x_6443_ = v___x_6385_;
goto v_reusejp_6442_;
}
else
{
lean_object* v_reuseFailAlloc_6449_; 
v_reuseFailAlloc_6449_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_6449_, 0, v_fst_6383_);
lean_ctor_set(v_reuseFailAlloc_6449_, 1, v___x_6441_);
v___x_6443_ = v_reuseFailAlloc_6449_;
goto v_reusejp_6442_;
}
v_reusejp_6442_:
{
lean_object* v___x_6445_; 
if (v_isShared_6382_ == 0)
{
lean_ctor_set(v___x_6381_, 1, v___x_6443_);
v___x_6445_ = v___x_6381_;
goto v_reusejp_6444_;
}
else
{
lean_object* v_reuseFailAlloc_6448_; 
v_reuseFailAlloc_6448_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_6448_, 0, v_fst_6379_);
lean_ctor_set(v_reuseFailAlloc_6448_, 1, v___x_6443_);
v___x_6445_ = v_reuseFailAlloc_6448_;
goto v_reusejp_6444_;
}
v_reusejp_6444_:
{
lean_object* v___x_6446_; lean_object* v___f_6447_; 
v___x_6446_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_6446_, 0, v___x_6445_);
v___f_6447_ = lean_alloc_closure((void*)(l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__10___redArg___lam__0___boxed), 6, 1);
lean_closure_set(v___f_6447_, 0, v___x_6446_);
v___y_6351_ = v___f_6447_;
goto v___jp_6350_;
}
}
}
}
else
{
lean_object* v___x_6452_; uint8_t v_isShared_6453_; uint8_t v_isSharedCheck_6468_; 
lean_inc(v_stop_6434_);
lean_inc(v_start_6433_);
lean_inc_ref(v_array_6432_);
lean_del_object(v___x_6389_);
lean_del_object(v___x_6385_);
lean_del_object(v___x_6381_);
v_isSharedCheck_6468_ = !lean_is_exclusive(v_fst_6383_);
if (v_isSharedCheck_6468_ == 0)
{
lean_object* v_unused_6469_; lean_object* v_unused_6470_; lean_object* v_unused_6471_; 
v_unused_6469_ = lean_ctor_get(v_fst_6383_, 2);
lean_dec(v_unused_6469_);
v_unused_6470_ = lean_ctor_get(v_fst_6383_, 1);
lean_dec(v_unused_6470_);
v_unused_6471_ = lean_ctor_get(v_fst_6383_, 0);
lean_dec(v_unused_6471_);
v___x_6452_ = v_fst_6383_;
v_isShared_6453_ = v_isSharedCheck_6468_;
goto v_resetjp_6451_;
}
else
{
lean_dec(v_fst_6383_);
v___x_6452_ = lean_box(0);
v_isShared_6453_ = v_isSharedCheck_6468_;
goto v_resetjp_6451_;
}
v_resetjp_6451_:
{
lean_object* v___f_6454_; uint8_t v___x_6455_; lean_object* v_remaining_x27_6456_; lean_object* v___x_6457_; lean_object* v___x_6458_; lean_object* v___x_6459_; lean_object* v___f_6460_; lean_object* v___x_6461_; lean_object* v___x_6463_; 
v___f_6454_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__10___redArg___closed__0));
v___x_6455_ = 0;
v_remaining_x27_6456_ = ((lean_object*)(l_Lean_Meta_MatcherApp_refineThrough___lam__0___closed__0));
v___x_6457_ = lean_array_fget_borrowed(v_array_6432_, v_start_6433_);
v___x_6458_ = lean_box(v___x_6455_);
v___x_6459_ = lean_box(v___x_6439_);
lean_inc(v_extraEqualities_6342_);
lean_inc(v_a_6343_);
lean_inc_ref(v_onAlt_6341_);
lean_inc(v___x_6457_);
v___f_6460_ = lean_alloc_closure((void*)(l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__10___redArg___lam__4___boxed), 15, 8);
lean_closure_set(v___f_6460_, 0, v___x_6457_);
lean_closure_set(v___f_6460_, 1, v_remaining_x27_6456_);
lean_closure_set(v___f_6460_, 2, v_onAlt_6341_);
lean_closure_set(v___f_6460_, 3, v_a_6343_);
lean_closure_set(v___f_6460_, 4, v___x_6458_);
lean_closure_set(v___f_6460_, 5, v___x_6459_);
lean_closure_set(v___f_6460_, 6, v___f_6454_);
lean_closure_set(v___f_6460_, 7, v_extraEqualities_6342_);
v___x_6461_ = lean_nat_add(v_start_6433_, v___x_6413_);
lean_dec(v_start_6433_);
if (v_isShared_6453_ == 0)
{
lean_ctor_set(v___x_6452_, 1, v___x_6461_);
v___x_6463_ = v___x_6452_;
goto v_reusejp_6462_;
}
else
{
lean_object* v_reuseFailAlloc_6467_; 
v_reuseFailAlloc_6467_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_6467_, 0, v_array_6432_);
lean_ctor_set(v_reuseFailAlloc_6467_, 1, v___x_6461_);
lean_ctor_set(v_reuseFailAlloc_6467_, 2, v_stop_6434_);
v___x_6463_ = v_reuseFailAlloc_6467_;
goto v_reusejp_6462_;
}
v_reusejp_6462_:
{
lean_object* v___x_6464_; lean_object* v___x_6465_; lean_object* v___f_6466_; 
v___x_6464_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_6464_, 0, v___x_6435_);
v___x_6465_ = lean_box(v___x_6455_);
v___f_6466_ = lean_alloc_closure((void*)(l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__10___redArg___lam__5___boxed), 13, 8);
lean_closure_set(v___f_6466_, 0, v___x_6412_);
lean_closure_set(v___f_6466_, 1, v___x_6464_);
lean_closure_set(v___f_6466_, 2, v___f_6460_);
lean_closure_set(v___f_6466_, 3, v___x_6465_);
lean_closure_set(v___f_6466_, 4, v_fst_6379_);
lean_closure_set(v___f_6466_, 5, v___x_6438_);
lean_closure_set(v___f_6466_, 6, v___x_6416_);
lean_closure_set(v___f_6466_, 7, v___x_6463_);
v___y_6351_ = v___f_6466_;
goto v___jp_6350_;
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
v___jp_6350_:
{
lean_object* v___x_6352_; 
lean_inc(v___y_6348_);
lean_inc_ref(v___y_6347_);
lean_inc(v___y_6346_);
lean_inc_ref(v___y_6345_);
v___x_6352_ = lean_apply_5(v___y_6351_, v___y_6345_, v___y_6346_, v___y_6347_, v___y_6348_, lean_box(0));
if (lean_obj_tag(v___x_6352_) == 0)
{
lean_object* v_a_6353_; lean_object* v___x_6355_; uint8_t v_isShared_6356_; uint8_t v_isSharedCheck_6365_; 
v_a_6353_ = lean_ctor_get(v___x_6352_, 0);
v_isSharedCheck_6365_ = !lean_is_exclusive(v___x_6352_);
if (v_isSharedCheck_6365_ == 0)
{
v___x_6355_ = v___x_6352_;
v_isShared_6356_ = v_isSharedCheck_6365_;
goto v_resetjp_6354_;
}
else
{
lean_inc(v_a_6353_);
lean_dec(v___x_6352_);
v___x_6355_ = lean_box(0);
v_isShared_6356_ = v_isSharedCheck_6365_;
goto v_resetjp_6354_;
}
v_resetjp_6354_:
{
if (lean_obj_tag(v_a_6353_) == 0)
{
lean_object* v_a_6357_; lean_object* v___x_6359_; 
lean_dec(v_a_6343_);
lean_dec(v_extraEqualities_6342_);
lean_dec_ref(v_onAlt_6341_);
v_a_6357_ = lean_ctor_get(v_a_6353_, 0);
lean_inc(v_a_6357_);
lean_dec_ref_known(v_a_6353_, 1);
if (v_isShared_6356_ == 0)
{
lean_ctor_set(v___x_6355_, 0, v_a_6357_);
v___x_6359_ = v___x_6355_;
goto v_reusejp_6358_;
}
else
{
lean_object* v_reuseFailAlloc_6360_; 
v_reuseFailAlloc_6360_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_6360_, 0, v_a_6357_);
v___x_6359_ = v_reuseFailAlloc_6360_;
goto v_reusejp_6358_;
}
v_reusejp_6358_:
{
return v___x_6359_;
}
}
else
{
lean_object* v_a_6361_; lean_object* v___x_6362_; lean_object* v___x_6363_; 
lean_del_object(v___x_6355_);
v_a_6361_ = lean_ctor_get(v_a_6353_, 0);
lean_inc(v_a_6361_);
lean_dec_ref_known(v_a_6353_, 1);
v___x_6362_ = lean_unsigned_to_nat(1u);
v___x_6363_ = lean_nat_add(v_a_6343_, v___x_6362_);
lean_dec(v_a_6343_);
v_a_6343_ = v___x_6363_;
v_b_6344_ = v_a_6361_;
goto _start;
}
}
}
else
{
lean_object* v_a_6366_; lean_object* v___x_6368_; uint8_t v_isShared_6369_; uint8_t v_isSharedCheck_6373_; 
lean_dec(v_a_6343_);
lean_dec(v_extraEqualities_6342_);
lean_dec_ref(v_onAlt_6341_);
v_a_6366_ = lean_ctor_get(v___x_6352_, 0);
v_isSharedCheck_6373_ = !lean_is_exclusive(v___x_6352_);
if (v_isSharedCheck_6373_ == 0)
{
v___x_6368_ = v___x_6352_;
v_isShared_6369_ = v_isSharedCheck_6373_;
goto v_resetjp_6367_;
}
else
{
lean_inc(v_a_6366_);
lean_dec(v___x_6352_);
v___x_6368_ = lean_box(0);
v_isShared_6369_ = v_isSharedCheck_6373_;
goto v_resetjp_6367_;
}
v_resetjp_6367_:
{
lean_object* v___x_6371_; 
if (v_isShared_6369_ == 0)
{
v___x_6371_ = v___x_6368_;
goto v_reusejp_6370_;
}
else
{
lean_object* v_reuseFailAlloc_6372_; 
v_reuseFailAlloc_6372_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_6372_, 0, v_a_6366_);
v___x_6371_ = v_reuseFailAlloc_6372_;
goto v_reusejp_6370_;
}
v_reusejp_6370_:
{
return v___x_6371_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__10___redArg___boxed(lean_object* v_upperBound_6488_, lean_object* v_onAlt_6489_, lean_object* v_extraEqualities_6490_, lean_object* v_a_6491_, lean_object* v_b_6492_, lean_object* v___y_6493_, lean_object* v___y_6494_, lean_object* v___y_6495_, lean_object* v___y_6496_, lean_object* v___y_6497_){
_start:
{
lean_object* v_res_6498_; 
v_res_6498_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__10___redArg(v_upperBound_6488_, v_onAlt_6489_, v_extraEqualities_6490_, v_a_6491_, v_b_6492_, v___y_6493_, v___y_6494_, v___y_6495_, v___y_6496_);
lean_dec(v___y_6496_);
lean_dec_ref(v___y_6495_);
lean_dec(v___y_6494_);
lean_dec_ref(v___y_6493_);
lean_dec(v_upperBound_6488_);
return v_res_6498_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__6(lean_object* v_onParams_6499_, size_t v_sz_6500_, size_t v_i_6501_, lean_object* v_bs_6502_, lean_object* v___y_6503_, lean_object* v___y_6504_, lean_object* v___y_6505_, lean_object* v___y_6506_){
_start:
{
uint8_t v___x_6508_; 
v___x_6508_ = lean_usize_dec_lt(v_i_6501_, v_sz_6500_);
if (v___x_6508_ == 0)
{
lean_object* v___x_6509_; 
lean_dec_ref(v_onParams_6499_);
v___x_6509_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_6509_, 0, v_bs_6502_);
return v___x_6509_;
}
else
{
lean_object* v_v_6510_; lean_object* v___x_6511_; lean_object* v_bs_x27_6512_; lean_object* v___x_6513_; 
v_v_6510_ = lean_array_uget(v_bs_6502_, v_i_6501_);
v___x_6511_ = lean_unsigned_to_nat(0u);
v_bs_x27_6512_ = lean_array_uset(v_bs_6502_, v_i_6501_, v___x_6511_);
lean_inc_ref(v_onParams_6499_);
lean_inc(v___y_6506_);
lean_inc_ref(v___y_6505_);
lean_inc(v___y_6504_);
lean_inc_ref(v___y_6503_);
v___x_6513_ = lean_apply_6(v_onParams_6499_, v_v_6510_, v___y_6503_, v___y_6504_, v___y_6505_, v___y_6506_, lean_box(0));
if (lean_obj_tag(v___x_6513_) == 0)
{
lean_object* v_a_6514_; size_t v___x_6515_; size_t v___x_6516_; lean_object* v___x_6517_; 
v_a_6514_ = lean_ctor_get(v___x_6513_, 0);
lean_inc(v_a_6514_);
lean_dec_ref_known(v___x_6513_, 1);
v___x_6515_ = ((size_t)1ULL);
v___x_6516_ = lean_usize_add(v_i_6501_, v___x_6515_);
v___x_6517_ = lean_array_uset(v_bs_x27_6512_, v_i_6501_, v_a_6514_);
v_i_6501_ = v___x_6516_;
v_bs_6502_ = v___x_6517_;
goto _start;
}
else
{
lean_object* v_a_6519_; lean_object* v___x_6521_; uint8_t v_isShared_6522_; uint8_t v_isSharedCheck_6526_; 
lean_dec_ref(v_bs_x27_6512_);
lean_dec_ref(v_onParams_6499_);
v_a_6519_ = lean_ctor_get(v___x_6513_, 0);
v_isSharedCheck_6526_ = !lean_is_exclusive(v___x_6513_);
if (v_isSharedCheck_6526_ == 0)
{
v___x_6521_ = v___x_6513_;
v_isShared_6522_ = v_isSharedCheck_6526_;
goto v_resetjp_6520_;
}
else
{
lean_inc(v_a_6519_);
lean_dec(v___x_6513_);
v___x_6521_ = lean_box(0);
v_isShared_6522_ = v_isSharedCheck_6526_;
goto v_resetjp_6520_;
}
v_resetjp_6520_:
{
lean_object* v___x_6524_; 
if (v_isShared_6522_ == 0)
{
v___x_6524_ = v___x_6521_;
goto v_reusejp_6523_;
}
else
{
lean_object* v_reuseFailAlloc_6525_; 
v_reuseFailAlloc_6525_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_6525_, 0, v_a_6519_);
v___x_6524_ = v_reuseFailAlloc_6525_;
goto v_reusejp_6523_;
}
v_reusejp_6523_:
{
return v___x_6524_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__6___boxed(lean_object* v_onParams_6527_, lean_object* v_sz_6528_, lean_object* v_i_6529_, lean_object* v_bs_6530_, lean_object* v___y_6531_, lean_object* v___y_6532_, lean_object* v___y_6533_, lean_object* v___y_6534_, lean_object* v___y_6535_){
_start:
{
size_t v_sz_boxed_6536_; size_t v_i_boxed_6537_; lean_object* v_res_6538_; 
v_sz_boxed_6536_ = lean_unbox_usize(v_sz_6528_);
lean_dec(v_sz_6528_);
v_i_boxed_6537_ = lean_unbox_usize(v_i_6529_);
lean_dec(v_i_6529_);
v_res_6538_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__6(v_onParams_6527_, v_sz_boxed_6536_, v_i_boxed_6537_, v_bs_6530_, v___y_6531_, v___y_6532_, v___y_6533_, v___y_6534_);
lean_dec(v___y_6534_);
lean_dec_ref(v___y_6533_);
lean_dec(v___y_6532_);
lean_dec_ref(v___y_6531_);
return v_res_6538_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_getMatcherInfo_x3f___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__15___redArg(lean_object* v_declName_6539_, lean_object* v___y_6540_){
_start:
{
lean_object* v___x_6542_; lean_object* v_env_6543_; lean_object* v___x_6544_; lean_object* v___x_6545_; 
v___x_6542_ = lean_st_ref_get(v___y_6540_);
v_env_6543_ = lean_ctor_get(v___x_6542_, 0);
lean_inc_ref(v_env_6543_);
lean_dec(v___x_6542_);
v___x_6544_ = l_Lean_Meta_Match_Extension_getMatcherInfo_x3f(v_env_6543_, v_declName_6539_);
v___x_6545_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_6545_, 0, v___x_6544_);
return v___x_6545_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_getMatcherInfo_x3f___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__15___redArg___boxed(lean_object* v_declName_6546_, lean_object* v___y_6547_, lean_object* v___y_6548_){
_start:
{
lean_object* v_res_6549_; 
v_res_6549_ = l_Lean_Meta_getMatcherInfo_x3f___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__15___redArg(v_declName_6546_, v___y_6547_);
lean_dec(v___y_6547_);
return v_res_6549_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4(lean_object* v_matcherApp_6552_, uint8_t v_useSplitter_6553_, uint8_t v_addEqualities_6554_, lean_object* v_onParams_6555_, lean_object* v_onMotive_6556_, lean_object* v_onAlt_6557_, lean_object* v_onRemaining_6558_, lean_object* v___y_6559_, lean_object* v___y_6560_, lean_object* v___y_6561_, lean_object* v___y_6562_){
_start:
{
lean_object* v___x_6564_; lean_object* v_env_6565_; lean_object* v_toMatcherInfo_6566_; lean_object* v_matcherName_6567_; lean_object* v_matcherLevels_6568_; lean_object* v_params_6569_; lean_object* v_motive_6570_; lean_object* v_discrs_6571_; lean_object* v_alts_6572_; lean_object* v_remaining_6573_; lean_object* v___y_6575_; lean_object* v___y_6576_; lean_object* v___y_6577_; lean_object* v___y_6578_; lean_object* v___y_6579_; lean_object* v___y_6580_; lean_object* v___y_6581_; lean_object* v___y_6582_; lean_object* v___y_6583_; lean_object* v___y_6584_; lean_object* v___y_6585_; lean_object* v___y_6586_; lean_object* v___y_6587_; uint8_t v_isCasesOn_6672_; lean_object* v___y_6674_; lean_object* v___y_6675_; size_t v___y_6676_; lean_object* v___y_6677_; lean_object* v___y_6678_; lean_object* v___y_6679_; lean_object* v___y_6680_; lean_object* v_matcherLevels_6681_; lean_object* v___y_6682_; lean_object* v___y_6683_; lean_object* v___y_6684_; lean_object* v___y_6685_; lean_object* v_numDiscrEqs_6879_; lean_object* v___y_6880_; lean_object* v___y_6881_; lean_object* v___y_6882_; lean_object* v___y_6883_; 
v___x_6564_ = lean_st_ref_get(v___y_6562_);
v_env_6565_ = lean_ctor_get(v___x_6564_, 0);
lean_inc_ref(v_env_6565_);
lean_dec(v___x_6564_);
v_toMatcherInfo_6566_ = lean_ctor_get(v_matcherApp_6552_, 0);
lean_inc_ref(v_toMatcherInfo_6566_);
v_matcherName_6567_ = lean_ctor_get(v_matcherApp_6552_, 1);
lean_inc_n(v_matcherName_6567_, 2);
v_matcherLevels_6568_ = lean_ctor_get(v_matcherApp_6552_, 2);
v_params_6569_ = lean_ctor_get(v_matcherApp_6552_, 3);
v_motive_6570_ = lean_ctor_get(v_matcherApp_6552_, 4);
v_discrs_6571_ = lean_ctor_get(v_matcherApp_6552_, 5);
v_alts_6572_ = lean_ctor_get(v_matcherApp_6552_, 6);
lean_inc_ref(v_alts_6572_);
v_remaining_6573_ = lean_ctor_get(v_matcherApp_6552_, 7);
lean_inc_ref(v_remaining_6573_);
v_isCasesOn_6672_ = l_Lean_isCasesOnRecursor(v_env_6565_, v_matcherName_6567_);
if (v_isCasesOn_6672_ == 0)
{
lean_object* v___x_6934_; lean_object* v_a_6935_; 
lean_inc(v_matcherName_6567_);
v___x_6934_ = l_Lean_Meta_getMatcherInfo_x3f___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__15___redArg(v_matcherName_6567_, v___y_6562_);
v_a_6935_ = lean_ctor_get(v___x_6934_, 0);
lean_inc(v_a_6935_);
lean_dec_ref(v___x_6934_);
if (lean_obj_tag(v_a_6935_) == 0)
{
lean_object* v___x_6936_; lean_object* v___x_6937_; lean_object* v___x_6938_; lean_object* v___x_6939_; lean_object* v___x_6940_; lean_object* v___x_6941_; lean_object* v_a_6942_; lean_object* v___x_6944_; uint8_t v_isShared_6945_; uint8_t v_isSharedCheck_6949_; 
lean_dec_ref(v_remaining_6573_);
lean_dec_ref(v_alts_6572_);
lean_dec_ref(v_toMatcherInfo_6566_);
lean_dec_ref(v_onRemaining_6558_);
lean_dec_ref(v_onAlt_6557_);
lean_dec_ref(v_onMotive_6556_);
lean_dec_ref(v_onParams_6555_);
lean_dec_ref(v_matcherApp_6552_);
v___x_6936_ = lean_obj_once(&l_Lean_Meta_MatcherApp_transform___redArg___lam__63___closed__1, &l_Lean_Meta_MatcherApp_transform___redArg___lam__63___closed__1_once, _init_l_Lean_Meta_MatcherApp_transform___redArg___lam__63___closed__1);
v___x_6937_ = l_Lean_MessageData_ofName(v_matcherName_6567_);
v___x_6938_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_6938_, 0, v___x_6936_);
lean_ctor_set(v___x_6938_, 1, v___x_6937_);
v___x_6939_ = lean_obj_once(&l_Lean_Meta_MatcherApp_transform___redArg___lam__63___closed__3, &l_Lean_Meta_MatcherApp_transform___redArg___lam__63___closed__3_once, _init_l_Lean_Meta_MatcherApp_transform___redArg___lam__63___closed__3);
v___x_6940_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_6940_, 0, v___x_6938_);
lean_ctor_set(v___x_6940_, 1, v___x_6939_);
v___x_6941_ = l_Lean_throwError___at___00__private_Lean_Meta_Match_MatcherApp_Transform_0__Lean_Meta_MatcherApp_updateAlts_spec__0___redArg(v___x_6940_, v___y_6559_, v___y_6560_, v___y_6561_, v___y_6562_);
v_a_6942_ = lean_ctor_get(v___x_6941_, 0);
v_isSharedCheck_6949_ = !lean_is_exclusive(v___x_6941_);
if (v_isSharedCheck_6949_ == 0)
{
v___x_6944_ = v___x_6941_;
v_isShared_6945_ = v_isSharedCheck_6949_;
goto v_resetjp_6943_;
}
else
{
lean_inc(v_a_6942_);
lean_dec(v___x_6941_);
v___x_6944_ = lean_box(0);
v_isShared_6945_ = v_isSharedCheck_6949_;
goto v_resetjp_6943_;
}
v_resetjp_6943_:
{
lean_object* v___x_6947_; 
if (v_isShared_6945_ == 0)
{
v___x_6947_ = v___x_6944_;
goto v_reusejp_6946_;
}
else
{
lean_object* v_reuseFailAlloc_6948_; 
v_reuseFailAlloc_6948_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_6948_, 0, v_a_6942_);
v___x_6947_ = v_reuseFailAlloc_6948_;
goto v_reusejp_6946_;
}
v_reusejp_6946_:
{
return v___x_6947_;
}
}
}
else
{
lean_object* v_val_6950_; lean_object* v___x_6951_; 
v_val_6950_ = lean_ctor_get(v_a_6935_, 0);
lean_inc(v_val_6950_);
lean_dec_ref_known(v_a_6935_, 1);
v___x_6951_ = l_Lean_Meta_Match_MatcherInfo_getNumDiscrEqs(v_val_6950_);
lean_dec(v_val_6950_);
v_numDiscrEqs_6879_ = v___x_6951_;
v___y_6880_ = v___y_6559_;
v___y_6881_ = v___y_6560_;
v___y_6882_ = v___y_6561_;
v___y_6883_ = v___y_6562_;
goto v___jp_6878_;
}
}
else
{
lean_object* v___x_6952_; 
v___x_6952_ = lean_unsigned_to_nat(0u);
v_numDiscrEqs_6879_ = v___x_6952_;
v___y_6880_ = v___y_6559_;
v___y_6881_ = v___y_6560_;
v___y_6882_ = v___y_6561_;
v___y_6883_ = v___y_6562_;
goto v___jp_6878_;
}
v___jp_6574_:
{
lean_object* v___x_6588_; lean_object* v___x_6589_; lean_object* v_aux_6590_; lean_object* v_aux_6591_; lean_object* v_aux_6592_; lean_object* v___x_6593_; lean_object* v___x_6594_; lean_object* v___x_6595_; lean_object* v___f_6596_; uint8_t v___x_6597_; lean_object* v___x_6598_; lean_object* v___x_6599_; lean_object* v___x_6600_; 
lean_inc_ref(v___y_6579_);
v___x_6588_ = lean_array_to_list(v___y_6579_);
lean_inc(v_matcherName_6567_);
v___x_6589_ = l_Lean_mkConst(v_matcherName_6567_, v___x_6588_);
v_aux_6590_ = l_Lean_mkAppN(v___x_6589_, v___y_6584_);
lean_inc_ref(v___y_6575_);
v_aux_6591_ = l_Lean_Expr_app___override(v_aux_6590_, v___y_6575_);
v_aux_6592_ = l_Lean_mkAppN(v_aux_6591_, v___y_6586_);
v___x_6593_ = lean_obj_once(&l_Lean_Meta_MatcherApp_transform___redArg___lam__55___closed__1, &l_Lean_Meta_MatcherApp_transform___redArg___lam__55___closed__1_once, _init_l_Lean_Meta_MatcherApp_transform___redArg___lam__55___closed__1);
lean_inc_ref_n(v_aux_6592_, 2);
v___x_6594_ = l_Lean_indentExpr(v_aux_6592_);
v___x_6595_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_6595_, 0, v___x_6593_);
lean_ctor_set(v___x_6595_, 1, v___x_6594_);
v___f_6596_ = lean_alloc_closure((void*)(l_Lean_Meta_MatcherApp_transform___redArg___lam__32), 2, 1);
lean_closure_set(v___f_6596_, 0, v___x_6595_);
v___x_6597_ = 0;
v___x_6598_ = lean_box(v___x_6597_);
v___x_6599_ = lean_alloc_closure((void*)(l_Lean_Meta_check___boxed), 7, 2);
lean_closure_set(v___x_6599_, 0, v_aux_6592_);
lean_closure_set(v___x_6599_, 1, v___x_6598_);
v___x_6600_ = l_Lean_Meta_mapErrorImp___redArg(v___x_6599_, v___f_6596_, v___y_6580_, v___y_6587_, v___y_6576_, v___y_6577_);
if (lean_obj_tag(v___x_6600_) == 0)
{
lean_object* v___x_6601_; lean_object* v___x_6602_; 
lean_dec_ref_known(v___x_6600_, 1);
v___x_6601_ = lean_array_get_size(v_alts_6572_);
v___x_6602_ = l_Lean_Meta_inferArgumentTypesN(v___x_6601_, v_aux_6592_, v___y_6580_, v___y_6587_, v___y_6576_, v___y_6577_);
if (lean_obj_tag(v___x_6602_) == 0)
{
lean_object* v_a_6603_; lean_object* v___x_6604_; lean_object* v___x_6605_; lean_object* v___x_6606_; lean_object* v___x_6607_; lean_object* v___x_6608_; lean_object* v___x_6609_; lean_object* v___x_6610_; lean_object* v___x_6611_; lean_object* v___x_6612_; lean_object* v___x_6613_; 
v_a_6603_ = lean_ctor_get(v___x_6602_, 0);
lean_inc(v_a_6603_);
lean_dec_ref_known(v___x_6602_, 1);
v___x_6604_ = l_Lean_Meta_MatcherApp_altNumParams(v_matcherApp_6552_);
v___x_6605_ = lean_array_get_size(v___x_6604_);
v___x_6606_ = lean_array_get_size(v_a_6603_);
lean_inc_n(v___y_6582_, 3);
v___x_6607_ = l_Array_toSubarray___redArg(v_alts_6572_, v___y_6582_, v___x_6601_);
v___x_6608_ = l_Array_toSubarray___redArg(v___x_6604_, v___y_6582_, v___x_6605_);
v___x_6609_ = l_Array_toSubarray___redArg(v_a_6603_, v___y_6582_, v___x_6606_);
v___x_6610_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_6610_, 0, v___x_6608_);
lean_ctor_set(v___x_6610_, 1, v___x_6609_);
v___x_6611_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_6611_, 0, v___x_6607_);
lean_ctor_set(v___x_6611_, 1, v___x_6610_);
lean_inc_ref(v___y_6583_);
v___x_6612_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_6612_, 0, v___y_6583_);
lean_ctor_set(v___x_6612_, 1, v___x_6611_);
v___x_6613_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__10___redArg(v___x_6601_, v_onAlt_6557_, v___y_6581_, v___y_6582_, v___x_6612_, v___y_6580_, v___y_6587_, v___y_6576_, v___y_6577_);
if (lean_obj_tag(v___x_6613_) == 0)
{
lean_object* v_a_6614_; lean_object* v_fst_6615_; lean_object* v___x_6616_; 
v_a_6614_ = lean_ctor_get(v___x_6613_, 0);
lean_inc(v_a_6614_);
lean_dec_ref_known(v___x_6613_, 1);
v_fst_6615_ = lean_ctor_get(v_a_6614_, 0);
lean_inc(v_fst_6615_);
lean_dec(v_a_6614_);
lean_inc(v___y_6577_);
lean_inc_ref(v___y_6576_);
lean_inc(v___y_6587_);
lean_inc_ref(v___y_6580_);
v___x_6616_ = lean_apply_6(v_onRemaining_6558_, v_remaining_6573_, v___y_6580_, v___y_6587_, v___y_6576_, v___y_6577_, lean_box(0));
if (lean_obj_tag(v___x_6616_) == 0)
{
lean_object* v_a_6617_; lean_object* v___x_6619_; uint8_t v_isShared_6620_; uint8_t v_isSharedCheck_6639_; 
v_a_6617_ = lean_ctor_get(v___x_6616_, 0);
v_isSharedCheck_6639_ = !lean_is_exclusive(v___x_6616_);
if (v_isSharedCheck_6639_ == 0)
{
v___x_6619_ = v___x_6616_;
v_isShared_6620_ = v_isSharedCheck_6639_;
goto v_resetjp_6618_;
}
else
{
lean_inc(v_a_6617_);
lean_dec(v___x_6616_);
v___x_6619_ = lean_box(0);
v_isShared_6620_ = v_isSharedCheck_6639_;
goto v_resetjp_6618_;
}
v_resetjp_6618_:
{
lean_object* v_numParams_6621_; lean_object* v_numDiscrs_6622_; lean_object* v_altInfos_6623_; lean_object* v_uElimPos_x3f_6624_; lean_object* v_overlaps_6625_; lean_object* v___x_6627_; uint8_t v_isShared_6628_; uint8_t v_isSharedCheck_6637_; 
v_numParams_6621_ = lean_ctor_get(v_toMatcherInfo_6566_, 0);
v_numDiscrs_6622_ = lean_ctor_get(v_toMatcherInfo_6566_, 1);
v_altInfos_6623_ = lean_ctor_get(v_toMatcherInfo_6566_, 2);
v_uElimPos_x3f_6624_ = lean_ctor_get(v_toMatcherInfo_6566_, 3);
v_overlaps_6625_ = lean_ctor_get(v_toMatcherInfo_6566_, 5);
v_isSharedCheck_6637_ = !lean_is_exclusive(v_toMatcherInfo_6566_);
if (v_isSharedCheck_6637_ == 0)
{
lean_object* v_unused_6638_; 
v_unused_6638_ = lean_ctor_get(v_toMatcherInfo_6566_, 4);
lean_dec(v_unused_6638_);
v___x_6627_ = v_toMatcherInfo_6566_;
v_isShared_6628_ = v_isSharedCheck_6637_;
goto v_resetjp_6626_;
}
else
{
lean_inc(v_overlaps_6625_);
lean_inc(v_uElimPos_x3f_6624_);
lean_inc(v_altInfos_6623_);
lean_inc(v_numDiscrs_6622_);
lean_inc(v_numParams_6621_);
lean_dec(v_toMatcherInfo_6566_);
v___x_6627_ = lean_box(0);
v_isShared_6628_ = v_isSharedCheck_6637_;
goto v_resetjp_6626_;
}
v_resetjp_6626_:
{
lean_object* v_remaining_x27_6629_; lean_object* v___x_6631_; 
v_remaining_x27_6629_ = l_Array_append___redArg(v___y_6585_, v_a_6617_);
lean_dec(v_a_6617_);
if (v_isShared_6628_ == 0)
{
lean_ctor_set(v___x_6627_, 4, v___y_6578_);
v___x_6631_ = v___x_6627_;
goto v_reusejp_6630_;
}
else
{
lean_object* v_reuseFailAlloc_6636_; 
v_reuseFailAlloc_6636_ = lean_alloc_ctor(0, 6, 0);
lean_ctor_set(v_reuseFailAlloc_6636_, 0, v_numParams_6621_);
lean_ctor_set(v_reuseFailAlloc_6636_, 1, v_numDiscrs_6622_);
lean_ctor_set(v_reuseFailAlloc_6636_, 2, v_altInfos_6623_);
lean_ctor_set(v_reuseFailAlloc_6636_, 3, v_uElimPos_x3f_6624_);
lean_ctor_set(v_reuseFailAlloc_6636_, 4, v___y_6578_);
lean_ctor_set(v_reuseFailAlloc_6636_, 5, v_overlaps_6625_);
v___x_6631_ = v_reuseFailAlloc_6636_;
goto v_reusejp_6630_;
}
v_reusejp_6630_:
{
lean_object* v___x_6632_; lean_object* v___x_6634_; 
v___x_6632_ = lean_alloc_ctor(0, 8, 0);
lean_ctor_set(v___x_6632_, 0, v___x_6631_);
lean_ctor_set(v___x_6632_, 1, v_matcherName_6567_);
lean_ctor_set(v___x_6632_, 2, v___y_6579_);
lean_ctor_set(v___x_6632_, 3, v___y_6584_);
lean_ctor_set(v___x_6632_, 4, v___y_6575_);
lean_ctor_set(v___x_6632_, 5, v___y_6586_);
lean_ctor_set(v___x_6632_, 6, v_fst_6615_);
lean_ctor_set(v___x_6632_, 7, v_remaining_x27_6629_);
if (v_isShared_6620_ == 0)
{
lean_ctor_set(v___x_6619_, 0, v___x_6632_);
v___x_6634_ = v___x_6619_;
goto v_reusejp_6633_;
}
else
{
lean_object* v_reuseFailAlloc_6635_; 
v_reuseFailAlloc_6635_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_6635_, 0, v___x_6632_);
v___x_6634_ = v_reuseFailAlloc_6635_;
goto v_reusejp_6633_;
}
v_reusejp_6633_:
{
return v___x_6634_;
}
}
}
}
}
else
{
lean_object* v_a_6640_; lean_object* v___x_6642_; uint8_t v_isShared_6643_; uint8_t v_isSharedCheck_6647_; 
lean_dec(v_fst_6615_);
lean_dec_ref(v___y_6586_);
lean_dec(v___y_6585_);
lean_dec_ref(v___y_6584_);
lean_dec_ref(v___y_6579_);
lean_dec_ref(v___y_6578_);
lean_dec_ref(v___y_6575_);
lean_dec(v_matcherName_6567_);
lean_dec_ref(v_toMatcherInfo_6566_);
v_a_6640_ = lean_ctor_get(v___x_6616_, 0);
v_isSharedCheck_6647_ = !lean_is_exclusive(v___x_6616_);
if (v_isSharedCheck_6647_ == 0)
{
v___x_6642_ = v___x_6616_;
v_isShared_6643_ = v_isSharedCheck_6647_;
goto v_resetjp_6641_;
}
else
{
lean_inc(v_a_6640_);
lean_dec(v___x_6616_);
v___x_6642_ = lean_box(0);
v_isShared_6643_ = v_isSharedCheck_6647_;
goto v_resetjp_6641_;
}
v_resetjp_6641_:
{
lean_object* v___x_6645_; 
if (v_isShared_6643_ == 0)
{
v___x_6645_ = v___x_6642_;
goto v_reusejp_6644_;
}
else
{
lean_object* v_reuseFailAlloc_6646_; 
v_reuseFailAlloc_6646_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_6646_, 0, v_a_6640_);
v___x_6645_ = v_reuseFailAlloc_6646_;
goto v_reusejp_6644_;
}
v_reusejp_6644_:
{
return v___x_6645_;
}
}
}
}
else
{
lean_object* v_a_6648_; lean_object* v___x_6650_; uint8_t v_isShared_6651_; uint8_t v_isSharedCheck_6655_; 
lean_dec_ref(v___y_6586_);
lean_dec(v___y_6585_);
lean_dec_ref(v___y_6584_);
lean_dec_ref(v___y_6579_);
lean_dec_ref(v___y_6578_);
lean_dec_ref(v___y_6575_);
lean_dec_ref(v_remaining_6573_);
lean_dec(v_matcherName_6567_);
lean_dec_ref(v_toMatcherInfo_6566_);
lean_dec_ref(v_onRemaining_6558_);
v_a_6648_ = lean_ctor_get(v___x_6613_, 0);
v_isSharedCheck_6655_ = !lean_is_exclusive(v___x_6613_);
if (v_isSharedCheck_6655_ == 0)
{
v___x_6650_ = v___x_6613_;
v_isShared_6651_ = v_isSharedCheck_6655_;
goto v_resetjp_6649_;
}
else
{
lean_inc(v_a_6648_);
lean_dec(v___x_6613_);
v___x_6650_ = lean_box(0);
v_isShared_6651_ = v_isSharedCheck_6655_;
goto v_resetjp_6649_;
}
v_resetjp_6649_:
{
lean_object* v___x_6653_; 
if (v_isShared_6651_ == 0)
{
v___x_6653_ = v___x_6650_;
goto v_reusejp_6652_;
}
else
{
lean_object* v_reuseFailAlloc_6654_; 
v_reuseFailAlloc_6654_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_6654_, 0, v_a_6648_);
v___x_6653_ = v_reuseFailAlloc_6654_;
goto v_reusejp_6652_;
}
v_reusejp_6652_:
{
return v___x_6653_;
}
}
}
}
else
{
lean_object* v_a_6656_; lean_object* v___x_6658_; uint8_t v_isShared_6659_; uint8_t v_isSharedCheck_6663_; 
lean_dec_ref(v___y_6586_);
lean_dec(v___y_6585_);
lean_dec_ref(v___y_6584_);
lean_dec(v___y_6582_);
lean_dec(v___y_6581_);
lean_dec_ref(v___y_6579_);
lean_dec_ref(v___y_6578_);
lean_dec_ref(v___y_6575_);
lean_dec_ref(v_remaining_6573_);
lean_dec_ref(v_alts_6572_);
lean_dec(v_matcherName_6567_);
lean_dec_ref(v_toMatcherInfo_6566_);
lean_dec_ref(v_onRemaining_6558_);
lean_dec_ref(v_onAlt_6557_);
lean_dec_ref(v_matcherApp_6552_);
v_a_6656_ = lean_ctor_get(v___x_6602_, 0);
v_isSharedCheck_6663_ = !lean_is_exclusive(v___x_6602_);
if (v_isSharedCheck_6663_ == 0)
{
v___x_6658_ = v___x_6602_;
v_isShared_6659_ = v_isSharedCheck_6663_;
goto v_resetjp_6657_;
}
else
{
lean_inc(v_a_6656_);
lean_dec(v___x_6602_);
v___x_6658_ = lean_box(0);
v_isShared_6659_ = v_isSharedCheck_6663_;
goto v_resetjp_6657_;
}
v_resetjp_6657_:
{
lean_object* v___x_6661_; 
if (v_isShared_6659_ == 0)
{
v___x_6661_ = v___x_6658_;
goto v_reusejp_6660_;
}
else
{
lean_object* v_reuseFailAlloc_6662_; 
v_reuseFailAlloc_6662_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_6662_, 0, v_a_6656_);
v___x_6661_ = v_reuseFailAlloc_6662_;
goto v_reusejp_6660_;
}
v_reusejp_6660_:
{
return v___x_6661_;
}
}
}
}
else
{
lean_object* v_a_6664_; lean_object* v___x_6666_; uint8_t v_isShared_6667_; uint8_t v_isSharedCheck_6671_; 
lean_dec_ref(v_aux_6592_);
lean_dec_ref(v___y_6586_);
lean_dec(v___y_6585_);
lean_dec_ref(v___y_6584_);
lean_dec(v___y_6582_);
lean_dec(v___y_6581_);
lean_dec_ref(v___y_6579_);
lean_dec_ref(v___y_6578_);
lean_dec_ref(v___y_6575_);
lean_dec_ref(v_remaining_6573_);
lean_dec_ref(v_alts_6572_);
lean_dec(v_matcherName_6567_);
lean_dec_ref(v_toMatcherInfo_6566_);
lean_dec_ref(v_onRemaining_6558_);
lean_dec_ref(v_onAlt_6557_);
lean_dec_ref(v_matcherApp_6552_);
v_a_6664_ = lean_ctor_get(v___x_6600_, 0);
v_isSharedCheck_6671_ = !lean_is_exclusive(v___x_6600_);
if (v_isSharedCheck_6671_ == 0)
{
v___x_6666_ = v___x_6600_;
v_isShared_6667_ = v_isSharedCheck_6671_;
goto v_resetjp_6665_;
}
else
{
lean_inc(v_a_6664_);
lean_dec(v___x_6600_);
v___x_6666_ = lean_box(0);
v_isShared_6667_ = v_isSharedCheck_6671_;
goto v_resetjp_6665_;
}
v_resetjp_6665_:
{
lean_object* v___x_6669_; 
if (v_isShared_6667_ == 0)
{
v___x_6669_ = v___x_6666_;
goto v_reusejp_6668_;
}
else
{
lean_object* v_reuseFailAlloc_6670_; 
v_reuseFailAlloc_6670_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_6670_, 0, v_a_6664_);
v___x_6669_ = v_reuseFailAlloc_6670_;
goto v_reusejp_6668_;
}
v_reusejp_6668_:
{
return v___x_6669_;
}
}
}
}
v___jp_6673_:
{
lean_object* v___x_6686_; lean_object* v_remaining_x27_6687_; lean_object* v___x_6688_; lean_object* v___x_6689_; lean_object* v___x_6690_; lean_object* v___x_6691_; lean_object* v___x_6692_; lean_object* v___x_6693_; size_t v_sz_6694_; lean_object* v___x_6695_; 
v___x_6686_ = lean_unsigned_to_nat(0u);
v_remaining_x27_6687_ = ((lean_object*)(l_Lean_Meta_MatcherApp_refineThrough___lam__0___closed__0));
v___x_6688_ = l_Array_reverse___redArg(v___y_6677_);
v___x_6689_ = lean_array_get_size(v___x_6688_);
v___x_6690_ = l_Array_toSubarray___redArg(v___x_6688_, v___x_6686_, v___x_6689_);
lean_inc_ref(v___y_6680_);
v___x_6691_ = l_Array_reverse___redArg(v___y_6680_);
v___x_6692_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_6692_, 0, v___x_6686_);
lean_ctor_set(v___x_6692_, 1, v___x_6690_);
v___x_6693_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_6693_, 0, v_remaining_x27_6687_);
lean_ctor_set(v___x_6693_, 1, v___x_6692_);
v_sz_6694_ = lean_array_size(v___x_6691_);
v___x_6695_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__8(v___x_6691_, v_sz_6694_, v___y_6676_, v___x_6693_, v___y_6682_, v___y_6683_, v___y_6684_, v___y_6685_);
lean_dec_ref(v___x_6691_);
if (lean_obj_tag(v___x_6695_) == 0)
{
lean_object* v_a_6696_; lean_object* v_snd_6697_; 
v_a_6696_ = lean_ctor_get(v___x_6695_, 0);
lean_inc(v_a_6696_);
lean_dec_ref_known(v___x_6695_, 1);
v_snd_6697_ = lean_ctor_get(v_a_6696_, 1);
lean_inc(v_snd_6697_);
if (v_useSplitter_6553_ == 0)
{
lean_object* v_fst_6698_; lean_object* v_fst_6699_; 
lean_dec(v___y_6675_);
v_fst_6698_ = lean_ctor_get(v_a_6696_, 0);
lean_inc(v_fst_6698_);
lean_dec(v_a_6696_);
v_fst_6699_ = lean_ctor_get(v_snd_6697_, 0);
lean_inc(v_fst_6699_);
lean_dec(v_snd_6697_);
v___y_6575_ = v___y_6674_;
v___y_6576_ = v___y_6684_;
v___y_6577_ = v___y_6685_;
v___y_6578_ = v___y_6679_;
v___y_6579_ = v_matcherLevels_6681_;
v___y_6580_ = v___y_6682_;
v___y_6581_ = v_fst_6699_;
v___y_6582_ = v___x_6686_;
v___y_6583_ = v_remaining_x27_6687_;
v___y_6584_ = v___y_6678_;
v___y_6585_ = v_fst_6698_;
v___y_6586_ = v___y_6680_;
v___y_6587_ = v___y_6683_;
goto v___jp_6574_;
}
else
{
if (v_isCasesOn_6672_ == 0)
{
lean_object* v___x_6701_; uint8_t v_isShared_6702_; uint8_t v_isSharedCheck_6859_; 
v_isSharedCheck_6859_ = !lean_is_exclusive(v_matcherApp_6552_);
if (v_isSharedCheck_6859_ == 0)
{
lean_object* v_unused_6860_; lean_object* v_unused_6861_; lean_object* v_unused_6862_; lean_object* v_unused_6863_; lean_object* v_unused_6864_; lean_object* v_unused_6865_; lean_object* v_unused_6866_; lean_object* v_unused_6867_; 
v_unused_6860_ = lean_ctor_get(v_matcherApp_6552_, 7);
lean_dec(v_unused_6860_);
v_unused_6861_ = lean_ctor_get(v_matcherApp_6552_, 6);
lean_dec(v_unused_6861_);
v_unused_6862_ = lean_ctor_get(v_matcherApp_6552_, 5);
lean_dec(v_unused_6862_);
v_unused_6863_ = lean_ctor_get(v_matcherApp_6552_, 4);
lean_dec(v_unused_6863_);
v_unused_6864_ = lean_ctor_get(v_matcherApp_6552_, 3);
lean_dec(v_unused_6864_);
v_unused_6865_ = lean_ctor_get(v_matcherApp_6552_, 2);
lean_dec(v_unused_6865_);
v_unused_6866_ = lean_ctor_get(v_matcherApp_6552_, 1);
lean_dec(v_unused_6866_);
v_unused_6867_ = lean_ctor_get(v_matcherApp_6552_, 0);
lean_dec(v_unused_6867_);
v___x_6701_ = v_matcherApp_6552_;
v_isShared_6702_ = v_isSharedCheck_6859_;
goto v_resetjp_6700_;
}
else
{
lean_dec(v_matcherApp_6552_);
v___x_6701_ = lean_box(0);
v_isShared_6702_ = v_isSharedCheck_6859_;
goto v_resetjp_6700_;
}
v_resetjp_6700_:
{
lean_object* v_fst_6703_; lean_object* v___x_6705_; uint8_t v_isShared_6706_; uint8_t v_isSharedCheck_6857_; 
v_fst_6703_ = lean_ctor_get(v_a_6696_, 0);
v_isSharedCheck_6857_ = !lean_is_exclusive(v_a_6696_);
if (v_isSharedCheck_6857_ == 0)
{
lean_object* v_unused_6858_; 
v_unused_6858_ = lean_ctor_get(v_a_6696_, 1);
lean_dec(v_unused_6858_);
v___x_6705_ = v_a_6696_;
v_isShared_6706_ = v_isSharedCheck_6857_;
goto v_resetjp_6704_;
}
else
{
lean_inc(v_fst_6703_);
lean_dec(v_a_6696_);
v___x_6705_ = lean_box(0);
v_isShared_6706_ = v_isSharedCheck_6857_;
goto v_resetjp_6704_;
}
v_resetjp_6704_:
{
lean_object* v_fst_6707_; lean_object* v___x_6709_; uint8_t v_isShared_6710_; uint8_t v_isSharedCheck_6855_; 
v_fst_6707_ = lean_ctor_get(v_snd_6697_, 0);
v_isSharedCheck_6855_ = !lean_is_exclusive(v_snd_6697_);
if (v_isSharedCheck_6855_ == 0)
{
lean_object* v_unused_6856_; 
v_unused_6856_ = lean_ctor_get(v_snd_6697_, 1);
lean_dec(v_unused_6856_);
v___x_6709_ = v_snd_6697_;
v_isShared_6710_ = v_isSharedCheck_6855_;
goto v_resetjp_6708_;
}
else
{
lean_inc(v_fst_6707_);
lean_dec(v_snd_6697_);
v___x_6709_ = lean_box(0);
v_isShared_6710_ = v_isSharedCheck_6855_;
goto v_resetjp_6708_;
}
v_resetjp_6708_:
{
lean_object* v___x_6711_; lean_object* v___x_6712_; lean_object* v_aux1_6713_; lean_object* v_aux1_6714_; lean_object* v_aux1_6715_; lean_object* v___x_6716_; lean_object* v___x_6717_; lean_object* v___x_6718_; lean_object* v___x_6719_; lean_object* v___x_6720_; lean_object* v___f_6721_; uint8_t v___x_6722_; lean_object* v___x_6723_; lean_object* v___x_6724_; lean_object* v___x_6725_; 
lean_inc_ref(v_matcherLevels_6681_);
v___x_6711_ = lean_array_to_list(v_matcherLevels_6681_);
lean_inc(v___x_6711_);
lean_inc(v_matcherName_6567_);
v___x_6712_ = l_Lean_mkConst(v_matcherName_6567_, v___x_6711_);
v_aux1_6713_ = l_Lean_mkAppN(v___x_6712_, v___y_6678_);
lean_inc_ref(v___y_6674_);
v_aux1_6714_ = l_Lean_Expr_app___override(v_aux1_6713_, v___y_6674_);
v_aux1_6715_ = l_Lean_mkAppN(v_aux1_6714_, v___y_6680_);
v___x_6716_ = lean_obj_once(&l_Lean_Meta_MatcherApp_transform___redArg___lam__55___closed__3, &l_Lean_Meta_MatcherApp_transform___redArg___lam__55___closed__3_once, _init_l_Lean_Meta_MatcherApp_transform___redArg___lam__55___closed__3);
lean_inc_ref_n(v_aux1_6715_, 2);
v___x_6717_ = l_Lean_indentExpr(v_aux1_6715_);
v___x_6718_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_6718_, 0, v___x_6716_);
lean_ctor_set(v___x_6718_, 1, v___x_6717_);
v___x_6719_ = lean_obj_once(&l_Lean_Meta_MatcherApp_transform___redArg___lam__55___closed__5, &l_Lean_Meta_MatcherApp_transform___redArg___lam__55___closed__5_once, _init_l_Lean_Meta_MatcherApp_transform___redArg___lam__55___closed__5);
v___x_6720_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_6720_, 0, v___x_6718_);
lean_ctor_set(v___x_6720_, 1, v___x_6719_);
v___f_6721_ = lean_alloc_closure((void*)(l_Lean_Meta_MatcherApp_transform___redArg___lam__32), 2, 1);
lean_closure_set(v___f_6721_, 0, v___x_6720_);
v___x_6722_ = 0;
v___x_6723_ = lean_box(v___x_6722_);
v___x_6724_ = lean_alloc_closure((void*)(l_Lean_Meta_check___boxed), 7, 2);
lean_closure_set(v___x_6724_, 0, v_aux1_6715_);
lean_closure_set(v___x_6724_, 1, v___x_6723_);
v___x_6725_ = l_Lean_Meta_mapErrorImp___redArg(v___x_6724_, v___f_6721_, v___y_6682_, v___y_6683_, v___y_6684_, v___y_6685_);
if (lean_obj_tag(v___x_6725_) == 0)
{
lean_object* v___x_6726_; lean_object* v___x_6727_; 
lean_dec_ref_known(v___x_6725_, 1);
v___x_6726_ = lean_array_get_size(v_alts_6572_);
v___x_6727_ = l_Lean_Meta_inferArgumentTypesN(v___x_6726_, v_aux1_6715_, v___y_6682_, v___y_6683_, v___y_6684_, v___y_6685_);
if (lean_obj_tag(v___x_6727_) == 0)
{
lean_object* v_a_6728_; lean_object* v___x_6729_; 
v_a_6728_ = lean_ctor_get(v___x_6727_, 0);
lean_inc(v_a_6728_);
lean_dec_ref_known(v___x_6727_, 1);
lean_inc(v___y_6685_);
lean_inc_ref(v___y_6684_);
lean_inc(v___y_6683_);
lean_inc_ref(v___y_6682_);
v___x_6729_ = lean_get_match_equations_for(v_matcherName_6567_, v___y_6682_, v___y_6683_, v___y_6684_, v___y_6685_);
if (lean_obj_tag(v___x_6729_) == 0)
{
lean_object* v_a_6730_; lean_object* v_splitterName_6731_; lean_object* v_splitterMatchInfo_6732_; lean_object* v___x_6733_; lean_object* v_aux2_6734_; lean_object* v_aux2_6735_; lean_object* v_aux2_6736_; lean_object* v___x_6737_; lean_object* v___x_6738_; lean_object* v___x_6739_; lean_object* v___x_6740_; lean_object* v___f_6741_; lean_object* v___x_6742_; lean_object* v___x_6743_; lean_object* v___x_6744_; 
v_a_6730_ = lean_ctor_get(v___x_6729_, 0);
lean_inc(v_a_6730_);
lean_dec_ref_known(v___x_6729_, 1);
v_splitterName_6731_ = lean_ctor_get(v_a_6730_, 1);
lean_inc_n(v_splitterName_6731_, 2);
v_splitterMatchInfo_6732_ = lean_ctor_get(v_a_6730_, 2);
lean_inc_ref(v_splitterMatchInfo_6732_);
lean_dec(v_a_6730_);
v___x_6733_ = l_Lean_mkConst(v_splitterName_6731_, v___x_6711_);
v_aux2_6734_ = l_Lean_mkAppN(v___x_6733_, v___y_6678_);
lean_inc_ref(v___y_6674_);
v_aux2_6735_ = l_Lean_Expr_app___override(v_aux2_6734_, v___y_6674_);
v_aux2_6736_ = l_Lean_mkAppN(v_aux2_6735_, v___y_6680_);
v___x_6737_ = lean_obj_once(&l_Lean_Meta_MatcherApp_transform___redArg___lam__53___closed__1, &l_Lean_Meta_MatcherApp_transform___redArg___lam__53___closed__1_once, _init_l_Lean_Meta_MatcherApp_transform___redArg___lam__53___closed__1);
lean_inc_ref_n(v_aux2_6736_, 2);
v___x_6738_ = l_Lean_indentExpr(v_aux2_6736_);
v___x_6739_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_6739_, 0, v___x_6737_);
lean_ctor_set(v___x_6739_, 1, v___x_6738_);
v___x_6740_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_6740_, 0, v___x_6739_);
lean_ctor_set(v___x_6740_, 1, v___x_6719_);
v___f_6741_ = lean_alloc_closure((void*)(l_Lean_Meta_MatcherApp_transform___redArg___lam__32), 2, 1);
lean_closure_set(v___f_6741_, 0, v___x_6740_);
v___x_6742_ = lean_box(v___x_6722_);
v___x_6743_ = lean_alloc_closure((void*)(l_Lean_Meta_check___boxed), 7, 2);
lean_closure_set(v___x_6743_, 0, v_aux2_6736_);
lean_closure_set(v___x_6743_, 1, v___x_6742_);
v___x_6744_ = l_Lean_Meta_mapErrorImp___redArg(v___x_6743_, v___f_6741_, v___y_6682_, v___y_6683_, v___y_6684_, v___y_6685_);
if (lean_obj_tag(v___x_6744_) == 0)
{
lean_object* v___x_6745_; 
lean_dec_ref_known(v___x_6744_, 1);
v___x_6745_ = l_Lean_Meta_inferArgumentTypesN(v___x_6726_, v_aux2_6736_, v___y_6682_, v___y_6683_, v___y_6684_, v___y_6685_);
if (lean_obj_tag(v___x_6745_) == 0)
{
lean_object* v_a_6746_; lean_object* v_numParams_6747_; lean_object* v_numDiscrs_6748_; lean_object* v_altInfos_6749_; lean_object* v_uElimPos_x3f_6750_; lean_object* v_overlaps_6751_; lean_object* v_altInfos_6752_; lean_object* v___x_6754_; uint8_t v_isShared_6755_; uint8_t v_isSharedCheck_6809_; 
v_a_6746_ = lean_ctor_get(v___x_6745_, 0);
lean_inc(v_a_6746_);
lean_dec_ref_known(v___x_6745_, 1);
v_numParams_6747_ = lean_ctor_get(v_toMatcherInfo_6566_, 0);
lean_inc(v_numParams_6747_);
v_numDiscrs_6748_ = lean_ctor_get(v_toMatcherInfo_6566_, 1);
lean_inc(v_numDiscrs_6748_);
v_altInfos_6749_ = lean_ctor_get(v_toMatcherInfo_6566_, 2);
lean_inc_ref(v_altInfos_6749_);
v_uElimPos_x3f_6750_ = lean_ctor_get(v_toMatcherInfo_6566_, 3);
lean_inc(v_uElimPos_x3f_6750_);
v_overlaps_6751_ = lean_ctor_get(v_toMatcherInfo_6566_, 5);
lean_inc_ref(v_overlaps_6751_);
lean_dec_ref(v_toMatcherInfo_6566_);
v_altInfos_6752_ = lean_ctor_get(v_splitterMatchInfo_6732_, 2);
v_isSharedCheck_6809_ = !lean_is_exclusive(v_splitterMatchInfo_6732_);
if (v_isSharedCheck_6809_ == 0)
{
lean_object* v_unused_6810_; lean_object* v_unused_6811_; lean_object* v_unused_6812_; lean_object* v_unused_6813_; lean_object* v_unused_6814_; 
v_unused_6810_ = lean_ctor_get(v_splitterMatchInfo_6732_, 5);
lean_dec(v_unused_6810_);
v_unused_6811_ = lean_ctor_get(v_splitterMatchInfo_6732_, 4);
lean_dec(v_unused_6811_);
v_unused_6812_ = lean_ctor_get(v_splitterMatchInfo_6732_, 3);
lean_dec(v_unused_6812_);
v_unused_6813_ = lean_ctor_get(v_splitterMatchInfo_6732_, 1);
lean_dec(v_unused_6813_);
v_unused_6814_ = lean_ctor_get(v_splitterMatchInfo_6732_, 0);
lean_dec(v_unused_6814_);
v___x_6754_ = v_splitterMatchInfo_6732_;
v_isShared_6755_ = v_isSharedCheck_6809_;
goto v_resetjp_6753_;
}
else
{
lean_inc(v_altInfos_6752_);
lean_dec(v_splitterMatchInfo_6732_);
v___x_6754_ = lean_box(0);
v_isShared_6755_ = v_isSharedCheck_6809_;
goto v_resetjp_6753_;
}
v_resetjp_6753_:
{
lean_object* v___x_6756_; lean_object* v___x_6757_; lean_object* v___x_6758_; lean_object* v___x_6759_; lean_object* v___x_6760_; lean_object* v___x_6761_; lean_object* v___x_6762_; lean_object* v___x_6763_; lean_object* v___x_6764_; lean_object* v___x_6766_; 
v___x_6756_ = lean_array_get_size(v_altInfos_6749_);
v___x_6757_ = lean_array_get_size(v_altInfos_6752_);
v___x_6758_ = lean_array_get_size(v_a_6728_);
v___x_6759_ = lean_array_get_size(v_a_6746_);
v___x_6760_ = l_Array_toSubarray___redArg(v_alts_6572_, v___x_6686_, v___x_6726_);
lean_inc_ref(v_altInfos_6749_);
v___x_6761_ = l_Array_toSubarray___redArg(v_altInfos_6749_, v___x_6686_, v___x_6756_);
v___x_6762_ = l_Array_toSubarray___redArg(v_altInfos_6752_, v___x_6686_, v___x_6757_);
v___x_6763_ = l_Array_toSubarray___redArg(v_a_6728_, v___x_6686_, v___x_6758_);
v___x_6764_ = l_Array_toSubarray___redArg(v_a_6746_, v___x_6686_, v___x_6759_);
if (v_isShared_6710_ == 0)
{
lean_ctor_set(v___x_6709_, 1, v___x_6764_);
lean_ctor_set(v___x_6709_, 0, v___x_6763_);
v___x_6766_ = v___x_6709_;
goto v_reusejp_6765_;
}
else
{
lean_object* v_reuseFailAlloc_6808_; 
v_reuseFailAlloc_6808_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_6808_, 0, v___x_6763_);
lean_ctor_set(v_reuseFailAlloc_6808_, 1, v___x_6764_);
v___x_6766_ = v_reuseFailAlloc_6808_;
goto v_reusejp_6765_;
}
v_reusejp_6765_:
{
lean_object* v___x_6768_; 
if (v_isShared_6706_ == 0)
{
lean_ctor_set(v___x_6705_, 1, v___x_6766_);
lean_ctor_set(v___x_6705_, 0, v___x_6762_);
v___x_6768_ = v___x_6705_;
goto v_reusejp_6767_;
}
else
{
lean_object* v_reuseFailAlloc_6807_; 
v_reuseFailAlloc_6807_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_6807_, 0, v___x_6762_);
lean_ctor_set(v_reuseFailAlloc_6807_, 1, v___x_6766_);
v___x_6768_ = v_reuseFailAlloc_6807_;
goto v_reusejp_6767_;
}
v_reusejp_6767_:
{
lean_object* v___x_6769_; lean_object* v___x_6770_; lean_object* v___x_6771_; lean_object* v___x_6772_; 
v___x_6769_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_6769_, 0, v___x_6761_);
lean_ctor_set(v___x_6769_, 1, v___x_6768_);
v___x_6770_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_6770_, 0, v___x_6760_);
lean_ctor_set(v___x_6770_, 1, v___x_6769_);
v___x_6771_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_6771_, 0, v_remaining_x27_6687_);
lean_ctor_set(v___x_6771_, 1, v___x_6770_);
v___x_6772_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__14___redArg(v___x_6726_, v_onAlt_6557_, v_useSplitter_6553_, v_fst_6707_, v___y_6675_, v___x_6686_, v___x_6771_, v___y_6682_, v___y_6683_, v___y_6684_, v___y_6685_);
if (lean_obj_tag(v___x_6772_) == 0)
{
lean_object* v_a_6773_; lean_object* v_fst_6774_; lean_object* v___x_6775_; 
v_a_6773_ = lean_ctor_get(v___x_6772_, 0);
lean_inc(v_a_6773_);
lean_dec_ref_known(v___x_6772_, 1);
v_fst_6774_ = lean_ctor_get(v_a_6773_, 0);
lean_inc(v_fst_6774_);
lean_dec(v_a_6773_);
lean_inc(v___y_6685_);
lean_inc_ref(v___y_6684_);
lean_inc(v___y_6683_);
lean_inc_ref(v___y_6682_);
v___x_6775_ = lean_apply_6(v_onRemaining_6558_, v_remaining_6573_, v___y_6682_, v___y_6683_, v___y_6684_, v___y_6685_, lean_box(0));
if (lean_obj_tag(v___x_6775_) == 0)
{
lean_object* v_a_6776_; lean_object* v___x_6778_; uint8_t v_isShared_6779_; uint8_t v_isSharedCheck_6790_; 
v_a_6776_ = lean_ctor_get(v___x_6775_, 0);
v_isSharedCheck_6790_ = !lean_is_exclusive(v___x_6775_);
if (v_isSharedCheck_6790_ == 0)
{
v___x_6778_ = v___x_6775_;
v_isShared_6779_ = v_isSharedCheck_6790_;
goto v_resetjp_6777_;
}
else
{
lean_inc(v_a_6776_);
lean_dec(v___x_6775_);
v___x_6778_ = lean_box(0);
v_isShared_6779_ = v_isSharedCheck_6790_;
goto v_resetjp_6777_;
}
v_resetjp_6777_:
{
lean_object* v_remaining_x27_6780_; lean_object* v___x_6782_; 
v_remaining_x27_6780_ = l_Array_append___redArg(v_fst_6703_, v_a_6776_);
lean_dec(v_a_6776_);
if (v_isShared_6755_ == 0)
{
lean_ctor_set(v___x_6754_, 5, v_overlaps_6751_);
lean_ctor_set(v___x_6754_, 4, v___y_6679_);
lean_ctor_set(v___x_6754_, 3, v_uElimPos_x3f_6750_);
lean_ctor_set(v___x_6754_, 2, v_altInfos_6749_);
lean_ctor_set(v___x_6754_, 1, v_numDiscrs_6748_);
lean_ctor_set(v___x_6754_, 0, v_numParams_6747_);
v___x_6782_ = v___x_6754_;
goto v_reusejp_6781_;
}
else
{
lean_object* v_reuseFailAlloc_6789_; 
v_reuseFailAlloc_6789_ = lean_alloc_ctor(0, 6, 0);
lean_ctor_set(v_reuseFailAlloc_6789_, 0, v_numParams_6747_);
lean_ctor_set(v_reuseFailAlloc_6789_, 1, v_numDiscrs_6748_);
lean_ctor_set(v_reuseFailAlloc_6789_, 2, v_altInfos_6749_);
lean_ctor_set(v_reuseFailAlloc_6789_, 3, v_uElimPos_x3f_6750_);
lean_ctor_set(v_reuseFailAlloc_6789_, 4, v___y_6679_);
lean_ctor_set(v_reuseFailAlloc_6789_, 5, v_overlaps_6751_);
v___x_6782_ = v_reuseFailAlloc_6789_;
goto v_reusejp_6781_;
}
v_reusejp_6781_:
{
lean_object* v___x_6784_; 
if (v_isShared_6702_ == 0)
{
lean_ctor_set(v___x_6701_, 7, v_remaining_x27_6780_);
lean_ctor_set(v___x_6701_, 6, v_fst_6774_);
lean_ctor_set(v___x_6701_, 5, v___y_6680_);
lean_ctor_set(v___x_6701_, 4, v___y_6674_);
lean_ctor_set(v___x_6701_, 3, v___y_6678_);
lean_ctor_set(v___x_6701_, 2, v_matcherLevels_6681_);
lean_ctor_set(v___x_6701_, 1, v_splitterName_6731_);
lean_ctor_set(v___x_6701_, 0, v___x_6782_);
v___x_6784_ = v___x_6701_;
goto v_reusejp_6783_;
}
else
{
lean_object* v_reuseFailAlloc_6788_; 
v_reuseFailAlloc_6788_ = lean_alloc_ctor(0, 8, 0);
lean_ctor_set(v_reuseFailAlloc_6788_, 0, v___x_6782_);
lean_ctor_set(v_reuseFailAlloc_6788_, 1, v_splitterName_6731_);
lean_ctor_set(v_reuseFailAlloc_6788_, 2, v_matcherLevels_6681_);
lean_ctor_set(v_reuseFailAlloc_6788_, 3, v___y_6678_);
lean_ctor_set(v_reuseFailAlloc_6788_, 4, v___y_6674_);
lean_ctor_set(v_reuseFailAlloc_6788_, 5, v___y_6680_);
lean_ctor_set(v_reuseFailAlloc_6788_, 6, v_fst_6774_);
lean_ctor_set(v_reuseFailAlloc_6788_, 7, v_remaining_x27_6780_);
v___x_6784_ = v_reuseFailAlloc_6788_;
goto v_reusejp_6783_;
}
v_reusejp_6783_:
{
lean_object* v___x_6786_; 
if (v_isShared_6779_ == 0)
{
lean_ctor_set(v___x_6778_, 0, v___x_6784_);
v___x_6786_ = v___x_6778_;
goto v_reusejp_6785_;
}
else
{
lean_object* v_reuseFailAlloc_6787_; 
v_reuseFailAlloc_6787_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_6787_, 0, v___x_6784_);
v___x_6786_ = v_reuseFailAlloc_6787_;
goto v_reusejp_6785_;
}
v_reusejp_6785_:
{
return v___x_6786_;
}
}
}
}
}
else
{
lean_object* v_a_6791_; lean_object* v___x_6793_; uint8_t v_isShared_6794_; uint8_t v_isSharedCheck_6798_; 
lean_dec(v_fst_6774_);
lean_del_object(v___x_6754_);
lean_dec_ref(v_overlaps_6751_);
lean_dec(v_uElimPos_x3f_6750_);
lean_dec_ref(v_altInfos_6749_);
lean_dec(v_numDiscrs_6748_);
lean_dec(v_numParams_6747_);
lean_dec(v_splitterName_6731_);
lean_dec(v_fst_6703_);
lean_del_object(v___x_6701_);
lean_dec_ref(v_matcherLevels_6681_);
lean_dec_ref(v___y_6680_);
lean_dec_ref(v___y_6679_);
lean_dec_ref(v___y_6678_);
lean_dec_ref(v___y_6674_);
v_a_6791_ = lean_ctor_get(v___x_6775_, 0);
v_isSharedCheck_6798_ = !lean_is_exclusive(v___x_6775_);
if (v_isSharedCheck_6798_ == 0)
{
v___x_6793_ = v___x_6775_;
v_isShared_6794_ = v_isSharedCheck_6798_;
goto v_resetjp_6792_;
}
else
{
lean_inc(v_a_6791_);
lean_dec(v___x_6775_);
v___x_6793_ = lean_box(0);
v_isShared_6794_ = v_isSharedCheck_6798_;
goto v_resetjp_6792_;
}
v_resetjp_6792_:
{
lean_object* v___x_6796_; 
if (v_isShared_6794_ == 0)
{
v___x_6796_ = v___x_6793_;
goto v_reusejp_6795_;
}
else
{
lean_object* v_reuseFailAlloc_6797_; 
v_reuseFailAlloc_6797_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_6797_, 0, v_a_6791_);
v___x_6796_ = v_reuseFailAlloc_6797_;
goto v_reusejp_6795_;
}
v_reusejp_6795_:
{
return v___x_6796_;
}
}
}
}
else
{
lean_object* v_a_6799_; lean_object* v___x_6801_; uint8_t v_isShared_6802_; uint8_t v_isSharedCheck_6806_; 
lean_del_object(v___x_6754_);
lean_dec_ref(v_overlaps_6751_);
lean_dec(v_uElimPos_x3f_6750_);
lean_dec_ref(v_altInfos_6749_);
lean_dec(v_numDiscrs_6748_);
lean_dec(v_numParams_6747_);
lean_dec(v_splitterName_6731_);
lean_dec(v_fst_6703_);
lean_del_object(v___x_6701_);
lean_dec_ref(v_matcherLevels_6681_);
lean_dec_ref(v___y_6680_);
lean_dec_ref(v___y_6679_);
lean_dec_ref(v___y_6678_);
lean_dec_ref(v___y_6674_);
lean_dec_ref(v_remaining_6573_);
lean_dec_ref(v_onRemaining_6558_);
v_a_6799_ = lean_ctor_get(v___x_6772_, 0);
v_isSharedCheck_6806_ = !lean_is_exclusive(v___x_6772_);
if (v_isSharedCheck_6806_ == 0)
{
v___x_6801_ = v___x_6772_;
v_isShared_6802_ = v_isSharedCheck_6806_;
goto v_resetjp_6800_;
}
else
{
lean_inc(v_a_6799_);
lean_dec(v___x_6772_);
v___x_6801_ = lean_box(0);
v_isShared_6802_ = v_isSharedCheck_6806_;
goto v_resetjp_6800_;
}
v_resetjp_6800_:
{
lean_object* v___x_6804_; 
if (v_isShared_6802_ == 0)
{
v___x_6804_ = v___x_6801_;
goto v_reusejp_6803_;
}
else
{
lean_object* v_reuseFailAlloc_6805_; 
v_reuseFailAlloc_6805_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_6805_, 0, v_a_6799_);
v___x_6804_ = v_reuseFailAlloc_6805_;
goto v_reusejp_6803_;
}
v_reusejp_6803_:
{
return v___x_6804_;
}
}
}
}
}
}
}
else
{
lean_object* v_a_6815_; lean_object* v___x_6817_; uint8_t v_isShared_6818_; uint8_t v_isSharedCheck_6822_; 
lean_dec_ref(v_splitterMatchInfo_6732_);
lean_dec(v_splitterName_6731_);
lean_dec(v_a_6728_);
lean_del_object(v___x_6709_);
lean_dec(v_fst_6707_);
lean_del_object(v___x_6705_);
lean_dec(v_fst_6703_);
lean_del_object(v___x_6701_);
lean_dec_ref(v_matcherLevels_6681_);
lean_dec_ref(v___y_6680_);
lean_dec_ref(v___y_6679_);
lean_dec_ref(v___y_6678_);
lean_dec(v___y_6675_);
lean_dec_ref(v___y_6674_);
lean_dec_ref(v_remaining_6573_);
lean_dec_ref(v_alts_6572_);
lean_dec_ref(v_toMatcherInfo_6566_);
lean_dec_ref(v_onRemaining_6558_);
lean_dec_ref(v_onAlt_6557_);
v_a_6815_ = lean_ctor_get(v___x_6745_, 0);
v_isSharedCheck_6822_ = !lean_is_exclusive(v___x_6745_);
if (v_isSharedCheck_6822_ == 0)
{
v___x_6817_ = v___x_6745_;
v_isShared_6818_ = v_isSharedCheck_6822_;
goto v_resetjp_6816_;
}
else
{
lean_inc(v_a_6815_);
lean_dec(v___x_6745_);
v___x_6817_ = lean_box(0);
v_isShared_6818_ = v_isSharedCheck_6822_;
goto v_resetjp_6816_;
}
v_resetjp_6816_:
{
lean_object* v___x_6820_; 
if (v_isShared_6818_ == 0)
{
v___x_6820_ = v___x_6817_;
goto v_reusejp_6819_;
}
else
{
lean_object* v_reuseFailAlloc_6821_; 
v_reuseFailAlloc_6821_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_6821_, 0, v_a_6815_);
v___x_6820_ = v_reuseFailAlloc_6821_;
goto v_reusejp_6819_;
}
v_reusejp_6819_:
{
return v___x_6820_;
}
}
}
}
else
{
lean_object* v_a_6823_; lean_object* v___x_6825_; uint8_t v_isShared_6826_; uint8_t v_isSharedCheck_6830_; 
lean_dec_ref(v_aux2_6736_);
lean_dec_ref(v_splitterMatchInfo_6732_);
lean_dec(v_splitterName_6731_);
lean_dec(v_a_6728_);
lean_del_object(v___x_6709_);
lean_dec(v_fst_6707_);
lean_del_object(v___x_6705_);
lean_dec(v_fst_6703_);
lean_del_object(v___x_6701_);
lean_dec_ref(v_matcherLevels_6681_);
lean_dec_ref(v___y_6680_);
lean_dec_ref(v___y_6679_);
lean_dec_ref(v___y_6678_);
lean_dec(v___y_6675_);
lean_dec_ref(v___y_6674_);
lean_dec_ref(v_remaining_6573_);
lean_dec_ref(v_alts_6572_);
lean_dec_ref(v_toMatcherInfo_6566_);
lean_dec_ref(v_onRemaining_6558_);
lean_dec_ref(v_onAlt_6557_);
v_a_6823_ = lean_ctor_get(v___x_6744_, 0);
v_isSharedCheck_6830_ = !lean_is_exclusive(v___x_6744_);
if (v_isSharedCheck_6830_ == 0)
{
v___x_6825_ = v___x_6744_;
v_isShared_6826_ = v_isSharedCheck_6830_;
goto v_resetjp_6824_;
}
else
{
lean_inc(v_a_6823_);
lean_dec(v___x_6744_);
v___x_6825_ = lean_box(0);
v_isShared_6826_ = v_isSharedCheck_6830_;
goto v_resetjp_6824_;
}
v_resetjp_6824_:
{
lean_object* v___x_6828_; 
if (v_isShared_6826_ == 0)
{
v___x_6828_ = v___x_6825_;
goto v_reusejp_6827_;
}
else
{
lean_object* v_reuseFailAlloc_6829_; 
v_reuseFailAlloc_6829_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_6829_, 0, v_a_6823_);
v___x_6828_ = v_reuseFailAlloc_6829_;
goto v_reusejp_6827_;
}
v_reusejp_6827_:
{
return v___x_6828_;
}
}
}
}
else
{
lean_object* v_a_6831_; lean_object* v___x_6833_; uint8_t v_isShared_6834_; uint8_t v_isSharedCheck_6838_; 
lean_dec(v_a_6728_);
lean_dec(v___x_6711_);
lean_del_object(v___x_6709_);
lean_dec(v_fst_6707_);
lean_del_object(v___x_6705_);
lean_dec(v_fst_6703_);
lean_del_object(v___x_6701_);
lean_dec_ref(v_matcherLevels_6681_);
lean_dec_ref(v___y_6680_);
lean_dec_ref(v___y_6679_);
lean_dec_ref(v___y_6678_);
lean_dec(v___y_6675_);
lean_dec_ref(v___y_6674_);
lean_dec_ref(v_remaining_6573_);
lean_dec_ref(v_alts_6572_);
lean_dec_ref(v_toMatcherInfo_6566_);
lean_dec_ref(v_onRemaining_6558_);
lean_dec_ref(v_onAlt_6557_);
v_a_6831_ = lean_ctor_get(v___x_6729_, 0);
v_isSharedCheck_6838_ = !lean_is_exclusive(v___x_6729_);
if (v_isSharedCheck_6838_ == 0)
{
v___x_6833_ = v___x_6729_;
v_isShared_6834_ = v_isSharedCheck_6838_;
goto v_resetjp_6832_;
}
else
{
lean_inc(v_a_6831_);
lean_dec(v___x_6729_);
v___x_6833_ = lean_box(0);
v_isShared_6834_ = v_isSharedCheck_6838_;
goto v_resetjp_6832_;
}
v_resetjp_6832_:
{
lean_object* v___x_6836_; 
if (v_isShared_6834_ == 0)
{
v___x_6836_ = v___x_6833_;
goto v_reusejp_6835_;
}
else
{
lean_object* v_reuseFailAlloc_6837_; 
v_reuseFailAlloc_6837_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_6837_, 0, v_a_6831_);
v___x_6836_ = v_reuseFailAlloc_6837_;
goto v_reusejp_6835_;
}
v_reusejp_6835_:
{
return v___x_6836_;
}
}
}
}
else
{
lean_object* v_a_6839_; lean_object* v___x_6841_; uint8_t v_isShared_6842_; uint8_t v_isSharedCheck_6846_; 
lean_dec(v___x_6711_);
lean_del_object(v___x_6709_);
lean_dec(v_fst_6707_);
lean_del_object(v___x_6705_);
lean_dec(v_fst_6703_);
lean_del_object(v___x_6701_);
lean_dec_ref(v_matcherLevels_6681_);
lean_dec_ref(v___y_6680_);
lean_dec_ref(v___y_6679_);
lean_dec_ref(v___y_6678_);
lean_dec(v___y_6675_);
lean_dec_ref(v___y_6674_);
lean_dec_ref(v_remaining_6573_);
lean_dec_ref(v_alts_6572_);
lean_dec(v_matcherName_6567_);
lean_dec_ref(v_toMatcherInfo_6566_);
lean_dec_ref(v_onRemaining_6558_);
lean_dec_ref(v_onAlt_6557_);
v_a_6839_ = lean_ctor_get(v___x_6727_, 0);
v_isSharedCheck_6846_ = !lean_is_exclusive(v___x_6727_);
if (v_isSharedCheck_6846_ == 0)
{
v___x_6841_ = v___x_6727_;
v_isShared_6842_ = v_isSharedCheck_6846_;
goto v_resetjp_6840_;
}
else
{
lean_inc(v_a_6839_);
lean_dec(v___x_6727_);
v___x_6841_ = lean_box(0);
v_isShared_6842_ = v_isSharedCheck_6846_;
goto v_resetjp_6840_;
}
v_resetjp_6840_:
{
lean_object* v___x_6844_; 
if (v_isShared_6842_ == 0)
{
v___x_6844_ = v___x_6841_;
goto v_reusejp_6843_;
}
else
{
lean_object* v_reuseFailAlloc_6845_; 
v_reuseFailAlloc_6845_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_6845_, 0, v_a_6839_);
v___x_6844_ = v_reuseFailAlloc_6845_;
goto v_reusejp_6843_;
}
v_reusejp_6843_:
{
return v___x_6844_;
}
}
}
}
else
{
lean_object* v_a_6847_; lean_object* v___x_6849_; uint8_t v_isShared_6850_; uint8_t v_isSharedCheck_6854_; 
lean_dec_ref(v_aux1_6715_);
lean_dec(v___x_6711_);
lean_del_object(v___x_6709_);
lean_dec(v_fst_6707_);
lean_del_object(v___x_6705_);
lean_dec(v_fst_6703_);
lean_del_object(v___x_6701_);
lean_dec_ref(v_matcherLevels_6681_);
lean_dec_ref(v___y_6680_);
lean_dec_ref(v___y_6679_);
lean_dec_ref(v___y_6678_);
lean_dec(v___y_6675_);
lean_dec_ref(v___y_6674_);
lean_dec_ref(v_remaining_6573_);
lean_dec_ref(v_alts_6572_);
lean_dec(v_matcherName_6567_);
lean_dec_ref(v_toMatcherInfo_6566_);
lean_dec_ref(v_onRemaining_6558_);
lean_dec_ref(v_onAlt_6557_);
v_a_6847_ = lean_ctor_get(v___x_6725_, 0);
v_isSharedCheck_6854_ = !lean_is_exclusive(v___x_6725_);
if (v_isSharedCheck_6854_ == 0)
{
v___x_6849_ = v___x_6725_;
v_isShared_6850_ = v_isSharedCheck_6854_;
goto v_resetjp_6848_;
}
else
{
lean_inc(v_a_6847_);
lean_dec(v___x_6725_);
v___x_6849_ = lean_box(0);
v_isShared_6850_ = v_isSharedCheck_6854_;
goto v_resetjp_6848_;
}
v_resetjp_6848_:
{
lean_object* v___x_6852_; 
if (v_isShared_6850_ == 0)
{
v___x_6852_ = v___x_6849_;
goto v_reusejp_6851_;
}
else
{
lean_object* v_reuseFailAlloc_6853_; 
v_reuseFailAlloc_6853_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_6853_, 0, v_a_6847_);
v___x_6852_ = v_reuseFailAlloc_6853_;
goto v_reusejp_6851_;
}
v_reusejp_6851_:
{
return v___x_6852_;
}
}
}
}
}
}
}
else
{
lean_object* v_fst_6868_; lean_object* v_fst_6869_; 
lean_dec(v___y_6675_);
v_fst_6868_ = lean_ctor_get(v_a_6696_, 0);
lean_inc(v_fst_6868_);
lean_dec(v_a_6696_);
v_fst_6869_ = lean_ctor_get(v_snd_6697_, 0);
lean_inc(v_fst_6869_);
lean_dec(v_snd_6697_);
v___y_6575_ = v___y_6674_;
v___y_6576_ = v___y_6684_;
v___y_6577_ = v___y_6685_;
v___y_6578_ = v___y_6679_;
v___y_6579_ = v_matcherLevels_6681_;
v___y_6580_ = v___y_6682_;
v___y_6581_ = v_fst_6869_;
v___y_6582_ = v___x_6686_;
v___y_6583_ = v_remaining_x27_6687_;
v___y_6584_ = v___y_6678_;
v___y_6585_ = v_fst_6868_;
v___y_6586_ = v___y_6680_;
v___y_6587_ = v___y_6683_;
goto v___jp_6574_;
}
}
}
else
{
lean_object* v_a_6870_; lean_object* v___x_6872_; uint8_t v_isShared_6873_; uint8_t v_isSharedCheck_6877_; 
lean_dec_ref(v_matcherLevels_6681_);
lean_dec_ref(v___y_6680_);
lean_dec_ref(v___y_6679_);
lean_dec_ref(v___y_6678_);
lean_dec(v___y_6675_);
lean_dec_ref(v___y_6674_);
lean_dec_ref(v_remaining_6573_);
lean_dec_ref(v_alts_6572_);
lean_dec(v_matcherName_6567_);
lean_dec_ref(v_toMatcherInfo_6566_);
lean_dec_ref(v_onRemaining_6558_);
lean_dec_ref(v_onAlt_6557_);
lean_dec_ref(v_matcherApp_6552_);
v_a_6870_ = lean_ctor_get(v___x_6695_, 0);
v_isSharedCheck_6877_ = !lean_is_exclusive(v___x_6695_);
if (v_isSharedCheck_6877_ == 0)
{
v___x_6872_ = v___x_6695_;
v_isShared_6873_ = v_isSharedCheck_6877_;
goto v_resetjp_6871_;
}
else
{
lean_inc(v_a_6870_);
lean_dec(v___x_6695_);
v___x_6872_ = lean_box(0);
v_isShared_6873_ = v_isSharedCheck_6877_;
goto v_resetjp_6871_;
}
v_resetjp_6871_:
{
lean_object* v___x_6875_; 
if (v_isShared_6873_ == 0)
{
v___x_6875_ = v___x_6872_;
goto v_reusejp_6874_;
}
else
{
lean_object* v_reuseFailAlloc_6876_; 
v_reuseFailAlloc_6876_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_6876_, 0, v_a_6870_);
v___x_6875_ = v_reuseFailAlloc_6876_;
goto v_reusejp_6874_;
}
v_reusejp_6874_:
{
return v___x_6875_;
}
}
}
}
v___jp_6878_:
{
size_t v_sz_6884_; size_t v___x_6885_; lean_object* v___x_6886_; 
v_sz_6884_ = lean_array_size(v_params_6569_);
v___x_6885_ = ((size_t)0ULL);
lean_inc_ref(v_params_6569_);
lean_inc_ref(v_onParams_6555_);
v___x_6886_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__6(v_onParams_6555_, v_sz_6884_, v___x_6885_, v_params_6569_, v___y_6880_, v___y_6881_, v___y_6882_, v___y_6883_);
if (lean_obj_tag(v___x_6886_) == 0)
{
lean_object* v_a_6887_; size_t v_sz_6888_; lean_object* v___x_6889_; 
v_a_6887_ = lean_ctor_get(v___x_6886_, 0);
lean_inc(v_a_6887_);
lean_dec_ref_known(v___x_6886_, 1);
v_sz_6888_ = lean_array_size(v_discrs_6571_);
lean_inc_ref(v_discrs_6571_);
v___x_6889_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__6(v_onParams_6555_, v_sz_6888_, v___x_6885_, v_discrs_6571_, v___y_6880_, v___y_6881_, v___y_6882_, v___y_6883_);
if (lean_obj_tag(v___x_6889_) == 0)
{
lean_object* v_a_6890_; lean_object* v___x_6891_; lean_object* v___x_6892_; lean_object* v___x_6893_; lean_object* v___f_6894_; uint8_t v___x_6895_; lean_object* v___x_6896_; 
v_a_6890_ = lean_ctor_get(v___x_6889_, 0);
lean_inc_n(v_a_6890_, 2);
lean_dec_ref_known(v___x_6889_, 1);
v___x_6891_ = lean_box(v_addEqualities_6554_);
v___x_6892_ = lean_box(v_isCasesOn_6672_);
v___x_6893_ = ((lean_object*)(l_Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4___boxed__const__1));
lean_inc_ref(v_discrs_6571_);
lean_inc_ref(v_toMatcherInfo_6566_);
v___f_6894_ = lean_alloc_closure((void*)(l_Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4___lam__3___boxed), 14, 7);
lean_closure_set(v___f_6894_, 0, v_onMotive_6556_);
lean_closure_set(v___f_6894_, 1, v_toMatcherInfo_6566_);
lean_closure_set(v___f_6894_, 2, v_a_6890_);
lean_closure_set(v___f_6894_, 3, v___x_6891_);
lean_closure_set(v___f_6894_, 4, v___x_6892_);
lean_closure_set(v___f_6894_, 5, v___x_6893_);
lean_closure_set(v___f_6894_, 6, v_discrs_6571_);
v___x_6895_ = 0;
lean_inc_ref(v_motive_6570_);
v___x_6896_ = l_Lean_Meta_lambdaTelescope___at___00Lean_Meta_MatcherApp_addArg_spec__1___redArg(v_motive_6570_, v___f_6894_, v___x_6895_, v___y_6880_, v___y_6881_, v___y_6882_, v___y_6883_);
if (lean_obj_tag(v___x_6896_) == 0)
{
lean_object* v_a_6897_; lean_object* v_snd_6898_; lean_object* v_snd_6899_; lean_object* v_uElimPos_x3f_6900_; 
v_a_6897_ = lean_ctor_get(v___x_6896_, 0);
lean_inc(v_a_6897_);
lean_dec_ref_known(v___x_6896_, 1);
v_snd_6898_ = lean_ctor_get(v_a_6897_, 1);
v_snd_6899_ = lean_ctor_get(v_snd_6898_, 1);
lean_inc(v_snd_6899_);
v_uElimPos_x3f_6900_ = lean_ctor_get(v_toMatcherInfo_6566_, 3);
if (lean_obj_tag(v_uElimPos_x3f_6900_) == 0)
{
lean_object* v_fst_6901_; lean_object* v_fst_6902_; lean_object* v_snd_6903_; 
v_fst_6901_ = lean_ctor_get(v_a_6897_, 0);
lean_inc(v_fst_6901_);
lean_dec(v_a_6897_);
v_fst_6902_ = lean_ctor_get(v_snd_6899_, 0);
lean_inc(v_fst_6902_);
v_snd_6903_ = lean_ctor_get(v_snd_6899_, 1);
lean_inc(v_snd_6903_);
lean_dec(v_snd_6899_);
lean_inc_ref(v_matcherLevels_6568_);
v___y_6674_ = v_fst_6901_;
v___y_6675_ = v_numDiscrEqs_6879_;
v___y_6676_ = v___x_6885_;
v___y_6677_ = v_fst_6902_;
v___y_6678_ = v_a_6887_;
v___y_6679_ = v_snd_6903_;
v___y_6680_ = v_a_6890_;
v_matcherLevels_6681_ = v_matcherLevels_6568_;
v___y_6682_ = v___y_6880_;
v___y_6683_ = v___y_6881_;
v___y_6684_ = v___y_6882_;
v___y_6685_ = v___y_6883_;
goto v___jp_6673_;
}
else
{
lean_object* v_fst_6904_; lean_object* v_fst_6905_; lean_object* v_fst_6906_; lean_object* v_snd_6907_; lean_object* v_val_6908_; lean_object* v___x_6909_; 
lean_inc(v_snd_6898_);
v_fst_6904_ = lean_ctor_get(v_a_6897_, 0);
lean_inc(v_fst_6904_);
lean_dec(v_a_6897_);
v_fst_6905_ = lean_ctor_get(v_snd_6898_, 0);
lean_inc(v_fst_6905_);
lean_dec(v_snd_6898_);
v_fst_6906_ = lean_ctor_get(v_snd_6899_, 0);
lean_inc(v_fst_6906_);
v_snd_6907_ = lean_ctor_get(v_snd_6899_, 1);
lean_inc(v_snd_6907_);
lean_dec(v_snd_6899_);
v_val_6908_ = lean_ctor_get(v_uElimPos_x3f_6900_, 0);
lean_inc_ref(v_matcherLevels_6568_);
v___x_6909_ = lean_array_set(v_matcherLevels_6568_, v_val_6908_, v_fst_6905_);
v___y_6674_ = v_fst_6904_;
v___y_6675_ = v_numDiscrEqs_6879_;
v___y_6676_ = v___x_6885_;
v___y_6677_ = v_fst_6906_;
v___y_6678_ = v_a_6887_;
v___y_6679_ = v_snd_6907_;
v___y_6680_ = v_a_6890_;
v_matcherLevels_6681_ = v___x_6909_;
v___y_6682_ = v___y_6880_;
v___y_6683_ = v___y_6881_;
v___y_6684_ = v___y_6882_;
v___y_6685_ = v___y_6883_;
goto v___jp_6673_;
}
}
else
{
lean_object* v_a_6910_; lean_object* v___x_6912_; uint8_t v_isShared_6913_; uint8_t v_isSharedCheck_6917_; 
lean_dec(v_a_6890_);
lean_dec(v_a_6887_);
lean_dec(v_numDiscrEqs_6879_);
lean_dec_ref(v_remaining_6573_);
lean_dec_ref(v_alts_6572_);
lean_dec(v_matcherName_6567_);
lean_dec_ref(v_toMatcherInfo_6566_);
lean_dec_ref(v_onRemaining_6558_);
lean_dec_ref(v_onAlt_6557_);
lean_dec_ref(v_matcherApp_6552_);
v_a_6910_ = lean_ctor_get(v___x_6896_, 0);
v_isSharedCheck_6917_ = !lean_is_exclusive(v___x_6896_);
if (v_isSharedCheck_6917_ == 0)
{
v___x_6912_ = v___x_6896_;
v_isShared_6913_ = v_isSharedCheck_6917_;
goto v_resetjp_6911_;
}
else
{
lean_inc(v_a_6910_);
lean_dec(v___x_6896_);
v___x_6912_ = lean_box(0);
v_isShared_6913_ = v_isSharedCheck_6917_;
goto v_resetjp_6911_;
}
v_resetjp_6911_:
{
lean_object* v___x_6915_; 
if (v_isShared_6913_ == 0)
{
v___x_6915_ = v___x_6912_;
goto v_reusejp_6914_;
}
else
{
lean_object* v_reuseFailAlloc_6916_; 
v_reuseFailAlloc_6916_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_6916_, 0, v_a_6910_);
v___x_6915_ = v_reuseFailAlloc_6916_;
goto v_reusejp_6914_;
}
v_reusejp_6914_:
{
return v___x_6915_;
}
}
}
}
else
{
lean_object* v_a_6918_; lean_object* v___x_6920_; uint8_t v_isShared_6921_; uint8_t v_isSharedCheck_6925_; 
lean_dec(v_a_6887_);
lean_dec(v_numDiscrEqs_6879_);
lean_dec_ref(v_remaining_6573_);
lean_dec_ref(v_alts_6572_);
lean_dec(v_matcherName_6567_);
lean_dec_ref(v_toMatcherInfo_6566_);
lean_dec_ref(v_onRemaining_6558_);
lean_dec_ref(v_onAlt_6557_);
lean_dec_ref(v_onMotive_6556_);
lean_dec_ref(v_matcherApp_6552_);
v_a_6918_ = lean_ctor_get(v___x_6889_, 0);
v_isSharedCheck_6925_ = !lean_is_exclusive(v___x_6889_);
if (v_isSharedCheck_6925_ == 0)
{
v___x_6920_ = v___x_6889_;
v_isShared_6921_ = v_isSharedCheck_6925_;
goto v_resetjp_6919_;
}
else
{
lean_inc(v_a_6918_);
lean_dec(v___x_6889_);
v___x_6920_ = lean_box(0);
v_isShared_6921_ = v_isSharedCheck_6925_;
goto v_resetjp_6919_;
}
v_resetjp_6919_:
{
lean_object* v___x_6923_; 
if (v_isShared_6921_ == 0)
{
v___x_6923_ = v___x_6920_;
goto v_reusejp_6922_;
}
else
{
lean_object* v_reuseFailAlloc_6924_; 
v_reuseFailAlloc_6924_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_6924_, 0, v_a_6918_);
v___x_6923_ = v_reuseFailAlloc_6924_;
goto v_reusejp_6922_;
}
v_reusejp_6922_:
{
return v___x_6923_;
}
}
}
}
else
{
lean_object* v_a_6926_; lean_object* v___x_6928_; uint8_t v_isShared_6929_; uint8_t v_isSharedCheck_6933_; 
lean_dec(v_numDiscrEqs_6879_);
lean_dec_ref(v_remaining_6573_);
lean_dec_ref(v_alts_6572_);
lean_dec(v_matcherName_6567_);
lean_dec_ref(v_toMatcherInfo_6566_);
lean_dec_ref(v_onRemaining_6558_);
lean_dec_ref(v_onAlt_6557_);
lean_dec_ref(v_onMotive_6556_);
lean_dec_ref(v_onParams_6555_);
lean_dec_ref(v_matcherApp_6552_);
v_a_6926_ = lean_ctor_get(v___x_6886_, 0);
v_isSharedCheck_6933_ = !lean_is_exclusive(v___x_6886_);
if (v_isSharedCheck_6933_ == 0)
{
v___x_6928_ = v___x_6886_;
v_isShared_6929_ = v_isSharedCheck_6933_;
goto v_resetjp_6927_;
}
else
{
lean_inc(v_a_6926_);
lean_dec(v___x_6886_);
v___x_6928_ = lean_box(0);
v_isShared_6929_ = v_isSharedCheck_6933_;
goto v_resetjp_6927_;
}
v_resetjp_6927_:
{
lean_object* v___x_6931_; 
if (v_isShared_6929_ == 0)
{
v___x_6931_ = v___x_6928_;
goto v_reusejp_6930_;
}
else
{
lean_object* v_reuseFailAlloc_6932_; 
v_reuseFailAlloc_6932_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_6932_, 0, v_a_6926_);
v___x_6931_ = v_reuseFailAlloc_6932_;
goto v_reusejp_6930_;
}
v_reusejp_6930_:
{
return v___x_6931_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4___boxed(lean_object* v_matcherApp_6953_, lean_object* v_useSplitter_6954_, lean_object* v_addEqualities_6955_, lean_object* v_onParams_6956_, lean_object* v_onMotive_6957_, lean_object* v_onAlt_6958_, lean_object* v_onRemaining_6959_, lean_object* v___y_6960_, lean_object* v___y_6961_, lean_object* v___y_6962_, lean_object* v___y_6963_, lean_object* v___y_6964_){
_start:
{
uint8_t v_useSplitter_boxed_6965_; uint8_t v_addEqualities_boxed_6966_; lean_object* v_res_6967_; 
v_useSplitter_boxed_6965_ = lean_unbox(v_useSplitter_6954_);
v_addEqualities_boxed_6966_ = lean_unbox(v_addEqualities_6955_);
v_res_6967_ = l_Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4(v_matcherApp_6953_, v_useSplitter_boxed_6965_, v_addEqualities_boxed_6966_, v_onParams_6956_, v_onMotive_6957_, v_onAlt_6958_, v_onRemaining_6959_, v___y_6960_, v___y_6961_, v___y_6962_, v___y_6963_);
lean_dec(v___y_6963_);
lean_dec_ref(v___y_6962_);
lean_dec(v___y_6961_);
lean_dec_ref(v___y_6960_);
return v_res_6967_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_MatcherApp_inferMatchType(lean_object* v_matcherApp_6973_, lean_object* v_a_6974_, lean_object* v_a_6975_, lean_object* v_a_6976_, lean_object* v_a_6977_){
_start:
{
lean_object* v_toMatcherInfo_6979_; lean_object* v_matcherName_6980_; lean_object* v_matcherLevels_6981_; lean_object* v_params_6982_; lean_object* v_alts_6983_; lean_object* v_remaining_6984_; lean_object* v___f_6985_; lean_object* v___f_6986_; lean_object* v_nExtra_6987_; uint8_t v___x_6988_; lean_object* v___f_6989_; uint8_t v___x_6990_; lean_object* v___x_6991_; lean_object* v___x_6992_; lean_object* v___f_6993_; lean_object* v___x_6994_; 
v_toMatcherInfo_6979_ = lean_ctor_get(v_matcherApp_6973_, 0);
v_matcherName_6980_ = lean_ctor_get(v_matcherApp_6973_, 1);
v_matcherLevels_6981_ = lean_ctor_get(v_matcherApp_6973_, 2);
v_params_6982_ = lean_ctor_get(v_matcherApp_6973_, 3);
v_alts_6983_ = lean_ctor_get(v_matcherApp_6973_, 6);
v_remaining_6984_ = lean_ctor_get(v_matcherApp_6973_, 7);
v___f_6985_ = ((lean_object*)(l_Lean_Meta_MatcherApp_inferMatchType___closed__0));
v___f_6986_ = ((lean_object*)(l_Lean_Meta_MatcherApp_inferMatchType___closed__1));
v_nExtra_6987_ = lean_array_get_size(v_remaining_6984_);
v___x_6988_ = 1;
v___f_6989_ = ((lean_object*)(l_Lean_Meta_MatcherApp_inferMatchType___closed__2));
v___x_6990_ = 0;
v___x_6991_ = lean_box(v___x_6990_);
v___x_6992_ = lean_box(v___x_6988_);
lean_inc_ref(v_matcherLevels_6981_);
lean_inc_ref(v_params_6982_);
lean_inc(v_matcherName_6980_);
lean_inc_ref(v_toMatcherInfo_6979_);
lean_inc_ref(v_matcherApp_6973_);
lean_inc_ref(v_alts_6983_);
v___f_6993_ = lean_alloc_closure((void*)(l_Lean_Meta_MatcherApp_inferMatchType___lam__3___boxed), 16, 9);
lean_closure_set(v___f_6993_, 0, v_nExtra_6987_);
lean_closure_set(v___f_6993_, 1, v___x_6991_);
lean_closure_set(v___f_6993_, 2, v___x_6992_);
lean_closure_set(v___f_6993_, 3, v_alts_6983_);
lean_closure_set(v___f_6993_, 4, v_matcherApp_6973_);
lean_closure_set(v___f_6993_, 5, v_toMatcherInfo_6979_);
lean_closure_set(v___f_6993_, 6, v_matcherName_6980_);
lean_closure_set(v___f_6993_, 7, v_params_6982_);
lean_closure_set(v___f_6993_, 8, v_matcherLevels_6981_);
v___x_6994_ = l_Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4(v_matcherApp_6973_, v___x_6988_, v___x_6990_, v___f_6985_, v___f_6993_, v___f_6989_, v___f_6986_, v_a_6974_, v_a_6975_, v_a_6976_, v_a_6977_);
return v___x_6994_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_MatcherApp_inferMatchType___boxed(lean_object* v_matcherApp_6995_, lean_object* v_a_6996_, lean_object* v_a_6997_, lean_object* v_a_6998_, lean_object* v_a_6999_, lean_object* v_a_7000_){
_start:
{
lean_object* v_res_7001_; 
v_res_7001_ = l_Lean_Meta_MatcherApp_inferMatchType(v_matcherApp_6995_, v_a_6996_, v_a_6997_, v_a_6998_, v_a_6999_);
lean_dec(v_a_6999_);
lean_dec_ref(v_a_6998_);
lean_dec(v_a_6997_);
lean_dec_ref(v_a_6996_);
return v_res_7001_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_MatcherApp_inferMatchType_spec__2(lean_object* v_a_7002_, lean_object* v_a_7003_, lean_object* v_inst_7004_, lean_object* v_R_7005_, lean_object* v_a_7006_, lean_object* v_b_7007_, lean_object* v_c_7008_, lean_object* v___y_7009_, lean_object* v___y_7010_, lean_object* v___y_7011_, lean_object* v___y_7012_){
_start:
{
lean_object* v___x_7014_; 
v___x_7014_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_MatcherApp_inferMatchType_spec__2___redArg(v_a_7002_, v_a_7003_, v_a_7006_, v_b_7007_, v___y_7009_, v___y_7010_, v___y_7011_, v___y_7012_);
return v___x_7014_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_MatcherApp_inferMatchType_spec__2___boxed(lean_object* v_a_7015_, lean_object* v_a_7016_, lean_object* v_inst_7017_, lean_object* v_R_7018_, lean_object* v_a_7019_, lean_object* v_b_7020_, lean_object* v_c_7021_, lean_object* v___y_7022_, lean_object* v___y_7023_, lean_object* v___y_7024_, lean_object* v___y_7025_, lean_object* v___y_7026_){
_start:
{
lean_object* v_res_7027_; 
v_res_7027_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_MatcherApp_inferMatchType_spec__2(v_a_7015_, v_a_7016_, v_inst_7017_, v_R_7018_, v_a_7019_, v_b_7020_, v_c_7021_, v___y_7022_, v___y_7023_, v___y_7024_, v___y_7025_);
lean_dec(v___y_7025_);
lean_dec_ref(v___y_7024_);
lean_dec(v___y_7023_);
lean_dec_ref(v___y_7022_);
return v_res_7027_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_Meta_MatcherApp_inferMatchType_spec__3(lean_object* v_nExtra_7028_, lean_object* v_matcherApp_7029_, lean_object* v_as_7030_, size_t v_sz_7031_, size_t v_i_7032_, lean_object* v_bs_7033_, lean_object* v___y_7034_, lean_object* v___y_7035_, lean_object* v___y_7036_, lean_object* v___y_7037_){
_start:
{
lean_object* v___x_7039_; 
v___x_7039_ = l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_Meta_MatcherApp_inferMatchType_spec__3___redArg(v_nExtra_7028_, v_matcherApp_7029_, v_sz_7031_, v_i_7032_, v_bs_7033_, v___y_7034_, v___y_7035_, v___y_7036_, v___y_7037_);
return v___x_7039_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_Meta_MatcherApp_inferMatchType_spec__3___boxed(lean_object* v_nExtra_7040_, lean_object* v_matcherApp_7041_, lean_object* v_as_7042_, lean_object* v_sz_7043_, lean_object* v_i_7044_, lean_object* v_bs_7045_, lean_object* v___y_7046_, lean_object* v___y_7047_, lean_object* v___y_7048_, lean_object* v___y_7049_, lean_object* v___y_7050_){
_start:
{
size_t v_sz_boxed_7051_; size_t v_i_boxed_7052_; lean_object* v_res_7053_; 
v_sz_boxed_7051_ = lean_unbox_usize(v_sz_7043_);
lean_dec(v_sz_7043_);
v_i_boxed_7052_ = lean_unbox_usize(v_i_7044_);
lean_dec(v_i_7044_);
v_res_7053_ = l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_Meta_MatcherApp_inferMatchType_spec__3(v_nExtra_7040_, v_matcherApp_7041_, v_as_7042_, v_sz_boxed_7051_, v_i_boxed_7052_, v_bs_7045_, v___y_7046_, v___y_7047_, v___y_7048_, v___y_7049_);
lean_dec(v___y_7049_);
lean_dec_ref(v___y_7048_);
lean_dec(v___y_7047_);
lean_dec_ref(v___y_7046_);
lean_dec_ref(v_as_7042_);
return v_res_7053_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_MatcherApp_withUserNames___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__9(lean_object* v_00_u03b1_7054_, lean_object* v_fvars_7055_, lean_object* v_names_7056_, lean_object* v_k_7057_, lean_object* v___y_7058_, lean_object* v___y_7059_, lean_object* v___y_7060_, lean_object* v___y_7061_){
_start:
{
lean_object* v___x_7063_; 
v___x_7063_ = l_Lean_Meta_MatcherApp_withUserNames___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__9___redArg(v_fvars_7055_, v_names_7056_, v_k_7057_, v___y_7058_, v___y_7059_, v___y_7060_, v___y_7061_);
return v___x_7063_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_MatcherApp_withUserNames___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__9___boxed(lean_object* v_00_u03b1_7064_, lean_object* v_fvars_7065_, lean_object* v_names_7066_, lean_object* v_k_7067_, lean_object* v___y_7068_, lean_object* v___y_7069_, lean_object* v___y_7070_, lean_object* v___y_7071_, lean_object* v___y_7072_){
_start:
{
lean_object* v_res_7073_; 
v_res_7073_ = l_Lean_Meta_MatcherApp_withUserNames___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__9(v_00_u03b1_7064_, v_fvars_7065_, v_names_7066_, v_k_7067_, v___y_7068_, v___y_7069_, v___y_7070_, v___y_7071_);
lean_dec(v___y_7071_);
lean_dec_ref(v___y_7070_);
lean_dec(v___y_7069_);
lean_dec_ref(v___y_7068_);
lean_dec_ref(v_names_7066_);
lean_dec_ref(v_fvars_7065_);
return v_res_7073_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Match_MatcherApp_Transform_0__Lean_Meta_MatcherApp_forallAltTelescope_x27___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__13(lean_object* v_00_u03b1_7074_, lean_object* v_origAltType_7075_, lean_object* v_altInfo_7076_, lean_object* v_k_7077_, lean_object* v___y_7078_, lean_object* v___y_7079_, lean_object* v___y_7080_, lean_object* v___y_7081_){
_start:
{
lean_object* v___x_7083_; 
v___x_7083_ = l___private_Lean_Meta_Match_MatcherApp_Transform_0__Lean_Meta_MatcherApp_forallAltTelescope_x27___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__13___redArg(v_origAltType_7075_, v_altInfo_7076_, v_k_7077_, v___y_7078_, v___y_7079_, v___y_7080_, v___y_7081_);
return v___x_7083_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Match_MatcherApp_Transform_0__Lean_Meta_MatcherApp_forallAltTelescope_x27___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__13___boxed(lean_object* v_00_u03b1_7084_, lean_object* v_origAltType_7085_, lean_object* v_altInfo_7086_, lean_object* v_k_7087_, lean_object* v___y_7088_, lean_object* v___y_7089_, lean_object* v___y_7090_, lean_object* v___y_7091_, lean_object* v___y_7092_){
_start:
{
lean_object* v_res_7093_; 
v_res_7093_ = l___private_Lean_Meta_Match_MatcherApp_Transform_0__Lean_Meta_MatcherApp_forallAltTelescope_x27___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__13(v_00_u03b1_7084_, v_origAltType_7085_, v_altInfo_7086_, v_k_7087_, v___y_7088_, v___y_7089_, v___y_7090_, v___y_7091_);
lean_dec(v___y_7091_);
lean_dec_ref(v___y_7090_);
lean_dec(v___y_7089_);
lean_dec_ref(v___y_7088_);
return v_res_7093_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_getMatcherInfo_x3f___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__15(lean_object* v_declName_7094_, lean_object* v___y_7095_, lean_object* v___y_7096_, lean_object* v___y_7097_, lean_object* v___y_7098_){
_start:
{
lean_object* v___x_7100_; 
v___x_7100_ = l_Lean_Meta_getMatcherInfo_x3f___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__15___redArg(v_declName_7094_, v___y_7098_);
return v___x_7100_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_getMatcherInfo_x3f___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__15___boxed(lean_object* v_declName_7101_, lean_object* v___y_7102_, lean_object* v___y_7103_, lean_object* v___y_7104_, lean_object* v___y_7105_, lean_object* v___y_7106_){
_start:
{
lean_object* v_res_7107_; 
v_res_7107_ = l_Lean_Meta_getMatcherInfo_x3f___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__15(v_declName_7101_, v___y_7102_, v___y_7103_, v___y_7104_, v___y_7105_);
lean_dec(v___y_7105_);
lean_dec_ref(v___y_7104_);
lean_dec(v___y_7103_);
lean_dec_ref(v___y_7102_);
return v_res_7107_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__5(size_t v_sz_7108_, size_t v_i_7109_, lean_object* v_bs_7110_, lean_object* v___y_7111_, lean_object* v___y_7112_, lean_object* v___y_7113_, lean_object* v___y_7114_){
_start:
{
lean_object* v___x_7116_; 
v___x_7116_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__5___redArg(v_sz_7108_, v_i_7109_, v_bs_7110_, v___y_7111_, v___y_7113_, v___y_7114_);
return v___x_7116_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__5___boxed(lean_object* v_sz_7117_, lean_object* v_i_7118_, lean_object* v_bs_7119_, lean_object* v___y_7120_, lean_object* v___y_7121_, lean_object* v___y_7122_, lean_object* v___y_7123_, lean_object* v___y_7124_){
_start:
{
size_t v_sz_boxed_7125_; size_t v_i_boxed_7126_; lean_object* v_res_7127_; 
v_sz_boxed_7125_ = lean_unbox_usize(v_sz_7117_);
lean_dec(v_sz_7117_);
v_i_boxed_7126_ = lean_unbox_usize(v_i_7118_);
lean_dec(v_i_7118_);
v_res_7127_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__5(v_sz_boxed_7125_, v_i_boxed_7126_, v_bs_7119_, v___y_7120_, v___y_7121_, v___y_7122_, v___y_7123_);
lean_dec(v___y_7123_);
lean_dec_ref(v___y_7122_);
lean_dec(v___y_7121_);
lean_dec_ref(v___y_7120_);
return v_res_7127_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__10(lean_object* v_upperBound_7128_, lean_object* v_onAlt_7129_, lean_object* v_extraEqualities_7130_, lean_object* v_inst_7131_, lean_object* v_R_7132_, lean_object* v_a_7133_, lean_object* v_b_7134_, lean_object* v_c_7135_, lean_object* v___y_7136_, lean_object* v___y_7137_, lean_object* v___y_7138_, lean_object* v___y_7139_){
_start:
{
lean_object* v___x_7141_; 
v___x_7141_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__10___redArg(v_upperBound_7128_, v_onAlt_7129_, v_extraEqualities_7130_, v_a_7133_, v_b_7134_, v___y_7136_, v___y_7137_, v___y_7138_, v___y_7139_);
return v___x_7141_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__10___boxed(lean_object* v_upperBound_7142_, lean_object* v_onAlt_7143_, lean_object* v_extraEqualities_7144_, lean_object* v_inst_7145_, lean_object* v_R_7146_, lean_object* v_a_7147_, lean_object* v_b_7148_, lean_object* v_c_7149_, lean_object* v___y_7150_, lean_object* v___y_7151_, lean_object* v___y_7152_, lean_object* v___y_7153_, lean_object* v___y_7154_){
_start:
{
lean_object* v_res_7155_; 
v_res_7155_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__10(v_upperBound_7142_, v_onAlt_7143_, v_extraEqualities_7144_, v_inst_7145_, v_R_7146_, v_a_7147_, v_b_7148_, v_c_7149_, v___y_7150_, v___y_7151_, v___y_7152_, v___y_7153_);
lean_dec(v___y_7153_);
lean_dec_ref(v___y_7152_);
lean_dec(v___y_7151_);
lean_dec_ref(v___y_7150_);
lean_dec(v_upperBound_7142_);
return v_res_7155_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__14(lean_object* v_upperBound_7156_, lean_object* v_onAlt_7157_, uint8_t v_useSplitter_7158_, lean_object* v_extraEqualities_7159_, lean_object* v_numDiscrEqs_7160_, lean_object* v_inst_7161_, lean_object* v_R_7162_, lean_object* v_a_7163_, lean_object* v_b_7164_, lean_object* v_c_7165_, lean_object* v___y_7166_, lean_object* v___y_7167_, lean_object* v___y_7168_, lean_object* v___y_7169_){
_start:
{
lean_object* v___x_7171_; 
v___x_7171_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__14___redArg(v_upperBound_7156_, v_onAlt_7157_, v_useSplitter_7158_, v_extraEqualities_7159_, v_numDiscrEqs_7160_, v_a_7163_, v_b_7164_, v___y_7166_, v___y_7167_, v___y_7168_, v___y_7169_);
return v___x_7171_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__14___boxed(lean_object* v_upperBound_7172_, lean_object* v_onAlt_7173_, lean_object* v_useSplitter_7174_, lean_object* v_extraEqualities_7175_, lean_object* v_numDiscrEqs_7176_, lean_object* v_inst_7177_, lean_object* v_R_7178_, lean_object* v_a_7179_, lean_object* v_b_7180_, lean_object* v_c_7181_, lean_object* v___y_7182_, lean_object* v___y_7183_, lean_object* v___y_7184_, lean_object* v___y_7185_, lean_object* v___y_7186_){
_start:
{
uint8_t v_useSplitter_boxed_7187_; lean_object* v_res_7188_; 
v_useSplitter_boxed_7187_ = lean_unbox(v_useSplitter_7174_);
v_res_7188_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__14(v_upperBound_7172_, v_onAlt_7173_, v_useSplitter_boxed_7187_, v_extraEqualities_7175_, v_numDiscrEqs_7176_, v_inst_7177_, v_R_7178_, v_a_7179_, v_b_7180_, v_c_7181_, v___y_7182_, v___y_7183_, v___y_7184_, v___y_7185_);
lean_dec(v___y_7185_);
lean_dec_ref(v___y_7184_);
lean_dec(v___y_7183_);
lean_dec_ref(v___y_7182_);
lean_dec(v_upperBound_7172_);
return v_res_7188_;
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
