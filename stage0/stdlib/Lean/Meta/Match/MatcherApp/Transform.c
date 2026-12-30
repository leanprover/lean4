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
lean_object* l_Lean_Meta_whnfForall(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_array_push(lean_object*, lean_object*);
lean_object* l_Lean_Meta_mkLambdaFVars(lean_object*, lean_object*, uint8_t, uint8_t, uint8_t, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_isExprDefEq(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_withLocalDeclNoLocalInstanceUpdate___redArg(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_stringToMessageData(lean_object*);
lean_object* l_Lean_Environment_setRecordingDeps(lean_object*, uint8_t);
lean_object* l_Lean_Meta_instantiateForall(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
lean_object* l___private_Lean_Meta_Basic_0__Lean_Meta_forallTelescopeReducingAux(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_nat_add(lean_object*, lean_object*);
lean_object* l___private_Lean_Meta_Basic_0__Lean_Meta_forallTelescopeReducingAuxAux(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_array_to_list(lean_object*);
lean_object* l_Lean_mkConst(lean_object*, lean_object*);
lean_object* l_Lean_mkAppN(lean_object*, lean_object*);
lean_object* l_Lean_Expr_app___override(lean_object*, lean_object*);
lean_object* l_Lean_Meta_isTypeCorrect(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_array_get_borrowed(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_kabstract(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_expr_instantiate1(lean_object*, lean_object*);
lean_object* l_Lean_Meta_mkEq(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_array_set(lean_object*, lean_object*, lean_object*);
lean_object* l___private_Lean_Meta_Basic_0__Lean_Meta_lambdaTelescopeImp(lean_object*, lean_object*, uint8_t, uint8_t, uint8_t, uint8_t, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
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
lean_object* l_Lean_FVarId_getUserName___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_instantiateLambda(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
lean_object* l_Lean_Meta_mkEqRefl(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_mkHEqRefl(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_isCasesOnRecursor(lean_object*, lean_object*);
lean_object* l_Lean_mkArrow(lean_object*, lean_object*, lean_object*, lean_object*);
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
lean_object* l_Lean_Meta_mapErrorImp___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_mkPanicMessageWithDecl(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_panic___redArg(lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr2(lean_object*, lean_object*);
lean_object* l_Lean_Meta_mkAppM___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_instantiateForall___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_Match_forallAltVarsTelescope___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_array_mk(lean_object*);
lean_object* l_Lean_Meta_Match_getSplitter___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
lean_object* l_Lean_Meta_Match_getSplitter(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_mkAppM(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_isProof(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_mkEqHEq(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00WellFounded_opaqueFix_u2083___at___00Lean_Meta_MatcherApp_inferMatchType_spec__2_spec__3___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00WellFounded_opaqueFix_u2083___at___00Lean_Meta_MatcherApp_inferMatchType_spec__2_spec__3___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__7(lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l_panic___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__13(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_panic___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__13___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_panic___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__12(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_panic___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__12___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__15___redArg___lam__5(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__15___redArg___lam__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__15___redArg___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__15___redArg___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__15___redArg___lam__2(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__15___redArg___lam__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__15___redArg___lam__3(lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__15___redArg___lam__3___boxed(lean_object**);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__15___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__15___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Match_MatcherApp_Transform_0__Lean_Meta_MatcherApp_forallAltTelescope_x27___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__14___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Match_MatcherApp_Transform_0__Lean_Meta_MatcherApp_forallAltTelescope_x27___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__14___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Match_MatcherApp_Transform_0__Lean_Meta_MatcherApp_forallAltTelescope_x27___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__14___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Match_MatcherApp_Transform_0__Lean_Meta_MatcherApp_forallAltTelescope_x27___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__14___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__15___redArg___lam__4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__15___redArg___lam__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__15___redArg(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__15___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__8(uint8_t, uint8_t, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__8___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4___lam__3(lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4___lam__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__9(lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__9___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__11___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__11___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__11___redArg___lam__5(lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__11___redArg___lam__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__6___redArg(size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__6___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__11___redArg___lam__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__11___redArg___lam__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__11___redArg___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__11___redArg___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_MatcherApp_withUserNames___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__10___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_MatcherApp_withUserNames___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__10___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__11___redArg___lam__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__11___redArg___lam__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__11___redArg___lam__4(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__11___redArg___lam__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__11___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__11___redArg___lam__3___boxed, .m_arity = 7, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__11___redArg___closed__0 = (const lean_object*)&l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__11___redArg___closed__0_value;
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__11___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__11___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_getMatcherInfo_x3f___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__16___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_getMatcherInfo_x3f___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__16___redArg___boxed(lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l_Lean_Meta_MatcherApp_withUserNames___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__10(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_MatcherApp_withUserNames___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__10___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Match_MatcherApp_Transform_0__Lean_Meta_MatcherApp_forallAltTelescope_x27___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__14(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Match_MatcherApp_Transform_0__Lean_Meta_MatcherApp_forallAltTelescope_x27___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__14___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_getMatcherInfo_x3f___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__16(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_getMatcherInfo_x3f___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__16___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00WellFounded_opaqueFix_u2083___at___00Lean_Meta_MatcherApp_inferMatchType_spec__2_spec__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00WellFounded_opaqueFix_u2083___at___00Lean_Meta_MatcherApp_inferMatchType_spec__2_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__6(size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__6___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__11(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__11___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__15(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__15___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
if (lean_ptr_tag(v___x_32_) == 0)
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
if (lean_ptr_tag(v___x_119_) == 0)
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
if (lean_ptr_tag(v___x_100_) == 0)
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
uint8_t v___x_3194__boxed_142_; uint8_t v_refined_boxed_143_; lean_object* v_res_144_; 
v___x_3194__boxed_142_ = lean_unbox(v___x_132_);
v_refined_boxed_143_ = lean_unbox(v_refined_133_);
v_res_144_ = l___private_Lean_Meta_Match_MatcherApp_Transform_0__Lean_Meta_MatcherApp_updateAlts___lam__0(v_xs_130_, v_alt_131_, v___x_3194__boxed_142_, v_refined_boxed_143_, v_unrefinedArgType_134_, v_binderType_135_, v_x_136_, v___y_137_, v___y_138_, v___y_139_, v___y_140_);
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
v___x_161_ = lean_alloc_ctor(4, 2, 0);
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
v___x_275_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_275_, 0, v___x_274_);
v___x_276_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_276_, 0, v___x_272_);
lean_ctor_set(v___x_276_, 1, v___x_275_);
v___x_277_ = lean_obj_once(&l___private_Lean_Meta_Match_MatcherApp_Transform_0__Lean_Meta_MatcherApp_updateAlts___lam__1___closed__7, &l___private_Lean_Meta_Match_MatcherApp_Transform_0__Lean_Meta_MatcherApp_updateAlts___lam__1___closed__7_once, _init_l___private_Lean_Meta_Match_MatcherApp_Transform_0__Lean_Meta_MatcherApp_updateAlts___lam__1___closed__7);
v___x_278_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_278_, 0, v___x_276_);
lean_ctor_set(v___x_278_, 1, v___x_277_);
v___x_279_ = l_Lean_throwError___at___00__private_Lean_Meta_Match_MatcherApp_Transform_0__Lean_Meta_MatcherApp_updateAlts_spec__0___redArg(v___x_278_, v___y_213_, v___y_214_, v___y_215_, v___y_216_);
if (lean_ptr_tag(v___x_279_) == 0)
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
if (lean_ptr_tag(v___x_224_) == 0)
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
if (lean_ptr_tag(v___x_244_) == 0)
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
if (lean_ptr_tag(v___x_253_) == 0)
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
uint8_t v___x_3370__boxed_300_; uint8_t v_refined_boxed_301_; lean_object* v_res_302_; 
v___x_3370__boxed_300_ = lean_unbox(v___x_288_);
v_refined_boxed_301_ = lean_unbox(v_refined_289_);
v_res_302_ = l___private_Lean_Meta_Match_MatcherApp_Transform_0__Lean_Meta_MatcherApp_updateAlts___lam__1(v___x_3370__boxed_300_, v_refined_boxed_301_, v_unrefinedArgType_290_, v_binderType_291_, v_numParams_292_, v_xs_293_, v_alt_294_, v___y_295_, v___y_296_, v___y_297_, v___y_298_);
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
if (lean_ptr_tag(v___x_325_) == 0)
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
if (lean_ptr_tag(v___x_333_) == 0)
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
if (lean_ptr_tag(v___x_402_) == 0)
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
LEAN_EXPORT lean_object* l_Lean_Meta_MatcherApp_addArg___lam__0(lean_object* v_matcherApp_499_, lean_object* v_e_500_, lean_object* v_discrs_501_, lean_object* v_toMatcherInfo_502_, lean_object* v_matcherName_503_, lean_object* v_alts_504_, lean_object* v_params_505_, lean_object* v_remaining_506_, lean_object* v_matcherLevels_507_, lean_object* v_motiveArgs_508_, lean_object* v_motiveBody_509_, lean_object* v___y_510_, lean_object* v___y_511_, lean_object* v___y_512_, lean_object* v___y_513_){
_start:
{
lean_object* v___y_516_; lean_object* v___y_517_; lean_object* v___y_518_; uint8_t v___y_519_; lean_object* v___y_520_; lean_object* v___y_521_; lean_object* v___y_522_; lean_object* v___y_523_; lean_object* v___y_524_; lean_object* v___y_525_; lean_object* v___y_526_; lean_object* v___y_527_; lean_object* v___y_528_; lean_object* v___y_529_; lean_object* v___y_530_; lean_object* v___y_566_; lean_object* v___y_567_; lean_object* v___y_568_; lean_object* v___y_569_; lean_object* v___y_570_; lean_object* v___y_571_; lean_object* v___y_572_; lean_object* v___y_573_; lean_object* v_matcherLevels_574_; lean_object* v___y_575_; lean_object* v___y_576_; lean_object* v___y_577_; lean_object* v___y_578_; lean_object* v___y_619_; lean_object* v___y_620_; lean_object* v___y_621_; lean_object* v___y_622_; lean_object* v___x_659_; lean_object* v___x_660_; uint8_t v___x_661_; 
v___x_659_ = lean_array_get_size(v_motiveArgs_508_);
v___x_660_ = lean_array_get_size(v_discrs_501_);
v___x_661_ = lean_nat_dec_eq(v___x_659_, v___x_660_);
if (v___x_661_ == 0)
{
lean_object* v___x_662_; lean_object* v___x_663_; lean_object* v___x_664_; lean_object* v___x_665_; lean_object* v___x_666_; lean_object* v___x_667_; lean_object* v___x_668_; lean_object* v___x_669_; lean_object* v_a_670_; lean_object* v___x_672_; uint8_t v_isShared_673_; uint8_t v_isSharedCheck_677_; 
lean_dec_ref(v_motiveBody_509_);
lean_dec_ref(v_matcherLevels_507_);
lean_dec_ref(v_params_505_);
lean_dec_ref(v_alts_504_);
lean_dec(v_matcherName_503_);
lean_dec_ref(v_toMatcherInfo_502_);
lean_dec_ref(v_discrs_501_);
lean_dec_ref(v_e_500_);
lean_dec_ref(v_matcherApp_499_);
v___x_662_ = lean_obj_once(&l_Lean_Meta_MatcherApp_addArg___lam__0___closed__3, &l_Lean_Meta_MatcherApp_addArg___lam__0___closed__3_once, _init_l_Lean_Meta_MatcherApp_addArg___lam__0___closed__3);
v___x_663_ = l_Nat_reprFast(v___x_660_);
v___x_664_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_664_, 0, v___x_663_);
v___x_665_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_665_, 0, v___x_664_);
v___x_666_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_666_, 0, v___x_662_);
lean_ctor_set(v___x_666_, 1, v___x_665_);
v___x_667_ = lean_obj_once(&l_Lean_Meta_MatcherApp_addArg___lam__0___closed__5, &l_Lean_Meta_MatcherApp_addArg___lam__0___closed__5_once, _init_l_Lean_Meta_MatcherApp_addArg___lam__0___closed__5);
v___x_668_ = lean_alloc_ctor(8, 2, 0);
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
v___x_531_ = lean_infer_type(v___y_525_, v___y_527_, v___y_528_, v___y_529_, v___y_530_);
if (lean_ptr_tag(v___x_531_) == 0)
{
lean_object* v_a_532_; lean_object* v___x_533_; lean_object* v___x_534_; lean_object* v___x_535_; 
v_a_532_ = lean_ctor_get(v___x_531_, 0);
lean_inc(v_a_532_);
lean_dec_ref_known(v___x_531_, 1);
v___x_533_ = l_Lean_Meta_MatcherApp_altNumParams(v_matcherApp_499_);
v___x_534_ = lean_unsigned_to_nat(0u);
v___x_535_ = l___private_Lean_Meta_Match_MatcherApp_Transform_0__Lean_Meta_MatcherApp_updateAlts(v___y_518_, v_a_532_, v___x_533_, v___y_517_, v___y_519_, v___x_534_, v___y_527_, v___y_528_, v___y_529_, v___y_530_);
lean_dec_ref(v___x_533_);
if (lean_ptr_tag(v___x_535_) == 0)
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
v___x_543_ = l_Array_append___redArg(v___x_542_, v___y_522_);
v___x_544_ = lean_alloc_ctor(0, 8, 0);
lean_ctor_set(v___x_544_, 0, v___y_526_);
lean_ctor_set(v___x_544_, 1, v___y_516_);
lean_ctor_set(v___x_544_, 2, v___y_521_);
lean_ctor_set(v___x_544_, 3, v___y_520_);
lean_ctor_set(v___x_544_, 4, v___y_524_);
lean_ctor_set(v___x_544_, 5, v___y_523_);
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
lean_dec_ref(v___y_526_);
lean_dec_ref(v___y_524_);
lean_dec_ref(v___y_523_);
lean_dec_ref(v___y_521_);
lean_dec_ref(v___y_520_);
lean_dec(v___y_516_);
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
lean_dec_ref(v___y_526_);
lean_dec_ref(v___y_524_);
lean_dec_ref(v___y_523_);
lean_dec_ref(v___y_521_);
lean_dec_ref(v___y_520_);
lean_dec_ref(v___y_518_);
lean_dec_ref(v___y_517_);
lean_dec(v___y_516_);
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
v___x_582_ = l_Lean_Meta_mkLambdaFVars(v_motiveArgs_508_, v___y_570_, v___x_579_, v___x_580_, v___x_579_, v___x_580_, v___x_581_, v___y_575_, v___y_576_, v___y_577_, v___y_578_);
if (lean_ptr_tag(v___x_582_) == 0)
{
lean_object* v_a_583_; lean_object* v___x_584_; lean_object* v___x_585_; lean_object* v___x_586_; lean_object* v___x_587_; lean_object* v___x_588_; lean_object* v___x_589_; 
v_a_583_ = lean_ctor_get(v___x_582_, 0);
lean_inc_n(v_a_583_, 2);
lean_dec_ref_known(v___x_582_, 1);
lean_inc_ref(v_matcherLevels_574_);
v___x_584_ = lean_array_to_list(v_matcherLevels_574_);
lean_inc(v___y_566_);
v___x_585_ = l_Lean_mkConst(v___y_566_, v___x_584_);
v___x_586_ = l_Lean_mkAppN(v___x_585_, v___y_569_);
v___x_587_ = l_Lean_Expr_app___override(v___x_586_, v_a_583_);
v___x_588_ = l_Lean_mkAppN(v___x_587_, v___y_572_);
lean_inc_ref(v___x_588_);
v___x_589_ = l_Lean_Meta_isTypeCorrect(v___x_588_, v___y_575_, v___y_576_, v___y_577_, v___y_578_);
if (lean_ptr_tag(v___x_589_) == 0)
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
lean_dec_ref(v___y_573_);
lean_dec_ref(v___y_572_);
lean_dec_ref(v___y_569_);
lean_dec_ref(v___y_568_);
lean_dec_ref(v___y_567_);
lean_dec(v___y_566_);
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
v___y_517_ = v___y_568_;
v___y_518_ = v___y_567_;
v___y_519_ = v___x_579_;
v___y_520_ = v___y_569_;
v___y_521_ = v_matcherLevels_574_;
v___y_522_ = v___y_571_;
v___y_523_ = v___y_572_;
v___y_524_ = v_a_583_;
v___y_525_ = v___x_588_;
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
lean_dec_ref(v___y_573_);
lean_dec_ref(v___y_572_);
lean_dec_ref(v___y_569_);
lean_dec_ref(v___y_568_);
lean_dec_ref(v___y_567_);
lean_dec(v___y_566_);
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
lean_dec_ref(v___y_573_);
lean_dec_ref(v___y_572_);
lean_dec_ref(v___y_569_);
lean_dec_ref(v___y_568_);
lean_dec_ref(v___y_567_);
lean_dec(v___y_566_);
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
lean_inc_ref(v_e_500_);
v___x_623_ = lean_infer_type(v_e_500_, v___y_619_, v___y_620_, v___y_621_, v___y_622_);
if (lean_ptr_tag(v___x_623_) == 0)
{
lean_object* v_a_624_; lean_object* v___x_625_; lean_object* v___x_626_; lean_object* v___x_627_; 
v_a_624_ = lean_ctor_get(v___x_623_, 0);
lean_inc_n(v_a_624_, 2);
lean_dec_ref_known(v___x_623_, 1);
v___x_625_ = lean_array_get_size(v_discrs_501_);
v___x_626_ = l_Nat_foldRev___at___00Lean_Meta_MatcherApp_addArg_spec__0(v_discrs_501_, v_motiveArgs_508_, v___x_625_, v_a_624_);
v___x_627_ = l_Lean_mkArrow(v___x_626_, v_motiveBody_509_, v___y_621_, v___y_622_);
if (lean_ptr_tag(v___x_627_) == 0)
{
lean_object* v_uElimPos_x3f_628_; 
v_uElimPos_x3f_628_ = lean_ctor_get(v_toMatcherInfo_502_, 3);
if (!lean_is_scalar(v_uElimPos_x3f_628_))
{
lean_object* v_a_630_; lean_object* v_val_631_; lean_object* v___x_632_; 
v_a_630_ = lean_ctor_get(v___x_627_, 0);
lean_inc_n(v_a_630_, 2);
lean_dec_ref_known(v___x_627_, 1);
v_val_631_ = lean_ctor_get(v_uElimPos_x3f_628_, 0);
v___x_632_ = l_Lean_Meta_getLevel(v_a_630_, v___y_619_, v___y_620_, v___y_621_, v___y_622_);
if (lean_ptr_tag(v___x_632_) == 0)
{
lean_object* v_a_633_; lean_object* v___x_634_; 
v_a_633_ = lean_ctor_get(v___x_632_, 0);
lean_inc(v_a_633_);
lean_dec_ref_known(v___x_632_, 1);
v___x_634_ = lean_array_set(v_matcherLevels_507_, v_val_631_, v_a_633_);
v___y_566_ = v_matcherName_503_;
v___y_567_ = v_a_624_;
v___y_568_ = v_alts_504_;
v___y_569_ = v_params_505_;
v___y_570_ = v_a_630_;
v___y_571_ = v_remaining_506_;
v___y_572_ = v_discrs_501_;
v___y_573_ = v_toMatcherInfo_502_;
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
lean_dec_ref(v_params_505_);
lean_dec_ref(v_alts_504_);
lean_dec(v_matcherName_503_);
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
else
{
lean_object* v_a_629_; 
v_a_629_ = lean_ctor_get(v___x_627_, 0);
lean_inc(v_a_629_);
lean_dec_ref_known(v___x_627_, 1);
v___y_566_ = v_matcherName_503_;
v___y_567_ = v_a_624_;
v___y_568_ = v_alts_504_;
v___y_569_ = v_params_505_;
v___y_570_ = v_a_629_;
v___y_571_ = v_remaining_506_;
v___y_572_ = v_discrs_501_;
v___y_573_ = v_toMatcherInfo_502_;
v_matcherLevels_574_ = v_matcherLevels_507_;
v___y_575_ = v___y_619_;
v___y_576_ = v___y_620_;
v___y_577_ = v___y_621_;
v___y_578_ = v___y_622_;
goto v___jp_565_;
}
}
else
{
lean_object* v_a_643_; lean_object* v___x_645_; uint8_t v_isShared_646_; uint8_t v_isSharedCheck_650_; 
lean_dec(v_a_624_);
lean_dec_ref(v_matcherLevels_507_);
lean_dec_ref(v_params_505_);
lean_dec_ref(v_alts_504_);
lean_dec(v_matcherName_503_);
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
lean_dec_ref(v_params_505_);
lean_dec_ref(v_alts_504_);
lean_dec(v_matcherName_503_);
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
LEAN_EXPORT lean_object* l_Lean_Meta_MatcherApp_addArg___lam__0___boxed(lean_object* v_matcherApp_678_, lean_object* v_e_679_, lean_object* v_discrs_680_, lean_object* v_toMatcherInfo_681_, lean_object* v_matcherName_682_, lean_object* v_alts_683_, lean_object* v_params_684_, lean_object* v_remaining_685_, lean_object* v_matcherLevels_686_, lean_object* v_motiveArgs_687_, lean_object* v_motiveBody_688_, lean_object* v___y_689_, lean_object* v___y_690_, lean_object* v___y_691_, lean_object* v___y_692_, lean_object* v___y_693_){
_start:
{
lean_object* v_res_694_; 
v_res_694_ = l_Lean_Meta_MatcherApp_addArg___lam__0(v_matcherApp_678_, v_e_679_, v_discrs_680_, v_toMatcherInfo_681_, v_matcherName_682_, v_alts_683_, v_params_684_, v_remaining_685_, v_matcherLevels_686_, v_motiveArgs_687_, v_motiveBody_688_, v___y_689_, v___y_690_, v___y_691_, v___y_692_);
lean_dec(v___y_692_);
lean_dec_ref(v___y_691_);
lean_dec(v___y_690_);
lean_dec_ref(v___y_689_);
lean_dec_ref(v_motiveArgs_687_);
lean_dec_ref(v_remaining_685_);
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
lean_closure_set(v___f_710_, 4, v_matcherName_703_);
lean_closure_set(v___f_710_, 5, v_alts_708_);
lean_closure_set(v___f_710_, 6, v_params_705_);
lean_closure_set(v___f_710_, 7, v_remaining_709_);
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
if (lean_ptr_tag(v___x_728_) == 0)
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
if (lean_ptr_tag(v___x_774_) == 0)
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
if (lean_ptr_tag(v___x_841_) == 0)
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
v___x_902_ = lean_infer_type(v_v_899_, v___y_892_, v___y_893_, v___y_894_, v___y_895_);
if (lean_ptr_tag(v___x_902_) == 0)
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
v___x_954_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_954_, 0, v___x_953_);
v___x_955_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_955_, 0, v___x_951_);
lean_ctor_set(v___x_955_, 1, v___x_954_);
v___x_956_ = lean_obj_once(&l_Lean_Meta_MatcherApp_addArg___lam__0___closed__5, &l_Lean_Meta_MatcherApp_addArg___lam__0___closed__5_once, _init_l_Lean_Meta_MatcherApp_addArg___lam__0___closed__5);
v___x_957_ = lean_alloc_ctor(8, 2, 0);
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
uint8_t v___x_3569__boxed_978_; uint8_t v___x_3570__boxed_979_; uint8_t v___x_3571__boxed_980_; lean_object* v_res_981_; 
v___x_3569__boxed_978_ = lean_unbox(v___x_967_);
v___x_3570__boxed_979_ = lean_unbox(v___x_968_);
v___x_3571__boxed_980_ = lean_unbox(v___x_969_);
v_res_981_ = l_Array_zipWithMAux___at___00Lean_Meta_MatcherApp_refineThrough_spec__3___lam__0(v___x_3569__boxed_978_, v___x_3570__boxed_979_, v___x_3571__boxed_980_, v_a_970_, v_fvs_971_, v_body_972_, v___y_973_, v___y_974_, v___y_975_, v___y_976_);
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
if (lean_ptr_tag(v___x_1006_) == 0)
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
if (lean_ptr_tag(v___x_1042_) == 0)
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
if (lean_ptr_tag(v___x_1075_) == 0)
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
LEAN_EXPORT lean_object* l_Lean_Meta_MatcherApp_refineThrough___lam__1(lean_object* v___f_1095_, lean_object* v_discrs_1096_, lean_object* v_e_1097_, lean_object* v_toMatcherInfo_1098_, lean_object* v_matcherName_1099_, lean_object* v_params_1100_, lean_object* v_matcherLevels_1101_, lean_object* v_motiveArgs_1102_, lean_object* v___motiveBody_1103_, lean_object* v___y_1104_, lean_object* v___y_1105_, lean_object* v___y_1106_, lean_object* v___y_1107_){
_start:
{
lean_object* v___y_1110_; uint8_t v___y_1111_; lean_object* v___y_1112_; lean_object* v___y_1113_; lean_object* v___y_1114_; lean_object* v___y_1115_; lean_object* v___y_1116_; lean_object* v___y_1129_; lean_object* v___y_1130_; lean_object* v___y_1131_; lean_object* v___y_1132_; lean_object* v_matcherLevels_1133_; lean_object* v___y_1134_; lean_object* v___y_1135_; lean_object* v___y_1136_; lean_object* v___y_1137_; lean_object* v___y_1178_; lean_object* v___y_1179_; lean_object* v___y_1180_; lean_object* v___y_1181_; lean_object* v___x_1208_; lean_object* v___x_1209_; uint8_t v___x_1210_; 
v___x_1208_ = lean_array_get_size(v_motiveArgs_1102_);
v___x_1209_ = lean_array_get_size(v_discrs_1096_);
v___x_1210_ = lean_nat_dec_eq(v___x_1208_, v___x_1209_);
if (v___x_1210_ == 0)
{
lean_object* v___x_1211_; lean_object* v___x_1212_; lean_object* v___x_1213_; lean_object* v___x_1214_; lean_object* v___x_1215_; lean_object* v___x_1216_; lean_object* v___x_1217_; lean_object* v___x_1218_; lean_object* v_a_1219_; lean_object* v___x_1221_; uint8_t v_isShared_1222_; uint8_t v_isSharedCheck_1226_; 
lean_dec_ref(v_matcherLevels_1101_);
lean_dec(v_matcherName_1099_);
lean_dec_ref(v_e_1097_);
lean_dec_ref(v___f_1095_);
v___x_1211_ = lean_obj_once(&l_Lean_Meta_MatcherApp_refineThrough___lam__1___closed__3, &l_Lean_Meta_MatcherApp_refineThrough___lam__1___closed__3_once, _init_l_Lean_Meta_MatcherApp_refineThrough___lam__1___closed__3);
v___x_1212_ = l_Nat_reprFast(v___x_1209_);
v___x_1213_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_1213_, 0, v___x_1212_);
v___x_1214_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1214_, 0, v___x_1213_);
v___x_1215_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1215_, 0, v___x_1211_);
lean_ctor_set(v___x_1215_, 1, v___x_1214_);
v___x_1216_ = lean_obj_once(&l_Lean_Meta_MatcherApp_addArg___lam__0___closed__5, &l_Lean_Meta_MatcherApp_addArg___lam__0___closed__5_once, _init_l_Lean_Meta_MatcherApp_addArg___lam__0___closed__5);
v___x_1217_ = lean_alloc_ctor(8, 2, 0);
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
v___x_1117_ = lean_infer_type(v___y_1112_, v___y_1113_, v___y_1114_, v___y_1115_, v___y_1116_);
if (lean_ptr_tag(v___x_1117_) == 0)
{
lean_object* v_a_1118_; lean_object* v___x_1119_; 
v_a_1118_ = lean_ctor_get(v___x_1117_, 0);
lean_inc(v_a_1118_);
lean_dec_ref_known(v___x_1117_, 1);
v___x_1119_ = l_Lean_Meta_forallTelescope___at___00Lean_Meta_MatcherApp_refineThrough_spec__4___redArg(v_a_1118_, v___y_1110_, v___y_1111_, v___y_1113_, v___y_1114_, v___y_1115_, v___y_1116_);
return v___x_1119_;
}
else
{
lean_object* v_a_1120_; lean_object* v___x_1122_; uint8_t v_isShared_1123_; uint8_t v_isSharedCheck_1127_; 
lean_dec_ref(v___y_1110_);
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
v___x_1141_ = l_Lean_Meta_mkLambdaFVars(v_motiveArgs_1102_, v___y_1129_, v___x_1138_, v___x_1139_, v___x_1138_, v___x_1139_, v___x_1140_, v___y_1134_, v___y_1135_, v___y_1136_, v___y_1137_);
if (lean_ptr_tag(v___x_1141_) == 0)
{
lean_object* v_a_1142_; lean_object* v___x_1143_; lean_object* v___x_1144_; lean_object* v___x_1145_; lean_object* v___x_1146_; lean_object* v___x_1147_; lean_object* v___x_1148_; 
v_a_1142_ = lean_ctor_get(v___x_1141_, 0);
lean_inc(v_a_1142_);
lean_dec_ref_known(v___x_1141_, 1);
v___x_1143_ = lean_array_to_list(v_matcherLevels_1133_);
v___x_1144_ = l_Lean_mkConst(v___y_1130_, v___x_1143_);
v___x_1145_ = l_Lean_mkAppN(v___x_1144_, v___y_1132_);
v___x_1146_ = l_Lean_Expr_app___override(v___x_1145_, v_a_1142_);
v___x_1147_ = l_Lean_mkAppN(v___x_1146_, v___y_1131_);
lean_inc_ref(v___x_1147_);
v___x_1148_ = l_Lean_Meta_isTypeCorrect(v___x_1147_, v___y_1134_, v___y_1135_, v___y_1136_, v___y_1137_);
if (lean_ptr_tag(v___x_1148_) == 0)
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
v___y_1110_ = v___f_1095_;
v___y_1111_ = v___x_1138_;
v___y_1112_ = v___x_1147_;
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
if (lean_ptr_tag(v___x_1183_) == 0)
{
lean_object* v_a_1184_; lean_object* v___x_1185_; 
v_a_1184_ = lean_ctor_get(v___x_1183_, 0);
lean_inc_n(v_a_1184_, 2);
lean_dec_ref_known(v___x_1183_, 1);
v___x_1185_ = l_Lean_Meta_mkEq(v_a_1184_, v_a_1184_, v___y_1178_, v___y_1179_, v___y_1180_, v___y_1181_);
if (lean_ptr_tag(v___x_1185_) == 0)
{
lean_object* v_uElimPos_x3f_1186_; 
v_uElimPos_x3f_1186_ = lean_ctor_get(v_toMatcherInfo_1098_, 3);
if (!lean_is_scalar(v_uElimPos_x3f_1186_))
{
lean_object* v_a_1188_; lean_object* v_val_1189_; lean_object* v___x_1190_; lean_object* v___x_1191_; 
v_a_1188_ = lean_ctor_get(v___x_1185_, 0);
lean_inc(v_a_1188_);
lean_dec_ref_known(v___x_1185_, 1);
v_val_1189_ = lean_ctor_get(v_uElimPos_x3f_1186_, 0);
v___x_1190_ = lean_box(0);
v___x_1191_ = lean_array_set(v_matcherLevels_1101_, v_val_1189_, v___x_1190_);
v___y_1129_ = v_a_1188_;
v___y_1130_ = v_matcherName_1099_;
v___y_1131_ = v_discrs_1096_;
v___y_1132_ = v_params_1100_;
v_matcherLevels_1133_ = v___x_1191_;
v___y_1134_ = v___y_1178_;
v___y_1135_ = v___y_1179_;
v___y_1136_ = v___y_1180_;
v___y_1137_ = v___y_1181_;
goto v___jp_1128_;
}
else
{
lean_object* v_a_1187_; 
v_a_1187_ = lean_ctor_get(v___x_1185_, 0);
lean_inc(v_a_1187_);
lean_dec_ref_known(v___x_1185_, 1);
v___y_1129_ = v_a_1187_;
v___y_1130_ = v_matcherName_1099_;
v___y_1131_ = v_discrs_1096_;
v___y_1132_ = v_params_1100_;
v_matcherLevels_1133_ = v_matcherLevels_1101_;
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
lean_dec(v_matcherName_1099_);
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
lean_dec(v_matcherName_1099_);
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
LEAN_EXPORT lean_object* l_Lean_Meta_MatcherApp_refineThrough___lam__1___boxed(lean_object* v___f_1227_, lean_object* v_discrs_1228_, lean_object* v_e_1229_, lean_object* v_toMatcherInfo_1230_, lean_object* v_matcherName_1231_, lean_object* v_params_1232_, lean_object* v_matcherLevels_1233_, lean_object* v_motiveArgs_1234_, lean_object* v___motiveBody_1235_, lean_object* v___y_1236_, lean_object* v___y_1237_, lean_object* v___y_1238_, lean_object* v___y_1239_, lean_object* v___y_1240_){
_start:
{
lean_object* v_res_1241_; 
v_res_1241_ = l_Lean_Meta_MatcherApp_refineThrough___lam__1(v___f_1227_, v_discrs_1228_, v_e_1229_, v_toMatcherInfo_1230_, v_matcherName_1231_, v_params_1232_, v_matcherLevels_1233_, v_motiveArgs_1234_, v___motiveBody_1235_, v___y_1236_, v___y_1237_, v___y_1238_, v___y_1239_);
lean_dec(v___y_1239_);
lean_dec_ref(v___y_1238_);
lean_dec(v___y_1237_);
lean_dec_ref(v___y_1236_);
lean_dec_ref(v___motiveBody_1235_);
lean_dec_ref(v_motiveArgs_1234_);
lean_dec_ref(v_params_1232_);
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
lean_closure_set(v___f_1256_, 4, v_matcherName_1250_);
lean_closure_set(v___f_1256_, 5, v_params_1252_);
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
if (lean_ptr_tag(v___x_1298_) == 0)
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
lean_dec(v___x_1386_);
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
uint8_t v_val_12411__boxed_1628_; lean_object* v_res_1629_; 
v_val_12411__boxed_1628_ = lean_unbox(v_val_1621_);
v_res_1629_ = l_Lean_Meta_MatcherApp_transform___redArg___lam__4(v_val_12411__boxed_1628_, v_a_1622_, v___y_1623_, v___y_1624_, v___y_1625_, v___y_1626_);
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
if (!lean_is_scalar(v___x_1661_))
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
else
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
uint8_t v_isCasesOn_boxed_1795_; uint8_t v_____do__lift_12613__boxed_1796_; lean_object* v_res_1797_; 
v_isCasesOn_boxed_1795_ = lean_unbox(v_isCasesOn_1793_);
v_____do__lift_12613__boxed_1796_ = lean_unbox(v_____do__lift_1794_);
v_res_1797_ = l_Lean_Meta_MatcherApp_transform___redArg___lam__11(v___x_1781_, v_a_1782_, v_inst_1783_, v_toBind_1784_, v___f_1785_, v_fst_1786_, v_fst_1787_, v___x_1788_, v___x_1789_, v___x_1790_, v_fst_1791_, v_toPure_1792_, v_isCasesOn_boxed_1795_, v_____do__lift_12613__boxed_1796_);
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
if (!lean_is_scalar(v___x_1850_))
{
lean_dec(v___x_1873_);
lean_dec_ref(v_a_1803_);
lean_dec(v_toBind_1801_);
lean_dec(v_inst_1800_);
goto v___jp_1877_;
}
else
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
v___x_2030_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2030_, 0, v___x_2029_);
v___x_2031_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2031_, 0, v___x_2027_);
lean_ctor_set(v___x_2031_, 1, v___x_2030_);
v___x_2032_ = lean_obj_once(&l_Lean_Meta_MatcherApp_addArg___lam__0___closed__5, &l_Lean_Meta_MatcherApp_addArg___lam__0___closed__5_once, _init_l_Lean_Meta_MatcherApp_addArg___lam__0___closed__5);
v___x_2033_ = lean_alloc_ctor(8, 2, 0);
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
if (lean_ptr_tag(v_____do__lift_2128_) == 0)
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
uint8_t v___x_13066__boxed_2161_; uint8_t v___x_13067__boxed_2162_; lean_object* v_res_2163_; 
v___x_13066__boxed_2161_ = lean_unbox(v___x_2157_);
v___x_13067__boxed_2162_ = lean_unbox(v___x_2158_);
v_res_2163_ = l_Lean_Meta_MatcherApp_transform___redArg___lam__23(v_xs_2155_, v_ys4_2156_, v___x_13066__boxed_2161_, v___x_13067__boxed_2162_, v_inst_2159_, v_alt_x27_2160_);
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
uint8_t v___x_13119__boxed_2223_; uint8_t v___x_13120__boxed_2224_; lean_object* v_res_2225_; 
v___x_13119__boxed_2223_ = lean_unbox(v___x_2210_);
v___x_13120__boxed_2224_ = lean_unbox(v___x_2211_);
v_res_2225_ = l_Lean_Meta_MatcherApp_transform___redArg___lam__26(v_xs_2209_, v___x_13119__boxed_2223_, v___x_13120__boxed_2224_, v_inst_2212_, v_remaining_x27_2213_, v_onAlt_2214_, v_next_2215_, v_toBind_2216_, v___x_2217_, v_inst_2218_, v_inst_2219_, v___f_2220_, v_ys4_2221_, v_altType_2222_);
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
uint8_t v___x_13154__boxed_2259_; uint8_t v___x_13155__boxed_2260_; lean_object* v_res_2261_; 
v___x_13154__boxed_2259_ = lean_unbox(v___x_2245_);
v___x_13155__boxed_2260_ = lean_unbox(v___x_2246_);
v_res_2261_ = l_Lean_Meta_MatcherApp_transform___redArg___lam__27(v___x_13154__boxed_2259_, v___x_13155__boxed_2260_, v_inst_2247_, v_remaining_x27_2248_, v_onAlt_2249_, v_next_2250_, v_toBind_2251_, v___x_2252_, v_inst_2253_, v_inst_2254_, v___f_2255_, v_fst_2256_, v_xs_2257_, v_altType_2258_);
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
uint8_t v___x_13205__boxed_2425_; uint8_t v___x_13206__boxed_2426_; lean_object* v_res_2427_; 
v___x_13205__boxed_2425_ = lean_unbox(v___x_2412_);
v___x_13206__boxed_2426_ = lean_unbox(v___x_2413_);
v_res_2427_ = l_Lean_Meta_MatcherApp_transform___redArg___lam__29(v___x_2408_, v_toPure_2409_, v_toBind_2410_, v___f_2411_, v___x_13205__boxed_2425_, v___x_13206__boxed_2426_, v_inst_2414_, v_remaining_x27_2415_, v_onAlt_2416_, v_inst_2417_, v_inst_2418_, v___f_2419_, v_fst_2420_, v_next_2421_, v_acc_2422_, v_h_2423_, v_G_2424_);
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
uint8_t v___x_13462__boxed_2492_; uint8_t v___x_13463__boxed_2493_; lean_object* v_res_2494_; 
v___x_13462__boxed_2492_ = lean_unbox(v___x_2478_);
v___x_13463__boxed_2493_ = lean_unbox(v___x_2479_);
v_res_2494_ = l_Lean_Meta_MatcherApp_transform___redArg___lam__31(v_alts_2474_, v_toPure_2475_, v_toBind_2476_, v___f_2477_, v___x_13462__boxed_2492_, v___x_13463__boxed_2493_, v_inst_2480_, v_remaining_x27_2481_, v_onAlt_2482_, v_inst_2483_, v_inst_2484_, v___f_2485_, v_fst_2486_, v_matcherApp_2487_, v___x_2488_, v___f_2489_, v_aux_2490_, v_____r_2491_);
return v_res_2494_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_MatcherApp_transform___redArg___lam__32(lean_object* v___x_2495_, lean_object* v_e_2496_){
_start:
{
lean_object* v___x_2497_; lean_object* v___x_2498_; 
v___x_2497_ = l_Lean_indentD(v_e_2496_);
v___x_2498_ = lean_alloc_ctor(8, 2, 0);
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
if (lean_ptr_tag(v_____do__lift_2521_) == 0)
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
uint8_t v___x_13616__boxed_2591_; uint8_t v_useSplitter_boxed_2592_; lean_object* v_res_2593_; 
v___x_13616__boxed_2591_ = lean_unbox(v___x_2587_);
v_useSplitter_boxed_2592_ = lean_unbox(v_useSplitter_2588_);
v_res_2593_ = l_Lean_Meta_MatcherApp_transform___redArg___lam__36(v_ys_2583_, v_ys2_2584_, v_ys3_2585_, v_ys4_2586_, v___x_13616__boxed_2591_, v_useSplitter_boxed_2592_, v_inst_2589_, v_alt_x27_2590_);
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
uint8_t v___x_13652__boxed_2648_; uint8_t v_useSplitter_boxed_2649_; lean_object* v_res_2650_; 
v___x_13652__boxed_2648_ = lean_unbox(v___x_2637_);
v_useSplitter_boxed_2649_ = lean_unbox(v_useSplitter_2638_);
v_res_2650_ = l_Lean_Meta_MatcherApp_transform___redArg___lam__38(v_toMonadExceptOf_2633_, v_ys_2634_, v_ys2_2635_, v_ys3_2636_, v___x_13652__boxed_2648_, v_useSplitter_boxed_2649_, v_inst_2639_, v_args_2640_, v_onAlt_2641_, v_next_2642_, v_toBind_2643_, v___x_2644_, v___f_2645_, v_ys4_2646_, v_altType_2647_);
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
uint8_t v___x_13682__boxed_2690_; uint8_t v_useSplitter_boxed_2691_; lean_object* v_res_2692_; 
v___x_13682__boxed_2690_ = lean_unbox(v___x_2676_);
v_useSplitter_boxed_2691_ = lean_unbox(v_useSplitter_2677_);
v_res_2692_ = l_Lean_Meta_MatcherApp_transform___redArg___lam__39(v_toMonadExceptOf_2673_, v_ys_2674_, v_ys2_2675_, v___x_13682__boxed_2690_, v_useSplitter_boxed_2691_, v_inst_2678_, v_args_2679_, v_onAlt_2680_, v_next_2681_, v_toBind_2682_, v___x_2683_, v___f_2684_, v_fst_2685_, v_inst_2686_, v_inst_2687_, v_ys3_2688_, v_altType_2689_);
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
uint8_t v___x_13710__boxed_2732_; uint8_t v_useSplitter_boxed_2733_; lean_object* v_res_2734_; 
v___x_13710__boxed_2732_ = lean_unbox(v___x_2717_);
v_useSplitter_boxed_2733_ = lean_unbox(v_useSplitter_2718_);
v_res_2734_ = l_Lean_Meta_MatcherApp_transform___redArg___lam__40(v_toMonadExceptOf_2715_, v_ys_2716_, v___x_13710__boxed_2732_, v_useSplitter_boxed_2733_, v_inst_2719_, v_args_2720_, v_onAlt_2721_, v_next_2722_, v_toBind_2723_, v___x_2724_, v___f_2725_, v_fst_2726_, v_inst_2727_, v_inst_2728_, v_numDiscrEqs_2729_, v_ys2_2730_, v_altType_2731_);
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
uint8_t v___x_13741__boxed_2754_; lean_object* v_res_2755_; 
v___x_13741__boxed_2754_ = lean_unbox(v___x_2750_);
v_res_2755_ = l_Lean_Meta_MatcherApp_transform___redArg___lam__41(v_numOverlaps_2746_, v_inst_2747_, v_inst_2748_, v___f_2749_, v___x_13741__boxed_2754_, v_toBind_2751_, v___f_2752_, v_altType_2753_);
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
v___x_2797_ = lean_unsigned_to_nat(365u);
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
uint8_t v___x_13833__boxed_2861_; uint8_t v_useSplitter_boxed_2862_; lean_object* v_res_2863_; 
v___x_13833__boxed_2861_ = lean_unbox(v___x_2843_);
v_useSplitter_boxed_2862_ = lean_unbox(v_useSplitter_2844_);
v_res_2863_ = l_Lean_Meta_MatcherApp_transform___redArg___lam__43(v___x_2840_, v___x_2841_, v_toMonadExceptOf_2842_, v___x_13833__boxed_2861_, v_useSplitter_boxed_2862_, v_inst_2845_, v_onAlt_2846_, v_next_2847_, v_toBind_2848_, v___x_2849_, v___f_2850_, v_fst_2851_, v_inst_2852_, v_inst_2853_, v_numDiscrEqs_2854_, v___f_2855_, v_toPure_2856_, v___x_2857_, v___x_2858_, v_ys_2859_, v_args_2860_);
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
v___x_2883_ = lean_unsigned_to_nat(363u);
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
uint8_t v___x_13951__boxed_3148_; uint8_t v_useSplitter_boxed_3149_; lean_object* v_res_3150_; 
v___x_13951__boxed_3148_ = lean_unbox(v___x_3136_);
v_useSplitter_boxed_3149_ = lean_unbox(v_useSplitter_3137_);
v_res_3150_ = l_Lean_Meta_MatcherApp_transform___redArg___lam__46(v___x_3127_, v_toPure_3128_, v_toBind_3129_, v___f_3130_, v___x_3131_, v___x_3132_, v_inst_3133_, v___x_3134_, v_toMonadExceptOf_3135_, v___x_13951__boxed_3148_, v_useSplitter_boxed_3149_, v_onAlt_3138_, v___f_3139_, v_fst_3140_, v_inst_3141_, v_inst_3142_, v_numDiscrEqs_3143_, v_next_3144_, v_acc_3145_, v_h_3146_, v_G_3147_);
lean_dec(v___x_3132_);
lean_dec(v___x_3131_);
lean_dec(v___x_3127_);
return v_res_3150_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_MatcherApp_transform___redArg___lam__47(lean_object* v_fst_3151_, lean_object* v_numParams_3152_, lean_object* v_numDiscrs_3153_, lean_object* v_altInfos_3154_, lean_object* v_uElimPos_x3f_3155_, lean_object* v_snd_3156_, lean_object* v_overlaps_3157_, lean_object* v_levels_3158_, lean_object* v_name_3159_, lean_object* v_params_x27_3160_, lean_object* v_fst_3161_, lean_object* v_discrs_x27_3162_, lean_object* v_fst_3163_, lean_object* v_toPure_3164_, lean_object* v_____do__lift_3165_){
_start:
{
lean_object* v_remaining_x27_3166_; lean_object* v___x_3167_; lean_object* v___x_3168_; lean_object* v___x_3169_; lean_object* v___x_3170_; 
v_remaining_x27_3166_ = l_Array_append___redArg(v_fst_3151_, v_____do__lift_3165_);
v___x_3167_ = lean_alloc_ctor(0, 6, 0);
lean_ctor_set(v___x_3167_, 0, v_numParams_3152_);
lean_ctor_set(v___x_3167_, 1, v_numDiscrs_3153_);
lean_ctor_set(v___x_3167_, 2, v_altInfos_3154_);
lean_ctor_set(v___x_3167_, 3, v_uElimPos_x3f_3155_);
lean_ctor_set(v___x_3167_, 4, v_snd_3156_);
lean_ctor_set(v___x_3167_, 5, v_overlaps_3157_);
v___x_3168_ = lean_array_mk(v_levels_3158_);
v___x_3169_ = lean_alloc_ctor(0, 8, 0);
lean_ctor_set(v___x_3169_, 0, v___x_3167_);
lean_ctor_set(v___x_3169_, 1, v_name_3159_);
lean_ctor_set(v___x_3169_, 2, v___x_3168_);
lean_ctor_set(v___x_3169_, 3, v_params_x27_3160_);
lean_ctor_set(v___x_3169_, 4, v_fst_3161_);
lean_ctor_set(v___x_3169_, 5, v_discrs_x27_3162_);
lean_ctor_set(v___x_3169_, 6, v_fst_3163_);
lean_ctor_set(v___x_3169_, 7, v_remaining_x27_3166_);
v___x_3170_ = lean_apply_2(v_toPure_3164_, lean_box(0), v___x_3169_);
return v___x_3170_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_MatcherApp_transform___redArg___lam__47___boxed(lean_object* v_fst_3171_, lean_object* v_numParams_3172_, lean_object* v_numDiscrs_3173_, lean_object* v_altInfos_3174_, lean_object* v_uElimPos_x3f_3175_, lean_object* v_snd_3176_, lean_object* v_overlaps_3177_, lean_object* v_levels_3178_, lean_object* v_name_3179_, lean_object* v_params_x27_3180_, lean_object* v_fst_3181_, lean_object* v_discrs_x27_3182_, lean_object* v_fst_3183_, lean_object* v_toPure_3184_, lean_object* v_____do__lift_3185_){
_start:
{
lean_object* v_res_3186_; 
v_res_3186_ = l_Lean_Meta_MatcherApp_transform___redArg___lam__47(v_fst_3171_, v_numParams_3172_, v_numDiscrs_3173_, v_altInfos_3174_, v_uElimPos_x3f_3175_, v_snd_3176_, v_overlaps_3177_, v_levels_3178_, v_name_3179_, v_params_x27_3180_, v_fst_3181_, v_discrs_x27_3182_, v_fst_3183_, v_toPure_3184_, v_____do__lift_3185_);
lean_dec_ref(v_____do__lift_3185_);
return v_res_3186_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_MatcherApp_transform___redArg___lam__48(lean_object* v_fst_3187_, lean_object* v_numParams_3188_, lean_object* v_numDiscrs_3189_, lean_object* v_altInfos_3190_, lean_object* v_uElimPos_x3f_3191_, lean_object* v_snd_3192_, lean_object* v_overlaps_3193_, lean_object* v_levels_3194_, lean_object* v_name_3195_, lean_object* v_params_x27_3196_, lean_object* v_fst_3197_, lean_object* v_discrs_x27_3198_, lean_object* v_toPure_3199_, lean_object* v_onRemaining_3200_, lean_object* v_remaining_3201_, lean_object* v_toBind_3202_, lean_object* v_____s_3203_){
_start:
{
lean_object* v_fst_3204_; lean_object* v___f_3205_; lean_object* v___x_3206_; lean_object* v___x_3207_; 
v_fst_3204_ = lean_ctor_get(v_____s_3203_, 0);
lean_inc(v_fst_3204_);
lean_dec_ref(v_____s_3203_);
v___f_3205_ = lean_alloc_closure((void*)(l_Lean_Meta_MatcherApp_transform___redArg___lam__47___boxed), 15, 14);
lean_closure_set(v___f_3205_, 0, v_fst_3187_);
lean_closure_set(v___f_3205_, 1, v_numParams_3188_);
lean_closure_set(v___f_3205_, 2, v_numDiscrs_3189_);
lean_closure_set(v___f_3205_, 3, v_altInfos_3190_);
lean_closure_set(v___f_3205_, 4, v_uElimPos_x3f_3191_);
lean_closure_set(v___f_3205_, 5, v_snd_3192_);
lean_closure_set(v___f_3205_, 6, v_overlaps_3193_);
lean_closure_set(v___f_3205_, 7, v_levels_3194_);
lean_closure_set(v___f_3205_, 8, v_name_3195_);
lean_closure_set(v___f_3205_, 9, v_params_x27_3196_);
lean_closure_set(v___f_3205_, 10, v_fst_3197_);
lean_closure_set(v___f_3205_, 11, v_discrs_x27_3198_);
lean_closure_set(v___f_3205_, 12, v_fst_3204_);
lean_closure_set(v___f_3205_, 13, v_toPure_3199_);
v___x_3206_ = lean_apply_1(v_onRemaining_3200_, v_remaining_3201_);
v___x_3207_ = lean_apply_4(v_toBind_3202_, lean_box(0), lean_box(0), v___x_3206_, v___f_3205_);
return v___x_3207_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_MatcherApp_transform___redArg___lam__48___boxed(lean_object** _args){
lean_object* v_fst_3208_ = _args[0];
lean_object* v_numParams_3209_ = _args[1];
lean_object* v_numDiscrs_3210_ = _args[2];
lean_object* v_altInfos_3211_ = _args[3];
lean_object* v_uElimPos_x3f_3212_ = _args[4];
lean_object* v_snd_3213_ = _args[5];
lean_object* v_overlaps_3214_ = _args[6];
lean_object* v_levels_3215_ = _args[7];
lean_object* v_name_3216_ = _args[8];
lean_object* v_params_x27_3217_ = _args[9];
lean_object* v_fst_3218_ = _args[10];
lean_object* v_discrs_x27_3219_ = _args[11];
lean_object* v_toPure_3220_ = _args[12];
lean_object* v_onRemaining_3221_ = _args[13];
lean_object* v_remaining_3222_ = _args[14];
lean_object* v_toBind_3223_ = _args[15];
lean_object* v_____s_3224_ = _args[16];
_start:
{
lean_object* v_res_3225_; 
v_res_3225_ = l_Lean_Meta_MatcherApp_transform___redArg___lam__48(v_fst_3208_, v_numParams_3209_, v_numDiscrs_3210_, v_altInfos_3211_, v_uElimPos_x3f_3212_, v_snd_3213_, v_overlaps_3214_, v_levels_3215_, v_name_3216_, v_params_x27_3217_, v_fst_3218_, v_discrs_x27_3219_, v_toPure_3220_, v_onRemaining_3221_, v_remaining_3222_, v_toBind_3223_, v_____s_3224_);
return v_res_3225_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_MatcherApp_transform___redArg___lam__49(lean_object* v_fst_3226_, lean_object* v_numParams_3227_, lean_object* v_numDiscrs_3228_, lean_object* v_altInfos_3229_, lean_object* v_uElimPos_x3f_3230_, lean_object* v_snd_3231_, lean_object* v_overlaps_3232_, lean_object* v_levels_3233_, lean_object* v_name_3234_, lean_object* v_params_x27_3235_, lean_object* v_fst_3236_, lean_object* v_discrs_x27_3237_, lean_object* v_toPure_3238_, lean_object* v_onRemaining_3239_, lean_object* v_remaining_3240_, lean_object* v_toBind_3241_, lean_object* v_altInfos_3242_, lean_object* v_origAltTypes_3243_, lean_object* v_alts_3244_, lean_object* v___x_3245_, lean_object* v___x_3246_, lean_object* v_remaining_x27_3247_, lean_object* v___f_3248_, lean_object* v_altTypes_3249_){
_start:
{
lean_object* v___f_3250_; lean_object* v___x_3251_; lean_object* v___x_3252_; lean_object* v___x_3253_; lean_object* v___x_3254_; lean_object* v___x_3255_; lean_object* v___x_3256_; lean_object* v___x_3257_; lean_object* v___x_3258_; lean_object* v___x_3259_; lean_object* v___x_3260_; lean_object* v___x_3261_; lean_object* v___x_3262_; lean_object* v___x_3263_; lean_object* v___x_3264_; lean_object* v___x_3265_; lean_object* v___x_3266_; 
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
lean_closure_set(v___f_3250_, 7, v_levels_3233_);
lean_closure_set(v___f_3250_, 8, v_name_3234_);
lean_closure_set(v___f_3250_, 9, v_params_x27_3235_);
lean_closure_set(v___f_3250_, 10, v_fst_3236_);
lean_closure_set(v___f_3250_, 11, v_discrs_x27_3237_);
lean_closure_set(v___f_3250_, 12, v_toPure_3238_);
lean_closure_set(v___f_3250_, 13, v_onRemaining_3239_);
lean_closure_set(v___f_3250_, 14, v_remaining_3240_);
lean_closure_set(v___f_3250_, 15, v_toBind_3241_);
v___x_3251_ = lean_array_get_size(v_altInfos_3229_);
v___x_3252_ = lean_array_get_size(v_altInfos_3242_);
v___x_3253_ = lean_array_get_size(v_origAltTypes_3243_);
v___x_3254_ = lean_array_get_size(v_altTypes_3249_);
lean_inc_n(v___x_3245_, 5);
v___x_3255_ = l_Array_toSubarray___redArg(v_alts_3244_, v___x_3245_, v___x_3246_);
v___x_3256_ = l_Array_toSubarray___redArg(v_altInfos_3229_, v___x_3245_, v___x_3251_);
v___x_3257_ = l_Array_toSubarray___redArg(v_altInfos_3242_, v___x_3245_, v___x_3252_);
v___x_3258_ = l_Array_toSubarray___redArg(v_origAltTypes_3243_, v___x_3245_, v___x_3253_);
v___x_3259_ = l_Array_toSubarray___redArg(v_altTypes_3249_, v___x_3245_, v___x_3254_);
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
lean_ctor_set(v___x_3264_, 0, v_remaining_x27_3247_);
lean_ctor_set(v___x_3264_, 1, v___x_3263_);
v___x_3265_ = l_WellFounded_opaqueFix_u2083___redArg(v___f_3248_, v___x_3245_, v___x_3264_, lean_box(0));
v___x_3266_ = lean_apply_4(v_toBind_3241_, lean_box(0), lean_box(0), v___x_3265_, v___f_3250_);
return v___x_3266_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_MatcherApp_transform___redArg___lam__49___boxed(lean_object** _args){
lean_object* v_fst_3267_ = _args[0];
lean_object* v_numParams_3268_ = _args[1];
lean_object* v_numDiscrs_3269_ = _args[2];
lean_object* v_altInfos_3270_ = _args[3];
lean_object* v_uElimPos_x3f_3271_ = _args[4];
lean_object* v_snd_3272_ = _args[5];
lean_object* v_overlaps_3273_ = _args[6];
lean_object* v_levels_3274_ = _args[7];
lean_object* v_name_3275_ = _args[8];
lean_object* v_params_x27_3276_ = _args[9];
lean_object* v_fst_3277_ = _args[10];
lean_object* v_discrs_x27_3278_ = _args[11];
lean_object* v_toPure_3279_ = _args[12];
lean_object* v_onRemaining_3280_ = _args[13];
lean_object* v_remaining_3281_ = _args[14];
lean_object* v_toBind_3282_ = _args[15];
lean_object* v_altInfos_3283_ = _args[16];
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
v_res_3291_ = l_Lean_Meta_MatcherApp_transform___redArg___lam__49(v_fst_3267_, v_numParams_3268_, v_numDiscrs_3269_, v_altInfos_3270_, v_uElimPos_x3f_3271_, v_snd_3272_, v_overlaps_3273_, v_levels_3274_, v_name_3275_, v_params_x27_3276_, v_fst_3277_, v_discrs_x27_3278_, v_toPure_3279_, v_onRemaining_3280_, v_remaining_3281_, v_toBind_3282_, v_altInfos_3283_, v_origAltTypes_3284_, v_alts_3285_, v___x_3286_, v___x_3287_, v_remaining_x27_3288_, v___f_3289_, v_altTypes_3290_);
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
LEAN_EXPORT lean_object* l_Lean_Meta_MatcherApp_transform___redArg___lam__53(lean_object* v_params_x27_3304_, lean_object* v_fst_3305_, lean_object* v_discrs_x27_3306_, lean_object* v_fst_3307_, lean_object* v_numParams_3308_, lean_object* v_numDiscrs_3309_, lean_object* v_altInfos_3310_, lean_object* v_snd_3311_, lean_object* v_overlaps_3312_, lean_object* v_toPure_3313_, lean_object* v_onRemaining_3314_, lean_object* v_remaining_3315_, lean_object* v_toBind_3316_, lean_object* v_origAltTypes_3317_, lean_object* v_alts_3318_, lean_object* v___x_3319_, lean_object* v___x_3320_, lean_object* v_remaining_x27_3321_, lean_object* v___f_3322_, lean_object* v_inst_3323_, lean_object* v___x_3324_, uint8_t v___x_3325_, lean_object* v_liftWith_3326_, lean_object* v_restoreM_3327_, lean_object* v_splitter_3328_){
_start:
{
lean_object* v_name_3329_; lean_object* v_levels_3330_; lean_object* v_uElimPos_x3f_3331_; lean_object* v_altInfos_3332_; lean_object* v___x_3333_; lean_object* v_aux2_3334_; lean_object* v_aux2_3335_; lean_object* v_aux2_3336_; lean_object* v___x_3337_; lean_object* v___f_3338_; lean_object* v___f_3339_; lean_object* v___x_3340_; lean_object* v___x_3341_; lean_object* v___x_3342_; lean_object* v___f_3343_; lean_object* v___x_3344_; lean_object* v___x_3345_; lean_object* v___x_3346_; lean_object* v___f_3347_; lean_object* v___x_3348_; lean_object* v___x_3349_; lean_object* v___x_3350_; lean_object* v___x_3351_; 
v_name_3329_ = lean_ctor_get(v_splitter_3328_, 0);
lean_inc_n(v_name_3329_, 2);
v_levels_3330_ = lean_ctor_get(v_splitter_3328_, 1);
lean_inc_n(v_levels_3330_, 2);
v_uElimPos_x3f_3331_ = lean_ctor_get(v_splitter_3328_, 2);
lean_inc(v_uElimPos_x3f_3331_);
v_altInfos_3332_ = lean_ctor_get(v_splitter_3328_, 3);
lean_inc_ref(v_altInfos_3332_);
lean_dec_ref(v_splitter_3328_);
v___x_3333_ = l_Lean_mkConst(v_name_3329_, v_levels_3330_);
v_aux2_3334_ = l_Lean_mkAppN(v___x_3333_, v_params_x27_3304_);
lean_inc_ref(v_fst_3305_);
v_aux2_3335_ = l_Lean_Expr_app___override(v_aux2_3334_, v_fst_3305_);
v_aux2_3336_ = l_Lean_mkAppN(v_aux2_3335_, v_discrs_x27_3306_);
lean_inc_ref_n(v_aux2_3336_, 2);
v___x_3337_ = l_Lean_indentExpr(v_aux2_3336_);
lean_inc(v___x_3320_);
lean_inc_n(v_toBind_3316_, 3);
v___f_3338_ = lean_alloc_closure((void*)(l_Lean_Meta_MatcherApp_transform___redArg___lam__49___boxed), 24, 23);
lean_closure_set(v___f_3338_, 0, v_fst_3307_);
lean_closure_set(v___f_3338_, 1, v_numParams_3308_);
lean_closure_set(v___f_3338_, 2, v_numDiscrs_3309_);
lean_closure_set(v___f_3338_, 3, v_altInfos_3310_);
lean_closure_set(v___f_3338_, 4, v_uElimPos_x3f_3331_);
lean_closure_set(v___f_3338_, 5, v_snd_3311_);
lean_closure_set(v___f_3338_, 6, v_overlaps_3312_);
lean_closure_set(v___f_3338_, 7, v_levels_3330_);
lean_closure_set(v___f_3338_, 8, v_name_3329_);
lean_closure_set(v___f_3338_, 9, v_params_x27_3304_);
lean_closure_set(v___f_3338_, 10, v_fst_3305_);
lean_closure_set(v___f_3338_, 11, v_discrs_x27_3306_);
lean_closure_set(v___f_3338_, 12, v_toPure_3313_);
lean_closure_set(v___f_3338_, 13, v_onRemaining_3314_);
lean_closure_set(v___f_3338_, 14, v_remaining_3315_);
lean_closure_set(v___f_3338_, 15, v_toBind_3316_);
lean_closure_set(v___f_3338_, 16, v_altInfos_3332_);
lean_closure_set(v___f_3338_, 17, v_origAltTypes_3317_);
lean_closure_set(v___f_3338_, 18, v_alts_3318_);
lean_closure_set(v___f_3338_, 19, v___x_3319_);
lean_closure_set(v___f_3338_, 20, v___x_3320_);
lean_closure_set(v___f_3338_, 21, v_remaining_x27_3321_);
lean_closure_set(v___f_3338_, 22, v___f_3322_);
lean_inc(v_inst_3323_);
v___f_3339_ = lean_alloc_closure((void*)(l_Lean_Meta_MatcherApp_transform___redArg___lam__50), 6, 5);
lean_closure_set(v___f_3339_, 0, v___x_3320_);
lean_closure_set(v___f_3339_, 1, v_aux2_3336_);
lean_closure_set(v___f_3339_, 2, v_inst_3323_);
lean_closure_set(v___f_3339_, 3, v_toBind_3316_);
lean_closure_set(v___f_3339_, 4, v___f_3338_);
v___x_3340_ = lean_obj_once(&l_Lean_Meta_MatcherApp_transform___redArg___lam__53___closed__1, &l_Lean_Meta_MatcherApp_transform___redArg___lam__53___closed__1_once, _init_l_Lean_Meta_MatcherApp_transform___redArg___lam__53___closed__1);
v___x_3341_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3341_, 0, v___x_3340_);
lean_ctor_set(v___x_3341_, 1, v___x_3337_);
v___x_3342_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3342_, 0, v___x_3341_);
lean_ctor_set(v___x_3342_, 1, v___x_3324_);
v___f_3343_ = lean_alloc_closure((void*)(l_Lean_Meta_MatcherApp_transform___redArg___lam__32), 2, 1);
lean_closure_set(v___f_3343_, 0, v___x_3342_);
v___x_3344_ = lean_box(v___x_3325_);
v___x_3345_ = lean_alloc_closure((void*)(l_Lean_Meta_check___boxed), 7, 2);
lean_closure_set(v___x_3345_, 0, v_aux2_3336_);
lean_closure_set(v___x_3345_, 1, v___x_3344_);
v___x_3346_ = lean_apply_2(v_inst_3323_, lean_box(0), v___x_3345_);
v___f_3347_ = lean_alloc_closure((void*)(l_Lean_Meta_MatcherApp_transform___redArg___lam__33___boxed), 8, 2);
lean_closure_set(v___f_3347_, 0, v___x_3346_);
lean_closure_set(v___f_3347_, 1, v___f_3343_);
v___x_3348_ = lean_apply_2(v_liftWith_3326_, lean_box(0), v___f_3347_);
v___x_3349_ = lean_apply_1(v_restoreM_3327_, lean_box(0));
v___x_3350_ = lean_apply_4(v_toBind_3316_, lean_box(0), lean_box(0), v___x_3348_, v___x_3349_);
v___x_3351_ = lean_apply_4(v_toBind_3316_, lean_box(0), lean_box(0), v___x_3350_, v___f_3339_);
return v___x_3351_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_MatcherApp_transform___redArg___lam__53___boxed(lean_object** _args){
lean_object* v_params_x27_3352_ = _args[0];
lean_object* v_fst_3353_ = _args[1];
lean_object* v_discrs_x27_3354_ = _args[2];
lean_object* v_fst_3355_ = _args[3];
lean_object* v_numParams_3356_ = _args[4];
lean_object* v_numDiscrs_3357_ = _args[5];
lean_object* v_altInfos_3358_ = _args[6];
lean_object* v_snd_3359_ = _args[7];
lean_object* v_overlaps_3360_ = _args[8];
lean_object* v_toPure_3361_ = _args[9];
lean_object* v_onRemaining_3362_ = _args[10];
lean_object* v_remaining_3363_ = _args[11];
lean_object* v_toBind_3364_ = _args[12];
lean_object* v_origAltTypes_3365_ = _args[13];
lean_object* v_alts_3366_ = _args[14];
lean_object* v___x_3367_ = _args[15];
lean_object* v___x_3368_ = _args[16];
lean_object* v_remaining_x27_3369_ = _args[17];
lean_object* v___f_3370_ = _args[18];
lean_object* v_inst_3371_ = _args[19];
lean_object* v___x_3372_ = _args[20];
lean_object* v___x_3373_ = _args[21];
lean_object* v_liftWith_3374_ = _args[22];
lean_object* v_restoreM_3375_ = _args[23];
lean_object* v_splitter_3376_ = _args[24];
_start:
{
uint8_t v___x_14476__boxed_3377_; lean_object* v_res_3378_; 
v___x_14476__boxed_3377_ = lean_unbox(v___x_3373_);
v_res_3378_ = l_Lean_Meta_MatcherApp_transform___redArg___lam__53(v_params_x27_3352_, v_fst_3353_, v_discrs_x27_3354_, v_fst_3355_, v_numParams_3356_, v_numDiscrs_3357_, v_altInfos_3358_, v_snd_3359_, v_overlaps_3360_, v_toPure_3361_, v_onRemaining_3362_, v_remaining_3363_, v_toBind_3364_, v_origAltTypes_3365_, v_alts_3366_, v___x_3367_, v___x_3368_, v_remaining_x27_3369_, v___f_3370_, v_inst_3371_, v___x_3372_, v___x_14476__boxed_3377_, v_liftWith_3374_, v_restoreM_3375_, v_splitter_3376_);
return v_res_3378_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_MatcherApp_transform___redArg___lam__51(lean_object* v_params_x27_3379_, lean_object* v_fst_3380_, lean_object* v_discrs_x27_3381_, lean_object* v_fst_3382_, lean_object* v_numParams_3383_, lean_object* v_numDiscrs_3384_, lean_object* v_altInfos_3385_, lean_object* v_snd_3386_, lean_object* v_overlaps_3387_, lean_object* v_toPure_3388_, lean_object* v_onRemaining_3389_, lean_object* v_remaining_3390_, lean_object* v_toBind_3391_, lean_object* v_alts_3392_, lean_object* v___x_3393_, lean_object* v___x_3394_, lean_object* v_remaining_x27_3395_, lean_object* v___f_3396_, lean_object* v_inst_3397_, lean_object* v___x_3398_, uint8_t v___x_3399_, lean_object* v_liftWith_3400_, lean_object* v_restoreM_3401_, lean_object* v_matcherName_3402_, lean_object* v___x_3403_, lean_object* v_origAltTypes_3404_){
_start:
{
lean_object* v___x_3405_; lean_object* v___f_3406_; lean_object* v___x_3407_; lean_object* v___x_3408_; lean_object* v___x_3409_; 
v___x_3405_ = lean_box(v___x_3399_);
lean_inc(v_inst_3397_);
lean_inc(v_toBind_3391_);
v___f_3406_ = lean_alloc_closure((void*)(l_Lean_Meta_MatcherApp_transform___redArg___lam__53___boxed), 25, 24);
lean_closure_set(v___f_3406_, 0, v_params_x27_3379_);
lean_closure_set(v___f_3406_, 1, v_fst_3380_);
lean_closure_set(v___f_3406_, 2, v_discrs_x27_3381_);
lean_closure_set(v___f_3406_, 3, v_fst_3382_);
lean_closure_set(v___f_3406_, 4, v_numParams_3383_);
lean_closure_set(v___f_3406_, 5, v_numDiscrs_3384_);
lean_closure_set(v___f_3406_, 6, v_altInfos_3385_);
lean_closure_set(v___f_3406_, 7, v_snd_3386_);
lean_closure_set(v___f_3406_, 8, v_overlaps_3387_);
lean_closure_set(v___f_3406_, 9, v_toPure_3388_);
lean_closure_set(v___f_3406_, 10, v_onRemaining_3389_);
lean_closure_set(v___f_3406_, 11, v_remaining_3390_);
lean_closure_set(v___f_3406_, 12, v_toBind_3391_);
lean_closure_set(v___f_3406_, 13, v_origAltTypes_3404_);
lean_closure_set(v___f_3406_, 14, v_alts_3392_);
lean_closure_set(v___f_3406_, 15, v___x_3393_);
lean_closure_set(v___f_3406_, 16, v___x_3394_);
lean_closure_set(v___f_3406_, 17, v_remaining_x27_3395_);
lean_closure_set(v___f_3406_, 18, v___f_3396_);
lean_closure_set(v___f_3406_, 19, v_inst_3397_);
lean_closure_set(v___f_3406_, 20, v___x_3398_);
lean_closure_set(v___f_3406_, 21, v___x_3405_);
lean_closure_set(v___f_3406_, 22, v_liftWith_3400_);
lean_closure_set(v___f_3406_, 23, v_restoreM_3401_);
v___x_3407_ = lean_alloc_closure((void*)(l_Lean_Meta_Match_getSplitter___boxed), 7, 2);
lean_closure_set(v___x_3407_, 0, v_matcherName_3402_);
lean_closure_set(v___x_3407_, 1, v___x_3403_);
v___x_3408_ = lean_apply_2(v_inst_3397_, lean_box(0), v___x_3407_);
v___x_3409_ = lean_apply_4(v_toBind_3391_, lean_box(0), lean_box(0), v___x_3408_, v___f_3406_);
return v___x_3409_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_MatcherApp_transform___redArg___lam__51___boxed(lean_object** _args){
lean_object* v_params_x27_3410_ = _args[0];
lean_object* v_fst_3411_ = _args[1];
lean_object* v_discrs_x27_3412_ = _args[2];
lean_object* v_fst_3413_ = _args[3];
lean_object* v_numParams_3414_ = _args[4];
lean_object* v_numDiscrs_3415_ = _args[5];
lean_object* v_altInfos_3416_ = _args[6];
lean_object* v_snd_3417_ = _args[7];
lean_object* v_overlaps_3418_ = _args[8];
lean_object* v_toPure_3419_ = _args[9];
lean_object* v_onRemaining_3420_ = _args[10];
lean_object* v_remaining_3421_ = _args[11];
lean_object* v_toBind_3422_ = _args[12];
lean_object* v_alts_3423_ = _args[13];
lean_object* v___x_3424_ = _args[14];
lean_object* v___x_3425_ = _args[15];
lean_object* v_remaining_x27_3426_ = _args[16];
lean_object* v___f_3427_ = _args[17];
lean_object* v_inst_3428_ = _args[18];
lean_object* v___x_3429_ = _args[19];
lean_object* v___x_3430_ = _args[20];
lean_object* v_liftWith_3431_ = _args[21];
lean_object* v_restoreM_3432_ = _args[22];
lean_object* v_matcherName_3433_ = _args[23];
lean_object* v___x_3434_ = _args[24];
lean_object* v_origAltTypes_3435_ = _args[25];
_start:
{
uint8_t v___x_14535__boxed_3436_; lean_object* v_res_3437_; 
v___x_14535__boxed_3436_ = lean_unbox(v___x_3430_);
v_res_3437_ = l_Lean_Meta_MatcherApp_transform___redArg___lam__51(v_params_x27_3410_, v_fst_3411_, v_discrs_x27_3412_, v_fst_3413_, v_numParams_3414_, v_numDiscrs_3415_, v_altInfos_3416_, v_snd_3417_, v_overlaps_3418_, v_toPure_3419_, v_onRemaining_3420_, v_remaining_3421_, v_toBind_3422_, v_alts_3423_, v___x_3424_, v___x_3425_, v_remaining_x27_3426_, v___f_3427_, v_inst_3428_, v___x_3429_, v___x_14535__boxed_3436_, v_liftWith_3431_, v_restoreM_3432_, v_matcherName_3433_, v___x_3434_, v_origAltTypes_3435_);
return v_res_3437_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_MatcherApp_transform___redArg___lam__52(lean_object* v_alts_3438_, lean_object* v_toPure_3439_, lean_object* v_toBind_3440_, lean_object* v___f_3441_, lean_object* v___x_3442_, lean_object* v___x_3443_, lean_object* v_inst_3444_, lean_object* v___x_3445_, lean_object* v_toMonadExceptOf_3446_, uint8_t v___x_3447_, uint8_t v_useSplitter_3448_, lean_object* v_onAlt_3449_, lean_object* v___f_3450_, lean_object* v_fst_3451_, lean_object* v_inst_3452_, lean_object* v_inst_3453_, lean_object* v_numDiscrEqs_3454_, lean_object* v_params_x27_3455_, lean_object* v_fst_3456_, lean_object* v_discrs_x27_3457_, lean_object* v_fst_3458_, lean_object* v_numParams_3459_, lean_object* v_numDiscrs_3460_, lean_object* v_altInfos_3461_, lean_object* v_snd_3462_, lean_object* v_overlaps_3463_, lean_object* v_onRemaining_3464_, lean_object* v_remaining_3465_, lean_object* v_remaining_x27_3466_, lean_object* v___x_3467_, uint8_t v___x_3468_, lean_object* v_liftWith_3469_, lean_object* v_restoreM_3470_, lean_object* v_matcherName_3471_, lean_object* v___x_3472_, lean_object* v_aux1_3473_, lean_object* v_____r_3474_){
_start:
{
lean_object* v___x_3475_; lean_object* v___x_3476_; lean_object* v___x_3477_; lean_object* v___f_3478_; lean_object* v___x_3479_; lean_object* v___f_3480_; lean_object* v___x_3481_; lean_object* v___x_3482_; lean_object* v___x_3483_; 
v___x_3475_ = lean_array_get_size(v_alts_3438_);
v___x_3476_ = lean_box(v___x_3447_);
v___x_3477_ = lean_box(v_useSplitter_3448_);
lean_inc_n(v_inst_3444_, 2);
lean_inc(v___x_3442_);
lean_inc_n(v_toBind_3440_, 2);
lean_inc(v_toPure_3439_);
v___f_3478_ = lean_alloc_closure((void*)(l_Lean_Meta_MatcherApp_transform___redArg___lam__46___boxed), 21, 17);
lean_closure_set(v___f_3478_, 0, v___x_3475_);
lean_closure_set(v___f_3478_, 1, v_toPure_3439_);
lean_closure_set(v___f_3478_, 2, v_toBind_3440_);
lean_closure_set(v___f_3478_, 3, v___f_3441_);
lean_closure_set(v___f_3478_, 4, v___x_3442_);
lean_closure_set(v___f_3478_, 5, v___x_3443_);
lean_closure_set(v___f_3478_, 6, v_inst_3444_);
lean_closure_set(v___f_3478_, 7, v___x_3445_);
lean_closure_set(v___f_3478_, 8, v_toMonadExceptOf_3446_);
lean_closure_set(v___f_3478_, 9, v___x_3476_);
lean_closure_set(v___f_3478_, 10, v___x_3477_);
lean_closure_set(v___f_3478_, 11, v_onAlt_3449_);
lean_closure_set(v___f_3478_, 12, v___f_3450_);
lean_closure_set(v___f_3478_, 13, v_fst_3451_);
lean_closure_set(v___f_3478_, 14, v_inst_3452_);
lean_closure_set(v___f_3478_, 15, v_inst_3453_);
lean_closure_set(v___f_3478_, 16, v_numDiscrEqs_3454_);
v___x_3479_ = lean_box(v___x_3468_);
v___f_3480_ = lean_alloc_closure((void*)(l_Lean_Meta_MatcherApp_transform___redArg___lam__51___boxed), 26, 25);
lean_closure_set(v___f_3480_, 0, v_params_x27_3455_);
lean_closure_set(v___f_3480_, 1, v_fst_3456_);
lean_closure_set(v___f_3480_, 2, v_discrs_x27_3457_);
lean_closure_set(v___f_3480_, 3, v_fst_3458_);
lean_closure_set(v___f_3480_, 4, v_numParams_3459_);
lean_closure_set(v___f_3480_, 5, v_numDiscrs_3460_);
lean_closure_set(v___f_3480_, 6, v_altInfos_3461_);
lean_closure_set(v___f_3480_, 7, v_snd_3462_);
lean_closure_set(v___f_3480_, 8, v_overlaps_3463_);
lean_closure_set(v___f_3480_, 9, v_toPure_3439_);
lean_closure_set(v___f_3480_, 10, v_onRemaining_3464_);
lean_closure_set(v___f_3480_, 11, v_remaining_3465_);
lean_closure_set(v___f_3480_, 12, v_toBind_3440_);
lean_closure_set(v___f_3480_, 13, v_alts_3438_);
lean_closure_set(v___f_3480_, 14, v___x_3442_);
lean_closure_set(v___f_3480_, 15, v___x_3475_);
lean_closure_set(v___f_3480_, 16, v_remaining_x27_3466_);
lean_closure_set(v___f_3480_, 17, v___f_3478_);
lean_closure_set(v___f_3480_, 18, v_inst_3444_);
lean_closure_set(v___f_3480_, 19, v___x_3467_);
lean_closure_set(v___f_3480_, 20, v___x_3479_);
lean_closure_set(v___f_3480_, 21, v_liftWith_3469_);
lean_closure_set(v___f_3480_, 22, v_restoreM_3470_);
lean_closure_set(v___f_3480_, 23, v_matcherName_3471_);
lean_closure_set(v___f_3480_, 24, v___x_3472_);
v___x_3481_ = lean_alloc_closure((void*)(l_Lean_Meta_inferArgumentTypesN___boxed), 7, 2);
lean_closure_set(v___x_3481_, 0, v___x_3475_);
lean_closure_set(v___x_3481_, 1, v_aux1_3473_);
v___x_3482_ = lean_apply_2(v_inst_3444_, lean_box(0), v___x_3481_);
v___x_3483_ = lean_apply_4(v_toBind_3440_, lean_box(0), lean_box(0), v___x_3482_, v___f_3480_);
return v___x_3483_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_MatcherApp_transform___redArg___lam__52___boxed(lean_object** _args){
lean_object* v_alts_3484_ = _args[0];
lean_object* v_toPure_3485_ = _args[1];
lean_object* v_toBind_3486_ = _args[2];
lean_object* v___f_3487_ = _args[3];
lean_object* v___x_3488_ = _args[4];
lean_object* v___x_3489_ = _args[5];
lean_object* v_inst_3490_ = _args[6];
lean_object* v___x_3491_ = _args[7];
lean_object* v_toMonadExceptOf_3492_ = _args[8];
lean_object* v___x_3493_ = _args[9];
lean_object* v_useSplitter_3494_ = _args[10];
lean_object* v_onAlt_3495_ = _args[11];
lean_object* v___f_3496_ = _args[12];
lean_object* v_fst_3497_ = _args[13];
lean_object* v_inst_3498_ = _args[14];
lean_object* v_inst_3499_ = _args[15];
lean_object* v_numDiscrEqs_3500_ = _args[16];
lean_object* v_params_x27_3501_ = _args[17];
lean_object* v_fst_3502_ = _args[18];
lean_object* v_discrs_x27_3503_ = _args[19];
lean_object* v_fst_3504_ = _args[20];
lean_object* v_numParams_3505_ = _args[21];
lean_object* v_numDiscrs_3506_ = _args[22];
lean_object* v_altInfos_3507_ = _args[23];
lean_object* v_snd_3508_ = _args[24];
lean_object* v_overlaps_3509_ = _args[25];
lean_object* v_onRemaining_3510_ = _args[26];
lean_object* v_remaining_3511_ = _args[27];
lean_object* v_remaining_x27_3512_ = _args[28];
lean_object* v___x_3513_ = _args[29];
lean_object* v___x_3514_ = _args[30];
lean_object* v_liftWith_3515_ = _args[31];
lean_object* v_restoreM_3516_ = _args[32];
lean_object* v_matcherName_3517_ = _args[33];
lean_object* v___x_3518_ = _args[34];
lean_object* v_aux1_3519_ = _args[35];
lean_object* v_____r_3520_ = _args[36];
_start:
{
uint8_t v___x_14570__boxed_3521_; uint8_t v_useSplitter_boxed_3522_; uint8_t v___x_14577__boxed_3523_; lean_object* v_res_3524_; 
v___x_14570__boxed_3521_ = lean_unbox(v___x_3493_);
v_useSplitter_boxed_3522_ = lean_unbox(v_useSplitter_3494_);
v___x_14577__boxed_3523_ = lean_unbox(v___x_3514_);
v_res_3524_ = l_Lean_Meta_MatcherApp_transform___redArg___lam__52(v_alts_3484_, v_toPure_3485_, v_toBind_3486_, v___f_3487_, v___x_3488_, v___x_3489_, v_inst_3490_, v___x_3491_, v_toMonadExceptOf_3492_, v___x_14570__boxed_3521_, v_useSplitter_boxed_3522_, v_onAlt_3495_, v___f_3496_, v_fst_3497_, v_inst_3498_, v_inst_3499_, v_numDiscrEqs_3500_, v_params_x27_3501_, v_fst_3502_, v_discrs_x27_3503_, v_fst_3504_, v_numParams_3505_, v_numDiscrs_3506_, v_altInfos_3507_, v_snd_3508_, v_overlaps_3509_, v_onRemaining_3510_, v_remaining_3511_, v_remaining_x27_3512_, v___x_3513_, v___x_14577__boxed_3523_, v_liftWith_3515_, v_restoreM_3516_, v_matcherName_3517_, v___x_3518_, v_aux1_3519_, v_____r_3520_);
return v_res_3524_;
}
}
static lean_object* _init_l_Lean_Meta_MatcherApp_transform___redArg___lam__55___closed__1(void){
_start:
{
lean_object* v___x_3526_; lean_object* v___x_3527_; 
v___x_3526_ = ((lean_object*)(l_Lean_Meta_MatcherApp_transform___redArg___lam__55___closed__0));
v___x_3527_ = l_Lean_stringToMessageData(v___x_3526_);
return v___x_3527_;
}
}
static lean_object* _init_l_Lean_Meta_MatcherApp_transform___redArg___lam__55___closed__3(void){
_start:
{
lean_object* v___x_3529_; lean_object* v___x_3530_; 
v___x_3529_ = ((lean_object*)(l_Lean_Meta_MatcherApp_transform___redArg___lam__55___closed__2));
v___x_3530_ = l_Lean_stringToMessageData(v___x_3529_);
return v___x_3530_;
}
}
static lean_object* _init_l_Lean_Meta_MatcherApp_transform___redArg___lam__55___closed__5(void){
_start:
{
lean_object* v___x_3532_; lean_object* v___x_3533_; 
v___x_3532_ = ((lean_object*)(l_Lean_Meta_MatcherApp_transform___redArg___lam__55___closed__4));
v___x_3533_ = l_Lean_stringToMessageData(v___x_3532_);
return v___x_3533_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_MatcherApp_transform___redArg___lam__55(lean_object* v_numParams_3534_, lean_object* v_numDiscrs_3535_, lean_object* v_altInfos_3536_, lean_object* v_uElimPos_x3f_3537_, lean_object* v_snd_3538_, lean_object* v_overlaps_3539_, lean_object* v_matcherName_3540_, lean_object* v_matcherLevels_3541_, lean_object* v_params_x27_3542_, lean_object* v_fst_3543_, lean_object* v_discrs_x27_3544_, lean_object* v_toPure_3545_, lean_object* v_onRemaining_3546_, lean_object* v_remaining_3547_, lean_object* v_toBind_3548_, lean_object* v_inst_3549_, lean_object* v_alts_3550_, lean_object* v___f_3551_, uint8_t v___x_3552_, lean_object* v_inst_3553_, lean_object* v_remaining_x27_3554_, lean_object* v_onAlt_3555_, lean_object* v_inst_3556_, lean_object* v___f_3557_, lean_object* v_matcherApp_3558_, lean_object* v___x_3559_, uint8_t v_useSplitter_3560_, uint8_t v_isCasesOn_3561_, lean_object* v___f_3562_, lean_object* v___x_3563_, lean_object* v___x_3564_, lean_object* v_toMonadExceptOf_3565_, lean_object* v___f_3566_, lean_object* v_numDiscrEqs_3567_, lean_object* v_____s_3568_){
_start:
{
lean_object* v_snd_3569_; lean_object* v_fst_3570_; lean_object* v___x_3572_; uint8_t v_isShared_3573_; uint8_t v_isSharedCheck_3636_; 
v_snd_3569_ = lean_ctor_get(v_____s_3568_, 1);
v_fst_3570_ = lean_ctor_get(v_____s_3568_, 0);
v_isSharedCheck_3636_ = !lean_is_exclusive(v_____s_3568_);
if (v_isSharedCheck_3636_ == 0)
{
v___x_3572_ = v_____s_3568_;
v_isShared_3573_ = v_isSharedCheck_3636_;
goto v_resetjp_3571_;
}
else
{
lean_inc(v_snd_3569_);
lean_inc(v_fst_3570_);
lean_dec(v_____s_3568_);
v___x_3572_ = lean_box(0);
v_isShared_3573_ = v_isSharedCheck_3636_;
goto v_resetjp_3571_;
}
v_resetjp_3571_:
{
lean_object* v_fst_3574_; lean_object* v___x_3576_; uint8_t v_isShared_3577_; uint8_t v_isSharedCheck_3634_; 
v_fst_3574_ = lean_ctor_get(v_snd_3569_, 0);
v_isSharedCheck_3634_ = !lean_is_exclusive(v_snd_3569_);
if (v_isSharedCheck_3634_ == 0)
{
lean_object* v_unused_3635_; 
v_unused_3635_ = lean_ctor_get(v_snd_3569_, 1);
lean_dec(v_unused_3635_);
v___x_3576_ = v_snd_3569_;
v_isShared_3577_ = v_isSharedCheck_3634_;
goto v_resetjp_3575_;
}
else
{
lean_inc(v_fst_3574_);
lean_dec(v_snd_3569_);
v___x_3576_ = lean_box(0);
v_isShared_3577_ = v_isSharedCheck_3634_;
goto v_resetjp_3575_;
}
v_resetjp_3575_:
{
lean_object* v___f_3578_; 
lean_inc(v_toBind_3548_);
lean_inc_ref(v_remaining_3547_);
lean_inc(v_onRemaining_3546_);
lean_inc(v_toPure_3545_);
lean_inc_ref(v_discrs_x27_3544_);
lean_inc_ref(v_fst_3543_);
lean_inc_ref(v_params_x27_3542_);
lean_inc_ref(v_matcherLevels_3541_);
lean_inc(v_matcherName_3540_);
lean_inc_ref(v_overlaps_3539_);
lean_inc_ref(v_snd_3538_);
lean_inc_ref(v_altInfos_3536_);
lean_inc(v_numDiscrs_3535_);
lean_inc(v_numParams_3534_);
lean_inc(v_fst_3570_);
v___f_3578_ = lean_alloc_closure((void*)(l_Lean_Meta_MatcherApp_transform___redArg___lam__21___boxed), 17, 16);
lean_closure_set(v___f_3578_, 0, v_fst_3570_);
lean_closure_set(v___f_3578_, 1, v_numParams_3534_);
lean_closure_set(v___f_3578_, 2, v_numDiscrs_3535_);
lean_closure_set(v___f_3578_, 3, v_altInfos_3536_);
lean_closure_set(v___f_3578_, 4, v_uElimPos_x3f_3537_);
lean_closure_set(v___f_3578_, 5, v_snd_3538_);
lean_closure_set(v___f_3578_, 6, v_overlaps_3539_);
lean_closure_set(v___f_3578_, 7, v_matcherName_3540_);
lean_closure_set(v___f_3578_, 8, v_matcherLevels_3541_);
lean_closure_set(v___f_3578_, 9, v_params_x27_3542_);
lean_closure_set(v___f_3578_, 10, v_fst_3543_);
lean_closure_set(v___f_3578_, 11, v_discrs_x27_3544_);
lean_closure_set(v___f_3578_, 12, v_toPure_3545_);
lean_closure_set(v___f_3578_, 13, v_onRemaining_3546_);
lean_closure_set(v___f_3578_, 14, v_remaining_3547_);
lean_closure_set(v___f_3578_, 15, v_toBind_3548_);
if (v_useSplitter_3560_ == 0)
{
lean_del_object(v___x_3572_);
lean_dec(v_fst_3570_);
lean_dec(v_numDiscrEqs_3567_);
lean_dec(v___f_3566_);
lean_dec_ref(v_toMonadExceptOf_3565_);
lean_dec(v___x_3564_);
lean_dec(v___x_3563_);
lean_dec(v___f_3562_);
lean_dec_ref(v_remaining_3547_);
lean_dec(v_onRemaining_3546_);
lean_dec_ref(v_overlaps_3539_);
lean_dec_ref(v_snd_3538_);
lean_dec_ref(v_altInfos_3536_);
lean_dec(v_numDiscrs_3535_);
lean_dec(v_numParams_3534_);
goto v___jp_3579_;
}
else
{
if (v_isCasesOn_3561_ == 0)
{
lean_object* v_liftWith_3606_; lean_object* v_restoreM_3607_; lean_object* v___x_3608_; lean_object* v___x_3609_; lean_object* v_aux1_3610_; lean_object* v_aux1_3611_; lean_object* v_aux1_3612_; lean_object* v___x_3613_; lean_object* v___x_3614_; lean_object* v___x_3616_; 
lean_dec_ref(v___f_3578_);
lean_del_object(v___x_3576_);
lean_dec_ref(v_matcherApp_3558_);
lean_dec(v___f_3557_);
lean_dec(v___f_3551_);
v_liftWith_3606_ = lean_ctor_get(v_inst_3549_, 0);
lean_inc(v_liftWith_3606_);
v_restoreM_3607_ = lean_ctor_get(v_inst_3549_, 1);
lean_inc(v_restoreM_3607_);
v___x_3608_ = lean_array_to_list(v_matcherLevels_3541_);
lean_inc(v___x_3608_);
lean_inc(v_matcherName_3540_);
v___x_3609_ = l_Lean_mkConst(v_matcherName_3540_, v___x_3608_);
v_aux1_3610_ = l_Lean_mkAppN(v___x_3609_, v_params_x27_3542_);
lean_inc_ref(v_fst_3543_);
v_aux1_3611_ = l_Lean_Expr_app___override(v_aux1_3610_, v_fst_3543_);
v_aux1_3612_ = l_Lean_mkAppN(v_aux1_3611_, v_discrs_x27_3544_);
lean_inc_ref(v_aux1_3612_);
v___x_3613_ = l_Lean_indentExpr(v_aux1_3612_);
v___x_3614_ = lean_obj_once(&l_Lean_Meta_MatcherApp_transform___redArg___lam__55___closed__3, &l_Lean_Meta_MatcherApp_transform___redArg___lam__55___closed__3_once, _init_l_Lean_Meta_MatcherApp_transform___redArg___lam__55___closed__3);
if (v_isShared_3573_ == 0)
{
lean_ctor_set_tag(v___x_3572_, 8);
lean_ctor_set(v___x_3572_, 1, v___x_3613_);
lean_ctor_set(v___x_3572_, 0, v___x_3614_);
v___x_3616_ = v___x_3572_;
goto v_reusejp_3615_;
}
else
{
lean_object* v_reuseFailAlloc_3633_; 
v_reuseFailAlloc_3633_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3633_, 0, v___x_3614_);
lean_ctor_set(v_reuseFailAlloc_3633_, 1, v___x_3613_);
v___x_3616_ = v_reuseFailAlloc_3633_;
goto v_reusejp_3615_;
}
v_reusejp_3615_:
{
lean_object* v___x_3617_; lean_object* v___x_3618_; lean_object* v___f_3619_; uint8_t v___x_3620_; lean_object* v___x_3621_; lean_object* v___x_3622_; lean_object* v___x_3623_; lean_object* v___f_3624_; lean_object* v___x_3625_; lean_object* v___x_3626_; lean_object* v___x_3627_; lean_object* v___f_3628_; lean_object* v___x_3629_; lean_object* v___x_3630_; lean_object* v___x_3631_; lean_object* v___x_3632_; 
v___x_3617_ = lean_obj_once(&l_Lean_Meta_MatcherApp_transform___redArg___lam__55___closed__5, &l_Lean_Meta_MatcherApp_transform___redArg___lam__55___closed__5_once, _init_l_Lean_Meta_MatcherApp_transform___redArg___lam__55___closed__5);
v___x_3618_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3618_, 0, v___x_3616_);
lean_ctor_set(v___x_3618_, 1, v___x_3617_);
v___f_3619_ = lean_alloc_closure((void*)(l_Lean_Meta_MatcherApp_transform___redArg___lam__32), 2, 1);
lean_closure_set(v___f_3619_, 0, v___x_3618_);
v___x_3620_ = 0;
v___x_3621_ = lean_box(v___x_3552_);
v___x_3622_ = lean_box(v_useSplitter_3560_);
v___x_3623_ = lean_box(v___x_3620_);
lean_inc_ref(v_aux1_3612_);
lean_inc(v_restoreM_3607_);
lean_inc(v_liftWith_3606_);
lean_inc(v_inst_3553_);
lean_inc_n(v_toBind_3548_, 2);
v___f_3624_ = lean_alloc_closure((void*)(l_Lean_Meta_MatcherApp_transform___redArg___lam__52___boxed), 37, 36);
lean_closure_set(v___f_3624_, 0, v_alts_3550_);
lean_closure_set(v___f_3624_, 1, v_toPure_3545_);
lean_closure_set(v___f_3624_, 2, v_toBind_3548_);
lean_closure_set(v___f_3624_, 3, v___f_3562_);
lean_closure_set(v___f_3624_, 4, v___x_3559_);
lean_closure_set(v___f_3624_, 5, v___x_3563_);
lean_closure_set(v___f_3624_, 6, v_inst_3553_);
lean_closure_set(v___f_3624_, 7, v___x_3564_);
lean_closure_set(v___f_3624_, 8, v_toMonadExceptOf_3565_);
lean_closure_set(v___f_3624_, 9, v___x_3621_);
lean_closure_set(v___f_3624_, 10, v___x_3622_);
lean_closure_set(v___f_3624_, 11, v_onAlt_3555_);
lean_closure_set(v___f_3624_, 12, v___f_3566_);
lean_closure_set(v___f_3624_, 13, v_fst_3574_);
lean_closure_set(v___f_3624_, 14, v_inst_3549_);
lean_closure_set(v___f_3624_, 15, v_inst_3556_);
lean_closure_set(v___f_3624_, 16, v_numDiscrEqs_3567_);
lean_closure_set(v___f_3624_, 17, v_params_x27_3542_);
lean_closure_set(v___f_3624_, 18, v_fst_3543_);
lean_closure_set(v___f_3624_, 19, v_discrs_x27_3544_);
lean_closure_set(v___f_3624_, 20, v_fst_3570_);
lean_closure_set(v___f_3624_, 21, v_numParams_3534_);
lean_closure_set(v___f_3624_, 22, v_numDiscrs_3535_);
lean_closure_set(v___f_3624_, 23, v_altInfos_3536_);
lean_closure_set(v___f_3624_, 24, v_snd_3538_);
lean_closure_set(v___f_3624_, 25, v_overlaps_3539_);
lean_closure_set(v___f_3624_, 26, v_onRemaining_3546_);
lean_closure_set(v___f_3624_, 27, v_remaining_3547_);
lean_closure_set(v___f_3624_, 28, v_remaining_x27_3554_);
lean_closure_set(v___f_3624_, 29, v___x_3617_);
lean_closure_set(v___f_3624_, 30, v___x_3623_);
lean_closure_set(v___f_3624_, 31, v_liftWith_3606_);
lean_closure_set(v___f_3624_, 32, v_restoreM_3607_);
lean_closure_set(v___f_3624_, 33, v_matcherName_3540_);
lean_closure_set(v___f_3624_, 34, v___x_3608_);
lean_closure_set(v___f_3624_, 35, v_aux1_3612_);
v___x_3625_ = lean_box(v___x_3620_);
v___x_3626_ = lean_alloc_closure((void*)(l_Lean_Meta_check___boxed), 7, 2);
lean_closure_set(v___x_3626_, 0, v_aux1_3612_);
lean_closure_set(v___x_3626_, 1, v___x_3625_);
v___x_3627_ = lean_apply_2(v_inst_3553_, lean_box(0), v___x_3626_);
v___f_3628_ = lean_alloc_closure((void*)(l_Lean_Meta_MatcherApp_transform___redArg___lam__33___boxed), 8, 2);
lean_closure_set(v___f_3628_, 0, v___x_3627_);
lean_closure_set(v___f_3628_, 1, v___f_3619_);
v___x_3629_ = lean_apply_2(v_liftWith_3606_, lean_box(0), v___f_3628_);
v___x_3630_ = lean_apply_1(v_restoreM_3607_, lean_box(0));
v___x_3631_ = lean_apply_4(v_toBind_3548_, lean_box(0), lean_box(0), v___x_3629_, v___x_3630_);
v___x_3632_ = lean_apply_4(v_toBind_3548_, lean_box(0), lean_box(0), v___x_3631_, v___f_3624_);
return v___x_3632_;
}
}
else
{
lean_del_object(v___x_3572_);
lean_dec(v_fst_3570_);
lean_dec(v_numDiscrEqs_3567_);
lean_dec(v___f_3566_);
lean_dec_ref(v_toMonadExceptOf_3565_);
lean_dec(v___x_3564_);
lean_dec(v___x_3563_);
lean_dec(v___f_3562_);
lean_dec_ref(v_remaining_3547_);
lean_dec(v_onRemaining_3546_);
lean_dec_ref(v_overlaps_3539_);
lean_dec_ref(v_snd_3538_);
lean_dec_ref(v_altInfos_3536_);
lean_dec(v_numDiscrs_3535_);
lean_dec(v_numParams_3534_);
goto v___jp_3579_;
}
}
v___jp_3579_:
{
lean_object* v_liftWith_3580_; lean_object* v_restoreM_3581_; lean_object* v___x_3582_; lean_object* v___x_3583_; lean_object* v_aux_3584_; lean_object* v_aux_3585_; lean_object* v_aux_3586_; lean_object* v___x_3587_; uint8_t v___x_3588_; lean_object* v___x_3589_; lean_object* v___x_3590_; lean_object* v___f_3591_; lean_object* v___x_3592_; lean_object* v___x_3594_; 
v_liftWith_3580_ = lean_ctor_get(v_inst_3549_, 0);
lean_inc(v_liftWith_3580_);
v_restoreM_3581_ = lean_ctor_get(v_inst_3549_, 1);
lean_inc(v_restoreM_3581_);
v___x_3582_ = lean_array_to_list(v_matcherLevels_3541_);
v___x_3583_ = l_Lean_mkConst(v_matcherName_3540_, v___x_3582_);
v_aux_3584_ = l_Lean_mkAppN(v___x_3583_, v_params_x27_3542_);
lean_dec_ref(v_params_x27_3542_);
v_aux_3585_ = l_Lean_Expr_app___override(v_aux_3584_, v_fst_3543_);
v_aux_3586_ = l_Lean_mkAppN(v_aux_3585_, v_discrs_x27_3544_);
lean_dec_ref(v_discrs_x27_3544_);
lean_inc_ref_n(v_aux_3586_, 2);
v___x_3587_ = l_Lean_indentExpr(v_aux_3586_);
v___x_3588_ = 1;
v___x_3589_ = lean_box(v___x_3552_);
v___x_3590_ = lean_box(v___x_3588_);
lean_inc(v_inst_3553_);
lean_inc(v_toBind_3548_);
v___f_3591_ = lean_alloc_closure((void*)(l_Lean_Meta_MatcherApp_transform___redArg___lam__31___boxed), 18, 17);
lean_closure_set(v___f_3591_, 0, v_alts_3550_);
lean_closure_set(v___f_3591_, 1, v_toPure_3545_);
lean_closure_set(v___f_3591_, 2, v_toBind_3548_);
lean_closure_set(v___f_3591_, 3, v___f_3551_);
lean_closure_set(v___f_3591_, 4, v___x_3589_);
lean_closure_set(v___f_3591_, 5, v___x_3590_);
lean_closure_set(v___f_3591_, 6, v_inst_3553_);
lean_closure_set(v___f_3591_, 7, v_remaining_x27_3554_);
lean_closure_set(v___f_3591_, 8, v_onAlt_3555_);
lean_closure_set(v___f_3591_, 9, v_inst_3549_);
lean_closure_set(v___f_3591_, 10, v_inst_3556_);
lean_closure_set(v___f_3591_, 11, v___f_3557_);
lean_closure_set(v___f_3591_, 12, v_fst_3574_);
lean_closure_set(v___f_3591_, 13, v_matcherApp_3558_);
lean_closure_set(v___f_3591_, 14, v___x_3559_);
lean_closure_set(v___f_3591_, 15, v___f_3578_);
lean_closure_set(v___f_3591_, 16, v_aux_3586_);
v___x_3592_ = lean_obj_once(&l_Lean_Meta_MatcherApp_transform___redArg___lam__55___closed__1, &l_Lean_Meta_MatcherApp_transform___redArg___lam__55___closed__1_once, _init_l_Lean_Meta_MatcherApp_transform___redArg___lam__55___closed__1);
if (v_isShared_3577_ == 0)
{
lean_ctor_set_tag(v___x_3576_, 8);
lean_ctor_set(v___x_3576_, 1, v___x_3587_);
lean_ctor_set(v___x_3576_, 0, v___x_3592_);
v___x_3594_ = v___x_3576_;
goto v_reusejp_3593_;
}
else
{
lean_object* v_reuseFailAlloc_3605_; 
v_reuseFailAlloc_3605_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3605_, 0, v___x_3592_);
lean_ctor_set(v_reuseFailAlloc_3605_, 1, v___x_3587_);
v___x_3594_ = v_reuseFailAlloc_3605_;
goto v_reusejp_3593_;
}
v_reusejp_3593_:
{
lean_object* v___f_3595_; uint8_t v___x_3596_; lean_object* v___x_3597_; lean_object* v___x_3598_; lean_object* v___x_3599_; lean_object* v___f_3600_; lean_object* v___x_3601_; lean_object* v___x_3602_; lean_object* v___x_3603_; lean_object* v___x_3604_; 
v___f_3595_ = lean_alloc_closure((void*)(l_Lean_Meta_MatcherApp_transform___redArg___lam__32), 2, 1);
lean_closure_set(v___f_3595_, 0, v___x_3594_);
v___x_3596_ = 0;
v___x_3597_ = lean_box(v___x_3596_);
v___x_3598_ = lean_alloc_closure((void*)(l_Lean_Meta_check___boxed), 7, 2);
lean_closure_set(v___x_3598_, 0, v_aux_3586_);
lean_closure_set(v___x_3598_, 1, v___x_3597_);
v___x_3599_ = lean_apply_2(v_inst_3553_, lean_box(0), v___x_3598_);
v___f_3600_ = lean_alloc_closure((void*)(l_Lean_Meta_MatcherApp_transform___redArg___lam__33___boxed), 8, 2);
lean_closure_set(v___f_3600_, 0, v___x_3599_);
lean_closure_set(v___f_3600_, 1, v___f_3595_);
v___x_3601_ = lean_apply_2(v_liftWith_3580_, lean_box(0), v___f_3600_);
v___x_3602_ = lean_apply_1(v_restoreM_3581_, lean_box(0));
lean_inc(v_toBind_3548_);
v___x_3603_ = lean_apply_4(v_toBind_3548_, lean_box(0), lean_box(0), v___x_3601_, v___x_3602_);
v___x_3604_ = lean_apply_4(v_toBind_3548_, lean_box(0), lean_box(0), v___x_3603_, v___f_3591_);
return v___x_3604_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_MatcherApp_transform___redArg___lam__55___boxed(lean_object** _args){
lean_object* v_numParams_3637_ = _args[0];
lean_object* v_numDiscrs_3638_ = _args[1];
lean_object* v_altInfos_3639_ = _args[2];
lean_object* v_uElimPos_x3f_3640_ = _args[3];
lean_object* v_snd_3641_ = _args[4];
lean_object* v_overlaps_3642_ = _args[5];
lean_object* v_matcherName_3643_ = _args[6];
lean_object* v_matcherLevels_3644_ = _args[7];
lean_object* v_params_x27_3645_ = _args[8];
lean_object* v_fst_3646_ = _args[9];
lean_object* v_discrs_x27_3647_ = _args[10];
lean_object* v_toPure_3648_ = _args[11];
lean_object* v_onRemaining_3649_ = _args[12];
lean_object* v_remaining_3650_ = _args[13];
lean_object* v_toBind_3651_ = _args[14];
lean_object* v_inst_3652_ = _args[15];
lean_object* v_alts_3653_ = _args[16];
lean_object* v___f_3654_ = _args[17];
lean_object* v___x_3655_ = _args[18];
lean_object* v_inst_3656_ = _args[19];
lean_object* v_remaining_x27_3657_ = _args[20];
lean_object* v_onAlt_3658_ = _args[21];
lean_object* v_inst_3659_ = _args[22];
lean_object* v___f_3660_ = _args[23];
lean_object* v_matcherApp_3661_ = _args[24];
lean_object* v___x_3662_ = _args[25];
lean_object* v_useSplitter_3663_ = _args[26];
lean_object* v_isCasesOn_3664_ = _args[27];
lean_object* v___f_3665_ = _args[28];
lean_object* v___x_3666_ = _args[29];
lean_object* v___x_3667_ = _args[30];
lean_object* v_toMonadExceptOf_3668_ = _args[31];
lean_object* v___f_3669_ = _args[32];
lean_object* v_numDiscrEqs_3670_ = _args[33];
lean_object* v_____s_3671_ = _args[34];
_start:
{
uint8_t v___x_14650__boxed_3672_; uint8_t v_useSplitter_boxed_3673_; uint8_t v_isCasesOn_boxed_3674_; lean_object* v_res_3675_; 
v___x_14650__boxed_3672_ = lean_unbox(v___x_3655_);
v_useSplitter_boxed_3673_ = lean_unbox(v_useSplitter_3663_);
v_isCasesOn_boxed_3674_ = lean_unbox(v_isCasesOn_3664_);
v_res_3675_ = l_Lean_Meta_MatcherApp_transform___redArg___lam__55(v_numParams_3637_, v_numDiscrs_3638_, v_altInfos_3639_, v_uElimPos_x3f_3640_, v_snd_3641_, v_overlaps_3642_, v_matcherName_3643_, v_matcherLevels_3644_, v_params_x27_3645_, v_fst_3646_, v_discrs_x27_3647_, v_toPure_3648_, v_onRemaining_3649_, v_remaining_3650_, v_toBind_3651_, v_inst_3652_, v_alts_3653_, v___f_3654_, v___x_14650__boxed_3672_, v_inst_3656_, v_remaining_x27_3657_, v_onAlt_3658_, v_inst_3659_, v___f_3660_, v_matcherApp_3661_, v___x_3662_, v_useSplitter_boxed_3673_, v_isCasesOn_boxed_3674_, v___f_3665_, v___x_3666_, v___x_3667_, v_toMonadExceptOf_3668_, v___f_3669_, v_numDiscrEqs_3670_, v_____s_3671_);
return v_res_3675_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_MatcherApp_transform___redArg___lam__54(lean_object* v_numParams_3676_, lean_object* v_numDiscrs_3677_, lean_object* v_altInfos_3678_, lean_object* v_uElimPos_x3f_3679_, lean_object* v_snd_3680_, lean_object* v_overlaps_3681_, lean_object* v_matcherName_3682_, lean_object* v_params_x27_3683_, lean_object* v_fst_3684_, lean_object* v_discrs_x27_3685_, lean_object* v_toPure_3686_, lean_object* v_onRemaining_3687_, lean_object* v_remaining_3688_, lean_object* v_toBind_3689_, lean_object* v_inst_3690_, lean_object* v_alts_3691_, lean_object* v___f_3692_, uint8_t v___x_3693_, lean_object* v_inst_3694_, lean_object* v_onAlt_3695_, lean_object* v_inst_3696_, lean_object* v___f_3697_, lean_object* v_matcherApp_3698_, uint8_t v_useSplitter_3699_, uint8_t v_isCasesOn_3700_, lean_object* v___f_3701_, lean_object* v___x_3702_, lean_object* v___x_3703_, lean_object* v_toMonadExceptOf_3704_, lean_object* v___f_3705_, lean_object* v_numDiscrEqs_3706_, lean_object* v_fst_3707_, lean_object* v___f_3708_, lean_object* v_matcherLevels_3709_){
_start:
{
lean_object* v___x_3710_; lean_object* v_remaining_x27_3711_; lean_object* v___x_3712_; lean_object* v___x_3713_; lean_object* v___x_3714_; lean_object* v___f_3715_; lean_object* v___x_3716_; lean_object* v___x_3717_; lean_object* v___x_3718_; lean_object* v___x_3719_; lean_object* v___x_3720_; lean_object* v___x_3721_; size_t v_sz_3722_; size_t v___x_3723_; lean_object* v___x_3724_; lean_object* v___x_3725_; 
v___x_3710_ = lean_unsigned_to_nat(0u);
v_remaining_x27_3711_ = ((lean_object*)(l_Lean_Meta_MatcherApp_refineThrough___lam__0___closed__0));
v___x_3712_ = lean_box(v___x_3693_);
v___x_3713_ = lean_box(v_useSplitter_3699_);
v___x_3714_ = lean_box(v_isCasesOn_3700_);
lean_inc_ref(v_inst_3696_);
lean_inc(v_toBind_3689_);
lean_inc_ref(v_discrs_x27_3685_);
v___f_3715_ = lean_alloc_closure((void*)(l_Lean_Meta_MatcherApp_transform___redArg___lam__55___boxed), 35, 34);
lean_closure_set(v___f_3715_, 0, v_numParams_3676_);
lean_closure_set(v___f_3715_, 1, v_numDiscrs_3677_);
lean_closure_set(v___f_3715_, 2, v_altInfos_3678_);
lean_closure_set(v___f_3715_, 3, v_uElimPos_x3f_3679_);
lean_closure_set(v___f_3715_, 4, v_snd_3680_);
lean_closure_set(v___f_3715_, 5, v_overlaps_3681_);
lean_closure_set(v___f_3715_, 6, v_matcherName_3682_);
lean_closure_set(v___f_3715_, 7, v_matcherLevels_3709_);
lean_closure_set(v___f_3715_, 8, v_params_x27_3683_);
lean_closure_set(v___f_3715_, 9, v_fst_3684_);
lean_closure_set(v___f_3715_, 10, v_discrs_x27_3685_);
lean_closure_set(v___f_3715_, 11, v_toPure_3686_);
lean_closure_set(v___f_3715_, 12, v_onRemaining_3687_);
lean_closure_set(v___f_3715_, 13, v_remaining_3688_);
lean_closure_set(v___f_3715_, 14, v_toBind_3689_);
lean_closure_set(v___f_3715_, 15, v_inst_3690_);
lean_closure_set(v___f_3715_, 16, v_alts_3691_);
lean_closure_set(v___f_3715_, 17, v___f_3692_);
lean_closure_set(v___f_3715_, 18, v___x_3712_);
lean_closure_set(v___f_3715_, 19, v_inst_3694_);
lean_closure_set(v___f_3715_, 20, v_remaining_x27_3711_);
lean_closure_set(v___f_3715_, 21, v_onAlt_3695_);
lean_closure_set(v___f_3715_, 22, v_inst_3696_);
lean_closure_set(v___f_3715_, 23, v___f_3697_);
lean_closure_set(v___f_3715_, 24, v_matcherApp_3698_);
lean_closure_set(v___f_3715_, 25, v___x_3710_);
lean_closure_set(v___f_3715_, 26, v___x_3713_);
lean_closure_set(v___f_3715_, 27, v___x_3714_);
lean_closure_set(v___f_3715_, 28, v___f_3701_);
lean_closure_set(v___f_3715_, 29, v___x_3702_);
lean_closure_set(v___f_3715_, 30, v___x_3703_);
lean_closure_set(v___f_3715_, 31, v_toMonadExceptOf_3704_);
lean_closure_set(v___f_3715_, 32, v___f_3705_);
lean_closure_set(v___f_3715_, 33, v_numDiscrEqs_3706_);
v___x_3716_ = l_Array_reverse___redArg(v_fst_3707_);
v___x_3717_ = lean_array_get_size(v___x_3716_);
v___x_3718_ = l_Array_toSubarray___redArg(v___x_3716_, v___x_3710_, v___x_3717_);
v___x_3719_ = l_Array_reverse___redArg(v_discrs_x27_3685_);
v___x_3720_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3720_, 0, v___x_3710_);
lean_ctor_set(v___x_3720_, 1, v___x_3718_);
v___x_3721_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3721_, 0, v_remaining_x27_3711_);
lean_ctor_set(v___x_3721_, 1, v___x_3720_);
v_sz_3722_ = lean_array_size(v___x_3719_);
v___x_3723_ = ((size_t)0ULL);
v___x_3724_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop(lean_box(0), lean_box(0), lean_box(0), v_inst_3696_, v___x_3719_, v___f_3708_, v_sz_3722_, v___x_3723_, v___x_3721_);
v___x_3725_ = lean_apply_4(v_toBind_3689_, lean_box(0), lean_box(0), v___x_3724_, v___f_3715_);
return v___x_3725_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_MatcherApp_transform___redArg___lam__54___boxed(lean_object** _args){
lean_object* v_numParams_3726_ = _args[0];
lean_object* v_numDiscrs_3727_ = _args[1];
lean_object* v_altInfos_3728_ = _args[2];
lean_object* v_uElimPos_x3f_3729_ = _args[3];
lean_object* v_snd_3730_ = _args[4];
lean_object* v_overlaps_3731_ = _args[5];
lean_object* v_matcherName_3732_ = _args[6];
lean_object* v_params_x27_3733_ = _args[7];
lean_object* v_fst_3734_ = _args[8];
lean_object* v_discrs_x27_3735_ = _args[9];
lean_object* v_toPure_3736_ = _args[10];
lean_object* v_onRemaining_3737_ = _args[11];
lean_object* v_remaining_3738_ = _args[12];
lean_object* v_toBind_3739_ = _args[13];
lean_object* v_inst_3740_ = _args[14];
lean_object* v_alts_3741_ = _args[15];
lean_object* v___f_3742_ = _args[16];
lean_object* v___x_3743_ = _args[17];
lean_object* v_inst_3744_ = _args[18];
lean_object* v_onAlt_3745_ = _args[19];
lean_object* v_inst_3746_ = _args[20];
lean_object* v___f_3747_ = _args[21];
lean_object* v_matcherApp_3748_ = _args[22];
lean_object* v_useSplitter_3749_ = _args[23];
lean_object* v_isCasesOn_3750_ = _args[24];
lean_object* v___f_3751_ = _args[25];
lean_object* v___x_3752_ = _args[26];
lean_object* v___x_3753_ = _args[27];
lean_object* v_toMonadExceptOf_3754_ = _args[28];
lean_object* v___f_3755_ = _args[29];
lean_object* v_numDiscrEqs_3756_ = _args[30];
lean_object* v_fst_3757_ = _args[31];
lean_object* v___f_3758_ = _args[32];
lean_object* v_matcherLevels_3759_ = _args[33];
_start:
{
uint8_t v___x_14812__boxed_3760_; uint8_t v_useSplitter_boxed_3761_; uint8_t v_isCasesOn_boxed_3762_; lean_object* v_res_3763_; 
v___x_14812__boxed_3760_ = lean_unbox(v___x_3743_);
v_useSplitter_boxed_3761_ = lean_unbox(v_useSplitter_3749_);
v_isCasesOn_boxed_3762_ = lean_unbox(v_isCasesOn_3750_);
v_res_3763_ = l_Lean_Meta_MatcherApp_transform___redArg___lam__54(v_numParams_3726_, v_numDiscrs_3727_, v_altInfos_3728_, v_uElimPos_x3f_3729_, v_snd_3730_, v_overlaps_3731_, v_matcherName_3732_, v_params_x27_3733_, v_fst_3734_, v_discrs_x27_3735_, v_toPure_3736_, v_onRemaining_3737_, v_remaining_3738_, v_toBind_3739_, v_inst_3740_, v_alts_3741_, v___f_3742_, v___x_14812__boxed_3760_, v_inst_3744_, v_onAlt_3745_, v_inst_3746_, v___f_3747_, v_matcherApp_3748_, v_useSplitter_boxed_3761_, v_isCasesOn_boxed_3762_, v___f_3751_, v___x_3752_, v___x_3753_, v_toMonadExceptOf_3754_, v___f_3755_, v_numDiscrEqs_3756_, v_fst_3757_, v___f_3758_, v_matcherLevels_3759_);
return v_res_3763_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_MatcherApp_transform___redArg___lam__56(lean_object* v___f_3764_, lean_object* v_matcherLevels_3765_){
_start:
{
lean_object* v___x_3766_; 
v___x_3766_ = lean_apply_1(v___f_3764_, v_matcherLevels_3765_);
return v___x_3766_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_MatcherApp_transform___redArg___lam__58(lean_object* v_toMatcherInfo_3767_, lean_object* v_matcherName_3768_, lean_object* v_params_x27_3769_, lean_object* v_discrs_x27_3770_, lean_object* v_toPure_3771_, lean_object* v_onRemaining_3772_, lean_object* v_remaining_3773_, lean_object* v_toBind_3774_, lean_object* v_inst_3775_, lean_object* v_alts_3776_, lean_object* v___f_3777_, uint8_t v___x_3778_, lean_object* v_inst_3779_, lean_object* v_onAlt_3780_, lean_object* v_inst_3781_, lean_object* v___f_3782_, lean_object* v_matcherApp_3783_, uint8_t v_useSplitter_3784_, uint8_t v_isCasesOn_3785_, lean_object* v___f_3786_, lean_object* v___x_3787_, lean_object* v___x_3788_, lean_object* v_toMonadExceptOf_3789_, lean_object* v___f_3790_, lean_object* v_numDiscrEqs_3791_, lean_object* v___f_3792_, lean_object* v_matcherLevels_3793_, lean_object* v_____x_3794_){
_start:
{
lean_object* v_snd_3795_; lean_object* v_snd_3796_; lean_object* v_fst_3797_; lean_object* v_fst_3798_; lean_object* v_fst_3799_; lean_object* v_snd_3800_; lean_object* v_numParams_3801_; lean_object* v_numDiscrs_3802_; lean_object* v_altInfos_3803_; lean_object* v_uElimPos_x3f_3804_; lean_object* v_overlaps_3805_; lean_object* v___x_3806_; lean_object* v___x_3807_; lean_object* v___x_3808_; lean_object* v___f_3809_; 
v_snd_3795_ = lean_ctor_get(v_____x_3794_, 1);
lean_inc(v_snd_3795_);
v_snd_3796_ = lean_ctor_get(v_snd_3795_, 1);
lean_inc(v_snd_3796_);
v_fst_3797_ = lean_ctor_get(v_____x_3794_, 0);
lean_inc(v_fst_3797_);
lean_dec_ref(v_____x_3794_);
v_fst_3798_ = lean_ctor_get(v_snd_3795_, 0);
lean_inc(v_fst_3798_);
lean_dec(v_snd_3795_);
v_fst_3799_ = lean_ctor_get(v_snd_3796_, 0);
lean_inc(v_fst_3799_);
v_snd_3800_ = lean_ctor_get(v_snd_3796_, 1);
lean_inc(v_snd_3800_);
lean_dec(v_snd_3796_);
v_numParams_3801_ = lean_ctor_get(v_toMatcherInfo_3767_, 0);
lean_inc(v_numParams_3801_);
v_numDiscrs_3802_ = lean_ctor_get(v_toMatcherInfo_3767_, 1);
lean_inc(v_numDiscrs_3802_);
v_altInfos_3803_ = lean_ctor_get(v_toMatcherInfo_3767_, 2);
lean_inc_ref(v_altInfos_3803_);
v_uElimPos_x3f_3804_ = lean_ctor_get(v_toMatcherInfo_3767_, 3);
lean_inc_n(v_uElimPos_x3f_3804_, 2);
v_overlaps_3805_ = lean_ctor_get(v_toMatcherInfo_3767_, 5);
lean_inc_ref(v_overlaps_3805_);
lean_dec_ref(v_toMatcherInfo_3767_);
v___x_3806_ = lean_box(v___x_3778_);
v___x_3807_ = lean_box(v_useSplitter_3784_);
v___x_3808_ = lean_box(v_isCasesOn_3785_);
lean_inc(v_toBind_3774_);
lean_inc(v_toPure_3771_);
v___f_3809_ = lean_alloc_closure((void*)(l_Lean_Meta_MatcherApp_transform___redArg___lam__54___boxed), 34, 33);
lean_closure_set(v___f_3809_, 0, v_numParams_3801_);
lean_closure_set(v___f_3809_, 1, v_numDiscrs_3802_);
lean_closure_set(v___f_3809_, 2, v_altInfos_3803_);
lean_closure_set(v___f_3809_, 3, v_uElimPos_x3f_3804_);
lean_closure_set(v___f_3809_, 4, v_snd_3800_);
lean_closure_set(v___f_3809_, 5, v_overlaps_3805_);
lean_closure_set(v___f_3809_, 6, v_matcherName_3768_);
lean_closure_set(v___f_3809_, 7, v_params_x27_3769_);
lean_closure_set(v___f_3809_, 8, v_fst_3797_);
lean_closure_set(v___f_3809_, 9, v_discrs_x27_3770_);
lean_closure_set(v___f_3809_, 10, v_toPure_3771_);
lean_closure_set(v___f_3809_, 11, v_onRemaining_3772_);
lean_closure_set(v___f_3809_, 12, v_remaining_3773_);
lean_closure_set(v___f_3809_, 13, v_toBind_3774_);
lean_closure_set(v___f_3809_, 14, v_inst_3775_);
lean_closure_set(v___f_3809_, 15, v_alts_3776_);
lean_closure_set(v___f_3809_, 16, v___f_3777_);
lean_closure_set(v___f_3809_, 17, v___x_3806_);
lean_closure_set(v___f_3809_, 18, v_inst_3779_);
lean_closure_set(v___f_3809_, 19, v_onAlt_3780_);
lean_closure_set(v___f_3809_, 20, v_inst_3781_);
lean_closure_set(v___f_3809_, 21, v___f_3782_);
lean_closure_set(v___f_3809_, 22, v_matcherApp_3783_);
lean_closure_set(v___f_3809_, 23, v___x_3807_);
lean_closure_set(v___f_3809_, 24, v___x_3808_);
lean_closure_set(v___f_3809_, 25, v___f_3786_);
lean_closure_set(v___f_3809_, 26, v___x_3787_);
lean_closure_set(v___f_3809_, 27, v___x_3788_);
lean_closure_set(v___f_3809_, 28, v_toMonadExceptOf_3789_);
lean_closure_set(v___f_3809_, 29, v___f_3790_);
lean_closure_set(v___f_3809_, 30, v_numDiscrEqs_3791_);
lean_closure_set(v___f_3809_, 31, v_fst_3799_);
lean_closure_set(v___f_3809_, 32, v___f_3792_);
if (!lean_is_scalar(v_uElimPos_x3f_3804_))
{
lean_object* v_val_3813_; lean_object* v___f_3814_; lean_object* v___x_3815_; lean_object* v___x_3816_; lean_object* v___x_3817_; 
v_val_3813_ = lean_ctor_get(v_uElimPos_x3f_3804_, 0);
lean_inc(v_val_3813_);
lean_dec_ref_known(v_uElimPos_x3f_3804_, 1);
v___f_3814_ = lean_alloc_closure((void*)(l_Lean_Meta_MatcherApp_transform___redArg___lam__56), 2, 1);
lean_closure_set(v___f_3814_, 0, v___f_3809_);
v___x_3815_ = lean_array_set(v_matcherLevels_3793_, v_val_3813_, v_fst_3798_);
lean_dec(v_val_3813_);
v___x_3816_ = lean_apply_2(v_toPure_3771_, lean_box(0), v___x_3815_);
v___x_3817_ = lean_apply_4(v_toBind_3774_, lean_box(0), lean_box(0), v___x_3816_, v___f_3814_);
return v___x_3817_;
}
else
{
lean_object* v___f_3810_; lean_object* v___x_3811_; lean_object* v___x_3812_; 
lean_dec(v_fst_3798_);
v___f_3810_ = lean_alloc_closure((void*)(l_Lean_Meta_MatcherApp_transform___redArg___lam__56), 2, 1);
lean_closure_set(v___f_3810_, 0, v___f_3809_);
v___x_3811_ = lean_apply_2(v_toPure_3771_, lean_box(0), v_matcherLevels_3793_);
v___x_3812_ = lean_apply_4(v_toBind_3774_, lean_box(0), lean_box(0), v___x_3811_, v___f_3810_);
return v___x_3812_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_MatcherApp_transform___redArg___lam__58___boxed(lean_object** _args){
lean_object* v_toMatcherInfo_3818_ = _args[0];
lean_object* v_matcherName_3819_ = _args[1];
lean_object* v_params_x27_3820_ = _args[2];
lean_object* v_discrs_x27_3821_ = _args[3];
lean_object* v_toPure_3822_ = _args[4];
lean_object* v_onRemaining_3823_ = _args[5];
lean_object* v_remaining_3824_ = _args[6];
lean_object* v_toBind_3825_ = _args[7];
lean_object* v_inst_3826_ = _args[8];
lean_object* v_alts_3827_ = _args[9];
lean_object* v___f_3828_ = _args[10];
lean_object* v___x_3829_ = _args[11];
lean_object* v_inst_3830_ = _args[12];
lean_object* v_onAlt_3831_ = _args[13];
lean_object* v_inst_3832_ = _args[14];
lean_object* v___f_3833_ = _args[15];
lean_object* v_matcherApp_3834_ = _args[16];
lean_object* v_useSplitter_3835_ = _args[17];
lean_object* v_isCasesOn_3836_ = _args[18];
lean_object* v___f_3837_ = _args[19];
lean_object* v___x_3838_ = _args[20];
lean_object* v___x_3839_ = _args[21];
lean_object* v_toMonadExceptOf_3840_ = _args[22];
lean_object* v___f_3841_ = _args[23];
lean_object* v_numDiscrEqs_3842_ = _args[24];
lean_object* v___f_3843_ = _args[25];
lean_object* v_matcherLevels_3844_ = _args[26];
lean_object* v_____x_3845_ = _args[27];
_start:
{
uint8_t v___x_14884__boxed_3846_; uint8_t v_useSplitter_boxed_3847_; uint8_t v_isCasesOn_boxed_3848_; lean_object* v_res_3849_; 
v___x_14884__boxed_3846_ = lean_unbox(v___x_3829_);
v_useSplitter_boxed_3847_ = lean_unbox(v_useSplitter_3835_);
v_isCasesOn_boxed_3848_ = lean_unbox(v_isCasesOn_3836_);
v_res_3849_ = l_Lean_Meta_MatcherApp_transform___redArg___lam__58(v_toMatcherInfo_3818_, v_matcherName_3819_, v_params_x27_3820_, v_discrs_x27_3821_, v_toPure_3822_, v_onRemaining_3823_, v_remaining_3824_, v_toBind_3825_, v_inst_3826_, v_alts_3827_, v___f_3828_, v___x_14884__boxed_3846_, v_inst_3830_, v_onAlt_3831_, v_inst_3832_, v___f_3833_, v_matcherApp_3834_, v_useSplitter_boxed_3847_, v_isCasesOn_boxed_3848_, v___f_3837_, v___x_3838_, v___x_3839_, v_toMonadExceptOf_3840_, v___f_3841_, v_numDiscrEqs_3842_, v___f_3843_, v_matcherLevels_3844_, v_____x_3845_);
return v_res_3849_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_MatcherApp_transform___redArg___lam__57(lean_object* v_toPure_3850_, lean_object* v_inst_3851_, lean_object* v_toBind_3852_, lean_object* v_toMatcherInfo_3853_, lean_object* v_inst_3854_, lean_object* v___f_3855_, lean_object* v_onMotive_3856_, lean_object* v_discrs_3857_, lean_object* v_inst_3858_, lean_object* v_matcherName_3859_, lean_object* v_params_x27_3860_, lean_object* v_onRemaining_3861_, lean_object* v_remaining_3862_, lean_object* v_inst_3863_, lean_object* v_alts_3864_, lean_object* v___f_3865_, lean_object* v_onAlt_3866_, lean_object* v___f_3867_, lean_object* v_matcherApp_3868_, uint8_t v_useSplitter_3869_, uint8_t v_isCasesOn_3870_, lean_object* v___f_3871_, lean_object* v___x_3872_, lean_object* v___x_3873_, lean_object* v_toMonadExceptOf_3874_, lean_object* v___f_3875_, lean_object* v_numDiscrEqs_3876_, lean_object* v___f_3877_, lean_object* v_matcherLevels_3878_, lean_object* v_motive_3879_, lean_object* v_discrs_x27_3880_){
_start:
{
lean_object* v___f_3881_; uint8_t v___x_3882_; lean_object* v___x_3883_; lean_object* v___x_3884_; lean_object* v___x_3885_; lean_object* v___f_3886_; lean_object* v___x_3887_; lean_object* v___x_3888_; 
lean_inc_ref_n(v_inst_3854_, 2);
lean_inc_ref(v_discrs_x27_3880_);
lean_inc_ref(v_toMatcherInfo_3853_);
lean_inc_n(v_toBind_3852_, 2);
lean_inc(v_inst_3851_);
lean_inc(v_toPure_3850_);
v___f_3881_ = lean_alloc_closure((void*)(l_Lean_Meta_MatcherApp_transform___redArg___lam__19___boxed), 12, 10);
lean_closure_set(v___f_3881_, 0, v_toPure_3850_);
lean_closure_set(v___f_3881_, 1, v_inst_3851_);
lean_closure_set(v___f_3881_, 2, v_toBind_3852_);
lean_closure_set(v___f_3881_, 3, v_toMatcherInfo_3853_);
lean_closure_set(v___f_3881_, 4, v_discrs_x27_3880_);
lean_closure_set(v___f_3881_, 5, v_inst_3854_);
lean_closure_set(v___f_3881_, 6, v___f_3855_);
lean_closure_set(v___f_3881_, 7, v_onMotive_3856_);
lean_closure_set(v___f_3881_, 8, v_discrs_3857_);
lean_closure_set(v___f_3881_, 9, v_inst_3858_);
v___x_3882_ = 0;
v___x_3883_ = lean_box(v___x_3882_);
v___x_3884_ = lean_box(v_useSplitter_3869_);
v___x_3885_ = lean_box(v_isCasesOn_3870_);
lean_inc_ref(v_inst_3863_);
v___f_3886_ = lean_alloc_closure((void*)(l_Lean_Meta_MatcherApp_transform___redArg___lam__58___boxed), 28, 27);
lean_closure_set(v___f_3886_, 0, v_toMatcherInfo_3853_);
lean_closure_set(v___f_3886_, 1, v_matcherName_3859_);
lean_closure_set(v___f_3886_, 2, v_params_x27_3860_);
lean_closure_set(v___f_3886_, 3, v_discrs_x27_3880_);
lean_closure_set(v___f_3886_, 4, v_toPure_3850_);
lean_closure_set(v___f_3886_, 5, v_onRemaining_3861_);
lean_closure_set(v___f_3886_, 6, v_remaining_3862_);
lean_closure_set(v___f_3886_, 7, v_toBind_3852_);
lean_closure_set(v___f_3886_, 8, v_inst_3863_);
lean_closure_set(v___f_3886_, 9, v_alts_3864_);
lean_closure_set(v___f_3886_, 10, v___f_3865_);
lean_closure_set(v___f_3886_, 11, v___x_3883_);
lean_closure_set(v___f_3886_, 12, v_inst_3851_);
lean_closure_set(v___f_3886_, 13, v_onAlt_3866_);
lean_closure_set(v___f_3886_, 14, v_inst_3854_);
lean_closure_set(v___f_3886_, 15, v___f_3867_);
lean_closure_set(v___f_3886_, 16, v_matcherApp_3868_);
lean_closure_set(v___f_3886_, 17, v___x_3884_);
lean_closure_set(v___f_3886_, 18, v___x_3885_);
lean_closure_set(v___f_3886_, 19, v___f_3871_);
lean_closure_set(v___f_3886_, 20, v___x_3872_);
lean_closure_set(v___f_3886_, 21, v___x_3873_);
lean_closure_set(v___f_3886_, 22, v_toMonadExceptOf_3874_);
lean_closure_set(v___f_3886_, 23, v___f_3875_);
lean_closure_set(v___f_3886_, 24, v_numDiscrEqs_3876_);
lean_closure_set(v___f_3886_, 25, v___f_3877_);
lean_closure_set(v___f_3886_, 26, v_matcherLevels_3878_);
v___x_3887_ = l_Lean_Meta_lambdaTelescope___redArg(v_inst_3863_, v_inst_3854_, v_motive_3879_, v___f_3881_, v___x_3882_);
v___x_3888_ = lean_apply_4(v_toBind_3852_, lean_box(0), lean_box(0), v___x_3887_, v___f_3886_);
return v___x_3888_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_MatcherApp_transform___redArg___lam__57___boxed(lean_object** _args){
lean_object* v_toPure_3889_ = _args[0];
lean_object* v_inst_3890_ = _args[1];
lean_object* v_toBind_3891_ = _args[2];
lean_object* v_toMatcherInfo_3892_ = _args[3];
lean_object* v_inst_3893_ = _args[4];
lean_object* v___f_3894_ = _args[5];
lean_object* v_onMotive_3895_ = _args[6];
lean_object* v_discrs_3896_ = _args[7];
lean_object* v_inst_3897_ = _args[8];
lean_object* v_matcherName_3898_ = _args[9];
lean_object* v_params_x27_3899_ = _args[10];
lean_object* v_onRemaining_3900_ = _args[11];
lean_object* v_remaining_3901_ = _args[12];
lean_object* v_inst_3902_ = _args[13];
lean_object* v_alts_3903_ = _args[14];
lean_object* v___f_3904_ = _args[15];
lean_object* v_onAlt_3905_ = _args[16];
lean_object* v___f_3906_ = _args[17];
lean_object* v_matcherApp_3907_ = _args[18];
lean_object* v_useSplitter_3908_ = _args[19];
lean_object* v_isCasesOn_3909_ = _args[20];
lean_object* v___f_3910_ = _args[21];
lean_object* v___x_3911_ = _args[22];
lean_object* v___x_3912_ = _args[23];
lean_object* v_toMonadExceptOf_3913_ = _args[24];
lean_object* v___f_3914_ = _args[25];
lean_object* v_numDiscrEqs_3915_ = _args[26];
lean_object* v___f_3916_ = _args[27];
lean_object* v_matcherLevels_3917_ = _args[28];
lean_object* v_motive_3918_ = _args[29];
lean_object* v_discrs_x27_3919_ = _args[30];
_start:
{
uint8_t v_useSplitter_boxed_3920_; uint8_t v_isCasesOn_boxed_3921_; lean_object* v_res_3922_; 
v_useSplitter_boxed_3920_ = lean_unbox(v_useSplitter_3908_);
v_isCasesOn_boxed_3921_ = lean_unbox(v_isCasesOn_3909_);
v_res_3922_ = l_Lean_Meta_MatcherApp_transform___redArg___lam__57(v_toPure_3889_, v_inst_3890_, v_toBind_3891_, v_toMatcherInfo_3892_, v_inst_3893_, v___f_3894_, v_onMotive_3895_, v_discrs_3896_, v_inst_3897_, v_matcherName_3898_, v_params_x27_3899_, v_onRemaining_3900_, v_remaining_3901_, v_inst_3902_, v_alts_3903_, v___f_3904_, v_onAlt_3905_, v___f_3906_, v_matcherApp_3907_, v_useSplitter_boxed_3920_, v_isCasesOn_boxed_3921_, v___f_3910_, v___x_3911_, v___x_3912_, v_toMonadExceptOf_3913_, v___f_3914_, v_numDiscrEqs_3915_, v___f_3916_, v_matcherLevels_3917_, v_motive_3918_, v_discrs_x27_3919_);
return v_res_3922_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_MatcherApp_transform___redArg___lam__59(lean_object* v_toPure_3923_, lean_object* v_inst_3924_, lean_object* v_toBind_3925_, lean_object* v_toMatcherInfo_3926_, lean_object* v_inst_3927_, lean_object* v___f_3928_, lean_object* v_onMotive_3929_, lean_object* v_discrs_3930_, lean_object* v_inst_3931_, lean_object* v_matcherName_3932_, lean_object* v_onRemaining_3933_, lean_object* v_remaining_3934_, lean_object* v_inst_3935_, lean_object* v_alts_3936_, lean_object* v___f_3937_, lean_object* v_onAlt_3938_, lean_object* v___f_3939_, lean_object* v_matcherApp_3940_, uint8_t v_useSplitter_3941_, uint8_t v_isCasesOn_3942_, lean_object* v___f_3943_, lean_object* v___x_3944_, lean_object* v___x_3945_, lean_object* v_toMonadExceptOf_3946_, lean_object* v___f_3947_, lean_object* v_numDiscrEqs_3948_, lean_object* v___f_3949_, lean_object* v_matcherLevels_3950_, lean_object* v_motive_3951_, lean_object* v_onParams_3952_, lean_object* v_params_x27_3953_){
_start:
{
lean_object* v___x_3954_; lean_object* v___x_3955_; lean_object* v___f_3956_; size_t v_sz_3957_; size_t v___x_3958_; lean_object* v___x_3959_; lean_object* v___x_3960_; 
v___x_3954_ = lean_box(v_useSplitter_3941_);
v___x_3955_ = lean_box(v_isCasesOn_3942_);
lean_inc_ref(v_discrs_3930_);
lean_inc_ref(v_inst_3927_);
lean_inc(v_toBind_3925_);
v___f_3956_ = lean_alloc_closure((void*)(l_Lean_Meta_MatcherApp_transform___redArg___lam__57___boxed), 31, 30);
lean_closure_set(v___f_3956_, 0, v_toPure_3923_);
lean_closure_set(v___f_3956_, 1, v_inst_3924_);
lean_closure_set(v___f_3956_, 2, v_toBind_3925_);
lean_closure_set(v___f_3956_, 3, v_toMatcherInfo_3926_);
lean_closure_set(v___f_3956_, 4, v_inst_3927_);
lean_closure_set(v___f_3956_, 5, v___f_3928_);
lean_closure_set(v___f_3956_, 6, v_onMotive_3929_);
lean_closure_set(v___f_3956_, 7, v_discrs_3930_);
lean_closure_set(v___f_3956_, 8, v_inst_3931_);
lean_closure_set(v___f_3956_, 9, v_matcherName_3932_);
lean_closure_set(v___f_3956_, 10, v_params_x27_3953_);
lean_closure_set(v___f_3956_, 11, v_onRemaining_3933_);
lean_closure_set(v___f_3956_, 12, v_remaining_3934_);
lean_closure_set(v___f_3956_, 13, v_inst_3935_);
lean_closure_set(v___f_3956_, 14, v_alts_3936_);
lean_closure_set(v___f_3956_, 15, v___f_3937_);
lean_closure_set(v___f_3956_, 16, v_onAlt_3938_);
lean_closure_set(v___f_3956_, 17, v___f_3939_);
lean_closure_set(v___f_3956_, 18, v_matcherApp_3940_);
lean_closure_set(v___f_3956_, 19, v___x_3954_);
lean_closure_set(v___f_3956_, 20, v___x_3955_);
lean_closure_set(v___f_3956_, 21, v___f_3943_);
lean_closure_set(v___f_3956_, 22, v___x_3944_);
lean_closure_set(v___f_3956_, 23, v___x_3945_);
lean_closure_set(v___f_3956_, 24, v_toMonadExceptOf_3946_);
lean_closure_set(v___f_3956_, 25, v___f_3947_);
lean_closure_set(v___f_3956_, 26, v_numDiscrEqs_3948_);
lean_closure_set(v___f_3956_, 27, v___f_3949_);
lean_closure_set(v___f_3956_, 28, v_matcherLevels_3950_);
lean_closure_set(v___f_3956_, 29, v_motive_3951_);
v_sz_3957_ = lean_array_size(v_discrs_3930_);
v___x_3958_ = ((size_t)0ULL);
v___x_3959_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map(lean_box(0), lean_box(0), lean_box(0), v_inst_3927_, v_onParams_3952_, v_sz_3957_, v___x_3958_, v_discrs_3930_);
v___x_3960_ = lean_apply_4(v_toBind_3925_, lean_box(0), lean_box(0), v___x_3959_, v___f_3956_);
return v___x_3960_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_MatcherApp_transform___redArg___lam__59___boxed(lean_object** _args){
lean_object* v_toPure_3961_ = _args[0];
lean_object* v_inst_3962_ = _args[1];
lean_object* v_toBind_3963_ = _args[2];
lean_object* v_toMatcherInfo_3964_ = _args[3];
lean_object* v_inst_3965_ = _args[4];
lean_object* v___f_3966_ = _args[5];
lean_object* v_onMotive_3967_ = _args[6];
lean_object* v_discrs_3968_ = _args[7];
lean_object* v_inst_3969_ = _args[8];
lean_object* v_matcherName_3970_ = _args[9];
lean_object* v_onRemaining_3971_ = _args[10];
lean_object* v_remaining_3972_ = _args[11];
lean_object* v_inst_3973_ = _args[12];
lean_object* v_alts_3974_ = _args[13];
lean_object* v___f_3975_ = _args[14];
lean_object* v_onAlt_3976_ = _args[15];
lean_object* v___f_3977_ = _args[16];
lean_object* v_matcherApp_3978_ = _args[17];
lean_object* v_useSplitter_3979_ = _args[18];
lean_object* v_isCasesOn_3980_ = _args[19];
lean_object* v___f_3981_ = _args[20];
lean_object* v___x_3982_ = _args[21];
lean_object* v___x_3983_ = _args[22];
lean_object* v_toMonadExceptOf_3984_ = _args[23];
lean_object* v___f_3985_ = _args[24];
lean_object* v_numDiscrEqs_3986_ = _args[25];
lean_object* v___f_3987_ = _args[26];
lean_object* v_matcherLevels_3988_ = _args[27];
lean_object* v_motive_3989_ = _args[28];
lean_object* v_onParams_3990_ = _args[29];
lean_object* v_params_x27_3991_ = _args[30];
_start:
{
uint8_t v_useSplitter_boxed_3992_; uint8_t v_isCasesOn_boxed_3993_; lean_object* v_res_3994_; 
v_useSplitter_boxed_3992_ = lean_unbox(v_useSplitter_3979_);
v_isCasesOn_boxed_3993_ = lean_unbox(v_isCasesOn_3980_);
v_res_3994_ = l_Lean_Meta_MatcherApp_transform___redArg___lam__59(v_toPure_3961_, v_inst_3962_, v_toBind_3963_, v_toMatcherInfo_3964_, v_inst_3965_, v___f_3966_, v_onMotive_3967_, v_discrs_3968_, v_inst_3969_, v_matcherName_3970_, v_onRemaining_3971_, v_remaining_3972_, v_inst_3973_, v_alts_3974_, v___f_3975_, v_onAlt_3976_, v___f_3977_, v_matcherApp_3978_, v_useSplitter_boxed_3992_, v_isCasesOn_boxed_3993_, v___f_3981_, v___x_3982_, v___x_3983_, v_toMonadExceptOf_3984_, v___f_3985_, v_numDiscrEqs_3986_, v___f_3987_, v_matcherLevels_3988_, v_motive_3989_, v_onParams_3990_, v_params_x27_3991_);
return v_res_3994_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_MatcherApp_transform___redArg___lam__60(lean_object* v_toPure_3995_, lean_object* v_inst_3996_, lean_object* v_toBind_3997_, lean_object* v_toMatcherInfo_3998_, lean_object* v_inst_3999_, lean_object* v___f_4000_, lean_object* v_onMotive_4001_, lean_object* v_discrs_4002_, lean_object* v_inst_4003_, lean_object* v_matcherName_4004_, lean_object* v_onRemaining_4005_, lean_object* v_remaining_4006_, lean_object* v_inst_4007_, lean_object* v_alts_4008_, lean_object* v___f_4009_, lean_object* v_onAlt_4010_, lean_object* v___f_4011_, lean_object* v_matcherApp_4012_, uint8_t v_useSplitter_4013_, uint8_t v_isCasesOn_4014_, lean_object* v___f_4015_, lean_object* v___x_4016_, lean_object* v___x_4017_, lean_object* v_toMonadExceptOf_4018_, lean_object* v___f_4019_, lean_object* v___f_4020_, lean_object* v_matcherLevels_4021_, lean_object* v_motive_4022_, lean_object* v_onParams_4023_, lean_object* v_params_4024_, lean_object* v_numDiscrEqs_4025_){
_start:
{
lean_object* v___x_4026_; lean_object* v___x_4027_; lean_object* v___f_4028_; size_t v_sz_4029_; size_t v___x_4030_; lean_object* v___x_4031_; lean_object* v___x_4032_; 
v___x_4026_ = lean_box(v_useSplitter_4013_);
v___x_4027_ = lean_box(v_isCasesOn_4014_);
lean_inc(v_onParams_4023_);
lean_inc_ref(v_inst_3999_);
lean_inc(v_toBind_3997_);
v___f_4028_ = lean_alloc_closure((void*)(l_Lean_Meta_MatcherApp_transform___redArg___lam__59___boxed), 31, 30);
lean_closure_set(v___f_4028_, 0, v_toPure_3995_);
lean_closure_set(v___f_4028_, 1, v_inst_3996_);
lean_closure_set(v___f_4028_, 2, v_toBind_3997_);
lean_closure_set(v___f_4028_, 3, v_toMatcherInfo_3998_);
lean_closure_set(v___f_4028_, 4, v_inst_3999_);
lean_closure_set(v___f_4028_, 5, v___f_4000_);
lean_closure_set(v___f_4028_, 6, v_onMotive_4001_);
lean_closure_set(v___f_4028_, 7, v_discrs_4002_);
lean_closure_set(v___f_4028_, 8, v_inst_4003_);
lean_closure_set(v___f_4028_, 9, v_matcherName_4004_);
lean_closure_set(v___f_4028_, 10, v_onRemaining_4005_);
lean_closure_set(v___f_4028_, 11, v_remaining_4006_);
lean_closure_set(v___f_4028_, 12, v_inst_4007_);
lean_closure_set(v___f_4028_, 13, v_alts_4008_);
lean_closure_set(v___f_4028_, 14, v___f_4009_);
lean_closure_set(v___f_4028_, 15, v_onAlt_4010_);
lean_closure_set(v___f_4028_, 16, v___f_4011_);
lean_closure_set(v___f_4028_, 17, v_matcherApp_4012_);
lean_closure_set(v___f_4028_, 18, v___x_4026_);
lean_closure_set(v___f_4028_, 19, v___x_4027_);
lean_closure_set(v___f_4028_, 20, v___f_4015_);
lean_closure_set(v___f_4028_, 21, v___x_4016_);
lean_closure_set(v___f_4028_, 22, v___x_4017_);
lean_closure_set(v___f_4028_, 23, v_toMonadExceptOf_4018_);
lean_closure_set(v___f_4028_, 24, v___f_4019_);
lean_closure_set(v___f_4028_, 25, v_numDiscrEqs_4025_);
lean_closure_set(v___f_4028_, 26, v___f_4020_);
lean_closure_set(v___f_4028_, 27, v_matcherLevels_4021_);
lean_closure_set(v___f_4028_, 28, v_motive_4022_);
lean_closure_set(v___f_4028_, 29, v_onParams_4023_);
v_sz_4029_ = lean_array_size(v_params_4024_);
v___x_4030_ = ((size_t)0ULL);
v___x_4031_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map(lean_box(0), lean_box(0), lean_box(0), v_inst_3999_, v_onParams_4023_, v_sz_4029_, v___x_4030_, v_params_4024_);
v___x_4032_ = lean_apply_4(v_toBind_3997_, lean_box(0), lean_box(0), v___x_4031_, v___f_4028_);
return v___x_4032_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_MatcherApp_transform___redArg___lam__60___boxed(lean_object** _args){
lean_object* v_toPure_4033_ = _args[0];
lean_object* v_inst_4034_ = _args[1];
lean_object* v_toBind_4035_ = _args[2];
lean_object* v_toMatcherInfo_4036_ = _args[3];
lean_object* v_inst_4037_ = _args[4];
lean_object* v___f_4038_ = _args[5];
lean_object* v_onMotive_4039_ = _args[6];
lean_object* v_discrs_4040_ = _args[7];
lean_object* v_inst_4041_ = _args[8];
lean_object* v_matcherName_4042_ = _args[9];
lean_object* v_onRemaining_4043_ = _args[10];
lean_object* v_remaining_4044_ = _args[11];
lean_object* v_inst_4045_ = _args[12];
lean_object* v_alts_4046_ = _args[13];
lean_object* v___f_4047_ = _args[14];
lean_object* v_onAlt_4048_ = _args[15];
lean_object* v___f_4049_ = _args[16];
lean_object* v_matcherApp_4050_ = _args[17];
lean_object* v_useSplitter_4051_ = _args[18];
lean_object* v_isCasesOn_4052_ = _args[19];
lean_object* v___f_4053_ = _args[20];
lean_object* v___x_4054_ = _args[21];
lean_object* v___x_4055_ = _args[22];
lean_object* v_toMonadExceptOf_4056_ = _args[23];
lean_object* v___f_4057_ = _args[24];
lean_object* v___f_4058_ = _args[25];
lean_object* v_matcherLevels_4059_ = _args[26];
lean_object* v_motive_4060_ = _args[27];
lean_object* v_onParams_4061_ = _args[28];
lean_object* v_params_4062_ = _args[29];
lean_object* v_numDiscrEqs_4063_ = _args[30];
_start:
{
uint8_t v_useSplitter_boxed_4064_; uint8_t v_isCasesOn_boxed_4065_; lean_object* v_res_4066_; 
v_useSplitter_boxed_4064_ = lean_unbox(v_useSplitter_4051_);
v_isCasesOn_boxed_4065_ = lean_unbox(v_isCasesOn_4052_);
v_res_4066_ = l_Lean_Meta_MatcherApp_transform___redArg___lam__60(v_toPure_4033_, v_inst_4034_, v_toBind_4035_, v_toMatcherInfo_4036_, v_inst_4037_, v___f_4038_, v_onMotive_4039_, v_discrs_4040_, v_inst_4041_, v_matcherName_4042_, v_onRemaining_4043_, v_remaining_4044_, v_inst_4045_, v_alts_4046_, v___f_4047_, v_onAlt_4048_, v___f_4049_, v_matcherApp_4050_, v_useSplitter_boxed_4064_, v_isCasesOn_boxed_4065_, v___f_4053_, v___x_4054_, v___x_4055_, v_toMonadExceptOf_4056_, v___f_4057_, v___f_4058_, v_matcherLevels_4059_, v_motive_4060_, v_onParams_4061_, v_params_4062_, v_numDiscrEqs_4063_);
return v_res_4066_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_MatcherApp_transform___redArg___lam__61(lean_object* v___f_4067_, lean_object* v_numDiscrEqs_4068_){
_start:
{
lean_object* v___x_4069_; 
v___x_4069_ = lean_apply_1(v___f_4067_, v_numDiscrEqs_4068_);
return v___x_4069_;
}
}
static lean_object* _init_l_Lean_Meta_MatcherApp_transform___redArg___lam__63___closed__1(void){
_start:
{
lean_object* v___x_4071_; lean_object* v___x_4072_; 
v___x_4071_ = ((lean_object*)(l_Lean_Meta_MatcherApp_transform___redArg___lam__63___closed__0));
v___x_4072_ = l_Lean_stringToMessageData(v___x_4071_);
return v___x_4072_;
}
}
static lean_object* _init_l_Lean_Meta_MatcherApp_transform___redArg___lam__63___closed__3(void){
_start:
{
lean_object* v___x_4074_; lean_object* v___x_4075_; 
v___x_4074_ = ((lean_object*)(l_Lean_Meta_MatcherApp_transform___redArg___lam__63___closed__2));
v___x_4075_ = l_Lean_stringToMessageData(v___x_4074_);
return v___x_4075_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_MatcherApp_transform___redArg___lam__63(lean_object* v_matcherName_4076_, lean_object* v_inst_4077_, lean_object* v_inst_4078_, lean_object* v_toBind_4079_, lean_object* v___f_4080_, lean_object* v_toPure_4081_, lean_object* v___f_4082_, lean_object* v_____do__lift_4083_){
_start:
{
if (!lean_is_scalar(v_____do__lift_4083_))
{
lean_object* v_val_4091_; lean_object* v___x_4092_; lean_object* v___x_4093_; lean_object* v___x_4094_; 
lean_dec(v___f_4080_);
lean_dec_ref(v_inst_4078_);
lean_dec_ref(v_inst_4077_);
lean_dec(v_matcherName_4076_);
v_val_4091_ = lean_ctor_get(v_____do__lift_4083_, 0);
v___x_4092_ = l_Lean_Meta_Match_MatcherInfo_getNumDiscrEqs(v_val_4091_);
v___x_4093_ = lean_apply_2(v_toPure_4081_, lean_box(0), v___x_4092_);
v___x_4094_ = lean_apply_4(v_toBind_4079_, lean_box(0), lean_box(0), v___x_4093_, v___f_4082_);
return v___x_4094_;
}
else
{
lean_object* v___x_4084_; lean_object* v___x_4085_; lean_object* v___x_4086_; lean_object* v___x_4087_; lean_object* v___x_4088_; lean_object* v___x_4089_; lean_object* v___x_4090_; 
lean_dec(v___f_4082_);
lean_dec(v_toPure_4081_);
v___x_4084_ = lean_obj_once(&l_Lean_Meta_MatcherApp_transform___redArg___lam__63___closed__1, &l_Lean_Meta_MatcherApp_transform___redArg___lam__63___closed__1_once, _init_l_Lean_Meta_MatcherApp_transform___redArg___lam__63___closed__1);
v___x_4085_ = l_Lean_MessageData_ofName(v_matcherName_4076_);
v___x_4086_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_4086_, 0, v___x_4084_);
lean_ctor_set(v___x_4086_, 1, v___x_4085_);
v___x_4087_ = lean_obj_once(&l_Lean_Meta_MatcherApp_transform___redArg___lam__63___closed__3, &l_Lean_Meta_MatcherApp_transform___redArg___lam__63___closed__3_once, _init_l_Lean_Meta_MatcherApp_transform___redArg___lam__63___closed__3);
v___x_4088_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_4088_, 0, v___x_4086_);
lean_ctor_set(v___x_4088_, 1, v___x_4087_);
v___x_4089_ = l_Lean_throwError___redArg(v_inst_4077_, v_inst_4078_, v___x_4088_);
v___x_4090_ = lean_apply_4(v_toBind_4079_, lean_box(0), lean_box(0), v___x_4089_, v___f_4080_);
return v___x_4090_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_MatcherApp_transform___redArg___lam__63___boxed(lean_object* v_matcherName_4095_, lean_object* v_inst_4096_, lean_object* v_inst_4097_, lean_object* v_toBind_4098_, lean_object* v___f_4099_, lean_object* v_toPure_4100_, lean_object* v___f_4101_, lean_object* v_____do__lift_4102_){
_start:
{
lean_object* v_res_4103_; 
v_res_4103_ = l_Lean_Meta_MatcherApp_transform___redArg___lam__63(v_matcherName_4095_, v_inst_4096_, v_inst_4097_, v_toBind_4098_, v___f_4099_, v_toPure_4100_, v___f_4101_, v_____do__lift_4102_);
lean_dec(v_____do__lift_4102_);
return v_res_4103_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_MatcherApp_transform___redArg___lam__64(lean_object* v_matcherApp_4104_, lean_object* v_toPure_4105_, uint8_t v_addEqualities_4106_, lean_object* v_inst_4107_, lean_object* v_toBind_4108_, lean_object* v_inst_4109_, lean_object* v_onMotive_4110_, lean_object* v_inst_4111_, lean_object* v_onRemaining_4112_, lean_object* v_inst_4113_, lean_object* v___f_4114_, lean_object* v_onAlt_4115_, lean_object* v___f_4116_, uint8_t v_useSplitter_4117_, lean_object* v___f_4118_, lean_object* v___x_4119_, lean_object* v___x_4120_, lean_object* v_toMonadExceptOf_4121_, lean_object* v___f_4122_, lean_object* v___f_4123_, lean_object* v_onParams_4124_, lean_object* v_inst_4125_, lean_object* v_____do__lift_4126_){
_start:
{
lean_object* v_toMatcherInfo_4127_; lean_object* v_matcherName_4128_; lean_object* v_matcherLevels_4129_; lean_object* v_params_4130_; lean_object* v_motive_4131_; lean_object* v_discrs_4132_; lean_object* v_alts_4133_; lean_object* v_remaining_4134_; uint8_t v_isCasesOn_4135_; lean_object* v___x_4136_; lean_object* v___x_4137_; lean_object* v___f_4138_; lean_object* v___x_4139_; lean_object* v___x_4140_; lean_object* v___f_4141_; 
v_toMatcherInfo_4127_ = lean_ctor_get(v_matcherApp_4104_, 0);
lean_inc_ref(v_toMatcherInfo_4127_);
v_matcherName_4128_ = lean_ctor_get(v_matcherApp_4104_, 1);
lean_inc_n(v_matcherName_4128_, 3);
v_matcherLevels_4129_ = lean_ctor_get(v_matcherApp_4104_, 2);
lean_inc_ref(v_matcherLevels_4129_);
v_params_4130_ = lean_ctor_get(v_matcherApp_4104_, 3);
lean_inc_ref(v_params_4130_);
v_motive_4131_ = lean_ctor_get(v_matcherApp_4104_, 4);
lean_inc_ref(v_motive_4131_);
v_discrs_4132_ = lean_ctor_get(v_matcherApp_4104_, 5);
lean_inc_ref(v_discrs_4132_);
v_alts_4133_ = lean_ctor_get(v_matcherApp_4104_, 6);
lean_inc_ref(v_alts_4133_);
v_remaining_4134_ = lean_ctor_get(v_matcherApp_4104_, 7);
lean_inc_ref(v_remaining_4134_);
v_isCasesOn_4135_ = l_Lean_isCasesOnRecursor(v_____do__lift_4126_, v_matcherName_4128_);
v___x_4136_ = lean_box(v_addEqualities_4106_);
v___x_4137_ = lean_box(v_isCasesOn_4135_);
lean_inc_n(v_toBind_4108_, 2);
lean_inc(v_inst_4107_);
lean_inc_n(v_toPure_4105_, 2);
v___f_4138_ = lean_alloc_closure((void*)(l_Lean_Meta_MatcherApp_transform___redArg___lam__12___boxed), 8, 5);
lean_closure_set(v___f_4138_, 0, v_toPure_4105_);
lean_closure_set(v___f_4138_, 1, v___x_4136_);
lean_closure_set(v___f_4138_, 2, v_inst_4107_);
lean_closure_set(v___f_4138_, 3, v_toBind_4108_);
lean_closure_set(v___f_4138_, 4, v___x_4137_);
v___x_4139_ = lean_box(v_useSplitter_4117_);
v___x_4140_ = lean_box(v_isCasesOn_4135_);
lean_inc_ref(v_inst_4111_);
lean_inc_ref(v_inst_4109_);
v___f_4141_ = lean_alloc_closure((void*)(l_Lean_Meta_MatcherApp_transform___redArg___lam__60___boxed), 31, 30);
lean_closure_set(v___f_4141_, 0, v_toPure_4105_);
lean_closure_set(v___f_4141_, 1, v_inst_4107_);
lean_closure_set(v___f_4141_, 2, v_toBind_4108_);
lean_closure_set(v___f_4141_, 3, v_toMatcherInfo_4127_);
lean_closure_set(v___f_4141_, 4, v_inst_4109_);
lean_closure_set(v___f_4141_, 5, v___f_4138_);
lean_closure_set(v___f_4141_, 6, v_onMotive_4110_);
lean_closure_set(v___f_4141_, 7, v_discrs_4132_);
lean_closure_set(v___f_4141_, 8, v_inst_4111_);
lean_closure_set(v___f_4141_, 9, v_matcherName_4128_);
lean_closure_set(v___f_4141_, 10, v_onRemaining_4112_);
lean_closure_set(v___f_4141_, 11, v_remaining_4134_);
lean_closure_set(v___f_4141_, 12, v_inst_4113_);
lean_closure_set(v___f_4141_, 13, v_alts_4133_);
lean_closure_set(v___f_4141_, 14, v___f_4114_);
lean_closure_set(v___f_4141_, 15, v_onAlt_4115_);
lean_closure_set(v___f_4141_, 16, v___f_4116_);
lean_closure_set(v___f_4141_, 17, v_matcherApp_4104_);
lean_closure_set(v___f_4141_, 18, v___x_4139_);
lean_closure_set(v___f_4141_, 19, v___x_4140_);
lean_closure_set(v___f_4141_, 20, v___f_4118_);
lean_closure_set(v___f_4141_, 21, v___x_4119_);
lean_closure_set(v___f_4141_, 22, v___x_4120_);
lean_closure_set(v___f_4141_, 23, v_toMonadExceptOf_4121_);
lean_closure_set(v___f_4141_, 24, v___f_4122_);
lean_closure_set(v___f_4141_, 25, v___f_4123_);
lean_closure_set(v___f_4141_, 26, v_matcherLevels_4129_);
lean_closure_set(v___f_4141_, 27, v_motive_4131_);
lean_closure_set(v___f_4141_, 28, v_onParams_4124_);
lean_closure_set(v___f_4141_, 29, v_params_4130_);
if (v_isCasesOn_4135_ == 0)
{
lean_object* v___f_4142_; lean_object* v___f_4143_; lean_object* v___x_4144_; lean_object* v___x_4145_; 
v___f_4142_ = lean_alloc_closure((void*)(l_Lean_Meta_MatcherApp_transform___redArg___lam__61), 2, 1);
lean_closure_set(v___f_4142_, 0, v___f_4141_);
lean_inc_ref(v___f_4142_);
lean_inc(v_toBind_4108_);
lean_inc_ref(v_inst_4109_);
lean_inc(v_matcherName_4128_);
v___f_4143_ = lean_alloc_closure((void*)(l_Lean_Meta_MatcherApp_transform___redArg___lam__63___boxed), 8, 7);
lean_closure_set(v___f_4143_, 0, v_matcherName_4128_);
lean_closure_set(v___f_4143_, 1, v_inst_4109_);
lean_closure_set(v___f_4143_, 2, v_inst_4111_);
lean_closure_set(v___f_4143_, 3, v_toBind_4108_);
lean_closure_set(v___f_4143_, 4, v___f_4142_);
lean_closure_set(v___f_4143_, 5, v_toPure_4105_);
lean_closure_set(v___f_4143_, 6, v___f_4142_);
v___x_4144_ = l_Lean_Meta_getMatcherInfo_x3f___redArg(v_inst_4109_, v_inst_4125_, v_matcherName_4128_);
v___x_4145_ = lean_apply_4(v_toBind_4108_, lean_box(0), lean_box(0), v___x_4144_, v___f_4143_);
return v___x_4145_;
}
else
{
lean_object* v___f_4146_; lean_object* v___x_4147_; lean_object* v___x_4148_; lean_object* v___x_4149_; 
lean_dec(v_matcherName_4128_);
lean_dec_ref(v_inst_4125_);
lean_dec_ref(v_inst_4111_);
lean_dec_ref(v_inst_4109_);
v___f_4146_ = lean_alloc_closure((void*)(l_Lean_Meta_MatcherApp_transform___redArg___lam__61), 2, 1);
lean_closure_set(v___f_4146_, 0, v___f_4141_);
v___x_4147_ = lean_unsigned_to_nat(0u);
v___x_4148_ = lean_apply_2(v_toPure_4105_, lean_box(0), v___x_4147_);
v___x_4149_ = lean_apply_4(v_toBind_4108_, lean_box(0), lean_box(0), v___x_4148_, v___f_4146_);
return v___x_4149_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_MatcherApp_transform___redArg___lam__64___boxed(lean_object** _args){
lean_object* v_matcherApp_4150_ = _args[0];
lean_object* v_toPure_4151_ = _args[1];
lean_object* v_addEqualities_4152_ = _args[2];
lean_object* v_inst_4153_ = _args[3];
lean_object* v_toBind_4154_ = _args[4];
lean_object* v_inst_4155_ = _args[5];
lean_object* v_onMotive_4156_ = _args[6];
lean_object* v_inst_4157_ = _args[7];
lean_object* v_onRemaining_4158_ = _args[8];
lean_object* v_inst_4159_ = _args[9];
lean_object* v___f_4160_ = _args[10];
lean_object* v_onAlt_4161_ = _args[11];
lean_object* v___f_4162_ = _args[12];
lean_object* v_useSplitter_4163_ = _args[13];
lean_object* v___f_4164_ = _args[14];
lean_object* v___x_4165_ = _args[15];
lean_object* v___x_4166_ = _args[16];
lean_object* v_toMonadExceptOf_4167_ = _args[17];
lean_object* v___f_4168_ = _args[18];
lean_object* v___f_4169_ = _args[19];
lean_object* v_onParams_4170_ = _args[20];
lean_object* v_inst_4171_ = _args[21];
lean_object* v_____do__lift_4172_ = _args[22];
_start:
{
uint8_t v_addEqualities_boxed_4173_; uint8_t v_useSplitter_boxed_4174_; lean_object* v_res_4175_; 
v_addEqualities_boxed_4173_ = lean_unbox(v_addEqualities_4152_);
v_useSplitter_boxed_4174_ = lean_unbox(v_useSplitter_4163_);
v_res_4175_ = l_Lean_Meta_MatcherApp_transform___redArg___lam__64(v_matcherApp_4150_, v_toPure_4151_, v_addEqualities_boxed_4173_, v_inst_4153_, v_toBind_4154_, v_inst_4155_, v_onMotive_4156_, v_inst_4157_, v_onRemaining_4158_, v_inst_4159_, v___f_4160_, v_onAlt_4161_, v___f_4162_, v_useSplitter_boxed_4174_, v___f_4164_, v___x_4165_, v___x_4166_, v_toMonadExceptOf_4167_, v___f_4168_, v___f_4169_, v_onParams_4170_, v_inst_4171_, v_____do__lift_4172_);
lean_dec_ref(v_____do__lift_4172_);
return v_res_4175_;
}
}
static lean_object* _init_l_Lean_Meta_MatcherApp_transform___redArg___closed__0(void){
_start:
{
lean_object* v___x_4176_; 
v___x_4176_ = l_Subarray_empty___redArg();
return v___x_4176_;
}
}
static lean_object* _init_l_Lean_Meta_MatcherApp_transform___redArg___closed__1(void){
_start:
{
lean_object* v___x_4177_; lean_object* v___x_4178_; 
v___x_4177_ = lean_obj_once(&l_Lean_Meta_MatcherApp_transform___redArg___closed__0, &l_Lean_Meta_MatcherApp_transform___redArg___closed__0_once, _init_l_Lean_Meta_MatcherApp_transform___redArg___closed__0);
v___x_4178_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4178_, 0, v___x_4177_);
lean_ctor_set(v___x_4178_, 1, v___x_4177_);
return v___x_4178_;
}
}
static lean_object* _init_l_Lean_Meta_MatcherApp_transform___redArg___closed__2(void){
_start:
{
lean_object* v___x_4179_; lean_object* v___x_4180_; lean_object* v___x_4181_; 
v___x_4179_ = lean_obj_once(&l_Lean_Meta_MatcherApp_transform___redArg___closed__1, &l_Lean_Meta_MatcherApp_transform___redArg___closed__1_once, _init_l_Lean_Meta_MatcherApp_transform___redArg___closed__1);
v___x_4180_ = lean_obj_once(&l_Lean_Meta_MatcherApp_transform___redArg___closed__0, &l_Lean_Meta_MatcherApp_transform___redArg___closed__0_once, _init_l_Lean_Meta_MatcherApp_transform___redArg___closed__0);
v___x_4181_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4181_, 0, v___x_4180_);
lean_ctor_set(v___x_4181_, 1, v___x_4179_);
return v___x_4181_;
}
}
static lean_object* _init_l_Lean_Meta_MatcherApp_transform___redArg___closed__3(void){
_start:
{
lean_object* v___x_4182_; 
v___x_4182_ = l_Array_instInhabited___redArg();
return v___x_4182_;
}
}
static lean_object* _init_l_Lean_Meta_MatcherApp_transform___redArg___closed__4(void){
_start:
{
lean_object* v___x_4183_; lean_object* v___x_4184_; lean_object* v___x_4185_; 
v___x_4183_ = lean_obj_once(&l_Lean_Meta_MatcherApp_transform___redArg___closed__2, &l_Lean_Meta_MatcherApp_transform___redArg___closed__2_once, _init_l_Lean_Meta_MatcherApp_transform___redArg___closed__2);
v___x_4184_ = lean_obj_once(&l_Lean_Meta_MatcherApp_transform___redArg___closed__0, &l_Lean_Meta_MatcherApp_transform___redArg___closed__0_once, _init_l_Lean_Meta_MatcherApp_transform___redArg___closed__0);
v___x_4185_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4185_, 0, v___x_4184_);
lean_ctor_set(v___x_4185_, 1, v___x_4183_);
return v___x_4185_;
}
}
static lean_object* _init_l_Lean_Meta_MatcherApp_transform___redArg___closed__5(void){
_start:
{
lean_object* v___x_4186_; lean_object* v___x_4187_; lean_object* v___x_4188_; 
v___x_4186_ = lean_obj_once(&l_Lean_Meta_MatcherApp_transform___redArg___closed__4, &l_Lean_Meta_MatcherApp_transform___redArg___closed__4_once, _init_l_Lean_Meta_MatcherApp_transform___redArg___closed__4);
v___x_4187_ = lean_obj_once(&l_Lean_Meta_MatcherApp_transform___redArg___closed__0, &l_Lean_Meta_MatcherApp_transform___redArg___closed__0_once, _init_l_Lean_Meta_MatcherApp_transform___redArg___closed__0);
v___x_4188_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4188_, 0, v___x_4187_);
lean_ctor_set(v___x_4188_, 1, v___x_4186_);
return v___x_4188_;
}
}
static lean_object* _init_l_Lean_Meta_MatcherApp_transform___redArg___closed__6(void){
_start:
{
lean_object* v___x_4189_; lean_object* v___x_4190_; lean_object* v___x_4191_; 
v___x_4189_ = lean_obj_once(&l_Lean_Meta_MatcherApp_transform___redArg___closed__5, &l_Lean_Meta_MatcherApp_transform___redArg___closed__5_once, _init_l_Lean_Meta_MatcherApp_transform___redArg___closed__5);
v___x_4190_ = lean_obj_once(&l_Lean_Meta_MatcherApp_transform___redArg___closed__3, &l_Lean_Meta_MatcherApp_transform___redArg___closed__3_once, _init_l_Lean_Meta_MatcherApp_transform___redArg___closed__3);
v___x_4191_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4191_, 0, v___x_4190_);
lean_ctor_set(v___x_4191_, 1, v___x_4189_);
return v___x_4191_;
}
}
static lean_object* _init_l_Lean_Meta_MatcherApp_transform___redArg___closed__7(void){
_start:
{
lean_object* v___x_4192_; lean_object* v___x_4193_; 
v___x_4192_ = lean_obj_once(&l_Lean_Meta_MatcherApp_transform___redArg___closed__6, &l_Lean_Meta_MatcherApp_transform___redArg___closed__6_once, _init_l_Lean_Meta_MatcherApp_transform___redArg___closed__6);
v___x_4193_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4193_, 0, v___x_4192_);
return v___x_4193_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_MatcherApp_transform___redArg(lean_object* v_inst_4194_, lean_object* v_inst_4195_, lean_object* v_inst_4196_, lean_object* v_inst_4197_, lean_object* v_inst_4198_, lean_object* v_matcherApp_4199_, uint8_t v_useSplitter_4200_, uint8_t v_addEqualities_4201_, lean_object* v_onParams_4202_, lean_object* v_onMotive_4203_, lean_object* v_onAlt_4204_, lean_object* v_onRemaining_4205_){
_start:
{
lean_object* v_toApplicative_4206_; lean_object* v_toBind_4207_; lean_object* v_getEnv_4208_; lean_object* v_toPure_4209_; lean_object* v_toMonadExceptOf_4210_; lean_object* v___x_4211_; lean_object* v___x_4212_; lean_object* v___f_4213_; lean_object* v___f_4214_; lean_object* v___f_4215_; lean_object* v___x_4216_; lean_object* v___f_4217_; lean_object* v___f_4218_; lean_object* v___f_4219_; lean_object* v___x_4220_; lean_object* v___x_4221_; lean_object* v___x_4222_; lean_object* v___f_4223_; lean_object* v___x_4224_; 
v_toApplicative_4206_ = lean_ctor_get(v_inst_4196_, 0);
v_toBind_4207_ = lean_ctor_get(v_inst_4196_, 1);
lean_inc_n(v_toBind_4207_, 3);
v_getEnv_4208_ = lean_ctor_get(v_inst_4198_, 0);
lean_inc(v_getEnv_4208_);
v_toPure_4209_ = lean_ctor_get(v_toApplicative_4206_, 1);
lean_inc_n(v_toPure_4209_, 4);
v_toMonadExceptOf_4210_ = lean_ctor_get(v_inst_4197_, 0);
lean_inc_ref(v_toMonadExceptOf_4210_);
v___x_4211_ = lean_obj_once(&l_Lean_Meta_MatcherApp_transform___redArg___closed__7, &l_Lean_Meta_MatcherApp_transform___redArg___closed__7_once, _init_l_Lean_Meta_MatcherApp_transform___redArg___closed__7);
lean_inc_ref_n(v_inst_4196_, 4);
v___x_4212_ = l_instInhabitedOfMonad___redArg(v_inst_4196_, v___x_4211_);
lean_inc_ref(v_inst_4197_);
v___f_4213_ = lean_alloc_closure((void*)(l_Lean_Meta_MatcherApp_transform___redArg___lam__0___boxed), 3, 2);
lean_closure_set(v___f_4213_, 0, v_inst_4196_);
lean_closure_set(v___f_4213_, 1, v_inst_4197_);
lean_inc_n(v_inst_4194_, 2);
v___f_4214_ = lean_alloc_closure((void*)(l_Lean_Meta_MatcherApp_transform___redArg___lam__1___boxed), 2, 1);
lean_closure_set(v___f_4214_, 0, v_inst_4194_);
v___f_4215_ = lean_alloc_closure((void*)(l_Lean_Meta_MatcherApp_transform___redArg___lam__2___boxed), 4, 2);
lean_closure_set(v___f_4215_, 0, v_inst_4196_);
lean_closure_set(v___f_4215_, 1, v___f_4214_);
v___x_4216_ = l_Lean_instInhabitedExpr;
v___f_4217_ = lean_alloc_closure((void*)(l_Lean_Meta_MatcherApp_transform___redArg___lam__5), 6, 3);
lean_closure_set(v___f_4217_, 0, v_toPure_4209_);
lean_closure_set(v___f_4217_, 1, v_inst_4194_);
lean_closure_set(v___f_4217_, 2, v_toBind_4207_);
v___f_4218_ = lean_alloc_closure((void*)(l_Lean_Meta_MatcherApp_transform___redArg___lam__6), 2, 1);
lean_closure_set(v___f_4218_, 0, v_toPure_4209_);
v___f_4219_ = lean_alloc_closure((void*)(l_Lean_Meta_MatcherApp_transform___redArg___lam__7), 2, 1);
lean_closure_set(v___f_4219_, 0, v_toPure_4209_);
v___x_4220_ = l_instInhabitedOfMonad___redArg(v_inst_4196_, v___x_4216_);
v___x_4221_ = lean_box(v_addEqualities_4201_);
v___x_4222_ = lean_box(v_useSplitter_4200_);
v___f_4223_ = lean_alloc_closure((void*)(l_Lean_Meta_MatcherApp_transform___redArg___lam__64___boxed), 23, 22);
lean_closure_set(v___f_4223_, 0, v_matcherApp_4199_);
lean_closure_set(v___f_4223_, 1, v_toPure_4209_);
lean_closure_set(v___f_4223_, 2, v___x_4221_);
lean_closure_set(v___f_4223_, 3, v_inst_4194_);
lean_closure_set(v___f_4223_, 4, v_toBind_4207_);
lean_closure_set(v___f_4223_, 5, v_inst_4196_);
lean_closure_set(v___f_4223_, 6, v_onMotive_4203_);
lean_closure_set(v___f_4223_, 7, v_inst_4197_);
lean_closure_set(v___f_4223_, 8, v_onRemaining_4205_);
lean_closure_set(v___f_4223_, 9, v_inst_4195_);
lean_closure_set(v___f_4223_, 10, v___f_4219_);
lean_closure_set(v___f_4223_, 11, v_onAlt_4204_);
lean_closure_set(v___f_4223_, 12, v___f_4215_);
lean_closure_set(v___f_4223_, 13, v___x_4222_);
lean_closure_set(v___f_4223_, 14, v___f_4218_);
lean_closure_set(v___f_4223_, 15, v___x_4212_);
lean_closure_set(v___f_4223_, 16, v___x_4220_);
lean_closure_set(v___f_4223_, 17, v_toMonadExceptOf_4210_);
lean_closure_set(v___f_4223_, 18, v___f_4213_);
lean_closure_set(v___f_4223_, 19, v___f_4217_);
lean_closure_set(v___f_4223_, 20, v_onParams_4202_);
lean_closure_set(v___f_4223_, 21, v_inst_4198_);
v___x_4224_ = lean_apply_4(v_toBind_4207_, lean_box(0), lean_box(0), v_getEnv_4208_, v___f_4223_);
return v___x_4224_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_MatcherApp_transform___redArg___boxed(lean_object* v_inst_4225_, lean_object* v_inst_4226_, lean_object* v_inst_4227_, lean_object* v_inst_4228_, lean_object* v_inst_4229_, lean_object* v_matcherApp_4230_, lean_object* v_useSplitter_4231_, lean_object* v_addEqualities_4232_, lean_object* v_onParams_4233_, lean_object* v_onMotive_4234_, lean_object* v_onAlt_4235_, lean_object* v_onRemaining_4236_){
_start:
{
uint8_t v_useSplitter_boxed_4237_; uint8_t v_addEqualities_boxed_4238_; lean_object* v_res_4239_; 
v_useSplitter_boxed_4237_ = lean_unbox(v_useSplitter_4231_);
v_addEqualities_boxed_4238_ = lean_unbox(v_addEqualities_4232_);
v_res_4239_ = l_Lean_Meta_MatcherApp_transform___redArg(v_inst_4225_, v_inst_4226_, v_inst_4227_, v_inst_4228_, v_inst_4229_, v_matcherApp_4230_, v_useSplitter_boxed_4237_, v_addEqualities_boxed_4238_, v_onParams_4233_, v_onMotive_4234_, v_onAlt_4235_, v_onRemaining_4236_);
return v_res_4239_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_MatcherApp_transform(lean_object* v_n_4240_, lean_object* v_inst_4241_, lean_object* v_inst_4242_, lean_object* v_inst_4243_, lean_object* v_inst_4244_, lean_object* v_inst_4245_, lean_object* v_inst_4246_, lean_object* v_inst_4247_, lean_object* v_inst_4248_, lean_object* v_matcherApp_4249_, uint8_t v_useSplitter_4250_, uint8_t v_addEqualities_4251_, lean_object* v_onParams_4252_, lean_object* v_onMotive_4253_, lean_object* v_onAlt_4254_, lean_object* v_onRemaining_4255_){
_start:
{
lean_object* v___x_4256_; 
v___x_4256_ = l_Lean_Meta_MatcherApp_transform___redArg(v_inst_4241_, v_inst_4242_, v_inst_4243_, v_inst_4244_, v_inst_4245_, v_matcherApp_4249_, v_useSplitter_4250_, v_addEqualities_4251_, v_onParams_4252_, v_onMotive_4253_, v_onAlt_4254_, v_onRemaining_4255_);
return v___x_4256_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_MatcherApp_transform___boxed(lean_object* v_n_4257_, lean_object* v_inst_4258_, lean_object* v_inst_4259_, lean_object* v_inst_4260_, lean_object* v_inst_4261_, lean_object* v_inst_4262_, lean_object* v_inst_4263_, lean_object* v_inst_4264_, lean_object* v_inst_4265_, lean_object* v_matcherApp_4266_, lean_object* v_useSplitter_4267_, lean_object* v_addEqualities_4268_, lean_object* v_onParams_4269_, lean_object* v_onMotive_4270_, lean_object* v_onAlt_4271_, lean_object* v_onRemaining_4272_){
_start:
{
uint8_t v_useSplitter_boxed_4273_; uint8_t v_addEqualities_boxed_4274_; lean_object* v_res_4275_; 
v_useSplitter_boxed_4273_ = lean_unbox(v_useSplitter_4267_);
v_addEqualities_boxed_4274_ = lean_unbox(v_addEqualities_4268_);
v_res_4275_ = l_Lean_Meta_MatcherApp_transform(v_n_4257_, v_inst_4258_, v_inst_4259_, v_inst_4260_, v_inst_4261_, v_inst_4262_, v_inst_4263_, v_inst_4264_, v_inst_4265_, v_matcherApp_4266_, v_useSplitter_boxed_4273_, v_addEqualities_boxed_4274_, v_onParams_4269_, v_onMotive_4270_, v_onAlt_4271_, v_onRemaining_4272_);
lean_dec_ref(v_inst_4265_);
lean_dec(v_inst_4264_);
lean_dec_ref(v_inst_4263_);
return v_res_4275_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_MatcherApp_inferMatchType___lam__0(lean_object* v___y_4276_, lean_object* v___y_4277_, lean_object* v___y_4278_, lean_object* v___y_4279_, lean_object* v___y_4280_){
_start:
{
lean_object* v___x_4282_; 
v___x_4282_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4282_, 0, v___y_4276_);
return v___x_4282_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_MatcherApp_inferMatchType___lam__0___boxed(lean_object* v___y_4283_, lean_object* v___y_4284_, lean_object* v___y_4285_, lean_object* v___y_4286_, lean_object* v___y_4287_, lean_object* v___y_4288_){
_start:
{
lean_object* v_res_4289_; 
v_res_4289_ = l_Lean_Meta_MatcherApp_inferMatchType___lam__0(v___y_4283_, v___y_4284_, v___y_4285_, v___y_4286_, v___y_4287_);
lean_dec(v___y_4287_);
lean_dec_ref(v___y_4286_);
lean_dec(v___y_4285_);
lean_dec_ref(v___y_4284_);
return v_res_4289_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_MatcherApp_inferMatchType___lam__1(lean_object* v___y_4290_, lean_object* v___y_4291_, lean_object* v___y_4292_, lean_object* v___y_4293_, lean_object* v___y_4294_){
_start:
{
lean_object* v___x_4296_; 
v___x_4296_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4296_, 0, v___y_4290_);
return v___x_4296_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_MatcherApp_inferMatchType___lam__1___boxed(lean_object* v___y_4297_, lean_object* v___y_4298_, lean_object* v___y_4299_, lean_object* v___y_4300_, lean_object* v___y_4301_, lean_object* v___y_4302_){
_start:
{
lean_object* v_res_4303_; 
v_res_4303_ = l_Lean_Meta_MatcherApp_inferMatchType___lam__1(v___y_4297_, v___y_4298_, v___y_4299_, v___y_4300_, v___y_4301_);
lean_dec(v___y_4301_);
lean_dec_ref(v___y_4300_);
lean_dec(v___y_4299_);
lean_dec_ref(v___y_4298_);
return v_res_4303_;
}
}
LEAN_EXPORT uint8_t l_Lean_Option_get___at___00Lean_logAt___at___00Lean_log___at___00Lean_logInfo___at___00Lean_Meta_MatcherApp_inferMatchType_spec__0_spec__0_spec__1_spec__11(lean_object* v_opts_4304_, lean_object* v_opt_4305_){
_start:
{
lean_object* v_name_4306_; lean_object* v_defValue_4307_; lean_object* v_map_4308_; lean_object* v___x_4309_; 
v_name_4306_ = lean_ctor_get(v_opt_4305_, 0);
v_defValue_4307_ = lean_ctor_get(v_opt_4305_, 1);
v_map_4308_ = lean_ctor_get(v_opts_4304_, 0);
v___x_4309_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(v_map_4308_, v_name_4306_);
if (!lean_is_scalar(v___x_4309_))
{
lean_object* v_val_4311_; 
v_val_4311_ = lean_ctor_get(v___x_4309_, 0);
lean_inc(v_val_4311_);
lean_dec_ref_known(v___x_4309_, 1);
if (lean_obj_tag(v_val_4311_) == 1)
{
uint8_t v_v_4312_; 
v_v_4312_ = lean_ctor_get_uint8(v_val_4311_, 0);
lean_dec_ref_known(v_val_4311_, 0);
return v_v_4312_;
}
else
{
uint8_t v___x_4313_; 
lean_dec(v_val_4311_);
v___x_4313_ = lean_unbox(v_defValue_4307_);
return v___x_4313_;
}
}
else
{
uint8_t v___x_4310_; 
v___x_4310_ = lean_unbox(v_defValue_4307_);
return v___x_4310_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00Lean_logAt___at___00Lean_log___at___00Lean_logInfo___at___00Lean_Meta_MatcherApp_inferMatchType_spec__0_spec__0_spec__1_spec__11___boxed(lean_object* v_opts_4314_, lean_object* v_opt_4315_){
_start:
{
uint8_t v_res_4316_; lean_object* v_r_4317_; 
v_res_4316_ = l_Lean_Option_get___at___00Lean_logAt___at___00Lean_log___at___00Lean_logInfo___at___00Lean_Meta_MatcherApp_inferMatchType_spec__0_spec__0_spec__1_spec__11(v_opts_4314_, v_opt_4315_);
lean_dec_ref(v_opt_4315_);
lean_dec_ref(v_opts_4314_);
v_r_4317_ = lean_box(v_res_4316_);
return v_r_4317_;
}
}
LEAN_EXPORT uint8_t l_Lean_logAt___at___00Lean_log___at___00Lean_logInfo___at___00Lean_Meta_MatcherApp_inferMatchType_spec__0_spec__0_spec__1___lam__0(uint8_t v_suppressElabErrors_4326_, lean_object* v_x_4327_){
_start:
{
if (lean_obj_tag(v_x_4327_) == 1)
{
lean_object* v_pre_4328_; 
v_pre_4328_ = lean_ctor_get(v_x_4327_, 0);
switch(lean_obj_tag(v_pre_4328_))
{
case 1:
{
lean_object* v_pre_4329_; 
v_pre_4329_ = lean_ctor_get(v_pre_4328_, 0);
switch(lean_obj_tag(v_pre_4329_))
{
case 0:
{
lean_object* v_str_4330_; lean_object* v_str_4331_; lean_object* v___x_4332_; uint8_t v___x_4333_; 
v_str_4330_ = lean_ctor_get(v_x_4327_, 1);
v_str_4331_ = lean_ctor_get(v_pre_4328_, 1);
v___x_4332_ = ((lean_object*)(l_Lean_logAt___at___00Lean_log___at___00Lean_logInfo___at___00Lean_Meta_MatcherApp_inferMatchType_spec__0_spec__0_spec__1___lam__0___closed__0));
v___x_4333_ = lean_string_dec_eq(v_str_4331_, v___x_4332_);
if (v___x_4333_ == 0)
{
lean_object* v___x_4334_; uint8_t v___x_4335_; 
v___x_4334_ = ((lean_object*)(l_Lean_logAt___at___00Lean_log___at___00Lean_logInfo___at___00Lean_Meta_MatcherApp_inferMatchType_spec__0_spec__0_spec__1___lam__0___closed__1));
v___x_4335_ = lean_string_dec_eq(v_str_4331_, v___x_4334_);
if (v___x_4335_ == 0)
{
return v___x_4335_;
}
else
{
lean_object* v___x_4336_; uint8_t v___x_4337_; 
v___x_4336_ = ((lean_object*)(l_Lean_logAt___at___00Lean_log___at___00Lean_logInfo___at___00Lean_Meta_MatcherApp_inferMatchType_spec__0_spec__0_spec__1___lam__0___closed__2));
v___x_4337_ = lean_string_dec_eq(v_str_4330_, v___x_4336_);
if (v___x_4337_ == 0)
{
return v___x_4337_;
}
else
{
return v_suppressElabErrors_4326_;
}
}
}
else
{
lean_object* v___x_4338_; uint8_t v___x_4339_; 
v___x_4338_ = ((lean_object*)(l_Lean_logAt___at___00Lean_log___at___00Lean_logInfo___at___00Lean_Meta_MatcherApp_inferMatchType_spec__0_spec__0_spec__1___lam__0___closed__3));
v___x_4339_ = lean_string_dec_eq(v_str_4330_, v___x_4338_);
if (v___x_4339_ == 0)
{
return v___x_4339_;
}
else
{
return v_suppressElabErrors_4326_;
}
}
}
case 1:
{
lean_object* v_pre_4340_; 
v_pre_4340_ = lean_ctor_get(v_pre_4329_, 0);
if (lean_obj_tag(v_pre_4340_) == 0)
{
lean_object* v_str_4341_; lean_object* v_str_4342_; lean_object* v_str_4343_; lean_object* v___x_4344_; uint8_t v___x_4345_; 
v_str_4341_ = lean_ctor_get(v_x_4327_, 1);
v_str_4342_ = lean_ctor_get(v_pre_4328_, 1);
v_str_4343_ = lean_ctor_get(v_pre_4329_, 1);
v___x_4344_ = ((lean_object*)(l_Lean_logAt___at___00Lean_log___at___00Lean_logInfo___at___00Lean_Meta_MatcherApp_inferMatchType_spec__0_spec__0_spec__1___lam__0___closed__4));
v___x_4345_ = lean_string_dec_eq(v_str_4343_, v___x_4344_);
if (v___x_4345_ == 0)
{
return v___x_4345_;
}
else
{
lean_object* v___x_4346_; uint8_t v___x_4347_; 
v___x_4346_ = ((lean_object*)(l_Lean_logAt___at___00Lean_log___at___00Lean_logInfo___at___00Lean_Meta_MatcherApp_inferMatchType_spec__0_spec__0_spec__1___lam__0___closed__5));
v___x_4347_ = lean_string_dec_eq(v_str_4342_, v___x_4346_);
if (v___x_4347_ == 0)
{
return v___x_4347_;
}
else
{
lean_object* v___x_4348_; uint8_t v___x_4349_; 
v___x_4348_ = ((lean_object*)(l_Lean_logAt___at___00Lean_log___at___00Lean_logInfo___at___00Lean_Meta_MatcherApp_inferMatchType_spec__0_spec__0_spec__1___lam__0___closed__6));
v___x_4349_ = lean_string_dec_eq(v_str_4341_, v___x_4348_);
if (v___x_4349_ == 0)
{
return v___x_4349_;
}
else
{
return v_suppressElabErrors_4326_;
}
}
}
}
else
{
uint8_t v___x_4350_; 
v___x_4350_ = 0;
return v___x_4350_;
}
}
default: 
{
uint8_t v___x_4351_; 
v___x_4351_ = 0;
return v___x_4351_;
}
}
}
case 0:
{
lean_object* v_str_4352_; lean_object* v___x_4353_; uint8_t v___x_4354_; 
v_str_4352_ = lean_ctor_get(v_x_4327_, 1);
v___x_4353_ = ((lean_object*)(l_Lean_logAt___at___00Lean_log___at___00Lean_logInfo___at___00Lean_Meta_MatcherApp_inferMatchType_spec__0_spec__0_spec__1___lam__0___closed__7));
v___x_4354_ = lean_string_dec_eq(v_str_4352_, v___x_4353_);
if (v___x_4354_ == 0)
{
return v___x_4354_;
}
else
{
return v_suppressElabErrors_4326_;
}
}
default: 
{
uint8_t v___x_4355_; 
v___x_4355_ = 0;
return v___x_4355_;
}
}
}
else
{
uint8_t v___x_4356_; 
v___x_4356_ = 0;
return v___x_4356_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_logAt___at___00Lean_log___at___00Lean_logInfo___at___00Lean_Meta_MatcherApp_inferMatchType_spec__0_spec__0_spec__1___lam__0___boxed(lean_object* v_suppressElabErrors_4357_, lean_object* v_x_4358_){
_start:
{
uint8_t v_suppressElabErrors_boxed_4359_; uint8_t v_res_4360_; lean_object* v_r_4361_; 
v_suppressElabErrors_boxed_4359_ = lean_unbox(v_suppressElabErrors_4357_);
v_res_4360_ = l_Lean_logAt___at___00Lean_log___at___00Lean_logInfo___at___00Lean_Meta_MatcherApp_inferMatchType_spec__0_spec__0_spec__1___lam__0(v_suppressElabErrors_boxed_4359_, v_x_4358_);
lean_dec(v_x_4358_);
v_r_4361_ = lean_box(v_res_4360_);
return v_r_4361_;
}
}
LEAN_EXPORT lean_object* l_Lean_logAt___at___00Lean_log___at___00Lean_logInfo___at___00Lean_Meta_MatcherApp_inferMatchType_spec__0_spec__0_spec__1(lean_object* v_ref_4363_, lean_object* v_msgData_4364_, uint8_t v_severity_4365_, uint8_t v_isSilent_4366_, lean_object* v___y_4367_, lean_object* v___y_4368_, lean_object* v___y_4369_, lean_object* v___y_4370_){
_start:
{
lean_object* v___y_4373_; uint8_t v___y_4374_; uint8_t v___y_4375_; lean_object* v___y_4376_; lean_object* v___y_4377_; lean_object* v___y_4378_; lean_object* v___y_4379_; lean_object* v_toCold_4380_; lean_object* v___y_4381_; lean_object* v___y_4410_; lean_object* v___y_4411_; lean_object* v___y_4412_; uint8_t v___y_4413_; uint8_t v___y_4414_; lean_object* v___y_4415_; uint8_t v___y_4416_; lean_object* v___y_4417_; lean_object* v___y_4437_; lean_object* v___y_4438_; uint8_t v___y_4439_; uint8_t v___y_4440_; uint8_t v___y_4441_; lean_object* v___y_4442_; lean_object* v___y_4443_; uint8_t v___y_4447_; uint8_t v___y_4448_; uint8_t v___x_4458_; uint8_t v___y_4460_; uint8_t v___x_4466_; 
v___x_4458_ = 2;
v___x_4466_ = l_Lean_instBEqMessageSeverity_beq(v_severity_4365_, v___x_4458_);
if (v___x_4466_ == 0)
{
v___y_4460_ = v___x_4466_;
goto v___jp_4459_;
}
else
{
uint8_t v___x_4467_; 
lean_inc_ref(v_msgData_4364_);
v___x_4467_ = l_Lean_MessageData_hasSyntheticSorry(v_msgData_4364_);
if (v___x_4467_ == 0)
{
v___y_4460_ = v___x_4467_;
goto v___jp_4459_;
}
else
{
lean_object* v___x_4468_; lean_object* v___x_4469_; 
lean_dec_ref(v_msgData_4364_);
v___x_4468_ = lean_box(0);
v___x_4469_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4469_, 0, v___x_4468_);
return v___x_4469_;
}
}
v___jp_4372_:
{
lean_object* v_currNamespace_4382_; lean_object* v_openDecls_4383_; lean_object* v___x_4384_; lean_object* v___x_4385_; lean_object* v___x_4386_; lean_object* v___x_4387_; lean_object* v_env_4388_; lean_object* v_nextMacroScope_4389_; lean_object* v_ngen_4390_; lean_object* v_auxDeclNGen_4391_; lean_object* v_traceState_4392_; lean_object* v_cache_4393_; lean_object* v_recordedDeps_4394_; lean_object* v_messages_4395_; lean_object* v_infoState_4396_; lean_object* v_snapshotTasks_4397_; lean_object* v___x_4399_; uint8_t v_isShared_4400_; uint8_t v_isSharedCheck_4408_; 
v_currNamespace_4382_ = lean_ctor_get(v_toCold_4380_, 4);
v_openDecls_4383_ = lean_ctor_get(v_toCold_4380_, 5);
lean_inc(v_openDecls_4383_);
lean_inc(v_currNamespace_4382_);
v___x_4384_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4384_, 0, v_currNamespace_4382_);
lean_ctor_set(v___x_4384_, 1, v_openDecls_4383_);
v___x_4385_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_4385_, 0, v___x_4384_);
lean_ctor_set(v___x_4385_, 1, v___y_4377_);
lean_inc_ref(v___y_4376_);
lean_inc_ref(v___y_4373_);
v___x_4386_ = lean_alloc_ctor(0, 5, 3);
lean_ctor_set(v___x_4386_, 0, v___y_4373_);
lean_ctor_set(v___x_4386_, 1, v___y_4379_);
lean_ctor_set(v___x_4386_, 2, v___y_4378_);
lean_ctor_set(v___x_4386_, 3, v___y_4376_);
lean_ctor_set(v___x_4386_, 4, v___x_4385_);
lean_ctor_set_uint8(v___x_4386_, sizeof(void*)*5, v___y_4375_);
lean_ctor_set_uint8(v___x_4386_, sizeof(void*)*5 + 1, v___y_4374_);
lean_ctor_set_uint8(v___x_4386_, sizeof(void*)*5 + 2, v_isSilent_4366_);
v___x_4387_ = lean_st_ref_take(v___y_4381_);
v_env_4388_ = lean_ctor_get(v___x_4387_, 0);
v_nextMacroScope_4389_ = lean_ctor_get(v___x_4387_, 1);
v_ngen_4390_ = lean_ctor_get(v___x_4387_, 2);
v_auxDeclNGen_4391_ = lean_ctor_get(v___x_4387_, 3);
v_traceState_4392_ = lean_ctor_get(v___x_4387_, 4);
v_cache_4393_ = lean_ctor_get(v___x_4387_, 5);
v_recordedDeps_4394_ = lean_ctor_get(v___x_4387_, 6);
v_messages_4395_ = lean_ctor_get(v___x_4387_, 7);
v_infoState_4396_ = lean_ctor_get(v___x_4387_, 8);
v_snapshotTasks_4397_ = lean_ctor_get(v___x_4387_, 9);
v_isSharedCheck_4408_ = !lean_is_exclusive(v___x_4387_);
if (v_isSharedCheck_4408_ == 0)
{
v___x_4399_ = v___x_4387_;
v_isShared_4400_ = v_isSharedCheck_4408_;
goto v_resetjp_4398_;
}
else
{
lean_inc(v_snapshotTasks_4397_);
lean_inc(v_infoState_4396_);
lean_inc(v_messages_4395_);
lean_inc(v_recordedDeps_4394_);
lean_inc(v_cache_4393_);
lean_inc(v_traceState_4392_);
lean_inc(v_auxDeclNGen_4391_);
lean_inc(v_ngen_4390_);
lean_inc(v_nextMacroScope_4389_);
lean_inc(v_env_4388_);
lean_dec(v___x_4387_);
v___x_4399_ = lean_box(0);
v_isShared_4400_ = v_isSharedCheck_4408_;
goto v_resetjp_4398_;
}
v_resetjp_4398_:
{
lean_object* v___x_4401_; lean_object* v___x_4402_; lean_object* v___x_4404_; 
v___x_4401_ = lean_box(0);
v___x_4402_ = l_Lean_MessageLog_add(v___x_4386_, v_messages_4395_);
if (v_isShared_4400_ == 0)
{
lean_ctor_set(v___x_4399_, 7, v___x_4402_);
v___x_4404_ = v___x_4399_;
goto v_reusejp_4403_;
}
else
{
lean_object* v_reuseFailAlloc_4407_; 
v_reuseFailAlloc_4407_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_4407_, 0, v_env_4388_);
lean_ctor_set(v_reuseFailAlloc_4407_, 1, v_nextMacroScope_4389_);
lean_ctor_set(v_reuseFailAlloc_4407_, 2, v_ngen_4390_);
lean_ctor_set(v_reuseFailAlloc_4407_, 3, v_auxDeclNGen_4391_);
lean_ctor_set(v_reuseFailAlloc_4407_, 4, v_traceState_4392_);
lean_ctor_set(v_reuseFailAlloc_4407_, 5, v_cache_4393_);
lean_ctor_set(v_reuseFailAlloc_4407_, 6, v_recordedDeps_4394_);
lean_ctor_set(v_reuseFailAlloc_4407_, 7, v___x_4402_);
lean_ctor_set(v_reuseFailAlloc_4407_, 8, v_infoState_4396_);
lean_ctor_set(v_reuseFailAlloc_4407_, 9, v_snapshotTasks_4397_);
v___x_4404_ = v_reuseFailAlloc_4407_;
goto v_reusejp_4403_;
}
v_reusejp_4403_:
{
lean_object* v___x_4405_; lean_object* v___x_4406_; 
v___x_4405_ = lean_st_ref_put(v___y_4381_, v___x_4404_);
v___x_4406_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4406_, 0, v___x_4401_);
return v___x_4406_;
}
}
}
v___jp_4409_:
{
lean_object* v_fileName_4418_; lean_object* v_fileMap_4419_; lean_object* v___x_4420_; lean_object* v___x_4421_; lean_object* v_a_4422_; lean_object* v___x_4424_; uint8_t v_isShared_4425_; uint8_t v_isSharedCheck_4435_; 
v_fileName_4418_ = lean_ctor_get(v___y_4412_, 0);
v_fileMap_4419_ = lean_ctor_get(v___y_4412_, 1);
v___x_4420_ = l___private_Lean_Log_0__Lean_MessageData_appendDescriptionWidgetIfNamed(v_msgData_4364_);
v___x_4421_ = l_Lean_addMessageContextFull___at___00Lean_throwError___at___00__private_Lean_Meta_Match_MatcherApp_Transform_0__Lean_Meta_MatcherApp_updateAlts_spec__0_spec__0(v___x_4420_, v___y_4367_, v___y_4368_, v___y_4369_, v___y_4370_);
v_a_4422_ = lean_ctor_get(v___x_4421_, 0);
v_isSharedCheck_4435_ = !lean_is_exclusive(v___x_4421_);
if (v_isSharedCheck_4435_ == 0)
{
v___x_4424_ = v___x_4421_;
v_isShared_4425_ = v_isSharedCheck_4435_;
goto v_resetjp_4423_;
}
else
{
lean_inc(v_a_4422_);
lean_dec(v___x_4421_);
v___x_4424_ = lean_box(0);
v_isShared_4425_ = v_isSharedCheck_4435_;
goto v_resetjp_4423_;
}
v_resetjp_4423_:
{
lean_object* v___x_4426_; lean_object* v___x_4427_; lean_object* v___x_4428_; lean_object* v___x_4429_; 
lean_inc_ref_n(v_fileMap_4419_, 2);
v___x_4426_ = l_Lean_FileMap_toPosition(v_fileMap_4419_, v___y_4415_);
lean_dec(v___y_4415_);
v___x_4427_ = l_Lean_FileMap_toPosition(v_fileMap_4419_, v___y_4417_);
lean_dec(v___y_4417_);
v___x_4428_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4428_, 0, v___x_4427_);
v___x_4429_ = ((lean_object*)(l_Lean_logAt___at___00Lean_log___at___00Lean_logInfo___at___00Lean_Meta_MatcherApp_inferMatchType_spec__0_spec__0_spec__1___closed__0));
if (v___y_4416_ == 0)
{
lean_del_object(v___x_4424_);
lean_dec_ref(v___y_4411_);
v___y_4373_ = v_fileName_4418_;
v___y_4374_ = v___y_4413_;
v___y_4375_ = v___y_4414_;
v___y_4376_ = v___x_4429_;
v___y_4377_ = v_a_4422_;
v___y_4378_ = v___x_4428_;
v___y_4379_ = v___x_4426_;
v_toCold_4380_ = v___y_4410_;
v___y_4381_ = v___y_4370_;
goto v___jp_4372_;
}
else
{
uint8_t v___x_4430_; 
lean_inc(v_a_4422_);
v___x_4430_ = l_Lean_MessageData_hasTag(v___y_4411_, v_a_4422_);
if (v___x_4430_ == 0)
{
lean_object* v___x_4431_; lean_object* v___x_4433_; 
lean_dec_ref_known(v___x_4428_, 1);
lean_dec_ref(v___x_4426_);
lean_dec(v_a_4422_);
v___x_4431_ = lean_box(0);
if (v_isShared_4425_ == 0)
{
lean_ctor_set(v___x_4424_, 0, v___x_4431_);
v___x_4433_ = v___x_4424_;
goto v_reusejp_4432_;
}
else
{
lean_object* v_reuseFailAlloc_4434_; 
v_reuseFailAlloc_4434_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4434_, 0, v___x_4431_);
v___x_4433_ = v_reuseFailAlloc_4434_;
goto v_reusejp_4432_;
}
v_reusejp_4432_:
{
return v___x_4433_;
}
}
else
{
lean_del_object(v___x_4424_);
v___y_4373_ = v_fileName_4418_;
v___y_4374_ = v___y_4413_;
v___y_4375_ = v___y_4414_;
v___y_4376_ = v___x_4429_;
v___y_4377_ = v_a_4422_;
v___y_4378_ = v___x_4428_;
v___y_4379_ = v___x_4426_;
v_toCold_4380_ = v___y_4410_;
v___y_4381_ = v___y_4370_;
goto v___jp_4372_;
}
}
}
}
v___jp_4436_:
{
lean_object* v___x_4444_; 
v___x_4444_ = l_Lean_Syntax_getTailPos_x3f(v___y_4442_, v___y_4441_);
lean_dec(v___y_4442_);
if (!lean_is_scalar(v___x_4444_))
{
lean_object* v_val_4445_; 
v_val_4445_ = lean_ctor_get(v___x_4444_, 0);
lean_inc(v_val_4445_);
lean_dec_ref_known(v___x_4444_, 1);
v___y_4410_ = v___y_4437_;
v___y_4411_ = v___y_4438_;
v___y_4412_ = v___y_4437_;
v___y_4413_ = v___y_4440_;
v___y_4414_ = v___y_4441_;
v___y_4415_ = v___y_4443_;
v___y_4416_ = v___y_4439_;
v___y_4417_ = v_val_4445_;
goto v___jp_4409_;
}
else
{
lean_inc(v___y_4443_);
v___y_4410_ = v___y_4437_;
v___y_4411_ = v___y_4438_;
v___y_4412_ = v___y_4437_;
v___y_4413_ = v___y_4440_;
v___y_4414_ = v___y_4441_;
v___y_4415_ = v___y_4443_;
v___y_4416_ = v___y_4439_;
v___y_4417_ = v___y_4443_;
goto v___jp_4409_;
}
}
v___jp_4446_:
{
lean_object* v_toCold_4449_; lean_object* v_ref_4450_; uint8_t v_suppressElabErrors_4451_; lean_object* v___x_4452_; lean_object* v___f_4453_; lean_object* v_ref_4454_; lean_object* v___x_4455_; 
v_toCold_4449_ = lean_ctor_get(v___y_4369_, 0);
v_ref_4450_ = lean_ctor_get(v___y_4369_, 2);
v_suppressElabErrors_4451_ = lean_ctor_get_uint8(v___y_4369_, sizeof(void*)*3 + 2);
v___x_4452_ = lean_box(v_suppressElabErrors_4451_);
v___f_4453_ = lean_alloc_closure((void*)(l_Lean_logAt___at___00Lean_log___at___00Lean_logInfo___at___00Lean_Meta_MatcherApp_inferMatchType_spec__0_spec__0_spec__1___lam__0___boxed), 2, 1);
lean_closure_set(v___f_4453_, 0, v___x_4452_);
v_ref_4454_ = l_Lean_replaceRef(v_ref_4363_, v_ref_4450_);
v___x_4455_ = l_Lean_Syntax_getPos_x3f(v_ref_4454_, v___y_4447_);
if (!lean_is_scalar(v___x_4455_))
{
lean_object* v_val_4457_; 
v_val_4457_ = lean_ctor_get(v___x_4455_, 0);
lean_inc(v_val_4457_);
lean_dec_ref_known(v___x_4455_, 1);
v___y_4437_ = v_toCold_4449_;
v___y_4438_ = v___f_4453_;
v___y_4439_ = v_suppressElabErrors_4451_;
v___y_4440_ = v___y_4448_;
v___y_4441_ = v___y_4447_;
v___y_4442_ = v_ref_4454_;
v___y_4443_ = v_val_4457_;
goto v___jp_4436_;
}
else
{
lean_object* v___x_4456_; 
v___x_4456_ = lean_unsigned_to_nat(0u);
v___y_4437_ = v_toCold_4449_;
v___y_4438_ = v___f_4453_;
v___y_4439_ = v_suppressElabErrors_4451_;
v___y_4440_ = v___y_4448_;
v___y_4441_ = v___y_4447_;
v___y_4442_ = v_ref_4454_;
v___y_4443_ = v___x_4456_;
goto v___jp_4436_;
}
}
v___jp_4459_:
{
uint8_t v___x_4461_; uint8_t v___x_4462_; 
v___x_4461_ = 1;
v___x_4462_ = l_Lean_instBEqMessageSeverity_beq(v_severity_4365_, v___x_4461_);
if (v___x_4462_ == 0)
{
v___y_4447_ = v___y_4460_;
v___y_4448_ = v_severity_4365_;
goto v___jp_4446_;
}
else
{
lean_object* v___x_4463_; lean_object* v___x_4464_; uint8_t v___x_4465_; 
v___x_4463_ = l_Lean_Core_instMonadOptionsCoreM_checkedOptions(v___y_4369_);
v___x_4464_ = l_Lean_warningAsError;
v___x_4465_ = l_Lean_Option_get___at___00Lean_logAt___at___00Lean_log___at___00Lean_logInfo___at___00Lean_Meta_MatcherApp_inferMatchType_spec__0_spec__0_spec__1_spec__11(v___x_4463_, v___x_4464_);
lean_dec_ref(v___x_4463_);
if (v___x_4465_ == 0)
{
v___y_4447_ = v___y_4460_;
v___y_4448_ = v_severity_4365_;
goto v___jp_4446_;
}
else
{
v___y_4447_ = v___y_4460_;
v___y_4448_ = v___x_4458_;
goto v___jp_4446_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_logAt___at___00Lean_log___at___00Lean_logInfo___at___00Lean_Meta_MatcherApp_inferMatchType_spec__0_spec__0_spec__1___boxed(lean_object* v_ref_4470_, lean_object* v_msgData_4471_, lean_object* v_severity_4472_, lean_object* v_isSilent_4473_, lean_object* v___y_4474_, lean_object* v___y_4475_, lean_object* v___y_4476_, lean_object* v___y_4477_, lean_object* v___y_4478_){
_start:
{
uint8_t v_severity_boxed_4479_; uint8_t v_isSilent_boxed_4480_; lean_object* v_res_4481_; 
v_severity_boxed_4479_ = lean_unbox(v_severity_4472_);
v_isSilent_boxed_4480_ = lean_unbox(v_isSilent_4473_);
v_res_4481_ = l_Lean_logAt___at___00Lean_log___at___00Lean_logInfo___at___00Lean_Meta_MatcherApp_inferMatchType_spec__0_spec__0_spec__1(v_ref_4470_, v_msgData_4471_, v_severity_boxed_4479_, v_isSilent_boxed_4480_, v___y_4474_, v___y_4475_, v___y_4476_, v___y_4477_);
lean_dec(v___y_4477_);
lean_dec_ref(v___y_4476_);
lean_dec(v___y_4475_);
lean_dec_ref(v___y_4474_);
lean_dec(v_ref_4470_);
return v_res_4481_;
}
}
LEAN_EXPORT lean_object* l_Lean_log___at___00Lean_logInfo___at___00Lean_Meta_MatcherApp_inferMatchType_spec__0_spec__0(lean_object* v_msgData_4482_, uint8_t v_severity_4483_, uint8_t v_isSilent_4484_, lean_object* v___y_4485_, lean_object* v___y_4486_, lean_object* v___y_4487_, lean_object* v___y_4488_){
_start:
{
lean_object* v_ref_4490_; lean_object* v___x_4491_; 
v_ref_4490_ = lean_ctor_get(v___y_4487_, 2);
v___x_4491_ = l_Lean_logAt___at___00Lean_log___at___00Lean_logInfo___at___00Lean_Meta_MatcherApp_inferMatchType_spec__0_spec__0_spec__1(v_ref_4490_, v_msgData_4482_, v_severity_4483_, v_isSilent_4484_, v___y_4485_, v___y_4486_, v___y_4487_, v___y_4488_);
return v___x_4491_;
}
}
LEAN_EXPORT lean_object* l_Lean_log___at___00Lean_logInfo___at___00Lean_Meta_MatcherApp_inferMatchType_spec__0_spec__0___boxed(lean_object* v_msgData_4492_, lean_object* v_severity_4493_, lean_object* v_isSilent_4494_, lean_object* v___y_4495_, lean_object* v___y_4496_, lean_object* v___y_4497_, lean_object* v___y_4498_, lean_object* v___y_4499_){
_start:
{
uint8_t v_severity_boxed_4500_; uint8_t v_isSilent_boxed_4501_; lean_object* v_res_4502_; 
v_severity_boxed_4500_ = lean_unbox(v_severity_4493_);
v_isSilent_boxed_4501_ = lean_unbox(v_isSilent_4494_);
v_res_4502_ = l_Lean_log___at___00Lean_logInfo___at___00Lean_Meta_MatcherApp_inferMatchType_spec__0_spec__0(v_msgData_4492_, v_severity_boxed_4500_, v_isSilent_boxed_4501_, v___y_4495_, v___y_4496_, v___y_4497_, v___y_4498_);
lean_dec(v___y_4498_);
lean_dec_ref(v___y_4497_);
lean_dec(v___y_4496_);
lean_dec_ref(v___y_4495_);
return v_res_4502_;
}
}
LEAN_EXPORT lean_object* l_Lean_logInfo___at___00Lean_Meta_MatcherApp_inferMatchType_spec__0(lean_object* v_msgData_4503_, lean_object* v___y_4504_, lean_object* v___y_4505_, lean_object* v___y_4506_, lean_object* v___y_4507_){
_start:
{
uint8_t v___x_4509_; uint8_t v___x_4510_; lean_object* v___x_4511_; 
v___x_4509_ = 0;
v___x_4510_ = 0;
v___x_4511_ = l_Lean_log___at___00Lean_logInfo___at___00Lean_Meta_MatcherApp_inferMatchType_spec__0_spec__0(v_msgData_4503_, v___x_4509_, v___x_4510_, v___y_4504_, v___y_4505_, v___y_4506_, v___y_4507_);
return v___x_4511_;
}
}
LEAN_EXPORT lean_object* l_Lean_logInfo___at___00Lean_Meta_MatcherApp_inferMatchType_spec__0___boxed(lean_object* v_msgData_4512_, lean_object* v___y_4513_, lean_object* v___y_4514_, lean_object* v___y_4515_, lean_object* v___y_4516_, lean_object* v___y_4517_){
_start:
{
lean_object* v_res_4518_; 
v_res_4518_ = l_Lean_logInfo___at___00Lean_Meta_MatcherApp_inferMatchType_spec__0(v_msgData_4512_, v___y_4513_, v___y_4514_, v___y_4515_, v___y_4516_);
lean_dec(v___y_4516_);
lean_dec_ref(v___y_4515_);
lean_dec(v___y_4514_);
lean_dec_ref(v___y_4513_);
return v_res_4518_;
}
}
static lean_object* _init_l_Lean_Meta_MatcherApp_inferMatchType___lam__2___closed__1(void){
_start:
{
lean_object* v___x_4520_; lean_object* v___x_4521_; 
v___x_4520_ = ((lean_object*)(l_Lean_Meta_MatcherApp_inferMatchType___lam__2___closed__0));
v___x_4521_ = l_Lean_stringToMessageData(v___x_4520_);
return v___x_4521_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_MatcherApp_inferMatchType___lam__2(uint8_t v___x_4522_, lean_object* v___altIdx_4523_, lean_object* v_expAltType_4524_, lean_object* v___altFVars_4525_, lean_object* v_alt_4526_, lean_object* v___y_4527_, lean_object* v___y_4528_, lean_object* v___y_4529_, lean_object* v___y_4530_){
_start:
{
lean_object* v___x_4532_; 
lean_inc_ref(v_alt_4526_);
v___x_4532_ = lean_infer_type(v_alt_4526_, v___y_4527_, v___y_4528_, v___y_4529_, v___y_4530_);
if (lean_ptr_tag(v___x_4532_) == 0)
{
lean_object* v_a_4533_; lean_object* v___x_4534_; 
v_a_4533_ = lean_ctor_get(v___x_4532_, 0);
lean_inc(v_a_4533_);
lean_dec_ref_known(v___x_4532_, 1);
v___x_4534_ = l_Lean_Meta_mkEq(v_expAltType_4524_, v_a_4533_, v___y_4527_, v___y_4528_, v___y_4529_, v___y_4530_);
if (lean_ptr_tag(v___x_4534_) == 0)
{
lean_object* v_a_4535_; lean_object* v___x_4536_; lean_object* v___x_4537_; 
v_a_4535_ = lean_ctor_get(v___x_4534_, 0);
lean_inc(v_a_4535_);
lean_dec_ref_known(v___x_4534_, 1);
v___x_4536_ = lean_box(0);
v___x_4537_ = l_Lean_Meta_mkFreshExprSyntheticOpaqueMVar(v_a_4535_, v___x_4536_, v___y_4527_, v___y_4528_, v___y_4529_, v___y_4530_);
if (lean_ptr_tag(v___x_4537_) == 0)
{
lean_object* v_a_4538_; lean_object* v___x_4540_; uint8_t v_isShared_4541_; uint8_t v_isSharedCheck_4592_; 
v_a_4538_ = lean_ctor_get(v___x_4537_, 0);
v_isSharedCheck_4592_ = !lean_is_exclusive(v___x_4537_);
if (v_isSharedCheck_4592_ == 0)
{
v___x_4540_ = v___x_4537_;
v_isShared_4541_ = v_isSharedCheck_4592_;
goto v_resetjp_4539_;
}
else
{
lean_inc(v_a_4538_);
lean_dec(v___x_4537_);
v___x_4540_ = lean_box(0);
v_isShared_4541_ = v_isSharedCheck_4592_;
goto v_resetjp_4539_;
}
v_resetjp_4539_:
{
lean_object* v___x_4542_; lean_object* v___x_4543_; 
v___x_4542_ = l_Lean_Expr_mvarId_x21(v_a_4538_);
v___x_4543_ = l_Lean_Meta_Split_simpMatchTarget(v___x_4542_, v___y_4527_, v___y_4528_, v___y_4529_, v___y_4530_);
if (lean_ptr_tag(v___x_4543_) == 0)
{
lean_object* v_a_4544_; lean_object* v___x_4545_; 
v_a_4544_ = lean_ctor_get(v___x_4543_, 0);
lean_inc_n(v_a_4544_, 2);
lean_dec_ref_known(v___x_4543_, 1);
v___x_4545_ = l_Lean_MVarId_refl(v_a_4544_, v___x_4522_, v___y_4527_, v___y_4528_, v___y_4529_, v___y_4530_);
if (lean_ptr_tag(v___x_4545_) == 0)
{
lean_object* v___x_4546_; 
lean_dec_ref_known(v___x_4545_, 1);
lean_dec(v_a_4544_);
lean_del_object(v___x_4540_);
v___x_4546_ = l_Lean_Meta_mkEqMPR(v_a_4538_, v_alt_4526_, v___y_4527_, v___y_4528_, v___y_4529_, v___y_4530_);
return v___x_4546_;
}
else
{
lean_object* v_a_4547_; lean_object* v___x_4549_; uint8_t v_isShared_4550_; uint8_t v_isSharedCheck_4583_; 
v_a_4547_ = lean_ctor_get(v___x_4545_, 0);
v_isSharedCheck_4583_ = !lean_is_exclusive(v___x_4545_);
if (v_isSharedCheck_4583_ == 0)
{
v___x_4549_ = v___x_4545_;
v_isShared_4550_ = v_isSharedCheck_4583_;
goto v_resetjp_4548_;
}
else
{
lean_inc(v_a_4547_);
lean_dec(v___x_4545_);
v___x_4549_ = lean_box(0);
v_isShared_4550_ = v_isSharedCheck_4583_;
goto v_resetjp_4548_;
}
v_resetjp_4548_:
{
uint8_t v___x_4551_; 
v___x_4551_ = l_Lean_Exception_isInterrupt(v_a_4547_);
if (v___x_4551_ == 0)
{
uint8_t v___x_4552_; 
lean_inc(v_a_4547_);
v___x_4552_ = l_Lean_Exception_isRuntime(v_a_4547_);
if (v___x_4552_ == 0)
{
lean_object* v___x_4553_; lean_object* v___x_4555_; 
lean_del_object(v___x_4549_);
lean_dec(v_a_4547_);
v___x_4553_ = lean_obj_once(&l_Lean_Meta_MatcherApp_inferMatchType___lam__2___closed__1, &l_Lean_Meta_MatcherApp_inferMatchType___lam__2___closed__1_once, _init_l_Lean_Meta_MatcherApp_inferMatchType___lam__2___closed__1);
lean_inc(v_a_4544_);
if (v_isShared_4541_ == 0)
{
lean_ctor_set_tag(v___x_4540_, 2);
lean_ctor_set(v___x_4540_, 0, v_a_4544_);
v___x_4555_ = v___x_4540_;
goto v_reusejp_4554_;
}
else
{
lean_object* v_reuseFailAlloc_4576_; 
v_reuseFailAlloc_4576_ = lean_alloc_ctor(2, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4576_, 0, v_a_4544_);
v___x_4555_ = v_reuseFailAlloc_4576_;
goto v_reusejp_4554_;
}
v_reusejp_4554_:
{
lean_object* v___x_4556_; lean_object* v___x_4557_; 
v___x_4556_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_4556_, 0, v___x_4553_);
lean_ctor_set(v___x_4556_, 1, v___x_4555_);
v___x_4557_ = l_Lean_logInfo___at___00Lean_Meta_MatcherApp_inferMatchType_spec__0(v___x_4556_, v___y_4527_, v___y_4528_, v___y_4529_, v___y_4530_);
if (lean_ptr_tag(v___x_4557_) == 0)
{
lean_object* v___x_4558_; 
lean_dec_ref_known(v___x_4557_, 1);
v___x_4558_ = l_Lean_MVarId_admit(v_a_4544_, v___x_4522_, v___y_4527_, v___y_4528_, v___y_4529_, v___y_4530_);
if (lean_ptr_tag(v___x_4558_) == 0)
{
lean_object* v___x_4559_; 
lean_dec_ref_known(v___x_4558_, 1);
v___x_4559_ = l_Lean_Meta_mkEqMPR(v_a_4538_, v_alt_4526_, v___y_4527_, v___y_4528_, v___y_4529_, v___y_4530_);
return v___x_4559_;
}
else
{
lean_object* v_a_4560_; lean_object* v___x_4562_; uint8_t v_isShared_4563_; uint8_t v_isSharedCheck_4567_; 
lean_dec(v_a_4538_);
lean_dec_ref(v_alt_4526_);
v_a_4560_ = lean_ctor_get(v___x_4558_, 0);
v_isSharedCheck_4567_ = !lean_is_exclusive(v___x_4558_);
if (v_isSharedCheck_4567_ == 0)
{
v___x_4562_ = v___x_4558_;
v_isShared_4563_ = v_isSharedCheck_4567_;
goto v_resetjp_4561_;
}
else
{
lean_inc(v_a_4560_);
lean_dec(v___x_4558_);
v___x_4562_ = lean_box(0);
v_isShared_4563_ = v_isSharedCheck_4567_;
goto v_resetjp_4561_;
}
v_resetjp_4561_:
{
lean_object* v___x_4565_; 
if (v_isShared_4563_ == 0)
{
v___x_4565_ = v___x_4562_;
goto v_reusejp_4564_;
}
else
{
lean_object* v_reuseFailAlloc_4566_; 
v_reuseFailAlloc_4566_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4566_, 0, v_a_4560_);
v___x_4565_ = v_reuseFailAlloc_4566_;
goto v_reusejp_4564_;
}
v_reusejp_4564_:
{
return v___x_4565_;
}
}
}
}
else
{
lean_object* v_a_4568_; lean_object* v___x_4570_; uint8_t v_isShared_4571_; uint8_t v_isSharedCheck_4575_; 
lean_dec(v_a_4544_);
lean_dec(v_a_4538_);
lean_dec_ref(v_alt_4526_);
v_a_4568_ = lean_ctor_get(v___x_4557_, 0);
v_isSharedCheck_4575_ = !lean_is_exclusive(v___x_4557_);
if (v_isSharedCheck_4575_ == 0)
{
v___x_4570_ = v___x_4557_;
v_isShared_4571_ = v_isSharedCheck_4575_;
goto v_resetjp_4569_;
}
else
{
lean_inc(v_a_4568_);
lean_dec(v___x_4557_);
v___x_4570_ = lean_box(0);
v_isShared_4571_ = v_isSharedCheck_4575_;
goto v_resetjp_4569_;
}
v_resetjp_4569_:
{
lean_object* v___x_4573_; 
if (v_isShared_4571_ == 0)
{
v___x_4573_ = v___x_4570_;
goto v_reusejp_4572_;
}
else
{
lean_object* v_reuseFailAlloc_4574_; 
v_reuseFailAlloc_4574_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4574_, 0, v_a_4568_);
v___x_4573_ = v_reuseFailAlloc_4574_;
goto v_reusejp_4572_;
}
v_reusejp_4572_:
{
return v___x_4573_;
}
}
}
}
}
else
{
lean_object* v___x_4578_; 
lean_dec(v_a_4544_);
lean_del_object(v___x_4540_);
lean_dec(v_a_4538_);
lean_dec_ref(v_alt_4526_);
if (v_isShared_4550_ == 0)
{
v___x_4578_ = v___x_4549_;
goto v_reusejp_4577_;
}
else
{
lean_object* v_reuseFailAlloc_4579_; 
v_reuseFailAlloc_4579_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4579_, 0, v_a_4547_);
v___x_4578_ = v_reuseFailAlloc_4579_;
goto v_reusejp_4577_;
}
v_reusejp_4577_:
{
return v___x_4578_;
}
}
}
else
{
lean_object* v___x_4581_; 
lean_dec(v_a_4544_);
lean_del_object(v___x_4540_);
lean_dec(v_a_4538_);
lean_dec_ref(v_alt_4526_);
if (v_isShared_4550_ == 0)
{
v___x_4581_ = v___x_4549_;
goto v_reusejp_4580_;
}
else
{
lean_object* v_reuseFailAlloc_4582_; 
v_reuseFailAlloc_4582_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4582_, 0, v_a_4547_);
v___x_4581_ = v_reuseFailAlloc_4582_;
goto v_reusejp_4580_;
}
v_reusejp_4580_:
{
return v___x_4581_;
}
}
}
}
}
else
{
lean_object* v_a_4584_; lean_object* v___x_4586_; uint8_t v_isShared_4587_; uint8_t v_isSharedCheck_4591_; 
lean_del_object(v___x_4540_);
lean_dec(v_a_4538_);
lean_dec_ref(v_alt_4526_);
v_a_4584_ = lean_ctor_get(v___x_4543_, 0);
v_isSharedCheck_4591_ = !lean_is_exclusive(v___x_4543_);
if (v_isSharedCheck_4591_ == 0)
{
v___x_4586_ = v___x_4543_;
v_isShared_4587_ = v_isSharedCheck_4591_;
goto v_resetjp_4585_;
}
else
{
lean_inc(v_a_4584_);
lean_dec(v___x_4543_);
v___x_4586_ = lean_box(0);
v_isShared_4587_ = v_isSharedCheck_4591_;
goto v_resetjp_4585_;
}
v_resetjp_4585_:
{
lean_object* v___x_4589_; 
if (v_isShared_4587_ == 0)
{
v___x_4589_ = v___x_4586_;
goto v_reusejp_4588_;
}
else
{
lean_object* v_reuseFailAlloc_4590_; 
v_reuseFailAlloc_4590_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4590_, 0, v_a_4584_);
v___x_4589_ = v_reuseFailAlloc_4590_;
goto v_reusejp_4588_;
}
v_reusejp_4588_:
{
return v___x_4589_;
}
}
}
}
}
else
{
lean_dec_ref(v_alt_4526_);
return v___x_4537_;
}
}
else
{
lean_dec_ref(v_alt_4526_);
return v___x_4534_;
}
}
else
{
lean_dec_ref(v_alt_4526_);
lean_dec_ref(v_expAltType_4524_);
return v___x_4532_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_MatcherApp_inferMatchType___lam__2___boxed(lean_object* v___x_4593_, lean_object* v___altIdx_4594_, lean_object* v_expAltType_4595_, lean_object* v___altFVars_4596_, lean_object* v_alt_4597_, lean_object* v___y_4598_, lean_object* v___y_4599_, lean_object* v___y_4600_, lean_object* v___y_4601_, lean_object* v___y_4602_){
_start:
{
uint8_t v___x_30743__boxed_4603_; lean_object* v_res_4604_; 
v___x_30743__boxed_4603_ = lean_unbox(v___x_4593_);
v_res_4604_ = l_Lean_Meta_MatcherApp_inferMatchType___lam__2(v___x_30743__boxed_4603_, v___altIdx_4594_, v_expAltType_4595_, v___altFVars_4596_, v_alt_4597_, v___y_4598_, v___y_4599_, v___y_4600_, v___y_4601_);
lean_dec(v___y_4601_);
lean_dec_ref(v___y_4600_);
lean_dec(v___y_4599_);
lean_dec_ref(v___y_4598_);
lean_dec_ref(v___altFVars_4596_);
lean_dec(v___altIdx_4594_);
return v_res_4604_;
}
}
LEAN_EXPORT uint8_t l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_MatcherApp_inferMatchType_spec__2___redArg___lam__0(lean_object* v___x_4605_, lean_object* v_e_4606_){
_start:
{
uint8_t v___x_4607_; 
v___x_4607_ = l_Lean_Expr_hasFVar(v_e_4606_);
if (v___x_4607_ == 0)
{
uint8_t v___x_4608_; 
v___x_4608_ = 2;
return v___x_4608_;
}
else
{
if (lean_ptr_tag(v_e_4606_) == 1)
{
lean_object* v_fvarId_4609_; lean_object* v___x_4610_; uint8_t v___x_4611_; 
v_fvarId_4609_ = lean_ctor_get(v_e_4606_, 0);
v___x_4610_ = l_Lean_Expr_fvarId_x21(v___x_4605_);
v___x_4611_ = l_Lean_instBEqFVarId_beq(v_fvarId_4609_, v___x_4610_);
lean_dec(v___x_4610_);
if (v___x_4611_ == 0)
{
uint8_t v___x_4612_; 
v___x_4612_ = 1;
return v___x_4612_;
}
else
{
uint8_t v___x_4613_; 
v___x_4613_ = 0;
return v___x_4613_;
}
}
else
{
uint8_t v___x_4614_; 
v___x_4614_ = 1;
return v___x_4614_;
}
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_MatcherApp_inferMatchType_spec__2___redArg___lam__0___boxed(lean_object* v___x_4615_, lean_object* v_e_4616_){
_start:
{
uint8_t v_res_4617_; lean_object* v_r_4618_; 
v_res_4617_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_MatcherApp_inferMatchType_spec__2___redArg___lam__0(v___x_4615_, v_e_4616_);
lean_dec_ref(v_e_4616_);
lean_dec_ref(v___x_4615_);
v_r_4618_ = lean_box(v_res_4617_);
return v_r_4618_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_Expr_0__Lean_Expr_hasAnyVar_visit___at___00Lean_Meta_MatcherApp_inferMatchType_spec__1(lean_object* v___x_4619_, lean_object* v_e_4620_){
_start:
{
uint8_t v___x_4621_; lean_object* v_d_4623_; lean_object* v_b_4624_; 
v___x_4621_ = l_Lean_Expr_hasFVar(v_e_4620_);
if (v___x_4621_ == 0)
{
return v___x_4621_;
}
else
{
switch(lean_ptr_tag(v_e_4620_))
{
case 7:
{
lean_object* v_binderType_4627_; lean_object* v_body_4628_; 
v_binderType_4627_ = lean_ctor_get(v_e_4620_, 1);
v_body_4628_ = lean_ctor_get(v_e_4620_, 2);
v_d_4623_ = v_binderType_4627_;
v_b_4624_ = v_body_4628_;
goto v___jp_4622_;
}
case 6:
{
lean_object* v_binderType_4629_; lean_object* v_body_4630_; 
v_binderType_4629_ = lean_ctor_get(v_e_4620_, 1);
v_body_4630_ = lean_ctor_get(v_e_4620_, 2);
v_d_4623_ = v_binderType_4629_;
v_b_4624_ = v_body_4630_;
goto v___jp_4622_;
}
case 10:
{
lean_object* v_expr_4631_; 
v_expr_4631_ = lean_ctor_get(v_e_4620_, 1);
v_e_4620_ = v_expr_4631_;
goto _start;
}
case 11:
{
lean_object* v_struct_4633_; 
v_struct_4633_ = lean_ctor_get(v_e_4620_, 2);
v_e_4620_ = v_struct_4633_;
goto _start;
}
case 8:
{
lean_object* v_type_4635_; lean_object* v_value_4636_; lean_object* v_body_4637_; uint8_t v___x_4638_; 
v_type_4635_ = lean_ctor_get(v_e_4620_, 1);
v_value_4636_ = lean_ctor_get(v_e_4620_, 2);
v_body_4637_ = lean_ctor_get(v_e_4620_, 3);
v___x_4638_ = l___private_Lean_Expr_0__Lean_Expr_hasAnyVar_visit___at___00Lean_Meta_MatcherApp_inferMatchType_spec__1(v___x_4619_, v_type_4635_);
if (v___x_4638_ == 0)
{
uint8_t v___x_4639_; 
v___x_4639_ = l___private_Lean_Expr_0__Lean_Expr_hasAnyVar_visit___at___00Lean_Meta_MatcherApp_inferMatchType_spec__1(v___x_4619_, v_value_4636_);
if (v___x_4639_ == 0)
{
v_e_4620_ = v_body_4637_;
goto _start;
}
else
{
return v___x_4621_;
}
}
else
{
return v___x_4621_;
}
}
case 5:
{
lean_object* v_fn_4641_; lean_object* v_arg_4642_; uint8_t v___x_4643_; 
v_fn_4641_ = lean_ctor_get(v_e_4620_, 0);
v_arg_4642_ = lean_ctor_get(v_e_4620_, 1);
v___x_4643_ = l___private_Lean_Expr_0__Lean_Expr_hasAnyVar_visit___at___00Lean_Meta_MatcherApp_inferMatchType_spec__1(v___x_4619_, v_fn_4641_);
if (v___x_4643_ == 0)
{
v_e_4620_ = v_arg_4642_;
goto _start;
}
else
{
return v___x_4621_;
}
}
default: 
{
if (lean_ptr_tag(v_e_4620_) == 1)
{
lean_object* v_fvarId_4645_; lean_object* v___x_4646_; uint8_t v___x_4647_; 
v_fvarId_4645_ = lean_ctor_get(v_e_4620_, 0);
v___x_4646_ = l_Lean_Expr_fvarId_x21(v___x_4619_);
v___x_4647_ = l_Lean_instBEqFVarId_beq(v_fvarId_4645_, v___x_4646_);
lean_dec(v___x_4646_);
return v___x_4647_;
}
else
{
uint8_t v___x_4648_; 
v___x_4648_ = 0;
return v___x_4648_;
}
}
}
}
v___jp_4622_:
{
uint8_t v___x_4625_; 
v___x_4625_ = l___private_Lean_Expr_0__Lean_Expr_hasAnyVar_visit___at___00Lean_Meta_MatcherApp_inferMatchType_spec__1(v___x_4619_, v_d_4623_);
if (v___x_4625_ == 0)
{
v_e_4620_ = v_b_4624_;
goto _start;
}
else
{
return v___x_4621_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Expr_0__Lean_Expr_hasAnyVar_visit___at___00Lean_Meta_MatcherApp_inferMatchType_spec__1___boxed(lean_object* v___x_4649_, lean_object* v_e_4650_){
_start:
{
uint8_t v_res_4651_; lean_object* v_r_4652_; 
v_res_4651_ = l___private_Lean_Expr_0__Lean_Expr_hasAnyVar_visit___at___00Lean_Meta_MatcherApp_inferMatchType_spec__1(v___x_4649_, v_e_4650_);
lean_dec_ref(v_e_4650_);
lean_dec_ref(v___x_4649_);
v_r_4652_ = lean_box(v_res_4651_);
return v_r_4652_;
}
}
static lean_object* _init_l_WellFounded_opaqueFix_u2083___at___00WellFounded_opaqueFix_u2083___at___00Lean_Meta_MatcherApp_inferMatchType_spec__2_spec__3___redArg___closed__1(void){
_start:
{
lean_object* v___x_4654_; lean_object* v___x_4655_; 
v___x_4654_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00WellFounded_opaqueFix_u2083___at___00Lean_Meta_MatcherApp_inferMatchType_spec__2_spec__3___redArg___closed__0));
v___x_4655_ = l_Lean_stringToMessageData(v___x_4654_);
return v___x_4655_;
}
}
static lean_object* _init_l_WellFounded_opaqueFix_u2083___at___00WellFounded_opaqueFix_u2083___at___00Lean_Meta_MatcherApp_inferMatchType_spec__2_spec__3___redArg___closed__3(void){
_start:
{
lean_object* v___x_4657_; lean_object* v___x_4658_; 
v___x_4657_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00WellFounded_opaqueFix_u2083___at___00Lean_Meta_MatcherApp_inferMatchType_spec__2_spec__3___redArg___closed__2));
v___x_4658_ = l_Lean_stringToMessageData(v___x_4657_);
return v___x_4658_;
}
}
static lean_object* _init_l_WellFounded_opaqueFix_u2083___at___00WellFounded_opaqueFix_u2083___at___00Lean_Meta_MatcherApp_inferMatchType_spec__2_spec__3___redArg___closed__5(void){
_start:
{
lean_object* v___x_4660_; lean_object* v___x_4661_; 
v___x_4660_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00WellFounded_opaqueFix_u2083___at___00Lean_Meta_MatcherApp_inferMatchType_spec__2_spec__3___redArg___closed__4));
v___x_4661_ = l_Lean_stringToMessageData(v___x_4660_);
return v___x_4661_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00WellFounded_opaqueFix_u2083___at___00Lean_Meta_MatcherApp_inferMatchType_spec__2_spec__3___redArg(lean_object* v_a_4662_, lean_object* v_a_4663_, lean_object* v_a_4664_, lean_object* v_b_4665_, lean_object* v___y_4666_, lean_object* v___y_4667_, lean_object* v___y_4668_, lean_object* v___y_4669_){
_start:
{
lean_object* v_array_4671_; lean_object* v_start_4672_; lean_object* v_stop_4673_; lean_object* v___x_4675_; uint8_t v_isShared_4676_; uint8_t v_isSharedCheck_4710_; 
v_array_4671_ = lean_ctor_get(v_a_4664_, 0);
v_start_4672_ = lean_ctor_get(v_a_4664_, 1);
v_stop_4673_ = lean_ctor_get(v_a_4664_, 2);
v_isSharedCheck_4710_ = !lean_is_exclusive(v_a_4664_);
if (v_isSharedCheck_4710_ == 0)
{
v___x_4675_ = v_a_4664_;
v_isShared_4676_ = v_isSharedCheck_4710_;
goto v_resetjp_4674_;
}
else
{
lean_inc(v_stop_4673_);
lean_inc(v_start_4672_);
lean_inc(v_array_4671_);
lean_dec(v_a_4664_);
v___x_4675_ = lean_box(0);
v_isShared_4676_ = v_isSharedCheck_4710_;
goto v_resetjp_4674_;
}
v_resetjp_4674_:
{
uint8_t v___x_4677_; 
v___x_4677_ = lean_nat_dec_lt(v_start_4672_, v_stop_4673_);
if (v___x_4677_ == 0)
{
lean_object* v___x_4678_; 
lean_del_object(v___x_4675_);
lean_dec(v_stop_4673_);
lean_dec(v_start_4672_);
lean_dec_ref(v_array_4671_);
lean_dec_ref(v_a_4663_);
lean_dec_ref(v_a_4662_);
v___x_4678_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4678_, 0, v_b_4665_);
return v___x_4678_;
}
else
{
lean_object* v___x_4679_; lean_object* v___x_4680_; lean_object* v___x_4681_; lean_object* v___x_4683_; 
v___x_4679_ = lean_box(0);
v___x_4680_ = lean_unsigned_to_nat(1u);
v___x_4681_ = lean_nat_add(v_start_4672_, v___x_4680_);
lean_inc_ref(v_array_4671_);
if (v_isShared_4676_ == 0)
{
lean_ctor_set(v___x_4675_, 1, v___x_4681_);
v___x_4683_ = v___x_4675_;
goto v_reusejp_4682_;
}
else
{
lean_object* v_reuseFailAlloc_4709_; 
v_reuseFailAlloc_4709_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_4709_, 0, v_array_4671_);
lean_ctor_set(v_reuseFailAlloc_4709_, 1, v___x_4681_);
lean_ctor_set(v_reuseFailAlloc_4709_, 2, v_stop_4673_);
v___x_4683_ = v_reuseFailAlloc_4709_;
goto v_reusejp_4682_;
}
v_reusejp_4682_:
{
uint8_t v___x_4684_; 
v___x_4684_ = l_Lean_Expr_hasFVar(v_a_4662_);
if (v___x_4684_ == 0)
{
lean_dec(v_start_4672_);
lean_dec_ref(v_array_4671_);
v_a_4664_ = v___x_4683_;
v_b_4665_ = v___x_4679_;
goto _start;
}
else
{
lean_object* v___x_4686_; uint32_t v___x_4701_; uint32_t v___x_4702_; uint8_t v___x_4703_; 
v___x_4686_ = lean_array_fget(v_array_4671_, v_start_4672_);
lean_dec(v_start_4672_);
lean_dec_ref(v_array_4671_);
v___x_4701_ = l_Lean_Expr_approxDepth(v_a_4662_);
v___x_4702_ = 6;
v___x_4703_ = lean_uint32_dec_lt(v___x_4701_, v___x_4702_);
if (v___x_4703_ == 0)
{
lean_object* v___f_4704_; lean_object* v___x_4705_; 
lean_inc(v___x_4686_);
v___f_4704_ = lean_alloc_closure((void*)(l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_MatcherApp_inferMatchType_spec__2___redArg___lam__0___boxed), 2, 1);
lean_closure_set(v___f_4704_, 0, v___x_4686_);
v___x_4705_ = lean_find_ext_expr(v___f_4704_, v_a_4662_);
lean_dec_ref(v___f_4704_);
if (!lean_is_scalar(v___x_4705_))
{
lean_dec_ref_known(v___x_4705_, 1);
goto v___jp_4687_;
}
else
{
lean_dec(v___x_4686_);
v_a_4664_ = v___x_4683_;
v_b_4665_ = v___x_4679_;
goto _start;
}
}
else
{
uint8_t v___x_4707_; 
v___x_4707_ = l___private_Lean_Expr_0__Lean_Expr_hasAnyVar_visit___at___00Lean_Meta_MatcherApp_inferMatchType_spec__1(v___x_4686_, v_a_4662_);
if (v___x_4707_ == 0)
{
lean_dec(v___x_4686_);
v_a_4664_ = v___x_4683_;
v_b_4665_ = v___x_4679_;
goto _start;
}
else
{
goto v___jp_4687_;
}
}
v___jp_4687_:
{
lean_object* v___x_4688_; lean_object* v___x_4689_; lean_object* v___x_4690_; lean_object* v___x_4691_; lean_object* v___x_4692_; lean_object* v___x_4693_; lean_object* v___x_4694_; lean_object* v___x_4695_; lean_object* v___x_4696_; lean_object* v___x_4697_; lean_object* v___x_4698_; lean_object* v___x_4699_; 
v___x_4688_ = lean_obj_once(&l_WellFounded_opaqueFix_u2083___at___00WellFounded_opaqueFix_u2083___at___00Lean_Meta_MatcherApp_inferMatchType_spec__2_spec__3___redArg___closed__1, &l_WellFounded_opaqueFix_u2083___at___00WellFounded_opaqueFix_u2083___at___00Lean_Meta_MatcherApp_inferMatchType_spec__2_spec__3___redArg___closed__1_once, _init_l_WellFounded_opaqueFix_u2083___at___00WellFounded_opaqueFix_u2083___at___00Lean_Meta_MatcherApp_inferMatchType_spec__2_spec__3___redArg___closed__1);
lean_inc_ref(v_a_4662_);
v___x_4689_ = l_Lean_MessageData_ofExpr(v_a_4662_);
v___x_4690_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_4690_, 0, v___x_4688_);
lean_ctor_set(v___x_4690_, 1, v___x_4689_);
v___x_4691_ = lean_obj_once(&l_WellFounded_opaqueFix_u2083___at___00WellFounded_opaqueFix_u2083___at___00Lean_Meta_MatcherApp_inferMatchType_spec__2_spec__3___redArg___closed__3, &l_WellFounded_opaqueFix_u2083___at___00WellFounded_opaqueFix_u2083___at___00Lean_Meta_MatcherApp_inferMatchType_spec__2_spec__3___redArg___closed__3_once, _init_l_WellFounded_opaqueFix_u2083___at___00WellFounded_opaqueFix_u2083___at___00Lean_Meta_MatcherApp_inferMatchType_spec__2_spec__3___redArg___closed__3);
v___x_4692_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_4692_, 0, v___x_4690_);
lean_ctor_set(v___x_4692_, 1, v___x_4691_);
lean_inc_ref(v_a_4663_);
v___x_4693_ = l_Lean_MessageData_ofExpr(v_a_4663_);
v___x_4694_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_4694_, 0, v___x_4692_);
lean_ctor_set(v___x_4694_, 1, v___x_4693_);
v___x_4695_ = lean_obj_once(&l_WellFounded_opaqueFix_u2083___at___00WellFounded_opaqueFix_u2083___at___00Lean_Meta_MatcherApp_inferMatchType_spec__2_spec__3___redArg___closed__5, &l_WellFounded_opaqueFix_u2083___at___00WellFounded_opaqueFix_u2083___at___00Lean_Meta_MatcherApp_inferMatchType_spec__2_spec__3___redArg___closed__5_once, _init_l_WellFounded_opaqueFix_u2083___at___00WellFounded_opaqueFix_u2083___at___00Lean_Meta_MatcherApp_inferMatchType_spec__2_spec__3___redArg___closed__5);
v___x_4696_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_4696_, 0, v___x_4694_);
lean_ctor_set(v___x_4696_, 1, v___x_4695_);
v___x_4697_ = l_Lean_MessageData_ofExpr(v___x_4686_);
v___x_4698_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_4698_, 0, v___x_4696_);
lean_ctor_set(v___x_4698_, 1, v___x_4697_);
v___x_4699_ = l_Lean_throwError___at___00__private_Lean_Meta_Match_MatcherApp_Transform_0__Lean_Meta_MatcherApp_updateAlts_spec__0___redArg(v___x_4698_, v___y_4666_, v___y_4667_, v___y_4668_, v___y_4669_);
if (lean_ptr_tag(v___x_4699_) == 0)
{
lean_dec_ref_known(v___x_4699_, 1);
v_a_4664_ = v___x_4683_;
v_b_4665_ = v___x_4679_;
goto _start;
}
else
{
lean_dec_ref(v___x_4683_);
lean_dec_ref(v_a_4663_);
lean_dec_ref(v_a_4662_);
return v___x_4699_;
}
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00WellFounded_opaqueFix_u2083___at___00Lean_Meta_MatcherApp_inferMatchType_spec__2_spec__3___redArg___boxed(lean_object* v_a_4711_, lean_object* v_a_4712_, lean_object* v_a_4713_, lean_object* v_b_4714_, lean_object* v___y_4715_, lean_object* v___y_4716_, lean_object* v___y_4717_, lean_object* v___y_4718_, lean_object* v___y_4719_){
_start:
{
lean_object* v_res_4720_; 
v_res_4720_ = l_WellFounded_opaqueFix_u2083___at___00WellFounded_opaqueFix_u2083___at___00Lean_Meta_MatcherApp_inferMatchType_spec__2_spec__3___redArg(v_a_4711_, v_a_4712_, v_a_4713_, v_b_4714_, v___y_4715_, v___y_4716_, v___y_4717_, v___y_4718_);
lean_dec(v___y_4718_);
lean_dec_ref(v___y_4717_);
lean_dec(v___y_4716_);
lean_dec_ref(v___y_4715_);
return v_res_4720_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_MatcherApp_inferMatchType_spec__2___redArg(lean_object* v_a_4721_, lean_object* v_a_4722_, lean_object* v_a_4723_, lean_object* v_b_4724_, lean_object* v___y_4725_, lean_object* v___y_4726_, lean_object* v___y_4727_, lean_object* v___y_4728_){
_start:
{
lean_object* v_array_4730_; lean_object* v_start_4731_; lean_object* v_stop_4732_; lean_object* v___x_4734_; uint8_t v_isShared_4735_; uint8_t v_isSharedCheck_4769_; 
v_array_4730_ = lean_ctor_get(v_a_4723_, 0);
v_start_4731_ = lean_ctor_get(v_a_4723_, 1);
v_stop_4732_ = lean_ctor_get(v_a_4723_, 2);
v_isSharedCheck_4769_ = !lean_is_exclusive(v_a_4723_);
if (v_isSharedCheck_4769_ == 0)
{
v___x_4734_ = v_a_4723_;
v_isShared_4735_ = v_isSharedCheck_4769_;
goto v_resetjp_4733_;
}
else
{
lean_inc(v_stop_4732_);
lean_inc(v_start_4731_);
lean_inc(v_array_4730_);
lean_dec(v_a_4723_);
v___x_4734_ = lean_box(0);
v_isShared_4735_ = v_isSharedCheck_4769_;
goto v_resetjp_4733_;
}
v_resetjp_4733_:
{
uint8_t v___x_4736_; 
v___x_4736_ = lean_nat_dec_lt(v_start_4731_, v_stop_4732_);
if (v___x_4736_ == 0)
{
lean_object* v___x_4737_; 
lean_del_object(v___x_4734_);
lean_dec(v_stop_4732_);
lean_dec(v_start_4731_);
lean_dec_ref(v_array_4730_);
lean_dec_ref(v_a_4722_);
lean_dec_ref(v_a_4721_);
v___x_4737_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4737_, 0, v_b_4724_);
return v___x_4737_;
}
else
{
lean_object* v___x_4738_; lean_object* v___x_4739_; lean_object* v___x_4740_; lean_object* v___x_4742_; 
v___x_4738_ = lean_box(0);
v___x_4739_ = lean_unsigned_to_nat(1u);
v___x_4740_ = lean_nat_add(v_start_4731_, v___x_4739_);
lean_inc_ref(v_array_4730_);
if (v_isShared_4735_ == 0)
{
lean_ctor_set(v___x_4734_, 1, v___x_4740_);
v___x_4742_ = v___x_4734_;
goto v_reusejp_4741_;
}
else
{
lean_object* v_reuseFailAlloc_4768_; 
v_reuseFailAlloc_4768_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_4768_, 0, v_array_4730_);
lean_ctor_set(v_reuseFailAlloc_4768_, 1, v___x_4740_);
lean_ctor_set(v_reuseFailAlloc_4768_, 2, v_stop_4732_);
v___x_4742_ = v_reuseFailAlloc_4768_;
goto v_reusejp_4741_;
}
v_reusejp_4741_:
{
uint8_t v___x_4743_; 
v___x_4743_ = l_Lean_Expr_hasFVar(v_a_4721_);
if (v___x_4743_ == 0)
{
lean_object* v___x_4744_; 
lean_dec(v_start_4731_);
lean_dec_ref(v_array_4730_);
v___x_4744_ = l_WellFounded_opaqueFix_u2083___at___00WellFounded_opaqueFix_u2083___at___00Lean_Meta_MatcherApp_inferMatchType_spec__2_spec__3___redArg(v_a_4721_, v_a_4722_, v___x_4742_, v___x_4738_, v___y_4725_, v___y_4726_, v___y_4727_, v___y_4728_);
return v___x_4744_;
}
else
{
lean_object* v___x_4745_; uint32_t v___x_4760_; uint32_t v___x_4761_; uint8_t v___x_4762_; 
v___x_4745_ = lean_array_fget(v_array_4730_, v_start_4731_);
lean_dec(v_start_4731_);
lean_dec_ref(v_array_4730_);
v___x_4760_ = l_Lean_Expr_approxDepth(v_a_4721_);
v___x_4761_ = 6;
v___x_4762_ = lean_uint32_dec_lt(v___x_4760_, v___x_4761_);
if (v___x_4762_ == 0)
{
lean_object* v___f_4763_; lean_object* v___x_4764_; 
lean_inc(v___x_4745_);
v___f_4763_ = lean_alloc_closure((void*)(l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_MatcherApp_inferMatchType_spec__2___redArg___lam__0___boxed), 2, 1);
lean_closure_set(v___f_4763_, 0, v___x_4745_);
v___x_4764_ = lean_find_ext_expr(v___f_4763_, v_a_4721_);
lean_dec_ref(v___f_4763_);
if (!lean_is_scalar(v___x_4764_))
{
lean_dec_ref_known(v___x_4764_, 1);
goto v___jp_4746_;
}
else
{
lean_object* v___x_4765_; 
lean_dec(v___x_4745_);
v___x_4765_ = l_WellFounded_opaqueFix_u2083___at___00WellFounded_opaqueFix_u2083___at___00Lean_Meta_MatcherApp_inferMatchType_spec__2_spec__3___redArg(v_a_4721_, v_a_4722_, v___x_4742_, v___x_4738_, v___y_4725_, v___y_4726_, v___y_4727_, v___y_4728_);
return v___x_4765_;
}
}
else
{
uint8_t v___x_4766_; 
v___x_4766_ = l___private_Lean_Expr_0__Lean_Expr_hasAnyVar_visit___at___00Lean_Meta_MatcherApp_inferMatchType_spec__1(v___x_4745_, v_a_4721_);
if (v___x_4766_ == 0)
{
lean_object* v___x_4767_; 
lean_dec(v___x_4745_);
v___x_4767_ = l_WellFounded_opaqueFix_u2083___at___00WellFounded_opaqueFix_u2083___at___00Lean_Meta_MatcherApp_inferMatchType_spec__2_spec__3___redArg(v_a_4721_, v_a_4722_, v___x_4742_, v___x_4738_, v___y_4725_, v___y_4726_, v___y_4727_, v___y_4728_);
return v___x_4767_;
}
else
{
goto v___jp_4746_;
}
}
v___jp_4746_:
{
lean_object* v___x_4747_; lean_object* v___x_4748_; lean_object* v___x_4749_; lean_object* v___x_4750_; lean_object* v___x_4751_; lean_object* v___x_4752_; lean_object* v___x_4753_; lean_object* v___x_4754_; lean_object* v___x_4755_; lean_object* v___x_4756_; lean_object* v___x_4757_; lean_object* v___x_4758_; 
v___x_4747_ = lean_obj_once(&l_WellFounded_opaqueFix_u2083___at___00WellFounded_opaqueFix_u2083___at___00Lean_Meta_MatcherApp_inferMatchType_spec__2_spec__3___redArg___closed__1, &l_WellFounded_opaqueFix_u2083___at___00WellFounded_opaqueFix_u2083___at___00Lean_Meta_MatcherApp_inferMatchType_spec__2_spec__3___redArg___closed__1_once, _init_l_WellFounded_opaqueFix_u2083___at___00WellFounded_opaqueFix_u2083___at___00Lean_Meta_MatcherApp_inferMatchType_spec__2_spec__3___redArg___closed__1);
lean_inc_ref(v_a_4721_);
v___x_4748_ = l_Lean_MessageData_ofExpr(v_a_4721_);
v___x_4749_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_4749_, 0, v___x_4747_);
lean_ctor_set(v___x_4749_, 1, v___x_4748_);
v___x_4750_ = lean_obj_once(&l_WellFounded_opaqueFix_u2083___at___00WellFounded_opaqueFix_u2083___at___00Lean_Meta_MatcherApp_inferMatchType_spec__2_spec__3___redArg___closed__3, &l_WellFounded_opaqueFix_u2083___at___00WellFounded_opaqueFix_u2083___at___00Lean_Meta_MatcherApp_inferMatchType_spec__2_spec__3___redArg___closed__3_once, _init_l_WellFounded_opaqueFix_u2083___at___00WellFounded_opaqueFix_u2083___at___00Lean_Meta_MatcherApp_inferMatchType_spec__2_spec__3___redArg___closed__3);
v___x_4751_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_4751_, 0, v___x_4749_);
lean_ctor_set(v___x_4751_, 1, v___x_4750_);
lean_inc_ref(v_a_4722_);
v___x_4752_ = l_Lean_MessageData_ofExpr(v_a_4722_);
v___x_4753_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_4753_, 0, v___x_4751_);
lean_ctor_set(v___x_4753_, 1, v___x_4752_);
v___x_4754_ = lean_obj_once(&l_WellFounded_opaqueFix_u2083___at___00WellFounded_opaqueFix_u2083___at___00Lean_Meta_MatcherApp_inferMatchType_spec__2_spec__3___redArg___closed__5, &l_WellFounded_opaqueFix_u2083___at___00WellFounded_opaqueFix_u2083___at___00Lean_Meta_MatcherApp_inferMatchType_spec__2_spec__3___redArg___closed__5_once, _init_l_WellFounded_opaqueFix_u2083___at___00WellFounded_opaqueFix_u2083___at___00Lean_Meta_MatcherApp_inferMatchType_spec__2_spec__3___redArg___closed__5);
v___x_4755_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_4755_, 0, v___x_4753_);
lean_ctor_set(v___x_4755_, 1, v___x_4754_);
v___x_4756_ = l_Lean_MessageData_ofExpr(v___x_4745_);
v___x_4757_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_4757_, 0, v___x_4755_);
lean_ctor_set(v___x_4757_, 1, v___x_4756_);
v___x_4758_ = l_Lean_throwError___at___00__private_Lean_Meta_Match_MatcherApp_Transform_0__Lean_Meta_MatcherApp_updateAlts_spec__0___redArg(v___x_4757_, v___y_4725_, v___y_4726_, v___y_4727_, v___y_4728_);
if (lean_ptr_tag(v___x_4758_) == 0)
{
lean_object* v___x_4759_; 
lean_dec_ref_known(v___x_4758_, 1);
v___x_4759_ = l_WellFounded_opaqueFix_u2083___at___00WellFounded_opaqueFix_u2083___at___00Lean_Meta_MatcherApp_inferMatchType_spec__2_spec__3___redArg(v_a_4721_, v_a_4722_, v___x_4742_, v___x_4738_, v___y_4725_, v___y_4726_, v___y_4727_, v___y_4728_);
return v___x_4759_;
}
else
{
lean_dec_ref(v___x_4742_);
lean_dec_ref(v_a_4722_);
lean_dec_ref(v_a_4721_);
return v___x_4758_;
}
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_MatcherApp_inferMatchType_spec__2___redArg___boxed(lean_object* v_a_4770_, lean_object* v_a_4771_, lean_object* v_a_4772_, lean_object* v_b_4773_, lean_object* v___y_4774_, lean_object* v___y_4775_, lean_object* v___y_4776_, lean_object* v___y_4777_, lean_object* v___y_4778_){
_start:
{
lean_object* v_res_4779_; 
v_res_4779_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_MatcherApp_inferMatchType_spec__2___redArg(v_a_4770_, v_a_4771_, v_a_4772_, v_b_4773_, v___y_4774_, v___y_4775_, v___y_4776_, v___y_4777_);
lean_dec(v___y_4777_);
lean_dec_ref(v___y_4776_);
lean_dec(v___y_4775_);
lean_dec_ref(v___y_4774_);
return v_res_4779_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_Meta_MatcherApp_inferMatchType_spec__3___redArg___lam__0(lean_object* v_nExtra_4780_, lean_object* v_v_4781_, uint8_t v___x_4782_, uint8_t v___x_4783_, uint8_t v___x_4784_, lean_object* v_xs_4785_, lean_object* v_termAltBody_4786_, lean_object* v___y_4787_, lean_object* v___y_4788_, lean_object* v___y_4789_, lean_object* v___y_4790_){
_start:
{
lean_object* v___x_4792_; lean_object* v___x_4793_; lean_object* v___x_4794_; lean_object* v___x_4795_; lean_object* v___x_4796_; lean_object* v___x_4797_; 
v___x_4792_ = lean_array_get_size(v_xs_4785_);
v___x_4793_ = lean_nat_sub(v___x_4792_, v_nExtra_4780_);
v___x_4794_ = lean_unsigned_to_nat(0u);
lean_inc(v___x_4793_);
lean_inc_ref(v_xs_4785_);
v___x_4795_ = l_Array_toSubarray___redArg(v_xs_4785_, v___x_4794_, v___x_4793_);
v___x_4796_ = l_Array_toSubarray___redArg(v_xs_4785_, v___x_4793_, v___x_4792_);
v___x_4797_ = lean_infer_type(v_termAltBody_4786_, v___y_4787_, v___y_4788_, v___y_4789_, v___y_4790_);
if (lean_ptr_tag(v___x_4797_) == 0)
{
lean_object* v_a_4798_; lean_object* v___x_4799_; lean_object* v___x_4800_; 
v_a_4798_ = lean_ctor_get(v___x_4797_, 0);
lean_inc_n(v_a_4798_, 2);
lean_dec_ref_known(v___x_4797_, 1);
v___x_4799_ = lean_box(0);
v___x_4800_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_MatcherApp_inferMatchType_spec__2___redArg(v_a_4798_, v_v_4781_, v___x_4796_, v___x_4799_, v___y_4787_, v___y_4788_, v___y_4789_, v___y_4790_);
if (lean_ptr_tag(v___x_4800_) == 0)
{
lean_object* v___x_4801_; lean_object* v___x_4802_; 
lean_dec_ref_known(v___x_4800_, 1);
v___x_4801_ = l_Subarray_copy___redArg(v___x_4795_);
v___x_4802_ = l_Lean_Meta_mkLambdaFVars(v___x_4801_, v_a_4798_, v___x_4782_, v___x_4783_, v___x_4782_, v___x_4783_, v___x_4784_, v___y_4787_, v___y_4788_, v___y_4789_, v___y_4790_);
lean_dec_ref(v___x_4801_);
return v___x_4802_;
}
else
{
lean_object* v_a_4803_; lean_object* v___x_4805_; uint8_t v_isShared_4806_; uint8_t v_isSharedCheck_4810_; 
lean_dec(v_a_4798_);
lean_dec_ref(v___x_4795_);
v_a_4803_ = lean_ctor_get(v___x_4800_, 0);
v_isSharedCheck_4810_ = !lean_is_exclusive(v___x_4800_);
if (v_isSharedCheck_4810_ == 0)
{
v___x_4805_ = v___x_4800_;
v_isShared_4806_ = v_isSharedCheck_4810_;
goto v_resetjp_4804_;
}
else
{
lean_inc(v_a_4803_);
lean_dec(v___x_4800_);
v___x_4805_ = lean_box(0);
v_isShared_4806_ = v_isSharedCheck_4810_;
goto v_resetjp_4804_;
}
v_resetjp_4804_:
{
lean_object* v___x_4808_; 
if (v_isShared_4806_ == 0)
{
v___x_4808_ = v___x_4805_;
goto v_reusejp_4807_;
}
else
{
lean_object* v_reuseFailAlloc_4809_; 
v_reuseFailAlloc_4809_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4809_, 0, v_a_4803_);
v___x_4808_ = v_reuseFailAlloc_4809_;
goto v_reusejp_4807_;
}
v_reusejp_4807_:
{
return v___x_4808_;
}
}
}
}
else
{
lean_dec_ref(v___x_4796_);
lean_dec_ref(v___x_4795_);
lean_dec(v_v_4781_);
return v___x_4797_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_Meta_MatcherApp_inferMatchType_spec__3___redArg___lam__0___boxed(lean_object* v_nExtra_4811_, lean_object* v_v_4812_, lean_object* v___x_4813_, lean_object* v___x_4814_, lean_object* v___x_4815_, lean_object* v_xs_4816_, lean_object* v_termAltBody_4817_, lean_object* v___y_4818_, lean_object* v___y_4819_, lean_object* v___y_4820_, lean_object* v___y_4821_, lean_object* v___y_4822_){
_start:
{
uint8_t v___x_31204__boxed_4823_; uint8_t v___x_31205__boxed_4824_; uint8_t v___x_31206__boxed_4825_; lean_object* v_res_4826_; 
v___x_31204__boxed_4823_ = lean_unbox(v___x_4813_);
v___x_31205__boxed_4824_ = lean_unbox(v___x_4814_);
v___x_31206__boxed_4825_ = lean_unbox(v___x_4815_);
v_res_4826_ = l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_Meta_MatcherApp_inferMatchType_spec__3___redArg___lam__0(v_nExtra_4811_, v_v_4812_, v___x_31204__boxed_4823_, v___x_31205__boxed_4824_, v___x_31206__boxed_4825_, v_xs_4816_, v_termAltBody_4817_, v___y_4818_, v___y_4819_, v___y_4820_, v___y_4821_);
lean_dec(v___y_4821_);
lean_dec_ref(v___y_4820_);
lean_dec(v___y_4819_);
lean_dec_ref(v___y_4818_);
lean_dec(v_nExtra_4811_);
return v_res_4826_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_Meta_MatcherApp_inferMatchType_spec__3___redArg(lean_object* v_nExtra_4827_, lean_object* v_matcherApp_4828_, size_t v_sz_4829_, size_t v_i_4830_, lean_object* v_bs_4831_, lean_object* v___y_4832_, lean_object* v___y_4833_, lean_object* v___y_4834_, lean_object* v___y_4835_){
_start:
{
uint8_t v___x_4837_; 
v___x_4837_ = lean_usize_dec_lt(v_i_4830_, v_sz_4829_);
if (v___x_4837_ == 0)
{
lean_object* v___x_4838_; 
lean_dec_ref(v_matcherApp_4828_);
lean_dec(v_nExtra_4827_);
v___x_4838_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4838_, 0, v_bs_4831_);
return v___x_4838_;
}
else
{
uint8_t v___x_4839_; uint8_t v___x_4840_; lean_object* v___x_4841_; lean_object* v_v_4842_; lean_object* v___x_4843_; lean_object* v___x_4844_; lean_object* v___x_4845_; lean_object* v___f_4846_; lean_object* v_bs_x27_4847_; lean_object* v___x_4848_; lean_object* v___x_4849_; lean_object* v___x_4850_; lean_object* v___x_4851_; lean_object* v___x_4852_; 
v___x_4839_ = 0;
v___x_4840_ = 1;
v___x_4841_ = lean_unsigned_to_nat(0u);
v_v_4842_ = lean_array_uget(v_bs_4831_, v_i_4830_);
v___x_4843_ = lean_box(v___x_4839_);
v___x_4844_ = lean_box(v___x_4837_);
v___x_4845_ = lean_box(v___x_4840_);
lean_inc(v_v_4842_);
lean_inc(v_nExtra_4827_);
v___f_4846_ = lean_alloc_closure((void*)(l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_Meta_MatcherApp_inferMatchType_spec__3___redArg___lam__0___boxed), 12, 5);
lean_closure_set(v___f_4846_, 0, v_nExtra_4827_);
lean_closure_set(v___f_4846_, 1, v_v_4842_);
lean_closure_set(v___f_4846_, 2, v___x_4843_);
lean_closure_set(v___f_4846_, 3, v___x_4844_);
lean_closure_set(v___f_4846_, 4, v___x_4845_);
v_bs_x27_4847_ = lean_array_uset(v_bs_4831_, v_i_4830_, v___x_4841_);
v___x_4848_ = lean_usize_to_nat(v_i_4830_);
lean_inc_ref(v_matcherApp_4828_);
v___x_4849_ = l_Lean_Meta_MatcherApp_altNumParams(v_matcherApp_4828_);
v___x_4850_ = lean_array_get(v___x_4841_, v___x_4849_, v___x_4848_);
lean_dec(v___x_4848_);
lean_dec_ref(v___x_4849_);
v___x_4851_ = lean_nat_add(v___x_4850_, v_nExtra_4827_);
lean_dec(v___x_4850_);
v___x_4852_ = l_Lean_Meta_lambdaBoundedTelescope___at___00__private_Lean_Meta_Match_MatcherApp_Transform_0__Lean_Meta_MatcherApp_updateAlts_spec__1___redArg(v_v_4842_, v___x_4851_, v___f_4846_, v___x_4839_, v___y_4832_, v___y_4833_, v___y_4834_, v___y_4835_);
if (lean_ptr_tag(v___x_4852_) == 0)
{
lean_object* v_a_4853_; size_t v___x_4854_; size_t v___x_4855_; lean_object* v___x_4856_; 
v_a_4853_ = lean_ctor_get(v___x_4852_, 0);
lean_inc(v_a_4853_);
lean_dec_ref_known(v___x_4852_, 1);
v___x_4854_ = ((size_t)1ULL);
v___x_4855_ = lean_usize_add(v_i_4830_, v___x_4854_);
v___x_4856_ = lean_array_uset(v_bs_x27_4847_, v_i_4830_, v_a_4853_);
v_i_4830_ = v___x_4855_;
v_bs_4831_ = v___x_4856_;
goto _start;
}
else
{
lean_object* v_a_4858_; lean_object* v___x_4860_; uint8_t v_isShared_4861_; uint8_t v_isSharedCheck_4865_; 
lean_dec_ref(v_bs_x27_4847_);
lean_dec_ref(v_matcherApp_4828_);
lean_dec(v_nExtra_4827_);
v_a_4858_ = lean_ctor_get(v___x_4852_, 0);
v_isSharedCheck_4865_ = !lean_is_exclusive(v___x_4852_);
if (v_isSharedCheck_4865_ == 0)
{
v___x_4860_ = v___x_4852_;
v_isShared_4861_ = v_isSharedCheck_4865_;
goto v_resetjp_4859_;
}
else
{
lean_inc(v_a_4858_);
lean_dec(v___x_4852_);
v___x_4860_ = lean_box(0);
v_isShared_4861_ = v_isSharedCheck_4865_;
goto v_resetjp_4859_;
}
v_resetjp_4859_:
{
lean_object* v___x_4863_; 
if (v_isShared_4861_ == 0)
{
v___x_4863_ = v___x_4860_;
goto v_reusejp_4862_;
}
else
{
lean_object* v_reuseFailAlloc_4864_; 
v_reuseFailAlloc_4864_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4864_, 0, v_a_4858_);
v___x_4863_ = v_reuseFailAlloc_4864_;
goto v_reusejp_4862_;
}
v_reusejp_4862_:
{
return v___x_4863_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_Meta_MatcherApp_inferMatchType_spec__3___redArg___boxed(lean_object* v_nExtra_4866_, lean_object* v_matcherApp_4867_, lean_object* v_sz_4868_, lean_object* v_i_4869_, lean_object* v_bs_4870_, lean_object* v___y_4871_, lean_object* v___y_4872_, lean_object* v___y_4873_, lean_object* v___y_4874_, lean_object* v___y_4875_){
_start:
{
size_t v_sz_boxed_4876_; size_t v_i_boxed_4877_; lean_object* v_res_4878_; 
v_sz_boxed_4876_ = lean_unbox_usize(v_sz_4868_);
lean_dec(v_sz_4868_);
v_i_boxed_4877_ = lean_unbox_usize(v_i_4869_);
lean_dec(v_i_4869_);
v_res_4878_ = l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_Meta_MatcherApp_inferMatchType_spec__3___redArg(v_nExtra_4866_, v_matcherApp_4867_, v_sz_boxed_4876_, v_i_boxed_4877_, v_bs_4870_, v___y_4871_, v___y_4872_, v___y_4873_, v___y_4874_);
lean_dec(v___y_4874_);
lean_dec_ref(v___y_4873_);
lean_dec(v___y_4872_);
lean_dec_ref(v___y_4871_);
return v_res_4878_;
}
}
static lean_object* _init_l_Lean_Meta_MatcherApp_inferMatchType___lam__3___closed__0(void){
_start:
{
lean_object* v___x_4879_; lean_object* v___x_4880_; 
v___x_4879_ = lean_box(0);
v___x_4880_ = l_Lean_Expr_sort___override(v___x_4879_);
return v___x_4880_;
}
}
static lean_object* _init_l_Lean_Meta_MatcherApp_inferMatchType___lam__3___closed__1(void){
_start:
{
lean_object* v___x_4881_; lean_object* v___x_4882_; 
v___x_4881_ = lean_box(0);
v___x_4882_ = l_Lean_Level_succ___override(v___x_4881_);
return v___x_4882_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_MatcherApp_inferMatchType___lam__3(lean_object* v_nExtra_4883_, uint8_t v___x_4884_, uint8_t v___x_4885_, lean_object* v_alts_4886_, lean_object* v_matcherApp_4887_, lean_object* v_toMatcherInfo_4888_, lean_object* v_matcherName_4889_, lean_object* v_params_4890_, lean_object* v_matcherLevels_4891_, lean_object* v_motiveArgs_4892_, lean_object* v_body_4893_, lean_object* v___y_4894_, lean_object* v___y_4895_, lean_object* v___y_4896_, lean_object* v___y_4897_){
_start:
{
lean_object* v___x_4899_; 
lean_inc(v_nExtra_4883_);
v___x_4899_ = l_Lean_Meta_arrowDomainsN(v_nExtra_4883_, v_body_4893_, v___y_4894_, v___y_4895_, v___y_4896_, v___y_4897_);
if (lean_ptr_tag(v___x_4899_) == 0)
{
lean_object* v_a_4900_; lean_object* v___x_4901_; uint8_t v___x_4902_; lean_object* v___x_4903_; 
v_a_4900_ = lean_ctor_get(v___x_4899_, 0);
lean_inc(v_a_4900_);
lean_dec_ref_known(v___x_4899_, 1);
v___x_4901_ = lean_obj_once(&l_Lean_Meta_MatcherApp_inferMatchType___lam__3___closed__0, &l_Lean_Meta_MatcherApp_inferMatchType___lam__3___closed__0_once, _init_l_Lean_Meta_MatcherApp_inferMatchType___lam__3___closed__0);
v___x_4902_ = 1;
v___x_4903_ = l_Lean_Meta_mkLambdaFVars(v_motiveArgs_4892_, v___x_4901_, v___x_4884_, v___x_4885_, v___x_4884_, v___x_4885_, v___x_4902_, v___y_4894_, v___y_4895_, v___y_4896_, v___y_4897_);
if (lean_ptr_tag(v___x_4903_) == 0)
{
lean_object* v_a_4904_; size_t v_sz_4905_; size_t v___x_4906_; lean_object* v___x_4907_; 
v_a_4904_ = lean_ctor_get(v___x_4903_, 0);
lean_inc(v_a_4904_);
lean_dec_ref_known(v___x_4903_, 1);
v_sz_4905_ = lean_array_size(v_alts_4886_);
v___x_4906_ = ((size_t)0ULL);
v___x_4907_ = l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_Meta_MatcherApp_inferMatchType_spec__3___redArg(v_nExtra_4883_, v_matcherApp_4887_, v_sz_4905_, v___x_4906_, v_alts_4886_, v___y_4894_, v___y_4895_, v___y_4896_, v___y_4897_);
if (lean_ptr_tag(v___x_4907_) == 0)
{
lean_object* v_a_4908_; lean_object* v_matcherLevels_4910_; lean_object* v___y_4911_; lean_object* v___y_4912_; lean_object* v_uElimPos_x3f_4917_; 
v_a_4908_ = lean_ctor_get(v___x_4907_, 0);
lean_inc(v_a_4908_);
lean_dec_ref_known(v___x_4907_, 1);
v_uElimPos_x3f_4917_ = lean_ctor_get(v_toMatcherInfo_4888_, 3);
if (!lean_is_scalar(v_uElimPos_x3f_4917_))
{
lean_object* v_val_4918_; lean_object* v___x_4919_; lean_object* v___x_4920_; 
v_val_4918_ = lean_ctor_get(v_uElimPos_x3f_4917_, 0);
v___x_4919_ = lean_obj_once(&l_Lean_Meta_MatcherApp_inferMatchType___lam__3___closed__1, &l_Lean_Meta_MatcherApp_inferMatchType___lam__3___closed__1_once, _init_l_Lean_Meta_MatcherApp_inferMatchType___lam__3___closed__1);
v___x_4920_ = lean_array_set(v_matcherLevels_4891_, v_val_4918_, v___x_4919_);
v_matcherLevels_4910_ = v___x_4920_;
v___y_4911_ = v___y_4896_;
v___y_4912_ = v___y_4897_;
goto v___jp_4909_;
}
else
{
v_matcherLevels_4910_ = v_matcherLevels_4891_;
v___y_4911_ = v___y_4896_;
v___y_4912_ = v___y_4897_;
goto v___jp_4909_;
}
v___jp_4909_:
{
lean_object* v___x_4913_; lean_object* v___x_4914_; lean_object* v___x_4915_; lean_object* v___x_4916_; 
v___x_4913_ = ((lean_object*)(l_Lean_Meta_MatcherApp_refineThrough___lam__0___closed__0));
v___x_4914_ = lean_alloc_ctor(0, 8, 0);
lean_ctor_set(v___x_4914_, 0, v_toMatcherInfo_4888_);
lean_ctor_set(v___x_4914_, 1, v_matcherName_4889_);
lean_ctor_set(v___x_4914_, 2, v_matcherLevels_4910_);
lean_ctor_set(v___x_4914_, 3, v_params_4890_);
lean_ctor_set(v___x_4914_, 4, v_a_4904_);
lean_ctor_set(v___x_4914_, 5, v_motiveArgs_4892_);
lean_ctor_set(v___x_4914_, 6, v_a_4908_);
lean_ctor_set(v___x_4914_, 7, v___x_4913_);
v___x_4915_ = l_Lean_Meta_MatcherApp_toExpr(v___x_4914_);
v___x_4916_ = l_Lean_mkArrowN(v_a_4900_, v___x_4915_, v___y_4911_, v___y_4912_);
lean_dec(v_a_4900_);
return v___x_4916_;
}
}
else
{
lean_object* v_a_4921_; lean_object* v___x_4923_; uint8_t v_isShared_4924_; uint8_t v_isSharedCheck_4928_; 
lean_dec(v_a_4904_);
lean_dec(v_a_4900_);
lean_dec_ref(v_motiveArgs_4892_);
lean_dec_ref(v_matcherLevels_4891_);
lean_dec_ref(v_params_4890_);
lean_dec(v_matcherName_4889_);
lean_dec_ref(v_toMatcherInfo_4888_);
v_a_4921_ = lean_ctor_get(v___x_4907_, 0);
v_isSharedCheck_4928_ = !lean_is_exclusive(v___x_4907_);
if (v_isSharedCheck_4928_ == 0)
{
v___x_4923_ = v___x_4907_;
v_isShared_4924_ = v_isSharedCheck_4928_;
goto v_resetjp_4922_;
}
else
{
lean_inc(v_a_4921_);
lean_dec(v___x_4907_);
v___x_4923_ = lean_box(0);
v_isShared_4924_ = v_isSharedCheck_4928_;
goto v_resetjp_4922_;
}
v_resetjp_4922_:
{
lean_object* v___x_4926_; 
if (v_isShared_4924_ == 0)
{
v___x_4926_ = v___x_4923_;
goto v_reusejp_4925_;
}
else
{
lean_object* v_reuseFailAlloc_4927_; 
v_reuseFailAlloc_4927_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4927_, 0, v_a_4921_);
v___x_4926_ = v_reuseFailAlloc_4927_;
goto v_reusejp_4925_;
}
v_reusejp_4925_:
{
return v___x_4926_;
}
}
}
}
else
{
lean_dec(v_a_4900_);
lean_dec_ref(v_motiveArgs_4892_);
lean_dec_ref(v_matcherLevels_4891_);
lean_dec_ref(v_params_4890_);
lean_dec(v_matcherName_4889_);
lean_dec_ref(v_toMatcherInfo_4888_);
lean_dec_ref(v_matcherApp_4887_);
lean_dec_ref(v_alts_4886_);
lean_dec(v_nExtra_4883_);
return v___x_4903_;
}
}
else
{
lean_object* v_a_4929_; lean_object* v___x_4931_; uint8_t v_isShared_4932_; uint8_t v_isSharedCheck_4936_; 
lean_dec_ref(v_motiveArgs_4892_);
lean_dec_ref(v_matcherLevels_4891_);
lean_dec_ref(v_params_4890_);
lean_dec(v_matcherName_4889_);
lean_dec_ref(v_toMatcherInfo_4888_);
lean_dec_ref(v_matcherApp_4887_);
lean_dec_ref(v_alts_4886_);
lean_dec(v_nExtra_4883_);
v_a_4929_ = lean_ctor_get(v___x_4899_, 0);
v_isSharedCheck_4936_ = !lean_is_exclusive(v___x_4899_);
if (v_isSharedCheck_4936_ == 0)
{
v___x_4931_ = v___x_4899_;
v_isShared_4932_ = v_isSharedCheck_4936_;
goto v_resetjp_4930_;
}
else
{
lean_inc(v_a_4929_);
lean_dec(v___x_4899_);
v___x_4931_ = lean_box(0);
v_isShared_4932_ = v_isSharedCheck_4936_;
goto v_resetjp_4930_;
}
v_resetjp_4930_:
{
lean_object* v___x_4934_; 
if (v_isShared_4932_ == 0)
{
v___x_4934_ = v___x_4931_;
goto v_reusejp_4933_;
}
else
{
lean_object* v_reuseFailAlloc_4935_; 
v_reuseFailAlloc_4935_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4935_, 0, v_a_4929_);
v___x_4934_ = v_reuseFailAlloc_4935_;
goto v_reusejp_4933_;
}
v_reusejp_4933_:
{
return v___x_4934_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_MatcherApp_inferMatchType___lam__3___boxed(lean_object* v_nExtra_4937_, lean_object* v___x_4938_, lean_object* v___x_4939_, lean_object* v_alts_4940_, lean_object* v_matcherApp_4941_, lean_object* v_toMatcherInfo_4942_, lean_object* v_matcherName_4943_, lean_object* v_params_4944_, lean_object* v_matcherLevels_4945_, lean_object* v_motiveArgs_4946_, lean_object* v_body_4947_, lean_object* v___y_4948_, lean_object* v___y_4949_, lean_object* v___y_4950_, lean_object* v___y_4951_, lean_object* v___y_4952_){
_start:
{
uint8_t v___x_31347__boxed_4953_; uint8_t v___x_31348__boxed_4954_; lean_object* v_res_4955_; 
v___x_31347__boxed_4953_ = lean_unbox(v___x_4938_);
v___x_31348__boxed_4954_ = lean_unbox(v___x_4939_);
v_res_4955_ = l_Lean_Meta_MatcherApp_inferMatchType___lam__3(v_nExtra_4937_, v___x_31347__boxed_4953_, v___x_31348__boxed_4954_, v_alts_4940_, v_matcherApp_4941_, v_toMatcherInfo_4942_, v_matcherName_4943_, v_params_4944_, v_matcherLevels_4945_, v_motiveArgs_4946_, v_body_4947_, v___y_4948_, v___y_4949_, v___y_4950_, v___y_4951_);
lean_dec(v___y_4951_);
lean_dec_ref(v___y_4950_);
lean_dec(v___y_4949_);
lean_dec_ref(v___y_4948_);
return v_res_4955_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__7(lean_object* v_onParams_4956_, size_t v_sz_4957_, size_t v_i_4958_, lean_object* v_bs_4959_, lean_object* v___y_4960_, lean_object* v___y_4961_, lean_object* v___y_4962_, lean_object* v___y_4963_){
_start:
{
uint8_t v___x_4965_; 
v___x_4965_ = lean_usize_dec_lt(v_i_4958_, v_sz_4957_);
if (v___x_4965_ == 0)
{
lean_object* v___x_4966_; 
lean_dec_ref(v_onParams_4956_);
v___x_4966_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4966_, 0, v_bs_4959_);
return v___x_4966_;
}
else
{
lean_object* v_v_4967_; lean_object* v___x_4968_; lean_object* v_bs_x27_4969_; lean_object* v___x_4970_; 
v_v_4967_ = lean_array_uget(v_bs_4959_, v_i_4958_);
v___x_4968_ = lean_unsigned_to_nat(0u);
v_bs_x27_4969_ = lean_array_uset(v_bs_4959_, v_i_4958_, v___x_4968_);
lean_inc_ref(v_onParams_4956_);
lean_inc(v___y_4963_);
lean_inc_ref(v___y_4962_);
lean_inc(v___y_4961_);
lean_inc_ref(v___y_4960_);
v___x_4970_ = lean_apply_6(v_onParams_4956_, v_v_4967_, v___y_4960_, v___y_4961_, v___y_4962_, v___y_4963_, lean_box(0));
if (lean_ptr_tag(v___x_4970_) == 0)
{
lean_object* v_a_4971_; size_t v___x_4972_; size_t v___x_4973_; lean_object* v___x_4974_; 
v_a_4971_ = lean_ctor_get(v___x_4970_, 0);
lean_inc(v_a_4971_);
lean_dec_ref_known(v___x_4970_, 1);
v___x_4972_ = ((size_t)1ULL);
v___x_4973_ = lean_usize_add(v_i_4958_, v___x_4972_);
v___x_4974_ = lean_array_uset(v_bs_x27_4969_, v_i_4958_, v_a_4971_);
v_i_4958_ = v___x_4973_;
v_bs_4959_ = v___x_4974_;
goto _start;
}
else
{
lean_object* v_a_4976_; lean_object* v___x_4978_; uint8_t v_isShared_4979_; uint8_t v_isSharedCheck_4983_; 
lean_dec_ref(v_bs_x27_4969_);
lean_dec_ref(v_onParams_4956_);
v_a_4976_ = lean_ctor_get(v___x_4970_, 0);
v_isSharedCheck_4983_ = !lean_is_exclusive(v___x_4970_);
if (v_isSharedCheck_4983_ == 0)
{
v___x_4978_ = v___x_4970_;
v_isShared_4979_ = v_isSharedCheck_4983_;
goto v_resetjp_4977_;
}
else
{
lean_inc(v_a_4976_);
lean_dec(v___x_4970_);
v___x_4978_ = lean_box(0);
v_isShared_4979_ = v_isSharedCheck_4983_;
goto v_resetjp_4977_;
}
v_resetjp_4977_:
{
lean_object* v___x_4981_; 
if (v_isShared_4979_ == 0)
{
v___x_4981_ = v___x_4978_;
goto v_reusejp_4980_;
}
else
{
lean_object* v_reuseFailAlloc_4982_; 
v_reuseFailAlloc_4982_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4982_, 0, v_a_4976_);
v___x_4981_ = v_reuseFailAlloc_4982_;
goto v_reusejp_4980_;
}
v_reusejp_4980_:
{
return v___x_4981_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__7___boxed(lean_object* v_onParams_4984_, lean_object* v_sz_4985_, lean_object* v_i_4986_, lean_object* v_bs_4987_, lean_object* v___y_4988_, lean_object* v___y_4989_, lean_object* v___y_4990_, lean_object* v___y_4991_, lean_object* v___y_4992_){
_start:
{
size_t v_sz_boxed_4993_; size_t v_i_boxed_4994_; lean_object* v_res_4995_; 
v_sz_boxed_4993_ = lean_unbox_usize(v_sz_4985_);
lean_dec(v_sz_4985_);
v_i_boxed_4994_ = lean_unbox_usize(v_i_4986_);
lean_dec(v_i_4986_);
v_res_4995_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__7(v_onParams_4984_, v_sz_boxed_4993_, v_i_boxed_4994_, v_bs_4987_, v___y_4988_, v___y_4989_, v___y_4990_, v___y_4991_);
lean_dec(v___y_4991_);
lean_dec_ref(v___y_4990_);
lean_dec(v___y_4989_);
lean_dec_ref(v___y_4988_);
return v_res_4995_;
}
}
static lean_object* _init_l_panic___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__13___closed__0(void){
_start:
{
lean_object* v___x_4996_; 
v___x_4996_ = l_instMonadEIO___redArg();
return v___x_4996_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__13(lean_object* v_msg_5001_, lean_object* v___y_5002_, lean_object* v___y_5003_, lean_object* v___y_5004_, lean_object* v___y_5005_){
_start:
{
lean_object* v___x_5007_; lean_object* v___x_5008_; lean_object* v_toApplicative_5009_; lean_object* v___x_5011_; uint8_t v_isShared_5012_; uint8_t v_isSharedCheck_5070_; 
v___x_5007_ = lean_obj_once(&l_panic___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__13___closed__0, &l_panic___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__13___closed__0_once, _init_l_panic___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__13___closed__0);
v___x_5008_ = l_StateRefT_x27_instMonad___redArg(v___x_5007_);
v_toApplicative_5009_ = lean_ctor_get(v___x_5008_, 0);
v_isSharedCheck_5070_ = !lean_is_exclusive(v___x_5008_);
if (v_isSharedCheck_5070_ == 0)
{
lean_object* v_unused_5071_; 
v_unused_5071_ = lean_ctor_get(v___x_5008_, 1);
lean_dec(v_unused_5071_);
v___x_5011_ = v___x_5008_;
v_isShared_5012_ = v_isSharedCheck_5070_;
goto v_resetjp_5010_;
}
else
{
lean_inc(v_toApplicative_5009_);
lean_dec(v___x_5008_);
v___x_5011_ = lean_box(0);
v_isShared_5012_ = v_isSharedCheck_5070_;
goto v_resetjp_5010_;
}
v_resetjp_5010_:
{
lean_object* v_toFunctor_5013_; lean_object* v_toSeq_5014_; lean_object* v_toSeqLeft_5015_; lean_object* v_toSeqRight_5016_; lean_object* v___x_5018_; uint8_t v_isShared_5019_; uint8_t v_isSharedCheck_5068_; 
v_toFunctor_5013_ = lean_ctor_get(v_toApplicative_5009_, 0);
v_toSeq_5014_ = lean_ctor_get(v_toApplicative_5009_, 2);
v_toSeqLeft_5015_ = lean_ctor_get(v_toApplicative_5009_, 3);
v_toSeqRight_5016_ = lean_ctor_get(v_toApplicative_5009_, 4);
v_isSharedCheck_5068_ = !lean_is_exclusive(v_toApplicative_5009_);
if (v_isSharedCheck_5068_ == 0)
{
lean_object* v_unused_5069_; 
v_unused_5069_ = lean_ctor_get(v_toApplicative_5009_, 1);
lean_dec(v_unused_5069_);
v___x_5018_ = v_toApplicative_5009_;
v_isShared_5019_ = v_isSharedCheck_5068_;
goto v_resetjp_5017_;
}
else
{
lean_inc(v_toSeqRight_5016_);
lean_inc(v_toSeqLeft_5015_);
lean_inc(v_toSeq_5014_);
lean_inc(v_toFunctor_5013_);
lean_dec(v_toApplicative_5009_);
v___x_5018_ = lean_box(0);
v_isShared_5019_ = v_isSharedCheck_5068_;
goto v_resetjp_5017_;
}
v_resetjp_5017_:
{
lean_object* v___f_5020_; lean_object* v___f_5021_; lean_object* v___f_5022_; lean_object* v___f_5023_; lean_object* v___x_5024_; lean_object* v___f_5025_; lean_object* v___f_5026_; lean_object* v___f_5027_; lean_object* v___x_5029_; 
v___f_5020_ = ((lean_object*)(l_panic___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__13___closed__1));
v___f_5021_ = ((lean_object*)(l_panic___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__13___closed__2));
lean_inc_ref(v_toFunctor_5013_);
v___f_5022_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__0), 6, 1);
lean_closure_set(v___f_5022_, 0, v_toFunctor_5013_);
v___f_5023_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_5023_, 0, v_toFunctor_5013_);
v___x_5024_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5024_, 0, v___f_5022_);
lean_ctor_set(v___x_5024_, 1, v___f_5023_);
v___f_5025_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_5025_, 0, v_toSeqRight_5016_);
v___f_5026_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__3), 6, 1);
lean_closure_set(v___f_5026_, 0, v_toSeqLeft_5015_);
v___f_5027_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__4), 6, 1);
lean_closure_set(v___f_5027_, 0, v_toSeq_5014_);
if (v_isShared_5019_ == 0)
{
lean_ctor_set(v___x_5018_, 4, v___f_5025_);
lean_ctor_set(v___x_5018_, 3, v___f_5026_);
lean_ctor_set(v___x_5018_, 2, v___f_5027_);
lean_ctor_set(v___x_5018_, 1, v___f_5020_);
lean_ctor_set(v___x_5018_, 0, v___x_5024_);
v___x_5029_ = v___x_5018_;
goto v_reusejp_5028_;
}
else
{
lean_object* v_reuseFailAlloc_5067_; 
v_reuseFailAlloc_5067_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_5067_, 0, v___x_5024_);
lean_ctor_set(v_reuseFailAlloc_5067_, 1, v___f_5020_);
lean_ctor_set(v_reuseFailAlloc_5067_, 2, v___f_5027_);
lean_ctor_set(v_reuseFailAlloc_5067_, 3, v___f_5026_);
lean_ctor_set(v_reuseFailAlloc_5067_, 4, v___f_5025_);
v___x_5029_ = v_reuseFailAlloc_5067_;
goto v_reusejp_5028_;
}
v_reusejp_5028_:
{
lean_object* v___x_5031_; 
if (v_isShared_5012_ == 0)
{
lean_ctor_set(v___x_5011_, 1, v___f_5021_);
lean_ctor_set(v___x_5011_, 0, v___x_5029_);
v___x_5031_ = v___x_5011_;
goto v_reusejp_5030_;
}
else
{
lean_object* v_reuseFailAlloc_5066_; 
v_reuseFailAlloc_5066_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5066_, 0, v___x_5029_);
lean_ctor_set(v_reuseFailAlloc_5066_, 1, v___f_5021_);
v___x_5031_ = v_reuseFailAlloc_5066_;
goto v_reusejp_5030_;
}
v_reusejp_5030_:
{
lean_object* v___x_5032_; lean_object* v_toApplicative_5033_; lean_object* v___x_5035_; uint8_t v_isShared_5036_; uint8_t v_isSharedCheck_5064_; 
v___x_5032_ = l_StateRefT_x27_instMonad___redArg(v___x_5031_);
v_toApplicative_5033_ = lean_ctor_get(v___x_5032_, 0);
v_isSharedCheck_5064_ = !lean_is_exclusive(v___x_5032_);
if (v_isSharedCheck_5064_ == 0)
{
lean_object* v_unused_5065_; 
v_unused_5065_ = lean_ctor_get(v___x_5032_, 1);
lean_dec(v_unused_5065_);
v___x_5035_ = v___x_5032_;
v_isShared_5036_ = v_isSharedCheck_5064_;
goto v_resetjp_5034_;
}
else
{
lean_inc(v_toApplicative_5033_);
lean_dec(v___x_5032_);
v___x_5035_ = lean_box(0);
v_isShared_5036_ = v_isSharedCheck_5064_;
goto v_resetjp_5034_;
}
v_resetjp_5034_:
{
lean_object* v_toFunctor_5037_; lean_object* v_toSeq_5038_; lean_object* v_toSeqLeft_5039_; lean_object* v_toSeqRight_5040_; lean_object* v___x_5042_; uint8_t v_isShared_5043_; uint8_t v_isSharedCheck_5062_; 
v_toFunctor_5037_ = lean_ctor_get(v_toApplicative_5033_, 0);
v_toSeq_5038_ = lean_ctor_get(v_toApplicative_5033_, 2);
v_toSeqLeft_5039_ = lean_ctor_get(v_toApplicative_5033_, 3);
v_toSeqRight_5040_ = lean_ctor_get(v_toApplicative_5033_, 4);
v_isSharedCheck_5062_ = !lean_is_exclusive(v_toApplicative_5033_);
if (v_isSharedCheck_5062_ == 0)
{
lean_object* v_unused_5063_; 
v_unused_5063_ = lean_ctor_get(v_toApplicative_5033_, 1);
lean_dec(v_unused_5063_);
v___x_5042_ = v_toApplicative_5033_;
v_isShared_5043_ = v_isSharedCheck_5062_;
goto v_resetjp_5041_;
}
else
{
lean_inc(v_toSeqRight_5040_);
lean_inc(v_toSeqLeft_5039_);
lean_inc(v_toSeq_5038_);
lean_inc(v_toFunctor_5037_);
lean_dec(v_toApplicative_5033_);
v___x_5042_ = lean_box(0);
v_isShared_5043_ = v_isSharedCheck_5062_;
goto v_resetjp_5041_;
}
v_resetjp_5041_:
{
lean_object* v___f_5044_; lean_object* v___f_5045_; lean_object* v___f_5046_; lean_object* v___f_5047_; lean_object* v___x_5048_; lean_object* v___f_5049_; lean_object* v___f_5050_; lean_object* v___f_5051_; lean_object* v___x_5053_; 
v___f_5044_ = ((lean_object*)(l_panic___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__13___closed__3));
v___f_5045_ = ((lean_object*)(l_panic___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__13___closed__4));
lean_inc_ref(v_toFunctor_5037_);
v___f_5046_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__0), 6, 1);
lean_closure_set(v___f_5046_, 0, v_toFunctor_5037_);
v___f_5047_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_5047_, 0, v_toFunctor_5037_);
v___x_5048_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5048_, 0, v___f_5046_);
lean_ctor_set(v___x_5048_, 1, v___f_5047_);
v___f_5049_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_5049_, 0, v_toSeqRight_5040_);
v___f_5050_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__3), 6, 1);
lean_closure_set(v___f_5050_, 0, v_toSeqLeft_5039_);
v___f_5051_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__4), 6, 1);
lean_closure_set(v___f_5051_, 0, v_toSeq_5038_);
if (v_isShared_5043_ == 0)
{
lean_ctor_set(v___x_5042_, 4, v___f_5049_);
lean_ctor_set(v___x_5042_, 3, v___f_5050_);
lean_ctor_set(v___x_5042_, 2, v___f_5051_);
lean_ctor_set(v___x_5042_, 1, v___f_5044_);
lean_ctor_set(v___x_5042_, 0, v___x_5048_);
v___x_5053_ = v___x_5042_;
goto v_reusejp_5052_;
}
else
{
lean_object* v_reuseFailAlloc_5061_; 
v_reuseFailAlloc_5061_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_5061_, 0, v___x_5048_);
lean_ctor_set(v_reuseFailAlloc_5061_, 1, v___f_5044_);
lean_ctor_set(v_reuseFailAlloc_5061_, 2, v___f_5051_);
lean_ctor_set(v_reuseFailAlloc_5061_, 3, v___f_5050_);
lean_ctor_set(v_reuseFailAlloc_5061_, 4, v___f_5049_);
v___x_5053_ = v_reuseFailAlloc_5061_;
goto v_reusejp_5052_;
}
v_reusejp_5052_:
{
lean_object* v___x_5055_; 
if (v_isShared_5036_ == 0)
{
lean_ctor_set(v___x_5035_, 1, v___f_5045_);
lean_ctor_set(v___x_5035_, 0, v___x_5053_);
v___x_5055_ = v___x_5035_;
goto v_reusejp_5054_;
}
else
{
lean_object* v_reuseFailAlloc_5060_; 
v_reuseFailAlloc_5060_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5060_, 0, v___x_5053_);
lean_ctor_set(v_reuseFailAlloc_5060_, 1, v___f_5045_);
v___x_5055_ = v_reuseFailAlloc_5060_;
goto v_reusejp_5054_;
}
v_reusejp_5054_:
{
lean_object* v___x_5056_; lean_object* v___x_5057_; lean_object* v___x_26125__overap_5058_; lean_object* v___x_5059_; 
v___x_5056_ = lean_obj_once(&l_Lean_Meta_MatcherApp_transform___redArg___closed__7, &l_Lean_Meta_MatcherApp_transform___redArg___closed__7_once, _init_l_Lean_Meta_MatcherApp_transform___redArg___closed__7);
v___x_5057_ = l_instInhabitedOfMonad___redArg(v___x_5055_, v___x_5056_);
v___x_26125__overap_5058_ = lean_panic_fn_borrowed(v___x_5057_, v_msg_5001_);
lean_dec(v___x_5057_);
lean_inc(v___y_5005_);
lean_inc_ref(v___y_5004_);
lean_inc(v___y_5003_);
lean_inc_ref(v___y_5002_);
v___x_5059_ = lean_apply_5(v___x_26125__overap_5058_, v___y_5002_, v___y_5003_, v___y_5004_, v___y_5005_, lean_box(0));
return v___x_5059_;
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
LEAN_EXPORT lean_object* l_panic___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__13___boxed(lean_object* v_msg_5072_, lean_object* v___y_5073_, lean_object* v___y_5074_, lean_object* v___y_5075_, lean_object* v___y_5076_, lean_object* v___y_5077_){
_start:
{
lean_object* v_res_5078_; 
v_res_5078_ = l_panic___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__13(v_msg_5072_, v___y_5073_, v___y_5074_, v___y_5075_, v___y_5076_);
lean_dec(v___y_5076_);
lean_dec_ref(v___y_5075_);
lean_dec(v___y_5074_);
lean_dec_ref(v___y_5073_);
return v_res_5078_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__12(lean_object* v_msg_5079_, lean_object* v___y_5080_, lean_object* v___y_5081_, lean_object* v___y_5082_, lean_object* v___y_5083_){
_start:
{
lean_object* v___x_5085_; lean_object* v___x_5086_; lean_object* v_toApplicative_5087_; lean_object* v___x_5089_; uint8_t v_isShared_5090_; uint8_t v_isSharedCheck_5148_; 
v___x_5085_ = lean_obj_once(&l_panic___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__13___closed__0, &l_panic___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__13___closed__0_once, _init_l_panic___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__13___closed__0);
v___x_5086_ = l_StateRefT_x27_instMonad___redArg(v___x_5085_);
v_toApplicative_5087_ = lean_ctor_get(v___x_5086_, 0);
v_isSharedCheck_5148_ = !lean_is_exclusive(v___x_5086_);
if (v_isSharedCheck_5148_ == 0)
{
lean_object* v_unused_5149_; 
v_unused_5149_ = lean_ctor_get(v___x_5086_, 1);
lean_dec(v_unused_5149_);
v___x_5089_ = v___x_5086_;
v_isShared_5090_ = v_isSharedCheck_5148_;
goto v_resetjp_5088_;
}
else
{
lean_inc(v_toApplicative_5087_);
lean_dec(v___x_5086_);
v___x_5089_ = lean_box(0);
v_isShared_5090_ = v_isSharedCheck_5148_;
goto v_resetjp_5088_;
}
v_resetjp_5088_:
{
lean_object* v_toFunctor_5091_; lean_object* v_toSeq_5092_; lean_object* v_toSeqLeft_5093_; lean_object* v_toSeqRight_5094_; lean_object* v___x_5096_; uint8_t v_isShared_5097_; uint8_t v_isSharedCheck_5146_; 
v_toFunctor_5091_ = lean_ctor_get(v_toApplicative_5087_, 0);
v_toSeq_5092_ = lean_ctor_get(v_toApplicative_5087_, 2);
v_toSeqLeft_5093_ = lean_ctor_get(v_toApplicative_5087_, 3);
v_toSeqRight_5094_ = lean_ctor_get(v_toApplicative_5087_, 4);
v_isSharedCheck_5146_ = !lean_is_exclusive(v_toApplicative_5087_);
if (v_isSharedCheck_5146_ == 0)
{
lean_object* v_unused_5147_; 
v_unused_5147_ = lean_ctor_get(v_toApplicative_5087_, 1);
lean_dec(v_unused_5147_);
v___x_5096_ = v_toApplicative_5087_;
v_isShared_5097_ = v_isSharedCheck_5146_;
goto v_resetjp_5095_;
}
else
{
lean_inc(v_toSeqRight_5094_);
lean_inc(v_toSeqLeft_5093_);
lean_inc(v_toSeq_5092_);
lean_inc(v_toFunctor_5091_);
lean_dec(v_toApplicative_5087_);
v___x_5096_ = lean_box(0);
v_isShared_5097_ = v_isSharedCheck_5146_;
goto v_resetjp_5095_;
}
v_resetjp_5095_:
{
lean_object* v___f_5098_; lean_object* v___f_5099_; lean_object* v___f_5100_; lean_object* v___f_5101_; lean_object* v___x_5102_; lean_object* v___f_5103_; lean_object* v___f_5104_; lean_object* v___f_5105_; lean_object* v___x_5107_; 
v___f_5098_ = ((lean_object*)(l_panic___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__13___closed__1));
v___f_5099_ = ((lean_object*)(l_panic___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__13___closed__2));
lean_inc_ref(v_toFunctor_5091_);
v___f_5100_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__0), 6, 1);
lean_closure_set(v___f_5100_, 0, v_toFunctor_5091_);
v___f_5101_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_5101_, 0, v_toFunctor_5091_);
v___x_5102_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5102_, 0, v___f_5100_);
lean_ctor_set(v___x_5102_, 1, v___f_5101_);
v___f_5103_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_5103_, 0, v_toSeqRight_5094_);
v___f_5104_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__3), 6, 1);
lean_closure_set(v___f_5104_, 0, v_toSeqLeft_5093_);
v___f_5105_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__4), 6, 1);
lean_closure_set(v___f_5105_, 0, v_toSeq_5092_);
if (v_isShared_5097_ == 0)
{
lean_ctor_set(v___x_5096_, 4, v___f_5103_);
lean_ctor_set(v___x_5096_, 3, v___f_5104_);
lean_ctor_set(v___x_5096_, 2, v___f_5105_);
lean_ctor_set(v___x_5096_, 1, v___f_5098_);
lean_ctor_set(v___x_5096_, 0, v___x_5102_);
v___x_5107_ = v___x_5096_;
goto v_reusejp_5106_;
}
else
{
lean_object* v_reuseFailAlloc_5145_; 
v_reuseFailAlloc_5145_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_5145_, 0, v___x_5102_);
lean_ctor_set(v_reuseFailAlloc_5145_, 1, v___f_5098_);
lean_ctor_set(v_reuseFailAlloc_5145_, 2, v___f_5105_);
lean_ctor_set(v_reuseFailAlloc_5145_, 3, v___f_5104_);
lean_ctor_set(v_reuseFailAlloc_5145_, 4, v___f_5103_);
v___x_5107_ = v_reuseFailAlloc_5145_;
goto v_reusejp_5106_;
}
v_reusejp_5106_:
{
lean_object* v___x_5109_; 
if (v_isShared_5090_ == 0)
{
lean_ctor_set(v___x_5089_, 1, v___f_5099_);
lean_ctor_set(v___x_5089_, 0, v___x_5107_);
v___x_5109_ = v___x_5089_;
goto v_reusejp_5108_;
}
else
{
lean_object* v_reuseFailAlloc_5144_; 
v_reuseFailAlloc_5144_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5144_, 0, v___x_5107_);
lean_ctor_set(v_reuseFailAlloc_5144_, 1, v___f_5099_);
v___x_5109_ = v_reuseFailAlloc_5144_;
goto v_reusejp_5108_;
}
v_reusejp_5108_:
{
lean_object* v___x_5110_; lean_object* v_toApplicative_5111_; lean_object* v___x_5113_; uint8_t v_isShared_5114_; uint8_t v_isSharedCheck_5142_; 
v___x_5110_ = l_StateRefT_x27_instMonad___redArg(v___x_5109_);
v_toApplicative_5111_ = lean_ctor_get(v___x_5110_, 0);
v_isSharedCheck_5142_ = !lean_is_exclusive(v___x_5110_);
if (v_isSharedCheck_5142_ == 0)
{
lean_object* v_unused_5143_; 
v_unused_5143_ = lean_ctor_get(v___x_5110_, 1);
lean_dec(v_unused_5143_);
v___x_5113_ = v___x_5110_;
v_isShared_5114_ = v_isSharedCheck_5142_;
goto v_resetjp_5112_;
}
else
{
lean_inc(v_toApplicative_5111_);
lean_dec(v___x_5110_);
v___x_5113_ = lean_box(0);
v_isShared_5114_ = v_isSharedCheck_5142_;
goto v_resetjp_5112_;
}
v_resetjp_5112_:
{
lean_object* v_toFunctor_5115_; lean_object* v_toSeq_5116_; lean_object* v_toSeqLeft_5117_; lean_object* v_toSeqRight_5118_; lean_object* v___x_5120_; uint8_t v_isShared_5121_; uint8_t v_isSharedCheck_5140_; 
v_toFunctor_5115_ = lean_ctor_get(v_toApplicative_5111_, 0);
v_toSeq_5116_ = lean_ctor_get(v_toApplicative_5111_, 2);
v_toSeqLeft_5117_ = lean_ctor_get(v_toApplicative_5111_, 3);
v_toSeqRight_5118_ = lean_ctor_get(v_toApplicative_5111_, 4);
v_isSharedCheck_5140_ = !lean_is_exclusive(v_toApplicative_5111_);
if (v_isSharedCheck_5140_ == 0)
{
lean_object* v_unused_5141_; 
v_unused_5141_ = lean_ctor_get(v_toApplicative_5111_, 1);
lean_dec(v_unused_5141_);
v___x_5120_ = v_toApplicative_5111_;
v_isShared_5121_ = v_isSharedCheck_5140_;
goto v_resetjp_5119_;
}
else
{
lean_inc(v_toSeqRight_5118_);
lean_inc(v_toSeqLeft_5117_);
lean_inc(v_toSeq_5116_);
lean_inc(v_toFunctor_5115_);
lean_dec(v_toApplicative_5111_);
v___x_5120_ = lean_box(0);
v_isShared_5121_ = v_isSharedCheck_5140_;
goto v_resetjp_5119_;
}
v_resetjp_5119_:
{
lean_object* v___f_5122_; lean_object* v___f_5123_; lean_object* v___f_5124_; lean_object* v___f_5125_; lean_object* v___x_5126_; lean_object* v___f_5127_; lean_object* v___f_5128_; lean_object* v___f_5129_; lean_object* v___x_5131_; 
v___f_5122_ = ((lean_object*)(l_panic___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__13___closed__3));
v___f_5123_ = ((lean_object*)(l_panic___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__13___closed__4));
lean_inc_ref(v_toFunctor_5115_);
v___f_5124_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__0), 6, 1);
lean_closure_set(v___f_5124_, 0, v_toFunctor_5115_);
v___f_5125_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_5125_, 0, v_toFunctor_5115_);
v___x_5126_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5126_, 0, v___f_5124_);
lean_ctor_set(v___x_5126_, 1, v___f_5125_);
v___f_5127_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_5127_, 0, v_toSeqRight_5118_);
v___f_5128_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__3), 6, 1);
lean_closure_set(v___f_5128_, 0, v_toSeqLeft_5117_);
v___f_5129_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__4), 6, 1);
lean_closure_set(v___f_5129_, 0, v_toSeq_5116_);
if (v_isShared_5121_ == 0)
{
lean_ctor_set(v___x_5120_, 4, v___f_5127_);
lean_ctor_set(v___x_5120_, 3, v___f_5128_);
lean_ctor_set(v___x_5120_, 2, v___f_5129_);
lean_ctor_set(v___x_5120_, 1, v___f_5122_);
lean_ctor_set(v___x_5120_, 0, v___x_5126_);
v___x_5131_ = v___x_5120_;
goto v_reusejp_5130_;
}
else
{
lean_object* v_reuseFailAlloc_5139_; 
v_reuseFailAlloc_5139_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_5139_, 0, v___x_5126_);
lean_ctor_set(v_reuseFailAlloc_5139_, 1, v___f_5122_);
lean_ctor_set(v_reuseFailAlloc_5139_, 2, v___f_5129_);
lean_ctor_set(v_reuseFailAlloc_5139_, 3, v___f_5128_);
lean_ctor_set(v_reuseFailAlloc_5139_, 4, v___f_5127_);
v___x_5131_ = v_reuseFailAlloc_5139_;
goto v_reusejp_5130_;
}
v_reusejp_5130_:
{
lean_object* v___x_5133_; 
if (v_isShared_5114_ == 0)
{
lean_ctor_set(v___x_5113_, 1, v___f_5123_);
lean_ctor_set(v___x_5113_, 0, v___x_5131_);
v___x_5133_ = v___x_5113_;
goto v_reusejp_5132_;
}
else
{
lean_object* v_reuseFailAlloc_5138_; 
v_reuseFailAlloc_5138_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5138_, 0, v___x_5131_);
lean_ctor_set(v_reuseFailAlloc_5138_, 1, v___f_5123_);
v___x_5133_ = v_reuseFailAlloc_5138_;
goto v_reusejp_5132_;
}
v_reusejp_5132_:
{
lean_object* v___x_5134_; lean_object* v___x_5135_; lean_object* v___x_26105__overap_5136_; lean_object* v___x_5137_; 
v___x_5134_ = l_Lean_instInhabitedExpr;
v___x_5135_ = l_instInhabitedOfMonad___redArg(v___x_5133_, v___x_5134_);
v___x_26105__overap_5136_ = lean_panic_fn_borrowed(v___x_5135_, v_msg_5079_);
lean_dec(v___x_5135_);
lean_inc(v___y_5083_);
lean_inc_ref(v___y_5082_);
lean_inc(v___y_5081_);
lean_inc_ref(v___y_5080_);
v___x_5137_ = lean_apply_5(v___x_26105__overap_5136_, v___y_5080_, v___y_5081_, v___y_5082_, v___y_5083_, lean_box(0));
return v___x_5137_;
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
LEAN_EXPORT lean_object* l_panic___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__12___boxed(lean_object* v_msg_5150_, lean_object* v___y_5151_, lean_object* v___y_5152_, lean_object* v___y_5153_, lean_object* v___y_5154_, lean_object* v___y_5155_){
_start:
{
lean_object* v_res_5156_; 
v_res_5156_ = l_panic___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__12(v_msg_5150_, v___y_5151_, v___y_5152_, v___y_5153_, v___y_5154_);
lean_dec(v___y_5154_);
lean_dec_ref(v___y_5153_);
lean_dec(v___y_5152_);
lean_dec_ref(v___y_5151_);
return v_res_5156_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__15___redArg___lam__5(lean_object* v_args_5157_, lean_object* v_ys_5158_, lean_object* v_ys2_5159_, lean_object* v_ys3_5160_, lean_object* v_onAlt_5161_, lean_object* v_a_5162_, uint8_t v___x_5163_, uint8_t v_useSplitter_5164_, lean_object* v___x_5165_, lean_object* v_ys4_5166_, lean_object* v_altType_5167_, lean_object* v___y_5168_, lean_object* v___y_5169_, lean_object* v___y_5170_, lean_object* v___y_5171_){
_start:
{
lean_object* v_a_5174_; lean_object* v___x_5183_; lean_object* v___x_5184_; 
lean_inc_ref(v_args_5157_);
v___x_5183_ = l_Array_append___redArg(v_args_5157_, v_ys3_5160_);
v___x_5184_ = l_Lean_Meta_instantiateLambda(v___x_5165_, v___x_5183_, v___y_5168_, v___y_5169_, v___y_5170_, v___y_5171_);
lean_dec_ref(v___x_5183_);
if (lean_ptr_tag(v___x_5184_) == 0)
{
lean_object* v_a_5185_; 
v_a_5185_ = lean_ctor_get(v___x_5184_, 0);
lean_inc(v_a_5185_);
lean_dec_ref_known(v___x_5184_, 1);
v_a_5174_ = v_a_5185_;
goto v___jp_5173_;
}
else
{
lean_object* v_a_5186_; uint8_t v___x_5187_; 
v_a_5186_ = lean_ctor_get(v___x_5184_, 0);
v___x_5187_ = l_Lean_Exception_isInterrupt(v_a_5186_);
if (v___x_5187_ == 0)
{
uint8_t v___x_5188_; 
lean_inc(v_a_5186_);
v___x_5188_ = l_Lean_Exception_isRuntime(v_a_5186_);
if (v___x_5188_ == 0)
{
lean_object* v___x_5189_; lean_object* v___x_5190_; 
lean_dec_ref_known(v___x_5184_, 1);
v___x_5189_ = lean_obj_once(&l___private_Lean_Meta_Match_MatcherApp_Transform_0__Lean_Meta_MatcherApp_updateAlts___lam__1___closed__3, &l___private_Lean_Meta_Match_MatcherApp_Transform_0__Lean_Meta_MatcherApp_updateAlts___lam__1___closed__3_once, _init_l___private_Lean_Meta_Match_MatcherApp_Transform_0__Lean_Meta_MatcherApp_updateAlts___lam__1___closed__3);
v___x_5190_ = l_Lean_throwError___at___00__private_Lean_Meta_Match_MatcherApp_Transform_0__Lean_Meta_MatcherApp_updateAlts_spec__0___redArg(v___x_5189_, v___y_5168_, v___y_5169_, v___y_5170_, v___y_5171_);
if (lean_ptr_tag(v___x_5190_) == 0)
{
lean_object* v_a_5191_; 
v_a_5191_ = lean_ctor_get(v___x_5190_, 0);
lean_inc(v_a_5191_);
lean_dec_ref_known(v___x_5190_, 1);
v_a_5174_ = v_a_5191_;
goto v___jp_5173_;
}
else
{
lean_dec_ref(v_altType_5167_);
lean_dec_ref(v_ys4_5166_);
lean_dec(v_a_5162_);
lean_dec_ref(v_onAlt_5161_);
lean_dec_ref(v_ys3_5160_);
lean_dec_ref(v_ys2_5159_);
lean_dec_ref(v_ys_5158_);
lean_dec_ref(v_args_5157_);
return v___x_5190_;
}
}
else
{
lean_dec_ref(v_altType_5167_);
lean_dec_ref(v_ys4_5166_);
lean_dec(v_a_5162_);
lean_dec_ref(v_onAlt_5161_);
lean_dec_ref(v_ys3_5160_);
lean_dec_ref(v_ys2_5159_);
lean_dec_ref(v_ys_5158_);
lean_dec_ref(v_args_5157_);
return v___x_5184_;
}
}
else
{
lean_dec_ref(v_altType_5167_);
lean_dec_ref(v_ys4_5166_);
lean_dec(v_a_5162_);
lean_dec_ref(v_onAlt_5161_);
lean_dec_ref(v_ys3_5160_);
lean_dec_ref(v_ys2_5159_);
lean_dec_ref(v_ys_5158_);
lean_dec_ref(v_args_5157_);
return v___x_5184_;
}
}
v___jp_5173_:
{
lean_object* v___x_5175_; lean_object* v___x_5176_; 
lean_inc_ref(v_ys4_5166_);
lean_inc_ref(v_ys3_5160_);
lean_inc_ref(v_ys2_5159_);
lean_inc_ref(v_ys_5158_);
v___x_5175_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_5175_, 0, v_args_5157_);
lean_ctor_set(v___x_5175_, 1, v_ys_5158_);
lean_ctor_set(v___x_5175_, 2, v_ys2_5159_);
lean_ctor_set(v___x_5175_, 3, v_ys3_5160_);
lean_ctor_set(v___x_5175_, 4, v_ys4_5166_);
lean_inc(v___y_5171_);
lean_inc_ref(v___y_5170_);
lean_inc(v___y_5169_);
lean_inc_ref(v___y_5168_);
v___x_5176_ = lean_apply_9(v_onAlt_5161_, v_a_5162_, v_altType_5167_, v___x_5175_, v_a_5174_, v___y_5168_, v___y_5169_, v___y_5170_, v___y_5171_, lean_box(0));
if (lean_ptr_tag(v___x_5176_) == 0)
{
lean_object* v_a_5177_; lean_object* v___x_5178_; lean_object* v___x_5179_; lean_object* v___x_5180_; uint8_t v___x_5181_; lean_object* v___x_5182_; 
v_a_5177_ = lean_ctor_get(v___x_5176_, 0);
lean_inc(v_a_5177_);
lean_dec_ref_known(v___x_5176_, 1);
v___x_5178_ = l_Array_append___redArg(v_ys_5158_, v_ys2_5159_);
lean_dec_ref(v_ys2_5159_);
v___x_5179_ = l_Array_append___redArg(v___x_5178_, v_ys3_5160_);
lean_dec_ref(v_ys3_5160_);
v___x_5180_ = l_Array_append___redArg(v___x_5179_, v_ys4_5166_);
lean_dec_ref(v_ys4_5166_);
v___x_5181_ = 1;
v___x_5182_ = l_Lean_Meta_mkLambdaFVars(v___x_5180_, v_a_5177_, v___x_5163_, v_useSplitter_5164_, v___x_5163_, v_useSplitter_5164_, v___x_5181_, v___y_5168_, v___y_5169_, v___y_5170_, v___y_5171_);
lean_dec_ref(v___x_5180_);
return v___x_5182_;
}
else
{
lean_dec_ref(v_ys4_5166_);
lean_dec_ref(v_ys3_5160_);
lean_dec_ref(v_ys2_5159_);
lean_dec_ref(v_ys_5158_);
return v___x_5176_;
}
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__15___redArg___lam__5___boxed(lean_object* v_args_5192_, lean_object* v_ys_5193_, lean_object* v_ys2_5194_, lean_object* v_ys3_5195_, lean_object* v_onAlt_5196_, lean_object* v_a_5197_, lean_object* v___x_5198_, lean_object* v_useSplitter_5199_, lean_object* v___x_5200_, lean_object* v_ys4_5201_, lean_object* v_altType_5202_, lean_object* v___y_5203_, lean_object* v___y_5204_, lean_object* v___y_5205_, lean_object* v___y_5206_, lean_object* v___y_5207_){
_start:
{
uint8_t v___x_31780__boxed_5208_; uint8_t v_useSplitter_boxed_5209_; lean_object* v_res_5210_; 
v___x_31780__boxed_5208_ = lean_unbox(v___x_5198_);
v_useSplitter_boxed_5209_ = lean_unbox(v_useSplitter_5199_);
v_res_5210_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__15___redArg___lam__5(v_args_5192_, v_ys_5193_, v_ys2_5194_, v_ys3_5195_, v_onAlt_5196_, v_a_5197_, v___x_31780__boxed_5208_, v_useSplitter_boxed_5209_, v___x_5200_, v_ys4_5201_, v_altType_5202_, v___y_5203_, v___y_5204_, v___y_5205_, v___y_5206_);
lean_dec(v___y_5206_);
lean_dec_ref(v___y_5205_);
lean_dec(v___y_5204_);
lean_dec_ref(v___y_5203_);
return v_res_5210_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__15___redArg___lam__1(lean_object* v_args_5211_, lean_object* v_ys_5212_, lean_object* v_ys2_5213_, lean_object* v_onAlt_5214_, lean_object* v_a_5215_, uint8_t v___x_5216_, uint8_t v_useSplitter_5217_, lean_object* v___x_5218_, lean_object* v_extraEqualities_5219_, lean_object* v_ys3_5220_, lean_object* v_altType_5221_, lean_object* v___y_5222_, lean_object* v___y_5223_, lean_object* v___y_5224_, lean_object* v___y_5225_){
_start:
{
lean_object* v___x_5227_; lean_object* v___x_5228_; lean_object* v___f_5229_; lean_object* v___x_5230_; lean_object* v___x_5231_; 
v___x_5227_ = lean_box(v___x_5216_);
v___x_5228_ = lean_box(v_useSplitter_5217_);
v___f_5229_ = lean_alloc_closure((void*)(l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__15___redArg___lam__5___boxed), 16, 9);
lean_closure_set(v___f_5229_, 0, v_args_5211_);
lean_closure_set(v___f_5229_, 1, v_ys_5212_);
lean_closure_set(v___f_5229_, 2, v_ys2_5213_);
lean_closure_set(v___f_5229_, 3, v_ys3_5220_);
lean_closure_set(v___f_5229_, 4, v_onAlt_5214_);
lean_closure_set(v___f_5229_, 5, v_a_5215_);
lean_closure_set(v___f_5229_, 6, v___x_5227_);
lean_closure_set(v___f_5229_, 7, v___x_5228_);
lean_closure_set(v___f_5229_, 8, v___x_5218_);
v___x_5230_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_5230_, 0, v_extraEqualities_5219_);
v___x_5231_ = l_Lean_Meta_forallBoundedTelescope___at___00Lean_Meta_MatcherApp_refineThrough_spec__1___redArg(v_altType_5221_, v___x_5230_, v___f_5229_, v___x_5216_, v___x_5216_, v___y_5222_, v___y_5223_, v___y_5224_, v___y_5225_);
return v___x_5231_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__15___redArg___lam__1___boxed(lean_object* v_args_5232_, lean_object* v_ys_5233_, lean_object* v_ys2_5234_, lean_object* v_onAlt_5235_, lean_object* v_a_5236_, lean_object* v___x_5237_, lean_object* v_useSplitter_5238_, lean_object* v___x_5239_, lean_object* v_extraEqualities_5240_, lean_object* v_ys3_5241_, lean_object* v_altType_5242_, lean_object* v___y_5243_, lean_object* v___y_5244_, lean_object* v___y_5245_, lean_object* v___y_5246_, lean_object* v___y_5247_){
_start:
{
uint8_t v___x_31842__boxed_5248_; uint8_t v_useSplitter_boxed_5249_; lean_object* v_res_5250_; 
v___x_31842__boxed_5248_ = lean_unbox(v___x_5237_);
v_useSplitter_boxed_5249_ = lean_unbox(v_useSplitter_5238_);
v_res_5250_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__15___redArg___lam__1(v_args_5232_, v_ys_5233_, v_ys2_5234_, v_onAlt_5235_, v_a_5236_, v___x_31842__boxed_5248_, v_useSplitter_boxed_5249_, v___x_5239_, v_extraEqualities_5240_, v_ys3_5241_, v_altType_5242_, v___y_5243_, v___y_5244_, v___y_5245_, v___y_5246_);
lean_dec(v___y_5246_);
lean_dec_ref(v___y_5245_);
lean_dec(v___y_5244_);
lean_dec_ref(v___y_5243_);
return v_res_5250_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__15___redArg___lam__2(lean_object* v_args_5251_, lean_object* v_ys_5252_, lean_object* v_onAlt_5253_, lean_object* v_a_5254_, uint8_t v___x_5255_, uint8_t v_useSplitter_5256_, lean_object* v___x_5257_, lean_object* v_extraEqualities_5258_, lean_object* v_numDiscrEqs_5259_, lean_object* v_ys2_5260_, lean_object* v_altType_5261_, lean_object* v___y_5262_, lean_object* v___y_5263_, lean_object* v___y_5264_, lean_object* v___y_5265_){
_start:
{
lean_object* v___x_5267_; lean_object* v___x_5268_; lean_object* v___f_5269_; lean_object* v___x_5270_; lean_object* v___x_5271_; 
v___x_5267_ = lean_box(v___x_5255_);
v___x_5268_ = lean_box(v_useSplitter_5256_);
v___f_5269_ = lean_alloc_closure((void*)(l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__15___redArg___lam__1___boxed), 16, 9);
lean_closure_set(v___f_5269_, 0, v_args_5251_);
lean_closure_set(v___f_5269_, 1, v_ys_5252_);
lean_closure_set(v___f_5269_, 2, v_ys2_5260_);
lean_closure_set(v___f_5269_, 3, v_onAlt_5253_);
lean_closure_set(v___f_5269_, 4, v_a_5254_);
lean_closure_set(v___f_5269_, 5, v___x_5267_);
lean_closure_set(v___f_5269_, 6, v___x_5268_);
lean_closure_set(v___f_5269_, 7, v___x_5257_);
lean_closure_set(v___f_5269_, 8, v_extraEqualities_5258_);
v___x_5270_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_5270_, 0, v_numDiscrEqs_5259_);
v___x_5271_ = l_Lean_Meta_forallBoundedTelescope___at___00Lean_Meta_MatcherApp_refineThrough_spec__1___redArg(v_altType_5261_, v___x_5270_, v___f_5269_, v___x_5255_, v___x_5255_, v___y_5262_, v___y_5263_, v___y_5264_, v___y_5265_);
return v___x_5271_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__15___redArg___lam__2___boxed(lean_object* v_args_5272_, lean_object* v_ys_5273_, lean_object* v_onAlt_5274_, lean_object* v_a_5275_, lean_object* v___x_5276_, lean_object* v_useSplitter_5277_, lean_object* v___x_5278_, lean_object* v_extraEqualities_5279_, lean_object* v_numDiscrEqs_5280_, lean_object* v_ys2_5281_, lean_object* v_altType_5282_, lean_object* v___y_5283_, lean_object* v___y_5284_, lean_object* v___y_5285_, lean_object* v___y_5286_, lean_object* v___y_5287_){
_start:
{
uint8_t v___x_31873__boxed_5288_; uint8_t v_useSplitter_boxed_5289_; lean_object* v_res_5290_; 
v___x_31873__boxed_5288_ = lean_unbox(v___x_5276_);
v_useSplitter_boxed_5289_ = lean_unbox(v_useSplitter_5277_);
v_res_5290_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__15___redArg___lam__2(v_args_5272_, v_ys_5273_, v_onAlt_5274_, v_a_5275_, v___x_31873__boxed_5288_, v_useSplitter_boxed_5289_, v___x_5278_, v_extraEqualities_5279_, v_numDiscrEqs_5280_, v_ys2_5281_, v_altType_5282_, v___y_5283_, v___y_5284_, v___y_5285_, v___y_5286_);
lean_dec(v___y_5286_);
lean_dec_ref(v___y_5285_);
lean_dec(v___y_5284_);
lean_dec_ref(v___y_5283_);
return v_res_5290_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__15___redArg___lam__3(lean_object* v___x_5291_, lean_object* v_onAlt_5292_, lean_object* v_a_5293_, uint8_t v___x_5294_, uint8_t v_useSplitter_5295_, lean_object* v___x_5296_, lean_object* v_extraEqualities_5297_, lean_object* v_numDiscrEqs_5298_, lean_object* v___x_5299_, lean_object* v___x_5300_, lean_object* v_ys_5301_, lean_object* v_args_5302_, lean_object* v___y_5303_, lean_object* v___y_5304_, lean_object* v___y_5305_, lean_object* v___y_5306_){
_start:
{
lean_object* v_numFields_5308_; lean_object* v_numOverlaps_5309_; uint8_t v_hasUnitThunk_5310_; lean_object* v___x_5311_; uint8_t v___x_5312_; 
v_numFields_5308_ = lean_ctor_get(v___x_5291_, 0);
v_numOverlaps_5309_ = lean_ctor_get(v___x_5291_, 1);
v_hasUnitThunk_5310_ = lean_ctor_get_uint8(v___x_5291_, sizeof(void*)*2);
v___x_5311_ = lean_array_get_size(v_ys_5301_);
v___x_5312_ = lean_nat_dec_eq(v___x_5311_, v_numFields_5308_);
if (v___x_5312_ == 0)
{
lean_object* v___x_5313_; lean_object* v___x_5314_; 
lean_dec_ref(v_args_5302_);
lean_dec_ref(v_ys_5301_);
lean_dec_ref(v___x_5299_);
lean_dec(v_numDiscrEqs_5298_);
lean_dec(v_extraEqualities_5297_);
lean_dec_ref(v___x_5296_);
lean_dec(v_a_5293_);
lean_dec_ref(v_onAlt_5292_);
v___x_5313_ = lean_obj_once(&l_Lean_Meta_MatcherApp_transform___redArg___lam__43___closed__3, &l_Lean_Meta_MatcherApp_transform___redArg___lam__43___closed__3_once, _init_l_Lean_Meta_MatcherApp_transform___redArg___lam__43___closed__3);
v___x_5314_ = l_panic___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__12(v___x_5313_, v___y_5303_, v___y_5304_, v___y_5305_, v___y_5306_);
return v___x_5314_;
}
else
{
lean_object* v___x_5315_; lean_object* v___x_5316_; lean_object* v___f_5317_; lean_object* v_altType_5319_; lean_object* v___y_5320_; lean_object* v___y_5321_; lean_object* v___y_5322_; lean_object* v___y_5323_; lean_object* v___x_5333_; 
v___x_5315_ = lean_box(v___x_5294_);
v___x_5316_ = lean_box(v_useSplitter_5295_);
lean_inc_ref(v_ys_5301_);
v___f_5317_ = lean_alloc_closure((void*)(l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__15___redArg___lam__2___boxed), 16, 9);
lean_closure_set(v___f_5317_, 0, v_args_5302_);
lean_closure_set(v___f_5317_, 1, v_ys_5301_);
lean_closure_set(v___f_5317_, 2, v_onAlt_5292_);
lean_closure_set(v___f_5317_, 3, v_a_5293_);
lean_closure_set(v___f_5317_, 4, v___x_5315_);
lean_closure_set(v___f_5317_, 5, v___x_5316_);
lean_closure_set(v___f_5317_, 6, v___x_5296_);
lean_closure_set(v___f_5317_, 7, v_extraEqualities_5297_);
lean_closure_set(v___f_5317_, 8, v_numDiscrEqs_5298_);
v___x_5333_ = l_Lean_Meta_instantiateForall(v___x_5299_, v_ys_5301_, v___y_5303_, v___y_5304_, v___y_5305_, v___y_5306_);
lean_dec_ref(v_ys_5301_);
if (lean_ptr_tag(v___x_5333_) == 0)
{
if (v_hasUnitThunk_5310_ == 0)
{
lean_object* v_a_5334_; 
v_a_5334_ = lean_ctor_get(v___x_5333_, 0);
lean_inc(v_a_5334_);
lean_dec_ref_known(v___x_5333_, 1);
v_altType_5319_ = v_a_5334_;
v___y_5320_ = v___y_5303_;
v___y_5321_ = v___y_5304_;
v___y_5322_ = v___y_5305_;
v___y_5323_ = v___y_5306_;
goto v___jp_5318_;
}
else
{
lean_object* v_a_5335_; lean_object* v___x_5336_; lean_object* v___x_5337_; lean_object* v___x_5338_; lean_object* v___x_5339_; 
v_a_5335_ = lean_ctor_get(v___x_5333_, 0);
lean_inc(v_a_5335_);
lean_dec_ref_known(v___x_5333_, 1);
v___x_5336_ = lean_obj_once(&l_Lean_Meta_MatcherApp_transform___redArg___lam__44___closed__2, &l_Lean_Meta_MatcherApp_transform___redArg___lam__44___closed__2_once, _init_l_Lean_Meta_MatcherApp_transform___redArg___lam__44___closed__2);
v___x_5337_ = lean_mk_empty_array_with_capacity(v___x_5300_);
v___x_5338_ = lean_array_push(v___x_5337_, v___x_5336_);
v___x_5339_ = l_Lean_Meta_instantiateForall(v_a_5335_, v___x_5338_, v___y_5303_, v___y_5304_, v___y_5305_, v___y_5306_);
lean_dec_ref(v___x_5338_);
if (lean_ptr_tag(v___x_5339_) == 0)
{
lean_object* v_a_5340_; 
v_a_5340_ = lean_ctor_get(v___x_5339_, 0);
lean_inc(v_a_5340_);
lean_dec_ref_known(v___x_5339_, 1);
v_altType_5319_ = v_a_5340_;
v___y_5320_ = v___y_5303_;
v___y_5321_ = v___y_5304_;
v___y_5322_ = v___y_5305_;
v___y_5323_ = v___y_5306_;
goto v___jp_5318_;
}
else
{
lean_dec_ref(v___f_5317_);
return v___x_5339_;
}
}
}
else
{
lean_dec_ref(v___f_5317_);
return v___x_5333_;
}
v___jp_5318_:
{
lean_object* v___x_5324_; lean_object* v___x_5325_; 
lean_inc(v_numOverlaps_5309_);
v___x_5324_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_5324_, 0, v_numOverlaps_5309_);
v___x_5325_ = l_Lean_Meta_forallBoundedTelescope___at___00Lean_Meta_MatcherApp_refineThrough_spec__1___redArg(v_altType_5319_, v___x_5324_, v___f_5317_, v___x_5294_, v___x_5294_, v___y_5320_, v___y_5321_, v___y_5322_, v___y_5323_);
if (lean_ptr_tag(v___x_5325_) == 0)
{
if (v_hasUnitThunk_5310_ == 0)
{
return v___x_5325_;
}
else
{
lean_object* v_a_5326_; lean_object* v___x_5327_; lean_object* v___x_5328_; lean_object* v___x_5329_; lean_object* v___x_5330_; lean_object* v___x_5331_; lean_object* v___x_5332_; 
v_a_5326_ = lean_ctor_get(v___x_5325_, 0);
lean_inc(v_a_5326_);
lean_dec_ref_known(v___x_5325_, 1);
v___x_5327_ = ((lean_object*)(l_Lean_Meta_MatcherApp_transform___redArg___lam__34___closed__2));
v___x_5328_ = lean_unsigned_to_nat(2u);
v___x_5329_ = lean_mk_empty_array_with_capacity(v___x_5328_);
lean_dec_ref(v___x_5329_);
v___x_5330_ = lean_obj_once(&l_Lean_Meta_MatcherApp_transform___redArg___lam__34___closed__6, &l_Lean_Meta_MatcherApp_transform___redArg___lam__34___closed__6_once, _init_l_Lean_Meta_MatcherApp_transform___redArg___lam__34___closed__6);
v___x_5331_ = lean_array_push(v___x_5330_, v_a_5326_);
v___x_5332_ = l_Lean_Meta_mkAppM(v___x_5327_, v___x_5331_, v___y_5320_, v___y_5321_, v___y_5322_, v___y_5323_);
return v___x_5332_;
}
}
else
{
return v___x_5325_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__15___redArg___lam__3___boxed(lean_object** _args){
lean_object* v___x_5341_ = _args[0];
lean_object* v_onAlt_5342_ = _args[1];
lean_object* v_a_5343_ = _args[2];
lean_object* v___x_5344_ = _args[3];
lean_object* v_useSplitter_5345_ = _args[4];
lean_object* v___x_5346_ = _args[5];
lean_object* v_extraEqualities_5347_ = _args[6];
lean_object* v_numDiscrEqs_5348_ = _args[7];
lean_object* v___x_5349_ = _args[8];
lean_object* v___x_5350_ = _args[9];
lean_object* v_ys_5351_ = _args[10];
lean_object* v_args_5352_ = _args[11];
lean_object* v___y_5353_ = _args[12];
lean_object* v___y_5354_ = _args[13];
lean_object* v___y_5355_ = _args[14];
lean_object* v___y_5356_ = _args[15];
lean_object* v___y_5357_ = _args[16];
_start:
{
uint8_t v___x_31937__boxed_5358_; uint8_t v_useSplitter_boxed_5359_; lean_object* v_res_5360_; 
v___x_31937__boxed_5358_ = lean_unbox(v___x_5344_);
v_useSplitter_boxed_5359_ = lean_unbox(v_useSplitter_5345_);
v_res_5360_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__15___redArg___lam__3(v___x_5341_, v_onAlt_5342_, v_a_5343_, v___x_31937__boxed_5358_, v_useSplitter_boxed_5359_, v___x_5346_, v_extraEqualities_5347_, v_numDiscrEqs_5348_, v___x_5349_, v___x_5350_, v_ys_5351_, v_args_5352_, v___y_5353_, v___y_5354_, v___y_5355_, v___y_5356_);
lean_dec(v___y_5356_);
lean_dec_ref(v___y_5355_);
lean_dec(v___y_5354_);
lean_dec_ref(v___y_5353_);
lean_dec(v___x_5350_);
lean_dec_ref(v___x_5341_);
return v_res_5360_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__15___redArg___lam__0(lean_object* v___x_5361_, lean_object* v___y_5362_, lean_object* v___y_5363_, lean_object* v___y_5364_, lean_object* v___y_5365_){
_start:
{
lean_object* v___x_5367_; 
v___x_5367_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_5367_, 0, v___x_5361_);
return v___x_5367_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__15___redArg___lam__0___boxed(lean_object* v___x_5368_, lean_object* v___y_5369_, lean_object* v___y_5370_, lean_object* v___y_5371_, lean_object* v___y_5372_, lean_object* v___y_5373_){
_start:
{
lean_object* v_res_5374_; 
v_res_5374_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__15___redArg___lam__0(v___x_5368_, v___y_5369_, v___y_5370_, v___y_5371_, v___y_5372_);
lean_dec(v___y_5372_);
lean_dec_ref(v___y_5371_);
lean_dec(v___y_5370_);
lean_dec_ref(v___y_5369_);
return v_res_5374_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Match_MatcherApp_Transform_0__Lean_Meta_MatcherApp_forallAltTelescope_x27___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__14___redArg___lam__0(lean_object* v_k_5375_, lean_object* v_ys_5376_, lean_object* v_args_5377_, lean_object* v___mask_5378_, lean_object* v___bodyType_5379_, lean_object* v___y_5380_, lean_object* v___y_5381_, lean_object* v___y_5382_, lean_object* v___y_5383_){
_start:
{
lean_object* v___x_5385_; 
lean_inc(v___y_5383_);
lean_inc_ref(v___y_5382_);
lean_inc(v___y_5381_);
lean_inc_ref(v___y_5380_);
v___x_5385_ = lean_apply_7(v_k_5375_, v_ys_5376_, v_args_5377_, v___y_5380_, v___y_5381_, v___y_5382_, v___y_5383_, lean_box(0));
return v___x_5385_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Match_MatcherApp_Transform_0__Lean_Meta_MatcherApp_forallAltTelescope_x27___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__14___redArg___lam__0___boxed(lean_object* v_k_5386_, lean_object* v_ys_5387_, lean_object* v_args_5388_, lean_object* v___mask_5389_, lean_object* v___bodyType_5390_, lean_object* v___y_5391_, lean_object* v___y_5392_, lean_object* v___y_5393_, lean_object* v___y_5394_, lean_object* v___y_5395_){
_start:
{
lean_object* v_res_5396_; 
v_res_5396_ = l___private_Lean_Meta_Match_MatcherApp_Transform_0__Lean_Meta_MatcherApp_forallAltTelescope_x27___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__14___redArg___lam__0(v_k_5386_, v_ys_5387_, v_args_5388_, v___mask_5389_, v___bodyType_5390_, v___y_5391_, v___y_5392_, v___y_5393_, v___y_5394_);
lean_dec(v___y_5394_);
lean_dec_ref(v___y_5393_);
lean_dec(v___y_5392_);
lean_dec_ref(v___y_5391_);
lean_dec_ref(v___bodyType_5390_);
lean_dec_ref(v___mask_5389_);
return v_res_5396_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Match_MatcherApp_Transform_0__Lean_Meta_MatcherApp_forallAltTelescope_x27___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__14___redArg(lean_object* v_origAltType_5397_, lean_object* v_altInfo_5398_, lean_object* v_k_5399_, lean_object* v___y_5400_, lean_object* v___y_5401_, lean_object* v___y_5402_, lean_object* v___y_5403_){
_start:
{
lean_object* v___f_5405_; lean_object* v___x_5406_; 
v___f_5405_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Match_MatcherApp_Transform_0__Lean_Meta_MatcherApp_forallAltTelescope_x27___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__14___redArg___lam__0___boxed), 10, 1);
lean_closure_set(v___f_5405_, 0, v_k_5399_);
v___x_5406_ = l_Lean_Meta_Match_forallAltVarsTelescope___redArg(v_origAltType_5397_, v_altInfo_5398_, v___f_5405_, v___y_5400_, v___y_5401_, v___y_5402_, v___y_5403_);
if (lean_ptr_tag(v___x_5406_) == 0)
{
lean_object* v_a_5407_; lean_object* v___x_5409_; uint8_t v_isShared_5410_; uint8_t v_isSharedCheck_5414_; 
v_a_5407_ = lean_ctor_get(v___x_5406_, 0);
v_isSharedCheck_5414_ = !lean_is_exclusive(v___x_5406_);
if (v_isSharedCheck_5414_ == 0)
{
v___x_5409_ = v___x_5406_;
v_isShared_5410_ = v_isSharedCheck_5414_;
goto v_resetjp_5408_;
}
else
{
lean_inc(v_a_5407_);
lean_dec(v___x_5406_);
v___x_5409_ = lean_box(0);
v_isShared_5410_ = v_isSharedCheck_5414_;
goto v_resetjp_5408_;
}
v_resetjp_5408_:
{
lean_object* v___x_5412_; 
if (v_isShared_5410_ == 0)
{
v___x_5412_ = v___x_5409_;
goto v_reusejp_5411_;
}
else
{
lean_object* v_reuseFailAlloc_5413_; 
v_reuseFailAlloc_5413_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5413_, 0, v_a_5407_);
v___x_5412_ = v_reuseFailAlloc_5413_;
goto v_reusejp_5411_;
}
v_reusejp_5411_:
{
return v___x_5412_;
}
}
}
else
{
lean_object* v_a_5415_; lean_object* v___x_5417_; uint8_t v_isShared_5418_; uint8_t v_isSharedCheck_5422_; 
v_a_5415_ = lean_ctor_get(v___x_5406_, 0);
v_isSharedCheck_5422_ = !lean_is_exclusive(v___x_5406_);
if (v_isSharedCheck_5422_ == 0)
{
v___x_5417_ = v___x_5406_;
v_isShared_5418_ = v_isSharedCheck_5422_;
goto v_resetjp_5416_;
}
else
{
lean_inc(v_a_5415_);
lean_dec(v___x_5406_);
v___x_5417_ = lean_box(0);
v_isShared_5418_ = v_isSharedCheck_5422_;
goto v_resetjp_5416_;
}
v_resetjp_5416_:
{
lean_object* v___x_5420_; 
if (v_isShared_5418_ == 0)
{
v___x_5420_ = v___x_5417_;
goto v_reusejp_5419_;
}
else
{
lean_object* v_reuseFailAlloc_5421_; 
v_reuseFailAlloc_5421_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5421_, 0, v_a_5415_);
v___x_5420_ = v_reuseFailAlloc_5421_;
goto v_reusejp_5419_;
}
v_reusejp_5419_:
{
return v___x_5420_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Match_MatcherApp_Transform_0__Lean_Meta_MatcherApp_forallAltTelescope_x27___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__14___redArg___boxed(lean_object* v_origAltType_5423_, lean_object* v_altInfo_5424_, lean_object* v_k_5425_, lean_object* v___y_5426_, lean_object* v___y_5427_, lean_object* v___y_5428_, lean_object* v___y_5429_, lean_object* v___y_5430_){
_start:
{
lean_object* v_res_5431_; 
v_res_5431_ = l___private_Lean_Meta_Match_MatcherApp_Transform_0__Lean_Meta_MatcherApp_forallAltTelescope_x27___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__14___redArg(v_origAltType_5423_, v_altInfo_5424_, v_k_5425_, v___y_5426_, v___y_5427_, v___y_5428_, v___y_5429_);
lean_dec(v___y_5429_);
lean_dec_ref(v___y_5428_);
lean_dec(v___y_5427_);
lean_dec_ref(v___y_5426_);
return v_res_5431_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__15___redArg___lam__4(lean_object* v___x_5432_, lean_object* v___x_5433_, lean_object* v___f_5434_, lean_object* v_fst_5435_, lean_object* v___x_5436_, lean_object* v___x_5437_, lean_object* v___x_5438_, lean_object* v___x_5439_, lean_object* v___x_5440_, lean_object* v___y_5441_, lean_object* v___y_5442_, lean_object* v___y_5443_, lean_object* v___y_5444_){
_start:
{
lean_object* v___x_5446_; 
v___x_5446_ = l___private_Lean_Meta_Match_MatcherApp_Transform_0__Lean_Meta_MatcherApp_forallAltTelescope_x27___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__14___redArg(v___x_5432_, v___x_5433_, v___f_5434_, v___y_5441_, v___y_5442_, v___y_5443_, v___y_5444_);
if (lean_ptr_tag(v___x_5446_) == 0)
{
lean_object* v_a_5447_; lean_object* v___x_5449_; uint8_t v_isShared_5450_; uint8_t v_isSharedCheck_5461_; 
v_a_5447_ = lean_ctor_get(v___x_5446_, 0);
v_isSharedCheck_5461_ = !lean_is_exclusive(v___x_5446_);
if (v_isSharedCheck_5461_ == 0)
{
v___x_5449_ = v___x_5446_;
v_isShared_5450_ = v_isSharedCheck_5461_;
goto v_resetjp_5448_;
}
else
{
lean_inc(v_a_5447_);
lean_dec(v___x_5446_);
v___x_5449_ = lean_box(0);
v_isShared_5450_ = v_isSharedCheck_5461_;
goto v_resetjp_5448_;
}
v_resetjp_5448_:
{
lean_object* v___x_5451_; lean_object* v___x_5452_; lean_object* v___x_5453_; lean_object* v___x_5454_; lean_object* v___x_5455_; lean_object* v___x_5456_; lean_object* v___x_5457_; lean_object* v___x_5459_; 
v___x_5451_ = lean_array_push(v_fst_5435_, v_a_5447_);
v___x_5452_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5452_, 0, v___x_5436_);
lean_ctor_set(v___x_5452_, 1, v___x_5437_);
v___x_5453_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5453_, 0, v___x_5438_);
lean_ctor_set(v___x_5453_, 1, v___x_5452_);
v___x_5454_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5454_, 0, v___x_5439_);
lean_ctor_set(v___x_5454_, 1, v___x_5453_);
v___x_5455_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5455_, 0, v___x_5440_);
lean_ctor_set(v___x_5455_, 1, v___x_5454_);
v___x_5456_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5456_, 0, v___x_5451_);
lean_ctor_set(v___x_5456_, 1, v___x_5455_);
v___x_5457_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_5457_, 0, v___x_5456_);
if (v_isShared_5450_ == 0)
{
lean_ctor_set(v___x_5449_, 0, v___x_5457_);
v___x_5459_ = v___x_5449_;
goto v_reusejp_5458_;
}
else
{
lean_object* v_reuseFailAlloc_5460_; 
v_reuseFailAlloc_5460_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5460_, 0, v___x_5457_);
v___x_5459_ = v_reuseFailAlloc_5460_;
goto v_reusejp_5458_;
}
v_reusejp_5458_:
{
return v___x_5459_;
}
}
}
else
{
lean_object* v_a_5462_; lean_object* v___x_5464_; uint8_t v_isShared_5465_; uint8_t v_isSharedCheck_5469_; 
lean_dec_ref(v___x_5440_);
lean_dec_ref(v___x_5439_);
lean_dec_ref(v___x_5438_);
lean_dec_ref(v___x_5437_);
lean_dec_ref(v___x_5436_);
lean_dec(v_fst_5435_);
v_a_5462_ = lean_ctor_get(v___x_5446_, 0);
v_isSharedCheck_5469_ = !lean_is_exclusive(v___x_5446_);
if (v_isSharedCheck_5469_ == 0)
{
v___x_5464_ = v___x_5446_;
v_isShared_5465_ = v_isSharedCheck_5469_;
goto v_resetjp_5463_;
}
else
{
lean_inc(v_a_5462_);
lean_dec(v___x_5446_);
v___x_5464_ = lean_box(0);
v_isShared_5465_ = v_isSharedCheck_5469_;
goto v_resetjp_5463_;
}
v_resetjp_5463_:
{
lean_object* v___x_5467_; 
if (v_isShared_5465_ == 0)
{
v___x_5467_ = v___x_5464_;
goto v_reusejp_5466_;
}
else
{
lean_object* v_reuseFailAlloc_5468_; 
v_reuseFailAlloc_5468_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5468_, 0, v_a_5462_);
v___x_5467_ = v_reuseFailAlloc_5468_;
goto v_reusejp_5466_;
}
v_reusejp_5466_:
{
return v___x_5467_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__15___redArg___lam__4___boxed(lean_object* v___x_5470_, lean_object* v___x_5471_, lean_object* v___f_5472_, lean_object* v_fst_5473_, lean_object* v___x_5474_, lean_object* v___x_5475_, lean_object* v___x_5476_, lean_object* v___x_5477_, lean_object* v___x_5478_, lean_object* v___y_5479_, lean_object* v___y_5480_, lean_object* v___y_5481_, lean_object* v___y_5482_, lean_object* v___y_5483_){
_start:
{
lean_object* v_res_5484_; 
v_res_5484_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__15___redArg___lam__4(v___x_5470_, v___x_5471_, v___f_5472_, v_fst_5473_, v___x_5474_, v___x_5475_, v___x_5476_, v___x_5477_, v___x_5478_, v___y_5479_, v___y_5480_, v___y_5481_, v___y_5482_);
lean_dec(v___y_5482_);
lean_dec_ref(v___y_5481_);
lean_dec(v___y_5480_);
lean_dec_ref(v___y_5479_);
return v_res_5484_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__15___redArg(lean_object* v_upperBound_5485_, lean_object* v_onAlt_5486_, uint8_t v_useSplitter_5487_, lean_object* v_extraEqualities_5488_, lean_object* v_numDiscrEqs_5489_, lean_object* v_a_5490_, lean_object* v_b_5491_, lean_object* v___y_5492_, lean_object* v___y_5493_, lean_object* v___y_5494_, lean_object* v___y_5495_){
_start:
{
lean_object* v___y_5498_; uint8_t v___x_5521_; 
v___x_5521_ = lean_nat_dec_lt(v_a_5490_, v_upperBound_5485_);
if (v___x_5521_ == 0)
{
lean_object* v___x_5522_; 
lean_dec(v_a_5490_);
lean_dec(v_numDiscrEqs_5489_);
lean_dec(v_extraEqualities_5488_);
lean_dec_ref(v_onAlt_5486_);
v___x_5522_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_5522_, 0, v_b_5491_);
return v___x_5522_;
}
else
{
lean_object* v_snd_5523_; lean_object* v_snd_5524_; lean_object* v_snd_5525_; lean_object* v_snd_5526_; lean_object* v_snd_5527_; lean_object* v_fst_5528_; lean_object* v___x_5530_; uint8_t v_isShared_5531_; uint8_t v_isSharedCheck_5732_; 
v_snd_5523_ = lean_ctor_get(v_b_5491_, 1);
lean_inc(v_snd_5523_);
v_snd_5524_ = lean_ctor_get(v_snd_5523_, 1);
lean_inc(v_snd_5524_);
v_snd_5525_ = lean_ctor_get(v_snd_5524_, 1);
lean_inc(v_snd_5525_);
v_snd_5526_ = lean_ctor_get(v_snd_5525_, 1);
lean_inc(v_snd_5526_);
v_snd_5527_ = lean_ctor_get(v_snd_5526_, 1);
lean_inc(v_snd_5527_);
v_fst_5528_ = lean_ctor_get(v_b_5491_, 0);
v_isSharedCheck_5732_ = !lean_is_exclusive(v_b_5491_);
if (v_isSharedCheck_5732_ == 0)
{
lean_object* v_unused_5733_; 
v_unused_5733_ = lean_ctor_get(v_b_5491_, 1);
lean_dec(v_unused_5733_);
v___x_5530_ = v_b_5491_;
v_isShared_5531_ = v_isSharedCheck_5732_;
goto v_resetjp_5529_;
}
else
{
lean_inc(v_fst_5528_);
lean_dec(v_b_5491_);
v___x_5530_ = lean_box(0);
v_isShared_5531_ = v_isSharedCheck_5732_;
goto v_resetjp_5529_;
}
v_resetjp_5529_:
{
lean_object* v_fst_5532_; lean_object* v___x_5534_; uint8_t v_isShared_5535_; uint8_t v_isSharedCheck_5730_; 
v_fst_5532_ = lean_ctor_get(v_snd_5523_, 0);
v_isSharedCheck_5730_ = !lean_is_exclusive(v_snd_5523_);
if (v_isSharedCheck_5730_ == 0)
{
lean_object* v_unused_5731_; 
v_unused_5731_ = lean_ctor_get(v_snd_5523_, 1);
lean_dec(v_unused_5731_);
v___x_5534_ = v_snd_5523_;
v_isShared_5535_ = v_isSharedCheck_5730_;
goto v_resetjp_5533_;
}
else
{
lean_inc(v_fst_5532_);
lean_dec(v_snd_5523_);
v___x_5534_ = lean_box(0);
v_isShared_5535_ = v_isSharedCheck_5730_;
goto v_resetjp_5533_;
}
v_resetjp_5533_:
{
lean_object* v_fst_5536_; lean_object* v___x_5538_; uint8_t v_isShared_5539_; uint8_t v_isSharedCheck_5728_; 
v_fst_5536_ = lean_ctor_get(v_snd_5524_, 0);
v_isSharedCheck_5728_ = !lean_is_exclusive(v_snd_5524_);
if (v_isSharedCheck_5728_ == 0)
{
lean_object* v_unused_5729_; 
v_unused_5729_ = lean_ctor_get(v_snd_5524_, 1);
lean_dec(v_unused_5729_);
v___x_5538_ = v_snd_5524_;
v_isShared_5539_ = v_isSharedCheck_5728_;
goto v_resetjp_5537_;
}
else
{
lean_inc(v_fst_5536_);
lean_dec(v_snd_5524_);
v___x_5538_ = lean_box(0);
v_isShared_5539_ = v_isSharedCheck_5728_;
goto v_resetjp_5537_;
}
v_resetjp_5537_:
{
lean_object* v_fst_5540_; lean_object* v___x_5542_; uint8_t v_isShared_5543_; uint8_t v_isSharedCheck_5726_; 
v_fst_5540_ = lean_ctor_get(v_snd_5525_, 0);
v_isSharedCheck_5726_ = !lean_is_exclusive(v_snd_5525_);
if (v_isSharedCheck_5726_ == 0)
{
lean_object* v_unused_5727_; 
v_unused_5727_ = lean_ctor_get(v_snd_5525_, 1);
lean_dec(v_unused_5727_);
v___x_5542_ = v_snd_5525_;
v_isShared_5543_ = v_isSharedCheck_5726_;
goto v_resetjp_5541_;
}
else
{
lean_inc(v_fst_5540_);
lean_dec(v_snd_5525_);
v___x_5542_ = lean_box(0);
v_isShared_5543_ = v_isSharedCheck_5726_;
goto v_resetjp_5541_;
}
v_resetjp_5541_:
{
lean_object* v_fst_5544_; lean_object* v___x_5546_; uint8_t v_isShared_5547_; uint8_t v_isSharedCheck_5724_; 
v_fst_5544_ = lean_ctor_get(v_snd_5526_, 0);
v_isSharedCheck_5724_ = !lean_is_exclusive(v_snd_5526_);
if (v_isSharedCheck_5724_ == 0)
{
lean_object* v_unused_5725_; 
v_unused_5725_ = lean_ctor_get(v_snd_5526_, 1);
lean_dec(v_unused_5725_);
v___x_5546_ = v_snd_5526_;
v_isShared_5547_ = v_isSharedCheck_5724_;
goto v_resetjp_5545_;
}
else
{
lean_inc(v_fst_5544_);
lean_dec(v_snd_5526_);
v___x_5546_ = lean_box(0);
v_isShared_5547_ = v_isSharedCheck_5724_;
goto v_resetjp_5545_;
}
v_resetjp_5545_:
{
lean_object* v_array_5548_; lean_object* v_start_5549_; lean_object* v_stop_5550_; uint8_t v___x_5551_; 
v_array_5548_ = lean_ctor_get(v_snd_5527_, 0);
v_start_5549_ = lean_ctor_get(v_snd_5527_, 1);
v_stop_5550_ = lean_ctor_get(v_snd_5527_, 2);
v___x_5551_ = lean_nat_dec_lt(v_start_5549_, v_stop_5550_);
if (v___x_5551_ == 0)
{
lean_object* v___x_5553_; 
if (v_isShared_5547_ == 0)
{
v___x_5553_ = v___x_5546_;
goto v_reusejp_5552_;
}
else
{
lean_object* v_reuseFailAlloc_5568_; 
v_reuseFailAlloc_5568_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5568_, 0, v_fst_5544_);
lean_ctor_set(v_reuseFailAlloc_5568_, 1, v_snd_5527_);
v___x_5553_ = v_reuseFailAlloc_5568_;
goto v_reusejp_5552_;
}
v_reusejp_5552_:
{
lean_object* v___x_5555_; 
if (v_isShared_5543_ == 0)
{
lean_ctor_set(v___x_5542_, 1, v___x_5553_);
v___x_5555_ = v___x_5542_;
goto v_reusejp_5554_;
}
else
{
lean_object* v_reuseFailAlloc_5567_; 
v_reuseFailAlloc_5567_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5567_, 0, v_fst_5540_);
lean_ctor_set(v_reuseFailAlloc_5567_, 1, v___x_5553_);
v___x_5555_ = v_reuseFailAlloc_5567_;
goto v_reusejp_5554_;
}
v_reusejp_5554_:
{
lean_object* v___x_5557_; 
if (v_isShared_5539_ == 0)
{
lean_ctor_set(v___x_5538_, 1, v___x_5555_);
v___x_5557_ = v___x_5538_;
goto v_reusejp_5556_;
}
else
{
lean_object* v_reuseFailAlloc_5566_; 
v_reuseFailAlloc_5566_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5566_, 0, v_fst_5536_);
lean_ctor_set(v_reuseFailAlloc_5566_, 1, v___x_5555_);
v___x_5557_ = v_reuseFailAlloc_5566_;
goto v_reusejp_5556_;
}
v_reusejp_5556_:
{
lean_object* v___x_5559_; 
if (v_isShared_5535_ == 0)
{
lean_ctor_set(v___x_5534_, 1, v___x_5557_);
v___x_5559_ = v___x_5534_;
goto v_reusejp_5558_;
}
else
{
lean_object* v_reuseFailAlloc_5565_; 
v_reuseFailAlloc_5565_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5565_, 0, v_fst_5532_);
lean_ctor_set(v_reuseFailAlloc_5565_, 1, v___x_5557_);
v___x_5559_ = v_reuseFailAlloc_5565_;
goto v_reusejp_5558_;
}
v_reusejp_5558_:
{
lean_object* v___x_5561_; 
if (v_isShared_5531_ == 0)
{
lean_ctor_set(v___x_5530_, 1, v___x_5559_);
v___x_5561_ = v___x_5530_;
goto v_reusejp_5560_;
}
else
{
lean_object* v_reuseFailAlloc_5564_; 
v_reuseFailAlloc_5564_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5564_, 0, v_fst_5528_);
lean_ctor_set(v_reuseFailAlloc_5564_, 1, v___x_5559_);
v___x_5561_ = v_reuseFailAlloc_5564_;
goto v_reusejp_5560_;
}
v_reusejp_5560_:
{
lean_object* v___x_5562_; lean_object* v___f_5563_; 
v___x_5562_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_5562_, 0, v___x_5561_);
v___f_5563_ = lean_alloc_closure((void*)(l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__15___redArg___lam__0___boxed), 6, 1);
lean_closure_set(v___f_5563_, 0, v___x_5562_);
v___y_5498_ = v___f_5563_;
goto v___jp_5497_;
}
}
}
}
}
}
else
{
lean_object* v___x_5570_; uint8_t v_isShared_5571_; uint8_t v_isSharedCheck_5720_; 
lean_inc(v_stop_5550_);
lean_inc(v_start_5549_);
lean_inc_ref(v_array_5548_);
v_isSharedCheck_5720_ = !lean_is_exclusive(v_snd_5527_);
if (v_isSharedCheck_5720_ == 0)
{
lean_object* v_unused_5721_; lean_object* v_unused_5722_; lean_object* v_unused_5723_; 
v_unused_5721_ = lean_ctor_get(v_snd_5527_, 2);
lean_dec(v_unused_5721_);
v_unused_5722_ = lean_ctor_get(v_snd_5527_, 1);
lean_dec(v_unused_5722_);
v_unused_5723_ = lean_ctor_get(v_snd_5527_, 0);
lean_dec(v_unused_5723_);
v___x_5570_ = v_snd_5527_;
v_isShared_5571_ = v_isSharedCheck_5720_;
goto v_resetjp_5569_;
}
else
{
lean_dec(v_snd_5527_);
v___x_5570_ = lean_box(0);
v_isShared_5571_ = v_isSharedCheck_5720_;
goto v_resetjp_5569_;
}
v_resetjp_5569_:
{
lean_object* v_array_5572_; lean_object* v_start_5573_; lean_object* v_stop_5574_; lean_object* v___x_5575_; lean_object* v___x_5576_; lean_object* v___x_5577_; lean_object* v___x_5579_; 
v_array_5572_ = lean_ctor_get(v_fst_5544_, 0);
v_start_5573_ = lean_ctor_get(v_fst_5544_, 1);
v_stop_5574_ = lean_ctor_get(v_fst_5544_, 2);
v___x_5575_ = lean_array_fget(v_array_5548_, v_start_5549_);
v___x_5576_ = lean_unsigned_to_nat(1u);
v___x_5577_ = lean_nat_add(v_start_5549_, v___x_5576_);
lean_dec(v_start_5549_);
if (v_isShared_5571_ == 0)
{
lean_ctor_set(v___x_5570_, 1, v___x_5577_);
v___x_5579_ = v___x_5570_;
goto v_reusejp_5578_;
}
else
{
lean_object* v_reuseFailAlloc_5719_; 
v_reuseFailAlloc_5719_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_5719_, 0, v_array_5548_);
lean_ctor_set(v_reuseFailAlloc_5719_, 1, v___x_5577_);
lean_ctor_set(v_reuseFailAlloc_5719_, 2, v_stop_5550_);
v___x_5579_ = v_reuseFailAlloc_5719_;
goto v_reusejp_5578_;
}
v_reusejp_5578_:
{
uint8_t v___x_5580_; 
v___x_5580_ = lean_nat_dec_lt(v_start_5573_, v_stop_5574_);
if (v___x_5580_ == 0)
{
lean_object* v___x_5582_; 
lean_dec(v___x_5575_);
if (v_isShared_5547_ == 0)
{
lean_ctor_set(v___x_5546_, 1, v___x_5579_);
v___x_5582_ = v___x_5546_;
goto v_reusejp_5581_;
}
else
{
lean_object* v_reuseFailAlloc_5597_; 
v_reuseFailAlloc_5597_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5597_, 0, v_fst_5544_);
lean_ctor_set(v_reuseFailAlloc_5597_, 1, v___x_5579_);
v___x_5582_ = v_reuseFailAlloc_5597_;
goto v_reusejp_5581_;
}
v_reusejp_5581_:
{
lean_object* v___x_5584_; 
if (v_isShared_5543_ == 0)
{
lean_ctor_set(v___x_5542_, 1, v___x_5582_);
v___x_5584_ = v___x_5542_;
goto v_reusejp_5583_;
}
else
{
lean_object* v_reuseFailAlloc_5596_; 
v_reuseFailAlloc_5596_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5596_, 0, v_fst_5540_);
lean_ctor_set(v_reuseFailAlloc_5596_, 1, v___x_5582_);
v___x_5584_ = v_reuseFailAlloc_5596_;
goto v_reusejp_5583_;
}
v_reusejp_5583_:
{
lean_object* v___x_5586_; 
if (v_isShared_5539_ == 0)
{
lean_ctor_set(v___x_5538_, 1, v___x_5584_);
v___x_5586_ = v___x_5538_;
goto v_reusejp_5585_;
}
else
{
lean_object* v_reuseFailAlloc_5595_; 
v_reuseFailAlloc_5595_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5595_, 0, v_fst_5536_);
lean_ctor_set(v_reuseFailAlloc_5595_, 1, v___x_5584_);
v___x_5586_ = v_reuseFailAlloc_5595_;
goto v_reusejp_5585_;
}
v_reusejp_5585_:
{
lean_object* v___x_5588_; 
if (v_isShared_5535_ == 0)
{
lean_ctor_set(v___x_5534_, 1, v___x_5586_);
v___x_5588_ = v___x_5534_;
goto v_reusejp_5587_;
}
else
{
lean_object* v_reuseFailAlloc_5594_; 
v_reuseFailAlloc_5594_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5594_, 0, v_fst_5532_);
lean_ctor_set(v_reuseFailAlloc_5594_, 1, v___x_5586_);
v___x_5588_ = v_reuseFailAlloc_5594_;
goto v_reusejp_5587_;
}
v_reusejp_5587_:
{
lean_object* v___x_5590_; 
if (v_isShared_5531_ == 0)
{
lean_ctor_set(v___x_5530_, 1, v___x_5588_);
v___x_5590_ = v___x_5530_;
goto v_reusejp_5589_;
}
else
{
lean_object* v_reuseFailAlloc_5593_; 
v_reuseFailAlloc_5593_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5593_, 0, v_fst_5528_);
lean_ctor_set(v_reuseFailAlloc_5593_, 1, v___x_5588_);
v___x_5590_ = v_reuseFailAlloc_5593_;
goto v_reusejp_5589_;
}
v_reusejp_5589_:
{
lean_object* v___x_5591_; lean_object* v___f_5592_; 
v___x_5591_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_5591_, 0, v___x_5590_);
v___f_5592_ = lean_alloc_closure((void*)(l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__15___redArg___lam__0___boxed), 6, 1);
lean_closure_set(v___f_5592_, 0, v___x_5591_);
v___y_5498_ = v___f_5592_;
goto v___jp_5497_;
}
}
}
}
}
}
else
{
lean_object* v___x_5599_; uint8_t v_isShared_5600_; uint8_t v_isSharedCheck_5715_; 
lean_inc(v_stop_5574_);
lean_inc(v_start_5573_);
lean_inc_ref(v_array_5572_);
v_isSharedCheck_5715_ = !lean_is_exclusive(v_fst_5544_);
if (v_isSharedCheck_5715_ == 0)
{
lean_object* v_unused_5716_; lean_object* v_unused_5717_; lean_object* v_unused_5718_; 
v_unused_5716_ = lean_ctor_get(v_fst_5544_, 2);
lean_dec(v_unused_5716_);
v_unused_5717_ = lean_ctor_get(v_fst_5544_, 1);
lean_dec(v_unused_5717_);
v_unused_5718_ = lean_ctor_get(v_fst_5544_, 0);
lean_dec(v_unused_5718_);
v___x_5599_ = v_fst_5544_;
v_isShared_5600_ = v_isSharedCheck_5715_;
goto v_resetjp_5598_;
}
else
{
lean_dec(v_fst_5544_);
v___x_5599_ = lean_box(0);
v_isShared_5600_ = v_isSharedCheck_5715_;
goto v_resetjp_5598_;
}
v_resetjp_5598_:
{
lean_object* v_array_5601_; lean_object* v_start_5602_; lean_object* v_stop_5603_; lean_object* v___x_5604_; lean_object* v___x_5605_; lean_object* v___x_5607_; 
v_array_5601_ = lean_ctor_get(v_fst_5540_, 0);
v_start_5602_ = lean_ctor_get(v_fst_5540_, 1);
v_stop_5603_ = lean_ctor_get(v_fst_5540_, 2);
v___x_5604_ = lean_array_fget(v_array_5572_, v_start_5573_);
v___x_5605_ = lean_nat_add(v_start_5573_, v___x_5576_);
lean_dec(v_start_5573_);
if (v_isShared_5600_ == 0)
{
lean_ctor_set(v___x_5599_, 1, v___x_5605_);
v___x_5607_ = v___x_5599_;
goto v_reusejp_5606_;
}
else
{
lean_object* v_reuseFailAlloc_5714_; 
v_reuseFailAlloc_5714_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_5714_, 0, v_array_5572_);
lean_ctor_set(v_reuseFailAlloc_5714_, 1, v___x_5605_);
lean_ctor_set(v_reuseFailAlloc_5714_, 2, v_stop_5574_);
v___x_5607_ = v_reuseFailAlloc_5714_;
goto v_reusejp_5606_;
}
v_reusejp_5606_:
{
uint8_t v___x_5608_; 
v___x_5608_ = lean_nat_dec_lt(v_start_5602_, v_stop_5603_);
if (v___x_5608_ == 0)
{
lean_object* v___x_5610_; 
lean_dec(v___x_5604_);
lean_dec(v___x_5575_);
if (v_isShared_5547_ == 0)
{
lean_ctor_set(v___x_5546_, 1, v___x_5579_);
lean_ctor_set(v___x_5546_, 0, v___x_5607_);
v___x_5610_ = v___x_5546_;
goto v_reusejp_5609_;
}
else
{
lean_object* v_reuseFailAlloc_5625_; 
v_reuseFailAlloc_5625_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5625_, 0, v___x_5607_);
lean_ctor_set(v_reuseFailAlloc_5625_, 1, v___x_5579_);
v___x_5610_ = v_reuseFailAlloc_5625_;
goto v_reusejp_5609_;
}
v_reusejp_5609_:
{
lean_object* v___x_5612_; 
if (v_isShared_5543_ == 0)
{
lean_ctor_set(v___x_5542_, 1, v___x_5610_);
v___x_5612_ = v___x_5542_;
goto v_reusejp_5611_;
}
else
{
lean_object* v_reuseFailAlloc_5624_; 
v_reuseFailAlloc_5624_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5624_, 0, v_fst_5540_);
lean_ctor_set(v_reuseFailAlloc_5624_, 1, v___x_5610_);
v___x_5612_ = v_reuseFailAlloc_5624_;
goto v_reusejp_5611_;
}
v_reusejp_5611_:
{
lean_object* v___x_5614_; 
if (v_isShared_5539_ == 0)
{
lean_ctor_set(v___x_5538_, 1, v___x_5612_);
v___x_5614_ = v___x_5538_;
goto v_reusejp_5613_;
}
else
{
lean_object* v_reuseFailAlloc_5623_; 
v_reuseFailAlloc_5623_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5623_, 0, v_fst_5536_);
lean_ctor_set(v_reuseFailAlloc_5623_, 1, v___x_5612_);
v___x_5614_ = v_reuseFailAlloc_5623_;
goto v_reusejp_5613_;
}
v_reusejp_5613_:
{
lean_object* v___x_5616_; 
if (v_isShared_5535_ == 0)
{
lean_ctor_set(v___x_5534_, 1, v___x_5614_);
v___x_5616_ = v___x_5534_;
goto v_reusejp_5615_;
}
else
{
lean_object* v_reuseFailAlloc_5622_; 
v_reuseFailAlloc_5622_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5622_, 0, v_fst_5532_);
lean_ctor_set(v_reuseFailAlloc_5622_, 1, v___x_5614_);
v___x_5616_ = v_reuseFailAlloc_5622_;
goto v_reusejp_5615_;
}
v_reusejp_5615_:
{
lean_object* v___x_5618_; 
if (v_isShared_5531_ == 0)
{
lean_ctor_set(v___x_5530_, 1, v___x_5616_);
v___x_5618_ = v___x_5530_;
goto v_reusejp_5617_;
}
else
{
lean_object* v_reuseFailAlloc_5621_; 
v_reuseFailAlloc_5621_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5621_, 0, v_fst_5528_);
lean_ctor_set(v_reuseFailAlloc_5621_, 1, v___x_5616_);
v___x_5618_ = v_reuseFailAlloc_5621_;
goto v_reusejp_5617_;
}
v_reusejp_5617_:
{
lean_object* v___x_5619_; lean_object* v___f_5620_; 
v___x_5619_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_5619_, 0, v___x_5618_);
v___f_5620_ = lean_alloc_closure((void*)(l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__15___redArg___lam__0___boxed), 6, 1);
lean_closure_set(v___f_5620_, 0, v___x_5619_);
v___y_5498_ = v___f_5620_;
goto v___jp_5497_;
}
}
}
}
}
}
else
{
lean_object* v___x_5627_; uint8_t v_isShared_5628_; uint8_t v_isSharedCheck_5710_; 
lean_inc(v_stop_5603_);
lean_inc(v_start_5602_);
lean_inc_ref(v_array_5601_);
v_isSharedCheck_5710_ = !lean_is_exclusive(v_fst_5540_);
if (v_isSharedCheck_5710_ == 0)
{
lean_object* v_unused_5711_; lean_object* v_unused_5712_; lean_object* v_unused_5713_; 
v_unused_5711_ = lean_ctor_get(v_fst_5540_, 2);
lean_dec(v_unused_5711_);
v_unused_5712_ = lean_ctor_get(v_fst_5540_, 1);
lean_dec(v_unused_5712_);
v_unused_5713_ = lean_ctor_get(v_fst_5540_, 0);
lean_dec(v_unused_5713_);
v___x_5627_ = v_fst_5540_;
v_isShared_5628_ = v_isSharedCheck_5710_;
goto v_resetjp_5626_;
}
else
{
lean_dec(v_fst_5540_);
v___x_5627_ = lean_box(0);
v_isShared_5628_ = v_isSharedCheck_5710_;
goto v_resetjp_5626_;
}
v_resetjp_5626_:
{
lean_object* v_array_5629_; lean_object* v_start_5630_; lean_object* v_stop_5631_; lean_object* v___x_5632_; lean_object* v___x_5633_; lean_object* v___x_5635_; 
v_array_5629_ = lean_ctor_get(v_fst_5536_, 0);
v_start_5630_ = lean_ctor_get(v_fst_5536_, 1);
v_stop_5631_ = lean_ctor_get(v_fst_5536_, 2);
v___x_5632_ = lean_array_fget(v_array_5601_, v_start_5602_);
v___x_5633_ = lean_nat_add(v_start_5602_, v___x_5576_);
lean_dec(v_start_5602_);
if (v_isShared_5628_ == 0)
{
lean_ctor_set(v___x_5627_, 1, v___x_5633_);
v___x_5635_ = v___x_5627_;
goto v_reusejp_5634_;
}
else
{
lean_object* v_reuseFailAlloc_5709_; 
v_reuseFailAlloc_5709_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_5709_, 0, v_array_5601_);
lean_ctor_set(v_reuseFailAlloc_5709_, 1, v___x_5633_);
lean_ctor_set(v_reuseFailAlloc_5709_, 2, v_stop_5603_);
v___x_5635_ = v_reuseFailAlloc_5709_;
goto v_reusejp_5634_;
}
v_reusejp_5634_:
{
uint8_t v___x_5636_; 
v___x_5636_ = lean_nat_dec_lt(v_start_5630_, v_stop_5631_);
if (v___x_5636_ == 0)
{
lean_object* v___x_5638_; 
lean_dec(v___x_5632_);
lean_dec(v___x_5604_);
lean_dec(v___x_5575_);
if (v_isShared_5547_ == 0)
{
lean_ctor_set(v___x_5546_, 1, v___x_5579_);
lean_ctor_set(v___x_5546_, 0, v___x_5607_);
v___x_5638_ = v___x_5546_;
goto v_reusejp_5637_;
}
else
{
lean_object* v_reuseFailAlloc_5653_; 
v_reuseFailAlloc_5653_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5653_, 0, v___x_5607_);
lean_ctor_set(v_reuseFailAlloc_5653_, 1, v___x_5579_);
v___x_5638_ = v_reuseFailAlloc_5653_;
goto v_reusejp_5637_;
}
v_reusejp_5637_:
{
lean_object* v___x_5640_; 
if (v_isShared_5543_ == 0)
{
lean_ctor_set(v___x_5542_, 1, v___x_5638_);
lean_ctor_set(v___x_5542_, 0, v___x_5635_);
v___x_5640_ = v___x_5542_;
goto v_reusejp_5639_;
}
else
{
lean_object* v_reuseFailAlloc_5652_; 
v_reuseFailAlloc_5652_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5652_, 0, v___x_5635_);
lean_ctor_set(v_reuseFailAlloc_5652_, 1, v___x_5638_);
v___x_5640_ = v_reuseFailAlloc_5652_;
goto v_reusejp_5639_;
}
v_reusejp_5639_:
{
lean_object* v___x_5642_; 
if (v_isShared_5539_ == 0)
{
lean_ctor_set(v___x_5538_, 1, v___x_5640_);
v___x_5642_ = v___x_5538_;
goto v_reusejp_5641_;
}
else
{
lean_object* v_reuseFailAlloc_5651_; 
v_reuseFailAlloc_5651_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5651_, 0, v_fst_5536_);
lean_ctor_set(v_reuseFailAlloc_5651_, 1, v___x_5640_);
v___x_5642_ = v_reuseFailAlloc_5651_;
goto v_reusejp_5641_;
}
v_reusejp_5641_:
{
lean_object* v___x_5644_; 
if (v_isShared_5535_ == 0)
{
lean_ctor_set(v___x_5534_, 1, v___x_5642_);
v___x_5644_ = v___x_5534_;
goto v_reusejp_5643_;
}
else
{
lean_object* v_reuseFailAlloc_5650_; 
v_reuseFailAlloc_5650_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5650_, 0, v_fst_5532_);
lean_ctor_set(v_reuseFailAlloc_5650_, 1, v___x_5642_);
v___x_5644_ = v_reuseFailAlloc_5650_;
goto v_reusejp_5643_;
}
v_reusejp_5643_:
{
lean_object* v___x_5646_; 
if (v_isShared_5531_ == 0)
{
lean_ctor_set(v___x_5530_, 1, v___x_5644_);
v___x_5646_ = v___x_5530_;
goto v_reusejp_5645_;
}
else
{
lean_object* v_reuseFailAlloc_5649_; 
v_reuseFailAlloc_5649_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5649_, 0, v_fst_5528_);
lean_ctor_set(v_reuseFailAlloc_5649_, 1, v___x_5644_);
v___x_5646_ = v_reuseFailAlloc_5649_;
goto v_reusejp_5645_;
}
v_reusejp_5645_:
{
lean_object* v___x_5647_; lean_object* v___f_5648_; 
v___x_5647_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_5647_, 0, v___x_5646_);
v___f_5648_ = lean_alloc_closure((void*)(l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__15___redArg___lam__0___boxed), 6, 1);
lean_closure_set(v___f_5648_, 0, v___x_5647_);
v___y_5498_ = v___f_5648_;
goto v___jp_5497_;
}
}
}
}
}
}
else
{
lean_object* v___x_5655_; uint8_t v_isShared_5656_; uint8_t v_isSharedCheck_5705_; 
lean_inc(v_stop_5631_);
lean_inc(v_start_5630_);
lean_inc_ref(v_array_5629_);
v_isSharedCheck_5705_ = !lean_is_exclusive(v_fst_5536_);
if (v_isSharedCheck_5705_ == 0)
{
lean_object* v_unused_5706_; lean_object* v_unused_5707_; lean_object* v_unused_5708_; 
v_unused_5706_ = lean_ctor_get(v_fst_5536_, 2);
lean_dec(v_unused_5706_);
v_unused_5707_ = lean_ctor_get(v_fst_5536_, 1);
lean_dec(v_unused_5707_);
v_unused_5708_ = lean_ctor_get(v_fst_5536_, 0);
lean_dec(v_unused_5708_);
v___x_5655_ = v_fst_5536_;
v_isShared_5656_ = v_isSharedCheck_5705_;
goto v_resetjp_5654_;
}
else
{
lean_dec(v_fst_5536_);
v___x_5655_ = lean_box(0);
v_isShared_5656_ = v_isSharedCheck_5705_;
goto v_resetjp_5654_;
}
v_resetjp_5654_:
{
lean_object* v_array_5657_; lean_object* v_start_5658_; lean_object* v_stop_5659_; lean_object* v___x_5660_; lean_object* v___x_5661_; lean_object* v___x_5663_; 
v_array_5657_ = lean_ctor_get(v_fst_5532_, 0);
v_start_5658_ = lean_ctor_get(v_fst_5532_, 1);
v_stop_5659_ = lean_ctor_get(v_fst_5532_, 2);
v___x_5660_ = lean_array_fget(v_array_5629_, v_start_5630_);
v___x_5661_ = lean_nat_add(v_start_5630_, v___x_5576_);
lean_dec(v_start_5630_);
if (v_isShared_5656_ == 0)
{
lean_ctor_set(v___x_5655_, 1, v___x_5661_);
v___x_5663_ = v___x_5655_;
goto v_reusejp_5662_;
}
else
{
lean_object* v_reuseFailAlloc_5704_; 
v_reuseFailAlloc_5704_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_5704_, 0, v_array_5629_);
lean_ctor_set(v_reuseFailAlloc_5704_, 1, v___x_5661_);
lean_ctor_set(v_reuseFailAlloc_5704_, 2, v_stop_5631_);
v___x_5663_ = v_reuseFailAlloc_5704_;
goto v_reusejp_5662_;
}
v_reusejp_5662_:
{
uint8_t v___x_5664_; 
v___x_5664_ = lean_nat_dec_lt(v_start_5658_, v_stop_5659_);
if (v___x_5664_ == 0)
{
lean_object* v___x_5666_; 
lean_dec(v___x_5660_);
lean_dec(v___x_5632_);
lean_dec(v___x_5604_);
lean_dec(v___x_5575_);
if (v_isShared_5547_ == 0)
{
lean_ctor_set(v___x_5546_, 1, v___x_5579_);
lean_ctor_set(v___x_5546_, 0, v___x_5607_);
v___x_5666_ = v___x_5546_;
goto v_reusejp_5665_;
}
else
{
lean_object* v_reuseFailAlloc_5681_; 
v_reuseFailAlloc_5681_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5681_, 0, v___x_5607_);
lean_ctor_set(v_reuseFailAlloc_5681_, 1, v___x_5579_);
v___x_5666_ = v_reuseFailAlloc_5681_;
goto v_reusejp_5665_;
}
v_reusejp_5665_:
{
lean_object* v___x_5668_; 
if (v_isShared_5543_ == 0)
{
lean_ctor_set(v___x_5542_, 1, v___x_5666_);
lean_ctor_set(v___x_5542_, 0, v___x_5635_);
v___x_5668_ = v___x_5542_;
goto v_reusejp_5667_;
}
else
{
lean_object* v_reuseFailAlloc_5680_; 
v_reuseFailAlloc_5680_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5680_, 0, v___x_5635_);
lean_ctor_set(v_reuseFailAlloc_5680_, 1, v___x_5666_);
v___x_5668_ = v_reuseFailAlloc_5680_;
goto v_reusejp_5667_;
}
v_reusejp_5667_:
{
lean_object* v___x_5670_; 
if (v_isShared_5539_ == 0)
{
lean_ctor_set(v___x_5538_, 1, v___x_5668_);
lean_ctor_set(v___x_5538_, 0, v___x_5663_);
v___x_5670_ = v___x_5538_;
goto v_reusejp_5669_;
}
else
{
lean_object* v_reuseFailAlloc_5679_; 
v_reuseFailAlloc_5679_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5679_, 0, v___x_5663_);
lean_ctor_set(v_reuseFailAlloc_5679_, 1, v___x_5668_);
v___x_5670_ = v_reuseFailAlloc_5679_;
goto v_reusejp_5669_;
}
v_reusejp_5669_:
{
lean_object* v___x_5672_; 
if (v_isShared_5535_ == 0)
{
lean_ctor_set(v___x_5534_, 1, v___x_5670_);
v___x_5672_ = v___x_5534_;
goto v_reusejp_5671_;
}
else
{
lean_object* v_reuseFailAlloc_5678_; 
v_reuseFailAlloc_5678_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5678_, 0, v_fst_5532_);
lean_ctor_set(v_reuseFailAlloc_5678_, 1, v___x_5670_);
v___x_5672_ = v_reuseFailAlloc_5678_;
goto v_reusejp_5671_;
}
v_reusejp_5671_:
{
lean_object* v___x_5674_; 
if (v_isShared_5531_ == 0)
{
lean_ctor_set(v___x_5530_, 1, v___x_5672_);
v___x_5674_ = v___x_5530_;
goto v_reusejp_5673_;
}
else
{
lean_object* v_reuseFailAlloc_5677_; 
v_reuseFailAlloc_5677_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5677_, 0, v_fst_5528_);
lean_ctor_set(v_reuseFailAlloc_5677_, 1, v___x_5672_);
v___x_5674_ = v_reuseFailAlloc_5677_;
goto v_reusejp_5673_;
}
v_reusejp_5673_:
{
lean_object* v___x_5675_; lean_object* v___f_5676_; 
v___x_5675_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_5675_, 0, v___x_5674_);
v___f_5676_ = lean_alloc_closure((void*)(l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__15___redArg___lam__0___boxed), 6, 1);
lean_closure_set(v___f_5676_, 0, v___x_5675_);
v___y_5498_ = v___f_5676_;
goto v___jp_5497_;
}
}
}
}
}
}
else
{
lean_object* v___x_5683_; uint8_t v_isShared_5684_; uint8_t v_isSharedCheck_5700_; 
lean_inc(v_stop_5659_);
lean_inc(v_start_5658_);
lean_inc_ref(v_array_5657_);
lean_del_object(v___x_5546_);
lean_del_object(v___x_5542_);
lean_del_object(v___x_5538_);
lean_del_object(v___x_5534_);
lean_del_object(v___x_5530_);
v_isSharedCheck_5700_ = !lean_is_exclusive(v_fst_5532_);
if (v_isSharedCheck_5700_ == 0)
{
lean_object* v_unused_5701_; lean_object* v_unused_5702_; lean_object* v_unused_5703_; 
v_unused_5701_ = lean_ctor_get(v_fst_5532_, 2);
lean_dec(v_unused_5701_);
v_unused_5702_ = lean_ctor_get(v_fst_5532_, 1);
lean_dec(v_unused_5702_);
v_unused_5703_ = lean_ctor_get(v_fst_5532_, 0);
lean_dec(v_unused_5703_);
v___x_5683_ = v_fst_5532_;
v_isShared_5684_ = v_isSharedCheck_5700_;
goto v_resetjp_5682_;
}
else
{
lean_dec(v_fst_5532_);
v___x_5683_ = lean_box(0);
v_isShared_5684_ = v_isSharedCheck_5700_;
goto v_resetjp_5682_;
}
v_resetjp_5682_:
{
lean_object* v_numOverlaps_5685_; lean_object* v___x_5686_; uint8_t v___x_5687_; 
v_numOverlaps_5685_ = lean_ctor_get(v___x_5660_, 1);
v___x_5686_ = lean_unsigned_to_nat(0u);
v___x_5687_ = lean_nat_dec_eq(v_numOverlaps_5685_, v___x_5686_);
if (v___x_5687_ == 0)
{
lean_object* v___x_5688_; lean_object* v___x_5689_; 
lean_del_object(v___x_5683_);
lean_dec_ref(v___x_5663_);
lean_dec(v___x_5660_);
lean_dec(v_stop_5659_);
lean_dec(v_start_5658_);
lean_dec_ref(v_array_5657_);
lean_dec_ref(v___x_5635_);
lean_dec(v___x_5632_);
lean_dec_ref(v___x_5607_);
lean_dec(v___x_5604_);
lean_dec_ref(v___x_5579_);
lean_dec(v___x_5575_);
lean_dec(v_fst_5528_);
v___x_5688_ = lean_obj_once(&l_Lean_Meta_MatcherApp_transform___redArg___lam__46___closed__1, &l_Lean_Meta_MatcherApp_transform___redArg___lam__46___closed__1_once, _init_l_Lean_Meta_MatcherApp_transform___redArg___lam__46___closed__1);
v___x_5689_ = lean_alloc_closure((void*)(l_panic___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__13___boxed), 6, 1);
lean_closure_set(v___x_5689_, 0, v___x_5688_);
v___y_5498_ = v___x_5689_;
goto v___jp_5497_;
}
else
{
uint8_t v___x_5690_; lean_object* v___x_5691_; lean_object* v___x_5692_; lean_object* v___x_5693_; lean_object* v___f_5694_; lean_object* v___x_5695_; lean_object* v___x_5697_; 
v___x_5690_ = 0;
v___x_5691_ = lean_array_fget_borrowed(v_array_5657_, v_start_5658_);
v___x_5692_ = lean_box(v___x_5690_);
v___x_5693_ = lean_box(v_useSplitter_5487_);
lean_inc(v_numDiscrEqs_5489_);
lean_inc(v_extraEqualities_5488_);
lean_inc(v___x_5691_);
lean_inc(v_a_5490_);
lean_inc_ref(v_onAlt_5486_);
v___f_5694_ = lean_alloc_closure((void*)(l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__15___redArg___lam__3___boxed), 17, 10);
lean_closure_set(v___f_5694_, 0, v___x_5632_);
lean_closure_set(v___f_5694_, 1, v_onAlt_5486_);
lean_closure_set(v___f_5694_, 2, v_a_5490_);
lean_closure_set(v___f_5694_, 3, v___x_5692_);
lean_closure_set(v___f_5694_, 4, v___x_5693_);
lean_closure_set(v___f_5694_, 5, v___x_5691_);
lean_closure_set(v___f_5694_, 6, v_extraEqualities_5488_);
lean_closure_set(v___f_5694_, 7, v_numDiscrEqs_5489_);
lean_closure_set(v___f_5694_, 8, v___x_5575_);
lean_closure_set(v___f_5694_, 9, v___x_5576_);
v___x_5695_ = lean_nat_add(v_start_5658_, v___x_5576_);
lean_dec(v_start_5658_);
if (v_isShared_5684_ == 0)
{
lean_ctor_set(v___x_5683_, 1, v___x_5695_);
v___x_5697_ = v___x_5683_;
goto v_reusejp_5696_;
}
else
{
lean_object* v_reuseFailAlloc_5699_; 
v_reuseFailAlloc_5699_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_5699_, 0, v_array_5657_);
lean_ctor_set(v_reuseFailAlloc_5699_, 1, v___x_5695_);
lean_ctor_set(v_reuseFailAlloc_5699_, 2, v_stop_5659_);
v___x_5697_ = v_reuseFailAlloc_5699_;
goto v_reusejp_5696_;
}
v_reusejp_5696_:
{
lean_object* v___f_5698_; 
v___f_5698_ = lean_alloc_closure((void*)(l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__15___redArg___lam__4___boxed), 14, 9);
lean_closure_set(v___f_5698_, 0, v___x_5604_);
lean_closure_set(v___f_5698_, 1, v___x_5660_);
lean_closure_set(v___f_5698_, 2, v___f_5694_);
lean_closure_set(v___f_5698_, 3, v_fst_5528_);
lean_closure_set(v___f_5698_, 4, v___x_5607_);
lean_closure_set(v___f_5698_, 5, v___x_5579_);
lean_closure_set(v___f_5698_, 6, v___x_5635_);
lean_closure_set(v___f_5698_, 7, v___x_5663_);
lean_closure_set(v___f_5698_, 8, v___x_5697_);
v___y_5498_ = v___f_5698_;
goto v___jp_5497_;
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
v___jp_5497_:
{
lean_object* v___x_5499_; 
lean_inc(v___y_5495_);
lean_inc_ref(v___y_5494_);
lean_inc(v___y_5493_);
lean_inc_ref(v___y_5492_);
v___x_5499_ = lean_apply_5(v___y_5498_, v___y_5492_, v___y_5493_, v___y_5494_, v___y_5495_, lean_box(0));
if (lean_ptr_tag(v___x_5499_) == 0)
{
lean_object* v_a_5500_; lean_object* v___x_5502_; uint8_t v_isShared_5503_; uint8_t v_isSharedCheck_5512_; 
v_a_5500_ = lean_ctor_get(v___x_5499_, 0);
v_isSharedCheck_5512_ = !lean_is_exclusive(v___x_5499_);
if (v_isSharedCheck_5512_ == 0)
{
v___x_5502_ = v___x_5499_;
v_isShared_5503_ = v_isSharedCheck_5512_;
goto v_resetjp_5501_;
}
else
{
lean_inc(v_a_5500_);
lean_dec(v___x_5499_);
v___x_5502_ = lean_box(0);
v_isShared_5503_ = v_isSharedCheck_5512_;
goto v_resetjp_5501_;
}
v_resetjp_5501_:
{
if (lean_obj_tag(v_a_5500_) == 0)
{
lean_object* v_a_5504_; lean_object* v___x_5506_; 
lean_dec(v_a_5490_);
lean_dec(v_numDiscrEqs_5489_);
lean_dec(v_extraEqualities_5488_);
lean_dec_ref(v_onAlt_5486_);
v_a_5504_ = lean_ctor_get(v_a_5500_, 0);
lean_inc(v_a_5504_);
lean_dec_ref_known(v_a_5500_, 1);
if (v_isShared_5503_ == 0)
{
lean_ctor_set(v___x_5502_, 0, v_a_5504_);
v___x_5506_ = v___x_5502_;
goto v_reusejp_5505_;
}
else
{
lean_object* v_reuseFailAlloc_5507_; 
v_reuseFailAlloc_5507_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5507_, 0, v_a_5504_);
v___x_5506_ = v_reuseFailAlloc_5507_;
goto v_reusejp_5505_;
}
v_reusejp_5505_:
{
return v___x_5506_;
}
}
else
{
lean_object* v_a_5508_; lean_object* v___x_5509_; lean_object* v___x_5510_; 
lean_del_object(v___x_5502_);
v_a_5508_ = lean_ctor_get(v_a_5500_, 0);
lean_inc(v_a_5508_);
lean_dec_ref_known(v_a_5500_, 1);
v___x_5509_ = lean_unsigned_to_nat(1u);
v___x_5510_ = lean_nat_add(v_a_5490_, v___x_5509_);
lean_dec(v_a_5490_);
v_a_5490_ = v___x_5510_;
v_b_5491_ = v_a_5508_;
goto _start;
}
}
}
else
{
lean_object* v_a_5513_; lean_object* v___x_5515_; uint8_t v_isShared_5516_; uint8_t v_isSharedCheck_5520_; 
lean_dec(v_a_5490_);
lean_dec(v_numDiscrEqs_5489_);
lean_dec(v_extraEqualities_5488_);
lean_dec_ref(v_onAlt_5486_);
v_a_5513_ = lean_ctor_get(v___x_5499_, 0);
v_isSharedCheck_5520_ = !lean_is_exclusive(v___x_5499_);
if (v_isSharedCheck_5520_ == 0)
{
v___x_5515_ = v___x_5499_;
v_isShared_5516_ = v_isSharedCheck_5520_;
goto v_resetjp_5514_;
}
else
{
lean_inc(v_a_5513_);
lean_dec(v___x_5499_);
v___x_5515_ = lean_box(0);
v_isShared_5516_ = v_isSharedCheck_5520_;
goto v_resetjp_5514_;
}
v_resetjp_5514_:
{
lean_object* v___x_5518_; 
if (v_isShared_5516_ == 0)
{
v___x_5518_ = v___x_5515_;
goto v_reusejp_5517_;
}
else
{
lean_object* v_reuseFailAlloc_5519_; 
v_reuseFailAlloc_5519_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5519_, 0, v_a_5513_);
v___x_5518_ = v_reuseFailAlloc_5519_;
goto v_reusejp_5517_;
}
v_reusejp_5517_:
{
return v___x_5518_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__15___redArg___boxed(lean_object* v_upperBound_5734_, lean_object* v_onAlt_5735_, lean_object* v_useSplitter_5736_, lean_object* v_extraEqualities_5737_, lean_object* v_numDiscrEqs_5738_, lean_object* v_a_5739_, lean_object* v_b_5740_, lean_object* v___y_5741_, lean_object* v___y_5742_, lean_object* v___y_5743_, lean_object* v___y_5744_, lean_object* v___y_5745_){
_start:
{
uint8_t v_useSplitter_boxed_5746_; lean_object* v_res_5747_; 
v_useSplitter_boxed_5746_ = lean_unbox(v_useSplitter_5736_);
v_res_5747_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__15___redArg(v_upperBound_5734_, v_onAlt_5735_, v_useSplitter_boxed_5746_, v_extraEqualities_5737_, v_numDiscrEqs_5738_, v_a_5739_, v_b_5740_, v___y_5741_, v___y_5742_, v___y_5743_, v___y_5744_);
lean_dec(v___y_5744_);
lean_dec_ref(v___y_5743_);
lean_dec(v___y_5742_);
lean_dec_ref(v___y_5741_);
lean_dec(v_upperBound_5734_);
return v_res_5747_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__8(uint8_t v_addEqualities_5748_, uint8_t v_isCasesOn_5749_, lean_object* v_as_5750_, size_t v_sz_5751_, size_t v_i_5752_, lean_object* v_b_5753_, lean_object* v___y_5754_, lean_object* v___y_5755_, lean_object* v___y_5756_, lean_object* v___y_5757_){
_start:
{
lean_object* v_a_5760_; uint8_t v___x_5764_; 
v___x_5764_ = lean_usize_dec_lt(v_i_5752_, v_sz_5751_);
if (v___x_5764_ == 0)
{
lean_object* v___x_5765_; 
v___x_5765_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_5765_, 0, v_b_5753_);
return v___x_5765_;
}
else
{
lean_object* v_snd_5766_; lean_object* v_snd_5767_; lean_object* v_snd_5768_; lean_object* v_snd_5769_; lean_object* v_fst_5770_; lean_object* v___x_5772_; uint8_t v_isShared_5773_; uint8_t v_isSharedCheck_5919_; 
v_snd_5766_ = lean_ctor_get(v_b_5753_, 1);
lean_inc(v_snd_5766_);
v_snd_5767_ = lean_ctor_get(v_snd_5766_, 1);
lean_inc(v_snd_5767_);
v_snd_5768_ = lean_ctor_get(v_snd_5767_, 1);
lean_inc(v_snd_5768_);
v_snd_5769_ = lean_ctor_get(v_snd_5768_, 1);
lean_inc(v_snd_5769_);
v_fst_5770_ = lean_ctor_get(v_b_5753_, 0);
v_isSharedCheck_5919_ = !lean_is_exclusive(v_b_5753_);
if (v_isSharedCheck_5919_ == 0)
{
lean_object* v_unused_5920_; 
v_unused_5920_ = lean_ctor_get(v_b_5753_, 1);
lean_dec(v_unused_5920_);
v___x_5772_ = v_b_5753_;
v_isShared_5773_ = v_isSharedCheck_5919_;
goto v_resetjp_5771_;
}
else
{
lean_inc(v_fst_5770_);
lean_dec(v_b_5753_);
v___x_5772_ = lean_box(0);
v_isShared_5773_ = v_isSharedCheck_5919_;
goto v_resetjp_5771_;
}
v_resetjp_5771_:
{
lean_object* v_fst_5774_; lean_object* v___x_5776_; uint8_t v_isShared_5777_; uint8_t v_isSharedCheck_5917_; 
v_fst_5774_ = lean_ctor_get(v_snd_5766_, 0);
v_isSharedCheck_5917_ = !lean_is_exclusive(v_snd_5766_);
if (v_isSharedCheck_5917_ == 0)
{
lean_object* v_unused_5918_; 
v_unused_5918_ = lean_ctor_get(v_snd_5766_, 1);
lean_dec(v_unused_5918_);
v___x_5776_ = v_snd_5766_;
v_isShared_5777_ = v_isSharedCheck_5917_;
goto v_resetjp_5775_;
}
else
{
lean_inc(v_fst_5774_);
lean_dec(v_snd_5766_);
v___x_5776_ = lean_box(0);
v_isShared_5777_ = v_isSharedCheck_5917_;
goto v_resetjp_5775_;
}
v_resetjp_5775_:
{
lean_object* v_fst_5778_; lean_object* v___x_5780_; uint8_t v_isShared_5781_; uint8_t v_isSharedCheck_5915_; 
v_fst_5778_ = lean_ctor_get(v_snd_5767_, 0);
v_isSharedCheck_5915_ = !lean_is_exclusive(v_snd_5767_);
if (v_isSharedCheck_5915_ == 0)
{
lean_object* v_unused_5916_; 
v_unused_5916_ = lean_ctor_get(v_snd_5767_, 1);
lean_dec(v_unused_5916_);
v___x_5780_ = v_snd_5767_;
v_isShared_5781_ = v_isSharedCheck_5915_;
goto v_resetjp_5779_;
}
else
{
lean_inc(v_fst_5778_);
lean_dec(v_snd_5767_);
v___x_5780_ = lean_box(0);
v_isShared_5781_ = v_isSharedCheck_5915_;
goto v_resetjp_5779_;
}
v_resetjp_5779_:
{
lean_object* v_fst_5782_; lean_object* v___x_5784_; uint8_t v_isShared_5785_; uint8_t v_isSharedCheck_5913_; 
v_fst_5782_ = lean_ctor_get(v_snd_5768_, 0);
v_isSharedCheck_5913_ = !lean_is_exclusive(v_snd_5768_);
if (v_isSharedCheck_5913_ == 0)
{
lean_object* v_unused_5914_; 
v_unused_5914_ = lean_ctor_get(v_snd_5768_, 1);
lean_dec(v_unused_5914_);
v___x_5784_ = v_snd_5768_;
v_isShared_5785_ = v_isSharedCheck_5913_;
goto v_resetjp_5783_;
}
else
{
lean_inc(v_fst_5782_);
lean_dec(v_snd_5768_);
v___x_5784_ = lean_box(0);
v_isShared_5785_ = v_isSharedCheck_5913_;
goto v_resetjp_5783_;
}
v_resetjp_5783_:
{
lean_object* v_array_5786_; lean_object* v_start_5787_; lean_object* v_stop_5788_; uint8_t v___x_5789_; 
v_array_5786_ = lean_ctor_get(v_snd_5769_, 0);
v_start_5787_ = lean_ctor_get(v_snd_5769_, 1);
v_stop_5788_ = lean_ctor_get(v_snd_5769_, 2);
v___x_5789_ = lean_nat_dec_lt(v_start_5787_, v_stop_5788_);
if (v___x_5789_ == 0)
{
lean_object* v___x_5791_; 
if (v_isShared_5785_ == 0)
{
v___x_5791_ = v___x_5784_;
goto v_reusejp_5790_;
}
else
{
lean_object* v_reuseFailAlloc_5802_; 
v_reuseFailAlloc_5802_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5802_, 0, v_fst_5782_);
lean_ctor_set(v_reuseFailAlloc_5802_, 1, v_snd_5769_);
v___x_5791_ = v_reuseFailAlloc_5802_;
goto v_reusejp_5790_;
}
v_reusejp_5790_:
{
lean_object* v___x_5793_; 
if (v_isShared_5781_ == 0)
{
lean_ctor_set(v___x_5780_, 1, v___x_5791_);
v___x_5793_ = v___x_5780_;
goto v_reusejp_5792_;
}
else
{
lean_object* v_reuseFailAlloc_5801_; 
v_reuseFailAlloc_5801_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5801_, 0, v_fst_5778_);
lean_ctor_set(v_reuseFailAlloc_5801_, 1, v___x_5791_);
v___x_5793_ = v_reuseFailAlloc_5801_;
goto v_reusejp_5792_;
}
v_reusejp_5792_:
{
lean_object* v___x_5795_; 
if (v_isShared_5777_ == 0)
{
lean_ctor_set(v___x_5776_, 1, v___x_5793_);
v___x_5795_ = v___x_5776_;
goto v_reusejp_5794_;
}
else
{
lean_object* v_reuseFailAlloc_5800_; 
v_reuseFailAlloc_5800_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5800_, 0, v_fst_5774_);
lean_ctor_set(v_reuseFailAlloc_5800_, 1, v___x_5793_);
v___x_5795_ = v_reuseFailAlloc_5800_;
goto v_reusejp_5794_;
}
v_reusejp_5794_:
{
lean_object* v___x_5797_; 
if (v_isShared_5773_ == 0)
{
lean_ctor_set(v___x_5772_, 1, v___x_5795_);
v___x_5797_ = v___x_5772_;
goto v_reusejp_5796_;
}
else
{
lean_object* v_reuseFailAlloc_5799_; 
v_reuseFailAlloc_5799_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5799_, 0, v_fst_5770_);
lean_ctor_set(v_reuseFailAlloc_5799_, 1, v___x_5795_);
v___x_5797_ = v_reuseFailAlloc_5799_;
goto v_reusejp_5796_;
}
v_reusejp_5796_:
{
lean_object* v___x_5798_; 
v___x_5798_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_5798_, 0, v___x_5797_);
return v___x_5798_;
}
}
}
}
}
else
{
lean_object* v___x_5804_; uint8_t v_isShared_5805_; uint8_t v_isSharedCheck_5909_; 
lean_inc(v_stop_5788_);
lean_inc(v_start_5787_);
lean_inc_ref(v_array_5786_);
v_isSharedCheck_5909_ = !lean_is_exclusive(v_snd_5769_);
if (v_isSharedCheck_5909_ == 0)
{
lean_object* v_unused_5910_; lean_object* v_unused_5911_; lean_object* v_unused_5912_; 
v_unused_5910_ = lean_ctor_get(v_snd_5769_, 2);
lean_dec(v_unused_5910_);
v_unused_5911_ = lean_ctor_get(v_snd_5769_, 1);
lean_dec(v_unused_5911_);
v_unused_5912_ = lean_ctor_get(v_snd_5769_, 0);
lean_dec(v_unused_5912_);
v___x_5804_ = v_snd_5769_;
v_isShared_5805_ = v_isSharedCheck_5909_;
goto v_resetjp_5803_;
}
else
{
lean_dec(v_snd_5769_);
v___x_5804_ = lean_box(0);
v_isShared_5805_ = v_isSharedCheck_5909_;
goto v_resetjp_5803_;
}
v_resetjp_5803_:
{
lean_object* v_array_5806_; lean_object* v_start_5807_; lean_object* v_stop_5808_; lean_object* v___x_5809_; lean_object* v___x_5810_; lean_object* v___x_5811_; lean_object* v___x_5813_; 
v_array_5806_ = lean_ctor_get(v_fst_5782_, 0);
v_start_5807_ = lean_ctor_get(v_fst_5782_, 1);
v_stop_5808_ = lean_ctor_get(v_fst_5782_, 2);
v___x_5809_ = lean_array_fget(v_array_5786_, v_start_5787_);
v___x_5810_ = lean_unsigned_to_nat(1u);
v___x_5811_ = lean_nat_add(v_start_5787_, v___x_5810_);
lean_dec(v_start_5787_);
if (v_isShared_5805_ == 0)
{
lean_ctor_set(v___x_5804_, 1, v___x_5811_);
v___x_5813_ = v___x_5804_;
goto v_reusejp_5812_;
}
else
{
lean_object* v_reuseFailAlloc_5908_; 
v_reuseFailAlloc_5908_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_5908_, 0, v_array_5786_);
lean_ctor_set(v_reuseFailAlloc_5908_, 1, v___x_5811_);
lean_ctor_set(v_reuseFailAlloc_5908_, 2, v_stop_5788_);
v___x_5813_ = v_reuseFailAlloc_5908_;
goto v_reusejp_5812_;
}
v_reusejp_5812_:
{
uint8_t v___x_5814_; 
v___x_5814_ = lean_nat_dec_lt(v_start_5807_, v_stop_5808_);
if (v___x_5814_ == 0)
{
lean_object* v___x_5816_; 
lean_dec(v___x_5809_);
if (v_isShared_5785_ == 0)
{
lean_ctor_set(v___x_5784_, 1, v___x_5813_);
v___x_5816_ = v___x_5784_;
goto v_reusejp_5815_;
}
else
{
lean_object* v_reuseFailAlloc_5827_; 
v_reuseFailAlloc_5827_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5827_, 0, v_fst_5782_);
lean_ctor_set(v_reuseFailAlloc_5827_, 1, v___x_5813_);
v___x_5816_ = v_reuseFailAlloc_5827_;
goto v_reusejp_5815_;
}
v_reusejp_5815_:
{
lean_object* v___x_5818_; 
if (v_isShared_5781_ == 0)
{
lean_ctor_set(v___x_5780_, 1, v___x_5816_);
v___x_5818_ = v___x_5780_;
goto v_reusejp_5817_;
}
else
{
lean_object* v_reuseFailAlloc_5826_; 
v_reuseFailAlloc_5826_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5826_, 0, v_fst_5778_);
lean_ctor_set(v_reuseFailAlloc_5826_, 1, v___x_5816_);
v___x_5818_ = v_reuseFailAlloc_5826_;
goto v_reusejp_5817_;
}
v_reusejp_5817_:
{
lean_object* v___x_5820_; 
if (v_isShared_5777_ == 0)
{
lean_ctor_set(v___x_5776_, 1, v___x_5818_);
v___x_5820_ = v___x_5776_;
goto v_reusejp_5819_;
}
else
{
lean_object* v_reuseFailAlloc_5825_; 
v_reuseFailAlloc_5825_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5825_, 0, v_fst_5774_);
lean_ctor_set(v_reuseFailAlloc_5825_, 1, v___x_5818_);
v___x_5820_ = v_reuseFailAlloc_5825_;
goto v_reusejp_5819_;
}
v_reusejp_5819_:
{
lean_object* v___x_5822_; 
if (v_isShared_5773_ == 0)
{
lean_ctor_set(v___x_5772_, 1, v___x_5820_);
v___x_5822_ = v___x_5772_;
goto v_reusejp_5821_;
}
else
{
lean_object* v_reuseFailAlloc_5824_; 
v_reuseFailAlloc_5824_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5824_, 0, v_fst_5770_);
lean_ctor_set(v_reuseFailAlloc_5824_, 1, v___x_5820_);
v___x_5822_ = v_reuseFailAlloc_5824_;
goto v_reusejp_5821_;
}
v_reusejp_5821_:
{
lean_object* v___x_5823_; 
v___x_5823_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_5823_, 0, v___x_5822_);
return v___x_5823_;
}
}
}
}
}
else
{
lean_object* v___x_5829_; uint8_t v_isShared_5830_; uint8_t v_isSharedCheck_5904_; 
lean_inc(v_stop_5808_);
lean_inc(v_start_5807_);
lean_inc_ref(v_array_5806_);
v_isSharedCheck_5904_ = !lean_is_exclusive(v_fst_5782_);
if (v_isSharedCheck_5904_ == 0)
{
lean_object* v_unused_5905_; lean_object* v_unused_5906_; lean_object* v_unused_5907_; 
v_unused_5905_ = lean_ctor_get(v_fst_5782_, 2);
lean_dec(v_unused_5905_);
v_unused_5906_ = lean_ctor_get(v_fst_5782_, 1);
lean_dec(v_unused_5906_);
v_unused_5907_ = lean_ctor_get(v_fst_5782_, 0);
lean_dec(v_unused_5907_);
v___x_5829_ = v_fst_5782_;
v_isShared_5830_ = v_isSharedCheck_5904_;
goto v_resetjp_5828_;
}
else
{
lean_dec(v_fst_5782_);
v___x_5829_ = lean_box(0);
v_isShared_5830_ = v_isSharedCheck_5904_;
goto v_resetjp_5828_;
}
v_resetjp_5828_:
{
lean_object* v___x_5831_; lean_object* v___x_5832_; lean_object* v___x_5834_; 
v___x_5831_ = lean_array_fget(v_array_5806_, v_start_5807_);
v___x_5832_ = lean_nat_add(v_start_5807_, v___x_5810_);
lean_dec(v_start_5807_);
if (v_isShared_5830_ == 0)
{
lean_ctor_set(v___x_5829_, 1, v___x_5832_);
v___x_5834_ = v___x_5829_;
goto v_reusejp_5833_;
}
else
{
lean_object* v_reuseFailAlloc_5903_; 
v_reuseFailAlloc_5903_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_5903_, 0, v_array_5806_);
lean_ctor_set(v_reuseFailAlloc_5903_, 1, v___x_5832_);
lean_ctor_set(v_reuseFailAlloc_5903_, 2, v_stop_5808_);
v___x_5834_ = v_reuseFailAlloc_5903_;
goto v_reusejp_5833_;
}
v_reusejp_5833_:
{
if (v_addEqualities_5748_ == 0)
{
lean_dec(v___x_5831_);
goto v___jp_5835_;
}
else
{
if (!lean_is_scalar(v___x_5809_))
{
lean_dec(v___x_5831_);
goto v___jp_5835_;
}
else
{
lean_object* v_a_5851_; lean_object* v___x_5852_; 
lean_del_object(v___x_5784_);
lean_del_object(v___x_5780_);
lean_del_object(v___x_5776_);
lean_del_object(v___x_5772_);
v_a_5851_ = lean_array_uget_borrowed(v_as_5750_, v_i_5752_);
lean_inc(v_a_5851_);
v___x_5852_ = l_Lean_Meta_isProof(v_a_5851_, v___y_5754_, v___y_5755_, v___y_5756_, v___y_5757_);
if (lean_ptr_tag(v___x_5852_) == 0)
{
lean_object* v_a_5853_; 
v_a_5853_ = lean_ctor_get(v___x_5852_, 0);
lean_inc(v_a_5853_);
lean_dec_ref_known(v___x_5852_, 1);
if (v_isCasesOn_5749_ == 0)
{
goto v___jp_5885_;
}
else
{
uint8_t v___x_5894_; 
v___x_5894_ = l_Lean_Expr_isFVar(v___x_5831_);
if (v___x_5894_ == 0)
{
goto v___jp_5885_;
}
else
{
lean_dec(v_a_5853_);
goto v___jp_5854_;
}
}
v___jp_5854_:
{
lean_object* v___x_5855_; 
lean_inc(v_a_5851_);
v___x_5855_ = l_Lean_Meta_mkEqHEq(v___x_5831_, v_a_5851_, v___y_5754_, v___y_5755_, v___y_5756_, v___y_5757_);
if (lean_ptr_tag(v___x_5855_) == 0)
{
lean_object* v_a_5856_; lean_object* v___x_5857_; 
v_a_5856_ = lean_ctor_get(v___x_5855_, 0);
lean_inc_n(v_a_5856_, 2);
lean_dec_ref_known(v___x_5855_, 1);
v___x_5857_ = l_Lean_mkArrow(v_a_5856_, v_fst_5770_, v___y_5756_, v___y_5757_);
if (lean_ptr_tag(v___x_5857_) == 0)
{
lean_object* v_a_5858_; uint8_t v___x_5859_; lean_object* v___x_5860_; lean_object* v___x_5861_; lean_object* v___x_5862_; lean_object* v___x_5863_; lean_object* v___x_5864_; lean_object* v___x_5865_; lean_object* v___x_5866_; lean_object* v___x_5867_; lean_object* v___x_5868_; 
v_a_5858_ = lean_ctor_get(v___x_5857_, 0);
lean_inc(v_a_5858_);
lean_dec_ref_known(v___x_5857_, 1);
v___x_5859_ = l_Lean_Expr_isHEq(v_a_5856_);
lean_dec(v_a_5856_);
v___x_5860_ = lean_box(v___x_5859_);
v___x_5861_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_5861_, 0, v___x_5860_);
v___x_5862_ = lean_array_push(v_fst_5774_, v___x_5861_);
v___x_5863_ = ((lean_object*)(l_Lean_Meta_MatcherApp_transform___redArg___lam__9___closed__0));
v___x_5864_ = lean_array_push(v_fst_5778_, v___x_5863_);
v___x_5865_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5865_, 0, v___x_5834_);
lean_ctor_set(v___x_5865_, 1, v___x_5813_);
v___x_5866_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5866_, 0, v___x_5864_);
lean_ctor_set(v___x_5866_, 1, v___x_5865_);
v___x_5867_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5867_, 0, v___x_5862_);
lean_ctor_set(v___x_5867_, 1, v___x_5866_);
v___x_5868_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5868_, 0, v_a_5858_);
lean_ctor_set(v___x_5868_, 1, v___x_5867_);
v_a_5760_ = v___x_5868_;
goto v___jp_5759_;
}
else
{
lean_object* v_a_5869_; lean_object* v___x_5871_; uint8_t v_isShared_5872_; uint8_t v_isSharedCheck_5876_; 
lean_dec(v_a_5856_);
lean_dec_ref(v___x_5834_);
lean_dec_ref(v___x_5813_);
lean_dec(v_fst_5778_);
lean_dec(v_fst_5774_);
v_a_5869_ = lean_ctor_get(v___x_5857_, 0);
v_isSharedCheck_5876_ = !lean_is_exclusive(v___x_5857_);
if (v_isSharedCheck_5876_ == 0)
{
v___x_5871_ = v___x_5857_;
v_isShared_5872_ = v_isSharedCheck_5876_;
goto v_resetjp_5870_;
}
else
{
lean_inc(v_a_5869_);
lean_dec(v___x_5857_);
v___x_5871_ = lean_box(0);
v_isShared_5872_ = v_isSharedCheck_5876_;
goto v_resetjp_5870_;
}
v_resetjp_5870_:
{
lean_object* v___x_5874_; 
if (v_isShared_5872_ == 0)
{
v___x_5874_ = v___x_5871_;
goto v_reusejp_5873_;
}
else
{
lean_object* v_reuseFailAlloc_5875_; 
v_reuseFailAlloc_5875_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5875_, 0, v_a_5869_);
v___x_5874_ = v_reuseFailAlloc_5875_;
goto v_reusejp_5873_;
}
v_reusejp_5873_:
{
return v___x_5874_;
}
}
}
}
else
{
lean_object* v_a_5877_; lean_object* v___x_5879_; uint8_t v_isShared_5880_; uint8_t v_isSharedCheck_5884_; 
lean_dec_ref(v___x_5834_);
lean_dec_ref(v___x_5813_);
lean_dec(v_fst_5778_);
lean_dec(v_fst_5774_);
lean_dec(v_fst_5770_);
v_a_5877_ = lean_ctor_get(v___x_5855_, 0);
v_isSharedCheck_5884_ = !lean_is_exclusive(v___x_5855_);
if (v_isSharedCheck_5884_ == 0)
{
v___x_5879_ = v___x_5855_;
v_isShared_5880_ = v_isSharedCheck_5884_;
goto v_resetjp_5878_;
}
else
{
lean_inc(v_a_5877_);
lean_dec(v___x_5855_);
v___x_5879_ = lean_box(0);
v_isShared_5880_ = v_isSharedCheck_5884_;
goto v_resetjp_5878_;
}
v_resetjp_5878_:
{
lean_object* v___x_5882_; 
if (v_isShared_5880_ == 0)
{
v___x_5882_ = v___x_5879_;
goto v_reusejp_5881_;
}
else
{
lean_object* v_reuseFailAlloc_5883_; 
v_reuseFailAlloc_5883_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5883_, 0, v_a_5877_);
v___x_5882_ = v_reuseFailAlloc_5883_;
goto v_reusejp_5881_;
}
v_reusejp_5881_:
{
return v___x_5882_;
}
}
}
}
v___jp_5885_:
{
uint8_t v___x_5886_; 
v___x_5886_ = lean_unbox(v_a_5853_);
lean_dec(v_a_5853_);
if (v___x_5886_ == 0)
{
goto v___jp_5854_;
}
else
{
lean_object* v___x_5887_; lean_object* v___x_5888_; lean_object* v___x_5889_; lean_object* v___x_5890_; lean_object* v___x_5891_; lean_object* v___x_5892_; lean_object* v___x_5893_; 
lean_dec(v___x_5831_);
v___x_5887_ = lean_box(0);
v___x_5888_ = lean_array_push(v_fst_5774_, v___x_5887_);
v___x_5889_ = lean_array_push(v_fst_5778_, v___x_5809_);
v___x_5890_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5890_, 0, v___x_5834_);
lean_ctor_set(v___x_5890_, 1, v___x_5813_);
v___x_5891_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5891_, 0, v___x_5889_);
lean_ctor_set(v___x_5891_, 1, v___x_5890_);
v___x_5892_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5892_, 0, v___x_5888_);
lean_ctor_set(v___x_5892_, 1, v___x_5891_);
v___x_5893_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5893_, 0, v_fst_5770_);
lean_ctor_set(v___x_5893_, 1, v___x_5892_);
v_a_5760_ = v___x_5893_;
goto v___jp_5759_;
}
}
}
else
{
lean_object* v_a_5895_; lean_object* v___x_5897_; uint8_t v_isShared_5898_; uint8_t v_isSharedCheck_5902_; 
lean_dec_ref(v___x_5834_);
lean_dec(v___x_5831_);
lean_dec_ref(v___x_5813_);
lean_dec(v_fst_5778_);
lean_dec(v_fst_5774_);
lean_dec(v_fst_5770_);
v_a_5895_ = lean_ctor_get(v___x_5852_, 0);
v_isSharedCheck_5902_ = !lean_is_exclusive(v___x_5852_);
if (v_isSharedCheck_5902_ == 0)
{
v___x_5897_ = v___x_5852_;
v_isShared_5898_ = v_isSharedCheck_5902_;
goto v_resetjp_5896_;
}
else
{
lean_inc(v_a_5895_);
lean_dec(v___x_5852_);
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
}
v___jp_5835_:
{
lean_object* v___x_5836_; lean_object* v___x_5837_; lean_object* v___x_5838_; lean_object* v___x_5840_; 
v___x_5836_ = lean_box(0);
v___x_5837_ = lean_array_push(v_fst_5774_, v___x_5836_);
v___x_5838_ = lean_array_push(v_fst_5778_, v___x_5809_);
if (v_isShared_5785_ == 0)
{
lean_ctor_set(v___x_5784_, 1, v___x_5813_);
lean_ctor_set(v___x_5784_, 0, v___x_5834_);
v___x_5840_ = v___x_5784_;
goto v_reusejp_5839_;
}
else
{
lean_object* v_reuseFailAlloc_5850_; 
v_reuseFailAlloc_5850_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5850_, 0, v___x_5834_);
lean_ctor_set(v_reuseFailAlloc_5850_, 1, v___x_5813_);
v___x_5840_ = v_reuseFailAlloc_5850_;
goto v_reusejp_5839_;
}
v_reusejp_5839_:
{
lean_object* v___x_5842_; 
if (v_isShared_5781_ == 0)
{
lean_ctor_set(v___x_5780_, 1, v___x_5840_);
lean_ctor_set(v___x_5780_, 0, v___x_5838_);
v___x_5842_ = v___x_5780_;
goto v_reusejp_5841_;
}
else
{
lean_object* v_reuseFailAlloc_5849_; 
v_reuseFailAlloc_5849_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5849_, 0, v___x_5838_);
lean_ctor_set(v_reuseFailAlloc_5849_, 1, v___x_5840_);
v___x_5842_ = v_reuseFailAlloc_5849_;
goto v_reusejp_5841_;
}
v_reusejp_5841_:
{
lean_object* v___x_5844_; 
if (v_isShared_5777_ == 0)
{
lean_ctor_set(v___x_5776_, 1, v___x_5842_);
lean_ctor_set(v___x_5776_, 0, v___x_5837_);
v___x_5844_ = v___x_5776_;
goto v_reusejp_5843_;
}
else
{
lean_object* v_reuseFailAlloc_5848_; 
v_reuseFailAlloc_5848_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5848_, 0, v___x_5837_);
lean_ctor_set(v_reuseFailAlloc_5848_, 1, v___x_5842_);
v___x_5844_ = v_reuseFailAlloc_5848_;
goto v_reusejp_5843_;
}
v_reusejp_5843_:
{
lean_object* v___x_5846_; 
if (v_isShared_5773_ == 0)
{
lean_ctor_set(v___x_5772_, 1, v___x_5844_);
v___x_5846_ = v___x_5772_;
goto v_reusejp_5845_;
}
else
{
lean_object* v_reuseFailAlloc_5847_; 
v_reuseFailAlloc_5847_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5847_, 0, v_fst_5770_);
lean_ctor_set(v_reuseFailAlloc_5847_, 1, v___x_5844_);
v___x_5846_ = v_reuseFailAlloc_5847_;
goto v_reusejp_5845_;
}
v_reusejp_5845_:
{
v_a_5760_ = v___x_5846_;
goto v___jp_5759_;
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
v___jp_5759_:
{
size_t v___x_5761_; size_t v___x_5762_; 
v___x_5761_ = ((size_t)1ULL);
v___x_5762_ = lean_usize_add(v_i_5752_, v___x_5761_);
v_i_5752_ = v___x_5762_;
v_b_5753_ = v_a_5760_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__8___boxed(lean_object* v_addEqualities_5921_, lean_object* v_isCasesOn_5922_, lean_object* v_as_5923_, lean_object* v_sz_5924_, lean_object* v_i_5925_, lean_object* v_b_5926_, lean_object* v___y_5927_, lean_object* v___y_5928_, lean_object* v___y_5929_, lean_object* v___y_5930_, lean_object* v___y_5931_){
_start:
{
uint8_t v_addEqualities_boxed_5932_; uint8_t v_isCasesOn_boxed_5933_; size_t v_sz_boxed_5934_; size_t v_i_boxed_5935_; lean_object* v_res_5936_; 
v_addEqualities_boxed_5932_ = lean_unbox(v_addEqualities_5921_);
v_isCasesOn_boxed_5933_ = lean_unbox(v_isCasesOn_5922_);
v_sz_boxed_5934_ = lean_unbox_usize(v_sz_5924_);
lean_dec(v_sz_5924_);
v_i_boxed_5935_ = lean_unbox_usize(v_i_5925_);
lean_dec(v_i_5925_);
v_res_5936_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__8(v_addEqualities_boxed_5932_, v_isCasesOn_boxed_5933_, v_as_5923_, v_sz_boxed_5934_, v_i_boxed_5935_, v_b_5926_, v___y_5927_, v___y_5928_, v___y_5929_, v___y_5930_);
lean_dec(v___y_5930_);
lean_dec_ref(v___y_5929_);
lean_dec(v___y_5928_);
lean_dec_ref(v___y_5927_);
lean_dec_ref(v_as_5923_);
return v_res_5936_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4___lam__3(lean_object* v_onMotive_5937_, lean_object* v_toMatcherInfo_5938_, lean_object* v_a_5939_, uint8_t v_addEqualities_5940_, uint8_t v_isCasesOn_5941_, size_t v___x_5942_, lean_object* v_discrs_5943_, lean_object* v_motiveArgs_5944_, lean_object* v_motiveBody_5945_, lean_object* v___y_5946_, lean_object* v___y_5947_, lean_object* v___y_5948_, lean_object* v___y_5949_){
_start:
{
lean_object* v___x_6043_; lean_object* v___x_6044_; uint8_t v___x_6045_; 
v___x_6043_ = lean_array_get_size(v_motiveArgs_5944_);
v___x_6044_ = lean_array_get_size(v_discrs_5943_);
v___x_6045_ = lean_nat_dec_eq(v___x_6043_, v___x_6044_);
if (v___x_6045_ == 0)
{
lean_object* v___x_6046_; lean_object* v___x_6047_; lean_object* v___x_6048_; lean_object* v___x_6049_; lean_object* v___x_6050_; lean_object* v___x_6051_; lean_object* v___x_6052_; lean_object* v___x_6053_; lean_object* v_a_6054_; lean_object* v___x_6056_; uint8_t v_isShared_6057_; uint8_t v_isSharedCheck_6061_; 
lean_dec_ref(v_motiveBody_5945_);
lean_dec_ref(v_motiveArgs_5944_);
lean_dec_ref(v_a_5939_);
lean_dec_ref(v_toMatcherInfo_5938_);
lean_dec_ref(v_onMotive_5937_);
v___x_6046_ = lean_obj_once(&l_Lean_Meta_MatcherApp_addArg___lam__0___closed__3, &l_Lean_Meta_MatcherApp_addArg___lam__0___closed__3_once, _init_l_Lean_Meta_MatcherApp_addArg___lam__0___closed__3);
v___x_6047_ = l_Nat_reprFast(v___x_6044_);
v___x_6048_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_6048_, 0, v___x_6047_);
v___x_6049_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_6049_, 0, v___x_6048_);
v___x_6050_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_6050_, 0, v___x_6046_);
lean_ctor_set(v___x_6050_, 1, v___x_6049_);
v___x_6051_ = lean_obj_once(&l_Lean_Meta_MatcherApp_addArg___lam__0___closed__5, &l_Lean_Meta_MatcherApp_addArg___lam__0___closed__5_once, _init_l_Lean_Meta_MatcherApp_addArg___lam__0___closed__5);
v___x_6052_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_6052_, 0, v___x_6050_);
lean_ctor_set(v___x_6052_, 1, v___x_6051_);
v___x_6053_ = l_Lean_throwError___at___00__private_Lean_Meta_Match_MatcherApp_Transform_0__Lean_Meta_MatcherApp_updateAlts_spec__0___redArg(v___x_6052_, v___y_5946_, v___y_5947_, v___y_5948_, v___y_5949_);
v_a_6054_ = lean_ctor_get(v___x_6053_, 0);
v_isSharedCheck_6061_ = !lean_is_exclusive(v___x_6053_);
if (v_isSharedCheck_6061_ == 0)
{
v___x_6056_ = v___x_6053_;
v_isShared_6057_ = v_isSharedCheck_6061_;
goto v_resetjp_6055_;
}
else
{
lean_inc(v_a_6054_);
lean_dec(v___x_6053_);
v___x_6056_ = lean_box(0);
v_isShared_6057_ = v_isSharedCheck_6061_;
goto v_resetjp_6055_;
}
v_resetjp_6055_:
{
lean_object* v___x_6059_; 
if (v_isShared_6057_ == 0)
{
v___x_6059_ = v___x_6056_;
goto v_reusejp_6058_;
}
else
{
lean_object* v_reuseFailAlloc_6060_; 
v_reuseFailAlloc_6060_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_6060_, 0, v_a_6054_);
v___x_6059_ = v_reuseFailAlloc_6060_;
goto v_reusejp_6058_;
}
v_reusejp_6058_:
{
return v___x_6059_;
}
}
}
else
{
goto v___jp_5951_;
}
v___jp_5951_:
{
lean_object* v___x_5952_; 
lean_inc(v___y_5949_);
lean_inc_ref(v___y_5948_);
lean_inc(v___y_5947_);
lean_inc_ref(v___y_5946_);
lean_inc_ref(v_motiveArgs_5944_);
v___x_5952_ = lean_apply_7(v_onMotive_5937_, v_motiveArgs_5944_, v_motiveBody_5945_, v___y_5946_, v___y_5947_, v___y_5948_, v___y_5949_, lean_box(0));
if (lean_ptr_tag(v___x_5952_) == 0)
{
lean_object* v_a_5953_; lean_object* v_discrInfos_5954_; lean_object* v___x_5955_; lean_object* v_addHEqualities_5956_; lean_object* v___x_5957_; lean_object* v___x_5958_; lean_object* v___x_5959_; lean_object* v___x_5960_; lean_object* v___x_5961_; lean_object* v___x_5962_; lean_object* v___x_5963_; lean_object* v___x_5964_; size_t v_sz_5965_; lean_object* v___x_5966_; 
v_a_5953_ = lean_ctor_get(v___x_5952_, 0);
lean_inc(v_a_5953_);
lean_dec_ref_known(v___x_5952_, 1);
v_discrInfos_5954_ = lean_ctor_get(v_toMatcherInfo_5938_, 4);
lean_inc_ref(v_discrInfos_5954_);
lean_dec_ref(v_toMatcherInfo_5938_);
v___x_5955_ = lean_unsigned_to_nat(0u);
v_addHEqualities_5956_ = ((lean_object*)(l_Lean_Meta_MatcherApp_transform___redArg___lam__16___closed__0));
v___x_5957_ = lean_array_get_size(v_a_5939_);
v___x_5958_ = l_Array_toSubarray___redArg(v_a_5939_, v___x_5955_, v___x_5957_);
v___x_5959_ = lean_array_get_size(v_discrInfos_5954_);
v___x_5960_ = l_Array_toSubarray___redArg(v_discrInfos_5954_, v___x_5955_, v___x_5959_);
v___x_5961_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5961_, 0, v___x_5958_);
lean_ctor_set(v___x_5961_, 1, v___x_5960_);
v___x_5962_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5962_, 0, v_addHEqualities_5956_);
lean_ctor_set(v___x_5962_, 1, v___x_5961_);
v___x_5963_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5963_, 0, v_addHEqualities_5956_);
lean_ctor_set(v___x_5963_, 1, v___x_5962_);
v___x_5964_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5964_, 0, v_a_5953_);
lean_ctor_set(v___x_5964_, 1, v___x_5963_);
v_sz_5965_ = lean_array_size(v_motiveArgs_5944_);
v___x_5966_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__8(v_addEqualities_5940_, v_isCasesOn_5941_, v_motiveArgs_5944_, v_sz_5965_, v___x_5942_, v___x_5964_, v___y_5946_, v___y_5947_, v___y_5948_, v___y_5949_);
if (lean_ptr_tag(v___x_5966_) == 0)
{
lean_object* v_a_5967_; lean_object* v_snd_5968_; lean_object* v_snd_5969_; lean_object* v_fst_5970_; lean_object* v___x_5972_; uint8_t v_isShared_5973_; uint8_t v_isSharedCheck_6025_; 
v_a_5967_ = lean_ctor_get(v___x_5966_, 0);
lean_inc(v_a_5967_);
lean_dec_ref_known(v___x_5966_, 1);
v_snd_5968_ = lean_ctor_get(v_a_5967_, 1);
lean_inc(v_snd_5968_);
v_snd_5969_ = lean_ctor_get(v_snd_5968_, 1);
lean_inc(v_snd_5969_);
v_fst_5970_ = lean_ctor_get(v_a_5967_, 0);
v_isSharedCheck_6025_ = !lean_is_exclusive(v_a_5967_);
if (v_isSharedCheck_6025_ == 0)
{
lean_object* v_unused_6026_; 
v_unused_6026_ = lean_ctor_get(v_a_5967_, 1);
lean_dec(v_unused_6026_);
v___x_5972_ = v_a_5967_;
v_isShared_5973_ = v_isSharedCheck_6025_;
goto v_resetjp_5971_;
}
else
{
lean_inc(v_fst_5970_);
lean_dec(v_a_5967_);
v___x_5972_ = lean_box(0);
v_isShared_5973_ = v_isSharedCheck_6025_;
goto v_resetjp_5971_;
}
v_resetjp_5971_:
{
lean_object* v_fst_5974_; lean_object* v___x_5976_; uint8_t v_isShared_5977_; uint8_t v_isSharedCheck_6023_; 
v_fst_5974_ = lean_ctor_get(v_snd_5968_, 0);
v_isSharedCheck_6023_ = !lean_is_exclusive(v_snd_5968_);
if (v_isSharedCheck_6023_ == 0)
{
lean_object* v_unused_6024_; 
v_unused_6024_ = lean_ctor_get(v_snd_5968_, 1);
lean_dec(v_unused_6024_);
v___x_5976_ = v_snd_5968_;
v_isShared_5977_ = v_isSharedCheck_6023_;
goto v_resetjp_5975_;
}
else
{
lean_inc(v_fst_5974_);
lean_dec(v_snd_5968_);
v___x_5976_ = lean_box(0);
v_isShared_5977_ = v_isSharedCheck_6023_;
goto v_resetjp_5975_;
}
v_resetjp_5975_:
{
lean_object* v_fst_5978_; lean_object* v___x_5980_; uint8_t v_isShared_5981_; uint8_t v_isSharedCheck_6021_; 
v_fst_5978_ = lean_ctor_get(v_snd_5969_, 0);
v_isSharedCheck_6021_ = !lean_is_exclusive(v_snd_5969_);
if (v_isSharedCheck_6021_ == 0)
{
lean_object* v_unused_6022_; 
v_unused_6022_ = lean_ctor_get(v_snd_5969_, 1);
lean_dec(v_unused_6022_);
v___x_5980_ = v_snd_5969_;
v_isShared_5981_ = v_isSharedCheck_6021_;
goto v_resetjp_5979_;
}
else
{
lean_inc(v_fst_5978_);
lean_dec(v_snd_5969_);
v___x_5980_ = lean_box(0);
v_isShared_5981_ = v_isSharedCheck_6021_;
goto v_resetjp_5979_;
}
v_resetjp_5979_:
{
uint8_t v___x_5982_; uint8_t v___x_5983_; uint8_t v___x_5984_; lean_object* v___x_5985_; 
v___x_5982_ = 0;
v___x_5983_ = 1;
v___x_5984_ = 1;
lean_inc(v_fst_5970_);
v___x_5985_ = l_Lean_Meta_mkLambdaFVars(v_motiveArgs_5944_, v_fst_5970_, v___x_5982_, v___x_5983_, v___x_5982_, v___x_5983_, v___x_5984_, v___y_5946_, v___y_5947_, v___y_5948_, v___y_5949_);
lean_dec_ref(v_motiveArgs_5944_);
if (lean_ptr_tag(v___x_5985_) == 0)
{
lean_object* v_a_5986_; lean_object* v___x_5987_; 
v_a_5986_ = lean_ctor_get(v___x_5985_, 0);
lean_inc(v_a_5986_);
lean_dec_ref_known(v___x_5985_, 1);
v___x_5987_ = l_Lean_Meta_getLevel(v_fst_5970_, v___y_5946_, v___y_5947_, v___y_5948_, v___y_5949_);
if (lean_ptr_tag(v___x_5987_) == 0)
{
lean_object* v_a_5988_; lean_object* v___x_5990_; uint8_t v_isShared_5991_; uint8_t v_isSharedCheck_6004_; 
v_a_5988_ = lean_ctor_get(v___x_5987_, 0);
v_isSharedCheck_6004_ = !lean_is_exclusive(v___x_5987_);
if (v_isSharedCheck_6004_ == 0)
{
v___x_5990_ = v___x_5987_;
v_isShared_5991_ = v_isSharedCheck_6004_;
goto v_resetjp_5989_;
}
else
{
lean_inc(v_a_5988_);
lean_dec(v___x_5987_);
v___x_5990_ = lean_box(0);
v_isShared_5991_ = v_isSharedCheck_6004_;
goto v_resetjp_5989_;
}
v_resetjp_5989_:
{
lean_object* v___x_5993_; 
if (v_isShared_5981_ == 0)
{
lean_ctor_set(v___x_5980_, 1, v_fst_5978_);
lean_ctor_set(v___x_5980_, 0, v_fst_5974_);
v___x_5993_ = v___x_5980_;
goto v_reusejp_5992_;
}
else
{
lean_object* v_reuseFailAlloc_6003_; 
v_reuseFailAlloc_6003_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_6003_, 0, v_fst_5974_);
lean_ctor_set(v_reuseFailAlloc_6003_, 1, v_fst_5978_);
v___x_5993_ = v_reuseFailAlloc_6003_;
goto v_reusejp_5992_;
}
v_reusejp_5992_:
{
lean_object* v___x_5995_; 
if (v_isShared_5977_ == 0)
{
lean_ctor_set(v___x_5976_, 1, v___x_5993_);
lean_ctor_set(v___x_5976_, 0, v_a_5988_);
v___x_5995_ = v___x_5976_;
goto v_reusejp_5994_;
}
else
{
lean_object* v_reuseFailAlloc_6002_; 
v_reuseFailAlloc_6002_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_6002_, 0, v_a_5988_);
lean_ctor_set(v_reuseFailAlloc_6002_, 1, v___x_5993_);
v___x_5995_ = v_reuseFailAlloc_6002_;
goto v_reusejp_5994_;
}
v_reusejp_5994_:
{
lean_object* v___x_5997_; 
if (v_isShared_5973_ == 0)
{
lean_ctor_set(v___x_5972_, 1, v___x_5995_);
lean_ctor_set(v___x_5972_, 0, v_a_5986_);
v___x_5997_ = v___x_5972_;
goto v_reusejp_5996_;
}
else
{
lean_object* v_reuseFailAlloc_6001_; 
v_reuseFailAlloc_6001_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_6001_, 0, v_a_5986_);
lean_ctor_set(v_reuseFailAlloc_6001_, 1, v___x_5995_);
v___x_5997_ = v_reuseFailAlloc_6001_;
goto v_reusejp_5996_;
}
v_reusejp_5996_:
{
lean_object* v___x_5999_; 
if (v_isShared_5991_ == 0)
{
lean_ctor_set(v___x_5990_, 0, v___x_5997_);
v___x_5999_ = v___x_5990_;
goto v_reusejp_5998_;
}
else
{
lean_object* v_reuseFailAlloc_6000_; 
v_reuseFailAlloc_6000_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_6000_, 0, v___x_5997_);
v___x_5999_ = v_reuseFailAlloc_6000_;
goto v_reusejp_5998_;
}
v_reusejp_5998_:
{
return v___x_5999_;
}
}
}
}
}
}
else
{
lean_object* v_a_6005_; lean_object* v___x_6007_; uint8_t v_isShared_6008_; uint8_t v_isSharedCheck_6012_; 
lean_dec(v_a_5986_);
lean_del_object(v___x_5980_);
lean_dec(v_fst_5978_);
lean_del_object(v___x_5976_);
lean_dec(v_fst_5974_);
lean_del_object(v___x_5972_);
v_a_6005_ = lean_ctor_get(v___x_5987_, 0);
v_isSharedCheck_6012_ = !lean_is_exclusive(v___x_5987_);
if (v_isSharedCheck_6012_ == 0)
{
v___x_6007_ = v___x_5987_;
v_isShared_6008_ = v_isSharedCheck_6012_;
goto v_resetjp_6006_;
}
else
{
lean_inc(v_a_6005_);
lean_dec(v___x_5987_);
v___x_6007_ = lean_box(0);
v_isShared_6008_ = v_isSharedCheck_6012_;
goto v_resetjp_6006_;
}
v_resetjp_6006_:
{
lean_object* v___x_6010_; 
if (v_isShared_6008_ == 0)
{
v___x_6010_ = v___x_6007_;
goto v_reusejp_6009_;
}
else
{
lean_object* v_reuseFailAlloc_6011_; 
v_reuseFailAlloc_6011_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_6011_, 0, v_a_6005_);
v___x_6010_ = v_reuseFailAlloc_6011_;
goto v_reusejp_6009_;
}
v_reusejp_6009_:
{
return v___x_6010_;
}
}
}
}
else
{
lean_object* v_a_6013_; lean_object* v___x_6015_; uint8_t v_isShared_6016_; uint8_t v_isSharedCheck_6020_; 
lean_del_object(v___x_5980_);
lean_dec(v_fst_5978_);
lean_del_object(v___x_5976_);
lean_dec(v_fst_5974_);
lean_del_object(v___x_5972_);
lean_dec(v_fst_5970_);
v_a_6013_ = lean_ctor_get(v___x_5985_, 0);
v_isSharedCheck_6020_ = !lean_is_exclusive(v___x_5985_);
if (v_isSharedCheck_6020_ == 0)
{
v___x_6015_ = v___x_5985_;
v_isShared_6016_ = v_isSharedCheck_6020_;
goto v_resetjp_6014_;
}
else
{
lean_inc(v_a_6013_);
lean_dec(v___x_5985_);
v___x_6015_ = lean_box(0);
v_isShared_6016_ = v_isSharedCheck_6020_;
goto v_resetjp_6014_;
}
v_resetjp_6014_:
{
lean_object* v___x_6018_; 
if (v_isShared_6016_ == 0)
{
v___x_6018_ = v___x_6015_;
goto v_reusejp_6017_;
}
else
{
lean_object* v_reuseFailAlloc_6019_; 
v_reuseFailAlloc_6019_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_6019_, 0, v_a_6013_);
v___x_6018_ = v_reuseFailAlloc_6019_;
goto v_reusejp_6017_;
}
v_reusejp_6017_:
{
return v___x_6018_;
}
}
}
}
}
}
}
else
{
lean_object* v_a_6027_; lean_object* v___x_6029_; uint8_t v_isShared_6030_; uint8_t v_isSharedCheck_6034_; 
lean_dec_ref(v_motiveArgs_5944_);
v_a_6027_ = lean_ctor_get(v___x_5966_, 0);
v_isSharedCheck_6034_ = !lean_is_exclusive(v___x_5966_);
if (v_isSharedCheck_6034_ == 0)
{
v___x_6029_ = v___x_5966_;
v_isShared_6030_ = v_isSharedCheck_6034_;
goto v_resetjp_6028_;
}
else
{
lean_inc(v_a_6027_);
lean_dec(v___x_5966_);
v___x_6029_ = lean_box(0);
v_isShared_6030_ = v_isSharedCheck_6034_;
goto v_resetjp_6028_;
}
v_resetjp_6028_:
{
lean_object* v___x_6032_; 
if (v_isShared_6030_ == 0)
{
v___x_6032_ = v___x_6029_;
goto v_reusejp_6031_;
}
else
{
lean_object* v_reuseFailAlloc_6033_; 
v_reuseFailAlloc_6033_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_6033_, 0, v_a_6027_);
v___x_6032_ = v_reuseFailAlloc_6033_;
goto v_reusejp_6031_;
}
v_reusejp_6031_:
{
return v___x_6032_;
}
}
}
}
else
{
lean_object* v_a_6035_; lean_object* v___x_6037_; uint8_t v_isShared_6038_; uint8_t v_isSharedCheck_6042_; 
lean_dec_ref(v_motiveArgs_5944_);
lean_dec_ref(v_a_5939_);
lean_dec_ref(v_toMatcherInfo_5938_);
v_a_6035_ = lean_ctor_get(v___x_5952_, 0);
v_isSharedCheck_6042_ = !lean_is_exclusive(v___x_5952_);
if (v_isSharedCheck_6042_ == 0)
{
v___x_6037_ = v___x_5952_;
v_isShared_6038_ = v_isSharedCheck_6042_;
goto v_resetjp_6036_;
}
else
{
lean_inc(v_a_6035_);
lean_dec(v___x_5952_);
v___x_6037_ = lean_box(0);
v_isShared_6038_ = v_isSharedCheck_6042_;
goto v_resetjp_6036_;
}
v_resetjp_6036_:
{
lean_object* v___x_6040_; 
if (v_isShared_6038_ == 0)
{
v___x_6040_ = v___x_6037_;
goto v_reusejp_6039_;
}
else
{
lean_object* v_reuseFailAlloc_6041_; 
v_reuseFailAlloc_6041_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_6041_, 0, v_a_6035_);
v___x_6040_ = v_reuseFailAlloc_6041_;
goto v_reusejp_6039_;
}
v_reusejp_6039_:
{
return v___x_6040_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4___lam__3___boxed(lean_object* v_onMotive_6062_, lean_object* v_toMatcherInfo_6063_, lean_object* v_a_6064_, lean_object* v_addEqualities_6065_, lean_object* v_isCasesOn_6066_, lean_object* v___x_6067_, lean_object* v_discrs_6068_, lean_object* v_motiveArgs_6069_, lean_object* v_motiveBody_6070_, lean_object* v___y_6071_, lean_object* v___y_6072_, lean_object* v___y_6073_, lean_object* v___y_6074_, lean_object* v___y_6075_){
_start:
{
uint8_t v_addEqualities_boxed_6076_; uint8_t v_isCasesOn_boxed_6077_; size_t v___x_32992__boxed_6078_; lean_object* v_res_6079_; 
v_addEqualities_boxed_6076_ = lean_unbox(v_addEqualities_6065_);
v_isCasesOn_boxed_6077_ = lean_unbox(v_isCasesOn_6066_);
v___x_32992__boxed_6078_ = lean_unbox_usize(v___x_6067_);
lean_dec(v___x_6067_);
v_res_6079_ = l_Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4___lam__3(v_onMotive_6062_, v_toMatcherInfo_6063_, v_a_6064_, v_addEqualities_boxed_6076_, v_isCasesOn_boxed_6077_, v___x_32992__boxed_6078_, v_discrs_6068_, v_motiveArgs_6069_, v_motiveBody_6070_, v___y_6071_, v___y_6072_, v___y_6073_, v___y_6074_);
lean_dec(v___y_6074_);
lean_dec_ref(v___y_6073_);
lean_dec(v___y_6072_);
lean_dec_ref(v___y_6071_);
lean_dec_ref(v_discrs_6068_);
return v_res_6079_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__9(lean_object* v_as_6080_, size_t v_sz_6081_, size_t v_i_6082_, lean_object* v_b_6083_, lean_object* v___y_6084_, lean_object* v___y_6085_, lean_object* v___y_6086_, lean_object* v___y_6087_){
_start:
{
lean_object* v_a_6090_; uint8_t v___x_6094_; 
v___x_6094_ = lean_usize_dec_lt(v_i_6082_, v_sz_6081_);
if (v___x_6094_ == 0)
{
lean_object* v___x_6095_; 
v___x_6095_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_6095_, 0, v_b_6083_);
return v___x_6095_;
}
else
{
lean_object* v_snd_6096_; lean_object* v_snd_6097_; lean_object* v_fst_6098_; lean_object* v___x_6100_; uint8_t v_isShared_6101_; uint8_t v_isSharedCheck_6158_; 
v_snd_6096_ = lean_ctor_get(v_b_6083_, 1);
lean_inc(v_snd_6096_);
v_snd_6097_ = lean_ctor_get(v_snd_6096_, 1);
lean_inc(v_snd_6097_);
v_fst_6098_ = lean_ctor_get(v_b_6083_, 0);
v_isSharedCheck_6158_ = !lean_is_exclusive(v_b_6083_);
if (v_isSharedCheck_6158_ == 0)
{
lean_object* v_unused_6159_; 
v_unused_6159_ = lean_ctor_get(v_b_6083_, 1);
lean_dec(v_unused_6159_);
v___x_6100_ = v_b_6083_;
v_isShared_6101_ = v_isSharedCheck_6158_;
goto v_resetjp_6099_;
}
else
{
lean_inc(v_fst_6098_);
lean_dec(v_b_6083_);
v___x_6100_ = lean_box(0);
v_isShared_6101_ = v_isSharedCheck_6158_;
goto v_resetjp_6099_;
}
v_resetjp_6099_:
{
lean_object* v_fst_6102_; lean_object* v___x_6104_; uint8_t v_isShared_6105_; uint8_t v_isSharedCheck_6156_; 
v_fst_6102_ = lean_ctor_get(v_snd_6096_, 0);
v_isSharedCheck_6156_ = !lean_is_exclusive(v_snd_6096_);
if (v_isSharedCheck_6156_ == 0)
{
lean_object* v_unused_6157_; 
v_unused_6157_ = lean_ctor_get(v_snd_6096_, 1);
lean_dec(v_unused_6157_);
v___x_6104_ = v_snd_6096_;
v_isShared_6105_ = v_isSharedCheck_6156_;
goto v_resetjp_6103_;
}
else
{
lean_inc(v_fst_6102_);
lean_dec(v_snd_6096_);
v___x_6104_ = lean_box(0);
v_isShared_6105_ = v_isSharedCheck_6156_;
goto v_resetjp_6103_;
}
v_resetjp_6103_:
{
lean_object* v_array_6106_; lean_object* v_start_6107_; lean_object* v_stop_6108_; uint8_t v___x_6109_; 
v_array_6106_ = lean_ctor_get(v_snd_6097_, 0);
v_start_6107_ = lean_ctor_get(v_snd_6097_, 1);
v_stop_6108_ = lean_ctor_get(v_snd_6097_, 2);
v___x_6109_ = lean_nat_dec_lt(v_start_6107_, v_stop_6108_);
if (v___x_6109_ == 0)
{
lean_object* v___x_6111_; 
if (v_isShared_6105_ == 0)
{
v___x_6111_ = v___x_6104_;
goto v_reusejp_6110_;
}
else
{
lean_object* v_reuseFailAlloc_6116_; 
v_reuseFailAlloc_6116_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_6116_, 0, v_fst_6102_);
lean_ctor_set(v_reuseFailAlloc_6116_, 1, v_snd_6097_);
v___x_6111_ = v_reuseFailAlloc_6116_;
goto v_reusejp_6110_;
}
v_reusejp_6110_:
{
lean_object* v___x_6113_; 
if (v_isShared_6101_ == 0)
{
lean_ctor_set(v___x_6100_, 1, v___x_6111_);
v___x_6113_ = v___x_6100_;
goto v_reusejp_6112_;
}
else
{
lean_object* v_reuseFailAlloc_6115_; 
v_reuseFailAlloc_6115_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_6115_, 0, v_fst_6098_);
lean_ctor_set(v_reuseFailAlloc_6115_, 1, v___x_6111_);
v___x_6113_ = v_reuseFailAlloc_6115_;
goto v_reusejp_6112_;
}
v_reusejp_6112_:
{
lean_object* v___x_6114_; 
v___x_6114_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_6114_, 0, v___x_6113_);
return v___x_6114_;
}
}
}
else
{
lean_object* v___x_6118_; uint8_t v_isShared_6119_; uint8_t v_isSharedCheck_6152_; 
lean_inc(v_stop_6108_);
lean_inc(v_start_6107_);
lean_inc_ref(v_array_6106_);
v_isSharedCheck_6152_ = !lean_is_exclusive(v_snd_6097_);
if (v_isSharedCheck_6152_ == 0)
{
lean_object* v_unused_6153_; lean_object* v_unused_6154_; lean_object* v_unused_6155_; 
v_unused_6153_ = lean_ctor_get(v_snd_6097_, 2);
lean_dec(v_unused_6153_);
v_unused_6154_ = lean_ctor_get(v_snd_6097_, 1);
lean_dec(v_unused_6154_);
v_unused_6155_ = lean_ctor_get(v_snd_6097_, 0);
lean_dec(v_unused_6155_);
v___x_6118_ = v_snd_6097_;
v_isShared_6119_ = v_isSharedCheck_6152_;
goto v_resetjp_6117_;
}
else
{
lean_dec(v_snd_6097_);
v___x_6118_ = lean_box(0);
v_isShared_6119_ = v_isSharedCheck_6152_;
goto v_resetjp_6117_;
}
v_resetjp_6117_:
{
lean_object* v___x_6120_; lean_object* v___x_6121_; lean_object* v___x_6122_; lean_object* v___x_6124_; 
v___x_6120_ = lean_array_fget(v_array_6106_, v_start_6107_);
v___x_6121_ = lean_unsigned_to_nat(1u);
v___x_6122_ = lean_nat_add(v_start_6107_, v___x_6121_);
lean_dec(v_start_6107_);
if (v_isShared_6119_ == 0)
{
lean_ctor_set(v___x_6118_, 1, v___x_6122_);
v___x_6124_ = v___x_6118_;
goto v_reusejp_6123_;
}
else
{
lean_object* v_reuseFailAlloc_6151_; 
v_reuseFailAlloc_6151_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_6151_, 0, v_array_6106_);
lean_ctor_set(v_reuseFailAlloc_6151_, 1, v___x_6122_);
lean_ctor_set(v_reuseFailAlloc_6151_, 2, v_stop_6108_);
v___x_6124_ = v_reuseFailAlloc_6151_;
goto v_reusejp_6123_;
}
v_reusejp_6123_:
{
lean_object* v___y_6126_; 
if (!lean_is_scalar(v___x_6120_))
{
lean_object* v_val_6146_; lean_object* v_a_6147_; uint8_t v___x_6148_; 
v_val_6146_ = lean_ctor_get(v___x_6120_, 0);
lean_inc(v_val_6146_);
lean_dec_ref_known(v___x_6120_, 1);
v_a_6147_ = lean_array_uget_borrowed(v_as_6080_, v_i_6082_);
v___x_6148_ = lean_unbox(v_val_6146_);
lean_dec(v_val_6146_);
if (v___x_6148_ == 0)
{
lean_object* v___x_6149_; 
lean_inc(v_a_6147_);
v___x_6149_ = l_Lean_Meta_mkEqRefl(v_a_6147_, v___y_6084_, v___y_6085_, v___y_6086_, v___y_6087_);
v___y_6126_ = v___x_6149_;
goto v___jp_6125_;
}
else
{
lean_object* v___x_6150_; 
lean_inc(v_a_6147_);
v___x_6150_ = l_Lean_Meta_mkHEqRefl(v_a_6147_, v___y_6084_, v___y_6085_, v___y_6086_, v___y_6087_);
v___y_6126_ = v___x_6150_;
goto v___jp_6125_;
}
}
else
{
lean_object* v___x_6144_; lean_object* v___x_6145_; 
lean_del_object(v___x_6104_);
lean_del_object(v___x_6100_);
v___x_6144_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_6144_, 0, v_fst_6102_);
lean_ctor_set(v___x_6144_, 1, v___x_6124_);
v___x_6145_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_6145_, 0, v_fst_6098_);
lean_ctor_set(v___x_6145_, 1, v___x_6144_);
v_a_6090_ = v___x_6145_;
goto v___jp_6089_;
}
v___jp_6125_:
{
if (lean_ptr_tag(v___y_6126_) == 0)
{
lean_object* v_a_6127_; lean_object* v___x_6128_; lean_object* v___x_6129_; lean_object* v___x_6131_; 
v_a_6127_ = lean_ctor_get(v___y_6126_, 0);
lean_inc(v_a_6127_);
lean_dec_ref_known(v___y_6126_, 1);
v___x_6128_ = lean_array_push(v_fst_6098_, v_a_6127_);
v___x_6129_ = lean_nat_add(v_fst_6102_, v___x_6121_);
lean_dec(v_fst_6102_);
if (v_isShared_6105_ == 0)
{
lean_ctor_set(v___x_6104_, 1, v___x_6124_);
lean_ctor_set(v___x_6104_, 0, v___x_6129_);
v___x_6131_ = v___x_6104_;
goto v_reusejp_6130_;
}
else
{
lean_object* v_reuseFailAlloc_6135_; 
v_reuseFailAlloc_6135_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_6135_, 0, v___x_6129_);
lean_ctor_set(v_reuseFailAlloc_6135_, 1, v___x_6124_);
v___x_6131_ = v_reuseFailAlloc_6135_;
goto v_reusejp_6130_;
}
v_reusejp_6130_:
{
lean_object* v___x_6133_; 
if (v_isShared_6101_ == 0)
{
lean_ctor_set(v___x_6100_, 1, v___x_6131_);
lean_ctor_set(v___x_6100_, 0, v___x_6128_);
v___x_6133_ = v___x_6100_;
goto v_reusejp_6132_;
}
else
{
lean_object* v_reuseFailAlloc_6134_; 
v_reuseFailAlloc_6134_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_6134_, 0, v___x_6128_);
lean_ctor_set(v_reuseFailAlloc_6134_, 1, v___x_6131_);
v___x_6133_ = v_reuseFailAlloc_6134_;
goto v_reusejp_6132_;
}
v_reusejp_6132_:
{
v_a_6090_ = v___x_6133_;
goto v___jp_6089_;
}
}
}
else
{
lean_object* v_a_6136_; lean_object* v___x_6138_; uint8_t v_isShared_6139_; uint8_t v_isSharedCheck_6143_; 
lean_dec_ref(v___x_6124_);
lean_del_object(v___x_6104_);
lean_dec(v_fst_6102_);
lean_del_object(v___x_6100_);
lean_dec(v_fst_6098_);
v_a_6136_ = lean_ctor_get(v___y_6126_, 0);
v_isSharedCheck_6143_ = !lean_is_exclusive(v___y_6126_);
if (v_isSharedCheck_6143_ == 0)
{
v___x_6138_ = v___y_6126_;
v_isShared_6139_ = v_isSharedCheck_6143_;
goto v_resetjp_6137_;
}
else
{
lean_inc(v_a_6136_);
lean_dec(v___y_6126_);
v___x_6138_ = lean_box(0);
v_isShared_6139_ = v_isSharedCheck_6143_;
goto v_resetjp_6137_;
}
v_resetjp_6137_:
{
lean_object* v___x_6141_; 
if (v_isShared_6139_ == 0)
{
v___x_6141_ = v___x_6138_;
goto v_reusejp_6140_;
}
else
{
lean_object* v_reuseFailAlloc_6142_; 
v_reuseFailAlloc_6142_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_6142_, 0, v_a_6136_);
v___x_6141_ = v_reuseFailAlloc_6142_;
goto v_reusejp_6140_;
}
v_reusejp_6140_:
{
return v___x_6141_;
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
v___jp_6089_:
{
size_t v___x_6091_; size_t v___x_6092_; 
v___x_6091_ = ((size_t)1ULL);
v___x_6092_ = lean_usize_add(v_i_6082_, v___x_6091_);
v_i_6082_ = v___x_6092_;
v_b_6083_ = v_a_6090_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__9___boxed(lean_object* v_as_6160_, lean_object* v_sz_6161_, lean_object* v_i_6162_, lean_object* v_b_6163_, lean_object* v___y_6164_, lean_object* v___y_6165_, lean_object* v___y_6166_, lean_object* v___y_6167_, lean_object* v___y_6168_){
_start:
{
size_t v_sz_boxed_6169_; size_t v_i_boxed_6170_; lean_object* v_res_6171_; 
v_sz_boxed_6169_ = lean_unbox_usize(v_sz_6161_);
lean_dec(v_sz_6161_);
v_i_boxed_6170_ = lean_unbox_usize(v_i_6162_);
lean_dec(v_i_6162_);
v_res_6171_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__9(v_as_6160_, v_sz_boxed_6169_, v_i_boxed_6170_, v_b_6163_, v___y_6164_, v___y_6165_, v___y_6166_, v___y_6167_);
lean_dec(v___y_6167_);
lean_dec_ref(v___y_6166_);
lean_dec(v___y_6165_);
lean_dec_ref(v___y_6164_);
lean_dec_ref(v_as_6160_);
return v_res_6171_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__11___redArg___lam__0(lean_object* v___x_6172_, lean_object* v___y_6173_, lean_object* v___y_6174_, lean_object* v___y_6175_, lean_object* v___y_6176_){
_start:
{
lean_object* v___x_6178_; 
v___x_6178_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_6178_, 0, v___x_6172_);
return v___x_6178_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__11___redArg___lam__0___boxed(lean_object* v___x_6179_, lean_object* v___y_6180_, lean_object* v___y_6181_, lean_object* v___y_6182_, lean_object* v___y_6183_, lean_object* v___y_6184_){
_start:
{
lean_object* v_res_6185_; 
v_res_6185_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__11___redArg___lam__0(v___x_6179_, v___y_6180_, v___y_6181_, v___y_6182_, v___y_6183_);
lean_dec(v___y_6183_);
lean_dec_ref(v___y_6182_);
lean_dec(v___y_6181_);
lean_dec_ref(v___y_6180_);
return v_res_6185_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__11___redArg___lam__5(lean_object* v___x_6186_, lean_object* v___x_6187_, lean_object* v___f_6188_, uint8_t v___x_6189_, lean_object* v_fst_6190_, lean_object* v___x_6191_, lean_object* v___x_6192_, lean_object* v___x_6193_, lean_object* v___y_6194_, lean_object* v___y_6195_, lean_object* v___y_6196_, lean_object* v___y_6197_){
_start:
{
lean_object* v___x_6199_; 
v___x_6199_ = l_Lean_Meta_forallBoundedTelescope___at___00Lean_Meta_MatcherApp_refineThrough_spec__1___redArg(v___x_6186_, v___x_6187_, v___f_6188_, v___x_6189_, v___x_6189_, v___y_6194_, v___y_6195_, v___y_6196_, v___y_6197_);
if (lean_ptr_tag(v___x_6199_) == 0)
{
lean_object* v_a_6200_; lean_object* v___x_6202_; uint8_t v_isShared_6203_; uint8_t v_isSharedCheck_6212_; 
v_a_6200_ = lean_ctor_get(v___x_6199_, 0);
v_isSharedCheck_6212_ = !lean_is_exclusive(v___x_6199_);
if (v_isSharedCheck_6212_ == 0)
{
v___x_6202_ = v___x_6199_;
v_isShared_6203_ = v_isSharedCheck_6212_;
goto v_resetjp_6201_;
}
else
{
lean_inc(v_a_6200_);
lean_dec(v___x_6199_);
v___x_6202_ = lean_box(0);
v_isShared_6203_ = v_isSharedCheck_6212_;
goto v_resetjp_6201_;
}
v_resetjp_6201_:
{
lean_object* v___x_6204_; lean_object* v___x_6205_; lean_object* v___x_6206_; lean_object* v___x_6207_; lean_object* v___x_6208_; lean_object* v___x_6210_; 
v___x_6204_ = lean_array_push(v_fst_6190_, v_a_6200_);
v___x_6205_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_6205_, 0, v___x_6191_);
lean_ctor_set(v___x_6205_, 1, v___x_6192_);
v___x_6206_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_6206_, 0, v___x_6193_);
lean_ctor_set(v___x_6206_, 1, v___x_6205_);
v___x_6207_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_6207_, 0, v___x_6204_);
lean_ctor_set(v___x_6207_, 1, v___x_6206_);
v___x_6208_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_6208_, 0, v___x_6207_);
if (v_isShared_6203_ == 0)
{
lean_ctor_set(v___x_6202_, 0, v___x_6208_);
v___x_6210_ = v___x_6202_;
goto v_reusejp_6209_;
}
else
{
lean_object* v_reuseFailAlloc_6211_; 
v_reuseFailAlloc_6211_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_6211_, 0, v___x_6208_);
v___x_6210_ = v_reuseFailAlloc_6211_;
goto v_reusejp_6209_;
}
v_reusejp_6209_:
{
return v___x_6210_;
}
}
}
else
{
lean_object* v_a_6213_; lean_object* v___x_6215_; uint8_t v_isShared_6216_; uint8_t v_isSharedCheck_6220_; 
lean_dec_ref(v___x_6193_);
lean_dec_ref(v___x_6192_);
lean_dec_ref(v___x_6191_);
lean_dec(v_fst_6190_);
v_a_6213_ = lean_ctor_get(v___x_6199_, 0);
v_isSharedCheck_6220_ = !lean_is_exclusive(v___x_6199_);
if (v_isSharedCheck_6220_ == 0)
{
v___x_6215_ = v___x_6199_;
v_isShared_6216_ = v_isSharedCheck_6220_;
goto v_resetjp_6214_;
}
else
{
lean_inc(v_a_6213_);
lean_dec(v___x_6199_);
v___x_6215_ = lean_box(0);
v_isShared_6216_ = v_isSharedCheck_6220_;
goto v_resetjp_6214_;
}
v_resetjp_6214_:
{
lean_object* v___x_6218_; 
if (v_isShared_6216_ == 0)
{
v___x_6218_ = v___x_6215_;
goto v_reusejp_6217_;
}
else
{
lean_object* v_reuseFailAlloc_6219_; 
v_reuseFailAlloc_6219_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_6219_, 0, v_a_6213_);
v___x_6218_ = v_reuseFailAlloc_6219_;
goto v_reusejp_6217_;
}
v_reusejp_6217_:
{
return v___x_6218_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__11___redArg___lam__5___boxed(lean_object* v___x_6221_, lean_object* v___x_6222_, lean_object* v___f_6223_, lean_object* v___x_6224_, lean_object* v_fst_6225_, lean_object* v___x_6226_, lean_object* v___x_6227_, lean_object* v___x_6228_, lean_object* v___y_6229_, lean_object* v___y_6230_, lean_object* v___y_6231_, lean_object* v___y_6232_, lean_object* v___y_6233_){
_start:
{
uint8_t v___x_33385__boxed_6234_; lean_object* v_res_6235_; 
v___x_33385__boxed_6234_ = lean_unbox(v___x_6224_);
v_res_6235_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__11___redArg___lam__5(v___x_6221_, v___x_6222_, v___f_6223_, v___x_33385__boxed_6234_, v_fst_6225_, v___x_6226_, v___x_6227_, v___x_6228_, v___y_6229_, v___y_6230_, v___y_6231_, v___y_6232_);
lean_dec(v___y_6232_);
lean_dec_ref(v___y_6231_);
lean_dec(v___y_6230_);
lean_dec_ref(v___y_6229_);
return v_res_6235_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__6___redArg(size_t v_sz_6236_, size_t v_i_6237_, lean_object* v_bs_6238_, lean_object* v___y_6239_, lean_object* v___y_6240_, lean_object* v___y_6241_){
_start:
{
uint8_t v___x_6243_; 
v___x_6243_ = lean_usize_dec_lt(v_i_6237_, v_sz_6236_);
if (v___x_6243_ == 0)
{
lean_object* v___x_6244_; 
v___x_6244_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_6244_, 0, v_bs_6238_);
return v___x_6244_;
}
else
{
lean_object* v_v_6245_; lean_object* v___x_6246_; lean_object* v_bs_x27_6247_; lean_object* v___x_6248_; lean_object* v___x_6249_; 
v_v_6245_ = lean_array_uget(v_bs_6238_, v_i_6237_);
v___x_6246_ = lean_unsigned_to_nat(0u);
v_bs_x27_6247_ = lean_array_uset(v_bs_6238_, v_i_6237_, v___x_6246_);
v___x_6248_ = l_Lean_Expr_fvarId_x21(v_v_6245_);
lean_dec(v_v_6245_);
v___x_6249_ = l_Lean_FVarId_getUserName___redArg(v___x_6248_, v___y_6239_, v___y_6240_, v___y_6241_);
if (lean_ptr_tag(v___x_6249_) == 0)
{
lean_object* v_a_6250_; size_t v___x_6251_; size_t v___x_6252_; lean_object* v___x_6253_; 
v_a_6250_ = lean_ctor_get(v___x_6249_, 0);
lean_inc(v_a_6250_);
lean_dec_ref_known(v___x_6249_, 1);
v___x_6251_ = ((size_t)1ULL);
v___x_6252_ = lean_usize_add(v_i_6237_, v___x_6251_);
v___x_6253_ = lean_array_uset(v_bs_x27_6247_, v_i_6237_, v_a_6250_);
v_i_6237_ = v___x_6252_;
v_bs_6238_ = v___x_6253_;
goto _start;
}
else
{
lean_object* v_a_6255_; lean_object* v___x_6257_; uint8_t v_isShared_6258_; uint8_t v_isSharedCheck_6262_; 
lean_dec_ref(v_bs_x27_6247_);
v_a_6255_ = lean_ctor_get(v___x_6249_, 0);
v_isSharedCheck_6262_ = !lean_is_exclusive(v___x_6249_);
if (v_isSharedCheck_6262_ == 0)
{
v___x_6257_ = v___x_6249_;
v_isShared_6258_ = v_isSharedCheck_6262_;
goto v_resetjp_6256_;
}
else
{
lean_inc(v_a_6255_);
lean_dec(v___x_6249_);
v___x_6257_ = lean_box(0);
v_isShared_6258_ = v_isSharedCheck_6262_;
goto v_resetjp_6256_;
}
v_resetjp_6256_:
{
lean_object* v___x_6260_; 
if (v_isShared_6258_ == 0)
{
v___x_6260_ = v___x_6257_;
goto v_reusejp_6259_;
}
else
{
lean_object* v_reuseFailAlloc_6261_; 
v_reuseFailAlloc_6261_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_6261_, 0, v_a_6255_);
v___x_6260_ = v_reuseFailAlloc_6261_;
goto v_reusejp_6259_;
}
v_reusejp_6259_:
{
return v___x_6260_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__6___redArg___boxed(lean_object* v_sz_6263_, lean_object* v_i_6264_, lean_object* v_bs_6265_, lean_object* v___y_6266_, lean_object* v___y_6267_, lean_object* v___y_6268_, lean_object* v___y_6269_){
_start:
{
size_t v_sz_boxed_6270_; size_t v_i_boxed_6271_; lean_object* v_res_6272_; 
v_sz_boxed_6270_ = lean_unbox_usize(v_sz_6263_);
lean_dec(v_sz_6263_);
v_i_boxed_6271_ = lean_unbox_usize(v_i_6264_);
lean_dec(v_i_6264_);
v_res_6272_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__6___redArg(v_sz_boxed_6270_, v_i_boxed_6271_, v_bs_6265_, v___y_6266_, v___y_6267_, v___y_6268_);
lean_dec(v___y_6268_);
lean_dec_ref(v___y_6267_);
lean_dec_ref(v___y_6266_);
return v_res_6272_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__11___redArg___lam__3(lean_object* v_xs_6273_, lean_object* v_x_6274_, lean_object* v___y_6275_, lean_object* v___y_6276_, lean_object* v___y_6277_, lean_object* v___y_6278_){
_start:
{
size_t v_sz_6280_; size_t v___x_6281_; lean_object* v___x_6282_; 
v_sz_6280_ = lean_array_size(v_xs_6273_);
v___x_6281_ = ((size_t)0ULL);
v___x_6282_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__6___redArg(v_sz_6280_, v___x_6281_, v_xs_6273_, v___y_6275_, v___y_6277_, v___y_6278_);
return v___x_6282_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__11___redArg___lam__3___boxed(lean_object* v_xs_6283_, lean_object* v_x_6284_, lean_object* v___y_6285_, lean_object* v___y_6286_, lean_object* v___y_6287_, lean_object* v___y_6288_, lean_object* v___y_6289_){
_start:
{
lean_object* v_res_6290_; 
v_res_6290_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__11___redArg___lam__3(v_xs_6283_, v_x_6284_, v___y_6285_, v___y_6286_, v___y_6287_, v___y_6288_);
lean_dec(v___y_6288_);
lean_dec_ref(v___y_6287_);
lean_dec(v___y_6286_);
lean_dec_ref(v___y_6285_);
lean_dec_ref(v_x_6284_);
return v_res_6290_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__11___redArg___lam__1(lean_object* v___x_6291_, lean_object* v_xs_6292_, lean_object* v_remaining_x27_6293_, lean_object* v_ys4_6294_, lean_object* v_onAlt_6295_, lean_object* v_a_6296_, lean_object* v_altType_6297_, uint8_t v___x_6298_, uint8_t v___x_6299_, lean_object* v___y_6300_, lean_object* v___y_6301_, lean_object* v___y_6302_, lean_object* v___y_6303_){
_start:
{
lean_object* v___x_6305_; 
v___x_6305_ = l_Lean_Meta_instantiateLambda(v___x_6291_, v_xs_6292_, v___y_6300_, v___y_6301_, v___y_6302_, v___y_6303_);
if (lean_ptr_tag(v___x_6305_) == 0)
{
lean_object* v_a_6306_; lean_object* v___x_6307_; lean_object* v___x_6308_; 
v_a_6306_ = lean_ctor_get(v___x_6305_, 0);
lean_inc(v_a_6306_);
lean_dec_ref_known(v___x_6305_, 1);
lean_inc_ref(v_ys4_6294_);
lean_inc_ref(v_remaining_x27_6293_);
lean_inc_ref_n(v_xs_6292_, 2);
v___x_6307_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_6307_, 0, v_xs_6292_);
lean_ctor_set(v___x_6307_, 1, v_xs_6292_);
lean_ctor_set(v___x_6307_, 2, v_remaining_x27_6293_);
lean_ctor_set(v___x_6307_, 3, v_remaining_x27_6293_);
lean_ctor_set(v___x_6307_, 4, v_ys4_6294_);
lean_inc(v___y_6303_);
lean_inc_ref(v___y_6302_);
lean_inc(v___y_6301_);
lean_inc_ref(v___y_6300_);
v___x_6308_ = lean_apply_9(v_onAlt_6295_, v_a_6296_, v_altType_6297_, v___x_6307_, v_a_6306_, v___y_6300_, v___y_6301_, v___y_6302_, v___y_6303_, lean_box(0));
if (lean_ptr_tag(v___x_6308_) == 0)
{
lean_object* v_a_6309_; lean_object* v___x_6310_; uint8_t v___x_6311_; lean_object* v___x_6312_; 
v_a_6309_ = lean_ctor_get(v___x_6308_, 0);
lean_inc(v_a_6309_);
lean_dec_ref_known(v___x_6308_, 1);
v___x_6310_ = l_Array_append___redArg(v_xs_6292_, v_ys4_6294_);
lean_dec_ref(v_ys4_6294_);
v___x_6311_ = 1;
v___x_6312_ = l_Lean_Meta_mkLambdaFVars(v___x_6310_, v_a_6309_, v___x_6298_, v___x_6299_, v___x_6298_, v___x_6299_, v___x_6311_, v___y_6300_, v___y_6301_, v___y_6302_, v___y_6303_);
lean_dec(v___y_6303_);
lean_dec_ref(v___y_6302_);
lean_dec(v___y_6301_);
lean_dec_ref(v___y_6300_);
lean_dec_ref(v___x_6310_);
return v___x_6312_;
}
else
{
lean_dec(v___y_6303_);
lean_dec_ref(v___y_6302_);
lean_dec(v___y_6301_);
lean_dec_ref(v___y_6300_);
lean_dec_ref(v_ys4_6294_);
lean_dec_ref(v_xs_6292_);
return v___x_6308_;
}
}
else
{
lean_dec(v___y_6303_);
lean_dec_ref(v___y_6302_);
lean_dec(v___y_6301_);
lean_dec_ref(v___y_6300_);
lean_dec_ref(v_altType_6297_);
lean_dec(v_a_6296_);
lean_dec_ref(v_onAlt_6295_);
lean_dec_ref(v_ys4_6294_);
lean_dec_ref(v_remaining_x27_6293_);
lean_dec_ref(v_xs_6292_);
return v___x_6305_;
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__11___redArg___lam__1___boxed(lean_object* v___x_6313_, lean_object* v_xs_6314_, lean_object* v_remaining_x27_6315_, lean_object* v_ys4_6316_, lean_object* v_onAlt_6317_, lean_object* v_a_6318_, lean_object* v_altType_6319_, lean_object* v___x_6320_, lean_object* v___x_6321_, lean_object* v___y_6322_, lean_object* v___y_6323_, lean_object* v___y_6324_, lean_object* v___y_6325_, lean_object* v___y_6326_){
_start:
{
uint8_t v___x_33533__boxed_6327_; uint8_t v___x_33534__boxed_6328_; lean_object* v_res_6329_; 
v___x_33533__boxed_6327_ = lean_unbox(v___x_6320_);
v___x_33534__boxed_6328_ = lean_unbox(v___x_6321_);
v_res_6329_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__11___redArg___lam__1(v___x_6313_, v_xs_6314_, v_remaining_x27_6315_, v_ys4_6316_, v_onAlt_6317_, v_a_6318_, v_altType_6319_, v___x_33533__boxed_6327_, v___x_33534__boxed_6328_, v___y_6322_, v___y_6323_, v___y_6324_, v___y_6325_);
return v_res_6329_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_MatcherApp_withUserNames___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__10___redArg(lean_object* v_fvars_6330_, lean_object* v_names_6331_, lean_object* v_k_6332_, lean_object* v___y_6333_, lean_object* v___y_6334_, lean_object* v___y_6335_, lean_object* v___y_6336_){
_start:
{
lean_object* v___x_6338_; 
v___x_6338_ = l___private_Lean_Meta_Match_MatcherApp_Transform_0__Lean_Meta_MatcherApp_withUserNamesImpl___redArg(v_fvars_6330_, v_names_6331_, v_k_6332_, v___y_6333_, v___y_6334_, v___y_6335_, v___y_6336_);
if (lean_ptr_tag(v___x_6338_) == 0)
{
lean_object* v_a_6339_; lean_object* v___x_6341_; uint8_t v_isShared_6342_; uint8_t v_isSharedCheck_6346_; 
v_a_6339_ = lean_ctor_get(v___x_6338_, 0);
v_isSharedCheck_6346_ = !lean_is_exclusive(v___x_6338_);
if (v_isSharedCheck_6346_ == 0)
{
v___x_6341_ = v___x_6338_;
v_isShared_6342_ = v_isSharedCheck_6346_;
goto v_resetjp_6340_;
}
else
{
lean_inc(v_a_6339_);
lean_dec(v___x_6338_);
v___x_6341_ = lean_box(0);
v_isShared_6342_ = v_isSharedCheck_6346_;
goto v_resetjp_6340_;
}
v_resetjp_6340_:
{
lean_object* v___x_6344_; 
if (v_isShared_6342_ == 0)
{
v___x_6344_ = v___x_6341_;
goto v_reusejp_6343_;
}
else
{
lean_object* v_reuseFailAlloc_6345_; 
v_reuseFailAlloc_6345_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_6345_, 0, v_a_6339_);
v___x_6344_ = v_reuseFailAlloc_6345_;
goto v_reusejp_6343_;
}
v_reusejp_6343_:
{
return v___x_6344_;
}
}
}
else
{
lean_object* v_a_6347_; lean_object* v___x_6349_; uint8_t v_isShared_6350_; uint8_t v_isSharedCheck_6354_; 
v_a_6347_ = lean_ctor_get(v___x_6338_, 0);
v_isSharedCheck_6354_ = !lean_is_exclusive(v___x_6338_);
if (v_isSharedCheck_6354_ == 0)
{
v___x_6349_ = v___x_6338_;
v_isShared_6350_ = v_isSharedCheck_6354_;
goto v_resetjp_6348_;
}
else
{
lean_inc(v_a_6347_);
lean_dec(v___x_6338_);
v___x_6349_ = lean_box(0);
v_isShared_6350_ = v_isSharedCheck_6354_;
goto v_resetjp_6348_;
}
v_resetjp_6348_:
{
lean_object* v___x_6352_; 
if (v_isShared_6350_ == 0)
{
v___x_6352_ = v___x_6349_;
goto v_reusejp_6351_;
}
else
{
lean_object* v_reuseFailAlloc_6353_; 
v_reuseFailAlloc_6353_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_6353_, 0, v_a_6347_);
v___x_6352_ = v_reuseFailAlloc_6353_;
goto v_reusejp_6351_;
}
v_reusejp_6351_:
{
return v___x_6352_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_MatcherApp_withUserNames___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__10___redArg___boxed(lean_object* v_fvars_6355_, lean_object* v_names_6356_, lean_object* v_k_6357_, lean_object* v___y_6358_, lean_object* v___y_6359_, lean_object* v___y_6360_, lean_object* v___y_6361_, lean_object* v___y_6362_){
_start:
{
lean_object* v_res_6363_; 
v_res_6363_ = l_Lean_Meta_MatcherApp_withUserNames___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__10___redArg(v_fvars_6355_, v_names_6356_, v_k_6357_, v___y_6358_, v___y_6359_, v___y_6360_, v___y_6361_);
lean_dec(v___y_6361_);
lean_dec_ref(v___y_6360_);
lean_dec(v___y_6359_);
lean_dec_ref(v___y_6358_);
lean_dec_ref(v_names_6356_);
lean_dec_ref(v_fvars_6355_);
return v_res_6363_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__11___redArg___lam__2(lean_object* v___x_6364_, lean_object* v_xs_6365_, lean_object* v_remaining_x27_6366_, lean_object* v_onAlt_6367_, lean_object* v_a_6368_, uint8_t v___x_6369_, uint8_t v___x_6370_, lean_object* v___f_6371_, lean_object* v_ys4_6372_, lean_object* v_altType_6373_, lean_object* v___y_6374_, lean_object* v___y_6375_, lean_object* v___y_6376_, lean_object* v___y_6377_){
_start:
{
lean_object* v___x_6379_; lean_object* v___x_6380_; lean_object* v___f_6381_; lean_object* v___x_6382_; 
v___x_6379_ = lean_box(v___x_6369_);
v___x_6380_ = lean_box(v___x_6370_);
lean_inc_ref(v_xs_6365_);
lean_inc_ref(v___x_6364_);
v___f_6381_ = lean_alloc_closure((void*)(l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__11___redArg___lam__1___boxed), 14, 9);
lean_closure_set(v___f_6381_, 0, v___x_6364_);
lean_closure_set(v___f_6381_, 1, v_xs_6365_);
lean_closure_set(v___f_6381_, 2, v_remaining_x27_6366_);
lean_closure_set(v___f_6381_, 3, v_ys4_6372_);
lean_closure_set(v___f_6381_, 4, v_onAlt_6367_);
lean_closure_set(v___f_6381_, 5, v_a_6368_);
lean_closure_set(v___f_6381_, 6, v_altType_6373_);
lean_closure_set(v___f_6381_, 7, v___x_6379_);
lean_closure_set(v___f_6381_, 8, v___x_6380_);
v___x_6382_ = l_Lean_Meta_lambdaTelescope___at___00Lean_Meta_MatcherApp_addArg_spec__1___redArg(v___x_6364_, v___f_6371_, v___x_6369_, v___y_6374_, v___y_6375_, v___y_6376_, v___y_6377_);
if (lean_ptr_tag(v___x_6382_) == 0)
{
lean_object* v_a_6383_; lean_object* v___x_6384_; 
v_a_6383_ = lean_ctor_get(v___x_6382_, 0);
lean_inc(v_a_6383_);
lean_dec_ref_known(v___x_6382_, 1);
v___x_6384_ = l_Lean_Meta_MatcherApp_withUserNames___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__10___redArg(v_xs_6365_, v_a_6383_, v___f_6381_, v___y_6374_, v___y_6375_, v___y_6376_, v___y_6377_);
lean_dec(v_a_6383_);
lean_dec_ref(v_xs_6365_);
return v___x_6384_;
}
else
{
lean_object* v_a_6385_; lean_object* v___x_6387_; uint8_t v_isShared_6388_; uint8_t v_isSharedCheck_6392_; 
lean_dec_ref(v___f_6381_);
lean_dec_ref(v_xs_6365_);
v_a_6385_ = lean_ctor_get(v___x_6382_, 0);
v_isSharedCheck_6392_ = !lean_is_exclusive(v___x_6382_);
if (v_isSharedCheck_6392_ == 0)
{
v___x_6387_ = v___x_6382_;
v_isShared_6388_ = v_isSharedCheck_6392_;
goto v_resetjp_6386_;
}
else
{
lean_inc(v_a_6385_);
lean_dec(v___x_6382_);
v___x_6387_ = lean_box(0);
v_isShared_6388_ = v_isSharedCheck_6392_;
goto v_resetjp_6386_;
}
v_resetjp_6386_:
{
lean_object* v___x_6390_; 
if (v_isShared_6388_ == 0)
{
v___x_6390_ = v___x_6387_;
goto v_reusejp_6389_;
}
else
{
lean_object* v_reuseFailAlloc_6391_; 
v_reuseFailAlloc_6391_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_6391_, 0, v_a_6385_);
v___x_6390_ = v_reuseFailAlloc_6391_;
goto v_reusejp_6389_;
}
v_reusejp_6389_:
{
return v___x_6390_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__11___redArg___lam__2___boxed(lean_object* v___x_6393_, lean_object* v_xs_6394_, lean_object* v_remaining_x27_6395_, lean_object* v_onAlt_6396_, lean_object* v_a_6397_, lean_object* v___x_6398_, lean_object* v___x_6399_, lean_object* v___f_6400_, lean_object* v_ys4_6401_, lean_object* v_altType_6402_, lean_object* v___y_6403_, lean_object* v___y_6404_, lean_object* v___y_6405_, lean_object* v___y_6406_, lean_object* v___y_6407_){
_start:
{
uint8_t v___x_33624__boxed_6408_; uint8_t v___x_33625__boxed_6409_; lean_object* v_res_6410_; 
v___x_33624__boxed_6408_ = lean_unbox(v___x_6398_);
v___x_33625__boxed_6409_ = lean_unbox(v___x_6399_);
v_res_6410_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__11___redArg___lam__2(v___x_6393_, v_xs_6394_, v_remaining_x27_6395_, v_onAlt_6396_, v_a_6397_, v___x_33624__boxed_6408_, v___x_33625__boxed_6409_, v___f_6400_, v_ys4_6401_, v_altType_6402_, v___y_6403_, v___y_6404_, v___y_6405_, v___y_6406_);
lean_dec(v___y_6406_);
lean_dec_ref(v___y_6405_);
lean_dec(v___y_6404_);
lean_dec_ref(v___y_6403_);
return v_res_6410_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__11___redArg___lam__4(lean_object* v___x_6411_, lean_object* v_remaining_x27_6412_, lean_object* v_onAlt_6413_, lean_object* v_a_6414_, uint8_t v___x_6415_, uint8_t v___x_6416_, lean_object* v___f_6417_, lean_object* v_extraEqualities_6418_, lean_object* v_xs_6419_, lean_object* v_altType_6420_, lean_object* v___y_6421_, lean_object* v___y_6422_, lean_object* v___y_6423_, lean_object* v___y_6424_){
_start:
{
lean_object* v___x_6426_; lean_object* v___x_6427_; lean_object* v___f_6428_; lean_object* v___x_6429_; lean_object* v___x_6430_; 
v___x_6426_ = lean_box(v___x_6415_);
v___x_6427_ = lean_box(v___x_6416_);
v___f_6428_ = lean_alloc_closure((void*)(l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__11___redArg___lam__2___boxed), 15, 8);
lean_closure_set(v___f_6428_, 0, v___x_6411_);
lean_closure_set(v___f_6428_, 1, v_xs_6419_);
lean_closure_set(v___f_6428_, 2, v_remaining_x27_6412_);
lean_closure_set(v___f_6428_, 3, v_onAlt_6413_);
lean_closure_set(v___f_6428_, 4, v_a_6414_);
lean_closure_set(v___f_6428_, 5, v___x_6426_);
lean_closure_set(v___f_6428_, 6, v___x_6427_);
lean_closure_set(v___f_6428_, 7, v___f_6417_);
v___x_6429_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_6429_, 0, v_extraEqualities_6418_);
v___x_6430_ = l_Lean_Meta_forallBoundedTelescope___at___00Lean_Meta_MatcherApp_refineThrough_spec__1___redArg(v_altType_6420_, v___x_6429_, v___f_6428_, v___x_6415_, v___x_6415_, v___y_6421_, v___y_6422_, v___y_6423_, v___y_6424_);
return v___x_6430_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__11___redArg___lam__4___boxed(lean_object* v___x_6431_, lean_object* v_remaining_x27_6432_, lean_object* v_onAlt_6433_, lean_object* v_a_6434_, lean_object* v___x_6435_, lean_object* v___x_6436_, lean_object* v___f_6437_, lean_object* v_extraEqualities_6438_, lean_object* v_xs_6439_, lean_object* v_altType_6440_, lean_object* v___y_6441_, lean_object* v___y_6442_, lean_object* v___y_6443_, lean_object* v___y_6444_, lean_object* v___y_6445_){
_start:
{
uint8_t v___x_33679__boxed_6446_; uint8_t v___x_33680__boxed_6447_; lean_object* v_res_6448_; 
v___x_33679__boxed_6446_ = lean_unbox(v___x_6435_);
v___x_33680__boxed_6447_ = lean_unbox(v___x_6436_);
v_res_6448_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__11___redArg___lam__4(v___x_6431_, v_remaining_x27_6432_, v_onAlt_6433_, v_a_6434_, v___x_33679__boxed_6446_, v___x_33680__boxed_6447_, v___f_6437_, v_extraEqualities_6438_, v_xs_6439_, v_altType_6440_, v___y_6441_, v___y_6442_, v___y_6443_, v___y_6444_);
lean_dec(v___y_6444_);
lean_dec_ref(v___y_6443_);
lean_dec(v___y_6442_);
lean_dec_ref(v___y_6441_);
return v_res_6448_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__11___redArg(lean_object* v_upperBound_6450_, lean_object* v_onAlt_6451_, lean_object* v_extraEqualities_6452_, lean_object* v_a_6453_, lean_object* v_b_6454_, lean_object* v___y_6455_, lean_object* v___y_6456_, lean_object* v___y_6457_, lean_object* v___y_6458_){
_start:
{
lean_object* v___y_6461_; uint8_t v___x_6484_; 
v___x_6484_ = lean_nat_dec_lt(v_a_6453_, v_upperBound_6450_);
if (v___x_6484_ == 0)
{
lean_object* v___x_6485_; 
lean_dec(v_a_6453_);
lean_dec(v_extraEqualities_6452_);
lean_dec_ref(v_onAlt_6451_);
v___x_6485_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_6485_, 0, v_b_6454_);
return v___x_6485_;
}
else
{
lean_object* v_snd_6486_; lean_object* v_snd_6487_; lean_object* v_snd_6488_; lean_object* v_fst_6489_; lean_object* v___x_6491_; uint8_t v_isShared_6492_; uint8_t v_isSharedCheck_6596_; 
v_snd_6486_ = lean_ctor_get(v_b_6454_, 1);
lean_inc(v_snd_6486_);
v_snd_6487_ = lean_ctor_get(v_snd_6486_, 1);
lean_inc(v_snd_6487_);
v_snd_6488_ = lean_ctor_get(v_snd_6487_, 1);
lean_inc(v_snd_6488_);
v_fst_6489_ = lean_ctor_get(v_b_6454_, 0);
v_isSharedCheck_6596_ = !lean_is_exclusive(v_b_6454_);
if (v_isSharedCheck_6596_ == 0)
{
lean_object* v_unused_6597_; 
v_unused_6597_ = lean_ctor_get(v_b_6454_, 1);
lean_dec(v_unused_6597_);
v___x_6491_ = v_b_6454_;
v_isShared_6492_ = v_isSharedCheck_6596_;
goto v_resetjp_6490_;
}
else
{
lean_inc(v_fst_6489_);
lean_dec(v_b_6454_);
v___x_6491_ = lean_box(0);
v_isShared_6492_ = v_isSharedCheck_6596_;
goto v_resetjp_6490_;
}
v_resetjp_6490_:
{
lean_object* v_fst_6493_; lean_object* v___x_6495_; uint8_t v_isShared_6496_; uint8_t v_isSharedCheck_6594_; 
v_fst_6493_ = lean_ctor_get(v_snd_6486_, 0);
v_isSharedCheck_6594_ = !lean_is_exclusive(v_snd_6486_);
if (v_isSharedCheck_6594_ == 0)
{
lean_object* v_unused_6595_; 
v_unused_6595_ = lean_ctor_get(v_snd_6486_, 1);
lean_dec(v_unused_6595_);
v___x_6495_ = v_snd_6486_;
v_isShared_6496_ = v_isSharedCheck_6594_;
goto v_resetjp_6494_;
}
else
{
lean_inc(v_fst_6493_);
lean_dec(v_snd_6486_);
v___x_6495_ = lean_box(0);
v_isShared_6496_ = v_isSharedCheck_6594_;
goto v_resetjp_6494_;
}
v_resetjp_6494_:
{
lean_object* v_fst_6497_; lean_object* v___x_6499_; uint8_t v_isShared_6500_; uint8_t v_isSharedCheck_6592_; 
v_fst_6497_ = lean_ctor_get(v_snd_6487_, 0);
v_isSharedCheck_6592_ = !lean_is_exclusive(v_snd_6487_);
if (v_isSharedCheck_6592_ == 0)
{
lean_object* v_unused_6593_; 
v_unused_6593_ = lean_ctor_get(v_snd_6487_, 1);
lean_dec(v_unused_6593_);
v___x_6499_ = v_snd_6487_;
v_isShared_6500_ = v_isSharedCheck_6592_;
goto v_resetjp_6498_;
}
else
{
lean_inc(v_fst_6497_);
lean_dec(v_snd_6487_);
v___x_6499_ = lean_box(0);
v_isShared_6500_ = v_isSharedCheck_6592_;
goto v_resetjp_6498_;
}
v_resetjp_6498_:
{
lean_object* v_array_6501_; lean_object* v_start_6502_; lean_object* v_stop_6503_; uint8_t v___x_6504_; 
v_array_6501_ = lean_ctor_get(v_snd_6488_, 0);
v_start_6502_ = lean_ctor_get(v_snd_6488_, 1);
v_stop_6503_ = lean_ctor_get(v_snd_6488_, 2);
v___x_6504_ = lean_nat_dec_lt(v_start_6502_, v_stop_6503_);
if (v___x_6504_ == 0)
{
lean_object* v___x_6506_; 
if (v_isShared_6500_ == 0)
{
v___x_6506_ = v___x_6499_;
goto v_reusejp_6505_;
}
else
{
lean_object* v_reuseFailAlloc_6515_; 
v_reuseFailAlloc_6515_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_6515_, 0, v_fst_6497_);
lean_ctor_set(v_reuseFailAlloc_6515_, 1, v_snd_6488_);
v___x_6506_ = v_reuseFailAlloc_6515_;
goto v_reusejp_6505_;
}
v_reusejp_6505_:
{
lean_object* v___x_6508_; 
if (v_isShared_6496_ == 0)
{
lean_ctor_set(v___x_6495_, 1, v___x_6506_);
v___x_6508_ = v___x_6495_;
goto v_reusejp_6507_;
}
else
{
lean_object* v_reuseFailAlloc_6514_; 
v_reuseFailAlloc_6514_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_6514_, 0, v_fst_6493_);
lean_ctor_set(v_reuseFailAlloc_6514_, 1, v___x_6506_);
v___x_6508_ = v_reuseFailAlloc_6514_;
goto v_reusejp_6507_;
}
v_reusejp_6507_:
{
lean_object* v___x_6510_; 
if (v_isShared_6492_ == 0)
{
lean_ctor_set(v___x_6491_, 1, v___x_6508_);
v___x_6510_ = v___x_6491_;
goto v_reusejp_6509_;
}
else
{
lean_object* v_reuseFailAlloc_6513_; 
v_reuseFailAlloc_6513_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_6513_, 0, v_fst_6489_);
lean_ctor_set(v_reuseFailAlloc_6513_, 1, v___x_6508_);
v___x_6510_ = v_reuseFailAlloc_6513_;
goto v_reusejp_6509_;
}
v_reusejp_6509_:
{
lean_object* v___x_6511_; lean_object* v___f_6512_; 
v___x_6511_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_6511_, 0, v___x_6510_);
v___f_6512_ = lean_alloc_closure((void*)(l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__11___redArg___lam__0___boxed), 6, 1);
lean_closure_set(v___f_6512_, 0, v___x_6511_);
v___y_6461_ = v___f_6512_;
goto v___jp_6460_;
}
}
}
}
else
{
lean_object* v___x_6517_; uint8_t v_isShared_6518_; uint8_t v_isSharedCheck_6588_; 
lean_inc(v_stop_6503_);
lean_inc(v_start_6502_);
lean_inc_ref(v_array_6501_);
v_isSharedCheck_6588_ = !lean_is_exclusive(v_snd_6488_);
if (v_isSharedCheck_6588_ == 0)
{
lean_object* v_unused_6589_; lean_object* v_unused_6590_; lean_object* v_unused_6591_; 
v_unused_6589_ = lean_ctor_get(v_snd_6488_, 2);
lean_dec(v_unused_6589_);
v_unused_6590_ = lean_ctor_get(v_snd_6488_, 1);
lean_dec(v_unused_6590_);
v_unused_6591_ = lean_ctor_get(v_snd_6488_, 0);
lean_dec(v_unused_6591_);
v___x_6517_ = v_snd_6488_;
v_isShared_6518_ = v_isSharedCheck_6588_;
goto v_resetjp_6516_;
}
else
{
lean_dec(v_snd_6488_);
v___x_6517_ = lean_box(0);
v_isShared_6518_ = v_isSharedCheck_6588_;
goto v_resetjp_6516_;
}
v_resetjp_6516_:
{
lean_object* v_array_6519_; lean_object* v_start_6520_; lean_object* v_stop_6521_; lean_object* v___x_6522_; lean_object* v___x_6523_; lean_object* v___x_6524_; lean_object* v___x_6526_; 
v_array_6519_ = lean_ctor_get(v_fst_6497_, 0);
v_start_6520_ = lean_ctor_get(v_fst_6497_, 1);
v_stop_6521_ = lean_ctor_get(v_fst_6497_, 2);
v___x_6522_ = lean_array_fget(v_array_6501_, v_start_6502_);
v___x_6523_ = lean_unsigned_to_nat(1u);
v___x_6524_ = lean_nat_add(v_start_6502_, v___x_6523_);
lean_dec(v_start_6502_);
if (v_isShared_6518_ == 0)
{
lean_ctor_set(v___x_6517_, 1, v___x_6524_);
v___x_6526_ = v___x_6517_;
goto v_reusejp_6525_;
}
else
{
lean_object* v_reuseFailAlloc_6587_; 
v_reuseFailAlloc_6587_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_6587_, 0, v_array_6501_);
lean_ctor_set(v_reuseFailAlloc_6587_, 1, v___x_6524_);
lean_ctor_set(v_reuseFailAlloc_6587_, 2, v_stop_6503_);
v___x_6526_ = v_reuseFailAlloc_6587_;
goto v_reusejp_6525_;
}
v_reusejp_6525_:
{
uint8_t v___x_6527_; 
v___x_6527_ = lean_nat_dec_lt(v_start_6520_, v_stop_6521_);
if (v___x_6527_ == 0)
{
lean_object* v___x_6529_; 
lean_dec(v___x_6522_);
if (v_isShared_6500_ == 0)
{
lean_ctor_set(v___x_6499_, 1, v___x_6526_);
v___x_6529_ = v___x_6499_;
goto v_reusejp_6528_;
}
else
{
lean_object* v_reuseFailAlloc_6538_; 
v_reuseFailAlloc_6538_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_6538_, 0, v_fst_6497_);
lean_ctor_set(v_reuseFailAlloc_6538_, 1, v___x_6526_);
v___x_6529_ = v_reuseFailAlloc_6538_;
goto v_reusejp_6528_;
}
v_reusejp_6528_:
{
lean_object* v___x_6531_; 
if (v_isShared_6496_ == 0)
{
lean_ctor_set(v___x_6495_, 1, v___x_6529_);
v___x_6531_ = v___x_6495_;
goto v_reusejp_6530_;
}
else
{
lean_object* v_reuseFailAlloc_6537_; 
v_reuseFailAlloc_6537_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_6537_, 0, v_fst_6493_);
lean_ctor_set(v_reuseFailAlloc_6537_, 1, v___x_6529_);
v___x_6531_ = v_reuseFailAlloc_6537_;
goto v_reusejp_6530_;
}
v_reusejp_6530_:
{
lean_object* v___x_6533_; 
if (v_isShared_6492_ == 0)
{
lean_ctor_set(v___x_6491_, 1, v___x_6531_);
v___x_6533_ = v___x_6491_;
goto v_reusejp_6532_;
}
else
{
lean_object* v_reuseFailAlloc_6536_; 
v_reuseFailAlloc_6536_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_6536_, 0, v_fst_6489_);
lean_ctor_set(v_reuseFailAlloc_6536_, 1, v___x_6531_);
v___x_6533_ = v_reuseFailAlloc_6536_;
goto v_reusejp_6532_;
}
v_reusejp_6532_:
{
lean_object* v___x_6534_; lean_object* v___f_6535_; 
v___x_6534_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_6534_, 0, v___x_6533_);
v___f_6535_ = lean_alloc_closure((void*)(l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__11___redArg___lam__0___boxed), 6, 1);
lean_closure_set(v___f_6535_, 0, v___x_6534_);
v___y_6461_ = v___f_6535_;
goto v___jp_6460_;
}
}
}
}
else
{
lean_object* v___x_6540_; uint8_t v_isShared_6541_; uint8_t v_isSharedCheck_6583_; 
lean_inc(v_stop_6521_);
lean_inc(v_start_6520_);
lean_inc_ref(v_array_6519_);
v_isSharedCheck_6583_ = !lean_is_exclusive(v_fst_6497_);
if (v_isSharedCheck_6583_ == 0)
{
lean_object* v_unused_6584_; lean_object* v_unused_6585_; lean_object* v_unused_6586_; 
v_unused_6584_ = lean_ctor_get(v_fst_6497_, 2);
lean_dec(v_unused_6584_);
v_unused_6585_ = lean_ctor_get(v_fst_6497_, 1);
lean_dec(v_unused_6585_);
v_unused_6586_ = lean_ctor_get(v_fst_6497_, 0);
lean_dec(v_unused_6586_);
v___x_6540_ = v_fst_6497_;
v_isShared_6541_ = v_isSharedCheck_6583_;
goto v_resetjp_6539_;
}
else
{
lean_dec(v_fst_6497_);
v___x_6540_ = lean_box(0);
v_isShared_6541_ = v_isSharedCheck_6583_;
goto v_resetjp_6539_;
}
v_resetjp_6539_:
{
lean_object* v_array_6542_; lean_object* v_start_6543_; lean_object* v_stop_6544_; lean_object* v___x_6545_; lean_object* v___x_6546_; lean_object* v___x_6548_; 
v_array_6542_ = lean_ctor_get(v_fst_6493_, 0);
v_start_6543_ = lean_ctor_get(v_fst_6493_, 1);
v_stop_6544_ = lean_ctor_get(v_fst_6493_, 2);
v___x_6545_ = lean_array_fget(v_array_6519_, v_start_6520_);
v___x_6546_ = lean_nat_add(v_start_6520_, v___x_6523_);
lean_dec(v_start_6520_);
if (v_isShared_6541_ == 0)
{
lean_ctor_set(v___x_6540_, 1, v___x_6546_);
v___x_6548_ = v___x_6540_;
goto v_reusejp_6547_;
}
else
{
lean_object* v_reuseFailAlloc_6582_; 
v_reuseFailAlloc_6582_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_6582_, 0, v_array_6519_);
lean_ctor_set(v_reuseFailAlloc_6582_, 1, v___x_6546_);
lean_ctor_set(v_reuseFailAlloc_6582_, 2, v_stop_6521_);
v___x_6548_ = v_reuseFailAlloc_6582_;
goto v_reusejp_6547_;
}
v_reusejp_6547_:
{
uint8_t v___x_6549_; 
v___x_6549_ = lean_nat_dec_lt(v_start_6543_, v_stop_6544_);
if (v___x_6549_ == 0)
{
lean_object* v___x_6551_; 
lean_dec(v___x_6545_);
lean_dec(v___x_6522_);
if (v_isShared_6500_ == 0)
{
lean_ctor_set(v___x_6499_, 1, v___x_6526_);
lean_ctor_set(v___x_6499_, 0, v___x_6548_);
v___x_6551_ = v___x_6499_;
goto v_reusejp_6550_;
}
else
{
lean_object* v_reuseFailAlloc_6560_; 
v_reuseFailAlloc_6560_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_6560_, 0, v___x_6548_);
lean_ctor_set(v_reuseFailAlloc_6560_, 1, v___x_6526_);
v___x_6551_ = v_reuseFailAlloc_6560_;
goto v_reusejp_6550_;
}
v_reusejp_6550_:
{
lean_object* v___x_6553_; 
if (v_isShared_6496_ == 0)
{
lean_ctor_set(v___x_6495_, 1, v___x_6551_);
v___x_6553_ = v___x_6495_;
goto v_reusejp_6552_;
}
else
{
lean_object* v_reuseFailAlloc_6559_; 
v_reuseFailAlloc_6559_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_6559_, 0, v_fst_6493_);
lean_ctor_set(v_reuseFailAlloc_6559_, 1, v___x_6551_);
v___x_6553_ = v_reuseFailAlloc_6559_;
goto v_reusejp_6552_;
}
v_reusejp_6552_:
{
lean_object* v___x_6555_; 
if (v_isShared_6492_ == 0)
{
lean_ctor_set(v___x_6491_, 1, v___x_6553_);
v___x_6555_ = v___x_6491_;
goto v_reusejp_6554_;
}
else
{
lean_object* v_reuseFailAlloc_6558_; 
v_reuseFailAlloc_6558_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_6558_, 0, v_fst_6489_);
lean_ctor_set(v_reuseFailAlloc_6558_, 1, v___x_6553_);
v___x_6555_ = v_reuseFailAlloc_6558_;
goto v_reusejp_6554_;
}
v_reusejp_6554_:
{
lean_object* v___x_6556_; lean_object* v___f_6557_; 
v___x_6556_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_6556_, 0, v___x_6555_);
v___f_6557_ = lean_alloc_closure((void*)(l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__11___redArg___lam__0___boxed), 6, 1);
lean_closure_set(v___f_6557_, 0, v___x_6556_);
v___y_6461_ = v___f_6557_;
goto v___jp_6460_;
}
}
}
}
else
{
lean_object* v___x_6562_; uint8_t v_isShared_6563_; uint8_t v_isSharedCheck_6578_; 
lean_inc(v_stop_6544_);
lean_inc(v_start_6543_);
lean_inc_ref(v_array_6542_);
lean_del_object(v___x_6499_);
lean_del_object(v___x_6495_);
lean_del_object(v___x_6491_);
v_isSharedCheck_6578_ = !lean_is_exclusive(v_fst_6493_);
if (v_isSharedCheck_6578_ == 0)
{
lean_object* v_unused_6579_; lean_object* v_unused_6580_; lean_object* v_unused_6581_; 
v_unused_6579_ = lean_ctor_get(v_fst_6493_, 2);
lean_dec(v_unused_6579_);
v_unused_6580_ = lean_ctor_get(v_fst_6493_, 1);
lean_dec(v_unused_6580_);
v_unused_6581_ = lean_ctor_get(v_fst_6493_, 0);
lean_dec(v_unused_6581_);
v___x_6562_ = v_fst_6493_;
v_isShared_6563_ = v_isSharedCheck_6578_;
goto v_resetjp_6561_;
}
else
{
lean_dec(v_fst_6493_);
v___x_6562_ = lean_box(0);
v_isShared_6563_ = v_isSharedCheck_6578_;
goto v_resetjp_6561_;
}
v_resetjp_6561_:
{
lean_object* v___f_6564_; uint8_t v___x_6565_; lean_object* v_remaining_x27_6566_; lean_object* v___x_6567_; lean_object* v___x_6568_; lean_object* v___x_6569_; lean_object* v___f_6570_; lean_object* v___x_6571_; lean_object* v___x_6573_; 
v___f_6564_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__11___redArg___closed__0));
v___x_6565_ = 0;
v_remaining_x27_6566_ = ((lean_object*)(l_Lean_Meta_MatcherApp_refineThrough___lam__0___closed__0));
v___x_6567_ = lean_array_fget_borrowed(v_array_6542_, v_start_6543_);
v___x_6568_ = lean_box(v___x_6565_);
v___x_6569_ = lean_box(v___x_6549_);
lean_inc(v_extraEqualities_6452_);
lean_inc(v_a_6453_);
lean_inc_ref(v_onAlt_6451_);
lean_inc(v___x_6567_);
v___f_6570_ = lean_alloc_closure((void*)(l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__11___redArg___lam__4___boxed), 15, 8);
lean_closure_set(v___f_6570_, 0, v___x_6567_);
lean_closure_set(v___f_6570_, 1, v_remaining_x27_6566_);
lean_closure_set(v___f_6570_, 2, v_onAlt_6451_);
lean_closure_set(v___f_6570_, 3, v_a_6453_);
lean_closure_set(v___f_6570_, 4, v___x_6568_);
lean_closure_set(v___f_6570_, 5, v___x_6569_);
lean_closure_set(v___f_6570_, 6, v___f_6564_);
lean_closure_set(v___f_6570_, 7, v_extraEqualities_6452_);
v___x_6571_ = lean_nat_add(v_start_6543_, v___x_6523_);
lean_dec(v_start_6543_);
if (v_isShared_6563_ == 0)
{
lean_ctor_set(v___x_6562_, 1, v___x_6571_);
v___x_6573_ = v___x_6562_;
goto v_reusejp_6572_;
}
else
{
lean_object* v_reuseFailAlloc_6577_; 
v_reuseFailAlloc_6577_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_6577_, 0, v_array_6542_);
lean_ctor_set(v_reuseFailAlloc_6577_, 1, v___x_6571_);
lean_ctor_set(v_reuseFailAlloc_6577_, 2, v_stop_6544_);
v___x_6573_ = v_reuseFailAlloc_6577_;
goto v_reusejp_6572_;
}
v_reusejp_6572_:
{
lean_object* v___x_6574_; lean_object* v___x_6575_; lean_object* v___f_6576_; 
v___x_6574_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_6574_, 0, v___x_6545_);
v___x_6575_ = lean_box(v___x_6565_);
v___f_6576_ = lean_alloc_closure((void*)(l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__11___redArg___lam__5___boxed), 13, 8);
lean_closure_set(v___f_6576_, 0, v___x_6522_);
lean_closure_set(v___f_6576_, 1, v___x_6574_);
lean_closure_set(v___f_6576_, 2, v___f_6570_);
lean_closure_set(v___f_6576_, 3, v___x_6575_);
lean_closure_set(v___f_6576_, 4, v_fst_6489_);
lean_closure_set(v___f_6576_, 5, v___x_6548_);
lean_closure_set(v___f_6576_, 6, v___x_6526_);
lean_closure_set(v___f_6576_, 7, v___x_6573_);
v___y_6461_ = v___f_6576_;
goto v___jp_6460_;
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
v___jp_6460_:
{
lean_object* v___x_6462_; 
lean_inc(v___y_6458_);
lean_inc_ref(v___y_6457_);
lean_inc(v___y_6456_);
lean_inc_ref(v___y_6455_);
v___x_6462_ = lean_apply_5(v___y_6461_, v___y_6455_, v___y_6456_, v___y_6457_, v___y_6458_, lean_box(0));
if (lean_ptr_tag(v___x_6462_) == 0)
{
lean_object* v_a_6463_; lean_object* v___x_6465_; uint8_t v_isShared_6466_; uint8_t v_isSharedCheck_6475_; 
v_a_6463_ = lean_ctor_get(v___x_6462_, 0);
v_isSharedCheck_6475_ = !lean_is_exclusive(v___x_6462_);
if (v_isSharedCheck_6475_ == 0)
{
v___x_6465_ = v___x_6462_;
v_isShared_6466_ = v_isSharedCheck_6475_;
goto v_resetjp_6464_;
}
else
{
lean_inc(v_a_6463_);
lean_dec(v___x_6462_);
v___x_6465_ = lean_box(0);
v_isShared_6466_ = v_isSharedCheck_6475_;
goto v_resetjp_6464_;
}
v_resetjp_6464_:
{
if (lean_obj_tag(v_a_6463_) == 0)
{
lean_object* v_a_6467_; lean_object* v___x_6469_; 
lean_dec(v_a_6453_);
lean_dec(v_extraEqualities_6452_);
lean_dec_ref(v_onAlt_6451_);
v_a_6467_ = lean_ctor_get(v_a_6463_, 0);
lean_inc(v_a_6467_);
lean_dec_ref_known(v_a_6463_, 1);
if (v_isShared_6466_ == 0)
{
lean_ctor_set(v___x_6465_, 0, v_a_6467_);
v___x_6469_ = v___x_6465_;
goto v_reusejp_6468_;
}
else
{
lean_object* v_reuseFailAlloc_6470_; 
v_reuseFailAlloc_6470_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_6470_, 0, v_a_6467_);
v___x_6469_ = v_reuseFailAlloc_6470_;
goto v_reusejp_6468_;
}
v_reusejp_6468_:
{
return v___x_6469_;
}
}
else
{
lean_object* v_a_6471_; lean_object* v___x_6472_; lean_object* v___x_6473_; 
lean_del_object(v___x_6465_);
v_a_6471_ = lean_ctor_get(v_a_6463_, 0);
lean_inc(v_a_6471_);
lean_dec_ref_known(v_a_6463_, 1);
v___x_6472_ = lean_unsigned_to_nat(1u);
v___x_6473_ = lean_nat_add(v_a_6453_, v___x_6472_);
lean_dec(v_a_6453_);
v_a_6453_ = v___x_6473_;
v_b_6454_ = v_a_6471_;
goto _start;
}
}
}
else
{
lean_object* v_a_6476_; lean_object* v___x_6478_; uint8_t v_isShared_6479_; uint8_t v_isSharedCheck_6483_; 
lean_dec(v_a_6453_);
lean_dec(v_extraEqualities_6452_);
lean_dec_ref(v_onAlt_6451_);
v_a_6476_ = lean_ctor_get(v___x_6462_, 0);
v_isSharedCheck_6483_ = !lean_is_exclusive(v___x_6462_);
if (v_isSharedCheck_6483_ == 0)
{
v___x_6478_ = v___x_6462_;
v_isShared_6479_ = v_isSharedCheck_6483_;
goto v_resetjp_6477_;
}
else
{
lean_inc(v_a_6476_);
lean_dec(v___x_6462_);
v___x_6478_ = lean_box(0);
v_isShared_6479_ = v_isSharedCheck_6483_;
goto v_resetjp_6477_;
}
v_resetjp_6477_:
{
lean_object* v___x_6481_; 
if (v_isShared_6479_ == 0)
{
v___x_6481_ = v___x_6478_;
goto v_reusejp_6480_;
}
else
{
lean_object* v_reuseFailAlloc_6482_; 
v_reuseFailAlloc_6482_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_6482_, 0, v_a_6476_);
v___x_6481_ = v_reuseFailAlloc_6482_;
goto v_reusejp_6480_;
}
v_reusejp_6480_:
{
return v___x_6481_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__11___redArg___boxed(lean_object* v_upperBound_6598_, lean_object* v_onAlt_6599_, lean_object* v_extraEqualities_6600_, lean_object* v_a_6601_, lean_object* v_b_6602_, lean_object* v___y_6603_, lean_object* v___y_6604_, lean_object* v___y_6605_, lean_object* v___y_6606_, lean_object* v___y_6607_){
_start:
{
lean_object* v_res_6608_; 
v_res_6608_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__11___redArg(v_upperBound_6598_, v_onAlt_6599_, v_extraEqualities_6600_, v_a_6601_, v_b_6602_, v___y_6603_, v___y_6604_, v___y_6605_, v___y_6606_);
lean_dec(v___y_6606_);
lean_dec_ref(v___y_6605_);
lean_dec(v___y_6604_);
lean_dec_ref(v___y_6603_);
lean_dec(v_upperBound_6598_);
return v_res_6608_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_getMatcherInfo_x3f___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__16___redArg(lean_object* v_declName_6609_, lean_object* v___y_6610_){
_start:
{
lean_object* v___x_6612_; lean_object* v_env_6613_; lean_object* v___x_6614_; lean_object* v___x_6615_; 
v___x_6612_ = lean_st_ref_get(v___y_6610_);
v_env_6613_ = lean_ctor_get(v___x_6612_, 0);
lean_inc_ref(v_env_6613_);
lean_dec(v___x_6612_);
v___x_6614_ = l_Lean_Meta_Match_Extension_getMatcherInfo_x3f(v_env_6613_, v_declName_6609_);
lean_dec_ref(v_env_6613_);
v___x_6615_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_6615_, 0, v___x_6614_);
return v___x_6615_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_getMatcherInfo_x3f___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__16___redArg___boxed(lean_object* v_declName_6616_, lean_object* v___y_6617_, lean_object* v___y_6618_){
_start:
{
lean_object* v_res_6619_; 
v_res_6619_ = l_Lean_Meta_getMatcherInfo_x3f___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__16___redArg(v_declName_6616_, v___y_6617_);
lean_dec(v___y_6617_);
return v_res_6619_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4(lean_object* v_matcherApp_6622_, uint8_t v_useSplitter_6623_, uint8_t v_addEqualities_6624_, lean_object* v_onParams_6625_, lean_object* v_onMotive_6626_, lean_object* v_onAlt_6627_, lean_object* v_onRemaining_6628_, lean_object* v___y_6629_, lean_object* v___y_6630_, lean_object* v___y_6631_, lean_object* v___y_6632_){
_start:
{
lean_object* v___x_6634_; lean_object* v_env_6635_; lean_object* v_toMatcherInfo_6636_; lean_object* v_matcherName_6637_; lean_object* v_matcherLevels_6638_; lean_object* v_params_6639_; lean_object* v_motive_6640_; lean_object* v_discrs_6641_; lean_object* v_alts_6642_; lean_object* v_remaining_6643_; lean_object* v___y_6645_; lean_object* v___y_6646_; lean_object* v___y_6647_; lean_object* v___y_6648_; lean_object* v___y_6649_; lean_object* v___y_6650_; lean_object* v___y_6651_; lean_object* v___y_6652_; lean_object* v___y_6653_; lean_object* v___y_6654_; lean_object* v___y_6655_; lean_object* v___y_6656_; lean_object* v___y_6657_; uint8_t v_isCasesOn_6742_; lean_object* v___y_6744_; lean_object* v___y_6745_; lean_object* v___y_6746_; lean_object* v___y_6747_; lean_object* v___y_6748_; lean_object* v___y_6749_; size_t v___y_6750_; lean_object* v_matcherLevels_6751_; lean_object* v___y_6752_; lean_object* v___y_6753_; lean_object* v___y_6754_; lean_object* v___y_6755_; lean_object* v_numDiscrEqs_6947_; lean_object* v___y_6948_; lean_object* v___y_6949_; lean_object* v___y_6950_; lean_object* v___y_6951_; 
v___x_6634_ = lean_st_ref_get(v___y_6632_);
v_env_6635_ = lean_ctor_get(v___x_6634_, 0);
lean_inc_ref(v_env_6635_);
lean_dec(v___x_6634_);
v_toMatcherInfo_6636_ = lean_ctor_get(v_matcherApp_6622_, 0);
lean_inc_ref(v_toMatcherInfo_6636_);
v_matcherName_6637_ = lean_ctor_get(v_matcherApp_6622_, 1);
lean_inc_n(v_matcherName_6637_, 2);
v_matcherLevels_6638_ = lean_ctor_get(v_matcherApp_6622_, 2);
v_params_6639_ = lean_ctor_get(v_matcherApp_6622_, 3);
v_motive_6640_ = lean_ctor_get(v_matcherApp_6622_, 4);
v_discrs_6641_ = lean_ctor_get(v_matcherApp_6622_, 5);
v_alts_6642_ = lean_ctor_get(v_matcherApp_6622_, 6);
lean_inc_ref(v_alts_6642_);
v_remaining_6643_ = lean_ctor_get(v_matcherApp_6622_, 7);
lean_inc_ref(v_remaining_6643_);
v_isCasesOn_6742_ = l_Lean_isCasesOnRecursor(v_env_6635_, v_matcherName_6637_);
lean_dec_ref(v_env_6635_);
if (v_isCasesOn_6742_ == 0)
{
lean_object* v___x_7002_; lean_object* v_a_7003_; 
lean_inc(v_matcherName_6637_);
v___x_7002_ = l_Lean_Meta_getMatcherInfo_x3f___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__16___redArg(v_matcherName_6637_, v___y_6632_);
v_a_7003_ = lean_ctor_get(v___x_7002_, 0);
lean_inc(v_a_7003_);
lean_dec_ref(v___x_7002_);
if (!lean_is_scalar(v_a_7003_))
{
lean_object* v_val_7018_; lean_object* v___x_7019_; 
v_val_7018_ = lean_ctor_get(v_a_7003_, 0);
lean_inc(v_val_7018_);
lean_dec_ref_known(v_a_7003_, 1);
v___x_7019_ = l_Lean_Meta_Match_MatcherInfo_getNumDiscrEqs(v_val_7018_);
lean_dec(v_val_7018_);
v_numDiscrEqs_6947_ = v___x_7019_;
v___y_6948_ = v___y_6629_;
v___y_6949_ = v___y_6630_;
v___y_6950_ = v___y_6631_;
v___y_6951_ = v___y_6632_;
goto v___jp_6946_;
}
else
{
lean_object* v___x_7004_; lean_object* v___x_7005_; lean_object* v___x_7006_; lean_object* v___x_7007_; lean_object* v___x_7008_; lean_object* v___x_7009_; lean_object* v_a_7010_; lean_object* v___x_7012_; uint8_t v_isShared_7013_; uint8_t v_isSharedCheck_7017_; 
lean_dec_ref(v_remaining_6643_);
lean_dec_ref(v_alts_6642_);
lean_dec_ref(v_toMatcherInfo_6636_);
lean_dec_ref(v_onRemaining_6628_);
lean_dec_ref(v_onAlt_6627_);
lean_dec_ref(v_onMotive_6626_);
lean_dec_ref(v_onParams_6625_);
lean_dec_ref(v_matcherApp_6622_);
v___x_7004_ = lean_obj_once(&l_Lean_Meta_MatcherApp_transform___redArg___lam__63___closed__1, &l_Lean_Meta_MatcherApp_transform___redArg___lam__63___closed__1_once, _init_l_Lean_Meta_MatcherApp_transform___redArg___lam__63___closed__1);
v___x_7005_ = l_Lean_MessageData_ofName(v_matcherName_6637_);
v___x_7006_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_7006_, 0, v___x_7004_);
lean_ctor_set(v___x_7006_, 1, v___x_7005_);
v___x_7007_ = lean_obj_once(&l_Lean_Meta_MatcherApp_transform___redArg___lam__63___closed__3, &l_Lean_Meta_MatcherApp_transform___redArg___lam__63___closed__3_once, _init_l_Lean_Meta_MatcherApp_transform___redArg___lam__63___closed__3);
v___x_7008_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_7008_, 0, v___x_7006_);
lean_ctor_set(v___x_7008_, 1, v___x_7007_);
v___x_7009_ = l_Lean_throwError___at___00__private_Lean_Meta_Match_MatcherApp_Transform_0__Lean_Meta_MatcherApp_updateAlts_spec__0___redArg(v___x_7008_, v___y_6629_, v___y_6630_, v___y_6631_, v___y_6632_);
v_a_7010_ = lean_ctor_get(v___x_7009_, 0);
v_isSharedCheck_7017_ = !lean_is_exclusive(v___x_7009_);
if (v_isSharedCheck_7017_ == 0)
{
v___x_7012_ = v___x_7009_;
v_isShared_7013_ = v_isSharedCheck_7017_;
goto v_resetjp_7011_;
}
else
{
lean_inc(v_a_7010_);
lean_dec(v___x_7009_);
v___x_7012_ = lean_box(0);
v_isShared_7013_ = v_isSharedCheck_7017_;
goto v_resetjp_7011_;
}
v_resetjp_7011_:
{
lean_object* v___x_7015_; 
if (v_isShared_7013_ == 0)
{
v___x_7015_ = v___x_7012_;
goto v_reusejp_7014_;
}
else
{
lean_object* v_reuseFailAlloc_7016_; 
v_reuseFailAlloc_7016_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_7016_, 0, v_a_7010_);
v___x_7015_ = v_reuseFailAlloc_7016_;
goto v_reusejp_7014_;
}
v_reusejp_7014_:
{
return v___x_7015_;
}
}
}
}
else
{
lean_object* v___x_7020_; 
v___x_7020_ = lean_unsigned_to_nat(0u);
v_numDiscrEqs_6947_ = v___x_7020_;
v___y_6948_ = v___y_6629_;
v___y_6949_ = v___y_6630_;
v___y_6950_ = v___y_6631_;
v___y_6951_ = v___y_6632_;
goto v___jp_6946_;
}
v___jp_6644_:
{
lean_object* v___x_6658_; lean_object* v___x_6659_; lean_object* v_aux_6660_; lean_object* v_aux_6661_; lean_object* v_aux_6662_; lean_object* v___x_6663_; lean_object* v___x_6664_; lean_object* v___x_6665_; lean_object* v___f_6666_; uint8_t v___x_6667_; lean_object* v___x_6668_; lean_object* v___x_6669_; lean_object* v___x_6670_; 
lean_inc_ref(v___y_6648_);
v___x_6658_ = lean_array_to_list(v___y_6648_);
lean_inc(v_matcherName_6637_);
v___x_6659_ = l_Lean_mkConst(v_matcherName_6637_, v___x_6658_);
v_aux_6660_ = l_Lean_mkAppN(v___x_6659_, v___y_6649_);
lean_inc_ref(v___y_6657_);
v_aux_6661_ = l_Lean_Expr_app___override(v_aux_6660_, v___y_6657_);
v_aux_6662_ = l_Lean_mkAppN(v_aux_6661_, v___y_6654_);
v___x_6663_ = lean_obj_once(&l_Lean_Meta_MatcherApp_transform___redArg___lam__55___closed__1, &l_Lean_Meta_MatcherApp_transform___redArg___lam__55___closed__1_once, _init_l_Lean_Meta_MatcherApp_transform___redArg___lam__55___closed__1);
lean_inc_ref_n(v_aux_6662_, 2);
v___x_6664_ = l_Lean_indentExpr(v_aux_6662_);
v___x_6665_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_6665_, 0, v___x_6663_);
lean_ctor_set(v___x_6665_, 1, v___x_6664_);
v___f_6666_ = lean_alloc_closure((void*)(l_Lean_Meta_MatcherApp_transform___redArg___lam__32), 2, 1);
lean_closure_set(v___f_6666_, 0, v___x_6665_);
v___x_6667_ = 0;
v___x_6668_ = lean_box(v___x_6667_);
v___x_6669_ = lean_alloc_closure((void*)(l_Lean_Meta_check___boxed), 7, 2);
lean_closure_set(v___x_6669_, 0, v_aux_6662_);
lean_closure_set(v___x_6669_, 1, v___x_6668_);
v___x_6670_ = l_Lean_Meta_mapErrorImp___redArg(v___x_6669_, v___f_6666_, v___y_6652_, v___y_6650_, v___y_6656_, v___y_6651_);
if (lean_ptr_tag(v___x_6670_) == 0)
{
lean_object* v___x_6671_; lean_object* v___x_6672_; 
lean_dec_ref_known(v___x_6670_, 1);
v___x_6671_ = lean_array_get_size(v_alts_6642_);
v___x_6672_ = l_Lean_Meta_inferArgumentTypesN(v___x_6671_, v_aux_6662_, v___y_6652_, v___y_6650_, v___y_6656_, v___y_6651_);
if (lean_ptr_tag(v___x_6672_) == 0)
{
lean_object* v_a_6673_; lean_object* v___x_6674_; lean_object* v___x_6675_; lean_object* v___x_6676_; lean_object* v___x_6677_; lean_object* v___x_6678_; lean_object* v___x_6679_; lean_object* v___x_6680_; lean_object* v___x_6681_; lean_object* v___x_6682_; lean_object* v___x_6683_; 
v_a_6673_ = lean_ctor_get(v___x_6672_, 0);
lean_inc(v_a_6673_);
lean_dec_ref_known(v___x_6672_, 1);
v___x_6674_ = l_Lean_Meta_MatcherApp_altNumParams(v_matcherApp_6622_);
v___x_6675_ = lean_array_get_size(v___x_6674_);
v___x_6676_ = lean_array_get_size(v_a_6673_);
lean_inc_n(v___y_6655_, 3);
v___x_6677_ = l_Array_toSubarray___redArg(v_alts_6642_, v___y_6655_, v___x_6671_);
v___x_6678_ = l_Array_toSubarray___redArg(v___x_6674_, v___y_6655_, v___x_6675_);
v___x_6679_ = l_Array_toSubarray___redArg(v_a_6673_, v___y_6655_, v___x_6676_);
v___x_6680_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_6680_, 0, v___x_6678_);
lean_ctor_set(v___x_6680_, 1, v___x_6679_);
v___x_6681_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_6681_, 0, v___x_6677_);
lean_ctor_set(v___x_6681_, 1, v___x_6680_);
lean_inc_ref(v___y_6645_);
v___x_6682_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_6682_, 0, v___y_6645_);
lean_ctor_set(v___x_6682_, 1, v___x_6681_);
v___x_6683_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__11___redArg(v___x_6671_, v_onAlt_6627_, v___y_6646_, v___y_6655_, v___x_6682_, v___y_6652_, v___y_6650_, v___y_6656_, v___y_6651_);
if (lean_ptr_tag(v___x_6683_) == 0)
{
lean_object* v_a_6684_; lean_object* v_fst_6685_; lean_object* v___x_6686_; 
v_a_6684_ = lean_ctor_get(v___x_6683_, 0);
lean_inc(v_a_6684_);
lean_dec_ref_known(v___x_6683_, 1);
v_fst_6685_ = lean_ctor_get(v_a_6684_, 0);
lean_inc(v_fst_6685_);
lean_dec(v_a_6684_);
lean_inc(v___y_6651_);
lean_inc_ref(v___y_6656_);
lean_inc(v___y_6650_);
lean_inc_ref(v___y_6652_);
v___x_6686_ = lean_apply_6(v_onRemaining_6628_, v_remaining_6643_, v___y_6652_, v___y_6650_, v___y_6656_, v___y_6651_, lean_box(0));
if (lean_ptr_tag(v___x_6686_) == 0)
{
lean_object* v_a_6687_; lean_object* v___x_6689_; uint8_t v_isShared_6690_; uint8_t v_isSharedCheck_6709_; 
v_a_6687_ = lean_ctor_get(v___x_6686_, 0);
v_isSharedCheck_6709_ = !lean_is_exclusive(v___x_6686_);
if (v_isSharedCheck_6709_ == 0)
{
v___x_6689_ = v___x_6686_;
v_isShared_6690_ = v_isSharedCheck_6709_;
goto v_resetjp_6688_;
}
else
{
lean_inc(v_a_6687_);
lean_dec(v___x_6686_);
v___x_6689_ = lean_box(0);
v_isShared_6690_ = v_isSharedCheck_6709_;
goto v_resetjp_6688_;
}
v_resetjp_6688_:
{
lean_object* v_numParams_6691_; lean_object* v_numDiscrs_6692_; lean_object* v_altInfos_6693_; lean_object* v_uElimPos_x3f_6694_; lean_object* v_overlaps_6695_; lean_object* v___x_6697_; uint8_t v_isShared_6698_; uint8_t v_isSharedCheck_6707_; 
v_numParams_6691_ = lean_ctor_get(v_toMatcherInfo_6636_, 0);
v_numDiscrs_6692_ = lean_ctor_get(v_toMatcherInfo_6636_, 1);
v_altInfos_6693_ = lean_ctor_get(v_toMatcherInfo_6636_, 2);
v_uElimPos_x3f_6694_ = lean_ctor_get(v_toMatcherInfo_6636_, 3);
v_overlaps_6695_ = lean_ctor_get(v_toMatcherInfo_6636_, 5);
v_isSharedCheck_6707_ = !lean_is_exclusive(v_toMatcherInfo_6636_);
if (v_isSharedCheck_6707_ == 0)
{
lean_object* v_unused_6708_; 
v_unused_6708_ = lean_ctor_get(v_toMatcherInfo_6636_, 4);
lean_dec(v_unused_6708_);
v___x_6697_ = v_toMatcherInfo_6636_;
v_isShared_6698_ = v_isSharedCheck_6707_;
goto v_resetjp_6696_;
}
else
{
lean_inc(v_overlaps_6695_);
lean_inc(v_uElimPos_x3f_6694_);
lean_inc(v_altInfos_6693_);
lean_inc(v_numDiscrs_6692_);
lean_inc(v_numParams_6691_);
lean_dec(v_toMatcherInfo_6636_);
v___x_6697_ = lean_box(0);
v_isShared_6698_ = v_isSharedCheck_6707_;
goto v_resetjp_6696_;
}
v_resetjp_6696_:
{
lean_object* v_remaining_x27_6699_; lean_object* v___x_6701_; 
v_remaining_x27_6699_ = l_Array_append___redArg(v___y_6647_, v_a_6687_);
lean_dec(v_a_6687_);
if (v_isShared_6698_ == 0)
{
lean_ctor_set(v___x_6697_, 4, v___y_6653_);
v___x_6701_ = v___x_6697_;
goto v_reusejp_6700_;
}
else
{
lean_object* v_reuseFailAlloc_6706_; 
v_reuseFailAlloc_6706_ = lean_alloc_ctor(0, 6, 0);
lean_ctor_set(v_reuseFailAlloc_6706_, 0, v_numParams_6691_);
lean_ctor_set(v_reuseFailAlloc_6706_, 1, v_numDiscrs_6692_);
lean_ctor_set(v_reuseFailAlloc_6706_, 2, v_altInfos_6693_);
lean_ctor_set(v_reuseFailAlloc_6706_, 3, v_uElimPos_x3f_6694_);
lean_ctor_set(v_reuseFailAlloc_6706_, 4, v___y_6653_);
lean_ctor_set(v_reuseFailAlloc_6706_, 5, v_overlaps_6695_);
v___x_6701_ = v_reuseFailAlloc_6706_;
goto v_reusejp_6700_;
}
v_reusejp_6700_:
{
lean_object* v___x_6702_; lean_object* v___x_6704_; 
v___x_6702_ = lean_alloc_ctor(0, 8, 0);
lean_ctor_set(v___x_6702_, 0, v___x_6701_);
lean_ctor_set(v___x_6702_, 1, v_matcherName_6637_);
lean_ctor_set(v___x_6702_, 2, v___y_6648_);
lean_ctor_set(v___x_6702_, 3, v___y_6649_);
lean_ctor_set(v___x_6702_, 4, v___y_6657_);
lean_ctor_set(v___x_6702_, 5, v___y_6654_);
lean_ctor_set(v___x_6702_, 6, v_fst_6685_);
lean_ctor_set(v___x_6702_, 7, v_remaining_x27_6699_);
if (v_isShared_6690_ == 0)
{
lean_ctor_set(v___x_6689_, 0, v___x_6702_);
v___x_6704_ = v___x_6689_;
goto v_reusejp_6703_;
}
else
{
lean_object* v_reuseFailAlloc_6705_; 
v_reuseFailAlloc_6705_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_6705_, 0, v___x_6702_);
v___x_6704_ = v_reuseFailAlloc_6705_;
goto v_reusejp_6703_;
}
v_reusejp_6703_:
{
return v___x_6704_;
}
}
}
}
}
else
{
lean_object* v_a_6710_; lean_object* v___x_6712_; uint8_t v_isShared_6713_; uint8_t v_isSharedCheck_6717_; 
lean_dec(v_fst_6685_);
lean_dec_ref(v___y_6657_);
lean_dec_ref(v___y_6654_);
lean_dec_ref(v___y_6653_);
lean_dec_ref(v___y_6649_);
lean_dec_ref(v___y_6648_);
lean_dec(v___y_6647_);
lean_dec(v_matcherName_6637_);
lean_dec_ref(v_toMatcherInfo_6636_);
v_a_6710_ = lean_ctor_get(v___x_6686_, 0);
v_isSharedCheck_6717_ = !lean_is_exclusive(v___x_6686_);
if (v_isSharedCheck_6717_ == 0)
{
v___x_6712_ = v___x_6686_;
v_isShared_6713_ = v_isSharedCheck_6717_;
goto v_resetjp_6711_;
}
else
{
lean_inc(v_a_6710_);
lean_dec(v___x_6686_);
v___x_6712_ = lean_box(0);
v_isShared_6713_ = v_isSharedCheck_6717_;
goto v_resetjp_6711_;
}
v_resetjp_6711_:
{
lean_object* v___x_6715_; 
if (v_isShared_6713_ == 0)
{
v___x_6715_ = v___x_6712_;
goto v_reusejp_6714_;
}
else
{
lean_object* v_reuseFailAlloc_6716_; 
v_reuseFailAlloc_6716_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_6716_, 0, v_a_6710_);
v___x_6715_ = v_reuseFailAlloc_6716_;
goto v_reusejp_6714_;
}
v_reusejp_6714_:
{
return v___x_6715_;
}
}
}
}
else
{
lean_object* v_a_6718_; lean_object* v___x_6720_; uint8_t v_isShared_6721_; uint8_t v_isSharedCheck_6725_; 
lean_dec_ref(v___y_6657_);
lean_dec_ref(v___y_6654_);
lean_dec_ref(v___y_6653_);
lean_dec_ref(v___y_6649_);
lean_dec_ref(v___y_6648_);
lean_dec(v___y_6647_);
lean_dec_ref(v_remaining_6643_);
lean_dec(v_matcherName_6637_);
lean_dec_ref(v_toMatcherInfo_6636_);
lean_dec_ref(v_onRemaining_6628_);
v_a_6718_ = lean_ctor_get(v___x_6683_, 0);
v_isSharedCheck_6725_ = !lean_is_exclusive(v___x_6683_);
if (v_isSharedCheck_6725_ == 0)
{
v___x_6720_ = v___x_6683_;
v_isShared_6721_ = v_isSharedCheck_6725_;
goto v_resetjp_6719_;
}
else
{
lean_inc(v_a_6718_);
lean_dec(v___x_6683_);
v___x_6720_ = lean_box(0);
v_isShared_6721_ = v_isSharedCheck_6725_;
goto v_resetjp_6719_;
}
v_resetjp_6719_:
{
lean_object* v___x_6723_; 
if (v_isShared_6721_ == 0)
{
v___x_6723_ = v___x_6720_;
goto v_reusejp_6722_;
}
else
{
lean_object* v_reuseFailAlloc_6724_; 
v_reuseFailAlloc_6724_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_6724_, 0, v_a_6718_);
v___x_6723_ = v_reuseFailAlloc_6724_;
goto v_reusejp_6722_;
}
v_reusejp_6722_:
{
return v___x_6723_;
}
}
}
}
else
{
lean_object* v_a_6726_; lean_object* v___x_6728_; uint8_t v_isShared_6729_; uint8_t v_isSharedCheck_6733_; 
lean_dec_ref(v___y_6657_);
lean_dec(v___y_6655_);
lean_dec_ref(v___y_6654_);
lean_dec_ref(v___y_6653_);
lean_dec_ref(v___y_6649_);
lean_dec_ref(v___y_6648_);
lean_dec(v___y_6647_);
lean_dec(v___y_6646_);
lean_dec_ref(v_remaining_6643_);
lean_dec_ref(v_alts_6642_);
lean_dec(v_matcherName_6637_);
lean_dec_ref(v_toMatcherInfo_6636_);
lean_dec_ref(v_onRemaining_6628_);
lean_dec_ref(v_onAlt_6627_);
lean_dec_ref(v_matcherApp_6622_);
v_a_6726_ = lean_ctor_get(v___x_6672_, 0);
v_isSharedCheck_6733_ = !lean_is_exclusive(v___x_6672_);
if (v_isSharedCheck_6733_ == 0)
{
v___x_6728_ = v___x_6672_;
v_isShared_6729_ = v_isSharedCheck_6733_;
goto v_resetjp_6727_;
}
else
{
lean_inc(v_a_6726_);
lean_dec(v___x_6672_);
v___x_6728_ = lean_box(0);
v_isShared_6729_ = v_isSharedCheck_6733_;
goto v_resetjp_6727_;
}
v_resetjp_6727_:
{
lean_object* v___x_6731_; 
if (v_isShared_6729_ == 0)
{
v___x_6731_ = v___x_6728_;
goto v_reusejp_6730_;
}
else
{
lean_object* v_reuseFailAlloc_6732_; 
v_reuseFailAlloc_6732_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_6732_, 0, v_a_6726_);
v___x_6731_ = v_reuseFailAlloc_6732_;
goto v_reusejp_6730_;
}
v_reusejp_6730_:
{
return v___x_6731_;
}
}
}
}
else
{
lean_object* v_a_6734_; lean_object* v___x_6736_; uint8_t v_isShared_6737_; uint8_t v_isSharedCheck_6741_; 
lean_dec_ref(v_aux_6662_);
lean_dec_ref(v___y_6657_);
lean_dec(v___y_6655_);
lean_dec_ref(v___y_6654_);
lean_dec_ref(v___y_6653_);
lean_dec_ref(v___y_6649_);
lean_dec_ref(v___y_6648_);
lean_dec(v___y_6647_);
lean_dec(v___y_6646_);
lean_dec_ref(v_remaining_6643_);
lean_dec_ref(v_alts_6642_);
lean_dec(v_matcherName_6637_);
lean_dec_ref(v_toMatcherInfo_6636_);
lean_dec_ref(v_onRemaining_6628_);
lean_dec_ref(v_onAlt_6627_);
lean_dec_ref(v_matcherApp_6622_);
v_a_6734_ = lean_ctor_get(v___x_6670_, 0);
v_isSharedCheck_6741_ = !lean_is_exclusive(v___x_6670_);
if (v_isSharedCheck_6741_ == 0)
{
v___x_6736_ = v___x_6670_;
v_isShared_6737_ = v_isSharedCheck_6741_;
goto v_resetjp_6735_;
}
else
{
lean_inc(v_a_6734_);
lean_dec(v___x_6670_);
v___x_6736_ = lean_box(0);
v_isShared_6737_ = v_isSharedCheck_6741_;
goto v_resetjp_6735_;
}
v_resetjp_6735_:
{
lean_object* v___x_6739_; 
if (v_isShared_6737_ == 0)
{
v___x_6739_ = v___x_6736_;
goto v_reusejp_6738_;
}
else
{
lean_object* v_reuseFailAlloc_6740_; 
v_reuseFailAlloc_6740_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_6740_, 0, v_a_6734_);
v___x_6739_ = v_reuseFailAlloc_6740_;
goto v_reusejp_6738_;
}
v_reusejp_6738_:
{
return v___x_6739_;
}
}
}
}
v___jp_6743_:
{
lean_object* v___x_6756_; lean_object* v_remaining_x27_6757_; lean_object* v___x_6758_; lean_object* v___x_6759_; lean_object* v___x_6760_; lean_object* v___x_6761_; lean_object* v___x_6762_; lean_object* v___x_6763_; size_t v_sz_6764_; lean_object* v___x_6765_; 
v___x_6756_ = lean_unsigned_to_nat(0u);
v_remaining_x27_6757_ = ((lean_object*)(l_Lean_Meta_MatcherApp_refineThrough___lam__0___closed__0));
v___x_6758_ = l_Array_reverse___redArg(v___y_6746_);
v___x_6759_ = lean_array_get_size(v___x_6758_);
v___x_6760_ = l_Array_toSubarray___redArg(v___x_6758_, v___x_6756_, v___x_6759_);
lean_inc_ref(v___y_6745_);
v___x_6761_ = l_Array_reverse___redArg(v___y_6745_);
v___x_6762_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_6762_, 0, v___x_6756_);
lean_ctor_set(v___x_6762_, 1, v___x_6760_);
v___x_6763_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_6763_, 0, v_remaining_x27_6757_);
lean_ctor_set(v___x_6763_, 1, v___x_6762_);
v_sz_6764_ = lean_array_size(v___x_6761_);
v___x_6765_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__9(v___x_6761_, v_sz_6764_, v___y_6750_, v___x_6763_, v___y_6752_, v___y_6753_, v___y_6754_, v___y_6755_);
lean_dec_ref(v___x_6761_);
if (lean_ptr_tag(v___x_6765_) == 0)
{
lean_object* v_a_6766_; lean_object* v_snd_6767_; 
v_a_6766_ = lean_ctor_get(v___x_6765_, 0);
lean_inc(v_a_6766_);
lean_dec_ref_known(v___x_6765_, 1);
v_snd_6767_ = lean_ctor_get(v_a_6766_, 1);
lean_inc(v_snd_6767_);
if (v_useSplitter_6623_ == 0)
{
lean_object* v_fst_6768_; lean_object* v_fst_6769_; 
lean_dec(v___y_6749_);
v_fst_6768_ = lean_ctor_get(v_a_6766_, 0);
lean_inc(v_fst_6768_);
lean_dec(v_a_6766_);
v_fst_6769_ = lean_ctor_get(v_snd_6767_, 0);
lean_inc(v_fst_6769_);
lean_dec(v_snd_6767_);
v___y_6645_ = v_remaining_x27_6757_;
v___y_6646_ = v_fst_6769_;
v___y_6647_ = v_fst_6768_;
v___y_6648_ = v_matcherLevels_6751_;
v___y_6649_ = v___y_6747_;
v___y_6650_ = v___y_6753_;
v___y_6651_ = v___y_6755_;
v___y_6652_ = v___y_6752_;
v___y_6653_ = v___y_6744_;
v___y_6654_ = v___y_6745_;
v___y_6655_ = v___x_6756_;
v___y_6656_ = v___y_6754_;
v___y_6657_ = v___y_6748_;
goto v___jp_6644_;
}
else
{
if (v_isCasesOn_6742_ == 0)
{
lean_object* v___x_6771_; uint8_t v_isShared_6772_; uint8_t v_isSharedCheck_6927_; 
v_isSharedCheck_6927_ = !lean_is_exclusive(v_matcherApp_6622_);
if (v_isSharedCheck_6927_ == 0)
{
lean_object* v_unused_6928_; lean_object* v_unused_6929_; lean_object* v_unused_6930_; lean_object* v_unused_6931_; lean_object* v_unused_6932_; lean_object* v_unused_6933_; lean_object* v_unused_6934_; lean_object* v_unused_6935_; 
v_unused_6928_ = lean_ctor_get(v_matcherApp_6622_, 7);
lean_dec(v_unused_6928_);
v_unused_6929_ = lean_ctor_get(v_matcherApp_6622_, 6);
lean_dec(v_unused_6929_);
v_unused_6930_ = lean_ctor_get(v_matcherApp_6622_, 5);
lean_dec(v_unused_6930_);
v_unused_6931_ = lean_ctor_get(v_matcherApp_6622_, 4);
lean_dec(v_unused_6931_);
v_unused_6932_ = lean_ctor_get(v_matcherApp_6622_, 3);
lean_dec(v_unused_6932_);
v_unused_6933_ = lean_ctor_get(v_matcherApp_6622_, 2);
lean_dec(v_unused_6933_);
v_unused_6934_ = lean_ctor_get(v_matcherApp_6622_, 1);
lean_dec(v_unused_6934_);
v_unused_6935_ = lean_ctor_get(v_matcherApp_6622_, 0);
lean_dec(v_unused_6935_);
v___x_6771_ = v_matcherApp_6622_;
v_isShared_6772_ = v_isSharedCheck_6927_;
goto v_resetjp_6770_;
}
else
{
lean_dec(v_matcherApp_6622_);
v___x_6771_ = lean_box(0);
v_isShared_6772_ = v_isSharedCheck_6927_;
goto v_resetjp_6770_;
}
v_resetjp_6770_:
{
lean_object* v_fst_6773_; lean_object* v___x_6775_; uint8_t v_isShared_6776_; uint8_t v_isSharedCheck_6925_; 
v_fst_6773_ = lean_ctor_get(v_a_6766_, 0);
v_isSharedCheck_6925_ = !lean_is_exclusive(v_a_6766_);
if (v_isSharedCheck_6925_ == 0)
{
lean_object* v_unused_6926_; 
v_unused_6926_ = lean_ctor_get(v_a_6766_, 1);
lean_dec(v_unused_6926_);
v___x_6775_ = v_a_6766_;
v_isShared_6776_ = v_isSharedCheck_6925_;
goto v_resetjp_6774_;
}
else
{
lean_inc(v_fst_6773_);
lean_dec(v_a_6766_);
v___x_6775_ = lean_box(0);
v_isShared_6776_ = v_isSharedCheck_6925_;
goto v_resetjp_6774_;
}
v_resetjp_6774_:
{
lean_object* v_fst_6777_; lean_object* v___x_6779_; uint8_t v_isShared_6780_; uint8_t v_isSharedCheck_6923_; 
v_fst_6777_ = lean_ctor_get(v_snd_6767_, 0);
v_isSharedCheck_6923_ = !lean_is_exclusive(v_snd_6767_);
if (v_isSharedCheck_6923_ == 0)
{
lean_object* v_unused_6924_; 
v_unused_6924_ = lean_ctor_get(v_snd_6767_, 1);
lean_dec(v_unused_6924_);
v___x_6779_ = v_snd_6767_;
v_isShared_6780_ = v_isSharedCheck_6923_;
goto v_resetjp_6778_;
}
else
{
lean_inc(v_fst_6777_);
lean_dec(v_snd_6767_);
v___x_6779_ = lean_box(0);
v_isShared_6780_ = v_isSharedCheck_6923_;
goto v_resetjp_6778_;
}
v_resetjp_6778_:
{
lean_object* v___x_6781_; lean_object* v___x_6782_; lean_object* v_aux1_6783_; lean_object* v_aux1_6784_; lean_object* v_aux1_6785_; lean_object* v___x_6786_; lean_object* v___x_6787_; lean_object* v___x_6788_; lean_object* v___x_6789_; lean_object* v___x_6790_; lean_object* v___f_6791_; uint8_t v___x_6792_; lean_object* v___x_6793_; lean_object* v___x_6794_; lean_object* v___x_6795_; 
v___x_6781_ = lean_array_to_list(v_matcherLevels_6751_);
lean_inc(v___x_6781_);
lean_inc(v_matcherName_6637_);
v___x_6782_ = l_Lean_mkConst(v_matcherName_6637_, v___x_6781_);
v_aux1_6783_ = l_Lean_mkAppN(v___x_6782_, v___y_6747_);
lean_inc_ref(v___y_6748_);
v_aux1_6784_ = l_Lean_Expr_app___override(v_aux1_6783_, v___y_6748_);
v_aux1_6785_ = l_Lean_mkAppN(v_aux1_6784_, v___y_6745_);
v___x_6786_ = lean_obj_once(&l_Lean_Meta_MatcherApp_transform___redArg___lam__55___closed__3, &l_Lean_Meta_MatcherApp_transform___redArg___lam__55___closed__3_once, _init_l_Lean_Meta_MatcherApp_transform___redArg___lam__55___closed__3);
lean_inc_ref_n(v_aux1_6785_, 2);
v___x_6787_ = l_Lean_indentExpr(v_aux1_6785_);
v___x_6788_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_6788_, 0, v___x_6786_);
lean_ctor_set(v___x_6788_, 1, v___x_6787_);
v___x_6789_ = lean_obj_once(&l_Lean_Meta_MatcherApp_transform___redArg___lam__55___closed__5, &l_Lean_Meta_MatcherApp_transform___redArg___lam__55___closed__5_once, _init_l_Lean_Meta_MatcherApp_transform___redArg___lam__55___closed__5);
v___x_6790_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_6790_, 0, v___x_6788_);
lean_ctor_set(v___x_6790_, 1, v___x_6789_);
v___f_6791_ = lean_alloc_closure((void*)(l_Lean_Meta_MatcherApp_transform___redArg___lam__32), 2, 1);
lean_closure_set(v___f_6791_, 0, v___x_6790_);
v___x_6792_ = 0;
v___x_6793_ = lean_box(v___x_6792_);
v___x_6794_ = lean_alloc_closure((void*)(l_Lean_Meta_check___boxed), 7, 2);
lean_closure_set(v___x_6794_, 0, v_aux1_6785_);
lean_closure_set(v___x_6794_, 1, v___x_6793_);
v___x_6795_ = l_Lean_Meta_mapErrorImp___redArg(v___x_6794_, v___f_6791_, v___y_6752_, v___y_6753_, v___y_6754_, v___y_6755_);
if (lean_ptr_tag(v___x_6795_) == 0)
{
lean_object* v___x_6796_; lean_object* v___x_6797_; 
lean_dec_ref_known(v___x_6795_, 1);
v___x_6796_ = lean_array_get_size(v_alts_6642_);
v___x_6797_ = l_Lean_Meta_inferArgumentTypesN(v___x_6796_, v_aux1_6785_, v___y_6752_, v___y_6753_, v___y_6754_, v___y_6755_);
if (lean_ptr_tag(v___x_6797_) == 0)
{
lean_object* v_a_6798_; lean_object* v___x_6799_; 
v_a_6798_ = lean_ctor_get(v___x_6797_, 0);
lean_inc(v_a_6798_);
lean_dec_ref_known(v___x_6797_, 1);
v___x_6799_ = l_Lean_Meta_Match_getSplitter(v_matcherName_6637_, v___x_6781_, v___y_6752_, v___y_6753_, v___y_6754_, v___y_6755_);
if (lean_ptr_tag(v___x_6799_) == 0)
{
lean_object* v_a_6800_; lean_object* v_name_6801_; lean_object* v_levels_6802_; lean_object* v_uElimPos_x3f_6803_; lean_object* v_altInfos_6804_; lean_object* v___x_6805_; lean_object* v_aux2_6806_; lean_object* v_aux2_6807_; lean_object* v_aux2_6808_; lean_object* v___x_6809_; lean_object* v___x_6810_; lean_object* v___x_6811_; lean_object* v___x_6812_; lean_object* v___f_6813_; lean_object* v___x_6814_; lean_object* v___x_6815_; lean_object* v___x_6816_; 
v_a_6800_ = lean_ctor_get(v___x_6799_, 0);
lean_inc(v_a_6800_);
lean_dec_ref_known(v___x_6799_, 1);
v_name_6801_ = lean_ctor_get(v_a_6800_, 0);
lean_inc_n(v_name_6801_, 2);
v_levels_6802_ = lean_ctor_get(v_a_6800_, 1);
lean_inc_n(v_levels_6802_, 2);
v_uElimPos_x3f_6803_ = lean_ctor_get(v_a_6800_, 2);
lean_inc(v_uElimPos_x3f_6803_);
v_altInfos_6804_ = lean_ctor_get(v_a_6800_, 3);
lean_inc_ref(v_altInfos_6804_);
lean_dec(v_a_6800_);
v___x_6805_ = l_Lean_mkConst(v_name_6801_, v_levels_6802_);
v_aux2_6806_ = l_Lean_mkAppN(v___x_6805_, v___y_6747_);
lean_inc_ref(v___y_6748_);
v_aux2_6807_ = l_Lean_Expr_app___override(v_aux2_6806_, v___y_6748_);
v_aux2_6808_ = l_Lean_mkAppN(v_aux2_6807_, v___y_6745_);
v___x_6809_ = lean_obj_once(&l_Lean_Meta_MatcherApp_transform___redArg___lam__53___closed__1, &l_Lean_Meta_MatcherApp_transform___redArg___lam__53___closed__1_once, _init_l_Lean_Meta_MatcherApp_transform___redArg___lam__53___closed__1);
lean_inc_ref_n(v_aux2_6808_, 2);
v___x_6810_ = l_Lean_indentExpr(v_aux2_6808_);
v___x_6811_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_6811_, 0, v___x_6809_);
lean_ctor_set(v___x_6811_, 1, v___x_6810_);
v___x_6812_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_6812_, 0, v___x_6811_);
lean_ctor_set(v___x_6812_, 1, v___x_6789_);
v___f_6813_ = lean_alloc_closure((void*)(l_Lean_Meta_MatcherApp_transform___redArg___lam__32), 2, 1);
lean_closure_set(v___f_6813_, 0, v___x_6812_);
v___x_6814_ = lean_box(v___x_6792_);
v___x_6815_ = lean_alloc_closure((void*)(l_Lean_Meta_check___boxed), 7, 2);
lean_closure_set(v___x_6815_, 0, v_aux2_6808_);
lean_closure_set(v___x_6815_, 1, v___x_6814_);
v___x_6816_ = l_Lean_Meta_mapErrorImp___redArg(v___x_6815_, v___f_6813_, v___y_6752_, v___y_6753_, v___y_6754_, v___y_6755_);
if (lean_ptr_tag(v___x_6816_) == 0)
{
lean_object* v___x_6817_; 
lean_dec_ref_known(v___x_6816_, 1);
v___x_6817_ = l_Lean_Meta_inferArgumentTypesN(v___x_6796_, v_aux2_6808_, v___y_6752_, v___y_6753_, v___y_6754_, v___y_6755_);
if (lean_ptr_tag(v___x_6817_) == 0)
{
lean_object* v_a_6818_; lean_object* v_numParams_6819_; lean_object* v_numDiscrs_6820_; lean_object* v_altInfos_6821_; lean_object* v_overlaps_6822_; lean_object* v___x_6824_; uint8_t v_isShared_6825_; uint8_t v_isSharedCheck_6880_; 
v_a_6818_ = lean_ctor_get(v___x_6817_, 0);
lean_inc(v_a_6818_);
lean_dec_ref_known(v___x_6817_, 1);
v_numParams_6819_ = lean_ctor_get(v_toMatcherInfo_6636_, 0);
v_numDiscrs_6820_ = lean_ctor_get(v_toMatcherInfo_6636_, 1);
v_altInfos_6821_ = lean_ctor_get(v_toMatcherInfo_6636_, 2);
v_overlaps_6822_ = lean_ctor_get(v_toMatcherInfo_6636_, 5);
v_isSharedCheck_6880_ = !lean_is_exclusive(v_toMatcherInfo_6636_);
if (v_isSharedCheck_6880_ == 0)
{
lean_object* v_unused_6881_; lean_object* v_unused_6882_; 
v_unused_6881_ = lean_ctor_get(v_toMatcherInfo_6636_, 4);
lean_dec(v_unused_6881_);
v_unused_6882_ = lean_ctor_get(v_toMatcherInfo_6636_, 3);
lean_dec(v_unused_6882_);
v___x_6824_ = v_toMatcherInfo_6636_;
v_isShared_6825_ = v_isSharedCheck_6880_;
goto v_resetjp_6823_;
}
else
{
lean_inc(v_overlaps_6822_);
lean_inc(v_altInfos_6821_);
lean_inc(v_numDiscrs_6820_);
lean_inc(v_numParams_6819_);
lean_dec(v_toMatcherInfo_6636_);
v___x_6824_ = lean_box(0);
v_isShared_6825_ = v_isSharedCheck_6880_;
goto v_resetjp_6823_;
}
v_resetjp_6823_:
{
lean_object* v___x_6826_; lean_object* v___x_6827_; lean_object* v___x_6828_; lean_object* v___x_6829_; lean_object* v___x_6830_; lean_object* v___x_6831_; lean_object* v___x_6832_; lean_object* v___x_6833_; lean_object* v___x_6834_; lean_object* v___x_6836_; 
v___x_6826_ = lean_array_get_size(v_altInfos_6821_);
v___x_6827_ = lean_array_get_size(v_altInfos_6804_);
v___x_6828_ = lean_array_get_size(v_a_6798_);
v___x_6829_ = lean_array_get_size(v_a_6818_);
v___x_6830_ = l_Array_toSubarray___redArg(v_alts_6642_, v___x_6756_, v___x_6796_);
lean_inc_ref(v_altInfos_6821_);
v___x_6831_ = l_Array_toSubarray___redArg(v_altInfos_6821_, v___x_6756_, v___x_6826_);
v___x_6832_ = l_Array_toSubarray___redArg(v_altInfos_6804_, v___x_6756_, v___x_6827_);
v___x_6833_ = l_Array_toSubarray___redArg(v_a_6798_, v___x_6756_, v___x_6828_);
v___x_6834_ = l_Array_toSubarray___redArg(v_a_6818_, v___x_6756_, v___x_6829_);
if (v_isShared_6780_ == 0)
{
lean_ctor_set(v___x_6779_, 1, v___x_6834_);
lean_ctor_set(v___x_6779_, 0, v___x_6833_);
v___x_6836_ = v___x_6779_;
goto v_reusejp_6835_;
}
else
{
lean_object* v_reuseFailAlloc_6879_; 
v_reuseFailAlloc_6879_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_6879_, 0, v___x_6833_);
lean_ctor_set(v_reuseFailAlloc_6879_, 1, v___x_6834_);
v___x_6836_ = v_reuseFailAlloc_6879_;
goto v_reusejp_6835_;
}
v_reusejp_6835_:
{
lean_object* v___x_6838_; 
if (v_isShared_6776_ == 0)
{
lean_ctor_set(v___x_6775_, 1, v___x_6836_);
lean_ctor_set(v___x_6775_, 0, v___x_6832_);
v___x_6838_ = v___x_6775_;
goto v_reusejp_6837_;
}
else
{
lean_object* v_reuseFailAlloc_6878_; 
v_reuseFailAlloc_6878_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_6878_, 0, v___x_6832_);
lean_ctor_set(v_reuseFailAlloc_6878_, 1, v___x_6836_);
v___x_6838_ = v_reuseFailAlloc_6878_;
goto v_reusejp_6837_;
}
v_reusejp_6837_:
{
lean_object* v___x_6839_; lean_object* v___x_6840_; lean_object* v___x_6841_; lean_object* v___x_6842_; 
v___x_6839_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_6839_, 0, v___x_6831_);
lean_ctor_set(v___x_6839_, 1, v___x_6838_);
v___x_6840_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_6840_, 0, v___x_6830_);
lean_ctor_set(v___x_6840_, 1, v___x_6839_);
v___x_6841_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_6841_, 0, v_remaining_x27_6757_);
lean_ctor_set(v___x_6841_, 1, v___x_6840_);
v___x_6842_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__15___redArg(v___x_6796_, v_onAlt_6627_, v_useSplitter_6623_, v_fst_6777_, v___y_6749_, v___x_6756_, v___x_6841_, v___y_6752_, v___y_6753_, v___y_6754_, v___y_6755_);
if (lean_ptr_tag(v___x_6842_) == 0)
{
lean_object* v_a_6843_; lean_object* v_fst_6844_; lean_object* v___x_6845_; 
v_a_6843_ = lean_ctor_get(v___x_6842_, 0);
lean_inc(v_a_6843_);
lean_dec_ref_known(v___x_6842_, 1);
v_fst_6844_ = lean_ctor_get(v_a_6843_, 0);
lean_inc(v_fst_6844_);
lean_dec(v_a_6843_);
lean_inc(v___y_6755_);
lean_inc_ref(v___y_6754_);
lean_inc(v___y_6753_);
lean_inc_ref(v___y_6752_);
v___x_6845_ = lean_apply_6(v_onRemaining_6628_, v_remaining_6643_, v___y_6752_, v___y_6753_, v___y_6754_, v___y_6755_, lean_box(0));
if (lean_ptr_tag(v___x_6845_) == 0)
{
lean_object* v_a_6846_; lean_object* v___x_6848_; uint8_t v_isShared_6849_; uint8_t v_isSharedCheck_6861_; 
v_a_6846_ = lean_ctor_get(v___x_6845_, 0);
v_isSharedCheck_6861_ = !lean_is_exclusive(v___x_6845_);
if (v_isSharedCheck_6861_ == 0)
{
v___x_6848_ = v___x_6845_;
v_isShared_6849_ = v_isSharedCheck_6861_;
goto v_resetjp_6847_;
}
else
{
lean_inc(v_a_6846_);
lean_dec(v___x_6845_);
v___x_6848_ = lean_box(0);
v_isShared_6849_ = v_isSharedCheck_6861_;
goto v_resetjp_6847_;
}
v_resetjp_6847_:
{
lean_object* v_remaining_x27_6850_; lean_object* v___x_6852_; 
v_remaining_x27_6850_ = l_Array_append___redArg(v_fst_6773_, v_a_6846_);
lean_dec(v_a_6846_);
if (v_isShared_6825_ == 0)
{
lean_ctor_set(v___x_6824_, 4, v___y_6744_);
lean_ctor_set(v___x_6824_, 3, v_uElimPos_x3f_6803_);
v___x_6852_ = v___x_6824_;
goto v_reusejp_6851_;
}
else
{
lean_object* v_reuseFailAlloc_6860_; 
v_reuseFailAlloc_6860_ = lean_alloc_ctor(0, 6, 0);
lean_ctor_set(v_reuseFailAlloc_6860_, 0, v_numParams_6819_);
lean_ctor_set(v_reuseFailAlloc_6860_, 1, v_numDiscrs_6820_);
lean_ctor_set(v_reuseFailAlloc_6860_, 2, v_altInfos_6821_);
lean_ctor_set(v_reuseFailAlloc_6860_, 3, v_uElimPos_x3f_6803_);
lean_ctor_set(v_reuseFailAlloc_6860_, 4, v___y_6744_);
lean_ctor_set(v_reuseFailAlloc_6860_, 5, v_overlaps_6822_);
v___x_6852_ = v_reuseFailAlloc_6860_;
goto v_reusejp_6851_;
}
v_reusejp_6851_:
{
lean_object* v___x_6853_; lean_object* v___x_6855_; 
v___x_6853_ = lean_array_mk(v_levels_6802_);
if (v_isShared_6772_ == 0)
{
lean_ctor_set(v___x_6771_, 7, v_remaining_x27_6850_);
lean_ctor_set(v___x_6771_, 6, v_fst_6844_);
lean_ctor_set(v___x_6771_, 5, v___y_6745_);
lean_ctor_set(v___x_6771_, 4, v___y_6748_);
lean_ctor_set(v___x_6771_, 3, v___y_6747_);
lean_ctor_set(v___x_6771_, 2, v___x_6853_);
lean_ctor_set(v___x_6771_, 1, v_name_6801_);
lean_ctor_set(v___x_6771_, 0, v___x_6852_);
v___x_6855_ = v___x_6771_;
goto v_reusejp_6854_;
}
else
{
lean_object* v_reuseFailAlloc_6859_; 
v_reuseFailAlloc_6859_ = lean_alloc_ctor(0, 8, 0);
lean_ctor_set(v_reuseFailAlloc_6859_, 0, v___x_6852_);
lean_ctor_set(v_reuseFailAlloc_6859_, 1, v_name_6801_);
lean_ctor_set(v_reuseFailAlloc_6859_, 2, v___x_6853_);
lean_ctor_set(v_reuseFailAlloc_6859_, 3, v___y_6747_);
lean_ctor_set(v_reuseFailAlloc_6859_, 4, v___y_6748_);
lean_ctor_set(v_reuseFailAlloc_6859_, 5, v___y_6745_);
lean_ctor_set(v_reuseFailAlloc_6859_, 6, v_fst_6844_);
lean_ctor_set(v_reuseFailAlloc_6859_, 7, v_remaining_x27_6850_);
v___x_6855_ = v_reuseFailAlloc_6859_;
goto v_reusejp_6854_;
}
v_reusejp_6854_:
{
lean_object* v___x_6857_; 
if (v_isShared_6849_ == 0)
{
lean_ctor_set(v___x_6848_, 0, v___x_6855_);
v___x_6857_ = v___x_6848_;
goto v_reusejp_6856_;
}
else
{
lean_object* v_reuseFailAlloc_6858_; 
v_reuseFailAlloc_6858_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_6858_, 0, v___x_6855_);
v___x_6857_ = v_reuseFailAlloc_6858_;
goto v_reusejp_6856_;
}
v_reusejp_6856_:
{
return v___x_6857_;
}
}
}
}
}
else
{
lean_object* v_a_6862_; lean_object* v___x_6864_; uint8_t v_isShared_6865_; uint8_t v_isSharedCheck_6869_; 
lean_dec(v_fst_6844_);
lean_del_object(v___x_6824_);
lean_dec_ref(v_overlaps_6822_);
lean_dec_ref(v_altInfos_6821_);
lean_dec(v_numDiscrs_6820_);
lean_dec(v_numParams_6819_);
lean_dec(v_uElimPos_x3f_6803_);
lean_dec(v_levels_6802_);
lean_dec(v_name_6801_);
lean_dec(v_fst_6773_);
lean_del_object(v___x_6771_);
lean_dec_ref(v___y_6748_);
lean_dec_ref(v___y_6747_);
lean_dec_ref(v___y_6745_);
lean_dec_ref(v___y_6744_);
v_a_6862_ = lean_ctor_get(v___x_6845_, 0);
v_isSharedCheck_6869_ = !lean_is_exclusive(v___x_6845_);
if (v_isSharedCheck_6869_ == 0)
{
v___x_6864_ = v___x_6845_;
v_isShared_6865_ = v_isSharedCheck_6869_;
goto v_resetjp_6863_;
}
else
{
lean_inc(v_a_6862_);
lean_dec(v___x_6845_);
v___x_6864_ = lean_box(0);
v_isShared_6865_ = v_isSharedCheck_6869_;
goto v_resetjp_6863_;
}
v_resetjp_6863_:
{
lean_object* v___x_6867_; 
if (v_isShared_6865_ == 0)
{
v___x_6867_ = v___x_6864_;
goto v_reusejp_6866_;
}
else
{
lean_object* v_reuseFailAlloc_6868_; 
v_reuseFailAlloc_6868_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_6868_, 0, v_a_6862_);
v___x_6867_ = v_reuseFailAlloc_6868_;
goto v_reusejp_6866_;
}
v_reusejp_6866_:
{
return v___x_6867_;
}
}
}
}
else
{
lean_object* v_a_6870_; lean_object* v___x_6872_; uint8_t v_isShared_6873_; uint8_t v_isSharedCheck_6877_; 
lean_del_object(v___x_6824_);
lean_dec_ref(v_overlaps_6822_);
lean_dec_ref(v_altInfos_6821_);
lean_dec(v_numDiscrs_6820_);
lean_dec(v_numParams_6819_);
lean_dec(v_uElimPos_x3f_6803_);
lean_dec(v_levels_6802_);
lean_dec(v_name_6801_);
lean_dec(v_fst_6773_);
lean_del_object(v___x_6771_);
lean_dec_ref(v___y_6748_);
lean_dec_ref(v___y_6747_);
lean_dec_ref(v___y_6745_);
lean_dec_ref(v___y_6744_);
lean_dec_ref(v_remaining_6643_);
lean_dec_ref(v_onRemaining_6628_);
v_a_6870_ = lean_ctor_get(v___x_6842_, 0);
v_isSharedCheck_6877_ = !lean_is_exclusive(v___x_6842_);
if (v_isSharedCheck_6877_ == 0)
{
v___x_6872_ = v___x_6842_;
v_isShared_6873_ = v_isSharedCheck_6877_;
goto v_resetjp_6871_;
}
else
{
lean_inc(v_a_6870_);
lean_dec(v___x_6842_);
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
}
}
}
else
{
lean_object* v_a_6883_; lean_object* v___x_6885_; uint8_t v_isShared_6886_; uint8_t v_isSharedCheck_6890_; 
lean_dec_ref(v_altInfos_6804_);
lean_dec(v_uElimPos_x3f_6803_);
lean_dec(v_levels_6802_);
lean_dec(v_name_6801_);
lean_dec(v_a_6798_);
lean_del_object(v___x_6779_);
lean_dec(v_fst_6777_);
lean_del_object(v___x_6775_);
lean_dec(v_fst_6773_);
lean_del_object(v___x_6771_);
lean_dec(v___y_6749_);
lean_dec_ref(v___y_6748_);
lean_dec_ref(v___y_6747_);
lean_dec_ref(v___y_6745_);
lean_dec_ref(v___y_6744_);
lean_dec_ref(v_remaining_6643_);
lean_dec_ref(v_alts_6642_);
lean_dec_ref(v_toMatcherInfo_6636_);
lean_dec_ref(v_onRemaining_6628_);
lean_dec_ref(v_onAlt_6627_);
v_a_6883_ = lean_ctor_get(v___x_6817_, 0);
v_isSharedCheck_6890_ = !lean_is_exclusive(v___x_6817_);
if (v_isSharedCheck_6890_ == 0)
{
v___x_6885_ = v___x_6817_;
v_isShared_6886_ = v_isSharedCheck_6890_;
goto v_resetjp_6884_;
}
else
{
lean_inc(v_a_6883_);
lean_dec(v___x_6817_);
v___x_6885_ = lean_box(0);
v_isShared_6886_ = v_isSharedCheck_6890_;
goto v_resetjp_6884_;
}
v_resetjp_6884_:
{
lean_object* v___x_6888_; 
if (v_isShared_6886_ == 0)
{
v___x_6888_ = v___x_6885_;
goto v_reusejp_6887_;
}
else
{
lean_object* v_reuseFailAlloc_6889_; 
v_reuseFailAlloc_6889_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_6889_, 0, v_a_6883_);
v___x_6888_ = v_reuseFailAlloc_6889_;
goto v_reusejp_6887_;
}
v_reusejp_6887_:
{
return v___x_6888_;
}
}
}
}
else
{
lean_object* v_a_6891_; lean_object* v___x_6893_; uint8_t v_isShared_6894_; uint8_t v_isSharedCheck_6898_; 
lean_dec_ref(v_aux2_6808_);
lean_dec_ref(v_altInfos_6804_);
lean_dec(v_uElimPos_x3f_6803_);
lean_dec(v_levels_6802_);
lean_dec(v_name_6801_);
lean_dec(v_a_6798_);
lean_del_object(v___x_6779_);
lean_dec(v_fst_6777_);
lean_del_object(v___x_6775_);
lean_dec(v_fst_6773_);
lean_del_object(v___x_6771_);
lean_dec(v___y_6749_);
lean_dec_ref(v___y_6748_);
lean_dec_ref(v___y_6747_);
lean_dec_ref(v___y_6745_);
lean_dec_ref(v___y_6744_);
lean_dec_ref(v_remaining_6643_);
lean_dec_ref(v_alts_6642_);
lean_dec_ref(v_toMatcherInfo_6636_);
lean_dec_ref(v_onRemaining_6628_);
lean_dec_ref(v_onAlt_6627_);
v_a_6891_ = lean_ctor_get(v___x_6816_, 0);
v_isSharedCheck_6898_ = !lean_is_exclusive(v___x_6816_);
if (v_isSharedCheck_6898_ == 0)
{
v___x_6893_ = v___x_6816_;
v_isShared_6894_ = v_isSharedCheck_6898_;
goto v_resetjp_6892_;
}
else
{
lean_inc(v_a_6891_);
lean_dec(v___x_6816_);
v___x_6893_ = lean_box(0);
v_isShared_6894_ = v_isSharedCheck_6898_;
goto v_resetjp_6892_;
}
v_resetjp_6892_:
{
lean_object* v___x_6896_; 
if (v_isShared_6894_ == 0)
{
v___x_6896_ = v___x_6893_;
goto v_reusejp_6895_;
}
else
{
lean_object* v_reuseFailAlloc_6897_; 
v_reuseFailAlloc_6897_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_6897_, 0, v_a_6891_);
v___x_6896_ = v_reuseFailAlloc_6897_;
goto v_reusejp_6895_;
}
v_reusejp_6895_:
{
return v___x_6896_;
}
}
}
}
else
{
lean_object* v_a_6899_; lean_object* v___x_6901_; uint8_t v_isShared_6902_; uint8_t v_isSharedCheck_6906_; 
lean_dec(v_a_6798_);
lean_del_object(v___x_6779_);
lean_dec(v_fst_6777_);
lean_del_object(v___x_6775_);
lean_dec(v_fst_6773_);
lean_del_object(v___x_6771_);
lean_dec(v___y_6749_);
lean_dec_ref(v___y_6748_);
lean_dec_ref(v___y_6747_);
lean_dec_ref(v___y_6745_);
lean_dec_ref(v___y_6744_);
lean_dec_ref(v_remaining_6643_);
lean_dec_ref(v_alts_6642_);
lean_dec_ref(v_toMatcherInfo_6636_);
lean_dec_ref(v_onRemaining_6628_);
lean_dec_ref(v_onAlt_6627_);
v_a_6899_ = lean_ctor_get(v___x_6799_, 0);
v_isSharedCheck_6906_ = !lean_is_exclusive(v___x_6799_);
if (v_isSharedCheck_6906_ == 0)
{
v___x_6901_ = v___x_6799_;
v_isShared_6902_ = v_isSharedCheck_6906_;
goto v_resetjp_6900_;
}
else
{
lean_inc(v_a_6899_);
lean_dec(v___x_6799_);
v___x_6901_ = lean_box(0);
v_isShared_6902_ = v_isSharedCheck_6906_;
goto v_resetjp_6900_;
}
v_resetjp_6900_:
{
lean_object* v___x_6904_; 
if (v_isShared_6902_ == 0)
{
v___x_6904_ = v___x_6901_;
goto v_reusejp_6903_;
}
else
{
lean_object* v_reuseFailAlloc_6905_; 
v_reuseFailAlloc_6905_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_6905_, 0, v_a_6899_);
v___x_6904_ = v_reuseFailAlloc_6905_;
goto v_reusejp_6903_;
}
v_reusejp_6903_:
{
return v___x_6904_;
}
}
}
}
else
{
lean_object* v_a_6907_; lean_object* v___x_6909_; uint8_t v_isShared_6910_; uint8_t v_isSharedCheck_6914_; 
lean_dec(v___x_6781_);
lean_del_object(v___x_6779_);
lean_dec(v_fst_6777_);
lean_del_object(v___x_6775_);
lean_dec(v_fst_6773_);
lean_del_object(v___x_6771_);
lean_dec(v___y_6749_);
lean_dec_ref(v___y_6748_);
lean_dec_ref(v___y_6747_);
lean_dec_ref(v___y_6745_);
lean_dec_ref(v___y_6744_);
lean_dec_ref(v_remaining_6643_);
lean_dec_ref(v_alts_6642_);
lean_dec(v_matcherName_6637_);
lean_dec_ref(v_toMatcherInfo_6636_);
lean_dec_ref(v_onRemaining_6628_);
lean_dec_ref(v_onAlt_6627_);
v_a_6907_ = lean_ctor_get(v___x_6797_, 0);
v_isSharedCheck_6914_ = !lean_is_exclusive(v___x_6797_);
if (v_isSharedCheck_6914_ == 0)
{
v___x_6909_ = v___x_6797_;
v_isShared_6910_ = v_isSharedCheck_6914_;
goto v_resetjp_6908_;
}
else
{
lean_inc(v_a_6907_);
lean_dec(v___x_6797_);
v___x_6909_ = lean_box(0);
v_isShared_6910_ = v_isSharedCheck_6914_;
goto v_resetjp_6908_;
}
v_resetjp_6908_:
{
lean_object* v___x_6912_; 
if (v_isShared_6910_ == 0)
{
v___x_6912_ = v___x_6909_;
goto v_reusejp_6911_;
}
else
{
lean_object* v_reuseFailAlloc_6913_; 
v_reuseFailAlloc_6913_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_6913_, 0, v_a_6907_);
v___x_6912_ = v_reuseFailAlloc_6913_;
goto v_reusejp_6911_;
}
v_reusejp_6911_:
{
return v___x_6912_;
}
}
}
}
else
{
lean_object* v_a_6915_; lean_object* v___x_6917_; uint8_t v_isShared_6918_; uint8_t v_isSharedCheck_6922_; 
lean_dec_ref(v_aux1_6785_);
lean_dec(v___x_6781_);
lean_del_object(v___x_6779_);
lean_dec(v_fst_6777_);
lean_del_object(v___x_6775_);
lean_dec(v_fst_6773_);
lean_del_object(v___x_6771_);
lean_dec(v___y_6749_);
lean_dec_ref(v___y_6748_);
lean_dec_ref(v___y_6747_);
lean_dec_ref(v___y_6745_);
lean_dec_ref(v___y_6744_);
lean_dec_ref(v_remaining_6643_);
lean_dec_ref(v_alts_6642_);
lean_dec(v_matcherName_6637_);
lean_dec_ref(v_toMatcherInfo_6636_);
lean_dec_ref(v_onRemaining_6628_);
lean_dec_ref(v_onAlt_6627_);
v_a_6915_ = lean_ctor_get(v___x_6795_, 0);
v_isSharedCheck_6922_ = !lean_is_exclusive(v___x_6795_);
if (v_isSharedCheck_6922_ == 0)
{
v___x_6917_ = v___x_6795_;
v_isShared_6918_ = v_isSharedCheck_6922_;
goto v_resetjp_6916_;
}
else
{
lean_inc(v_a_6915_);
lean_dec(v___x_6795_);
v___x_6917_ = lean_box(0);
v_isShared_6918_ = v_isSharedCheck_6922_;
goto v_resetjp_6916_;
}
v_resetjp_6916_:
{
lean_object* v___x_6920_; 
if (v_isShared_6918_ == 0)
{
v___x_6920_ = v___x_6917_;
goto v_reusejp_6919_;
}
else
{
lean_object* v_reuseFailAlloc_6921_; 
v_reuseFailAlloc_6921_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_6921_, 0, v_a_6915_);
v___x_6920_ = v_reuseFailAlloc_6921_;
goto v_reusejp_6919_;
}
v_reusejp_6919_:
{
return v___x_6920_;
}
}
}
}
}
}
}
else
{
lean_object* v_fst_6936_; lean_object* v_fst_6937_; 
lean_dec(v___y_6749_);
v_fst_6936_ = lean_ctor_get(v_a_6766_, 0);
lean_inc(v_fst_6936_);
lean_dec(v_a_6766_);
v_fst_6937_ = lean_ctor_get(v_snd_6767_, 0);
lean_inc(v_fst_6937_);
lean_dec(v_snd_6767_);
v___y_6645_ = v_remaining_x27_6757_;
v___y_6646_ = v_fst_6937_;
v___y_6647_ = v_fst_6936_;
v___y_6648_ = v_matcherLevels_6751_;
v___y_6649_ = v___y_6747_;
v___y_6650_ = v___y_6753_;
v___y_6651_ = v___y_6755_;
v___y_6652_ = v___y_6752_;
v___y_6653_ = v___y_6744_;
v___y_6654_ = v___y_6745_;
v___y_6655_ = v___x_6756_;
v___y_6656_ = v___y_6754_;
v___y_6657_ = v___y_6748_;
goto v___jp_6644_;
}
}
}
else
{
lean_object* v_a_6938_; lean_object* v___x_6940_; uint8_t v_isShared_6941_; uint8_t v_isSharedCheck_6945_; 
lean_dec_ref(v_matcherLevels_6751_);
lean_dec(v___y_6749_);
lean_dec_ref(v___y_6748_);
lean_dec_ref(v___y_6747_);
lean_dec_ref(v___y_6745_);
lean_dec_ref(v___y_6744_);
lean_dec_ref(v_remaining_6643_);
lean_dec_ref(v_alts_6642_);
lean_dec(v_matcherName_6637_);
lean_dec_ref(v_toMatcherInfo_6636_);
lean_dec_ref(v_onRemaining_6628_);
lean_dec_ref(v_onAlt_6627_);
lean_dec_ref(v_matcherApp_6622_);
v_a_6938_ = lean_ctor_get(v___x_6765_, 0);
v_isSharedCheck_6945_ = !lean_is_exclusive(v___x_6765_);
if (v_isSharedCheck_6945_ == 0)
{
v___x_6940_ = v___x_6765_;
v_isShared_6941_ = v_isSharedCheck_6945_;
goto v_resetjp_6939_;
}
else
{
lean_inc(v_a_6938_);
lean_dec(v___x_6765_);
v___x_6940_ = lean_box(0);
v_isShared_6941_ = v_isSharedCheck_6945_;
goto v_resetjp_6939_;
}
v_resetjp_6939_:
{
lean_object* v___x_6943_; 
if (v_isShared_6941_ == 0)
{
v___x_6943_ = v___x_6940_;
goto v_reusejp_6942_;
}
else
{
lean_object* v_reuseFailAlloc_6944_; 
v_reuseFailAlloc_6944_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_6944_, 0, v_a_6938_);
v___x_6943_ = v_reuseFailAlloc_6944_;
goto v_reusejp_6942_;
}
v_reusejp_6942_:
{
return v___x_6943_;
}
}
}
}
v___jp_6946_:
{
size_t v_sz_6952_; size_t v___x_6953_; lean_object* v___x_6954_; 
v_sz_6952_ = lean_array_size(v_params_6639_);
v___x_6953_ = ((size_t)0ULL);
lean_inc_ref(v_params_6639_);
lean_inc_ref(v_onParams_6625_);
v___x_6954_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__7(v_onParams_6625_, v_sz_6952_, v___x_6953_, v_params_6639_, v___y_6948_, v___y_6949_, v___y_6950_, v___y_6951_);
if (lean_ptr_tag(v___x_6954_) == 0)
{
lean_object* v_a_6955_; size_t v_sz_6956_; lean_object* v___x_6957_; 
v_a_6955_ = lean_ctor_get(v___x_6954_, 0);
lean_inc(v_a_6955_);
lean_dec_ref_known(v___x_6954_, 1);
v_sz_6956_ = lean_array_size(v_discrs_6641_);
lean_inc_ref(v_discrs_6641_);
v___x_6957_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__7(v_onParams_6625_, v_sz_6956_, v___x_6953_, v_discrs_6641_, v___y_6948_, v___y_6949_, v___y_6950_, v___y_6951_);
if (lean_ptr_tag(v___x_6957_) == 0)
{
lean_object* v_a_6958_; lean_object* v___x_6959_; lean_object* v___x_6960_; lean_object* v___x_6961_; lean_object* v___f_6962_; uint8_t v___x_6963_; lean_object* v___x_6964_; 
v_a_6958_ = lean_ctor_get(v___x_6957_, 0);
lean_inc_n(v_a_6958_, 2);
lean_dec_ref_known(v___x_6957_, 1);
v___x_6959_ = lean_box(v_addEqualities_6624_);
v___x_6960_ = lean_box(v_isCasesOn_6742_);
v___x_6961_ = ((lean_object*)(l_Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4___boxed__const__1));
lean_inc_ref(v_discrs_6641_);
lean_inc_ref(v_toMatcherInfo_6636_);
v___f_6962_ = lean_alloc_closure((void*)(l_Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4___lam__3___boxed), 14, 7);
lean_closure_set(v___f_6962_, 0, v_onMotive_6626_);
lean_closure_set(v___f_6962_, 1, v_toMatcherInfo_6636_);
lean_closure_set(v___f_6962_, 2, v_a_6958_);
lean_closure_set(v___f_6962_, 3, v___x_6959_);
lean_closure_set(v___f_6962_, 4, v___x_6960_);
lean_closure_set(v___f_6962_, 5, v___x_6961_);
lean_closure_set(v___f_6962_, 6, v_discrs_6641_);
v___x_6963_ = 0;
lean_inc_ref(v_motive_6640_);
v___x_6964_ = l_Lean_Meta_lambdaTelescope___at___00Lean_Meta_MatcherApp_addArg_spec__1___redArg(v_motive_6640_, v___f_6962_, v___x_6963_, v___y_6948_, v___y_6949_, v___y_6950_, v___y_6951_);
if (lean_ptr_tag(v___x_6964_) == 0)
{
lean_object* v_a_6965_; lean_object* v_snd_6966_; lean_object* v_snd_6967_; lean_object* v_uElimPos_x3f_6968_; 
v_a_6965_ = lean_ctor_get(v___x_6964_, 0);
lean_inc(v_a_6965_);
lean_dec_ref_known(v___x_6964_, 1);
v_snd_6966_ = lean_ctor_get(v_a_6965_, 1);
v_snd_6967_ = lean_ctor_get(v_snd_6966_, 1);
lean_inc(v_snd_6967_);
v_uElimPos_x3f_6968_ = lean_ctor_get(v_toMatcherInfo_6636_, 3);
if (!lean_is_scalar(v_uElimPos_x3f_6968_))
{
lean_object* v_fst_6972_; lean_object* v_fst_6973_; lean_object* v_fst_6974_; lean_object* v_snd_6975_; lean_object* v_val_6976_; lean_object* v___x_6977_; 
lean_inc(v_snd_6966_);
v_fst_6972_ = lean_ctor_get(v_a_6965_, 0);
lean_inc(v_fst_6972_);
lean_dec(v_a_6965_);
v_fst_6973_ = lean_ctor_get(v_snd_6966_, 0);
lean_inc(v_fst_6973_);
lean_dec(v_snd_6966_);
v_fst_6974_ = lean_ctor_get(v_snd_6967_, 0);
lean_inc(v_fst_6974_);
v_snd_6975_ = lean_ctor_get(v_snd_6967_, 1);
lean_inc(v_snd_6975_);
lean_dec(v_snd_6967_);
v_val_6976_ = lean_ctor_get(v_uElimPos_x3f_6968_, 0);
lean_inc_ref(v_matcherLevels_6638_);
v___x_6977_ = lean_array_set(v_matcherLevels_6638_, v_val_6976_, v_fst_6973_);
v___y_6744_ = v_snd_6975_;
v___y_6745_ = v_a_6958_;
v___y_6746_ = v_fst_6974_;
v___y_6747_ = v_a_6955_;
v___y_6748_ = v_fst_6972_;
v___y_6749_ = v_numDiscrEqs_6947_;
v___y_6750_ = v___x_6953_;
v_matcherLevels_6751_ = v___x_6977_;
v___y_6752_ = v___y_6948_;
v___y_6753_ = v___y_6949_;
v___y_6754_ = v___y_6950_;
v___y_6755_ = v___y_6951_;
goto v___jp_6743_;
}
else
{
lean_object* v_fst_6969_; lean_object* v_fst_6970_; lean_object* v_snd_6971_; 
v_fst_6969_ = lean_ctor_get(v_a_6965_, 0);
lean_inc(v_fst_6969_);
lean_dec(v_a_6965_);
v_fst_6970_ = lean_ctor_get(v_snd_6967_, 0);
lean_inc(v_fst_6970_);
v_snd_6971_ = lean_ctor_get(v_snd_6967_, 1);
lean_inc(v_snd_6971_);
lean_dec(v_snd_6967_);
lean_inc_ref(v_matcherLevels_6638_);
v___y_6744_ = v_snd_6971_;
v___y_6745_ = v_a_6958_;
v___y_6746_ = v_fst_6970_;
v___y_6747_ = v_a_6955_;
v___y_6748_ = v_fst_6969_;
v___y_6749_ = v_numDiscrEqs_6947_;
v___y_6750_ = v___x_6953_;
v_matcherLevels_6751_ = v_matcherLevels_6638_;
v___y_6752_ = v___y_6948_;
v___y_6753_ = v___y_6949_;
v___y_6754_ = v___y_6950_;
v___y_6755_ = v___y_6951_;
goto v___jp_6743_;
}
}
else
{
lean_object* v_a_6978_; lean_object* v___x_6980_; uint8_t v_isShared_6981_; uint8_t v_isSharedCheck_6985_; 
lean_dec(v_a_6958_);
lean_dec(v_a_6955_);
lean_dec(v_numDiscrEqs_6947_);
lean_dec_ref(v_remaining_6643_);
lean_dec_ref(v_alts_6642_);
lean_dec(v_matcherName_6637_);
lean_dec_ref(v_toMatcherInfo_6636_);
lean_dec_ref(v_onRemaining_6628_);
lean_dec_ref(v_onAlt_6627_);
lean_dec_ref(v_matcherApp_6622_);
v_a_6978_ = lean_ctor_get(v___x_6964_, 0);
v_isSharedCheck_6985_ = !lean_is_exclusive(v___x_6964_);
if (v_isSharedCheck_6985_ == 0)
{
v___x_6980_ = v___x_6964_;
v_isShared_6981_ = v_isSharedCheck_6985_;
goto v_resetjp_6979_;
}
else
{
lean_inc(v_a_6978_);
lean_dec(v___x_6964_);
v___x_6980_ = lean_box(0);
v_isShared_6981_ = v_isSharedCheck_6985_;
goto v_resetjp_6979_;
}
v_resetjp_6979_:
{
lean_object* v___x_6983_; 
if (v_isShared_6981_ == 0)
{
v___x_6983_ = v___x_6980_;
goto v_reusejp_6982_;
}
else
{
lean_object* v_reuseFailAlloc_6984_; 
v_reuseFailAlloc_6984_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_6984_, 0, v_a_6978_);
v___x_6983_ = v_reuseFailAlloc_6984_;
goto v_reusejp_6982_;
}
v_reusejp_6982_:
{
return v___x_6983_;
}
}
}
}
else
{
lean_object* v_a_6986_; lean_object* v___x_6988_; uint8_t v_isShared_6989_; uint8_t v_isSharedCheck_6993_; 
lean_dec(v_a_6955_);
lean_dec(v_numDiscrEqs_6947_);
lean_dec_ref(v_remaining_6643_);
lean_dec_ref(v_alts_6642_);
lean_dec(v_matcherName_6637_);
lean_dec_ref(v_toMatcherInfo_6636_);
lean_dec_ref(v_onRemaining_6628_);
lean_dec_ref(v_onAlt_6627_);
lean_dec_ref(v_onMotive_6626_);
lean_dec_ref(v_matcherApp_6622_);
v_a_6986_ = lean_ctor_get(v___x_6957_, 0);
v_isSharedCheck_6993_ = !lean_is_exclusive(v___x_6957_);
if (v_isSharedCheck_6993_ == 0)
{
v___x_6988_ = v___x_6957_;
v_isShared_6989_ = v_isSharedCheck_6993_;
goto v_resetjp_6987_;
}
else
{
lean_inc(v_a_6986_);
lean_dec(v___x_6957_);
v___x_6988_ = lean_box(0);
v_isShared_6989_ = v_isSharedCheck_6993_;
goto v_resetjp_6987_;
}
v_resetjp_6987_:
{
lean_object* v___x_6991_; 
if (v_isShared_6989_ == 0)
{
v___x_6991_ = v___x_6988_;
goto v_reusejp_6990_;
}
else
{
lean_object* v_reuseFailAlloc_6992_; 
v_reuseFailAlloc_6992_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_6992_, 0, v_a_6986_);
v___x_6991_ = v_reuseFailAlloc_6992_;
goto v_reusejp_6990_;
}
v_reusejp_6990_:
{
return v___x_6991_;
}
}
}
}
else
{
lean_object* v_a_6994_; lean_object* v___x_6996_; uint8_t v_isShared_6997_; uint8_t v_isSharedCheck_7001_; 
lean_dec(v_numDiscrEqs_6947_);
lean_dec_ref(v_remaining_6643_);
lean_dec_ref(v_alts_6642_);
lean_dec(v_matcherName_6637_);
lean_dec_ref(v_toMatcherInfo_6636_);
lean_dec_ref(v_onRemaining_6628_);
lean_dec_ref(v_onAlt_6627_);
lean_dec_ref(v_onMotive_6626_);
lean_dec_ref(v_onParams_6625_);
lean_dec_ref(v_matcherApp_6622_);
v_a_6994_ = lean_ctor_get(v___x_6954_, 0);
v_isSharedCheck_7001_ = !lean_is_exclusive(v___x_6954_);
if (v_isSharedCheck_7001_ == 0)
{
v___x_6996_ = v___x_6954_;
v_isShared_6997_ = v_isSharedCheck_7001_;
goto v_resetjp_6995_;
}
else
{
lean_inc(v_a_6994_);
lean_dec(v___x_6954_);
v___x_6996_ = lean_box(0);
v_isShared_6997_ = v_isSharedCheck_7001_;
goto v_resetjp_6995_;
}
v_resetjp_6995_:
{
lean_object* v___x_6999_; 
if (v_isShared_6997_ == 0)
{
v___x_6999_ = v___x_6996_;
goto v_reusejp_6998_;
}
else
{
lean_object* v_reuseFailAlloc_7000_; 
v_reuseFailAlloc_7000_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_7000_, 0, v_a_6994_);
v___x_6999_ = v_reuseFailAlloc_7000_;
goto v_reusejp_6998_;
}
v_reusejp_6998_:
{
return v___x_6999_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4___boxed(lean_object* v_matcherApp_7021_, lean_object* v_useSplitter_7022_, lean_object* v_addEqualities_7023_, lean_object* v_onParams_7024_, lean_object* v_onMotive_7025_, lean_object* v_onAlt_7026_, lean_object* v_onRemaining_7027_, lean_object* v___y_7028_, lean_object* v___y_7029_, lean_object* v___y_7030_, lean_object* v___y_7031_, lean_object* v___y_7032_){
_start:
{
uint8_t v_useSplitter_boxed_7033_; uint8_t v_addEqualities_boxed_7034_; lean_object* v_res_7035_; 
v_useSplitter_boxed_7033_ = lean_unbox(v_useSplitter_7022_);
v_addEqualities_boxed_7034_ = lean_unbox(v_addEqualities_7023_);
v_res_7035_ = l_Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4(v_matcherApp_7021_, v_useSplitter_boxed_7033_, v_addEqualities_boxed_7034_, v_onParams_7024_, v_onMotive_7025_, v_onAlt_7026_, v_onRemaining_7027_, v___y_7028_, v___y_7029_, v___y_7030_, v___y_7031_);
lean_dec(v___y_7031_);
lean_dec_ref(v___y_7030_);
lean_dec(v___y_7029_);
lean_dec_ref(v___y_7028_);
return v_res_7035_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_MatcherApp_inferMatchType(lean_object* v_matcherApp_7041_, lean_object* v_a_7042_, lean_object* v_a_7043_, lean_object* v_a_7044_, lean_object* v_a_7045_){
_start:
{
lean_object* v_toMatcherInfo_7047_; lean_object* v_matcherName_7048_; lean_object* v_matcherLevels_7049_; lean_object* v_params_7050_; lean_object* v_alts_7051_; lean_object* v_remaining_7052_; lean_object* v___f_7053_; lean_object* v___f_7054_; lean_object* v_nExtra_7055_; uint8_t v___x_7056_; lean_object* v___f_7057_; uint8_t v___x_7058_; lean_object* v___x_7059_; lean_object* v___x_7060_; lean_object* v___f_7061_; lean_object* v___x_7062_; 
v_toMatcherInfo_7047_ = lean_ctor_get(v_matcherApp_7041_, 0);
v_matcherName_7048_ = lean_ctor_get(v_matcherApp_7041_, 1);
v_matcherLevels_7049_ = lean_ctor_get(v_matcherApp_7041_, 2);
v_params_7050_ = lean_ctor_get(v_matcherApp_7041_, 3);
v_alts_7051_ = lean_ctor_get(v_matcherApp_7041_, 6);
v_remaining_7052_ = lean_ctor_get(v_matcherApp_7041_, 7);
v___f_7053_ = ((lean_object*)(l_Lean_Meta_MatcherApp_inferMatchType___closed__0));
v___f_7054_ = ((lean_object*)(l_Lean_Meta_MatcherApp_inferMatchType___closed__1));
v_nExtra_7055_ = lean_array_get_size(v_remaining_7052_);
v___x_7056_ = 1;
v___f_7057_ = ((lean_object*)(l_Lean_Meta_MatcherApp_inferMatchType___closed__2));
v___x_7058_ = 0;
v___x_7059_ = lean_box(v___x_7058_);
v___x_7060_ = lean_box(v___x_7056_);
lean_inc_ref(v_matcherLevels_7049_);
lean_inc_ref(v_params_7050_);
lean_inc(v_matcherName_7048_);
lean_inc_ref(v_toMatcherInfo_7047_);
lean_inc_ref(v_matcherApp_7041_);
lean_inc_ref(v_alts_7051_);
v___f_7061_ = lean_alloc_closure((void*)(l_Lean_Meta_MatcherApp_inferMatchType___lam__3___boxed), 16, 9);
lean_closure_set(v___f_7061_, 0, v_nExtra_7055_);
lean_closure_set(v___f_7061_, 1, v___x_7059_);
lean_closure_set(v___f_7061_, 2, v___x_7060_);
lean_closure_set(v___f_7061_, 3, v_alts_7051_);
lean_closure_set(v___f_7061_, 4, v_matcherApp_7041_);
lean_closure_set(v___f_7061_, 5, v_toMatcherInfo_7047_);
lean_closure_set(v___f_7061_, 6, v_matcherName_7048_);
lean_closure_set(v___f_7061_, 7, v_params_7050_);
lean_closure_set(v___f_7061_, 8, v_matcherLevels_7049_);
v___x_7062_ = l_Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4(v_matcherApp_7041_, v___x_7056_, v___x_7058_, v___f_7053_, v___f_7061_, v___f_7057_, v___f_7054_, v_a_7042_, v_a_7043_, v_a_7044_, v_a_7045_);
return v___x_7062_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_MatcherApp_inferMatchType___boxed(lean_object* v_matcherApp_7063_, lean_object* v_a_7064_, lean_object* v_a_7065_, lean_object* v_a_7066_, lean_object* v_a_7067_, lean_object* v_a_7068_){
_start:
{
lean_object* v_res_7069_; 
v_res_7069_ = l_Lean_Meta_MatcherApp_inferMatchType(v_matcherApp_7063_, v_a_7064_, v_a_7065_, v_a_7066_, v_a_7067_);
lean_dec(v_a_7067_);
lean_dec_ref(v_a_7066_);
lean_dec(v_a_7065_);
lean_dec_ref(v_a_7064_);
return v_res_7069_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_MatcherApp_inferMatchType_spec__2(lean_object* v_a_7070_, lean_object* v_a_7071_, lean_object* v_inst_7072_, lean_object* v_R_7073_, lean_object* v_a_7074_, lean_object* v_b_7075_, lean_object* v_c_7076_, lean_object* v___y_7077_, lean_object* v___y_7078_, lean_object* v___y_7079_, lean_object* v___y_7080_){
_start:
{
lean_object* v___x_7082_; 
v___x_7082_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_MatcherApp_inferMatchType_spec__2___redArg(v_a_7070_, v_a_7071_, v_a_7074_, v_b_7075_, v___y_7077_, v___y_7078_, v___y_7079_, v___y_7080_);
return v___x_7082_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_MatcherApp_inferMatchType_spec__2___boxed(lean_object* v_a_7083_, lean_object* v_a_7084_, lean_object* v_inst_7085_, lean_object* v_R_7086_, lean_object* v_a_7087_, lean_object* v_b_7088_, lean_object* v_c_7089_, lean_object* v___y_7090_, lean_object* v___y_7091_, lean_object* v___y_7092_, lean_object* v___y_7093_, lean_object* v___y_7094_){
_start:
{
lean_object* v_res_7095_; 
v_res_7095_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_MatcherApp_inferMatchType_spec__2(v_a_7083_, v_a_7084_, v_inst_7085_, v_R_7086_, v_a_7087_, v_b_7088_, v_c_7089_, v___y_7090_, v___y_7091_, v___y_7092_, v___y_7093_);
lean_dec(v___y_7093_);
lean_dec_ref(v___y_7092_);
lean_dec(v___y_7091_);
lean_dec_ref(v___y_7090_);
return v_res_7095_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_Meta_MatcherApp_inferMatchType_spec__3(lean_object* v_nExtra_7096_, lean_object* v_matcherApp_7097_, lean_object* v_as_7098_, size_t v_sz_7099_, size_t v_i_7100_, lean_object* v_bs_7101_, lean_object* v___y_7102_, lean_object* v___y_7103_, lean_object* v___y_7104_, lean_object* v___y_7105_){
_start:
{
lean_object* v___x_7107_; 
v___x_7107_ = l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_Meta_MatcherApp_inferMatchType_spec__3___redArg(v_nExtra_7096_, v_matcherApp_7097_, v_sz_7099_, v_i_7100_, v_bs_7101_, v___y_7102_, v___y_7103_, v___y_7104_, v___y_7105_);
return v___x_7107_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_Meta_MatcherApp_inferMatchType_spec__3___boxed(lean_object* v_nExtra_7108_, lean_object* v_matcherApp_7109_, lean_object* v_as_7110_, lean_object* v_sz_7111_, lean_object* v_i_7112_, lean_object* v_bs_7113_, lean_object* v___y_7114_, lean_object* v___y_7115_, lean_object* v___y_7116_, lean_object* v___y_7117_, lean_object* v___y_7118_){
_start:
{
size_t v_sz_boxed_7119_; size_t v_i_boxed_7120_; lean_object* v_res_7121_; 
v_sz_boxed_7119_ = lean_unbox_usize(v_sz_7111_);
lean_dec(v_sz_7111_);
v_i_boxed_7120_ = lean_unbox_usize(v_i_7112_);
lean_dec(v_i_7112_);
v_res_7121_ = l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_Meta_MatcherApp_inferMatchType_spec__3(v_nExtra_7108_, v_matcherApp_7109_, v_as_7110_, v_sz_boxed_7119_, v_i_boxed_7120_, v_bs_7113_, v___y_7114_, v___y_7115_, v___y_7116_, v___y_7117_);
lean_dec(v___y_7117_);
lean_dec_ref(v___y_7116_);
lean_dec(v___y_7115_);
lean_dec_ref(v___y_7114_);
lean_dec_ref(v_as_7110_);
return v_res_7121_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_MatcherApp_withUserNames___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__10(lean_object* v_00_u03b1_7122_, lean_object* v_fvars_7123_, lean_object* v_names_7124_, lean_object* v_k_7125_, lean_object* v___y_7126_, lean_object* v___y_7127_, lean_object* v___y_7128_, lean_object* v___y_7129_){
_start:
{
lean_object* v___x_7131_; 
v___x_7131_ = l_Lean_Meta_MatcherApp_withUserNames___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__10___redArg(v_fvars_7123_, v_names_7124_, v_k_7125_, v___y_7126_, v___y_7127_, v___y_7128_, v___y_7129_);
return v___x_7131_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_MatcherApp_withUserNames___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__10___boxed(lean_object* v_00_u03b1_7132_, lean_object* v_fvars_7133_, lean_object* v_names_7134_, lean_object* v_k_7135_, lean_object* v___y_7136_, lean_object* v___y_7137_, lean_object* v___y_7138_, lean_object* v___y_7139_, lean_object* v___y_7140_){
_start:
{
lean_object* v_res_7141_; 
v_res_7141_ = l_Lean_Meta_MatcherApp_withUserNames___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__10(v_00_u03b1_7132_, v_fvars_7133_, v_names_7134_, v_k_7135_, v___y_7136_, v___y_7137_, v___y_7138_, v___y_7139_);
lean_dec(v___y_7139_);
lean_dec_ref(v___y_7138_);
lean_dec(v___y_7137_);
lean_dec_ref(v___y_7136_);
lean_dec_ref(v_names_7134_);
lean_dec_ref(v_fvars_7133_);
return v_res_7141_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Match_MatcherApp_Transform_0__Lean_Meta_MatcherApp_forallAltTelescope_x27___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__14(lean_object* v_00_u03b1_7142_, lean_object* v_origAltType_7143_, lean_object* v_altInfo_7144_, lean_object* v_k_7145_, lean_object* v___y_7146_, lean_object* v___y_7147_, lean_object* v___y_7148_, lean_object* v___y_7149_){
_start:
{
lean_object* v___x_7151_; 
v___x_7151_ = l___private_Lean_Meta_Match_MatcherApp_Transform_0__Lean_Meta_MatcherApp_forallAltTelescope_x27___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__14___redArg(v_origAltType_7143_, v_altInfo_7144_, v_k_7145_, v___y_7146_, v___y_7147_, v___y_7148_, v___y_7149_);
return v___x_7151_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Match_MatcherApp_Transform_0__Lean_Meta_MatcherApp_forallAltTelescope_x27___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__14___boxed(lean_object* v_00_u03b1_7152_, lean_object* v_origAltType_7153_, lean_object* v_altInfo_7154_, lean_object* v_k_7155_, lean_object* v___y_7156_, lean_object* v___y_7157_, lean_object* v___y_7158_, lean_object* v___y_7159_, lean_object* v___y_7160_){
_start:
{
lean_object* v_res_7161_; 
v_res_7161_ = l___private_Lean_Meta_Match_MatcherApp_Transform_0__Lean_Meta_MatcherApp_forallAltTelescope_x27___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__14(v_00_u03b1_7152_, v_origAltType_7153_, v_altInfo_7154_, v_k_7155_, v___y_7156_, v___y_7157_, v___y_7158_, v___y_7159_);
lean_dec(v___y_7159_);
lean_dec_ref(v___y_7158_);
lean_dec(v___y_7157_);
lean_dec_ref(v___y_7156_);
return v_res_7161_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_getMatcherInfo_x3f___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__16(lean_object* v_declName_7162_, lean_object* v___y_7163_, lean_object* v___y_7164_, lean_object* v___y_7165_, lean_object* v___y_7166_){
_start:
{
lean_object* v___x_7168_; 
v___x_7168_ = l_Lean_Meta_getMatcherInfo_x3f___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__16___redArg(v_declName_7162_, v___y_7166_);
return v___x_7168_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_getMatcherInfo_x3f___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__16___boxed(lean_object* v_declName_7169_, lean_object* v___y_7170_, lean_object* v___y_7171_, lean_object* v___y_7172_, lean_object* v___y_7173_, lean_object* v___y_7174_){
_start:
{
lean_object* v_res_7175_; 
v_res_7175_ = l_Lean_Meta_getMatcherInfo_x3f___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__16(v_declName_7169_, v___y_7170_, v___y_7171_, v___y_7172_, v___y_7173_);
lean_dec(v___y_7173_);
lean_dec_ref(v___y_7172_);
lean_dec(v___y_7171_);
lean_dec_ref(v___y_7170_);
return v_res_7175_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00WellFounded_opaqueFix_u2083___at___00Lean_Meta_MatcherApp_inferMatchType_spec__2_spec__3(lean_object* v_a_7176_, lean_object* v_a_7177_, lean_object* v_inst_7178_, lean_object* v_R_7179_, lean_object* v_a_7180_, lean_object* v_b_7181_, lean_object* v_c_7182_, lean_object* v___y_7183_, lean_object* v___y_7184_, lean_object* v___y_7185_, lean_object* v___y_7186_){
_start:
{
lean_object* v___x_7188_; 
v___x_7188_ = l_WellFounded_opaqueFix_u2083___at___00WellFounded_opaqueFix_u2083___at___00Lean_Meta_MatcherApp_inferMatchType_spec__2_spec__3___redArg(v_a_7176_, v_a_7177_, v_a_7180_, v_b_7181_, v___y_7183_, v___y_7184_, v___y_7185_, v___y_7186_);
return v___x_7188_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00WellFounded_opaqueFix_u2083___at___00Lean_Meta_MatcherApp_inferMatchType_spec__2_spec__3___boxed(lean_object* v_a_7189_, lean_object* v_a_7190_, lean_object* v_inst_7191_, lean_object* v_R_7192_, lean_object* v_a_7193_, lean_object* v_b_7194_, lean_object* v_c_7195_, lean_object* v___y_7196_, lean_object* v___y_7197_, lean_object* v___y_7198_, lean_object* v___y_7199_, lean_object* v___y_7200_){
_start:
{
lean_object* v_res_7201_; 
v_res_7201_ = l_WellFounded_opaqueFix_u2083___at___00WellFounded_opaqueFix_u2083___at___00Lean_Meta_MatcherApp_inferMatchType_spec__2_spec__3(v_a_7189_, v_a_7190_, v_inst_7191_, v_R_7192_, v_a_7193_, v_b_7194_, v_c_7195_, v___y_7196_, v___y_7197_, v___y_7198_, v___y_7199_);
lean_dec(v___y_7199_);
lean_dec_ref(v___y_7198_);
lean_dec(v___y_7197_);
lean_dec_ref(v___y_7196_);
return v_res_7201_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__6(size_t v_sz_7202_, size_t v_i_7203_, lean_object* v_bs_7204_, lean_object* v___y_7205_, lean_object* v___y_7206_, lean_object* v___y_7207_, lean_object* v___y_7208_){
_start:
{
lean_object* v___x_7210_; 
v___x_7210_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__6___redArg(v_sz_7202_, v_i_7203_, v_bs_7204_, v___y_7205_, v___y_7207_, v___y_7208_);
return v___x_7210_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__6___boxed(lean_object* v_sz_7211_, lean_object* v_i_7212_, lean_object* v_bs_7213_, lean_object* v___y_7214_, lean_object* v___y_7215_, lean_object* v___y_7216_, lean_object* v___y_7217_, lean_object* v___y_7218_){
_start:
{
size_t v_sz_boxed_7219_; size_t v_i_boxed_7220_; lean_object* v_res_7221_; 
v_sz_boxed_7219_ = lean_unbox_usize(v_sz_7211_);
lean_dec(v_sz_7211_);
v_i_boxed_7220_ = lean_unbox_usize(v_i_7212_);
lean_dec(v_i_7212_);
v_res_7221_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__6(v_sz_boxed_7219_, v_i_boxed_7220_, v_bs_7213_, v___y_7214_, v___y_7215_, v___y_7216_, v___y_7217_);
lean_dec(v___y_7217_);
lean_dec_ref(v___y_7216_);
lean_dec(v___y_7215_);
lean_dec_ref(v___y_7214_);
return v_res_7221_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__11(lean_object* v_upperBound_7222_, lean_object* v_onAlt_7223_, lean_object* v_extraEqualities_7224_, lean_object* v_inst_7225_, lean_object* v_R_7226_, lean_object* v_a_7227_, lean_object* v_b_7228_, lean_object* v_c_7229_, lean_object* v___y_7230_, lean_object* v___y_7231_, lean_object* v___y_7232_, lean_object* v___y_7233_){
_start:
{
lean_object* v___x_7235_; 
v___x_7235_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__11___redArg(v_upperBound_7222_, v_onAlt_7223_, v_extraEqualities_7224_, v_a_7227_, v_b_7228_, v___y_7230_, v___y_7231_, v___y_7232_, v___y_7233_);
return v___x_7235_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__11___boxed(lean_object* v_upperBound_7236_, lean_object* v_onAlt_7237_, lean_object* v_extraEqualities_7238_, lean_object* v_inst_7239_, lean_object* v_R_7240_, lean_object* v_a_7241_, lean_object* v_b_7242_, lean_object* v_c_7243_, lean_object* v___y_7244_, lean_object* v___y_7245_, lean_object* v___y_7246_, lean_object* v___y_7247_, lean_object* v___y_7248_){
_start:
{
lean_object* v_res_7249_; 
v_res_7249_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__11(v_upperBound_7236_, v_onAlt_7237_, v_extraEqualities_7238_, v_inst_7239_, v_R_7240_, v_a_7241_, v_b_7242_, v_c_7243_, v___y_7244_, v___y_7245_, v___y_7246_, v___y_7247_);
lean_dec(v___y_7247_);
lean_dec_ref(v___y_7246_);
lean_dec(v___y_7245_);
lean_dec_ref(v___y_7244_);
lean_dec(v_upperBound_7236_);
return v_res_7249_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__15(lean_object* v_upperBound_7250_, lean_object* v_onAlt_7251_, uint8_t v_useSplitter_7252_, lean_object* v_extraEqualities_7253_, lean_object* v_numDiscrEqs_7254_, lean_object* v_inst_7255_, lean_object* v_R_7256_, lean_object* v_a_7257_, lean_object* v_b_7258_, lean_object* v_c_7259_, lean_object* v___y_7260_, lean_object* v___y_7261_, lean_object* v___y_7262_, lean_object* v___y_7263_){
_start:
{
lean_object* v___x_7265_; 
v___x_7265_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__15___redArg(v_upperBound_7250_, v_onAlt_7251_, v_useSplitter_7252_, v_extraEqualities_7253_, v_numDiscrEqs_7254_, v_a_7257_, v_b_7258_, v___y_7260_, v___y_7261_, v___y_7262_, v___y_7263_);
return v___x_7265_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__15___boxed(lean_object* v_upperBound_7266_, lean_object* v_onAlt_7267_, lean_object* v_useSplitter_7268_, lean_object* v_extraEqualities_7269_, lean_object* v_numDiscrEqs_7270_, lean_object* v_inst_7271_, lean_object* v_R_7272_, lean_object* v_a_7273_, lean_object* v_b_7274_, lean_object* v_c_7275_, lean_object* v___y_7276_, lean_object* v___y_7277_, lean_object* v___y_7278_, lean_object* v___y_7279_, lean_object* v___y_7280_){
_start:
{
uint8_t v_useSplitter_boxed_7281_; lean_object* v_res_7282_; 
v_useSplitter_boxed_7281_ = lean_unbox(v_useSplitter_7268_);
v_res_7282_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__15(v_upperBound_7266_, v_onAlt_7267_, v_useSplitter_boxed_7281_, v_extraEqualities_7269_, v_numDiscrEqs_7270_, v_inst_7271_, v_R_7272_, v_a_7273_, v_b_7274_, v_c_7275_, v___y_7276_, v___y_7277_, v___y_7278_, v___y_7279_);
lean_dec(v___y_7279_);
lean_dec_ref(v___y_7278_);
lean_dec(v___y_7277_);
lean_dec_ref(v___y_7276_);
lean_dec(v_upperBound_7266_);
return v_res_7282_;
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
