// Lean compiler output
// Module: Lean.Elab.Tactic.Do.VCGen.Split
// Imports: public import Lean.Meta.Tactic.Simp.Types public import Lean.Meta.Match.MatcherApp.Transform public import Lean.Data.Array import Lean.Meta.Match.Rewrite import Lean.Meta.Tactic.Simp.Rewrite import Lean.Meta.Tactic.Assumption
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
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
lean_object* lean_array_push(lean_object*, lean_object*);
lean_object* l_Lean_Meta_mkLambdaFVars___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_mkConst(lean_object*, lean_object*);
lean_object* l_Lean_mkApp5(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_getLevel___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Expr_const___override(lean_object*, lean_object*);
lean_object* lean_st_ref_get(lean_object*);
uint8_t l_Lean_Name_isAnonymous(lean_object*);
lean_object* l_Lean_Environment_setExporting(lean_object*, uint8_t);
uint8_t l_Lean_Environment_contains(lean_object*, lean_object*, uint8_t);
lean_object* l_Lean_PersistentHashMap_mkEmptyEntriesArray___redArg();
extern lean_object* l_Lean_Options_empty;
lean_object* l_Lean_MessageData_ofConstName(lean_object*, uint8_t);
lean_object* l_Lean_Environment_getModuleIdxFor_x3f(lean_object*, lean_object*);
lean_object* l_Lean_stringToMessageData(lean_object*);
lean_object* l_Lean_MessageData_note(lean_object*);
lean_object* l_Lean_Environment_header(lean_object*);
lean_object* lean_array_get(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_MessageData_ofName(lean_object*);
uint8_t l_Lean_isPrivateName(lean_object*);
lean_object* lean_array_get_size(lean_object*);
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
lean_object* lean_array_fget(lean_object*, lean_object*);
lean_object* lean_nat_add(lean_object*, lean_object*);
lean_object* lean_name_append_index_after(lean_object*, lean_object*);
lean_object* l_Lean_Environment_setRecordingDeps(lean_object*, uint8_t);
extern lean_object* l_Lean_unknownIdentifierMessageTag;
lean_object* l_Lean_replaceRef(lean_object*, lean_object*);
lean_object* l_mkPanicMessageWithDecl(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_Match_Extension_getMatcherInfo_x3f(lean_object*, lean_object*);
lean_object* l_Lean_Meta_withLocalDeclD___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t lean_usize_dec_lt(size_t, size_t);
lean_object* lean_array_uget(lean_object*, size_t);
lean_object* lean_array_uset(lean_object*, size_t, lean_object*);
extern lean_object* l_Lean_instInhabitedExpr;
lean_object* lean_usize_to_nat(size_t);
lean_object* lean_array_get_borrowed(lean_object*, lean_object*, lean_object*);
size_t lean_usize_add(size_t, size_t);
lean_object* l_Id_instMonad___lam__6(lean_object*, lean_object*, lean_object*, lean_object*);
size_t lean_array_size(lean_object*);
lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*);
struct lean_results_1 {
lean_object* v0;
uint8_t v1;
};
struct lean_results_1 l_Lean_Meta_getLevel(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Level_normalize(lean_object*);
lean_object* lean_array_set(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_mkApp4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_mkNot(lean_object*);
struct lean_results_1 l_Lean_mkArrow(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_withLocalDecl___redArg(lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, uint8_t);
lean_object* l_Lean_Expr_getAppNumArgs(lean_object*);
lean_object* lean_nat_sub(lean_object*, lean_object*);
lean_object* l_Lean_Expr_getRevArg_x21(lean_object*, lean_object*);
lean_object* l_Lean_Meta_MatcherApp_altNumParams(lean_object*);
lean_object* l_Id_instMonad___lam__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Core_mkFreshUserName(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr2(lean_object*, lean_object*);
lean_object* l_Lean_Meta_mkEq___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_MatcherApp_toExpr(lean_object*);
uint8_t l_Lean_Expr_isFVar(lean_object*);
lean_object* lean_array_fget_borrowed(lean_object*, lean_object*);
lean_object* l_Id_instMonad___lam__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Id_instMonad___lam__3(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Id_instMonad___lam__2___boxed(lean_object*, lean_object*);
lean_object* l_Id_instMonad___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Id_instMonad___lam__0(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*);
lean_object* l_Lean_Array_mask___redArg(lean_object*, lean_object*);
lean_object* lean_expr_instantiate_rev(lean_object*, lean_object*);
lean_object* l_Lean_Meta_MatcherApp_transform___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Expr_abstractM___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_mk_array(lean_object*, lean_object*);
lean_object* l_Lean_Core_instMonadCoreM___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_instMonadEIO___redArg();
lean_object* l_StateRefT_x27_instMonad___redArg(lean_object*);
lean_object* l_Lean_Core_instMonadCoreM___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_ReaderT_instFunctorOfMonad___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_ReaderT_instFunctorOfMonad___redArg___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_ReaderT_instApplicativeOfMonad___redArg___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_ReaderT_instApplicativeOfMonad___redArg___lam__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_ReaderT_instApplicativeOfMonad___redArg___lam__4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_instMonadMetaM___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_instMonadMetaM___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
extern lean_object* l_Lean_Meta_Match_instInhabitedAltParamInfo_default;
lean_object* l_instInhabitedOfMonad___redArg(lean_object*, lean_object*);
lean_object* lean_panic_fn_borrowed(lean_object*, lean_object*);
lean_object* l_Array_extract___redArg(lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_Expr_isApp(lean_object*);
lean_object* l___private_Lean_Expr_0__Lean_Expr_getAppArgsAux(lean_object*, lean_object*);
lean_object* l_Lean_Environment_find_x3f(lean_object*, lean_object*, uint8_t);
lean_object* l_Lean_Expr_bindingDomain_x21(lean_object*);
lean_object* l_Array_append___redArg(lean_object*, lean_object*);
lean_object* l_Lean_Meta_etaExpand___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_withLocalDeclsDND___redArg(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t);
lean_object* l_Lean_mkAppN(lean_object*, lean_object*);
lean_object* l_Lean_Expr_app___override(lean_object*, lean_object*);
lean_object* l_Lean_Meta_inferArgumentTypesN___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Expr_bindingBody_x21(lean_object*);
lean_object* lean_expr_instantiate1(lean_object*, lean_object*);
lean_object* l_Lean_Meta_forallBoundedTelescope___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, uint8_t);
lean_object* l_Lean_Meta_forallTelescope___redArg(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t);
struct lean_results_1 l_Lean_Meta_mkLambdaFVars(lean_object*, lean_object*, uint8_t, uint8_t, uint8_t, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_ReaderT_pure___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_instMonadControlTOfPure___redArg(lean_object*);
lean_object* l_Lean_Level_ofNat(lean_object*);
lean_object* l_Lean_mkSort(lean_object*);
struct lean_results_1 l_Lean_Meta_mkFreshLevelMVar(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_array_to_list(lean_object*);
lean_object* l_Lean_Meta_inferType___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_findLocalDeclWithType_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_mkFVar(lean_object*);
struct lean_results_1 l_Lean_Meta_rwIfWith(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_MessageData_ofExpr(lean_object*);
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
uint8_t l_Lean_Expr_isAppOf(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_rwMatcher(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_mkEq(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Expr_getAppFn(lean_object*);
lean_object* l_Lean_Meta_Match_MatcherInfo_arity(lean_object*);
lean_object* lean_array_mk(lean_object*);
lean_object* l_Lean_Meta_Match_MatcherInfo_getMotivePos(lean_object*);
lean_object* l_Array_toSubarray___redArg(lean_object*, lean_object*, lean_object*);
lean_object* l_Subarray_copy___redArg(lean_object*);
lean_object* l_Lean_Meta_Match_MatcherInfo_numAlts(lean_object*);
uint8_t l_Lean_isCasesOnRecursor(lean_object*, lean_object*);
lean_object* l_Lean_Name_getPrefix(lean_object*);
lean_object* l_Lean_InductiveVal_numCtors(lean_object*);
uint8_t lean_nat_dec_le(lean_object*, lean_object*);
lean_object* l_List_lengthTR___redArg(lean_object*);
lean_object* l_Lean_Expr_looseBVarRange(lean_object*);
struct lean_results_1 l_Lean_Meta_Simp_simpMatchDiscrs_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_obj_tag_nat(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Do_SplitInfo_ctorIdx___impl(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Do_SplitInfo_ctorIdx___impl___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Do_SplitInfo_ctorElim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Do_SplitInfo_ctorElim(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Do_SplitInfo_ctorElim___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Do_SplitInfo_ite_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Do_SplitInfo_ite_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Do_SplitInfo_dite_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Do_SplitInfo_dite_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Do_SplitInfo_cond_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Do_SplitInfo_cond_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Do_SplitInfo_matcher_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Do_SplitInfo_matcher_elim(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Elab_Tactic_Do_instInhabitedSplitInfo_default___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 20, .m_capacity = 20, .m_length = 19, .m_data = "_inhabitedExprDummy"};
static const lean_object* l_Lean_Elab_Tactic_Do_instInhabitedSplitInfo_default___closed__0 = (const lean_object*)&l_Lean_Elab_Tactic_Do_instInhabitedSplitInfo_default___closed__0_value;
static const lean_ctor_object l_Lean_Elab_Tactic_Do_instInhabitedSplitInfo_default___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Elab_Tactic_Do_instInhabitedSplitInfo_default___closed__0_value),LEAN_SCALAR_PTR_LITERAL(37, 247, 56, 151, 29, 116, 116, 243)}};
static const lean_object* l_Lean_Elab_Tactic_Do_instInhabitedSplitInfo_default___closed__1 = (const lean_object*)&l_Lean_Elab_Tactic_Do_instInhabitedSplitInfo_default___closed__1_value;
static lean_once_cell_t l_Lean_Elab_Tactic_Do_instInhabitedSplitInfo_default___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_Tactic_Do_instInhabitedSplitInfo_default___closed__2;
static lean_once_cell_t l_Lean_Elab_Tactic_Do_instInhabitedSplitInfo_default___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_Tactic_Do_instInhabitedSplitInfo_default___closed__3;
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Do_instInhabitedSplitInfo_default;
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Do_instInhabitedSplitInfo;
LEAN_EXPORT lean_object* l___private_Init_Data_Nat_Basic_0__Nat_iterateTR_loop___at___00Lean_Elab_Tactic_Do_SplitInfo_resTy_spec__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Do_SplitInfo_resTy(lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_Elab_Tactic_Do_SplitInfo_altInfos_spec__0___redArg(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_Elab_Tactic_Do_SplitInfo_altInfos_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Do_SplitInfo_altInfos(lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_Elab_Tactic_Do_SplitInfo_altInfos_spec__0(lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_Elab_Tactic_Do_SplitInfo_altInfos_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Elab_Tactic_Do_SplitInfo_splitterName___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "ite"};
static const lean_object* l_Lean_Elab_Tactic_Do_SplitInfo_splitterName___closed__0 = (const lean_object*)&l_Lean_Elab_Tactic_Do_SplitInfo_splitterName___closed__0_value;
static const lean_ctor_object l_Lean_Elab_Tactic_Do_SplitInfo_splitterName___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Elab_Tactic_Do_SplitInfo_splitterName___closed__0_value),LEAN_SCALAR_PTR_LITERAL(15, 2, 151, 246, 61, 29, 192, 254)}};
static const lean_object* l_Lean_Elab_Tactic_Do_SplitInfo_splitterName___closed__1 = (const lean_object*)&l_Lean_Elab_Tactic_Do_SplitInfo_splitterName___closed__1_value;
static const lean_string_object l_Lean_Elab_Tactic_Do_SplitInfo_splitterName___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "dite"};
static const lean_object* l_Lean_Elab_Tactic_Do_SplitInfo_splitterName___closed__2 = (const lean_object*)&l_Lean_Elab_Tactic_Do_SplitInfo_splitterName___closed__2_value;
static const lean_ctor_object l_Lean_Elab_Tactic_Do_SplitInfo_splitterName___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Elab_Tactic_Do_SplitInfo_splitterName___closed__2_value),LEAN_SCALAR_PTR_LITERAL(137, 166, 197, 161, 68, 218, 116, 116)}};
static const lean_object* l_Lean_Elab_Tactic_Do_SplitInfo_splitterName___closed__3 = (const lean_object*)&l_Lean_Elab_Tactic_Do_SplitInfo_splitterName___closed__3_value;
static const lean_string_object l_Lean_Elab_Tactic_Do_SplitInfo_splitterName___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "cond"};
static const lean_object* l_Lean_Elab_Tactic_Do_SplitInfo_splitterName___closed__4 = (const lean_object*)&l_Lean_Elab_Tactic_Do_SplitInfo_splitterName___closed__4_value;
static const lean_ctor_object l_Lean_Elab_Tactic_Do_SplitInfo_splitterName___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Elab_Tactic_Do_SplitInfo_splitterName___closed__4_value),LEAN_SCALAR_PTR_LITERAL(130, 140, 200, 235, 144, 197, 118, 1)}};
static const lean_object* l_Lean_Elab_Tactic_Do_SplitInfo_splitterName___closed__5 = (const lean_object*)&l_Lean_Elab_Tactic_Do_SplitInfo_splitterName___closed__5_value;
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Do_SplitInfo_splitterName(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Do_SplitInfo_splitterName___boxed(lean_object*);
static const lean_array_object l_Lean_Elab_Tactic_Do_SplitInfo_extraArgs___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_Elab_Tactic_Do_SplitInfo_extraArgs___closed__0 = (const lean_object*)&l_Lean_Elab_Tactic_Do_SplitInfo_extraArgs___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Do_SplitInfo_extraArgs(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Do_SplitInfo_extraArgs___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Do_SplitInfo_discriminants(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Do_SplitInfo_discriminants___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Do_SplitInfo_expr(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Do_SplitInfo_withAbstract___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Do_SplitInfo_withAbstract___redArg___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Elab_Tactic_Do_SplitInfo_withAbstract___redArg___lam__2___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "e"};
static const lean_object* l_Lean_Elab_Tactic_Do_SplitInfo_withAbstract___redArg___lam__2___closed__0 = (const lean_object*)&l_Lean_Elab_Tactic_Do_SplitInfo_withAbstract___redArg___lam__2___closed__0_value;
static const lean_ctor_object l_Lean_Elab_Tactic_Do_SplitInfo_withAbstract___redArg___lam__2___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Elab_Tactic_Do_SplitInfo_withAbstract___redArg___lam__2___closed__0_value),LEAN_SCALAR_PTR_LITERAL(26, 154, 90, 102, 217, 192, 49, 255)}};
static const lean_object* l_Lean_Elab_Tactic_Do_SplitInfo_withAbstract___redArg___lam__2___closed__1 = (const lean_object*)&l_Lean_Elab_Tactic_Do_SplitInfo_withAbstract___redArg___lam__2___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Do_SplitInfo_withAbstract___redArg___lam__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Elab_Tactic_Do_SplitInfo_withAbstract___redArg___lam__3___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "t"};
static const lean_object* l_Lean_Elab_Tactic_Do_SplitInfo_withAbstract___redArg___lam__3___closed__0 = (const lean_object*)&l_Lean_Elab_Tactic_Do_SplitInfo_withAbstract___redArg___lam__3___closed__0_value;
static const lean_ctor_object l_Lean_Elab_Tactic_Do_SplitInfo_withAbstract___redArg___lam__3___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Elab_Tactic_Do_SplitInfo_withAbstract___redArg___lam__3___closed__0_value),LEAN_SCALAR_PTR_LITERAL(123, 228, 43, 115, 146, 126, 91, 53)}};
static const lean_object* l_Lean_Elab_Tactic_Do_SplitInfo_withAbstract___redArg___lam__3___closed__1 = (const lean_object*)&l_Lean_Elab_Tactic_Do_SplitInfo_withAbstract___redArg___lam__3___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Do_SplitInfo_withAbstract___redArg___lam__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Elab_Tactic_Do_SplitInfo_withAbstract___redArg___lam__4___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "dec"};
static const lean_object* l_Lean_Elab_Tactic_Do_SplitInfo_withAbstract___redArg___lam__4___closed__0 = (const lean_object*)&l_Lean_Elab_Tactic_Do_SplitInfo_withAbstract___redArg___lam__4___closed__0_value;
static const lean_ctor_object l_Lean_Elab_Tactic_Do_SplitInfo_withAbstract___redArg___lam__4___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Elab_Tactic_Do_SplitInfo_withAbstract___redArg___lam__4___closed__0_value),LEAN_SCALAR_PTR_LITERAL(133, 11, 154, 178, 201, 214, 183, 192)}};
static const lean_object* l_Lean_Elab_Tactic_Do_SplitInfo_withAbstract___redArg___lam__4___closed__1 = (const lean_object*)&l_Lean_Elab_Tactic_Do_SplitInfo_withAbstract___redArg___lam__4___closed__1_value;
static const lean_string_object l_Lean_Elab_Tactic_Do_SplitInfo_withAbstract___redArg___lam__4___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "Decidable"};
static const lean_object* l_Lean_Elab_Tactic_Do_SplitInfo_withAbstract___redArg___lam__4___closed__2 = (const lean_object*)&l_Lean_Elab_Tactic_Do_SplitInfo_withAbstract___redArg___lam__4___closed__2_value;
static const lean_ctor_object l_Lean_Elab_Tactic_Do_SplitInfo_withAbstract___redArg___lam__4___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Elab_Tactic_Do_SplitInfo_withAbstract___redArg___lam__4___closed__2_value),LEAN_SCALAR_PTR_LITERAL(87, 187, 205, 215, 218, 218, 68, 60)}};
static const lean_object* l_Lean_Elab_Tactic_Do_SplitInfo_withAbstract___redArg___lam__4___closed__3 = (const lean_object*)&l_Lean_Elab_Tactic_Do_SplitInfo_withAbstract___redArg___lam__4___closed__3_value;
static lean_once_cell_t l_Lean_Elab_Tactic_Do_SplitInfo_withAbstract___redArg___lam__4___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_Tactic_Do_SplitInfo_withAbstract___redArg___lam__4___closed__4;
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Do_SplitInfo_withAbstract___redArg___lam__4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_Do_SplitInfo_withAbstract___redArg___lam__5(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Do_SplitInfo_withAbstract___redArg___lam__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Do_SplitInfo_withAbstract___redArg___lam__6(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Do_SplitInfo_withAbstract___redArg___lam__7(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Do_SplitInfo_withAbstract___redArg___lam__8(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Do_SplitInfo_withAbstract___redArg___lam__9(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_Do_SplitInfo_withAbstract___redArg___lam__10(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Do_SplitInfo_withAbstract___redArg___lam__10___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Do_SplitInfo_withAbstract___redArg___lam__11(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Do_SplitInfo_withAbstract___redArg___lam__12(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Do_SplitInfo_withAbstract___redArg___lam__13(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Do_SplitInfo_withAbstract___redArg___lam__14(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Do_SplitInfo_withAbstract___redArg___lam__15(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Do_SplitInfo_withAbstract___redArg___lam__16(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Do_SplitInfo_withAbstract___redArg___lam__17(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_Do_SplitInfo_withAbstract___redArg___lam__18(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Do_SplitInfo_withAbstract___redArg___lam__18___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Elab_Tactic_Do_SplitInfo_withAbstract___redArg___lam__19___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "alt"};
static const lean_object* l_Lean_Elab_Tactic_Do_SplitInfo_withAbstract___redArg___lam__19___closed__0 = (const lean_object*)&l_Lean_Elab_Tactic_Do_SplitInfo_withAbstract___redArg___lam__19___closed__0_value;
static const lean_ctor_object l_Lean_Elab_Tactic_Do_SplitInfo_withAbstract___redArg___lam__19___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Elab_Tactic_Do_SplitInfo_withAbstract___redArg___lam__19___closed__0_value),LEAN_SCALAR_PTR_LITERAL(242, 128, 245, 49, 225, 62, 36, 86)}};
static const lean_object* l_Lean_Elab_Tactic_Do_SplitInfo_withAbstract___redArg___lam__19___closed__1 = (const lean_object*)&l_Lean_Elab_Tactic_Do_SplitInfo_withAbstract___redArg___lam__19___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Do_SplitInfo_withAbstract___redArg___lam__19(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Do_SplitInfo_withAbstract___redArg___lam__19___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_Do_SplitInfo_withAbstract___redArg___lam__20(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Do_SplitInfo_withAbstract___redArg___lam__20___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Do_SplitInfo_withAbstract___redArg___lam__21(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Do_SplitInfo_withAbstract___redArg___lam__21___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Lean_Elab_Tactic_Do_SplitInfo_withAbstract___redArg___lam__22___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Meta_etaExpand___boxed, .m_arity = 6, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Elab_Tactic_Do_SplitInfo_withAbstract___redArg___lam__22___closed__0 = (const lean_object*)&l_Lean_Elab_Tactic_Do_SplitInfo_withAbstract___redArg___lam__22___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Do_SplitInfo_withAbstract___redArg___lam__22(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Lean_Elab_Tactic_Do_SplitInfo_withAbstract___redArg___lam__23___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Id_instMonad___lam__0, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Elab_Tactic_Do_SplitInfo_withAbstract___redArg___lam__23___closed__0 = (const lean_object*)&l_Lean_Elab_Tactic_Do_SplitInfo_withAbstract___redArg___lam__23___closed__0_value;
static const lean_closure_object l_Lean_Elab_Tactic_Do_SplitInfo_withAbstract___redArg___lam__23___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Id_instMonad___lam__1___boxed, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Elab_Tactic_Do_SplitInfo_withAbstract___redArg___lam__23___closed__1 = (const lean_object*)&l_Lean_Elab_Tactic_Do_SplitInfo_withAbstract___redArg___lam__23___closed__1_value;
static const lean_closure_object l_Lean_Elab_Tactic_Do_SplitInfo_withAbstract___redArg___lam__23___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Id_instMonad___lam__2___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Elab_Tactic_Do_SplitInfo_withAbstract___redArg___lam__23___closed__2 = (const lean_object*)&l_Lean_Elab_Tactic_Do_SplitInfo_withAbstract___redArg___lam__23___closed__2_value;
static const lean_closure_object l_Lean_Elab_Tactic_Do_SplitInfo_withAbstract___redArg___lam__23___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Id_instMonad___lam__3, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Elab_Tactic_Do_SplitInfo_withAbstract___redArg___lam__23___closed__3 = (const lean_object*)&l_Lean_Elab_Tactic_Do_SplitInfo_withAbstract___redArg___lam__23___closed__3_value;
static const lean_closure_object l_Lean_Elab_Tactic_Do_SplitInfo_withAbstract___redArg___lam__23___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Id_instMonad___lam__4___boxed, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Elab_Tactic_Do_SplitInfo_withAbstract___redArg___lam__23___closed__4 = (const lean_object*)&l_Lean_Elab_Tactic_Do_SplitInfo_withAbstract___redArg___lam__23___closed__4_value;
static const lean_closure_object l_Lean_Elab_Tactic_Do_SplitInfo_withAbstract___redArg___lam__23___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Id_instMonad___lam__5___boxed, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Elab_Tactic_Do_SplitInfo_withAbstract___redArg___lam__23___closed__5 = (const lean_object*)&l_Lean_Elab_Tactic_Do_SplitInfo_withAbstract___redArg___lam__23___closed__5_value;
static const lean_closure_object l_Lean_Elab_Tactic_Do_SplitInfo_withAbstract___redArg___lam__23___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Id_instMonad___lam__6, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Elab_Tactic_Do_SplitInfo_withAbstract___redArg___lam__23___closed__6 = (const lean_object*)&l_Lean_Elab_Tactic_Do_SplitInfo_withAbstract___redArg___lam__23___closed__6_value;
static const lean_ctor_object l_Lean_Elab_Tactic_Do_SplitInfo_withAbstract___redArg___lam__23___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)&l_Lean_Elab_Tactic_Do_SplitInfo_withAbstract___redArg___lam__23___closed__0_value),((lean_object*)&l_Lean_Elab_Tactic_Do_SplitInfo_withAbstract___redArg___lam__23___closed__1_value)}};
static const lean_object* l_Lean_Elab_Tactic_Do_SplitInfo_withAbstract___redArg___lam__23___closed__7 = (const lean_object*)&l_Lean_Elab_Tactic_Do_SplitInfo_withAbstract___redArg___lam__23___closed__7_value;
static const lean_ctor_object l_Lean_Elab_Tactic_Do_SplitInfo_withAbstract___redArg___lam__23___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*5 + 0, .m_other = 5, .m_tag = 0}, .m_objs = {((lean_object*)&l_Lean_Elab_Tactic_Do_SplitInfo_withAbstract___redArg___lam__23___closed__7_value),((lean_object*)&l_Lean_Elab_Tactic_Do_SplitInfo_withAbstract___redArg___lam__23___closed__2_value),((lean_object*)&l_Lean_Elab_Tactic_Do_SplitInfo_withAbstract___redArg___lam__23___closed__3_value),((lean_object*)&l_Lean_Elab_Tactic_Do_SplitInfo_withAbstract___redArg___lam__23___closed__4_value),((lean_object*)&l_Lean_Elab_Tactic_Do_SplitInfo_withAbstract___redArg___lam__23___closed__5_value)}};
static const lean_object* l_Lean_Elab_Tactic_Do_SplitInfo_withAbstract___redArg___lam__23___closed__8 = (const lean_object*)&l_Lean_Elab_Tactic_Do_SplitInfo_withAbstract___redArg___lam__23___closed__8_value;
static const lean_ctor_object l_Lean_Elab_Tactic_Do_SplitInfo_withAbstract___redArg___lam__23___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)&l_Lean_Elab_Tactic_Do_SplitInfo_withAbstract___redArg___lam__23___closed__8_value),((lean_object*)&l_Lean_Elab_Tactic_Do_SplitInfo_withAbstract___redArg___lam__23___closed__6_value)}};
static const lean_object* l_Lean_Elab_Tactic_Do_SplitInfo_withAbstract___redArg___lam__23___closed__9 = (const lean_object*)&l_Lean_Elab_Tactic_Do_SplitInfo_withAbstract___redArg___lam__23___closed__9_value;
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Do_SplitInfo_withAbstract___redArg___lam__23(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Do_SplitInfo_withAbstract___redArg___lam__24(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Do_SplitInfo_withAbstract___redArg___lam__24___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Do_SplitInfo_withAbstract___redArg___lam__25(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Do_SplitInfo_withAbstract___redArg___lam__25___boxed(lean_object**);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Do_SplitInfo_withAbstract___redArg___lam__26(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Do_SplitInfo_withAbstract___redArg___lam__26___boxed(lean_object**);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Do_SplitInfo_withAbstract___redArg___lam__27(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Do_SplitInfo_withAbstract___redArg___lam__27___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Do_SplitInfo_withAbstract___redArg___lam__28(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_Do_SplitInfo_withAbstract___redArg___lam__29(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Do_SplitInfo_withAbstract___redArg___lam__29___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_Elab_Tactic_Do_SplitInfo_withAbstract___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_Tactic_Do_SplitInfo_withAbstract___redArg___closed__0;
static lean_once_cell_t l_Lean_Elab_Tactic_Do_SplitInfo_withAbstract___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_Tactic_Do_SplitInfo_withAbstract___redArg___closed__1;
static const lean_closure_object l_Lean_Elab_Tactic_Do_SplitInfo_withAbstract___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Core_instMonadCoreM___lam__0___boxed, .m_arity = 5, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Elab_Tactic_Do_SplitInfo_withAbstract___redArg___closed__2 = (const lean_object*)&l_Lean_Elab_Tactic_Do_SplitInfo_withAbstract___redArg___closed__2_value;
static const lean_closure_object l_Lean_Elab_Tactic_Do_SplitInfo_withAbstract___redArg___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Core_instMonadCoreM___lam__1___boxed, .m_arity = 7, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Elab_Tactic_Do_SplitInfo_withAbstract___redArg___closed__3 = (const lean_object*)&l_Lean_Elab_Tactic_Do_SplitInfo_withAbstract___redArg___closed__3_value;
static const lean_closure_object l_Lean_Elab_Tactic_Do_SplitInfo_withAbstract___redArg___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Meta_instMonadMetaM___lam__0___boxed, .m_arity = 7, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Elab_Tactic_Do_SplitInfo_withAbstract___redArg___closed__4 = (const lean_object*)&l_Lean_Elab_Tactic_Do_SplitInfo_withAbstract___redArg___closed__4_value;
static const lean_closure_object l_Lean_Elab_Tactic_Do_SplitInfo_withAbstract___redArg___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Meta_instMonadMetaM___lam__1___boxed, .m_arity = 9, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Elab_Tactic_Do_SplitInfo_withAbstract___redArg___closed__5 = (const lean_object*)&l_Lean_Elab_Tactic_Do_SplitInfo_withAbstract___redArg___closed__5_value;
static const lean_string_object l_Lean_Elab_Tactic_Do_SplitInfo_withAbstract___redArg___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "c"};
static const lean_object* l_Lean_Elab_Tactic_Do_SplitInfo_withAbstract___redArg___closed__6 = (const lean_object*)&l_Lean_Elab_Tactic_Do_SplitInfo_withAbstract___redArg___closed__6_value;
static const lean_ctor_object l_Lean_Elab_Tactic_Do_SplitInfo_withAbstract___redArg___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Elab_Tactic_Do_SplitInfo_withAbstract___redArg___closed__6_value),LEAN_SCALAR_PTR_LITERAL(38, 183, 255, 58, 84, 31, 100, 5)}};
static const lean_object* l_Lean_Elab_Tactic_Do_SplitInfo_withAbstract___redArg___closed__7 = (const lean_object*)&l_Lean_Elab_Tactic_Do_SplitInfo_withAbstract___redArg___closed__7_value;
static lean_once_cell_t l_Lean_Elab_Tactic_Do_SplitInfo_withAbstract___redArg___closed__8_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_Tactic_Do_SplitInfo_withAbstract___redArg___closed__8;
static lean_once_cell_t l_Lean_Elab_Tactic_Do_SplitInfo_withAbstract___redArg___closed__9_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_Tactic_Do_SplitInfo_withAbstract___redArg___closed__9;
static const lean_string_object l_Lean_Elab_Tactic_Do_SplitInfo_withAbstract___redArg___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Bool"};
static const lean_object* l_Lean_Elab_Tactic_Do_SplitInfo_withAbstract___redArg___closed__10 = (const lean_object*)&l_Lean_Elab_Tactic_Do_SplitInfo_withAbstract___redArg___closed__10_value;
static const lean_ctor_object l_Lean_Elab_Tactic_Do_SplitInfo_withAbstract___redArg___closed__11_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Elab_Tactic_Do_SplitInfo_withAbstract___redArg___closed__10_value),LEAN_SCALAR_PTR_LITERAL(250, 44, 198, 216, 184, 195, 199, 178)}};
static const lean_object* l_Lean_Elab_Tactic_Do_SplitInfo_withAbstract___redArg___closed__11 = (const lean_object*)&l_Lean_Elab_Tactic_Do_SplitInfo_withAbstract___redArg___closed__11_value;
static lean_once_cell_t l_Lean_Elab_Tactic_Do_SplitInfo_withAbstract___redArg___closed__12_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_Tactic_Do_SplitInfo_withAbstract___redArg___closed__12;
static const lean_closure_object l_Lean_Elab_Tactic_Do_SplitInfo_withAbstract___redArg___closed__13_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Elab_Tactic_Do_SplitInfo_withAbstract___redArg___lam__19___boxed, .m_arity = 3, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Elab_Tactic_Do_SplitInfo_withAbstract___redArg___closed__13 = (const lean_object*)&l_Lean_Elab_Tactic_Do_SplitInfo_withAbstract___redArg___closed__13_value;
static const lean_closure_object l_Lean_Elab_Tactic_Do_SplitInfo_withAbstract___redArg___closed__14_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Elab_Tactic_Do_SplitInfo_withAbstract___redArg___lam__20___boxed, .m_arity = 6, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Elab_Tactic_Do_SplitInfo_withAbstract___redArg___closed__14 = (const lean_object*)&l_Lean_Elab_Tactic_Do_SplitInfo_withAbstract___redArg___closed__14_value;
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Do_SplitInfo_withAbstract___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Do_SplitInfo_withAbstract(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Do_SplitInfo_withAbstract___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Do_SplitInfo_splitWith___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Elab_Tactic_Do_SplitInfo_splitWith___redArg___lam__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "isFalse"};
static const lean_object* l_Lean_Elab_Tactic_Do_SplitInfo_splitWith___redArg___lam__1___closed__0 = (const lean_object*)&l_Lean_Elab_Tactic_Do_SplitInfo_splitWith___redArg___lam__1___closed__0_value;
static const lean_ctor_object l_Lean_Elab_Tactic_Do_SplitInfo_splitWith___redArg___lam__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Elab_Tactic_Do_SplitInfo_splitWith___redArg___lam__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(113, 70, 3, 12, 31, 103, 230, 247)}};
static const lean_object* l_Lean_Elab_Tactic_Do_SplitInfo_splitWith___redArg___lam__1___closed__1 = (const lean_object*)&l_Lean_Elab_Tactic_Do_SplitInfo_splitWith___redArg___lam__1___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Do_SplitInfo_splitWith___redArg___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Do_SplitInfo_splitWith___redArg___lam__2(lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Do_SplitInfo_splitWith___redArg___lam__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Elab_Tactic_Do_SplitInfo_splitWith___redArg___lam__3___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "isTrue"};
static const lean_object* l_Lean_Elab_Tactic_Do_SplitInfo_splitWith___redArg___lam__3___closed__0 = (const lean_object*)&l_Lean_Elab_Tactic_Do_SplitInfo_splitWith___redArg___lam__3___closed__0_value;
static const lean_ctor_object l_Lean_Elab_Tactic_Do_SplitInfo_splitWith___redArg___lam__3___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Elab_Tactic_Do_SplitInfo_splitWith___redArg___lam__3___closed__0_value),LEAN_SCALAR_PTR_LITERAL(125, 82, 240, 34, 69, 121, 64, 234)}};
static const lean_object* l_Lean_Elab_Tactic_Do_SplitInfo_splitWith___redArg___lam__3___closed__1 = (const lean_object*)&l_Lean_Elab_Tactic_Do_SplitInfo_splitWith___redArg___lam__3___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Do_SplitInfo_splitWith___redArg___lam__3(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Do_SplitInfo_splitWith___redArg___lam__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Do_SplitInfo_splitWith___redArg___lam__5(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Do_SplitInfo_splitWith___redArg___lam__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Do_SplitInfo_splitWith___redArg___lam__4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Do_SplitInfo_splitWith___redArg___lam__6(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Do_SplitInfo_splitWith___redArg___lam__6___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Do_SplitInfo_splitWith___redArg___lam__7(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_Do_SplitInfo_splitWith___redArg___lam__8(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Do_SplitInfo_splitWith___redArg___lam__8___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_ctor_object l_Lean_Elab_Tactic_Do_SplitInfo_splitWith___redArg___lam__9___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*5 + 0, .m_other = 5, .m_tag = 0}, .m_objs = {((lean_object*)&l_Lean_Elab_Tactic_Do_SplitInfo_extraArgs___closed__0_value),((lean_object*)&l_Lean_Elab_Tactic_Do_SplitInfo_extraArgs___closed__0_value),((lean_object*)&l_Lean_Elab_Tactic_Do_SplitInfo_extraArgs___closed__0_value),((lean_object*)&l_Lean_Elab_Tactic_Do_SplitInfo_extraArgs___closed__0_value),((lean_object*)&l_Lean_Elab_Tactic_Do_SplitInfo_extraArgs___closed__0_value)}};
static const lean_object* l_Lean_Elab_Tactic_Do_SplitInfo_splitWith___redArg___lam__9___closed__0 = (const lean_object*)&l_Lean_Elab_Tactic_Do_SplitInfo_splitWith___redArg___lam__9___closed__0_value;
static const lean_string_object l_Lean_Elab_Tactic_Do_SplitInfo_splitWith___redArg___lam__9___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "h"};
static const lean_object* l_Lean_Elab_Tactic_Do_SplitInfo_splitWith___redArg___lam__9___closed__1 = (const lean_object*)&l_Lean_Elab_Tactic_Do_SplitInfo_splitWith___redArg___lam__9___closed__1_value;
static const lean_ctor_object l_Lean_Elab_Tactic_Do_SplitInfo_splitWith___redArg___lam__9___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Elab_Tactic_Do_SplitInfo_splitWith___redArg___lam__9___closed__1_value),LEAN_SCALAR_PTR_LITERAL(176, 181, 207, 77, 197, 87, 68, 121)}};
static const lean_object* l_Lean_Elab_Tactic_Do_SplitInfo_splitWith___redArg___lam__9___closed__2 = (const lean_object*)&l_Lean_Elab_Tactic_Do_SplitInfo_splitWith___redArg___lam__9___closed__2_value;
static const lean_closure_object l_Lean_Elab_Tactic_Do_SplitInfo_splitWith___redArg___lam__9___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*1, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Elab_Tactic_Do_SplitInfo_splitWith___redArg___lam__8___boxed, .m_arity = 6, .m_num_fixed = 1, .m_objs = {((lean_object*)&l_Lean_Elab_Tactic_Do_SplitInfo_splitWith___redArg___lam__9___closed__2_value)} };
static const lean_object* l_Lean_Elab_Tactic_Do_SplitInfo_splitWith___redArg___lam__9___closed__3 = (const lean_object*)&l_Lean_Elab_Tactic_Do_SplitInfo_splitWith___redArg___lam__9___closed__3_value;
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Do_SplitInfo_splitWith___redArg___lam__9(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Do_SplitInfo_splitWith___redArg___lam__9___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Do_SplitInfo_splitWith___redArg___lam__10(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Do_SplitInfo_splitWith___redArg___lam__11(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Do_SplitInfo_splitWith___redArg___lam__13(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Do_SplitInfo_splitWith___redArg___lam__17(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Do_SplitInfo_splitWith___redArg___lam__17___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Do_SplitInfo_splitWith___redArg___lam__12(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Do_SplitInfo_splitWith___redArg___lam__14(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Elab_Tactic_Do_SplitInfo_splitWith___redArg___lam__20___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "dcond"};
static const lean_object* l_Lean_Elab_Tactic_Do_SplitInfo_splitWith___redArg___lam__20___closed__0 = (const lean_object*)&l_Lean_Elab_Tactic_Do_SplitInfo_splitWith___redArg___lam__20___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Do_SplitInfo_splitWith___redArg___lam__20(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Do_SplitInfo_splitWith___redArg___lam__15(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Do_SplitInfo_splitWith___redArg___lam__15___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Do_SplitInfo_splitWith___redArg___lam__16(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Elab_Tactic_Do_SplitInfo_splitWith___redArg___lam__18___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "false"};
static const lean_object* l_Lean_Elab_Tactic_Do_SplitInfo_splitWith___redArg___lam__18___closed__0 = (const lean_object*)&l_Lean_Elab_Tactic_Do_SplitInfo_splitWith___redArg___lam__18___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Do_SplitInfo_splitWith___redArg___lam__18(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Elab_Tactic_Do_SplitInfo_splitWith___redArg___lam__19___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "true"};
static const lean_object* l_Lean_Elab_Tactic_Do_SplitInfo_splitWith___redArg___lam__19___closed__0 = (const lean_object*)&l_Lean_Elab_Tactic_Do_SplitInfo_splitWith___redArg___lam__19___closed__0_value;
static const lean_ctor_object l_Lean_Elab_Tactic_Do_SplitInfo_splitWith___redArg___lam__19___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Elab_Tactic_Do_SplitInfo_withAbstract___redArg___closed__10_value),LEAN_SCALAR_PTR_LITERAL(250, 44, 198, 216, 184, 195, 199, 178)}};
static const lean_ctor_object l_Lean_Elab_Tactic_Do_SplitInfo_splitWith___redArg___lam__19___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Tactic_Do_SplitInfo_splitWith___redArg___lam__19___closed__1_value_aux_0),((lean_object*)&l_Lean_Elab_Tactic_Do_SplitInfo_splitWith___redArg___lam__19___closed__0_value),LEAN_SCALAR_PTR_LITERAL(22, 245, 194, 28, 184, 9, 113, 128)}};
static const lean_object* l_Lean_Elab_Tactic_Do_SplitInfo_splitWith___redArg___lam__19___closed__1 = (const lean_object*)&l_Lean_Elab_Tactic_Do_SplitInfo_splitWith___redArg___lam__19___closed__1_value;
static lean_once_cell_t l_Lean_Elab_Tactic_Do_SplitInfo_splitWith___redArg___lam__19___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_Tactic_Do_SplitInfo_splitWith___redArg___lam__19___closed__2;
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Do_SplitInfo_splitWith___redArg___lam__19(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Do_SplitInfo_splitWith___redArg___lam__22(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Do_SplitInfo_splitWith___redArg___lam__22___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Do_SplitInfo_splitWith___redArg___lam__21(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Do_SplitInfo_splitWith___redArg___lam__21___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_Elab_Tactic_Do_SplitInfo_splitWith___redArg___lam__23(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Do_SplitInfo_splitWith___redArg___lam__23___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Do_SplitInfo_splitWith___redArg___lam__24(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Do_SplitInfo_splitWith___redArg___lam__24___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Do_SplitInfo_splitWith___redArg___lam__25(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Do_SplitInfo_splitWith___redArg___lam__25___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Lean_Elab_Tactic_Do_SplitInfo_splitWith___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Meta_MatcherApp_toExpr, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Elab_Tactic_Do_SplitInfo_splitWith___redArg___closed__0 = (const lean_object*)&l_Lean_Elab_Tactic_Do_SplitInfo_splitWith___redArg___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Do_SplitInfo_splitWith___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Do_SplitInfo_splitWith___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Do_SplitInfo_splitWith(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Do_SplitInfo_splitWith___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_Do_SplitInfo_simpDiscrs_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Do_SplitInfo_simpDiscrs_x3f___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_getMatcherInfo_x3f___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_Tactic_Do_getSplitInfo_x3f_spec__0_spec__2___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_getMatcherInfo_x3f___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_Tactic_Do_getSplitInfo_x3f_spec__0_spec__2___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_Tactic_Do_getSplitInfo_x3f_spec__0_spec__0_spec__1_spec__4_spec__6_spec__8_spec__10_spec__11(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_Tactic_Do_getSplitInfo_x3f_spec__0_spec__0_spec__1_spec__4_spec__6_spec__8_spec__10_spec__11___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_Tactic_Do_getSplitInfo_x3f_spec__0_spec__0_spec__1_spec__4_spec__6_spec__8_spec__10___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_Tactic_Do_getSplitInfo_x3f_spec__0_spec__0_spec__1_spec__4_spec__6_spec__8_spec__10___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_Tactic_Do_getSplitInfo_x3f_spec__0_spec__0_spec__1_spec__4_spec__6_spec__8___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_Tactic_Do_getSplitInfo_x3f_spec__0_spec__0_spec__1_spec__4_spec__6_spec__8___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_Tactic_Do_getSplitInfo_x3f_spec__0_spec__0_spec__1_spec__4_spec__6_spec__7_spec__8___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_Tactic_Do_getSplitInfo_x3f_spec__0_spec__0_spec__1_spec__4_spec__6_spec__7_spec__8___redArg___closed__0;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_Tactic_Do_getSplitInfo_x3f_spec__0_spec__0_spec__1_spec__4_spec__6_spec__7_spec__8___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_Tactic_Do_getSplitInfo_x3f_spec__0_spec__0_spec__1_spec__4_spec__6_spec__7_spec__8___redArg___closed__1;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_Tactic_Do_getSplitInfo_x3f_spec__0_spec__0_spec__1_spec__4_spec__6_spec__7_spec__8___redArg___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_Tactic_Do_getSplitInfo_x3f_spec__0_spec__0_spec__1_spec__4_spec__6_spec__7_spec__8___redArg___closed__2;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_Tactic_Do_getSplitInfo_x3f_spec__0_spec__0_spec__1_spec__4_spec__6_spec__7_spec__8___redArg___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_Tactic_Do_getSplitInfo_x3f_spec__0_spec__0_spec__1_spec__4_spec__6_spec__7_spec__8___redArg___closed__3;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_Tactic_Do_getSplitInfo_x3f_spec__0_spec__0_spec__1_spec__4_spec__6_spec__7_spec__8___redArg___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_Tactic_Do_getSplitInfo_x3f_spec__0_spec__0_spec__1_spec__4_spec__6_spec__7_spec__8___redArg___closed__4;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_Tactic_Do_getSplitInfo_x3f_spec__0_spec__0_spec__1_spec__4_spec__6_spec__7_spec__8___redArg___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_Tactic_Do_getSplitInfo_x3f_spec__0_spec__0_spec__1_spec__4_spec__6_spec__7_spec__8___redArg___closed__5;
static const lean_string_object l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_Tactic_Do_getSplitInfo_x3f_spec__0_spec__0_spec__1_spec__4_spec__6_spec__7_spec__8___redArg___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 24, .m_capacity = 24, .m_length = 23, .m_data = "A private declaration `"};
static const lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_Tactic_Do_getSplitInfo_x3f_spec__0_spec__0_spec__1_spec__4_spec__6_spec__7_spec__8___redArg___closed__6 = (const lean_object*)&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_Tactic_Do_getSplitInfo_x3f_spec__0_spec__0_spec__1_spec__4_spec__6_spec__7_spec__8___redArg___closed__6_value;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_Tactic_Do_getSplitInfo_x3f_spec__0_spec__0_spec__1_spec__4_spec__6_spec__7_spec__8___redArg___closed__7_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_Tactic_Do_getSplitInfo_x3f_spec__0_spec__0_spec__1_spec__4_spec__6_spec__7_spec__8___redArg___closed__7;
static const lean_string_object l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_Tactic_Do_getSplitInfo_x3f_spec__0_spec__0_spec__1_spec__4_spec__6_spec__7_spec__8___redArg___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 79, .m_capacity = 79, .m_length = 78, .m_data = "` (from the current module) exists but would need to be public to access here."};
static const lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_Tactic_Do_getSplitInfo_x3f_spec__0_spec__0_spec__1_spec__4_spec__6_spec__7_spec__8___redArg___closed__8 = (const lean_object*)&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_Tactic_Do_getSplitInfo_x3f_spec__0_spec__0_spec__1_spec__4_spec__6_spec__7_spec__8___redArg___closed__8_value;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_Tactic_Do_getSplitInfo_x3f_spec__0_spec__0_spec__1_spec__4_spec__6_spec__7_spec__8___redArg___closed__9_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_Tactic_Do_getSplitInfo_x3f_spec__0_spec__0_spec__1_spec__4_spec__6_spec__7_spec__8___redArg___closed__9;
static const lean_string_object l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_Tactic_Do_getSplitInfo_x3f_spec__0_spec__0_spec__1_spec__4_spec__6_spec__7_spec__8___redArg___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 23, .m_capacity = 23, .m_length = 22, .m_data = "A public declaration `"};
static const lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_Tactic_Do_getSplitInfo_x3f_spec__0_spec__0_spec__1_spec__4_spec__6_spec__7_spec__8___redArg___closed__10 = (const lean_object*)&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_Tactic_Do_getSplitInfo_x3f_spec__0_spec__0_spec__1_spec__4_spec__6_spec__7_spec__8___redArg___closed__10_value;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_Tactic_Do_getSplitInfo_x3f_spec__0_spec__0_spec__1_spec__4_spec__6_spec__7_spec__8___redArg___closed__11_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_Tactic_Do_getSplitInfo_x3f_spec__0_spec__0_spec__1_spec__4_spec__6_spec__7_spec__8___redArg___closed__11;
static const lean_string_object l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_Tactic_Do_getSplitInfo_x3f_spec__0_spec__0_spec__1_spec__4_spec__6_spec__7_spec__8___redArg___closed__12_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 68, .m_capacity = 68, .m_length = 67, .m_data = "` exists but is imported privately; consider adding `public import "};
static const lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_Tactic_Do_getSplitInfo_x3f_spec__0_spec__0_spec__1_spec__4_spec__6_spec__7_spec__8___redArg___closed__12 = (const lean_object*)&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_Tactic_Do_getSplitInfo_x3f_spec__0_spec__0_spec__1_spec__4_spec__6_spec__7_spec__8___redArg___closed__12_value;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_Tactic_Do_getSplitInfo_x3f_spec__0_spec__0_spec__1_spec__4_spec__6_spec__7_spec__8___redArg___closed__13_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_Tactic_Do_getSplitInfo_x3f_spec__0_spec__0_spec__1_spec__4_spec__6_spec__7_spec__8___redArg___closed__13;
static const lean_string_object l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_Tactic_Do_getSplitInfo_x3f_spec__0_spec__0_spec__1_spec__4_spec__6_spec__7_spec__8___redArg___closed__14_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "`."};
static const lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_Tactic_Do_getSplitInfo_x3f_spec__0_spec__0_spec__1_spec__4_spec__6_spec__7_spec__8___redArg___closed__14 = (const lean_object*)&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_Tactic_Do_getSplitInfo_x3f_spec__0_spec__0_spec__1_spec__4_spec__6_spec__7_spec__8___redArg___closed__14_value;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_Tactic_Do_getSplitInfo_x3f_spec__0_spec__0_spec__1_spec__4_spec__6_spec__7_spec__8___redArg___closed__15_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_Tactic_Do_getSplitInfo_x3f_spec__0_spec__0_spec__1_spec__4_spec__6_spec__7_spec__8___redArg___closed__15;
static const lean_string_object l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_Tactic_Do_getSplitInfo_x3f_spec__0_spec__0_spec__1_spec__4_spec__6_spec__7_spec__8___redArg___closed__16_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 16, .m_capacity = 16, .m_length = 15, .m_data = "A declaration `"};
static const lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_Tactic_Do_getSplitInfo_x3f_spec__0_spec__0_spec__1_spec__4_spec__6_spec__7_spec__8___redArg___closed__16 = (const lean_object*)&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_Tactic_Do_getSplitInfo_x3f_spec__0_spec__0_spec__1_spec__4_spec__6_spec__7_spec__8___redArg___closed__16_value;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_Tactic_Do_getSplitInfo_x3f_spec__0_spec__0_spec__1_spec__4_spec__6_spec__7_spec__8___redArg___closed__17_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_Tactic_Do_getSplitInfo_x3f_spec__0_spec__0_spec__1_spec__4_spec__6_spec__7_spec__8___redArg___closed__17;
static const lean_string_object l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_Tactic_Do_getSplitInfo_x3f_spec__0_spec__0_spec__1_spec__4_spec__6_spec__7_spec__8___redArg___closed__18_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 35, .m_capacity = 35, .m_length = 34, .m_data = "` exists in the private scope of `"};
static const lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_Tactic_Do_getSplitInfo_x3f_spec__0_spec__0_spec__1_spec__4_spec__6_spec__7_spec__8___redArg___closed__18 = (const lean_object*)&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_Tactic_Do_getSplitInfo_x3f_spec__0_spec__0_spec__1_spec__4_spec__6_spec__7_spec__8___redArg___closed__18_value;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_Tactic_Do_getSplitInfo_x3f_spec__0_spec__0_spec__1_spec__4_spec__6_spec__7_spec__8___redArg___closed__19_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_Tactic_Do_getSplitInfo_x3f_spec__0_spec__0_spec__1_spec__4_spec__6_spec__7_spec__8___redArg___closed__19;
static const lean_string_object l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_Tactic_Do_getSplitInfo_x3f_spec__0_spec__0_spec__1_spec__4_spec__6_spec__7_spec__8___redArg___closed__20_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 56, .m_capacity = 56, .m_length = 55, .m_data = "`, which is accessible here through `import all`, but `"};
static const lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_Tactic_Do_getSplitInfo_x3f_spec__0_spec__0_spec__1_spec__4_spec__6_spec__7_spec__8___redArg___closed__20 = (const lean_object*)&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_Tactic_Do_getSplitInfo_x3f_spec__0_spec__0_spec__1_spec__4_spec__6_spec__7_spec__8___redArg___closed__20_value;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_Tactic_Do_getSplitInfo_x3f_spec__0_spec__0_spec__1_spec__4_spec__6_spec__7_spec__8___redArg___closed__21_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_Tactic_Do_getSplitInfo_x3f_spec__0_spec__0_spec__1_spec__4_spec__6_spec__7_spec__8___redArg___closed__21;
static const lean_string_object l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_Tactic_Do_getSplitInfo_x3f_spec__0_spec__0_spec__1_spec__4_spec__6_spec__7_spec__8___redArg___closed__22_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 66, .m_capacity = 66, .m_length = 65, .m_data = "` does not export it, so it cannot be accessed in a public scope."};
static const lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_Tactic_Do_getSplitInfo_x3f_spec__0_spec__0_spec__1_spec__4_spec__6_spec__7_spec__8___redArg___closed__22 = (const lean_object*)&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_Tactic_Do_getSplitInfo_x3f_spec__0_spec__0_spec__1_spec__4_spec__6_spec__7_spec__8___redArg___closed__22_value;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_Tactic_Do_getSplitInfo_x3f_spec__0_spec__0_spec__1_spec__4_spec__6_spec__7_spec__8___redArg___closed__23_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_Tactic_Do_getSplitInfo_x3f_spec__0_spec__0_spec__1_spec__4_spec__6_spec__7_spec__8___redArg___closed__23;
static const lean_string_object l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_Tactic_Do_getSplitInfo_x3f_spec__0_spec__0_spec__1_spec__4_spec__6_spec__7_spec__8___redArg___closed__24_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "` (from `"};
static const lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_Tactic_Do_getSplitInfo_x3f_spec__0_spec__0_spec__1_spec__4_spec__6_spec__7_spec__8___redArg___closed__24 = (const lean_object*)&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_Tactic_Do_getSplitInfo_x3f_spec__0_spec__0_spec__1_spec__4_spec__6_spec__7_spec__8___redArg___closed__24_value;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_Tactic_Do_getSplitInfo_x3f_spec__0_spec__0_spec__1_spec__4_spec__6_spec__7_spec__8___redArg___closed__25_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_Tactic_Do_getSplitInfo_x3f_spec__0_spec__0_spec__1_spec__4_spec__6_spec__7_spec__8___redArg___closed__25;
static const lean_string_object l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_Tactic_Do_getSplitInfo_x3f_spec__0_spec__0_spec__1_spec__4_spec__6_spec__7_spec__8___redArg___closed__26_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 54, .m_capacity = 54, .m_length = 53, .m_data = "`) exists but would need to be public to access here."};
static const lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_Tactic_Do_getSplitInfo_x3f_spec__0_spec__0_spec__1_spec__4_spec__6_spec__7_spec__8___redArg___closed__26 = (const lean_object*)&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_Tactic_Do_getSplitInfo_x3f_spec__0_spec__0_spec__1_spec__4_spec__6_spec__7_spec__8___redArg___closed__26_value;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_Tactic_Do_getSplitInfo_x3f_spec__0_spec__0_spec__1_spec__4_spec__6_spec__7_spec__8___redArg___closed__27_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_Tactic_Do_getSplitInfo_x3f_spec__0_spec__0_spec__1_spec__4_spec__6_spec__7_spec__8___redArg___closed__27;
LEAN_EXPORT struct lean_results_1 l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_Tactic_Do_getSplitInfo_x3f_spec__0_spec__0_spec__1_spec__4_spec__6_spec__7_spec__8___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_Tactic_Do_getSplitInfo_x3f_spec__0_spec__0_spec__1_spec__4_spec__6_spec__7_spec__8___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_Tactic_Do_getSplitInfo_x3f_spec__0_spec__0_spec__1_spec__4_spec__6_spec__7(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_Tactic_Do_getSplitInfo_x3f_spec__0_spec__0_spec__1_spec__4_spec__6_spec__7___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_Tactic_Do_getSplitInfo_x3f_spec__0_spec__0_spec__1_spec__4_spec__6___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_Tactic_Do_getSplitInfo_x3f_spec__0_spec__0_spec__1_spec__4_spec__6___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_Tactic_Do_getSplitInfo_x3f_spec__0_spec__0_spec__1_spec__4___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 19, .m_capacity = 19, .m_length = 18, .m_data = "Unknown constant `"};
static const lean_object* l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_Tactic_Do_getSplitInfo_x3f_spec__0_spec__0_spec__1_spec__4___redArg___closed__0 = (const lean_object*)&l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_Tactic_Do_getSplitInfo_x3f_spec__0_spec__0_spec__1_spec__4___redArg___closed__0_value;
static lean_once_cell_t l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_Tactic_Do_getSplitInfo_x3f_spec__0_spec__0_spec__1_spec__4___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_Tactic_Do_getSplitInfo_x3f_spec__0_spec__0_spec__1_spec__4___redArg___closed__1;
static const lean_string_object l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_Tactic_Do_getSplitInfo_x3f_spec__0_spec__0_spec__1_spec__4___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "`"};
static const lean_object* l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_Tactic_Do_getSplitInfo_x3f_spec__0_spec__0_spec__1_spec__4___redArg___closed__2 = (const lean_object*)&l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_Tactic_Do_getSplitInfo_x3f_spec__0_spec__0_spec__1_spec__4___redArg___closed__2_value;
static lean_once_cell_t l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_Tactic_Do_getSplitInfo_x3f_spec__0_spec__0_spec__1_spec__4___redArg___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_Tactic_Do_getSplitInfo_x3f_spec__0_spec__0_spec__1_spec__4___redArg___closed__3;
LEAN_EXPORT struct lean_results_1 l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_Tactic_Do_getSplitInfo_x3f_spec__0_spec__0_spec__1_spec__4___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_Tactic_Do_getSplitInfo_x3f_spec__0_spec__0_spec__1_spec__4___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_Tactic_Do_getSplitInfo_x3f_spec__0_spec__0_spec__1___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_Tactic_Do_getSplitInfo_x3f_spec__0_spec__0_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_Tactic_Do_getSplitInfo_x3f_spec__0_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_Tactic_Do_getSplitInfo_x3f_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_panic___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_Tactic_Do_getSplitInfo_x3f_spec__0_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_panic___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_Tactic_Do_getSplitInfo_x3f_spec__0_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_Tactic_Do_getSplitInfo_x3f_spec__0_spec__3___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 33, .m_capacity = 33, .m_length = 32, .m_data = "Lean.Meta.Match.MatcherApp.Basic"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_Tactic_Do_getSplitInfo_x3f_spec__0_spec__3___closed__0 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_Tactic_Do_getSplitInfo_x3f_spec__0_spec__3___closed__0_value;
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_Tactic_Do_getSplitInfo_x3f_spec__0_spec__3___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 27, .m_capacity = 27, .m_length = 26, .m_data = "Lean.Meta.matchMatcherApp\?"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_Tactic_Do_getSplitInfo_x3f_spec__0_spec__3___closed__1 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_Tactic_Do_getSplitInfo_x3f_spec__0_spec__3___closed__1_value;
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_Tactic_Do_getSplitInfo_x3f_spec__0_spec__3___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 21, .m_capacity = 21, .m_length = 20, .m_data = "expected constructor"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_Tactic_Do_getSplitInfo_x3f_spec__0_spec__3___closed__2 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_Tactic_Do_getSplitInfo_x3f_spec__0_spec__3___closed__2_value;
static lean_once_cell_t l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_Tactic_Do_getSplitInfo_x3f_spec__0_spec__3___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_Tactic_Do_getSplitInfo_x3f_spec__0_spec__3___closed__3;
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_Tactic_Do_getSplitInfo_x3f_spec__0_spec__3(size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_Tactic_Do_getSplitInfo_x3f_spec__0_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_Tactic_Do_getSplitInfo_x3f_spec__0___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_Tactic_Do_getSplitInfo_x3f_spec__0___closed__0;
static lean_once_cell_t l_Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_Tactic_Do_getSplitInfo_x3f_spec__0___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_Tactic_Do_getSplitInfo_x3f_spec__0___closed__1;
static const lean_ctor_object l_Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_Tactic_Do_getSplitInfo_x3f_spec__0___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l_Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_Tactic_Do_getSplitInfo_x3f_spec__0___closed__2 = (const lean_object*)&l_Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_Tactic_Do_getSplitInfo_x3f_spec__0___closed__2_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_Tactic_Do_getSplitInfo_x3f_spec__0(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_Tactic_Do_getSplitInfo_x3f_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_Do_getSplitInfo_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Do_getSplitInfo_x3f___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_getMatcherInfo_x3f___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_Tactic_Do_getSplitInfo_x3f_spec__0_spec__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_getMatcherInfo_x3f___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_Tactic_Do_getSplitInfo_x3f_spec__0_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_Tactic_Do_getSplitInfo_x3f_spec__0_spec__0_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_Tactic_Do_getSplitInfo_x3f_spec__0_spec__0_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_Tactic_Do_getSplitInfo_x3f_spec__0_spec__0_spec__1_spec__4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_Tactic_Do_getSplitInfo_x3f_spec__0_spec__0_spec__1_spec__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_Tactic_Do_getSplitInfo_x3f_spec__0_spec__0_spec__1_spec__4_spec__6(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_Tactic_Do_getSplitInfo_x3f_spec__0_spec__0_spec__1_spec__4_spec__6___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_Tactic_Do_getSplitInfo_x3f_spec__0_spec__0_spec__1_spec__4_spec__6_spec__7_spec__8(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_Tactic_Do_getSplitInfo_x3f_spec__0_spec__0_spec__1_spec__4_spec__6_spec__7_spec__8___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_Tactic_Do_getSplitInfo_x3f_spec__0_spec__0_spec__1_spec__4_spec__6_spec__8(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_Tactic_Do_getSplitInfo_x3f_spec__0_spec__0_spec__1_spec__4_spec__6_spec__8___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_Tactic_Do_getSplitInfo_x3f_spec__0_spec__0_spec__1_spec__4_spec__6_spec__8_spec__10(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_Tactic_Do_getSplitInfo_x3f_spec__0_spec__0_spec__1_spec__4_spec__6_spec__8_spec__10___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Elab_Tactic_Do_rwIfOrMatcher___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 39, .m_capacity = 39, .m_length = 38, .m_data = "Failed to find proof for if condition "};
static const lean_object* l_Lean_Elab_Tactic_Do_rwIfOrMatcher___closed__0 = (const lean_object*)&l_Lean_Elab_Tactic_Do_rwIfOrMatcher___closed__0_value;
static lean_once_cell_t l_Lean_Elab_Tactic_Do_rwIfOrMatcher___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_Tactic_Do_rwIfOrMatcher___closed__1;
static const lean_string_object l_Lean_Elab_Tactic_Do_rwIfOrMatcher___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 41, .m_capacity = 41, .m_length = 40, .m_data = "Failed to find proof for cond condition "};
static const lean_object* l_Lean_Elab_Tactic_Do_rwIfOrMatcher___closed__2 = (const lean_object*)&l_Lean_Elab_Tactic_Do_rwIfOrMatcher___closed__2_value;
static lean_once_cell_t l_Lean_Elab_Tactic_Do_rwIfOrMatcher___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_Tactic_Do_rwIfOrMatcher___closed__3;
static const lean_ctor_object l_Lean_Elab_Tactic_Do_rwIfOrMatcher___closed__4_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Elab_Tactic_Do_SplitInfo_withAbstract___redArg___closed__10_value),LEAN_SCALAR_PTR_LITERAL(250, 44, 198, 216, 184, 195, 199, 178)}};
static const lean_ctor_object l_Lean_Elab_Tactic_Do_rwIfOrMatcher___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Tactic_Do_rwIfOrMatcher___closed__4_value_aux_0),((lean_object*)&l_Lean_Elab_Tactic_Do_SplitInfo_splitWith___redArg___lam__18___closed__0_value),LEAN_SCALAR_PTR_LITERAL(117, 151, 161, 190, 111, 237, 188, 218)}};
static const lean_object* l_Lean_Elab_Tactic_Do_rwIfOrMatcher___closed__4 = (const lean_object*)&l_Lean_Elab_Tactic_Do_rwIfOrMatcher___closed__4_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_Do_rwIfOrMatcher(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Do_rwIfOrMatcher___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Do_SplitInfo_ctorIdx___impl(lean_object* v_x_1_){
_start:
{
lean_object* v___x_2_; 
v___x_2_ = lean_obj_tag_nat(v_x_1_);
return v___x_2_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Do_SplitInfo_ctorIdx___impl___boxed(lean_object* v_x_3_){
_start:
{
lean_object* v_res_4_; 
v_res_4_ = l_Lean_Elab_Tactic_Do_SplitInfo_ctorIdx___impl(v_x_3_);
lean_dec_ref(v_x_3_);
return v_res_4_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Do_SplitInfo_ctorElim___redArg(lean_object* v_t_5_, lean_object* v_k_6_){
_start:
{
lean_object* v_e_7_; lean_object* v___x_8_; 
v_e_7_ = lean_ctor_get(v_t_5_, 0);
lean_inc_ref(v_e_7_);
lean_dec_ref(v_t_5_);
v___x_8_ = lean_apply_1(v_k_6_, v_e_7_);
return v___x_8_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Do_SplitInfo_ctorElim(lean_object* v_motive_9_, lean_object* v_ctorIdx_10_, lean_object* v_t_11_, lean_object* v_h_12_, lean_object* v_k_13_){
_start:
{
lean_object* v___x_14_; 
v___x_14_ = l_Lean_Elab_Tactic_Do_SplitInfo_ctorElim___redArg(v_t_11_, v_k_13_);
return v___x_14_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Do_SplitInfo_ctorElim___boxed(lean_object* v_motive_15_, lean_object* v_ctorIdx_16_, lean_object* v_t_17_, lean_object* v_h_18_, lean_object* v_k_19_){
_start:
{
lean_object* v_res_20_; 
v_res_20_ = l_Lean_Elab_Tactic_Do_SplitInfo_ctorElim(v_motive_15_, v_ctorIdx_16_, v_t_17_, v_h_18_, v_k_19_);
lean_dec(v_ctorIdx_16_);
return v_res_20_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Do_SplitInfo_ite_elim___redArg(lean_object* v_t_21_, lean_object* v_ite_22_){
_start:
{
lean_object* v___x_23_; 
v___x_23_ = l_Lean_Elab_Tactic_Do_SplitInfo_ctorElim___redArg(v_t_21_, v_ite_22_);
return v___x_23_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Do_SplitInfo_ite_elim(lean_object* v_motive_24_, lean_object* v_t_25_, lean_object* v_h_26_, lean_object* v_ite_27_){
_start:
{
lean_object* v___x_28_; 
v___x_28_ = l_Lean_Elab_Tactic_Do_SplitInfo_ctorElim___redArg(v_t_25_, v_ite_27_);
return v___x_28_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Do_SplitInfo_dite_elim___redArg(lean_object* v_t_29_, lean_object* v_dite_30_){
_start:
{
lean_object* v___x_31_; 
v___x_31_ = l_Lean_Elab_Tactic_Do_SplitInfo_ctorElim___redArg(v_t_29_, v_dite_30_);
return v___x_31_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Do_SplitInfo_dite_elim(lean_object* v_motive_32_, lean_object* v_t_33_, lean_object* v_h_34_, lean_object* v_dite_35_){
_start:
{
lean_object* v___x_36_; 
v___x_36_ = l_Lean_Elab_Tactic_Do_SplitInfo_ctorElim___redArg(v_t_33_, v_dite_35_);
return v___x_36_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Do_SplitInfo_cond_elim___redArg(lean_object* v_t_37_, lean_object* v_cond_38_){
_start:
{
lean_object* v___x_39_; 
v___x_39_ = l_Lean_Elab_Tactic_Do_SplitInfo_ctorElim___redArg(v_t_37_, v_cond_38_);
return v___x_39_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Do_SplitInfo_cond_elim(lean_object* v_motive_40_, lean_object* v_t_41_, lean_object* v_h_42_, lean_object* v_cond_43_){
_start:
{
lean_object* v___x_44_; 
v___x_44_ = l_Lean_Elab_Tactic_Do_SplitInfo_ctorElim___redArg(v_t_41_, v_cond_43_);
return v___x_44_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Do_SplitInfo_matcher_elim___redArg(lean_object* v_t_45_, lean_object* v_matcher_46_){
_start:
{
lean_object* v___x_47_; 
v___x_47_ = l_Lean_Elab_Tactic_Do_SplitInfo_ctorElim___redArg(v_t_45_, v_matcher_46_);
return v___x_47_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Do_SplitInfo_matcher_elim(lean_object* v_motive_48_, lean_object* v_t_49_, lean_object* v_h_50_, lean_object* v_matcher_51_){
_start:
{
lean_object* v___x_52_; 
v___x_52_ = l_Lean_Elab_Tactic_Do_SplitInfo_ctorElim___redArg(v_t_49_, v_matcher_51_);
return v___x_52_;
}
}
static lean_object* _init_l_Lean_Elab_Tactic_Do_instInhabitedSplitInfo_default___closed__2(void){
_start:
{
lean_object* v___x_56_; lean_object* v___x_57_; lean_object* v___x_58_; 
v___x_56_ = lean_box(0);
v___x_57_ = ((lean_object*)(l_Lean_Elab_Tactic_Do_instInhabitedSplitInfo_default___closed__1));
v___x_58_ = l_Lean_Expr_const___override(v___x_57_, v___x_56_);
return v___x_58_;
}
}
static lean_object* _init_l_Lean_Elab_Tactic_Do_instInhabitedSplitInfo_default___closed__3(void){
_start:
{
lean_object* v___x_59_; lean_object* v___x_60_; 
v___x_59_ = lean_obj_once(&l_Lean_Elab_Tactic_Do_instInhabitedSplitInfo_default___closed__2, &l_Lean_Elab_Tactic_Do_instInhabitedSplitInfo_default___closed__2_once, _init_l_Lean_Elab_Tactic_Do_instInhabitedSplitInfo_default___closed__2);
v___x_60_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_60_, 0, v___x_59_);
return v___x_60_;
}
}
static lean_object* _init_l_Lean_Elab_Tactic_Do_instInhabitedSplitInfo_default(void){
_start:
{
lean_object* v___x_61_; 
v___x_61_ = lean_obj_once(&l_Lean_Elab_Tactic_Do_instInhabitedSplitInfo_default___closed__3, &l_Lean_Elab_Tactic_Do_instInhabitedSplitInfo_default___closed__3_once, _init_l_Lean_Elab_Tactic_Do_instInhabitedSplitInfo_default___closed__3);
return v___x_61_;
}
}
static lean_object* _init_l_Lean_Elab_Tactic_Do_instInhabitedSplitInfo(void){
_start:
{
lean_object* v___x_62_; 
v___x_62_ = l_Lean_Elab_Tactic_Do_instInhabitedSplitInfo_default;
return v___x_62_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Nat_Basic_0__Nat_iterateTR_loop___at___00Lean_Elab_Tactic_Do_SplitInfo_resTy_spec__0(lean_object* v_x_63_, lean_object* v_x_64_){
_start:
{
lean_object* v_zero_65_; uint8_t v_isZero_66_; 
v_zero_65_ = lean_unsigned_to_nat(0u);
v_isZero_66_ = lean_nat_dec_eq(v_x_63_, v_zero_65_);
if (v_isZero_66_ == 1)
{
lean_dec(v_x_63_);
return v_x_64_;
}
else
{
lean_object* v_one_67_; lean_object* v_n_68_; 
v_one_67_ = lean_unsigned_to_nat(1u);
v_n_68_ = lean_nat_sub(v_x_63_, v_one_67_);
lean_dec(v_x_63_);
if (lean_obj_tag(v_x_64_) == 1)
{
lean_object* v_val_69_; lean_object* v___x_71_; uint8_t v_isShared_72_; uint8_t v_isSharedCheck_80_; 
v_val_69_ = lean_ctor_get(v_x_64_, 0);
v_isSharedCheck_80_ = !lean_is_exclusive(v_x_64_);
if (v_isSharedCheck_80_ == 0)
{
v___x_71_ = v_x_64_;
v_isShared_72_ = v_isSharedCheck_80_;
goto v_resetjp_70_;
}
else
{
lean_inc(v_val_69_);
lean_dec(v_x_64_);
v___x_71_ = lean_box(0);
v_isShared_72_ = v_isSharedCheck_80_;
goto v_resetjp_70_;
}
v_resetjp_70_:
{
if (lean_obj_tag(v_val_69_) == 6)
{
lean_object* v_body_73_; lean_object* v___x_75_; 
v_body_73_ = lean_ctor_get(v_val_69_, 2);
lean_inc_ref(v_body_73_);
lean_dec_ref_known(v_val_69_, 3);
if (v_isShared_72_ == 0)
{
lean_ctor_set(v___x_71_, 0, v_body_73_);
v___x_75_ = v___x_71_;
goto v_reusejp_74_;
}
else
{
lean_object* v_reuseFailAlloc_77_; 
v_reuseFailAlloc_77_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_77_, 0, v_body_73_);
v___x_75_ = v_reuseFailAlloc_77_;
goto v_reusejp_74_;
}
v_reusejp_74_:
{
v_x_63_ = v_n_68_;
v_x_64_ = v___x_75_;
goto _start;
}
}
else
{
lean_object* v___x_78_; 
lean_del_object(v___x_71_);
lean_dec(v_val_69_);
v___x_78_ = lean_box(0);
v_x_63_ = v_n_68_;
v_x_64_ = v___x_78_;
goto _start;
}
}
}
else
{
lean_object* v___x_81_; 
lean_dec(v_x_64_);
v___x_81_ = lean_box(0);
v_x_63_ = v_n_68_;
v_x_64_ = v___x_81_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Do_SplitInfo_resTy(lean_object* v_info_83_){
_start:
{
lean_object* v_e_85_; 
if (lean_ptr_tag(v_info_83_) == 3)
{
lean_object* v_matcherApp_91_; lean_object* v___x_93_; uint8_t v_isShared_94_; uint8_t v_isSharedCheck_108_; 
v_matcherApp_91_ = lean_ctor_get(v_info_83_, 0);
v_isSharedCheck_108_ = !lean_is_exclusive(v_info_83_);
if (v_isSharedCheck_108_ == 0)
{
v___x_93_ = v_info_83_;
v_isShared_94_ = v_isSharedCheck_108_;
goto v_resetjp_92_;
}
else
{
lean_inc(v_matcherApp_91_);
lean_dec(v_info_83_);
v___x_93_ = lean_box(0);
v_isShared_94_ = v_isSharedCheck_108_;
goto v_resetjp_92_;
}
v_resetjp_92_:
{
lean_object* v_toMatcherInfo_95_; lean_object* v_motive_96_; lean_object* v_discrInfos_97_; lean_object* v___x_98_; lean_object* v___x_100_; 
v_toMatcherInfo_95_ = lean_ctor_get(v_matcherApp_91_, 0);
lean_inc_ref(v_toMatcherInfo_95_);
v_motive_96_ = lean_ctor_get(v_matcherApp_91_, 4);
lean_inc_ref_n(v_motive_96_, 2);
lean_dec_ref(v_matcherApp_91_);
v_discrInfos_97_ = lean_ctor_get(v_toMatcherInfo_95_, 4);
lean_inc_ref(v_discrInfos_97_);
lean_dec_ref(v_toMatcherInfo_95_);
v___x_98_ = lean_array_get_size(v_discrInfos_97_);
lean_dec_ref(v_discrInfos_97_);
if (v_isShared_94_ == 0)
{
lean_ctor_set_tag(v___x_93_, 1);
lean_ctor_set(v___x_93_, 0, v_motive_96_);
v___x_100_ = v___x_93_;
goto v_reusejp_99_;
}
else
{
lean_object* v_reuseFailAlloc_107_; 
v_reuseFailAlloc_107_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_107_, 0, v_motive_96_);
v___x_100_ = v_reuseFailAlloc_107_;
goto v_reusejp_99_;
}
v_reusejp_99_:
{
lean_object* v___x_101_; 
v___x_101_ = l___private_Init_Data_Nat_Basic_0__Nat_iterateTR_loop___at___00Lean_Elab_Tactic_Do_SplitInfo_resTy_spec__0(v___x_98_, v___x_100_);
if (!lean_is_scalar(v___x_101_))
{
lean_object* v_val_102_; lean_object* v___x_103_; lean_object* v___x_104_; uint8_t v___x_105_; 
v_val_102_ = lean_ctor_get(v___x_101_, 0);
v___x_103_ = l_Lean_Expr_looseBVarRange(v_val_102_);
v___x_104_ = l_Lean_Expr_looseBVarRange(v_motive_96_);
lean_dec_ref(v_motive_96_);
v___x_105_ = lean_nat_dec_eq(v___x_103_, v___x_104_);
lean_dec(v___x_104_);
lean_dec(v___x_103_);
if (v___x_105_ == 0)
{
lean_object* v___x_106_; 
lean_dec_ref_known(v___x_101_, 1);
v___x_106_ = lean_box(0);
return v___x_106_;
}
else
{
return v___x_101_;
}
}
else
{
lean_dec_ref(v_motive_96_);
return v___x_101_;
}
}
}
}
else
{
lean_object* v_e_109_; 
v_e_109_ = lean_ctor_get(v_info_83_, 0);
lean_inc_ref(v_e_109_);
lean_dec_ref(v_info_83_);
v_e_85_ = v_e_109_;
goto v___jp_84_;
}
v___jp_84_:
{
lean_object* v___x_86_; lean_object* v___x_87_; lean_object* v___x_88_; lean_object* v___x_89_; lean_object* v___x_90_; 
v___x_86_ = l_Lean_Expr_getAppNumArgs(v_e_85_);
v___x_87_ = lean_unsigned_to_nat(1u);
v___x_88_ = lean_nat_sub(v___x_86_, v___x_87_);
lean_dec(v___x_86_);
v___x_89_ = l_Lean_Expr_getRevArg_x21(v_e_85_, v___x_88_);
lean_dec_ref(v_e_85_);
v___x_90_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_90_, 0, v___x_89_);
return v___x_90_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_Elab_Tactic_Do_SplitInfo_altInfos_spec__0___redArg(lean_object* v_matcherApp_110_, size_t v_sz_111_, size_t v_i_112_, lean_object* v_bs_113_){
_start:
{
uint8_t v___x_114_; 
v___x_114_ = lean_usize_dec_lt(v_i_112_, v_sz_111_);
if (v___x_114_ == 0)
{
return v_bs_113_;
}
else
{
lean_object* v_v_115_; lean_object* v_alts_116_; lean_object* v___x_117_; lean_object* v_bs_x27_118_; lean_object* v___x_119_; lean_object* v___x_120_; lean_object* v___x_121_; lean_object* v___x_122_; size_t v___x_123_; size_t v___x_124_; lean_object* v___x_125_; 
v_v_115_ = lean_array_uget(v_bs_113_, v_i_112_);
v_alts_116_ = lean_ctor_get(v_matcherApp_110_, 6);
v___x_117_ = lean_unsigned_to_nat(0u);
v_bs_x27_118_ = lean_array_uset(v_bs_113_, v_i_112_, v___x_117_);
v___x_119_ = l_Lean_instInhabitedExpr;
v___x_120_ = lean_usize_to_nat(v_i_112_);
v___x_121_ = lean_array_get_borrowed(v___x_119_, v_alts_116_, v___x_120_);
lean_dec(v___x_120_);
lean_inc(v___x_121_);
v___x_122_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_122_, 0, v_v_115_);
lean_ctor_set(v___x_122_, 1, v___x_121_);
v___x_123_ = ((size_t)1ULL);
v___x_124_ = lean_usize_add(v_i_112_, v___x_123_);
v___x_125_ = lean_array_uset(v_bs_x27_118_, v_i_112_, v___x_122_);
v_i_112_ = v___x_124_;
v_bs_113_ = v___x_125_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_Elab_Tactic_Do_SplitInfo_altInfos_spec__0___redArg___boxed(lean_object* v_matcherApp_127_, lean_object* v_sz_128_, lean_object* v_i_129_, lean_object* v_bs_130_){
_start:
{
size_t v_sz_boxed_131_; size_t v_i_boxed_132_; lean_object* v_res_133_; 
v_sz_boxed_131_ = lean_unbox_usize(v_sz_128_);
lean_dec(v_sz_128_);
v_i_boxed_132_ = lean_unbox_usize(v_i_129_);
lean_dec(v_i_129_);
v_res_133_ = l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_Elab_Tactic_Do_SplitInfo_altInfos_spec__0___redArg(v_matcherApp_127_, v_sz_boxed_131_, v_i_boxed_132_, v_bs_130_);
lean_dec_ref(v_matcherApp_127_);
return v_res_133_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Do_SplitInfo_altInfos(lean_object* v_info_134_){
_start:
{
switch(lean_ptr_tag(v_info_134_))
{
case 0:
{
lean_object* v_e_135_; lean_object* v___x_136_; lean_object* v___x_137_; lean_object* v___x_138_; lean_object* v___x_139_; lean_object* v___x_140_; lean_object* v___x_141_; lean_object* v___x_142_; lean_object* v___x_143_; lean_object* v___x_144_; lean_object* v___x_145_; lean_object* v___x_146_; lean_object* v___x_147_; lean_object* v___x_148_; lean_object* v___x_149_; lean_object* v___x_150_; lean_object* v___x_151_; lean_object* v___x_152_; 
v_e_135_ = lean_ctor_get(v_info_134_, 0);
lean_inc_ref(v_e_135_);
lean_dec_ref_known(v_info_134_, 1);
v___x_136_ = lean_unsigned_to_nat(0u);
v___x_137_ = lean_unsigned_to_nat(3u);
v___x_138_ = l_Lean_Expr_getAppNumArgs(v_e_135_);
v___x_139_ = lean_nat_sub(v___x_138_, v___x_137_);
v___x_140_ = lean_unsigned_to_nat(1u);
v___x_141_ = lean_nat_sub(v___x_139_, v___x_140_);
lean_dec(v___x_139_);
v___x_142_ = l_Lean_Expr_getRevArg_x21(v_e_135_, v___x_141_);
v___x_143_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_143_, 0, v___x_136_);
lean_ctor_set(v___x_143_, 1, v___x_142_);
v___x_144_ = lean_unsigned_to_nat(4u);
v___x_145_ = lean_nat_sub(v___x_138_, v___x_144_);
lean_dec(v___x_138_);
v___x_146_ = lean_nat_sub(v___x_145_, v___x_140_);
lean_dec(v___x_145_);
v___x_147_ = l_Lean_Expr_getRevArg_x21(v_e_135_, v___x_146_);
lean_dec_ref(v_e_135_);
v___x_148_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_148_, 0, v___x_136_);
lean_ctor_set(v___x_148_, 1, v___x_147_);
v___x_149_ = lean_unsigned_to_nat(2u);
v___x_150_ = lean_mk_empty_array_with_capacity(v___x_149_);
v___x_151_ = lean_array_push(v___x_150_, v___x_143_);
v___x_152_ = lean_array_push(v___x_151_, v___x_148_);
return v___x_152_;
}
case 1:
{
lean_object* v_e_153_; lean_object* v___x_154_; lean_object* v___x_155_; lean_object* v___x_156_; lean_object* v___x_157_; lean_object* v___x_158_; lean_object* v___x_159_; lean_object* v___x_160_; lean_object* v___x_161_; lean_object* v___x_162_; lean_object* v___x_163_; lean_object* v___x_164_; lean_object* v___x_165_; lean_object* v___x_166_; lean_object* v___x_167_; lean_object* v___x_168_; lean_object* v___x_169_; 
v_e_153_ = lean_ctor_get(v_info_134_, 0);
lean_inc_ref(v_e_153_);
lean_dec_ref_known(v_info_134_, 1);
v___x_154_ = lean_unsigned_to_nat(1u);
v___x_155_ = lean_unsigned_to_nat(3u);
v___x_156_ = l_Lean_Expr_getAppNumArgs(v_e_153_);
v___x_157_ = lean_nat_sub(v___x_156_, v___x_155_);
v___x_158_ = lean_nat_sub(v___x_157_, v___x_154_);
lean_dec(v___x_157_);
v___x_159_ = l_Lean_Expr_getRevArg_x21(v_e_153_, v___x_158_);
v___x_160_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_160_, 0, v___x_154_);
lean_ctor_set(v___x_160_, 1, v___x_159_);
v___x_161_ = lean_unsigned_to_nat(4u);
v___x_162_ = lean_nat_sub(v___x_156_, v___x_161_);
lean_dec(v___x_156_);
v___x_163_ = lean_nat_sub(v___x_162_, v___x_154_);
lean_dec(v___x_162_);
v___x_164_ = l_Lean_Expr_getRevArg_x21(v_e_153_, v___x_163_);
lean_dec_ref(v_e_153_);
v___x_165_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_165_, 0, v___x_154_);
lean_ctor_set(v___x_165_, 1, v___x_164_);
v___x_166_ = lean_unsigned_to_nat(2u);
v___x_167_ = lean_mk_empty_array_with_capacity(v___x_166_);
v___x_168_ = lean_array_push(v___x_167_, v___x_160_);
v___x_169_ = lean_array_push(v___x_168_, v___x_165_);
return v___x_169_;
}
case 2:
{
lean_object* v_e_170_; lean_object* v___x_171_; lean_object* v___x_172_; lean_object* v___x_173_; lean_object* v___x_174_; lean_object* v___x_175_; lean_object* v___x_176_; lean_object* v___x_177_; lean_object* v___x_178_; lean_object* v___x_179_; lean_object* v___x_180_; lean_object* v___x_181_; lean_object* v___x_182_; lean_object* v___x_183_; lean_object* v___x_184_; lean_object* v___x_185_; lean_object* v___x_186_; 
v_e_170_ = lean_ctor_get(v_info_134_, 0);
lean_inc_ref(v_e_170_);
lean_dec_ref_known(v_info_134_, 1);
v___x_171_ = lean_unsigned_to_nat(0u);
v___x_172_ = lean_unsigned_to_nat(2u);
v___x_173_ = l_Lean_Expr_getAppNumArgs(v_e_170_);
v___x_174_ = lean_nat_sub(v___x_173_, v___x_172_);
v___x_175_ = lean_unsigned_to_nat(1u);
v___x_176_ = lean_nat_sub(v___x_174_, v___x_175_);
lean_dec(v___x_174_);
v___x_177_ = l_Lean_Expr_getRevArg_x21(v_e_170_, v___x_176_);
v___x_178_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_178_, 0, v___x_171_);
lean_ctor_set(v___x_178_, 1, v___x_177_);
v___x_179_ = lean_unsigned_to_nat(3u);
v___x_180_ = lean_nat_sub(v___x_173_, v___x_179_);
lean_dec(v___x_173_);
v___x_181_ = lean_nat_sub(v___x_180_, v___x_175_);
lean_dec(v___x_180_);
v___x_182_ = l_Lean_Expr_getRevArg_x21(v_e_170_, v___x_181_);
lean_dec_ref(v_e_170_);
v___x_183_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_183_, 0, v___x_171_);
lean_ctor_set(v___x_183_, 1, v___x_182_);
v___x_184_ = lean_mk_empty_array_with_capacity(v___x_172_);
v___x_185_ = lean_array_push(v___x_184_, v___x_178_);
v___x_186_ = lean_array_push(v___x_185_, v___x_183_);
return v___x_186_;
}
case 3:
{
lean_object* v_matcherApp_187_; lean_object* v___x_188_; size_t v_sz_189_; size_t v___x_190_; lean_object* v___x_191_; 
v_matcherApp_187_ = lean_ctor_get(v_info_134_, 0);
lean_inc_ref_n(v_matcherApp_187_, 2);
lean_dec_ref_known(v_info_134_, 1);
v___x_188_ = l_Lean_Meta_MatcherApp_altNumParams(v_matcherApp_187_);
v_sz_189_ = lean_array_size(v___x_188_);
v___x_190_ = ((size_t)0ULL);
v___x_191_ = l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_Elab_Tactic_Do_SplitInfo_altInfos_spec__0___redArg(v_matcherApp_187_, v_sz_189_, v___x_190_, v___x_188_);
lean_dec_ref(v_matcherApp_187_);
return v___x_191_;
}
default: LEAN_UNREACHABLE();
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_Elab_Tactic_Do_SplitInfo_altInfos_spec__0(lean_object* v_matcherApp_192_, lean_object* v_as_193_, size_t v_sz_194_, size_t v_i_195_, lean_object* v_bs_196_){
_start:
{
lean_object* v___x_197_; 
v___x_197_ = l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_Elab_Tactic_Do_SplitInfo_altInfos_spec__0___redArg(v_matcherApp_192_, v_sz_194_, v_i_195_, v_bs_196_);
return v___x_197_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_Elab_Tactic_Do_SplitInfo_altInfos_spec__0___boxed(lean_object* v_matcherApp_198_, lean_object* v_as_199_, lean_object* v_sz_200_, lean_object* v_i_201_, lean_object* v_bs_202_){
_start:
{
size_t v_sz_boxed_203_; size_t v_i_boxed_204_; lean_object* v_res_205_; 
v_sz_boxed_203_ = lean_unbox_usize(v_sz_200_);
lean_dec(v_sz_200_);
v_i_boxed_204_ = lean_unbox_usize(v_i_201_);
lean_dec(v_i_201_);
v_res_205_ = l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_Elab_Tactic_Do_SplitInfo_altInfos_spec__0(v_matcherApp_198_, v_as_199_, v_sz_boxed_203_, v_i_boxed_204_, v_bs_202_);
lean_dec_ref(v_as_199_);
lean_dec_ref(v_matcherApp_198_);
return v_res_205_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Do_SplitInfo_splitterName(lean_object* v_x_215_){
_start:
{
switch(lean_ptr_tag(v_x_215_))
{
case 0:
{
lean_object* v___x_216_; 
v___x_216_ = ((lean_object*)(l_Lean_Elab_Tactic_Do_SplitInfo_splitterName___closed__1));
return v___x_216_;
}
case 1:
{
lean_object* v___x_217_; 
v___x_217_ = ((lean_object*)(l_Lean_Elab_Tactic_Do_SplitInfo_splitterName___closed__3));
return v___x_217_;
}
case 2:
{
lean_object* v___x_218_; 
v___x_218_ = ((lean_object*)(l_Lean_Elab_Tactic_Do_SplitInfo_splitterName___closed__5));
return v___x_218_;
}
case 3:
{
lean_object* v_matcherApp_219_; lean_object* v_matcherName_220_; 
v_matcherApp_219_ = lean_ctor_get(v_x_215_, 0);
v_matcherName_220_ = lean_ctor_get(v_matcherApp_219_, 1);
lean_inc(v_matcherName_220_);
return v_matcherName_220_;
}
default: LEAN_UNREACHABLE();
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Do_SplitInfo_splitterName___boxed(lean_object* v_x_221_){
_start:
{
lean_object* v_res_222_; 
v_res_222_ = l_Lean_Elab_Tactic_Do_SplitInfo_splitterName(v_x_221_);
lean_dec_ref(v_x_221_);
return v_res_222_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Do_SplitInfo_extraArgs(lean_object* v_x_225_){
_start:
{
lean_object* v___y_227_; lean_object* v___y_228_; lean_object* v_e_233_; 
switch(lean_ptr_tag(v_x_225_))
{
case 2:
{
lean_object* v_e_238_; lean_object* v___y_240_; uint8_t v___x_244_; 
v_e_238_ = lean_ctor_get(v_x_225_, 0);
v___x_244_ = l_Lean_Expr_isApp(v_e_238_);
if (v___x_244_ == 0)
{
lean_object* v___x_245_; 
v___x_245_ = ((lean_object*)(l_Lean_Elab_Tactic_Do_SplitInfo_extraArgs___closed__0));
v___y_240_ = v___x_245_;
goto v___jp_239_;
}
else
{
lean_object* v___x_246_; lean_object* v___x_247_; 
v___x_246_ = l_Lean_Expr_getAppNumArgs(v_e_238_);
v___x_247_ = l___private_Lean_Expr_0__Lean_Expr_getAppArgsAux(v___x_246_, v_e_238_);
lean_dec(v___x_246_);
v___y_240_ = v___x_247_;
goto v___jp_239_;
}
v___jp_239_:
{
lean_object* v___x_241_; lean_object* v___x_242_; lean_object* v___x_243_; 
v___x_241_ = lean_unsigned_to_nat(4u);
v___x_242_ = l_Lean_Expr_getAppNumArgs(v_e_238_);
v___x_243_ = l_Array_extract___redArg(v___y_240_, v___x_241_, v___x_242_);
lean_dec_ref(v___y_240_);
return v___x_243_;
}
}
case 3:
{
lean_object* v_matcherApp_248_; lean_object* v_remaining_249_; 
v_matcherApp_248_ = lean_ctor_get(v_x_225_, 0);
v_remaining_249_ = lean_ctor_get(v_matcherApp_248_, 7);
lean_inc_ref(v_remaining_249_);
return v_remaining_249_;
}
default: 
{
lean_object* v_e_250_; 
v_e_250_ = lean_ctor_get(v_x_225_, 0);
v_e_233_ = v_e_250_;
goto v___jp_232_;
}
}
v___jp_226_:
{
lean_object* v___x_229_; lean_object* v___x_230_; lean_object* v___x_231_; 
v___x_229_ = lean_unsigned_to_nat(5u);
v___x_230_ = l_Lean_Expr_getAppNumArgs(v___y_227_);
v___x_231_ = l_Array_extract___redArg(v___y_228_, v___x_229_, v___x_230_);
lean_dec_ref(v___y_228_);
return v___x_231_;
}
v___jp_232_:
{
uint8_t v___x_234_; 
v___x_234_ = l_Lean_Expr_isApp(v_e_233_);
if (v___x_234_ == 0)
{
lean_object* v___x_235_; 
v___x_235_ = ((lean_object*)(l_Lean_Elab_Tactic_Do_SplitInfo_extraArgs___closed__0));
v___y_227_ = v_e_233_;
v___y_228_ = v___x_235_;
goto v___jp_226_;
}
else
{
lean_object* v___x_236_; lean_object* v___x_237_; 
v___x_236_ = l_Lean_Expr_getAppNumArgs(v_e_233_);
v___x_237_ = l___private_Lean_Expr_0__Lean_Expr_getAppArgsAux(v___x_236_, v_e_233_);
lean_dec(v___x_236_);
v___y_227_ = v_e_233_;
v___y_228_ = v___x_237_;
goto v___jp_226_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Do_SplitInfo_extraArgs___boxed(lean_object* v_x_251_){
_start:
{
lean_object* v_res_252_; 
v_res_252_ = l_Lean_Elab_Tactic_Do_SplitInfo_extraArgs(v_x_251_);
lean_dec_ref(v_x_251_);
return v_res_252_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Do_SplitInfo_discriminants(lean_object* v_x_253_){
_start:
{
lean_object* v_e_255_; 
if (lean_ptr_tag(v_x_253_) == 3)
{
lean_object* v_matcherApp_263_; lean_object* v_discrs_264_; 
v_matcherApp_263_ = lean_ctor_get(v_x_253_, 0);
v_discrs_264_ = lean_ctor_get(v_matcherApp_263_, 5);
lean_inc_ref(v_discrs_264_);
return v_discrs_264_;
}
else
{
lean_object* v_e_265_; 
v_e_265_ = lean_ctor_get(v_x_253_, 0);
v_e_255_ = v_e_265_;
goto v___jp_254_;
}
v___jp_254_:
{
lean_object* v___x_256_; lean_object* v___x_257_; lean_object* v___x_258_; lean_object* v___x_259_; lean_object* v___x_260_; lean_object* v___x_261_; lean_object* v___x_262_; 
v___x_256_ = lean_unsigned_to_nat(1u);
v___x_257_ = l_Lean_Expr_getAppNumArgs(v_e_255_);
v___x_258_ = lean_nat_sub(v___x_257_, v___x_256_);
lean_dec(v___x_257_);
v___x_259_ = lean_nat_sub(v___x_258_, v___x_256_);
lean_dec(v___x_258_);
v___x_260_ = l_Lean_Expr_getRevArg_x21(v_e_255_, v___x_259_);
v___x_261_ = lean_mk_empty_array_with_capacity(v___x_256_);
v___x_262_ = lean_array_push(v___x_261_, v___x_260_);
return v___x_262_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Do_SplitInfo_discriminants___boxed(lean_object* v_x_266_){
_start:
{
lean_object* v_res_267_; 
v_res_267_ = l_Lean_Elab_Tactic_Do_SplitInfo_discriminants(v_x_266_);
lean_dec_ref(v_x_266_);
return v_res_267_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Do_SplitInfo_expr(lean_object* v_x_268_){
_start:
{
if (lean_ptr_tag(v_x_268_) == 3)
{
lean_object* v_matcherApp_269_; lean_object* v___x_270_; 
v_matcherApp_269_ = lean_ctor_get(v_x_268_, 0);
lean_inc_ref(v_matcherApp_269_);
lean_dec_ref_known(v_x_268_, 1);
v___x_270_ = l_Lean_Meta_MatcherApp_toExpr(v_matcherApp_269_);
return v___x_270_;
}
else
{
lean_object* v_e_271_; 
v_e_271_ = lean_ctor_get(v_x_268_, 0);
lean_inc_ref(v_e_271_);
lean_dec_ref(v_x_268_);
return v_e_271_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Do_SplitInfo_withAbstract___redArg___lam__0(lean_object* v___x_272_, lean_object* v_resTy_273_, lean_object* v_c_274_, lean_object* v_dec_275_, lean_object* v_t_276_, lean_object* v_e_277_, lean_object* v_k_278_, lean_object* v_u_279_){
_start:
{
lean_object* v___x_280_; lean_object* v___x_281_; lean_object* v___x_282_; lean_object* v___x_283_; lean_object* v___x_284_; lean_object* v___x_285_; lean_object* v___x_286_; lean_object* v___x_287_; lean_object* v___x_288_; lean_object* v___x_289_; lean_object* v___x_290_; lean_object* v___x_291_; 
v___x_280_ = ((lean_object*)(l_Lean_Elab_Tactic_Do_SplitInfo_splitterName___closed__1));
v___x_281_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_281_, 0, v_u_279_);
lean_ctor_set(v___x_281_, 1, v___x_272_);
v___x_282_ = l_Lean_mkConst(v___x_280_, v___x_281_);
lean_inc_ref(v_e_277_);
lean_inc_ref(v_t_276_);
lean_inc_ref(v_dec_275_);
lean_inc_ref(v_c_274_);
v___x_283_ = l_Lean_mkApp5(v___x_282_, v_resTy_273_, v_c_274_, v_dec_275_, v_t_276_, v_e_277_);
v___x_284_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_284_, 0, v___x_283_);
v___x_285_ = lean_unsigned_to_nat(4u);
v___x_286_ = lean_mk_empty_array_with_capacity(v___x_285_);
v___x_287_ = lean_array_push(v___x_286_, v_c_274_);
v___x_288_ = lean_array_push(v___x_287_, v_dec_275_);
v___x_289_ = lean_array_push(v___x_288_, v_t_276_);
v___x_290_ = lean_array_push(v___x_289_, v_e_277_);
v___x_291_ = lean_apply_2(v_k_278_, v___x_284_, v___x_290_);
return v___x_291_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Do_SplitInfo_withAbstract___redArg___lam__1(lean_object* v___x_292_, lean_object* v_resTy_293_, lean_object* v_c_294_, lean_object* v_dec_295_, lean_object* v_t_296_, lean_object* v_k_297_, lean_object* v_inst_298_, lean_object* v_toBind_299_, lean_object* v_e_300_){
_start:
{
lean_object* v___f_301_; lean_object* v___x_302_; lean_object* v___x_303_; lean_object* v___x_304_; 
lean_inc_ref(v_resTy_293_);
v___f_301_ = lean_alloc_closure((void*)(l_Lean_Elab_Tactic_Do_SplitInfo_withAbstract___redArg___lam__0), 8, 7);
lean_closure_set(v___f_301_, 0, v___x_292_);
lean_closure_set(v___f_301_, 1, v_resTy_293_);
lean_closure_set(v___f_301_, 2, v_c_294_);
lean_closure_set(v___f_301_, 3, v_dec_295_);
lean_closure_set(v___f_301_, 4, v_t_296_);
lean_closure_set(v___f_301_, 5, v_e_300_);
lean_closure_set(v___f_301_, 6, v_k_297_);
v___x_302_ = lean_alloc_closure((void*)(l_Lean_Meta_getLevel___boxed), 6, 1);
lean_closure_set(v___x_302_, 0, v_resTy_293_);
v___x_303_ = lean_apply_2(v_inst_298_, lean_box(0), v___x_302_);
v___x_304_ = lean_apply_4(v_toBind_299_, lean_box(0), lean_box(0), v___x_303_, v___f_301_);
return v___x_304_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Do_SplitInfo_withAbstract___redArg___lam__2(lean_object* v___x_308_, lean_object* v_resTy_309_, lean_object* v_c_310_, lean_object* v_dec_311_, lean_object* v_k_312_, lean_object* v_inst_313_, lean_object* v_toBind_314_, lean_object* v_inst_315_, lean_object* v_inst_316_, lean_object* v_t_317_){
_start:
{
lean_object* v___f_318_; lean_object* v___x_319_; lean_object* v___x_320_; 
lean_inc_ref(v_resTy_309_);
v___f_318_ = lean_alloc_closure((void*)(l_Lean_Elab_Tactic_Do_SplitInfo_withAbstract___redArg___lam__1), 9, 8);
lean_closure_set(v___f_318_, 0, v___x_308_);
lean_closure_set(v___f_318_, 1, v_resTy_309_);
lean_closure_set(v___f_318_, 2, v_c_310_);
lean_closure_set(v___f_318_, 3, v_dec_311_);
lean_closure_set(v___f_318_, 4, v_t_317_);
lean_closure_set(v___f_318_, 5, v_k_312_);
lean_closure_set(v___f_318_, 6, v_inst_313_);
lean_closure_set(v___f_318_, 7, v_toBind_314_);
v___x_319_ = ((lean_object*)(l_Lean_Elab_Tactic_Do_SplitInfo_withAbstract___redArg___lam__2___closed__1));
v___x_320_ = l_Lean_Meta_withLocalDeclD___redArg(v_inst_315_, v_inst_316_, v___x_319_, v_resTy_309_, v___f_318_);
return v___x_320_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Do_SplitInfo_withAbstract___redArg___lam__3(lean_object* v___x_324_, lean_object* v_resTy_325_, lean_object* v_c_326_, lean_object* v_k_327_, lean_object* v_inst_328_, lean_object* v_toBind_329_, lean_object* v_inst_330_, lean_object* v_inst_331_, lean_object* v_dec_332_){
_start:
{
lean_object* v___f_333_; lean_object* v___x_334_; lean_object* v___x_335_; 
lean_inc_ref(v_inst_331_);
lean_inc_ref(v_inst_330_);
lean_inc_ref(v_resTy_325_);
v___f_333_ = lean_alloc_closure((void*)(l_Lean_Elab_Tactic_Do_SplitInfo_withAbstract___redArg___lam__2), 10, 9);
lean_closure_set(v___f_333_, 0, v___x_324_);
lean_closure_set(v___f_333_, 1, v_resTy_325_);
lean_closure_set(v___f_333_, 2, v_c_326_);
lean_closure_set(v___f_333_, 3, v_dec_332_);
lean_closure_set(v___f_333_, 4, v_k_327_);
lean_closure_set(v___f_333_, 5, v_inst_328_);
lean_closure_set(v___f_333_, 6, v_toBind_329_);
lean_closure_set(v___f_333_, 7, v_inst_330_);
lean_closure_set(v___f_333_, 8, v_inst_331_);
v___x_334_ = ((lean_object*)(l_Lean_Elab_Tactic_Do_SplitInfo_withAbstract___redArg___lam__3___closed__1));
v___x_335_ = l_Lean_Meta_withLocalDeclD___redArg(v_inst_330_, v_inst_331_, v___x_334_, v_resTy_325_, v___f_333_);
return v___x_335_;
}
}
static lean_object* _init_l_Lean_Elab_Tactic_Do_SplitInfo_withAbstract___redArg___lam__4___closed__4(void){
_start:
{
lean_object* v___x_342_; lean_object* v___x_343_; lean_object* v___x_344_; 
v___x_342_ = lean_box(0);
v___x_343_ = ((lean_object*)(l_Lean_Elab_Tactic_Do_SplitInfo_withAbstract___redArg___lam__4___closed__3));
v___x_344_ = l_Lean_mkConst(v___x_343_, v___x_342_);
return v___x_344_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Do_SplitInfo_withAbstract___redArg___lam__4(lean_object* v_resTy_345_, lean_object* v_k_346_, lean_object* v_inst_347_, lean_object* v_toBind_348_, lean_object* v_inst_349_, lean_object* v_inst_350_, lean_object* v_c_351_){
_start:
{
lean_object* v___x_352_; lean_object* v___x_353_; lean_object* v___f_354_; lean_object* v___x_355_; lean_object* v___x_356_; lean_object* v___x_357_; 
v___x_352_ = ((lean_object*)(l_Lean_Elab_Tactic_Do_SplitInfo_withAbstract___redArg___lam__4___closed__1));
v___x_353_ = lean_box(0);
lean_inc_ref(v_inst_350_);
lean_inc_ref(v_inst_349_);
lean_inc_ref(v_c_351_);
v___f_354_ = lean_alloc_closure((void*)(l_Lean_Elab_Tactic_Do_SplitInfo_withAbstract___redArg___lam__3), 9, 8);
lean_closure_set(v___f_354_, 0, v___x_353_);
lean_closure_set(v___f_354_, 1, v_resTy_345_);
lean_closure_set(v___f_354_, 2, v_c_351_);
lean_closure_set(v___f_354_, 3, v_k_346_);
lean_closure_set(v___f_354_, 4, v_inst_347_);
lean_closure_set(v___f_354_, 5, v_toBind_348_);
lean_closure_set(v___f_354_, 6, v_inst_349_);
lean_closure_set(v___f_354_, 7, v_inst_350_);
v___x_355_ = lean_obj_once(&l_Lean_Elab_Tactic_Do_SplitInfo_withAbstract___redArg___lam__4___closed__4, &l_Lean_Elab_Tactic_Do_SplitInfo_withAbstract___redArg___lam__4___closed__4_once, _init_l_Lean_Elab_Tactic_Do_SplitInfo_withAbstract___redArg___lam__4___closed__4);
v___x_356_ = l_Lean_Expr_app___override(v___x_355_, v_c_351_);
v___x_357_ = l_Lean_Meta_withLocalDeclD___redArg(v_inst_349_, v_inst_350_, v___x_352_, v___x_356_, v___f_354_);
return v___x_357_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_Do_SplitInfo_withAbstract___redArg___lam__5(lean_object* v_c_358_, lean_object* v_resTy_359_, lean_object* v___y_360_, lean_object* v___y_361_, lean_object* v___y_362_, lean_object* v___y_363_){
_start:
{
return l_Lean_mkArrow(v_c_358_, v_resTy_359_, v___y_362_, v___y_363_);
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Do_SplitInfo_withAbstract___redArg___lam__5___boxed(lean_object* v_c_367_, lean_object* v_resTy_368_, lean_object* v___y_369_, lean_object* v___y_370_, lean_object* v___y_371_, lean_object* v___y_372_, lean_object* v___y_373_){
_start:
{
lean_object* v_res_374_; 
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_Do_SplitInfo_withAbstract___redArg___lam__5(v_c_367_, v_resTy_368_, v___y_369_, v___y_370_, v___y_371_, v___y_372_);
v_res_374_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_374_, 0, _res.v0);
}
lean_dec(v___y_372_);
lean_dec_ref(v___y_371_);
lean_dec(v___y_370_);
lean_dec_ref(v___y_369_);
return v_res_374_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Do_SplitInfo_withAbstract___redArg___lam__6(lean_object* v___x_375_, lean_object* v_resTy_376_, lean_object* v_c_377_, lean_object* v_dec_378_, lean_object* v_t_379_, lean_object* v_e_380_, lean_object* v_k_381_, lean_object* v_u_382_){
_start:
{
lean_object* v___x_383_; lean_object* v___x_384_; lean_object* v___x_385_; lean_object* v___x_386_; lean_object* v___x_387_; lean_object* v___x_388_; lean_object* v___x_389_; lean_object* v___x_390_; lean_object* v___x_391_; lean_object* v___x_392_; lean_object* v___x_393_; lean_object* v___x_394_; 
v___x_383_ = ((lean_object*)(l_Lean_Elab_Tactic_Do_SplitInfo_splitterName___closed__3));
v___x_384_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_384_, 0, v_u_382_);
lean_ctor_set(v___x_384_, 1, v___x_375_);
v___x_385_ = l_Lean_mkConst(v___x_383_, v___x_384_);
lean_inc_ref(v_e_380_);
lean_inc_ref(v_t_379_);
lean_inc_ref(v_dec_378_);
lean_inc_ref(v_c_377_);
v___x_386_ = l_Lean_mkApp5(v___x_385_, v_resTy_376_, v_c_377_, v_dec_378_, v_t_379_, v_e_380_);
v___x_387_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_387_, 0, v___x_386_);
v___x_388_ = lean_unsigned_to_nat(4u);
v___x_389_ = lean_mk_empty_array_with_capacity(v___x_388_);
v___x_390_ = lean_array_push(v___x_389_, v_c_377_);
v___x_391_ = lean_array_push(v___x_390_, v_dec_378_);
v___x_392_ = lean_array_push(v___x_391_, v_t_379_);
v___x_393_ = lean_array_push(v___x_392_, v_e_380_);
v___x_394_ = lean_apply_2(v_k_381_, v___x_387_, v___x_393_);
return v___x_394_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Do_SplitInfo_withAbstract___redArg___lam__7(lean_object* v___x_395_, lean_object* v_resTy_396_, lean_object* v_c_397_, lean_object* v_dec_398_, lean_object* v_t_399_, lean_object* v_k_400_, lean_object* v_inst_401_, lean_object* v_toBind_402_, lean_object* v_e_403_){
_start:
{
lean_object* v___f_404_; lean_object* v___x_405_; lean_object* v___x_406_; lean_object* v___x_407_; 
lean_inc_ref(v_resTy_396_);
v___f_404_ = lean_alloc_closure((void*)(l_Lean_Elab_Tactic_Do_SplitInfo_withAbstract___redArg___lam__6), 8, 7);
lean_closure_set(v___f_404_, 0, v___x_395_);
lean_closure_set(v___f_404_, 1, v_resTy_396_);
lean_closure_set(v___f_404_, 2, v_c_397_);
lean_closure_set(v___f_404_, 3, v_dec_398_);
lean_closure_set(v___f_404_, 4, v_t_399_);
lean_closure_set(v___f_404_, 5, v_e_403_);
lean_closure_set(v___f_404_, 6, v_k_400_);
v___x_405_ = lean_alloc_closure((void*)(l_Lean_Meta_getLevel___boxed), 6, 1);
lean_closure_set(v___x_405_, 0, v_resTy_396_);
v___x_406_ = lean_apply_2(v_inst_401_, lean_box(0), v___x_405_);
v___x_407_ = lean_apply_4(v_toBind_402_, lean_box(0), lean_box(0), v___x_406_, v___f_404_);
return v___x_407_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Do_SplitInfo_withAbstract___redArg___lam__8(lean_object* v___x_408_, lean_object* v_resTy_409_, lean_object* v_c_410_, lean_object* v_dec_411_, lean_object* v_k_412_, lean_object* v_inst_413_, lean_object* v_toBind_414_, lean_object* v_inst_415_, lean_object* v_inst_416_, lean_object* v_eTy_417_, lean_object* v_t_418_){
_start:
{
lean_object* v___f_419_; lean_object* v___x_420_; lean_object* v___x_421_; 
v___f_419_ = lean_alloc_closure((void*)(l_Lean_Elab_Tactic_Do_SplitInfo_withAbstract___redArg___lam__7), 9, 8);
lean_closure_set(v___f_419_, 0, v___x_408_);
lean_closure_set(v___f_419_, 1, v_resTy_409_);
lean_closure_set(v___f_419_, 2, v_c_410_);
lean_closure_set(v___f_419_, 3, v_dec_411_);
lean_closure_set(v___f_419_, 4, v_t_418_);
lean_closure_set(v___f_419_, 5, v_k_412_);
lean_closure_set(v___f_419_, 6, v_inst_413_);
lean_closure_set(v___f_419_, 7, v_toBind_414_);
v___x_420_ = ((lean_object*)(l_Lean_Elab_Tactic_Do_SplitInfo_withAbstract___redArg___lam__2___closed__1));
v___x_421_ = l_Lean_Meta_withLocalDeclD___redArg(v_inst_415_, v_inst_416_, v___x_420_, v_eTy_417_, v___f_419_);
return v___x_421_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Do_SplitInfo_withAbstract___redArg___lam__9(lean_object* v___x_422_, lean_object* v_resTy_423_, lean_object* v_c_424_, lean_object* v_dec_425_, lean_object* v_k_426_, lean_object* v_inst_427_, lean_object* v_toBind_428_, lean_object* v_inst_429_, lean_object* v_inst_430_, lean_object* v_tTy_431_, lean_object* v_eTy_432_){
_start:
{
lean_object* v___f_433_; lean_object* v___x_434_; lean_object* v___x_435_; 
lean_inc_ref(v_inst_430_);
lean_inc_ref(v_inst_429_);
v___f_433_ = lean_alloc_closure((void*)(l_Lean_Elab_Tactic_Do_SplitInfo_withAbstract___redArg___lam__8), 11, 10);
lean_closure_set(v___f_433_, 0, v___x_422_);
lean_closure_set(v___f_433_, 1, v_resTy_423_);
lean_closure_set(v___f_433_, 2, v_c_424_);
lean_closure_set(v___f_433_, 3, v_dec_425_);
lean_closure_set(v___f_433_, 4, v_k_426_);
lean_closure_set(v___f_433_, 5, v_inst_427_);
lean_closure_set(v___f_433_, 6, v_toBind_428_);
lean_closure_set(v___f_433_, 7, v_inst_429_);
lean_closure_set(v___f_433_, 8, v_inst_430_);
lean_closure_set(v___f_433_, 9, v_eTy_432_);
v___x_434_ = ((lean_object*)(l_Lean_Elab_Tactic_Do_SplitInfo_withAbstract___redArg___lam__3___closed__1));
v___x_435_ = l_Lean_Meta_withLocalDeclD___redArg(v_inst_429_, v_inst_430_, v___x_434_, v_tTy_431_, v___f_433_);
return v___x_435_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_Do_SplitInfo_withAbstract___redArg___lam__10(lean_object* v___x_436_, lean_object* v_resTy_437_, lean_object* v___y_438_, lean_object* v___y_439_, lean_object* v___y_440_, lean_object* v___y_441_){
_start:
{
return l_Lean_mkArrow(v___x_436_, v_resTy_437_, v___y_440_, v___y_441_);
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Do_SplitInfo_withAbstract___redArg___lam__10___boxed(lean_object* v___x_445_, lean_object* v_resTy_446_, lean_object* v___y_447_, lean_object* v___y_448_, lean_object* v___y_449_, lean_object* v___y_450_, lean_object* v___y_451_){
_start:
{
lean_object* v_res_452_; 
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_Do_SplitInfo_withAbstract___redArg___lam__10(v___x_445_, v_resTy_446_, v___y_447_, v___y_448_, v___y_449_, v___y_450_);
v_res_452_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_452_, 0, _res.v0);
}
lean_dec(v___y_450_);
lean_dec_ref(v___y_449_);
lean_dec(v___y_448_);
lean_dec_ref(v___y_447_);
return v_res_452_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Do_SplitInfo_withAbstract___redArg___lam__11(lean_object* v___x_453_, lean_object* v_resTy_454_, lean_object* v_c_455_, lean_object* v_dec_456_, lean_object* v_k_457_, lean_object* v_inst_458_, lean_object* v_toBind_459_, lean_object* v_inst_460_, lean_object* v_inst_461_, lean_object* v_tTy_462_){
_start:
{
lean_object* v___f_463_; lean_object* v___x_464_; lean_object* v___f_465_; lean_object* v___x_466_; lean_object* v___x_467_; 
lean_inc(v_toBind_459_);
lean_inc(v_inst_458_);
lean_inc_ref(v_c_455_);
lean_inc_ref(v_resTy_454_);
v___f_463_ = lean_alloc_closure((void*)(l_Lean_Elab_Tactic_Do_SplitInfo_withAbstract___redArg___lam__9), 11, 10);
lean_closure_set(v___f_463_, 0, v___x_453_);
lean_closure_set(v___f_463_, 1, v_resTy_454_);
lean_closure_set(v___f_463_, 2, v_c_455_);
lean_closure_set(v___f_463_, 3, v_dec_456_);
lean_closure_set(v___f_463_, 4, v_k_457_);
lean_closure_set(v___f_463_, 5, v_inst_458_);
lean_closure_set(v___f_463_, 6, v_toBind_459_);
lean_closure_set(v___f_463_, 7, v_inst_460_);
lean_closure_set(v___f_463_, 8, v_inst_461_);
lean_closure_set(v___f_463_, 9, v_tTy_462_);
v___x_464_ = l_Lean_mkNot(v_c_455_);
v___f_465_ = lean_alloc_closure((void*)(l_Lean_Elab_Tactic_Do_SplitInfo_withAbstract___redArg___lam__10___boxed), 7, 2);
lean_closure_set(v___f_465_, 0, v___x_464_);
lean_closure_set(v___f_465_, 1, v_resTy_454_);
v___x_466_ = lean_apply_2(v_inst_458_, lean_box(0), v___f_465_);
v___x_467_ = lean_apply_4(v_toBind_459_, lean_box(0), lean_box(0), v___x_466_, v___f_463_);
return v___x_467_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Do_SplitInfo_withAbstract___redArg___lam__12(lean_object* v___x_468_, lean_object* v_resTy_469_, lean_object* v_c_470_, lean_object* v_k_471_, lean_object* v_inst_472_, lean_object* v_toBind_473_, lean_object* v_inst_474_, lean_object* v_inst_475_, lean_object* v___f_476_, lean_object* v_dec_477_){
_start:
{
lean_object* v___f_478_; lean_object* v___x_479_; lean_object* v___x_480_; 
lean_inc(v_toBind_473_);
lean_inc(v_inst_472_);
v___f_478_ = lean_alloc_closure((void*)(l_Lean_Elab_Tactic_Do_SplitInfo_withAbstract___redArg___lam__11), 10, 9);
lean_closure_set(v___f_478_, 0, v___x_468_);
lean_closure_set(v___f_478_, 1, v_resTy_469_);
lean_closure_set(v___f_478_, 2, v_c_470_);
lean_closure_set(v___f_478_, 3, v_dec_477_);
lean_closure_set(v___f_478_, 4, v_k_471_);
lean_closure_set(v___f_478_, 5, v_inst_472_);
lean_closure_set(v___f_478_, 6, v_toBind_473_);
lean_closure_set(v___f_478_, 7, v_inst_474_);
lean_closure_set(v___f_478_, 8, v_inst_475_);
v___x_479_ = lean_apply_2(v_inst_472_, lean_box(0), v___f_476_);
v___x_480_ = lean_apply_4(v_toBind_473_, lean_box(0), lean_box(0), v___x_479_, v___f_478_);
return v___x_480_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Do_SplitInfo_withAbstract___redArg___lam__13(lean_object* v_resTy_481_, lean_object* v_k_482_, lean_object* v_inst_483_, lean_object* v_toBind_484_, lean_object* v_inst_485_, lean_object* v_inst_486_, lean_object* v_c_487_){
_start:
{
lean_object* v___f_488_; lean_object* v___x_489_; lean_object* v___x_490_; lean_object* v___f_491_; lean_object* v___x_492_; lean_object* v___x_493_; lean_object* v___x_494_; 
lean_inc_ref(v_resTy_481_);
lean_inc_ref_n(v_c_487_, 2);
v___f_488_ = lean_alloc_closure((void*)(l_Lean_Elab_Tactic_Do_SplitInfo_withAbstract___redArg___lam__5___boxed), 7, 2);
lean_closure_set(v___f_488_, 0, v_c_487_);
lean_closure_set(v___f_488_, 1, v_resTy_481_);
v___x_489_ = ((lean_object*)(l_Lean_Elab_Tactic_Do_SplitInfo_withAbstract___redArg___lam__4___closed__1));
v___x_490_ = lean_box(0);
lean_inc_ref(v_inst_486_);
lean_inc_ref(v_inst_485_);
v___f_491_ = lean_alloc_closure((void*)(l_Lean_Elab_Tactic_Do_SplitInfo_withAbstract___redArg___lam__12), 10, 9);
lean_closure_set(v___f_491_, 0, v___x_490_);
lean_closure_set(v___f_491_, 1, v_resTy_481_);
lean_closure_set(v___f_491_, 2, v_c_487_);
lean_closure_set(v___f_491_, 3, v_k_482_);
lean_closure_set(v___f_491_, 4, v_inst_483_);
lean_closure_set(v___f_491_, 5, v_toBind_484_);
lean_closure_set(v___f_491_, 6, v_inst_485_);
lean_closure_set(v___f_491_, 7, v_inst_486_);
lean_closure_set(v___f_491_, 8, v___f_488_);
v___x_492_ = lean_obj_once(&l_Lean_Elab_Tactic_Do_SplitInfo_withAbstract___redArg___lam__4___closed__4, &l_Lean_Elab_Tactic_Do_SplitInfo_withAbstract___redArg___lam__4___closed__4_once, _init_l_Lean_Elab_Tactic_Do_SplitInfo_withAbstract___redArg___lam__4___closed__4);
v___x_493_ = l_Lean_Expr_app___override(v___x_492_, v_c_487_);
v___x_494_ = l_Lean_Meta_withLocalDeclD___redArg(v_inst_485_, v_inst_486_, v___x_489_, v___x_493_, v___f_491_);
return v___x_494_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Do_SplitInfo_withAbstract___redArg___lam__14(lean_object* v___x_495_, lean_object* v_resTy_496_, lean_object* v_c_497_, lean_object* v_t_498_, lean_object* v_e_499_, lean_object* v_k_500_, lean_object* v_u_501_){
_start:
{
lean_object* v___x_502_; lean_object* v___x_503_; lean_object* v___x_504_; lean_object* v___x_505_; lean_object* v___x_506_; lean_object* v___x_507_; lean_object* v___x_508_; lean_object* v___x_509_; lean_object* v___x_510_; lean_object* v___x_511_; lean_object* v___x_512_; 
v___x_502_ = ((lean_object*)(l_Lean_Elab_Tactic_Do_SplitInfo_splitterName___closed__5));
v___x_503_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_503_, 0, v_u_501_);
lean_ctor_set(v___x_503_, 1, v___x_495_);
v___x_504_ = l_Lean_mkConst(v___x_502_, v___x_503_);
lean_inc_ref(v_e_499_);
lean_inc_ref(v_t_498_);
lean_inc_ref(v_c_497_);
v___x_505_ = l_Lean_mkApp4(v___x_504_, v_resTy_496_, v_c_497_, v_t_498_, v_e_499_);
v___x_506_ = lean_alloc_ctor(2, 1, 0);
lean_ctor_set(v___x_506_, 0, v___x_505_);
v___x_507_ = lean_unsigned_to_nat(3u);
v___x_508_ = lean_mk_empty_array_with_capacity(v___x_507_);
v___x_509_ = lean_array_push(v___x_508_, v_c_497_);
v___x_510_ = lean_array_push(v___x_509_, v_t_498_);
v___x_511_ = lean_array_push(v___x_510_, v_e_499_);
v___x_512_ = lean_apply_2(v_k_500_, v___x_506_, v___x_511_);
return v___x_512_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Do_SplitInfo_withAbstract___redArg___lam__15(lean_object* v___x_513_, lean_object* v_resTy_514_, lean_object* v_c_515_, lean_object* v_t_516_, lean_object* v_k_517_, lean_object* v_inst_518_, lean_object* v_toBind_519_, lean_object* v_e_520_){
_start:
{
lean_object* v___f_521_; lean_object* v___x_522_; lean_object* v___x_523_; lean_object* v___x_524_; 
lean_inc_ref(v_resTy_514_);
v___f_521_ = lean_alloc_closure((void*)(l_Lean_Elab_Tactic_Do_SplitInfo_withAbstract___redArg___lam__14), 7, 6);
lean_closure_set(v___f_521_, 0, v___x_513_);
lean_closure_set(v___f_521_, 1, v_resTy_514_);
lean_closure_set(v___f_521_, 2, v_c_515_);
lean_closure_set(v___f_521_, 3, v_t_516_);
lean_closure_set(v___f_521_, 4, v_e_520_);
lean_closure_set(v___f_521_, 5, v_k_517_);
v___x_522_ = lean_alloc_closure((void*)(l_Lean_Meta_getLevel___boxed), 6, 1);
lean_closure_set(v___x_522_, 0, v_resTy_514_);
v___x_523_ = lean_apply_2(v_inst_518_, lean_box(0), v___x_522_);
v___x_524_ = lean_apply_4(v_toBind_519_, lean_box(0), lean_box(0), v___x_523_, v___f_521_);
return v___x_524_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Do_SplitInfo_withAbstract___redArg___lam__16(lean_object* v___x_525_, lean_object* v_resTy_526_, lean_object* v_c_527_, lean_object* v_k_528_, lean_object* v_inst_529_, lean_object* v_toBind_530_, lean_object* v_inst_531_, lean_object* v_inst_532_, lean_object* v_t_533_){
_start:
{
lean_object* v___f_534_; lean_object* v___x_535_; lean_object* v___x_536_; 
lean_inc_ref(v_resTy_526_);
v___f_534_ = lean_alloc_closure((void*)(l_Lean_Elab_Tactic_Do_SplitInfo_withAbstract___redArg___lam__15), 8, 7);
lean_closure_set(v___f_534_, 0, v___x_525_);
lean_closure_set(v___f_534_, 1, v_resTy_526_);
lean_closure_set(v___f_534_, 2, v_c_527_);
lean_closure_set(v___f_534_, 3, v_t_533_);
lean_closure_set(v___f_534_, 4, v_k_528_);
lean_closure_set(v___f_534_, 5, v_inst_529_);
lean_closure_set(v___f_534_, 6, v_toBind_530_);
v___x_535_ = ((lean_object*)(l_Lean_Elab_Tactic_Do_SplitInfo_withAbstract___redArg___lam__2___closed__1));
v___x_536_ = l_Lean_Meta_withLocalDeclD___redArg(v_inst_531_, v_inst_532_, v___x_535_, v_resTy_526_, v___f_534_);
return v___x_536_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Do_SplitInfo_withAbstract___redArg___lam__17(lean_object* v___x_537_, lean_object* v_resTy_538_, lean_object* v_k_539_, lean_object* v_inst_540_, lean_object* v_toBind_541_, lean_object* v_inst_542_, lean_object* v_inst_543_, lean_object* v_c_544_){
_start:
{
lean_object* v___f_545_; lean_object* v___x_546_; lean_object* v___x_547_; 
lean_inc_ref(v_inst_543_);
lean_inc_ref(v_inst_542_);
lean_inc_ref(v_resTy_538_);
v___f_545_ = lean_alloc_closure((void*)(l_Lean_Elab_Tactic_Do_SplitInfo_withAbstract___redArg___lam__16), 9, 8);
lean_closure_set(v___f_545_, 0, v___x_537_);
lean_closure_set(v___f_545_, 1, v_resTy_538_);
lean_closure_set(v___f_545_, 2, v_c_544_);
lean_closure_set(v___f_545_, 3, v_k_539_);
lean_closure_set(v___f_545_, 4, v_inst_540_);
lean_closure_set(v___f_545_, 5, v_toBind_541_);
lean_closure_set(v___f_545_, 6, v_inst_542_);
lean_closure_set(v___f_545_, 7, v_inst_543_);
v___x_546_ = ((lean_object*)(l_Lean_Elab_Tactic_Do_SplitInfo_withAbstract___redArg___lam__3___closed__1));
v___x_547_ = l_Lean_Meta_withLocalDeclD___redArg(v_inst_542_, v_inst_543_, v___x_546_, v_resTy_538_, v___f_545_);
return v___x_547_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_Do_SplitInfo_withAbstract___redArg___lam__18(lean_object* v_resTy_548_, lean_object* v_motiveArgs_549_, lean_object* v_x_550_, lean_object* v___y_551_, lean_object* v___y_552_, lean_object* v___y_553_, lean_object* v___y_554_){
_start:
{
uint8_t v___x_556_; uint8_t v___x_557_; uint8_t v___x_558_; 
v___x_556_ = 0;
v___x_557_ = 1;
v___x_558_ = 1;
return l_Lean_Meta_mkLambdaFVars(v_motiveArgs_549_, v_resTy_548_, v___x_556_, v___x_557_, v___x_556_, v___x_557_, v___x_558_, v___y_551_, v___y_552_, v___y_553_, v___y_554_);
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Do_SplitInfo_withAbstract___redArg___lam__18___boxed(lean_object* v_resTy_561_, lean_object* v_motiveArgs_562_, lean_object* v_x_563_, lean_object* v___y_564_, lean_object* v___y_565_, lean_object* v___y_566_, lean_object* v___y_567_, lean_object* v___y_568_){
_start:
{
lean_object* v_res_569_; 
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_Do_SplitInfo_withAbstract___redArg___lam__18(v_resTy_561_, v_motiveArgs_562_, v_x_563_, v___y_564_, v___y_565_, v___y_566_, v___y_567_);
v_res_569_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_569_, 0, _res.v0);
}
lean_dec(v___y_567_);
lean_dec_ref(v___y_566_);
lean_dec(v___y_565_);
lean_dec_ref(v___y_564_);
lean_dec_ref(v_x_563_);
lean_dec_ref(v_motiveArgs_562_);
return v_res_569_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Do_SplitInfo_withAbstract___redArg___lam__19(lean_object* v_i_573_, lean_object* v_a_574_, lean_object* v_x_575_){
_start:
{
lean_object* v___x_576_; lean_object* v___x_577_; lean_object* v___x_578_; lean_object* v___x_579_; lean_object* v___x_580_; 
v___x_576_ = ((lean_object*)(l_Lean_Elab_Tactic_Do_SplitInfo_withAbstract___redArg___lam__19___closed__1));
v___x_577_ = lean_unsigned_to_nat(1u);
v___x_578_ = lean_nat_add(v_i_573_, v___x_577_);
v___x_579_ = lean_name_append_index_after(v___x_576_, v___x_578_);
v___x_580_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_580_, 0, v___x_579_);
lean_ctor_set(v___x_580_, 1, v_a_574_);
return v___x_580_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Do_SplitInfo_withAbstract___redArg___lam__19___boxed(lean_object* v_i_581_, lean_object* v_a_582_, lean_object* v_x_583_){
_start:
{
lean_object* v_res_584_; 
v_res_584_ = l_Lean_Elab_Tactic_Do_SplitInfo_withAbstract___redArg___lam__19(v_i_581_, v_a_582_, v_x_583_);
lean_dec(v_i_581_);
return v_res_584_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_Do_SplitInfo_withAbstract___redArg___lam__20(lean_object* v_x_585_, lean_object* v___y_586_, lean_object* v___y_587_, lean_object* v___y_588_, lean_object* v___y_589_){
_start:
{
return l_Lean_Meta_mkFreshLevelMVar(v___y_586_, v___y_587_, v___y_588_, v___y_589_);
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Do_SplitInfo_withAbstract___redArg___lam__20___boxed(lean_object* v_x_593_, lean_object* v___y_594_, lean_object* v___y_595_, lean_object* v___y_596_, lean_object* v___y_597_, lean_object* v___y_598_){
_start:
{
lean_object* v_res_599_; 
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_Do_SplitInfo_withAbstract___redArg___lam__20(v_x_593_, v___y_594_, v___y_595_, v___y_596_, v___y_597_);
v_res_599_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_599_, 0, _res.v0);
}
lean_dec(v___y_597_);
lean_dec_ref(v___y_596_);
lean_dec(v___y_595_);
lean_dec_ref(v___y_594_);
lean_dec(v_x_593_);
return v_res_599_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Do_SplitInfo_withAbstract___redArg___lam__21(lean_object* v_toMatcherInfo_600_, lean_object* v_matcherName_601_, lean_object* v_matcherLevels_602_, lean_object* v_params_603_, lean_object* v_motive_604_, lean_object* v_discrs_605_, lean_object* v_alts_606_, lean_object* v_k_607_, lean_object* v_____do__lift_608_){
_start:
{
lean_object* v___x_609_; lean_object* v_abstractMatcherApp_610_; lean_object* v___x_611_; lean_object* v___x_612_; lean_object* v___x_613_; lean_object* v___x_614_; 
v___x_609_ = ((lean_object*)(l_Lean_Elab_Tactic_Do_SplitInfo_extraArgs___closed__0));
lean_inc_ref(v_discrs_605_);
lean_inc_ref(v_params_603_);
v_abstractMatcherApp_610_ = lean_alloc_ctor(0, 8, 0);
lean_ctor_set(v_abstractMatcherApp_610_, 0, v_toMatcherInfo_600_);
lean_ctor_set(v_abstractMatcherApp_610_, 1, v_matcherName_601_);
lean_ctor_set(v_abstractMatcherApp_610_, 2, v_matcherLevels_602_);
lean_ctor_set(v_abstractMatcherApp_610_, 3, v_params_603_);
lean_ctor_set(v_abstractMatcherApp_610_, 4, v_motive_604_);
lean_ctor_set(v_abstractMatcherApp_610_, 5, v_discrs_605_);
lean_ctor_set(v_abstractMatcherApp_610_, 6, v_____do__lift_608_);
lean_ctor_set(v_abstractMatcherApp_610_, 7, v___x_609_);
v___x_611_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_611_, 0, v_abstractMatcherApp_610_);
v___x_612_ = l_Array_append___redArg(v_params_603_, v_discrs_605_);
lean_dec_ref(v_discrs_605_);
v___x_613_ = l_Array_append___redArg(v___x_612_, v_alts_606_);
v___x_614_ = lean_apply_2(v_k_607_, v___x_611_, v___x_613_);
return v___x_614_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Do_SplitInfo_withAbstract___redArg___lam__21___boxed(lean_object* v_toMatcherInfo_615_, lean_object* v_matcherName_616_, lean_object* v_matcherLevels_617_, lean_object* v_params_618_, lean_object* v_motive_619_, lean_object* v_discrs_620_, lean_object* v_alts_621_, lean_object* v_k_622_, lean_object* v_____do__lift_623_){
_start:
{
lean_object* v_res_624_; 
v_res_624_ = l_Lean_Elab_Tactic_Do_SplitInfo_withAbstract___redArg___lam__21(v_toMatcherInfo_615_, v_matcherName_616_, v_matcherLevels_617_, v_params_618_, v_motive_619_, v_discrs_620_, v_alts_621_, v_k_622_, v_____do__lift_623_);
lean_dec_ref(v_alts_621_);
return v_res_624_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Do_SplitInfo_withAbstract___redArg___lam__22(lean_object* v_toMatcherInfo_626_, lean_object* v_matcherName_627_, lean_object* v_matcherLevels_628_, lean_object* v_params_629_, lean_object* v_motive_630_, lean_object* v_discrs_631_, lean_object* v_k_632_, lean_object* v___x_633_, lean_object* v_inst_634_, lean_object* v_toBind_635_, lean_object* v_alts_636_){
_start:
{
lean_object* v___f_637_; lean_object* v___x_638_; size_t v_sz_639_; size_t v___x_640_; lean_object* v___x_641_; lean_object* v___x_642_; lean_object* v___x_643_; 
lean_inc_ref(v_alts_636_);
v___f_637_ = lean_alloc_closure((void*)(l_Lean_Elab_Tactic_Do_SplitInfo_withAbstract___redArg___lam__21___boxed), 9, 8);
lean_closure_set(v___f_637_, 0, v_toMatcherInfo_626_);
lean_closure_set(v___f_637_, 1, v_matcherName_627_);
lean_closure_set(v___f_637_, 2, v_matcherLevels_628_);
lean_closure_set(v___f_637_, 3, v_params_629_);
lean_closure_set(v___f_637_, 4, v_motive_630_);
lean_closure_set(v___f_637_, 5, v_discrs_631_);
lean_closure_set(v___f_637_, 6, v_alts_636_);
lean_closure_set(v___f_637_, 7, v_k_632_);
v___x_638_ = ((lean_object*)(l_Lean_Elab_Tactic_Do_SplitInfo_withAbstract___redArg___lam__22___closed__0));
v_sz_639_ = lean_array_size(v_alts_636_);
v___x_640_ = ((size_t)0ULL);
v___x_641_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map(lean_box(0), lean_box(0), lean_box(0), v___x_633_, v___x_638_, v_sz_639_, v___x_640_, v_alts_636_);
v___x_642_ = lean_apply_2(v_inst_634_, lean_box(0), v___x_641_);
v___x_643_ = lean_apply_4(v_toBind_635_, lean_box(0), lean_box(0), v___x_642_, v___f_637_);
return v___x_643_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Do_SplitInfo_withAbstract___redArg___lam__23(lean_object* v___f_663_, lean_object* v_inst_664_, lean_object* v_inst_665_, lean_object* v___f_666_, lean_object* v_origAltTypes_667_){
_start:
{
lean_object* v___x_668_; size_t v_sz_669_; size_t v___x_670_; lean_object* v_altNamesTypes_671_; uint8_t v___x_672_; lean_object* v___x_673_; 
v___x_668_ = ((lean_object*)(l_Lean_Elab_Tactic_Do_SplitInfo_withAbstract___redArg___lam__23___closed__9));
v_sz_669_ = lean_array_size(v_origAltTypes_667_);
v___x_670_ = ((size_t)0ULL);
lean_inc_ref(v_origAltTypes_667_);
v_altNamesTypes_671_ = l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map(lean_box(0), lean_box(0), lean_box(0), v___x_668_, v_origAltTypes_667_, v___f_663_, v_sz_669_, v___x_670_, v_origAltTypes_667_);
lean_dec_ref(v_origAltTypes_667_);
v___x_672_ = 0;
v___x_673_ = l_Lean_Meta_withLocalDeclsDND___redArg(v_inst_664_, v_inst_665_, v_altNamesTypes_671_, v___f_666_, v___x_672_);
return v___x_673_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Do_SplitInfo_withAbstract___redArg___lam__24(lean_object* v_toMatcherInfo_674_, lean_object* v_matcherName_675_, lean_object* v_matcherLevels_676_, lean_object* v_params_677_, lean_object* v_motive_678_, lean_object* v_k_679_, lean_object* v___x_680_, lean_object* v_inst_681_, lean_object* v_toBind_682_, lean_object* v___f_683_, lean_object* v_inst_684_, lean_object* v_inst_685_, lean_object* v_matcher_686_, lean_object* v_alts_687_, lean_object* v_discrs_688_, lean_object* v_x_689_){
_start:
{
lean_object* v___f_690_; lean_object* v___f_691_; lean_object* v___x_692_; lean_object* v___x_693_; lean_object* v_matcherPartial_694_; lean_object* v___x_695_; lean_object* v___x_696_; lean_object* v___x_697_; lean_object* v___x_698_; 
lean_inc(v_toBind_682_);
lean_inc(v_inst_681_);
lean_inc_ref(v_discrs_688_);
lean_inc_ref(v_motive_678_);
lean_inc_ref(v_params_677_);
v___f_690_ = lean_alloc_closure((void*)(l_Lean_Elab_Tactic_Do_SplitInfo_withAbstract___redArg___lam__22), 11, 10);
lean_closure_set(v___f_690_, 0, v_toMatcherInfo_674_);
lean_closure_set(v___f_690_, 1, v_matcherName_675_);
lean_closure_set(v___f_690_, 2, v_matcherLevels_676_);
lean_closure_set(v___f_690_, 3, v_params_677_);
lean_closure_set(v___f_690_, 4, v_motive_678_);
lean_closure_set(v___f_690_, 5, v_discrs_688_);
lean_closure_set(v___f_690_, 6, v_k_679_);
lean_closure_set(v___f_690_, 7, v___x_680_);
lean_closure_set(v___f_690_, 8, v_inst_681_);
lean_closure_set(v___f_690_, 9, v_toBind_682_);
v___f_691_ = lean_alloc_closure((void*)(l_Lean_Elab_Tactic_Do_SplitInfo_withAbstract___redArg___lam__23), 5, 4);
lean_closure_set(v___f_691_, 0, v___f_683_);
lean_closure_set(v___f_691_, 1, v_inst_684_);
lean_closure_set(v___f_691_, 2, v_inst_685_);
lean_closure_set(v___f_691_, 3, v___f_690_);
v___x_692_ = l_Lean_mkAppN(v_matcher_686_, v_params_677_);
lean_dec_ref(v_params_677_);
v___x_693_ = l_Lean_Expr_app___override(v___x_692_, v_motive_678_);
v_matcherPartial_694_ = l_Lean_mkAppN(v___x_693_, v_discrs_688_);
lean_dec_ref(v_discrs_688_);
v___x_695_ = lean_array_get_size(v_alts_687_);
v___x_696_ = lean_alloc_closure((void*)(l_Lean_Meta_inferArgumentTypesN___boxed), 7, 2);
lean_closure_set(v___x_696_, 0, v___x_695_);
lean_closure_set(v___x_696_, 1, v_matcherPartial_694_);
v___x_697_ = lean_apply_2(v_inst_681_, lean_box(0), v___x_696_);
v___x_698_ = lean_apply_4(v_toBind_682_, lean_box(0), lean_box(0), v___x_697_, v___f_691_);
return v___x_698_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Do_SplitInfo_withAbstract___redArg___lam__24___boxed(lean_object* v_toMatcherInfo_699_, lean_object* v_matcherName_700_, lean_object* v_matcherLevels_701_, lean_object* v_params_702_, lean_object* v_motive_703_, lean_object* v_k_704_, lean_object* v___x_705_, lean_object* v_inst_706_, lean_object* v_toBind_707_, lean_object* v___f_708_, lean_object* v_inst_709_, lean_object* v_inst_710_, lean_object* v_matcher_711_, lean_object* v_alts_712_, lean_object* v_discrs_713_, lean_object* v_x_714_){
_start:
{
lean_object* v_res_715_; 
v_res_715_ = l_Lean_Elab_Tactic_Do_SplitInfo_withAbstract___redArg___lam__24(v_toMatcherInfo_699_, v_matcherName_700_, v_matcherLevels_701_, v_params_702_, v_motive_703_, v_k_704_, v___x_705_, v_inst_706_, v_toBind_707_, v___f_708_, v_inst_709_, v_inst_710_, v_matcher_711_, v_alts_712_, v_discrs_713_, v_x_714_);
lean_dec_ref(v_x_714_);
lean_dec_ref(v_alts_712_);
return v_res_715_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Do_SplitInfo_withAbstract___redArg___lam__25(lean_object* v_toMatcherInfo_716_, lean_object* v_matcherName_717_, lean_object* v_matcherLevels_718_, lean_object* v_params_719_, lean_object* v_k_720_, lean_object* v___x_721_, lean_object* v_inst_722_, lean_object* v_toBind_723_, lean_object* v___f_724_, lean_object* v_inst_725_, lean_object* v_inst_726_, lean_object* v_matcher_727_, lean_object* v_alts_728_, lean_object* v_ty_729_, lean_object* v_discrs_730_, uint8_t v___x_731_, lean_object* v_motive_732_){
_start:
{
lean_object* v___f_733_; lean_object* v___x_734_; lean_object* v___x_735_; lean_object* v___x_736_; lean_object* v___x_737_; lean_object* v___x_738_; 
lean_inc_ref(v_inst_726_);
lean_inc_ref(v_inst_725_);
lean_inc_ref(v_motive_732_);
v___f_733_ = lean_alloc_closure((void*)(l_Lean_Elab_Tactic_Do_SplitInfo_withAbstract___redArg___lam__24___boxed), 16, 14);
lean_closure_set(v___f_733_, 0, v_toMatcherInfo_716_);
lean_closure_set(v___f_733_, 1, v_matcherName_717_);
lean_closure_set(v___f_733_, 2, v_matcherLevels_718_);
lean_closure_set(v___f_733_, 3, v_params_719_);
lean_closure_set(v___f_733_, 4, v_motive_732_);
lean_closure_set(v___f_733_, 5, v_k_720_);
lean_closure_set(v___f_733_, 6, v___x_721_);
lean_closure_set(v___f_733_, 7, v_inst_722_);
lean_closure_set(v___f_733_, 8, v_toBind_723_);
lean_closure_set(v___f_733_, 9, v___f_724_);
lean_closure_set(v___f_733_, 10, v_inst_725_);
lean_closure_set(v___f_733_, 11, v_inst_726_);
lean_closure_set(v___f_733_, 12, v_matcher_727_);
lean_closure_set(v___f_733_, 13, v_alts_728_);
v___x_734_ = l_Lean_Expr_bindingBody_x21(v_ty_729_);
v___x_735_ = lean_expr_instantiate1(v___x_734_, v_motive_732_);
lean_dec_ref(v_motive_732_);
lean_dec_ref(v___x_734_);
v___x_736_ = lean_array_get_size(v_discrs_730_);
v___x_737_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_737_, 0, v___x_736_);
v___x_738_ = l_Lean_Meta_forallBoundedTelescope___redArg(v_inst_725_, v_inst_726_, v___x_735_, v___x_737_, v___f_733_, v___x_731_, v___x_731_);
return v___x_738_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Do_SplitInfo_withAbstract___redArg___lam__25___boxed(lean_object** _args){
lean_object* v_toMatcherInfo_739_ = _args[0];
lean_object* v_matcherName_740_ = _args[1];
lean_object* v_matcherLevels_741_ = _args[2];
lean_object* v_params_742_ = _args[3];
lean_object* v_k_743_ = _args[4];
lean_object* v___x_744_ = _args[5];
lean_object* v_inst_745_ = _args[6];
lean_object* v_toBind_746_ = _args[7];
lean_object* v___f_747_ = _args[8];
lean_object* v_inst_748_ = _args[9];
lean_object* v_inst_749_ = _args[10];
lean_object* v_matcher_750_ = _args[11];
lean_object* v_alts_751_ = _args[12];
lean_object* v_ty_752_ = _args[13];
lean_object* v_discrs_753_ = _args[14];
lean_object* v___x_754_ = _args[15];
lean_object* v_motive_755_ = _args[16];
_start:
{
uint8_t v___x_1951__boxed_756_; lean_object* v_res_757_; 
v___x_1951__boxed_756_ = lean_unbox(v___x_754_);
v_res_757_ = l_Lean_Elab_Tactic_Do_SplitInfo_withAbstract___redArg___lam__25(v_toMatcherInfo_739_, v_matcherName_740_, v_matcherLevels_741_, v_params_742_, v_k_743_, v___x_744_, v_inst_745_, v_toBind_746_, v___f_747_, v_inst_748_, v_inst_749_, v_matcher_750_, v_alts_751_, v_ty_752_, v_discrs_753_, v___x_1951__boxed_756_, v_motive_755_);
lean_dec_ref(v_discrs_753_);
lean_dec_ref(v_ty_752_);
return v_res_757_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Do_SplitInfo_withAbstract___redArg___lam__26(lean_object* v_toMatcherInfo_758_, lean_object* v_matcherName_759_, lean_object* v_matcherLevels_760_, lean_object* v_k_761_, lean_object* v___x_762_, lean_object* v_inst_763_, lean_object* v_toBind_764_, lean_object* v___f_765_, lean_object* v_inst_766_, lean_object* v_inst_767_, lean_object* v_matcher_768_, lean_object* v_alts_769_, lean_object* v_discrs_770_, lean_object* v___x_771_, lean_object* v___f_772_, lean_object* v_params_773_, lean_object* v_ty_774_){
_start:
{
lean_object* v___x_775_; uint8_t v___x_776_; lean_object* v___x_777_; lean_object* v___f_778_; lean_object* v___x_779_; lean_object* v___x_780_; lean_object* v___x_781_; 
v___x_775_ = l_Lean_Expr_bindingDomain_x21(v_ty_774_);
v___x_776_ = 0;
v___x_777_ = lean_box(v___x_776_);
lean_inc(v_toBind_764_);
lean_inc(v_inst_763_);
lean_inc_ref(v___x_762_);
v___f_778_ = lean_alloc_closure((void*)(l_Lean_Elab_Tactic_Do_SplitInfo_withAbstract___redArg___lam__25___boxed), 17, 16);
lean_closure_set(v___f_778_, 0, v_toMatcherInfo_758_);
lean_closure_set(v___f_778_, 1, v_matcherName_759_);
lean_closure_set(v___f_778_, 2, v_matcherLevels_760_);
lean_closure_set(v___f_778_, 3, v_params_773_);
lean_closure_set(v___f_778_, 4, v_k_761_);
lean_closure_set(v___f_778_, 5, v___x_762_);
lean_closure_set(v___f_778_, 6, v_inst_763_);
lean_closure_set(v___f_778_, 7, v_toBind_764_);
lean_closure_set(v___f_778_, 8, v___f_765_);
lean_closure_set(v___f_778_, 9, v_inst_766_);
lean_closure_set(v___f_778_, 10, v_inst_767_);
lean_closure_set(v___f_778_, 11, v_matcher_768_);
lean_closure_set(v___f_778_, 12, v_alts_769_);
lean_closure_set(v___f_778_, 13, v_ty_774_);
lean_closure_set(v___f_778_, 14, v_discrs_770_);
lean_closure_set(v___f_778_, 15, v___x_777_);
v___x_779_ = l_Lean_Meta_forallTelescope___redArg(v___x_771_, v___x_762_, v___x_775_, v___f_772_, v___x_776_);
v___x_780_ = lean_apply_2(v_inst_763_, lean_box(0), v___x_779_);
v___x_781_ = lean_apply_4(v_toBind_764_, lean_box(0), lean_box(0), v___x_780_, v___f_778_);
return v___x_781_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Do_SplitInfo_withAbstract___redArg___lam__26___boxed(lean_object** _args){
lean_object* v_toMatcherInfo_782_ = _args[0];
lean_object* v_matcherName_783_ = _args[1];
lean_object* v_matcherLevels_784_ = _args[2];
lean_object* v_k_785_ = _args[3];
lean_object* v___x_786_ = _args[4];
lean_object* v_inst_787_ = _args[5];
lean_object* v_toBind_788_ = _args[6];
lean_object* v___f_789_ = _args[7];
lean_object* v_inst_790_ = _args[8];
lean_object* v_inst_791_ = _args[9];
lean_object* v_matcher_792_ = _args[10];
lean_object* v_alts_793_ = _args[11];
lean_object* v_discrs_794_ = _args[12];
lean_object* v___x_795_ = _args[13];
lean_object* v___f_796_ = _args[14];
lean_object* v_params_797_ = _args[15];
lean_object* v_ty_798_ = _args[16];
_start:
{
lean_object* v_res_799_; 
v_res_799_ = l_Lean_Elab_Tactic_Do_SplitInfo_withAbstract___redArg___lam__26(v_toMatcherInfo_782_, v_matcherName_783_, v_matcherLevels_784_, v_k_785_, v___x_786_, v_inst_787_, v_toBind_788_, v___f_789_, v_inst_790_, v_inst_791_, v_matcher_792_, v_alts_793_, v_discrs_794_, v___x_795_, v___f_796_, v_params_797_, v_ty_798_);
return v_res_799_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Do_SplitInfo_withAbstract___redArg___lam__27(lean_object* v_params_800_, lean_object* v_inst_801_, lean_object* v_inst_802_, lean_object* v___f_803_, lean_object* v_____do__lift_804_){
_start:
{
lean_object* v___x_805_; lean_object* v___x_806_; uint8_t v___x_807_; lean_object* v___x_808_; 
v___x_805_ = lean_array_get_size(v_params_800_);
v___x_806_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_806_, 0, v___x_805_);
v___x_807_ = 0;
v___x_808_ = l_Lean_Meta_forallBoundedTelescope___redArg(v_inst_801_, v_inst_802_, v_____do__lift_804_, v___x_806_, v___f_803_, v___x_807_, v___x_807_);
return v___x_808_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Do_SplitInfo_withAbstract___redArg___lam__27___boxed(lean_object* v_params_809_, lean_object* v_inst_810_, lean_object* v_inst_811_, lean_object* v___f_812_, lean_object* v_____do__lift_813_){
_start:
{
lean_object* v_res_814_; 
v_res_814_ = l_Lean_Elab_Tactic_Do_SplitInfo_withAbstract___redArg___lam__27(v_params_809_, v_inst_810_, v_inst_811_, v___f_812_, v_____do__lift_813_);
lean_dec_ref(v_params_809_);
return v_res_814_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Do_SplitInfo_withAbstract___redArg___lam__28(lean_object* v_matcherName_815_, lean_object* v_toMatcherInfo_816_, lean_object* v_k_817_, lean_object* v___x_818_, lean_object* v_inst_819_, lean_object* v_toBind_820_, lean_object* v___f_821_, lean_object* v_inst_822_, lean_object* v_inst_823_, lean_object* v_alts_824_, lean_object* v_discrs_825_, lean_object* v___x_826_, lean_object* v___f_827_, lean_object* v_params_828_, lean_object* v_matcherLevels_829_){
_start:
{
lean_object* v___x_830_; lean_object* v_matcher_831_; lean_object* v___f_832_; lean_object* v___f_833_; lean_object* v___x_834_; lean_object* v___x_835_; lean_object* v___x_836_; 
lean_inc_ref(v_matcherLevels_829_);
v___x_830_ = lean_array_to_list(v_matcherLevels_829_);
lean_inc(v_matcherName_815_);
v_matcher_831_ = l_Lean_mkConst(v_matcherName_815_, v___x_830_);
lean_inc_ref(v_matcher_831_);
lean_inc_ref(v_inst_823_);
lean_inc_ref(v_inst_822_);
lean_inc(v_toBind_820_);
lean_inc(v_inst_819_);
v___f_832_ = lean_alloc_closure((void*)(l_Lean_Elab_Tactic_Do_SplitInfo_withAbstract___redArg___lam__26___boxed), 17, 15);
lean_closure_set(v___f_832_, 0, v_toMatcherInfo_816_);
lean_closure_set(v___f_832_, 1, v_matcherName_815_);
lean_closure_set(v___f_832_, 2, v_matcherLevels_829_);
lean_closure_set(v___f_832_, 3, v_k_817_);
lean_closure_set(v___f_832_, 4, v___x_818_);
lean_closure_set(v___f_832_, 5, v_inst_819_);
lean_closure_set(v___f_832_, 6, v_toBind_820_);
lean_closure_set(v___f_832_, 7, v___f_821_);
lean_closure_set(v___f_832_, 8, v_inst_822_);
lean_closure_set(v___f_832_, 9, v_inst_823_);
lean_closure_set(v___f_832_, 10, v_matcher_831_);
lean_closure_set(v___f_832_, 11, v_alts_824_);
lean_closure_set(v___f_832_, 12, v_discrs_825_);
lean_closure_set(v___f_832_, 13, v___x_826_);
lean_closure_set(v___f_832_, 14, v___f_827_);
v___f_833_ = lean_alloc_closure((void*)(l_Lean_Elab_Tactic_Do_SplitInfo_withAbstract___redArg___lam__27___boxed), 5, 4);
lean_closure_set(v___f_833_, 0, v_params_828_);
lean_closure_set(v___f_833_, 1, v_inst_822_);
lean_closure_set(v___f_833_, 2, v_inst_823_);
lean_closure_set(v___f_833_, 3, v___f_832_);
v___x_834_ = lean_alloc_closure((void*)(l_Lean_Meta_inferType___boxed), 6, 1);
lean_closure_set(v___x_834_, 0, v_matcher_831_);
v___x_835_ = lean_apply_2(v_inst_819_, lean_box(0), v___x_834_);
v___x_836_ = lean_apply_4(v_toBind_820_, lean_box(0), lean_box(0), v___x_835_, v___f_833_);
return v___x_836_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_Do_SplitInfo_withAbstract___redArg___lam__29(lean_object* v_matcherLevels_837_, lean_object* v___x_838_, lean_object* v___f_839_, lean_object* v_toMatcherInfo_840_, lean_object* v_resTy_841_, lean_object* v___y_842_, lean_object* v___y_843_, lean_object* v___y_844_, lean_object* v___y_845_){
_start:
{
size_t v_sz_847_; size_t v___x_848_; lean_object* v___x_1315__overap_849_; lean_object* v___x_850_; 
v_sz_847_ = lean_array_size(v_matcherLevels_837_);
v___x_848_ = ((size_t)0ULL);
v___x_1315__overap_849_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map(lean_box(0), lean_box(0), lean_box(0), v___x_838_, v___f_839_, v_sz_847_, v___x_848_, v_matcherLevels_837_);
lean_inc(v___y_845_);
lean_inc_ref(v___y_844_);
lean_inc(v___y_843_);
lean_inc_ref(v___y_842_);
v___x_850_ = lean_apply_5(v___x_1315__overap_849_, v___y_842_, v___y_843_, v___y_844_, v___y_845_, lean_box(0));
if (lean_ptr_tag(v___x_850_) == 0)
{
lean_object* v_uElimPos_x3f_851_; 
v_uElimPos_x3f_851_ = lean_ctor_get(v_toMatcherInfo_840_, 3);
if (!lean_is_scalar(v_uElimPos_x3f_851_))
{
lean_object* v_a_852_; lean_object* v_val_853_; lean_object* v___y_854_; uint8_t v___y_855_; 
v_a_852_ = lean_ctor_get(v___x_850_, 0);
lean_inc(v_a_852_);
lean_dec_ref_known(v___x_850_, 1);
v_val_853_ = lean_ctor_get(v_uElimPos_x3f_851_, 0);
{
struct lean_results_1 _res = l_Lean_Meta_getLevel(v_resTy_841_, v___y_842_, v___y_843_, v___y_844_, v___y_845_);
v___y_854_ = _res.v0;
v___y_855_ = _res.v1;
}
lean_dec(v___y_845_);
lean_dec_ref(v___y_844_);
lean_dec(v___y_843_);
lean_dec_ref(v___y_842_);
if (v___y_855_ == 0)
{
lean_object* v___x_856_; lean_object* v___x_857_; uint8_t v_tag_858_; 
v___x_856_ = l_Lean_Level_normalize(v___y_854_);
lean_dec(v___y_854_);
v___x_857_ = lean_array_set(v_a_852_, v_val_853_, v___x_856_);
v_tag_858_ = 0;
struct lean_results_1 _res = {v___x_857_, v_tag_858_};
return _res;
}
else
{
uint8_t v_tag_859_; 
lean_dec(v_a_852_);
v_tag_859_ = 1;
struct lean_results_1 _res = {v___y_854_, v_tag_859_};
return _res;
}
}
else
{
lean_dec(v___y_845_);
lean_dec_ref(v___y_844_);
lean_dec(v___y_843_);
lean_dec_ref(v___y_842_);
lean_dec_ref(v_resTy_841_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_850_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_850_);
lean_dec_ref(v___x_850_);
return _res;
}
}
else
{
lean_dec(v___y_845_);
lean_dec_ref(v___y_844_);
lean_dec(v___y_843_);
lean_dec_ref(v___y_842_);
lean_dec_ref(v_resTy_841_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_850_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_850_);
lean_dec_ref(v___x_850_);
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Do_SplitInfo_withAbstract___redArg___lam__29___boxed(lean_object* v_matcherLevels_860_, lean_object* v___x_861_, lean_object* v___f_862_, lean_object* v_toMatcherInfo_863_, lean_object* v_resTy_864_, lean_object* v___y_865_, lean_object* v___y_866_, lean_object* v___y_867_, lean_object* v___y_868_, lean_object* v___y_869_){
_start:
{
lean_object* v_res_870_; 
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_Do_SplitInfo_withAbstract___redArg___lam__29(v_matcherLevels_860_, v___x_861_, v___f_862_, v_toMatcherInfo_863_, v_resTy_864_, v___y_865_, v___y_866_, v___y_867_, v___y_868_);
v_res_870_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_870_, 0, _res.v0);
}
lean_dec_ref(v_toMatcherInfo_863_);
return v_res_870_;
}
}
static lean_object* _init_l_Lean_Elab_Tactic_Do_SplitInfo_withAbstract___redArg___closed__0(void){
_start:
{
lean_object* v___x_871_; 
v___x_871_ = l_instMonadEIO___redArg();
return v___x_871_;
}
}
static lean_object* _init_l_Lean_Elab_Tactic_Do_SplitInfo_withAbstract___redArg___closed__1(void){
_start:
{
lean_object* v___x_872_; lean_object* v___x_873_; 
v___x_872_ = lean_obj_once(&l_Lean_Elab_Tactic_Do_SplitInfo_withAbstract___redArg___closed__0, &l_Lean_Elab_Tactic_Do_SplitInfo_withAbstract___redArg___closed__0_once, _init_l_Lean_Elab_Tactic_Do_SplitInfo_withAbstract___redArg___closed__0);
v___x_873_ = l_StateRefT_x27_instMonad___redArg(v___x_872_);
return v___x_873_;
}
}
static lean_object* _init_l_Lean_Elab_Tactic_Do_SplitInfo_withAbstract___redArg___closed__8(void){
_start:
{
lean_object* v___x_881_; lean_object* v___x_882_; 
v___x_881_ = lean_unsigned_to_nat(0u);
v___x_882_ = l_Lean_Level_ofNat(v___x_881_);
return v___x_882_;
}
}
static lean_object* _init_l_Lean_Elab_Tactic_Do_SplitInfo_withAbstract___redArg___closed__9(void){
_start:
{
lean_object* v___x_883_; lean_object* v___x_884_; 
v___x_883_ = lean_obj_once(&l_Lean_Elab_Tactic_Do_SplitInfo_withAbstract___redArg___closed__8, &l_Lean_Elab_Tactic_Do_SplitInfo_withAbstract___redArg___closed__8_once, _init_l_Lean_Elab_Tactic_Do_SplitInfo_withAbstract___redArg___closed__8);
v___x_884_ = l_Lean_mkSort(v___x_883_);
return v___x_884_;
}
}
static lean_object* _init_l_Lean_Elab_Tactic_Do_SplitInfo_withAbstract___redArg___closed__12(void){
_start:
{
lean_object* v___x_888_; lean_object* v___x_889_; lean_object* v___x_890_; 
v___x_888_ = lean_box(0);
v___x_889_ = ((lean_object*)(l_Lean_Elab_Tactic_Do_SplitInfo_withAbstract___redArg___closed__11));
v___x_890_ = l_Lean_mkConst(v___x_889_, v___x_888_);
return v___x_890_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Do_SplitInfo_withAbstract___redArg(lean_object* v_inst_893_, lean_object* v_inst_894_, lean_object* v_inst_895_, lean_object* v_info_896_, lean_object* v_resTy_897_, lean_object* v_k_898_){
_start:
{
lean_object* v___x_899_; lean_object* v_toApplicative_900_; lean_object* v_toFunctor_901_; lean_object* v_toSeq_902_; lean_object* v_toSeqLeft_903_; lean_object* v_toSeqRight_904_; lean_object* v___f_905_; lean_object* v___f_906_; lean_object* v___f_907_; lean_object* v___f_908_; lean_object* v___x_909_; lean_object* v___f_910_; lean_object* v___f_911_; lean_object* v___f_912_; lean_object* v___x_913_; lean_object* v___x_914_; lean_object* v___x_915_; lean_object* v_toApplicative_916_; lean_object* v___x_918_; uint8_t v_isShared_919_; uint8_t v_isSharedCheck_990_; 
v___x_899_ = lean_obj_once(&l_Lean_Elab_Tactic_Do_SplitInfo_withAbstract___redArg___closed__1, &l_Lean_Elab_Tactic_Do_SplitInfo_withAbstract___redArg___closed__1_once, _init_l_Lean_Elab_Tactic_Do_SplitInfo_withAbstract___redArg___closed__1);
v_toApplicative_900_ = lean_ctor_get(v___x_899_, 0);
v_toFunctor_901_ = lean_ctor_get(v_toApplicative_900_, 0);
v_toSeq_902_ = lean_ctor_get(v_toApplicative_900_, 2);
v_toSeqLeft_903_ = lean_ctor_get(v_toApplicative_900_, 3);
v_toSeqRight_904_ = lean_ctor_get(v_toApplicative_900_, 4);
v___f_905_ = ((lean_object*)(l_Lean_Elab_Tactic_Do_SplitInfo_withAbstract___redArg___closed__2));
v___f_906_ = ((lean_object*)(l_Lean_Elab_Tactic_Do_SplitInfo_withAbstract___redArg___closed__3));
lean_inc_ref_n(v_toFunctor_901_, 2);
v___f_907_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__0), 6, 1);
lean_closure_set(v___f_907_, 0, v_toFunctor_901_);
v___f_908_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_908_, 0, v_toFunctor_901_);
v___x_909_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_909_, 0, v___f_907_);
lean_ctor_set(v___x_909_, 1, v___f_908_);
lean_inc(v_toSeqRight_904_);
v___f_910_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_910_, 0, v_toSeqRight_904_);
lean_inc(v_toSeqLeft_903_);
v___f_911_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__3), 6, 1);
lean_closure_set(v___f_911_, 0, v_toSeqLeft_903_);
lean_inc(v_toSeq_902_);
v___f_912_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__4), 6, 1);
lean_closure_set(v___f_912_, 0, v_toSeq_902_);
v___x_913_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_913_, 0, v___x_909_);
lean_ctor_set(v___x_913_, 1, v___f_905_);
lean_ctor_set(v___x_913_, 2, v___f_912_);
lean_ctor_set(v___x_913_, 3, v___f_911_);
lean_ctor_set(v___x_913_, 4, v___f_910_);
v___x_914_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_914_, 0, v___x_913_);
lean_ctor_set(v___x_914_, 1, v___f_906_);
v___x_915_ = l_StateRefT_x27_instMonad___redArg(v___x_914_);
v_toApplicative_916_ = lean_ctor_get(v___x_915_, 0);
v_isSharedCheck_990_ = !lean_is_exclusive(v___x_915_);
if (v_isSharedCheck_990_ == 0)
{
lean_object* v_unused_991_; 
v_unused_991_ = lean_ctor_get(v___x_915_, 1);
lean_dec(v_unused_991_);
v___x_918_ = v___x_915_;
v_isShared_919_ = v_isSharedCheck_990_;
goto v_resetjp_917_;
}
else
{
lean_inc(v_toApplicative_916_);
lean_dec(v___x_915_);
v___x_918_ = lean_box(0);
v_isShared_919_ = v_isSharedCheck_990_;
goto v_resetjp_917_;
}
v_resetjp_917_:
{
lean_object* v_toFunctor_920_; lean_object* v_toSeq_921_; lean_object* v_toSeqLeft_922_; lean_object* v_toSeqRight_923_; lean_object* v___x_925_; uint8_t v_isShared_926_; uint8_t v_isSharedCheck_988_; 
v_toFunctor_920_ = lean_ctor_get(v_toApplicative_916_, 0);
v_toSeq_921_ = lean_ctor_get(v_toApplicative_916_, 2);
v_toSeqLeft_922_ = lean_ctor_get(v_toApplicative_916_, 3);
v_toSeqRight_923_ = lean_ctor_get(v_toApplicative_916_, 4);
v_isSharedCheck_988_ = !lean_is_exclusive(v_toApplicative_916_);
if (v_isSharedCheck_988_ == 0)
{
lean_object* v_unused_989_; 
v_unused_989_ = lean_ctor_get(v_toApplicative_916_, 1);
lean_dec(v_unused_989_);
v___x_925_ = v_toApplicative_916_;
v_isShared_926_ = v_isSharedCheck_988_;
goto v_resetjp_924_;
}
else
{
lean_inc(v_toSeqRight_923_);
lean_inc(v_toSeqLeft_922_);
lean_inc(v_toSeq_921_);
lean_inc(v_toFunctor_920_);
lean_dec(v_toApplicative_916_);
v___x_925_ = lean_box(0);
v_isShared_926_ = v_isSharedCheck_988_;
goto v_resetjp_924_;
}
v_resetjp_924_:
{
lean_object* v___f_927_; lean_object* v___f_928_; lean_object* v___f_929_; lean_object* v___f_930_; lean_object* v___x_931_; lean_object* v___f_932_; lean_object* v___f_933_; lean_object* v___f_934_; lean_object* v___x_936_; 
v___f_927_ = ((lean_object*)(l_Lean_Elab_Tactic_Do_SplitInfo_withAbstract___redArg___closed__4));
v___f_928_ = ((lean_object*)(l_Lean_Elab_Tactic_Do_SplitInfo_withAbstract___redArg___closed__5));
lean_inc_ref(v_toFunctor_920_);
v___f_929_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__0), 6, 1);
lean_closure_set(v___f_929_, 0, v_toFunctor_920_);
v___f_930_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_930_, 0, v_toFunctor_920_);
v___x_931_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_931_, 0, v___f_929_);
lean_ctor_set(v___x_931_, 1, v___f_930_);
v___f_932_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_932_, 0, v_toSeqRight_923_);
v___f_933_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__3), 6, 1);
lean_closure_set(v___f_933_, 0, v_toSeqLeft_922_);
v___f_934_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__4), 6, 1);
lean_closure_set(v___f_934_, 0, v_toSeq_921_);
if (v_isShared_926_ == 0)
{
lean_ctor_set(v___x_925_, 4, v___f_932_);
lean_ctor_set(v___x_925_, 3, v___f_933_);
lean_ctor_set(v___x_925_, 2, v___f_934_);
lean_ctor_set(v___x_925_, 1, v___f_927_);
lean_ctor_set(v___x_925_, 0, v___x_931_);
v___x_936_ = v___x_925_;
goto v_reusejp_935_;
}
else
{
lean_object* v_reuseFailAlloc_987_; 
v_reuseFailAlloc_987_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_987_, 0, v___x_931_);
lean_ctor_set(v_reuseFailAlloc_987_, 1, v___f_927_);
lean_ctor_set(v_reuseFailAlloc_987_, 2, v___f_934_);
lean_ctor_set(v_reuseFailAlloc_987_, 3, v___f_933_);
lean_ctor_set(v_reuseFailAlloc_987_, 4, v___f_932_);
v___x_936_ = v_reuseFailAlloc_987_;
goto v_reusejp_935_;
}
v_reusejp_935_:
{
lean_object* v___x_938_; 
if (v_isShared_919_ == 0)
{
lean_ctor_set(v___x_918_, 1, v___f_928_);
lean_ctor_set(v___x_918_, 0, v___x_936_);
v___x_938_ = v___x_918_;
goto v_reusejp_937_;
}
else
{
lean_object* v_reuseFailAlloc_986_; 
v_reuseFailAlloc_986_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_986_, 0, v___x_936_);
lean_ctor_set(v_reuseFailAlloc_986_, 1, v___f_928_);
v___x_938_ = v_reuseFailAlloc_986_;
goto v_reusejp_937_;
}
v_reusejp_937_:
{
lean_object* v_toApplicative_939_; lean_object* v_toFunctor_940_; lean_object* v_toSeq_941_; lean_object* v_toSeqLeft_942_; lean_object* v_toSeqRight_943_; lean_object* v___f_944_; lean_object* v___f_945_; lean_object* v___x_946_; lean_object* v___f_947_; lean_object* v___f_948_; lean_object* v___f_949_; lean_object* v___x_950_; lean_object* v___x_951_; lean_object* v___x_952_; lean_object* v___x_953_; lean_object* v___x_954_; 
v_toApplicative_939_ = lean_ctor_get(v___x_899_, 0);
v_toFunctor_940_ = lean_ctor_get(v_toApplicative_939_, 0);
v_toSeq_941_ = lean_ctor_get(v_toApplicative_939_, 2);
v_toSeqLeft_942_ = lean_ctor_get(v_toApplicative_939_, 3);
v_toSeqRight_943_ = lean_ctor_get(v_toApplicative_939_, 4);
lean_inc_ref_n(v_toFunctor_940_, 2);
v___f_944_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__0), 6, 1);
lean_closure_set(v___f_944_, 0, v_toFunctor_940_);
v___f_945_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_945_, 0, v_toFunctor_940_);
v___x_946_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_946_, 0, v___f_944_);
lean_ctor_set(v___x_946_, 1, v___f_945_);
lean_inc(v_toSeqRight_943_);
v___f_947_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_947_, 0, v_toSeqRight_943_);
lean_inc(v_toSeqLeft_942_);
v___f_948_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__3), 6, 1);
lean_closure_set(v___f_948_, 0, v_toSeqLeft_942_);
lean_inc(v_toSeq_941_);
v___f_949_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__4), 6, 1);
lean_closure_set(v___f_949_, 0, v_toSeq_941_);
v___x_950_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_950_, 0, v___x_946_);
lean_ctor_set(v___x_950_, 1, v___f_905_);
lean_ctor_set(v___x_950_, 2, v___f_949_);
lean_ctor_set(v___x_950_, 3, v___f_948_);
lean_ctor_set(v___x_950_, 4, v___f_947_);
v___x_951_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_951_, 0, v___x_950_);
lean_ctor_set(v___x_951_, 1, v___f_906_);
v___x_952_ = l_StateRefT_x27_instMonad___redArg(v___x_951_);
v___x_953_ = lean_alloc_closure((void*)(l_ReaderT_pure___boxed), 6, 3);
lean_closure_set(v___x_953_, 0, lean_box(0));
lean_closure_set(v___x_953_, 1, lean_box(0));
lean_closure_set(v___x_953_, 2, v___x_952_);
v___x_954_ = l_instMonadControlTOfPure___redArg(v___x_953_);
switch(lean_ptr_tag(v_info_896_))
{
case 0:
{
lean_object* v_toBind_955_; lean_object* v___f_956_; lean_object* v___x_957_; lean_object* v___x_958_; lean_object* v___x_959_; 
lean_dec_ref_known(v_info_896_, 1);
lean_dec_ref(v___x_954_);
lean_dec_ref(v___x_938_);
v_toBind_955_ = lean_ctor_get(v_inst_895_, 1);
lean_inc_ref(v_inst_895_);
lean_inc_ref(v_inst_894_);
lean_inc(v_toBind_955_);
v___f_956_ = lean_alloc_closure((void*)(l_Lean_Elab_Tactic_Do_SplitInfo_withAbstract___redArg___lam__4), 7, 6);
lean_closure_set(v___f_956_, 0, v_resTy_897_);
lean_closure_set(v___f_956_, 1, v_k_898_);
lean_closure_set(v___f_956_, 2, v_inst_893_);
lean_closure_set(v___f_956_, 3, v_toBind_955_);
lean_closure_set(v___f_956_, 4, v_inst_894_);
lean_closure_set(v___f_956_, 5, v_inst_895_);
v___x_957_ = ((lean_object*)(l_Lean_Elab_Tactic_Do_SplitInfo_withAbstract___redArg___closed__7));
v___x_958_ = lean_obj_once(&l_Lean_Elab_Tactic_Do_SplitInfo_withAbstract___redArg___closed__9, &l_Lean_Elab_Tactic_Do_SplitInfo_withAbstract___redArg___closed__9_once, _init_l_Lean_Elab_Tactic_Do_SplitInfo_withAbstract___redArg___closed__9);
v___x_959_ = l_Lean_Meta_withLocalDeclD___redArg(v_inst_894_, v_inst_895_, v___x_957_, v___x_958_, v___f_956_);
return v___x_959_;
}
case 1:
{
lean_object* v_toBind_960_; lean_object* v___f_961_; lean_object* v___x_962_; lean_object* v___x_963_; lean_object* v___x_964_; 
lean_dec_ref_known(v_info_896_, 1);
lean_dec_ref(v___x_954_);
lean_dec_ref(v___x_938_);
v_toBind_960_ = lean_ctor_get(v_inst_895_, 1);
lean_inc_ref(v_inst_895_);
lean_inc_ref(v_inst_894_);
lean_inc(v_toBind_960_);
v___f_961_ = lean_alloc_closure((void*)(l_Lean_Elab_Tactic_Do_SplitInfo_withAbstract___redArg___lam__13), 7, 6);
lean_closure_set(v___f_961_, 0, v_resTy_897_);
lean_closure_set(v___f_961_, 1, v_k_898_);
lean_closure_set(v___f_961_, 2, v_inst_893_);
lean_closure_set(v___f_961_, 3, v_toBind_960_);
lean_closure_set(v___f_961_, 4, v_inst_894_);
lean_closure_set(v___f_961_, 5, v_inst_895_);
v___x_962_ = ((lean_object*)(l_Lean_Elab_Tactic_Do_SplitInfo_withAbstract___redArg___closed__7));
v___x_963_ = lean_obj_once(&l_Lean_Elab_Tactic_Do_SplitInfo_withAbstract___redArg___closed__9, &l_Lean_Elab_Tactic_Do_SplitInfo_withAbstract___redArg___closed__9_once, _init_l_Lean_Elab_Tactic_Do_SplitInfo_withAbstract___redArg___closed__9);
v___x_964_ = l_Lean_Meta_withLocalDeclD___redArg(v_inst_894_, v_inst_895_, v___x_962_, v___x_963_, v___f_961_);
return v___x_964_;
}
case 2:
{
lean_object* v_toBind_965_; lean_object* v___x_966_; lean_object* v___x_967_; lean_object* v___f_968_; lean_object* v___x_969_; lean_object* v___x_970_; 
lean_dec_ref_known(v_info_896_, 1);
lean_dec_ref(v___x_954_);
lean_dec_ref(v___x_938_);
v_toBind_965_ = lean_ctor_get(v_inst_895_, 1);
v___x_966_ = ((lean_object*)(l_Lean_Elab_Tactic_Do_SplitInfo_withAbstract___redArg___closed__7));
v___x_967_ = lean_box(0);
lean_inc_ref(v_inst_895_);
lean_inc_ref(v_inst_894_);
lean_inc(v_toBind_965_);
v___f_968_ = lean_alloc_closure((void*)(l_Lean_Elab_Tactic_Do_SplitInfo_withAbstract___redArg___lam__17), 8, 7);
lean_closure_set(v___f_968_, 0, v___x_967_);
lean_closure_set(v___f_968_, 1, v_resTy_897_);
lean_closure_set(v___f_968_, 2, v_k_898_);
lean_closure_set(v___f_968_, 3, v_inst_893_);
lean_closure_set(v___f_968_, 4, v_toBind_965_);
lean_closure_set(v___f_968_, 5, v_inst_894_);
lean_closure_set(v___f_968_, 6, v_inst_895_);
v___x_969_ = lean_obj_once(&l_Lean_Elab_Tactic_Do_SplitInfo_withAbstract___redArg___closed__12, &l_Lean_Elab_Tactic_Do_SplitInfo_withAbstract___redArg___closed__12_once, _init_l_Lean_Elab_Tactic_Do_SplitInfo_withAbstract___redArg___closed__12);
v___x_970_ = l_Lean_Meta_withLocalDeclD___redArg(v_inst_894_, v_inst_895_, v___x_966_, v___x_969_, v___f_968_);
return v___x_970_;
}
case 3:
{
lean_object* v_matcherApp_971_; lean_object* v_toBind_972_; lean_object* v_toMatcherInfo_973_; lean_object* v_matcherName_974_; lean_object* v_matcherLevels_975_; lean_object* v_params_976_; lean_object* v_discrs_977_; lean_object* v_alts_978_; lean_object* v___f_979_; lean_object* v___f_980_; lean_object* v___f_981_; lean_object* v___f_982_; lean_object* v___f_983_; lean_object* v___x_984_; lean_object* v___x_985_; 
v_matcherApp_971_ = lean_ctor_get(v_info_896_, 0);
lean_inc_ref(v_matcherApp_971_);
lean_dec_ref_known(v_info_896_, 1);
v_toBind_972_ = lean_ctor_get(v_inst_895_, 1);
lean_inc_n(v_toBind_972_, 2);
v_toMatcherInfo_973_ = lean_ctor_get(v_matcherApp_971_, 0);
lean_inc_ref_n(v_toMatcherInfo_973_, 2);
v_matcherName_974_ = lean_ctor_get(v_matcherApp_971_, 1);
lean_inc(v_matcherName_974_);
v_matcherLevels_975_ = lean_ctor_get(v_matcherApp_971_, 2);
lean_inc_ref(v_matcherLevels_975_);
v_params_976_ = lean_ctor_get(v_matcherApp_971_, 3);
lean_inc_ref(v_params_976_);
v_discrs_977_ = lean_ctor_get(v_matcherApp_971_, 5);
lean_inc_ref(v_discrs_977_);
v_alts_978_ = lean_ctor_get(v_matcherApp_971_, 6);
lean_inc_ref(v_alts_978_);
lean_dec_ref(v_matcherApp_971_);
lean_inc_ref(v_resTy_897_);
v___f_979_ = lean_alloc_closure((void*)(l_Lean_Elab_Tactic_Do_SplitInfo_withAbstract___redArg___lam__18___boxed), 8, 1);
lean_closure_set(v___f_979_, 0, v_resTy_897_);
v___f_980_ = ((lean_object*)(l_Lean_Elab_Tactic_Do_SplitInfo_withAbstract___redArg___closed__13));
v___f_981_ = ((lean_object*)(l_Lean_Elab_Tactic_Do_SplitInfo_withAbstract___redArg___closed__14));
lean_inc(v_inst_893_);
lean_inc_ref(v___x_938_);
v___f_982_ = lean_alloc_closure((void*)(l_Lean_Elab_Tactic_Do_SplitInfo_withAbstract___redArg___lam__28), 15, 14);
lean_closure_set(v___f_982_, 0, v_matcherName_974_);
lean_closure_set(v___f_982_, 1, v_toMatcherInfo_973_);
lean_closure_set(v___f_982_, 2, v_k_898_);
lean_closure_set(v___f_982_, 3, v___x_938_);
lean_closure_set(v___f_982_, 4, v_inst_893_);
lean_closure_set(v___f_982_, 5, v_toBind_972_);
lean_closure_set(v___f_982_, 6, v___f_980_);
lean_closure_set(v___f_982_, 7, v_inst_894_);
lean_closure_set(v___f_982_, 8, v_inst_895_);
lean_closure_set(v___f_982_, 9, v_alts_978_);
lean_closure_set(v___f_982_, 10, v_discrs_977_);
lean_closure_set(v___f_982_, 11, v___x_954_);
lean_closure_set(v___f_982_, 12, v___f_979_);
lean_closure_set(v___f_982_, 13, v_params_976_);
v___f_983_ = lean_alloc_closure((void*)(l_Lean_Elab_Tactic_Do_SplitInfo_withAbstract___redArg___lam__29___boxed), 10, 5);
lean_closure_set(v___f_983_, 0, v_matcherLevels_975_);
lean_closure_set(v___f_983_, 1, v___x_938_);
lean_closure_set(v___f_983_, 2, v___f_981_);
lean_closure_set(v___f_983_, 3, v_toMatcherInfo_973_);
lean_closure_set(v___f_983_, 4, v_resTy_897_);
v___x_984_ = lean_apply_2(v_inst_893_, lean_box(0), v___f_983_);
v___x_985_ = lean_apply_4(v_toBind_972_, lean_box(0), lean_box(0), v___x_984_, v___f_982_);
return v___x_985_;
}
default: LEAN_UNREACHABLE();
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Do_SplitInfo_withAbstract(lean_object* v_n_992_, lean_object* v_00_u03b1_993_, lean_object* v_inst_994_, lean_object* v_inst_995_, lean_object* v_inst_996_, lean_object* v_inst_997_, lean_object* v_info_998_, lean_object* v_resTy_999_, lean_object* v_k_1000_){
_start:
{
lean_object* v___x_1001_; 
v___x_1001_ = l_Lean_Elab_Tactic_Do_SplitInfo_withAbstract___redArg(v_inst_994_, v_inst_995_, v_inst_996_, v_info_998_, v_resTy_999_, v_k_1000_);
return v___x_1001_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Do_SplitInfo_withAbstract___boxed(lean_object* v_n_1002_, lean_object* v_00_u03b1_1003_, lean_object* v_inst_1004_, lean_object* v_inst_1005_, lean_object* v_inst_1006_, lean_object* v_inst_1007_, lean_object* v_info_1008_, lean_object* v_resTy_1009_, lean_object* v_k_1010_){
_start:
{
lean_object* v_res_1011_; 
v_res_1011_ = l_Lean_Elab_Tactic_Do_SplitInfo_withAbstract(v_n_1002_, v_00_u03b1_1003_, v_inst_1004_, v_inst_1005_, v_inst_1006_, v_inst_1007_, v_info_1008_, v_resTy_1009_, v_k_1010_);
lean_dec(v_inst_1007_);
return v_res_1011_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Do_SplitInfo_splitWith___redArg___lam__0(lean_object* v_u_1012_, lean_object* v_resTy_1013_, lean_object* v_c_1014_, lean_object* v_h_1015_, lean_object* v_t_1016_, lean_object* v_toPure_1017_, lean_object* v_e_1018_){
_start:
{
lean_object* v___x_1019_; lean_object* v___x_1020_; lean_object* v___x_1021_; lean_object* v___x_1022_; lean_object* v___x_1023_; lean_object* v___x_1024_; 
v___x_1019_ = ((lean_object*)(l_Lean_Elab_Tactic_Do_SplitInfo_splitterName___closed__1));
v___x_1020_ = lean_box(0);
v___x_1021_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1021_, 0, v_u_1012_);
lean_ctor_set(v___x_1021_, 1, v___x_1020_);
v___x_1022_ = l_Lean_mkConst(v___x_1019_, v___x_1021_);
v___x_1023_ = l_Lean_mkApp5(v___x_1022_, v_resTy_1013_, v_c_1014_, v_h_1015_, v_t_1016_, v_e_1018_);
v___x_1024_ = lean_apply_2(v_toPure_1017_, lean_box(0), v___x_1023_);
return v___x_1024_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Do_SplitInfo_splitWith___redArg___lam__1(lean_object* v_u_1028_, lean_object* v_resTy_1029_, lean_object* v_c_1030_, lean_object* v_h_1031_, lean_object* v_toPure_1032_, lean_object* v_onAlt_1033_, lean_object* v___x_1034_, lean_object* v___x_1035_, lean_object* v_toBind_1036_, lean_object* v_t_1037_){
_start:
{
lean_object* v___f_1038_; lean_object* v___x_1039_; lean_object* v___x_1040_; lean_object* v___x_1041_; 
lean_inc_ref(v_resTy_1029_);
v___f_1038_ = lean_alloc_closure((void*)(l_Lean_Elab_Tactic_Do_SplitInfo_splitWith___redArg___lam__0), 7, 6);
lean_closure_set(v___f_1038_, 0, v_u_1028_);
lean_closure_set(v___f_1038_, 1, v_resTy_1029_);
lean_closure_set(v___f_1038_, 2, v_c_1030_);
lean_closure_set(v___f_1038_, 3, v_h_1031_);
lean_closure_set(v___f_1038_, 4, v_t_1037_);
lean_closure_set(v___f_1038_, 5, v_toPure_1032_);
v___x_1039_ = ((lean_object*)(l_Lean_Elab_Tactic_Do_SplitInfo_splitWith___redArg___lam__1___closed__1));
v___x_1040_ = lean_apply_4(v_onAlt_1033_, v___x_1039_, v_resTy_1029_, v___x_1034_, v___x_1035_);
v___x_1041_ = lean_apply_4(v_toBind_1036_, lean_box(0), lean_box(0), v___x_1040_, v___f_1038_);
return v___x_1041_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Do_SplitInfo_splitWith___redArg___lam__2(lean_object* v___x_1042_, uint8_t v_useSplitter_1043_, lean_object* v_inst_1044_, lean_object* v_____do__lift_1045_){
_start:
{
uint8_t v___x_1046_; uint8_t v___x_1047_; lean_object* v___x_1048_; lean_object* v___x_1049_; lean_object* v___x_1050_; lean_object* v___x_1051_; lean_object* v___x_1052_; lean_object* v___x_1053_; lean_object* v___x_1054_; 
v___x_1046_ = 0;
v___x_1047_ = 1;
v___x_1048_ = lean_box(v___x_1046_);
v___x_1049_ = lean_box(v_useSplitter_1043_);
v___x_1050_ = lean_box(v___x_1046_);
v___x_1051_ = lean_box(v_useSplitter_1043_);
v___x_1052_ = lean_box(v___x_1047_);
v___x_1053_ = lean_alloc_closure((void*)(l_Lean_Meta_mkLambdaFVars___boxed), 12, 7);
lean_closure_set(v___x_1053_, 0, v___x_1042_);
lean_closure_set(v___x_1053_, 1, v_____do__lift_1045_);
lean_closure_set(v___x_1053_, 2, v___x_1048_);
lean_closure_set(v___x_1053_, 3, v___x_1049_);
lean_closure_set(v___x_1053_, 4, v___x_1050_);
lean_closure_set(v___x_1053_, 5, v___x_1051_);
lean_closure_set(v___x_1053_, 6, v___x_1052_);
v___x_1054_ = lean_apply_2(v_inst_1044_, lean_box(0), v___x_1053_);
return v___x_1054_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Do_SplitInfo_splitWith___redArg___lam__2___boxed(lean_object* v___x_1055_, lean_object* v_useSplitter_1056_, lean_object* v_inst_1057_, lean_object* v_____do__lift_1058_){
_start:
{
uint8_t v_useSplitter_boxed_1059_; lean_object* v_res_1060_; 
v_useSplitter_boxed_1059_ = lean_unbox(v_useSplitter_1056_);
v_res_1060_ = l_Lean_Elab_Tactic_Do_SplitInfo_splitWith___redArg___lam__2(v___x_1055_, v_useSplitter_boxed_1059_, v_inst_1057_, v_____do__lift_1058_);
return v_res_1060_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Do_SplitInfo_splitWith___redArg___lam__3(lean_object* v___x_1064_, uint8_t v_useSplitter_1065_, lean_object* v_inst_1066_, lean_object* v_onAlt_1067_, lean_object* v_resTy_1068_, lean_object* v_toBind_1069_, lean_object* v_h_1070_){
_start:
{
lean_object* v___x_1071_; lean_object* v___x_1072_; lean_object* v___x_1073_; lean_object* v___x_1074_; lean_object* v___x_1075_; lean_object* v___x_1076_; lean_object* v___f_1077_; lean_object* v___x_1078_; lean_object* v___x_1079_; lean_object* v___x_1080_; 
v___x_1071_ = ((lean_object*)(l_Lean_Elab_Tactic_Do_SplitInfo_splitWith___redArg___lam__3___closed__1));
v___x_1072_ = lean_unsigned_to_nat(0u);
v___x_1073_ = ((lean_object*)(l_Lean_Elab_Tactic_Do_SplitInfo_extraArgs___closed__0));
v___x_1074_ = lean_mk_empty_array_with_capacity(v___x_1064_);
v___x_1075_ = lean_array_push(v___x_1074_, v_h_1070_);
v___x_1076_ = lean_box(v_useSplitter_1065_);
lean_inc_ref(v___x_1075_);
v___f_1077_ = lean_alloc_closure((void*)(l_Lean_Elab_Tactic_Do_SplitInfo_splitWith___redArg___lam__2___boxed), 4, 3);
lean_closure_set(v___f_1077_, 0, v___x_1075_);
lean_closure_set(v___f_1077_, 1, v___x_1076_);
lean_closure_set(v___f_1077_, 2, v_inst_1066_);
v___x_1078_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_1078_, 0, v___x_1073_);
lean_ctor_set(v___x_1078_, 1, v___x_1075_);
lean_ctor_set(v___x_1078_, 2, v___x_1073_);
lean_ctor_set(v___x_1078_, 3, v___x_1073_);
lean_ctor_set(v___x_1078_, 4, v___x_1073_);
v___x_1079_ = lean_apply_4(v_onAlt_1067_, v___x_1071_, v_resTy_1068_, v___x_1072_, v___x_1078_);
v___x_1080_ = lean_apply_4(v_toBind_1069_, lean_box(0), lean_box(0), v___x_1079_, v___f_1077_);
return v___x_1080_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Do_SplitInfo_splitWith___redArg___lam__3___boxed(lean_object* v___x_1081_, lean_object* v_useSplitter_1082_, lean_object* v_inst_1083_, lean_object* v_onAlt_1084_, lean_object* v_resTy_1085_, lean_object* v_toBind_1086_, lean_object* v_h_1087_){
_start:
{
uint8_t v_useSplitter_boxed_1088_; lean_object* v_res_1089_; 
v_useSplitter_boxed_1088_ = lean_unbox(v_useSplitter_1082_);
v_res_1089_ = l_Lean_Elab_Tactic_Do_SplitInfo_splitWith___redArg___lam__3(v___x_1081_, v_useSplitter_boxed_1088_, v_inst_1083_, v_onAlt_1084_, v_resTy_1085_, v_toBind_1086_, v_h_1087_);
lean_dec(v___x_1081_);
return v_res_1089_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Do_SplitInfo_splitWith___redArg___lam__5(lean_object* v___x_1090_, uint8_t v_useSplitter_1091_, lean_object* v_inst_1092_, lean_object* v_onAlt_1093_, lean_object* v_resTy_1094_, lean_object* v_toBind_1095_, lean_object* v_h_1096_){
_start:
{
lean_object* v___x_1097_; lean_object* v___x_1098_; lean_object* v___x_1099_; lean_object* v___x_1100_; lean_object* v___x_1101_; lean_object* v___f_1102_; lean_object* v___x_1103_; lean_object* v___x_1104_; lean_object* v___x_1105_; 
v___x_1097_ = ((lean_object*)(l_Lean_Elab_Tactic_Do_SplitInfo_splitWith___redArg___lam__1___closed__1));
v___x_1098_ = ((lean_object*)(l_Lean_Elab_Tactic_Do_SplitInfo_extraArgs___closed__0));
v___x_1099_ = lean_mk_empty_array_with_capacity(v___x_1090_);
v___x_1100_ = lean_array_push(v___x_1099_, v_h_1096_);
v___x_1101_ = lean_box(v_useSplitter_1091_);
lean_inc_ref(v___x_1100_);
v___f_1102_ = lean_alloc_closure((void*)(l_Lean_Elab_Tactic_Do_SplitInfo_splitWith___redArg___lam__2___boxed), 4, 3);
lean_closure_set(v___f_1102_, 0, v___x_1100_);
lean_closure_set(v___f_1102_, 1, v___x_1101_);
lean_closure_set(v___f_1102_, 2, v_inst_1092_);
v___x_1103_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_1103_, 0, v___x_1098_);
lean_ctor_set(v___x_1103_, 1, v___x_1100_);
lean_ctor_set(v___x_1103_, 2, v___x_1098_);
lean_ctor_set(v___x_1103_, 3, v___x_1098_);
lean_ctor_set(v___x_1103_, 4, v___x_1098_);
v___x_1104_ = lean_apply_4(v_onAlt_1093_, v___x_1097_, v_resTy_1094_, v___x_1090_, v___x_1103_);
v___x_1105_ = lean_apply_4(v_toBind_1095_, lean_box(0), lean_box(0), v___x_1104_, v___f_1102_);
return v___x_1105_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Do_SplitInfo_splitWith___redArg___lam__5___boxed(lean_object* v___x_1106_, lean_object* v_useSplitter_1107_, lean_object* v_inst_1108_, lean_object* v_onAlt_1109_, lean_object* v_resTy_1110_, lean_object* v_toBind_1111_, lean_object* v_h_1112_){
_start:
{
uint8_t v_useSplitter_boxed_1113_; lean_object* v_res_1114_; 
v_useSplitter_boxed_1113_ = lean_unbox(v_useSplitter_1107_);
v_res_1114_ = l_Lean_Elab_Tactic_Do_SplitInfo_splitWith___redArg___lam__5(v___x_1106_, v_useSplitter_boxed_1113_, v_inst_1108_, v_onAlt_1109_, v_resTy_1110_, v_toBind_1111_, v_h_1112_);
return v_res_1114_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Do_SplitInfo_splitWith___redArg___lam__4(lean_object* v_u_1115_, lean_object* v_resTy_1116_, lean_object* v_c_1117_, lean_object* v_h_1118_, lean_object* v_t_1119_, lean_object* v_toPure_1120_, lean_object* v_e_1121_){
_start:
{
lean_object* v___x_1122_; lean_object* v___x_1123_; lean_object* v___x_1124_; lean_object* v___x_1125_; lean_object* v___x_1126_; lean_object* v___x_1127_; 
v___x_1122_ = ((lean_object*)(l_Lean_Elab_Tactic_Do_SplitInfo_splitterName___closed__3));
v___x_1123_ = lean_box(0);
v___x_1124_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1124_, 0, v_u_1115_);
lean_ctor_set(v___x_1124_, 1, v___x_1123_);
v___x_1125_ = l_Lean_mkConst(v___x_1122_, v___x_1124_);
v___x_1126_ = l_Lean_mkApp5(v___x_1125_, v_resTy_1116_, v_c_1117_, v_h_1118_, v_t_1119_, v_e_1121_);
v___x_1127_ = lean_apply_2(v_toPure_1120_, lean_box(0), v___x_1126_);
return v___x_1127_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Do_SplitInfo_splitWith___redArg___lam__6(lean_object* v_u_1128_, lean_object* v_resTy_1129_, lean_object* v_c_1130_, lean_object* v_h_1131_, lean_object* v_toPure_1132_, lean_object* v_inst_1133_, lean_object* v_inst_1134_, lean_object* v_n_1135_, uint8_t v___x_1136_, lean_object* v___f_1137_, uint8_t v___x_1138_, lean_object* v_toBind_1139_, lean_object* v_t_1140_){
_start:
{
lean_object* v___f_1141_; lean_object* v___x_1142_; lean_object* v___x_1143_; lean_object* v___x_1144_; 
lean_inc_ref(v_c_1130_);
v___f_1141_ = lean_alloc_closure((void*)(l_Lean_Elab_Tactic_Do_SplitInfo_splitWith___redArg___lam__4), 7, 6);
lean_closure_set(v___f_1141_, 0, v_u_1128_);
lean_closure_set(v___f_1141_, 1, v_resTy_1129_);
lean_closure_set(v___f_1141_, 2, v_c_1130_);
lean_closure_set(v___f_1141_, 3, v_h_1131_);
lean_closure_set(v___f_1141_, 4, v_t_1140_);
lean_closure_set(v___f_1141_, 5, v_toPure_1132_);
v___x_1142_ = l_Lean_mkNot(v_c_1130_);
v___x_1143_ = l_Lean_Meta_withLocalDecl___redArg(v_inst_1133_, v_inst_1134_, v_n_1135_, v___x_1136_, v___x_1142_, v___f_1137_, v___x_1138_);
v___x_1144_ = lean_apply_4(v_toBind_1139_, lean_box(0), lean_box(0), v___x_1143_, v___f_1141_);
return v___x_1144_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Do_SplitInfo_splitWith___redArg___lam__6___boxed(lean_object* v_u_1145_, lean_object* v_resTy_1146_, lean_object* v_c_1147_, lean_object* v_h_1148_, lean_object* v_toPure_1149_, lean_object* v_inst_1150_, lean_object* v_inst_1151_, lean_object* v_n_1152_, lean_object* v___x_1153_, lean_object* v___f_1154_, lean_object* v___x_1155_, lean_object* v_toBind_1156_, lean_object* v_t_1157_){
_start:
{
uint8_t v___x_1664__boxed_1158_; uint8_t v___x_1666__boxed_1159_; lean_object* v_res_1160_; 
v___x_1664__boxed_1158_ = lean_unbox(v___x_1153_);
v___x_1666__boxed_1159_ = lean_unbox(v___x_1155_);
v_res_1160_ = l_Lean_Elab_Tactic_Do_SplitInfo_splitWith___redArg___lam__6(v_u_1145_, v_resTy_1146_, v_c_1147_, v_h_1148_, v_toPure_1149_, v_inst_1150_, v_inst_1151_, v_n_1152_, v___x_1664__boxed_1158_, v___f_1154_, v___x_1666__boxed_1159_, v_toBind_1156_, v_t_1157_);
return v_res_1160_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Do_SplitInfo_splitWith___redArg___lam__7(lean_object* v_u_1161_, lean_object* v_resTy_1162_, lean_object* v_c_1163_, lean_object* v_h_1164_, lean_object* v_toPure_1165_, lean_object* v_inst_1166_, lean_object* v_inst_1167_, lean_object* v___f_1168_, lean_object* v_toBind_1169_, lean_object* v___f_1170_, lean_object* v_n_1171_){
_start:
{
uint8_t v___x_1172_; uint8_t v___x_1173_; lean_object* v___x_1174_; lean_object* v___x_1175_; lean_object* v___f_1176_; lean_object* v___x_1177_; lean_object* v___x_1178_; 
v___x_1172_ = 0;
v___x_1173_ = 0;
v___x_1174_ = lean_box(v___x_1172_);
v___x_1175_ = lean_box(v___x_1173_);
lean_inc(v_toBind_1169_);
lean_inc(v_n_1171_);
lean_inc_ref(v_inst_1167_);
lean_inc_ref(v_inst_1166_);
lean_inc_ref(v_c_1163_);
v___f_1176_ = lean_alloc_closure((void*)(l_Lean_Elab_Tactic_Do_SplitInfo_splitWith___redArg___lam__6___boxed), 13, 12);
lean_closure_set(v___f_1176_, 0, v_u_1161_);
lean_closure_set(v___f_1176_, 1, v_resTy_1162_);
lean_closure_set(v___f_1176_, 2, v_c_1163_);
lean_closure_set(v___f_1176_, 3, v_h_1164_);
lean_closure_set(v___f_1176_, 4, v_toPure_1165_);
lean_closure_set(v___f_1176_, 5, v_inst_1166_);
lean_closure_set(v___f_1176_, 6, v_inst_1167_);
lean_closure_set(v___f_1176_, 7, v_n_1171_);
lean_closure_set(v___f_1176_, 8, v___x_1174_);
lean_closure_set(v___f_1176_, 9, v___f_1168_);
lean_closure_set(v___f_1176_, 10, v___x_1175_);
lean_closure_set(v___f_1176_, 11, v_toBind_1169_);
v___x_1177_ = l_Lean_Meta_withLocalDecl___redArg(v_inst_1166_, v_inst_1167_, v_n_1171_, v___x_1172_, v_c_1163_, v___f_1170_, v___x_1173_);
v___x_1178_ = lean_apply_4(v_toBind_1169_, lean_box(0), lean_box(0), v___x_1177_, v___f_1176_);
return v___x_1178_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_Do_SplitInfo_splitWith___redArg___lam__8(lean_object* v___x_1179_, lean_object* v___y_1180_, lean_object* v___y_1181_, lean_object* v___y_1182_, lean_object* v___y_1183_){
_start:
{
return l_Lean_Core_mkFreshUserName(v___x_1179_, v___y_1182_, v___y_1183_);
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Do_SplitInfo_splitWith___redArg___lam__8___boxed(lean_object* v___x_1187_, lean_object* v___y_1188_, lean_object* v___y_1189_, lean_object* v___y_1190_, lean_object* v___y_1191_, lean_object* v___y_1192_){
_start:
{
lean_object* v_res_1193_; 
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_Do_SplitInfo_splitWith___redArg___lam__8(v___x_1187_, v___y_1188_, v___y_1189_, v___y_1190_, v___y_1191_);
v_res_1193_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1193_, 0, _res.v0);
}
lean_dec(v___y_1191_);
lean_dec_ref(v___y_1190_);
lean_dec(v___y_1189_);
lean_dec_ref(v___y_1188_);
return v_res_1193_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Do_SplitInfo_splitWith___redArg___lam__9(lean_object* v_e_1201_, uint8_t v_useSplitter_1202_, lean_object* v_resTy_1203_, lean_object* v_toPure_1204_, lean_object* v_onAlt_1205_, lean_object* v_toBind_1206_, lean_object* v_inst_1207_, lean_object* v_inst_1208_, lean_object* v_inst_1209_, lean_object* v_u_1210_){
_start:
{
lean_object* v___x_1211_; lean_object* v___x_1212_; lean_object* v___x_1213_; lean_object* v___x_1214_; lean_object* v_c_1215_; lean_object* v___x_1216_; lean_object* v___x_1217_; lean_object* v___x_1218_; lean_object* v_h_1219_; 
v___x_1211_ = lean_unsigned_to_nat(1u);
v___x_1212_ = l_Lean_Expr_getAppNumArgs(v_e_1201_);
v___x_1213_ = lean_nat_sub(v___x_1212_, v___x_1211_);
v___x_1214_ = lean_nat_sub(v___x_1213_, v___x_1211_);
lean_dec(v___x_1213_);
v_c_1215_ = l_Lean_Expr_getRevArg_x21(v_e_1201_, v___x_1214_);
v___x_1216_ = lean_unsigned_to_nat(2u);
v___x_1217_ = lean_nat_sub(v___x_1212_, v___x_1216_);
lean_dec(v___x_1212_);
v___x_1218_ = lean_nat_sub(v___x_1217_, v___x_1211_);
lean_dec(v___x_1217_);
v_h_1219_ = l_Lean_Expr_getRevArg_x21(v_e_1201_, v___x_1218_);
if (v_useSplitter_1202_ == 0)
{
lean_object* v___x_1220_; lean_object* v___x_1221_; lean_object* v___x_1222_; lean_object* v___f_1223_; lean_object* v___x_1224_; lean_object* v___x_1225_; 
lean_dec_ref(v_inst_1209_);
lean_dec_ref(v_inst_1208_);
lean_dec(v_inst_1207_);
v___x_1220_ = ((lean_object*)(l_Lean_Elab_Tactic_Do_SplitInfo_splitWith___redArg___lam__3___closed__1));
v___x_1221_ = lean_unsigned_to_nat(0u);
v___x_1222_ = ((lean_object*)(l_Lean_Elab_Tactic_Do_SplitInfo_splitWith___redArg___lam__9___closed__0));
lean_inc(v_toBind_1206_);
lean_inc(v_onAlt_1205_);
lean_inc_ref(v_resTy_1203_);
v___f_1223_ = lean_alloc_closure((void*)(l_Lean_Elab_Tactic_Do_SplitInfo_splitWith___redArg___lam__1), 10, 9);
lean_closure_set(v___f_1223_, 0, v_u_1210_);
lean_closure_set(v___f_1223_, 1, v_resTy_1203_);
lean_closure_set(v___f_1223_, 2, v_c_1215_);
lean_closure_set(v___f_1223_, 3, v_h_1219_);
lean_closure_set(v___f_1223_, 4, v_toPure_1204_);
lean_closure_set(v___f_1223_, 5, v_onAlt_1205_);
lean_closure_set(v___f_1223_, 6, v___x_1211_);
lean_closure_set(v___f_1223_, 7, v___x_1222_);
lean_closure_set(v___f_1223_, 8, v_toBind_1206_);
v___x_1224_ = lean_apply_4(v_onAlt_1205_, v___x_1220_, v_resTy_1203_, v___x_1221_, v___x_1222_);
v___x_1225_ = lean_apply_4(v_toBind_1206_, lean_box(0), lean_box(0), v___x_1224_, v___f_1223_);
return v___x_1225_;
}
else
{
lean_object* v___x_1226_; lean_object* v___f_1227_; lean_object* v___x_1228_; lean_object* v___f_1229_; lean_object* v___f_1230_; lean_object* v___f_1231_; lean_object* v___x_1232_; lean_object* v___x_1233_; 
v___x_1226_ = lean_box(v_useSplitter_1202_);
lean_inc_n(v_toBind_1206_, 3);
lean_inc_ref_n(v_resTy_1203_, 2);
lean_inc(v_onAlt_1205_);
lean_inc_n(v_inst_1207_, 2);
v___f_1227_ = lean_alloc_closure((void*)(l_Lean_Elab_Tactic_Do_SplitInfo_splitWith___redArg___lam__3___boxed), 7, 6);
lean_closure_set(v___f_1227_, 0, v___x_1211_);
lean_closure_set(v___f_1227_, 1, v___x_1226_);
lean_closure_set(v___f_1227_, 2, v_inst_1207_);
lean_closure_set(v___f_1227_, 3, v_onAlt_1205_);
lean_closure_set(v___f_1227_, 4, v_resTy_1203_);
lean_closure_set(v___f_1227_, 5, v_toBind_1206_);
v___x_1228_ = lean_box(v_useSplitter_1202_);
v___f_1229_ = lean_alloc_closure((void*)(l_Lean_Elab_Tactic_Do_SplitInfo_splitWith___redArg___lam__5___boxed), 7, 6);
lean_closure_set(v___f_1229_, 0, v___x_1211_);
lean_closure_set(v___f_1229_, 1, v___x_1228_);
lean_closure_set(v___f_1229_, 2, v_inst_1207_);
lean_closure_set(v___f_1229_, 3, v_onAlt_1205_);
lean_closure_set(v___f_1229_, 4, v_resTy_1203_);
lean_closure_set(v___f_1229_, 5, v_toBind_1206_);
v___f_1230_ = lean_alloc_closure((void*)(l_Lean_Elab_Tactic_Do_SplitInfo_splitWith___redArg___lam__7), 11, 10);
lean_closure_set(v___f_1230_, 0, v_u_1210_);
lean_closure_set(v___f_1230_, 1, v_resTy_1203_);
lean_closure_set(v___f_1230_, 2, v_c_1215_);
lean_closure_set(v___f_1230_, 3, v_h_1219_);
lean_closure_set(v___f_1230_, 4, v_toPure_1204_);
lean_closure_set(v___f_1230_, 5, v_inst_1208_);
lean_closure_set(v___f_1230_, 6, v_inst_1209_);
lean_closure_set(v___f_1230_, 7, v___f_1229_);
lean_closure_set(v___f_1230_, 8, v_toBind_1206_);
lean_closure_set(v___f_1230_, 9, v___f_1227_);
v___f_1231_ = ((lean_object*)(l_Lean_Elab_Tactic_Do_SplitInfo_splitWith___redArg___lam__9___closed__3));
v___x_1232_ = lean_apply_2(v_inst_1207_, lean_box(0), v___f_1231_);
v___x_1233_ = lean_apply_4(v_toBind_1206_, lean_box(0), lean_box(0), v___x_1232_, v___f_1230_);
return v___x_1233_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Do_SplitInfo_splitWith___redArg___lam__9___boxed(lean_object* v_e_1234_, lean_object* v_useSplitter_1235_, lean_object* v_resTy_1236_, lean_object* v_toPure_1237_, lean_object* v_onAlt_1238_, lean_object* v_toBind_1239_, lean_object* v_inst_1240_, lean_object* v_inst_1241_, lean_object* v_inst_1242_, lean_object* v_u_1243_){
_start:
{
uint8_t v_useSplitter_boxed_1244_; lean_object* v_res_1245_; 
v_useSplitter_boxed_1244_ = lean_unbox(v_useSplitter_1235_);
v_res_1245_ = l_Lean_Elab_Tactic_Do_SplitInfo_splitWith___redArg___lam__9(v_e_1234_, v_useSplitter_boxed_1244_, v_resTy_1236_, v_toPure_1237_, v_onAlt_1238_, v_toBind_1239_, v_inst_1240_, v_inst_1241_, v_inst_1242_, v_u_1243_);
lean_dec_ref(v_e_1234_);
return v_res_1245_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Do_SplitInfo_splitWith___redArg___lam__10(lean_object* v___x_1246_, lean_object* v_inst_1247_, lean_object* v_____do__lift_1248_){
_start:
{
uint8_t v___x_1249_; uint8_t v___x_1250_; uint8_t v___x_1251_; lean_object* v___x_1252_; lean_object* v___x_1253_; lean_object* v___x_1254_; lean_object* v___x_1255_; lean_object* v___x_1256_; lean_object* v___x_1257_; lean_object* v___x_1258_; 
v___x_1249_ = 0;
v___x_1250_ = 1;
v___x_1251_ = 1;
v___x_1252_ = lean_box(v___x_1249_);
v___x_1253_ = lean_box(v___x_1250_);
v___x_1254_ = lean_box(v___x_1249_);
v___x_1255_ = lean_box(v___x_1250_);
v___x_1256_ = lean_box(v___x_1251_);
v___x_1257_ = lean_alloc_closure((void*)(l_Lean_Meta_mkLambdaFVars___boxed), 12, 7);
lean_closure_set(v___x_1257_, 0, v___x_1246_);
lean_closure_set(v___x_1257_, 1, v_____do__lift_1248_);
lean_closure_set(v___x_1257_, 2, v___x_1252_);
lean_closure_set(v___x_1257_, 3, v___x_1253_);
lean_closure_set(v___x_1257_, 4, v___x_1254_);
lean_closure_set(v___x_1257_, 5, v___x_1255_);
lean_closure_set(v___x_1257_, 6, v___x_1256_);
v___x_1258_ = lean_apply_2(v_inst_1247_, lean_box(0), v___x_1257_);
return v___x_1258_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Do_SplitInfo_splitWith___redArg___lam__11(lean_object* v_inst_1259_, lean_object* v_onAlt_1260_, lean_object* v_resTy_1261_, lean_object* v_toBind_1262_, lean_object* v_h_1263_){
_start:
{
lean_object* v___x_1264_; lean_object* v___x_1265_; lean_object* v___x_1266_; lean_object* v___x_1267_; lean_object* v___x_1268_; lean_object* v___f_1269_; lean_object* v___x_1270_; lean_object* v___x_1271_; lean_object* v___x_1272_; lean_object* v___x_1273_; 
v___x_1264_ = ((lean_object*)(l_Lean_Elab_Tactic_Do_SplitInfo_splitWith___redArg___lam__3___closed__1));
v___x_1265_ = lean_unsigned_to_nat(0u);
v___x_1266_ = lean_unsigned_to_nat(1u);
v___x_1267_ = lean_mk_empty_array_with_capacity(v___x_1266_);
v___x_1268_ = lean_array_push(v___x_1267_, v_h_1263_);
lean_inc_ref_n(v___x_1268_, 2);
v___f_1269_ = lean_alloc_closure((void*)(l_Lean_Elab_Tactic_Do_SplitInfo_splitWith___redArg___lam__10), 3, 2);
lean_closure_set(v___f_1269_, 0, v___x_1268_);
lean_closure_set(v___f_1269_, 1, v_inst_1259_);
v___x_1270_ = ((lean_object*)(l_Lean_Elab_Tactic_Do_SplitInfo_extraArgs___closed__0));
v___x_1271_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_1271_, 0, v___x_1268_);
lean_ctor_set(v___x_1271_, 1, v___x_1268_);
lean_ctor_set(v___x_1271_, 2, v___x_1270_);
lean_ctor_set(v___x_1271_, 3, v___x_1270_);
lean_ctor_set(v___x_1271_, 4, v___x_1270_);
v___x_1272_ = lean_apply_4(v_onAlt_1260_, v___x_1264_, v_resTy_1261_, v___x_1265_, v___x_1271_);
v___x_1273_ = lean_apply_4(v_toBind_1262_, lean_box(0), lean_box(0), v___x_1272_, v___f_1269_);
return v___x_1273_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Do_SplitInfo_splitWith___redArg___lam__13(lean_object* v___x_1274_, lean_object* v_inst_1275_, lean_object* v_onAlt_1276_, lean_object* v_resTy_1277_, lean_object* v_toBind_1278_, lean_object* v_h_1279_){
_start:
{
lean_object* v___x_1280_; lean_object* v___x_1281_; lean_object* v___x_1282_; lean_object* v___f_1283_; lean_object* v___x_1284_; lean_object* v___x_1285_; lean_object* v___x_1286_; lean_object* v___x_1287_; 
v___x_1280_ = ((lean_object*)(l_Lean_Elab_Tactic_Do_SplitInfo_splitWith___redArg___lam__1___closed__1));
v___x_1281_ = lean_mk_empty_array_with_capacity(v___x_1274_);
v___x_1282_ = lean_array_push(v___x_1281_, v_h_1279_);
lean_inc_ref_n(v___x_1282_, 2);
v___f_1283_ = lean_alloc_closure((void*)(l_Lean_Elab_Tactic_Do_SplitInfo_splitWith___redArg___lam__10), 3, 2);
lean_closure_set(v___f_1283_, 0, v___x_1282_);
lean_closure_set(v___f_1283_, 1, v_inst_1275_);
v___x_1284_ = ((lean_object*)(l_Lean_Elab_Tactic_Do_SplitInfo_extraArgs___closed__0));
v___x_1285_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_1285_, 0, v___x_1282_);
lean_ctor_set(v___x_1285_, 1, v___x_1282_);
lean_ctor_set(v___x_1285_, 2, v___x_1284_);
lean_ctor_set(v___x_1285_, 3, v___x_1284_);
lean_ctor_set(v___x_1285_, 4, v___x_1284_);
v___x_1286_ = lean_apply_4(v_onAlt_1276_, v___x_1280_, v_resTy_1277_, v___x_1274_, v___x_1285_);
v___x_1287_ = lean_apply_4(v_toBind_1278_, lean_box(0), lean_box(0), v___x_1286_, v___f_1283_);
return v___x_1287_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Do_SplitInfo_splitWith___redArg___lam__17(lean_object* v_inst_1288_, lean_object* v_onAlt_1289_, lean_object* v_resTy_1290_, lean_object* v_toBind_1291_, lean_object* v_e_1292_, lean_object* v_toPure_1293_, lean_object* v_inst_1294_, lean_object* v_inst_1295_, lean_object* v___f_1296_, lean_object* v_u_1297_){
_start:
{
lean_object* v___x_1298_; lean_object* v___f_1299_; lean_object* v___x_1300_; lean_object* v___x_1301_; lean_object* v___x_1302_; lean_object* v_c_1303_; lean_object* v___x_1304_; lean_object* v___x_1305_; lean_object* v___x_1306_; lean_object* v_h_1307_; lean_object* v___f_1308_; lean_object* v___f_1309_; lean_object* v___x_1310_; lean_object* v___x_1311_; 
v___x_1298_ = lean_unsigned_to_nat(1u);
lean_inc_n(v_toBind_1291_, 2);
lean_inc_ref(v_resTy_1290_);
lean_inc(v_inst_1288_);
v___f_1299_ = lean_alloc_closure((void*)(l_Lean_Elab_Tactic_Do_SplitInfo_splitWith___redArg___lam__13), 6, 5);
lean_closure_set(v___f_1299_, 0, v___x_1298_);
lean_closure_set(v___f_1299_, 1, v_inst_1288_);
lean_closure_set(v___f_1299_, 2, v_onAlt_1289_);
lean_closure_set(v___f_1299_, 3, v_resTy_1290_);
lean_closure_set(v___f_1299_, 4, v_toBind_1291_);
v___x_1300_ = l_Lean_Expr_getAppNumArgs(v_e_1292_);
v___x_1301_ = lean_nat_sub(v___x_1300_, v___x_1298_);
v___x_1302_ = lean_nat_sub(v___x_1301_, v___x_1298_);
lean_dec(v___x_1301_);
v_c_1303_ = l_Lean_Expr_getRevArg_x21(v_e_1292_, v___x_1302_);
v___x_1304_ = lean_unsigned_to_nat(2u);
v___x_1305_ = lean_nat_sub(v___x_1300_, v___x_1304_);
lean_dec(v___x_1300_);
v___x_1306_ = lean_nat_sub(v___x_1305_, v___x_1298_);
lean_dec(v___x_1305_);
v_h_1307_ = l_Lean_Expr_getRevArg_x21(v_e_1292_, v___x_1306_);
v___f_1308_ = lean_alloc_closure((void*)(l_Lean_Elab_Tactic_Do_SplitInfo_splitWith___redArg___lam__7), 11, 10);
lean_closure_set(v___f_1308_, 0, v_u_1297_);
lean_closure_set(v___f_1308_, 1, v_resTy_1290_);
lean_closure_set(v___f_1308_, 2, v_c_1303_);
lean_closure_set(v___f_1308_, 3, v_h_1307_);
lean_closure_set(v___f_1308_, 4, v_toPure_1293_);
lean_closure_set(v___f_1308_, 5, v_inst_1294_);
lean_closure_set(v___f_1308_, 6, v_inst_1295_);
lean_closure_set(v___f_1308_, 7, v___f_1299_);
lean_closure_set(v___f_1308_, 8, v_toBind_1291_);
lean_closure_set(v___f_1308_, 9, v___f_1296_);
v___f_1309_ = ((lean_object*)(l_Lean_Elab_Tactic_Do_SplitInfo_splitWith___redArg___lam__9___closed__3));
v___x_1310_ = lean_apply_2(v_inst_1288_, lean_box(0), v___f_1309_);
v___x_1311_ = lean_apply_4(v_toBind_1291_, lean_box(0), lean_box(0), v___x_1310_, v___f_1308_);
return v___x_1311_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Do_SplitInfo_splitWith___redArg___lam__17___boxed(lean_object* v_inst_1312_, lean_object* v_onAlt_1313_, lean_object* v_resTy_1314_, lean_object* v_toBind_1315_, lean_object* v_e_1316_, lean_object* v_toPure_1317_, lean_object* v_inst_1318_, lean_object* v_inst_1319_, lean_object* v___f_1320_, lean_object* v_u_1321_){
_start:
{
lean_object* v_res_1322_; 
v_res_1322_ = l_Lean_Elab_Tactic_Do_SplitInfo_splitWith___redArg___lam__17(v_inst_1312_, v_onAlt_1313_, v_resTy_1314_, v_toBind_1315_, v_e_1316_, v_toPure_1317_, v_inst_1318_, v_inst_1319_, v___f_1320_, v_u_1321_);
lean_dec_ref(v_e_1316_);
return v_res_1322_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Do_SplitInfo_splitWith___redArg___lam__12(lean_object* v_u_1323_, lean_object* v_resTy_1324_, lean_object* v_c_1325_, lean_object* v_t_1326_, lean_object* v_toPure_1327_, lean_object* v_e_1328_){
_start:
{
lean_object* v___x_1329_; lean_object* v___x_1330_; lean_object* v___x_1331_; lean_object* v___x_1332_; lean_object* v___x_1333_; lean_object* v___x_1334_; 
v___x_1329_ = ((lean_object*)(l_Lean_Elab_Tactic_Do_SplitInfo_splitterName___closed__5));
v___x_1330_ = lean_box(0);
v___x_1331_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1331_, 0, v_u_1323_);
lean_ctor_set(v___x_1331_, 1, v___x_1330_);
v___x_1332_ = l_Lean_mkConst(v___x_1329_, v___x_1331_);
v___x_1333_ = l_Lean_mkApp4(v___x_1332_, v_resTy_1324_, v_c_1325_, v_t_1326_, v_e_1328_);
v___x_1334_ = lean_apply_2(v_toPure_1327_, lean_box(0), v___x_1333_);
return v___x_1334_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Do_SplitInfo_splitWith___redArg___lam__14(lean_object* v_u_1335_, lean_object* v_resTy_1336_, lean_object* v_c_1337_, lean_object* v_toPure_1338_, lean_object* v_onAlt_1339_, lean_object* v___x_1340_, lean_object* v___x_1341_, lean_object* v_toBind_1342_, lean_object* v_t_1343_){
_start:
{
lean_object* v___f_1344_; lean_object* v___x_1345_; lean_object* v___x_1346_; lean_object* v___x_1347_; 
lean_inc_ref(v_resTy_1336_);
v___f_1344_ = lean_alloc_closure((void*)(l_Lean_Elab_Tactic_Do_SplitInfo_splitWith___redArg___lam__12), 6, 5);
lean_closure_set(v___f_1344_, 0, v_u_1335_);
lean_closure_set(v___f_1344_, 1, v_resTy_1336_);
lean_closure_set(v___f_1344_, 2, v_c_1337_);
lean_closure_set(v___f_1344_, 3, v_t_1343_);
lean_closure_set(v___f_1344_, 4, v_toPure_1338_);
v___x_1345_ = ((lean_object*)(l_Lean_Elab_Tactic_Do_SplitInfo_splitWith___redArg___lam__1___closed__1));
v___x_1346_ = lean_apply_4(v_onAlt_1339_, v___x_1345_, v_resTy_1336_, v___x_1340_, v___x_1341_);
v___x_1347_ = lean_apply_4(v_toBind_1342_, lean_box(0), lean_box(0), v___x_1346_, v___f_1344_);
return v___x_1347_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Do_SplitInfo_splitWith___redArg___lam__20(lean_object* v___x_1349_, lean_object* v_u_1350_, lean_object* v___x_1351_, lean_object* v_resTy_1352_, lean_object* v_c_1353_, lean_object* v_t_1354_, lean_object* v_toPure_1355_, lean_object* v_e_1356_){
_start:
{
lean_object* v___x_1357_; lean_object* v___x_1358_; lean_object* v___x_1359_; lean_object* v___x_1360_; lean_object* v___x_1361_; lean_object* v___x_1362_; 
v___x_1357_ = ((lean_object*)(l_Lean_Elab_Tactic_Do_SplitInfo_splitWith___redArg___lam__20___closed__0));
v___x_1358_ = l_Lean_Name_mkStr2(v___x_1349_, v___x_1357_);
v___x_1359_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1359_, 0, v_u_1350_);
lean_ctor_set(v___x_1359_, 1, v___x_1351_);
v___x_1360_ = l_Lean_mkConst(v___x_1358_, v___x_1359_);
v___x_1361_ = l_Lean_mkApp4(v___x_1360_, v_resTy_1352_, v_c_1353_, v_t_1354_, v_e_1356_);
v___x_1362_ = lean_apply_2(v_toPure_1355_, lean_box(0), v___x_1361_);
return v___x_1362_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Do_SplitInfo_splitWith___redArg___lam__15(lean_object* v___x_1363_, lean_object* v_u_1364_, lean_object* v___x_1365_, lean_object* v_resTy_1366_, lean_object* v_c_1367_, lean_object* v_toPure_1368_, lean_object* v_inst_1369_, lean_object* v_inst_1370_, lean_object* v_n_1371_, uint8_t v___x_1372_, lean_object* v_hFalse_1373_, lean_object* v___f_1374_, uint8_t v___x_1375_, lean_object* v_toBind_1376_, lean_object* v_t_1377_){
_start:
{
lean_object* v___f_1378_; lean_object* v___x_1379_; lean_object* v___x_1380_; 
v___f_1378_ = lean_alloc_closure((void*)(l_Lean_Elab_Tactic_Do_SplitInfo_splitWith___redArg___lam__20), 8, 7);
lean_closure_set(v___f_1378_, 0, v___x_1363_);
lean_closure_set(v___f_1378_, 1, v_u_1364_);
lean_closure_set(v___f_1378_, 2, v___x_1365_);
lean_closure_set(v___f_1378_, 3, v_resTy_1366_);
lean_closure_set(v___f_1378_, 4, v_c_1367_);
lean_closure_set(v___f_1378_, 5, v_t_1377_);
lean_closure_set(v___f_1378_, 6, v_toPure_1368_);
v___x_1379_ = l_Lean_Meta_withLocalDecl___redArg(v_inst_1369_, v_inst_1370_, v_n_1371_, v___x_1372_, v_hFalse_1373_, v___f_1374_, v___x_1375_);
v___x_1380_ = lean_apply_4(v_toBind_1376_, lean_box(0), lean_box(0), v___x_1379_, v___f_1378_);
return v___x_1380_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Do_SplitInfo_splitWith___redArg___lam__15___boxed(lean_object* v___x_1381_, lean_object* v_u_1382_, lean_object* v___x_1383_, lean_object* v_resTy_1384_, lean_object* v_c_1385_, lean_object* v_toPure_1386_, lean_object* v_inst_1387_, lean_object* v_inst_1388_, lean_object* v_n_1389_, lean_object* v___x_1390_, lean_object* v_hFalse_1391_, lean_object* v___f_1392_, lean_object* v___x_1393_, lean_object* v_toBind_1394_, lean_object* v_t_1395_){
_start:
{
uint8_t v___x_2001__boxed_1396_; uint8_t v___x_2003__boxed_1397_; lean_object* v_res_1398_; 
v___x_2001__boxed_1396_ = lean_unbox(v___x_1390_);
v___x_2003__boxed_1397_ = lean_unbox(v___x_1393_);
v_res_1398_ = l_Lean_Elab_Tactic_Do_SplitInfo_splitWith___redArg___lam__15(v___x_1381_, v_u_1382_, v___x_1383_, v_resTy_1384_, v_c_1385_, v_toPure_1386_, v_inst_1387_, v_inst_1388_, v_n_1389_, v___x_2001__boxed_1396_, v_hFalse_1391_, v___f_1392_, v___x_2003__boxed_1397_, v_toBind_1394_, v_t_1395_);
return v_res_1398_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Do_SplitInfo_splitWith___redArg___lam__16(lean_object* v___x_1399_, lean_object* v_u_1400_, lean_object* v___x_1401_, lean_object* v_resTy_1402_, lean_object* v_c_1403_, lean_object* v_toPure_1404_, lean_object* v_inst_1405_, lean_object* v_inst_1406_, lean_object* v_n_1407_, lean_object* v___f_1408_, lean_object* v_toBind_1409_, lean_object* v_hTrue_1410_, lean_object* v___f_1411_, lean_object* v_hFalse_1412_){
_start:
{
uint8_t v___x_1413_; uint8_t v___x_1414_; lean_object* v___x_1415_; lean_object* v___x_1416_; lean_object* v___f_1417_; lean_object* v___x_1418_; lean_object* v___x_1419_; 
v___x_1413_ = 0;
v___x_1414_ = 0;
v___x_1415_ = lean_box(v___x_1413_);
v___x_1416_ = lean_box(v___x_1414_);
lean_inc(v_toBind_1409_);
lean_inc(v_n_1407_);
lean_inc_ref(v_inst_1406_);
lean_inc_ref(v_inst_1405_);
v___f_1417_ = lean_alloc_closure((void*)(l_Lean_Elab_Tactic_Do_SplitInfo_splitWith___redArg___lam__15___boxed), 15, 14);
lean_closure_set(v___f_1417_, 0, v___x_1399_);
lean_closure_set(v___f_1417_, 1, v_u_1400_);
lean_closure_set(v___f_1417_, 2, v___x_1401_);
lean_closure_set(v___f_1417_, 3, v_resTy_1402_);
lean_closure_set(v___f_1417_, 4, v_c_1403_);
lean_closure_set(v___f_1417_, 5, v_toPure_1404_);
lean_closure_set(v___f_1417_, 6, v_inst_1405_);
lean_closure_set(v___f_1417_, 7, v_inst_1406_);
lean_closure_set(v___f_1417_, 8, v_n_1407_);
lean_closure_set(v___f_1417_, 9, v___x_1415_);
lean_closure_set(v___f_1417_, 10, v_hFalse_1412_);
lean_closure_set(v___f_1417_, 11, v___f_1408_);
lean_closure_set(v___f_1417_, 12, v___x_1416_);
lean_closure_set(v___f_1417_, 13, v_toBind_1409_);
v___x_1418_ = l_Lean_Meta_withLocalDecl___redArg(v_inst_1405_, v_inst_1406_, v_n_1407_, v___x_1413_, v_hTrue_1410_, v___f_1411_, v___x_1414_);
v___x_1419_ = lean_apply_4(v_toBind_1409_, lean_box(0), lean_box(0), v___x_1418_, v___f_1417_);
return v___x_1419_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Do_SplitInfo_splitWith___redArg___lam__18(lean_object* v___x_1421_, lean_object* v_u_1422_, lean_object* v___x_1423_, lean_object* v_resTy_1424_, lean_object* v_c_1425_, lean_object* v_toPure_1426_, lean_object* v_inst_1427_, lean_object* v_inst_1428_, lean_object* v_n_1429_, lean_object* v___f_1430_, lean_object* v_toBind_1431_, lean_object* v___f_1432_, lean_object* v_inst_1433_, lean_object* v_hTrue_1434_){
_start:
{
lean_object* v___f_1435_; lean_object* v___x_1436_; lean_object* v___x_1437_; lean_object* v___x_1438_; lean_object* v___x_1439_; lean_object* v___x_1440_; lean_object* v___x_1441_; 
lean_inc(v_toBind_1431_);
lean_inc_ref(v_c_1425_);
lean_inc(v___x_1423_);
lean_inc_ref(v___x_1421_);
v___f_1435_ = lean_alloc_closure((void*)(l_Lean_Elab_Tactic_Do_SplitInfo_splitWith___redArg___lam__16), 14, 13);
lean_closure_set(v___f_1435_, 0, v___x_1421_);
lean_closure_set(v___f_1435_, 1, v_u_1422_);
lean_closure_set(v___f_1435_, 2, v___x_1423_);
lean_closure_set(v___f_1435_, 3, v_resTy_1424_);
lean_closure_set(v___f_1435_, 4, v_c_1425_);
lean_closure_set(v___f_1435_, 5, v_toPure_1426_);
lean_closure_set(v___f_1435_, 6, v_inst_1427_);
lean_closure_set(v___f_1435_, 7, v_inst_1428_);
lean_closure_set(v___f_1435_, 8, v_n_1429_);
lean_closure_set(v___f_1435_, 9, v___f_1430_);
lean_closure_set(v___f_1435_, 10, v_toBind_1431_);
lean_closure_set(v___f_1435_, 11, v_hTrue_1434_);
lean_closure_set(v___f_1435_, 12, v___f_1432_);
v___x_1436_ = ((lean_object*)(l_Lean_Elab_Tactic_Do_SplitInfo_splitWith___redArg___lam__18___closed__0));
v___x_1437_ = l_Lean_Name_mkStr2(v___x_1421_, v___x_1436_);
v___x_1438_ = l_Lean_mkConst(v___x_1437_, v___x_1423_);
v___x_1439_ = lean_alloc_closure((void*)(l_Lean_Meta_mkEq___boxed), 7, 2);
lean_closure_set(v___x_1439_, 0, v_c_1425_);
lean_closure_set(v___x_1439_, 1, v___x_1438_);
v___x_1440_ = lean_apply_2(v_inst_1433_, lean_box(0), v___x_1439_);
v___x_1441_ = lean_apply_4(v_toBind_1431_, lean_box(0), lean_box(0), v___x_1440_, v___f_1435_);
return v___x_1441_;
}
}
static lean_object* _init_l_Lean_Elab_Tactic_Do_SplitInfo_splitWith___redArg___lam__19___closed__2(void){
_start:
{
lean_object* v___x_1446_; lean_object* v___x_1447_; lean_object* v___x_1448_; 
v___x_1446_ = lean_box(0);
v___x_1447_ = ((lean_object*)(l_Lean_Elab_Tactic_Do_SplitInfo_splitWith___redArg___lam__19___closed__1));
v___x_1448_ = l_Lean_mkConst(v___x_1447_, v___x_1446_);
return v___x_1448_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Do_SplitInfo_splitWith___redArg___lam__19(lean_object* v_u_1449_, lean_object* v_resTy_1450_, lean_object* v_c_1451_, lean_object* v_toPure_1452_, lean_object* v_inst_1453_, lean_object* v_inst_1454_, lean_object* v___f_1455_, lean_object* v_toBind_1456_, lean_object* v___f_1457_, lean_object* v_inst_1458_, lean_object* v_n_1459_){
_start:
{
lean_object* v___x_1460_; lean_object* v___x_1461_; lean_object* v___f_1462_; lean_object* v___x_1463_; lean_object* v___x_1464_; lean_object* v___x_1465_; lean_object* v___x_1466_; 
v___x_1460_ = ((lean_object*)(l_Lean_Elab_Tactic_Do_SplitInfo_withAbstract___redArg___closed__10));
v___x_1461_ = lean_box(0);
lean_inc(v_inst_1458_);
lean_inc(v_toBind_1456_);
lean_inc_ref(v_c_1451_);
v___f_1462_ = lean_alloc_closure((void*)(l_Lean_Elab_Tactic_Do_SplitInfo_splitWith___redArg___lam__18), 14, 13);
lean_closure_set(v___f_1462_, 0, v___x_1460_);
lean_closure_set(v___f_1462_, 1, v_u_1449_);
lean_closure_set(v___f_1462_, 2, v___x_1461_);
lean_closure_set(v___f_1462_, 3, v_resTy_1450_);
lean_closure_set(v___f_1462_, 4, v_c_1451_);
lean_closure_set(v___f_1462_, 5, v_toPure_1452_);
lean_closure_set(v___f_1462_, 6, v_inst_1453_);
lean_closure_set(v___f_1462_, 7, v_inst_1454_);
lean_closure_set(v___f_1462_, 8, v_n_1459_);
lean_closure_set(v___f_1462_, 9, v___f_1455_);
lean_closure_set(v___f_1462_, 10, v_toBind_1456_);
lean_closure_set(v___f_1462_, 11, v___f_1457_);
lean_closure_set(v___f_1462_, 12, v_inst_1458_);
v___x_1463_ = lean_obj_once(&l_Lean_Elab_Tactic_Do_SplitInfo_splitWith___redArg___lam__19___closed__2, &l_Lean_Elab_Tactic_Do_SplitInfo_splitWith___redArg___lam__19___closed__2_once, _init_l_Lean_Elab_Tactic_Do_SplitInfo_splitWith___redArg___lam__19___closed__2);
v___x_1464_ = lean_alloc_closure((void*)(l_Lean_Meta_mkEq___boxed), 7, 2);
lean_closure_set(v___x_1464_, 0, v_c_1451_);
lean_closure_set(v___x_1464_, 1, v___x_1463_);
v___x_1465_ = lean_apply_2(v_inst_1458_, lean_box(0), v___x_1464_);
v___x_1466_ = lean_apply_4(v_toBind_1456_, lean_box(0), lean_box(0), v___x_1465_, v___f_1462_);
return v___x_1466_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Do_SplitInfo_splitWith___redArg___lam__22(lean_object* v_e_1467_, uint8_t v_useSplitter_1468_, lean_object* v_resTy_1469_, lean_object* v_toPure_1470_, lean_object* v_onAlt_1471_, lean_object* v_toBind_1472_, lean_object* v_inst_1473_, lean_object* v_inst_1474_, lean_object* v_inst_1475_, lean_object* v_u_1476_){
_start:
{
lean_object* v___x_1477_; lean_object* v___x_1478_; lean_object* v___x_1479_; lean_object* v___x_1480_; lean_object* v_c_1481_; 
v___x_1477_ = lean_unsigned_to_nat(1u);
v___x_1478_ = l_Lean_Expr_getAppNumArgs(v_e_1467_);
v___x_1479_ = lean_nat_sub(v___x_1478_, v___x_1477_);
lean_dec(v___x_1478_);
v___x_1480_ = lean_nat_sub(v___x_1479_, v___x_1477_);
lean_dec(v___x_1479_);
v_c_1481_ = l_Lean_Expr_getRevArg_x21(v_e_1467_, v___x_1480_);
if (v_useSplitter_1468_ == 0)
{
lean_object* v___x_1482_; lean_object* v___x_1483_; lean_object* v___x_1484_; lean_object* v___f_1485_; lean_object* v___x_1486_; lean_object* v___x_1487_; 
lean_dec_ref(v_inst_1475_);
lean_dec_ref(v_inst_1474_);
lean_dec(v_inst_1473_);
v___x_1482_ = ((lean_object*)(l_Lean_Elab_Tactic_Do_SplitInfo_splitWith___redArg___lam__3___closed__1));
v___x_1483_ = lean_unsigned_to_nat(0u);
v___x_1484_ = ((lean_object*)(l_Lean_Elab_Tactic_Do_SplitInfo_splitWith___redArg___lam__9___closed__0));
lean_inc(v_toBind_1472_);
lean_inc(v_onAlt_1471_);
lean_inc_ref(v_resTy_1469_);
v___f_1485_ = lean_alloc_closure((void*)(l_Lean_Elab_Tactic_Do_SplitInfo_splitWith___redArg___lam__14), 9, 8);
lean_closure_set(v___f_1485_, 0, v_u_1476_);
lean_closure_set(v___f_1485_, 1, v_resTy_1469_);
lean_closure_set(v___f_1485_, 2, v_c_1481_);
lean_closure_set(v___f_1485_, 3, v_toPure_1470_);
lean_closure_set(v___f_1485_, 4, v_onAlt_1471_);
lean_closure_set(v___f_1485_, 5, v___x_1477_);
lean_closure_set(v___f_1485_, 6, v___x_1484_);
lean_closure_set(v___f_1485_, 7, v_toBind_1472_);
v___x_1486_ = lean_apply_4(v_onAlt_1471_, v___x_1482_, v_resTy_1469_, v___x_1483_, v___x_1484_);
v___x_1487_ = lean_apply_4(v_toBind_1472_, lean_box(0), lean_box(0), v___x_1486_, v___f_1485_);
return v___x_1487_;
}
else
{
lean_object* v___x_1488_; lean_object* v___f_1489_; lean_object* v___x_1490_; lean_object* v___f_1491_; lean_object* v___f_1492_; lean_object* v___f_1493_; lean_object* v___x_1494_; lean_object* v___x_1495_; 
v___x_1488_ = lean_box(v_useSplitter_1468_);
lean_inc_n(v_toBind_1472_, 3);
lean_inc_ref_n(v_resTy_1469_, 2);
lean_inc(v_onAlt_1471_);
lean_inc_n(v_inst_1473_, 3);
v___f_1489_ = lean_alloc_closure((void*)(l_Lean_Elab_Tactic_Do_SplitInfo_splitWith___redArg___lam__3___boxed), 7, 6);
lean_closure_set(v___f_1489_, 0, v___x_1477_);
lean_closure_set(v___f_1489_, 1, v___x_1488_);
lean_closure_set(v___f_1489_, 2, v_inst_1473_);
lean_closure_set(v___f_1489_, 3, v_onAlt_1471_);
lean_closure_set(v___f_1489_, 4, v_resTy_1469_);
lean_closure_set(v___f_1489_, 5, v_toBind_1472_);
v___x_1490_ = lean_box(v_useSplitter_1468_);
v___f_1491_ = lean_alloc_closure((void*)(l_Lean_Elab_Tactic_Do_SplitInfo_splitWith___redArg___lam__5___boxed), 7, 6);
lean_closure_set(v___f_1491_, 0, v___x_1477_);
lean_closure_set(v___f_1491_, 1, v___x_1490_);
lean_closure_set(v___f_1491_, 2, v_inst_1473_);
lean_closure_set(v___f_1491_, 3, v_onAlt_1471_);
lean_closure_set(v___f_1491_, 4, v_resTy_1469_);
lean_closure_set(v___f_1491_, 5, v_toBind_1472_);
v___f_1492_ = lean_alloc_closure((void*)(l_Lean_Elab_Tactic_Do_SplitInfo_splitWith___redArg___lam__19), 11, 10);
lean_closure_set(v___f_1492_, 0, v_u_1476_);
lean_closure_set(v___f_1492_, 1, v_resTy_1469_);
lean_closure_set(v___f_1492_, 2, v_c_1481_);
lean_closure_set(v___f_1492_, 3, v_toPure_1470_);
lean_closure_set(v___f_1492_, 4, v_inst_1474_);
lean_closure_set(v___f_1492_, 5, v_inst_1475_);
lean_closure_set(v___f_1492_, 6, v___f_1491_);
lean_closure_set(v___f_1492_, 7, v_toBind_1472_);
lean_closure_set(v___f_1492_, 8, v___f_1489_);
lean_closure_set(v___f_1492_, 9, v_inst_1473_);
v___f_1493_ = ((lean_object*)(l_Lean_Elab_Tactic_Do_SplitInfo_splitWith___redArg___lam__9___closed__3));
v___x_1494_ = lean_apply_2(v_inst_1473_, lean_box(0), v___f_1493_);
v___x_1495_ = lean_apply_4(v_toBind_1472_, lean_box(0), lean_box(0), v___x_1494_, v___f_1492_);
return v___x_1495_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Do_SplitInfo_splitWith___redArg___lam__22___boxed(lean_object* v_e_1496_, lean_object* v_useSplitter_1497_, lean_object* v_resTy_1498_, lean_object* v_toPure_1499_, lean_object* v_onAlt_1500_, lean_object* v_toBind_1501_, lean_object* v_inst_1502_, lean_object* v_inst_1503_, lean_object* v_inst_1504_, lean_object* v_u_1505_){
_start:
{
uint8_t v_useSplitter_boxed_1506_; lean_object* v_res_1507_; 
v_useSplitter_boxed_1506_ = lean_unbox(v_useSplitter_1497_);
v_res_1507_ = l_Lean_Elab_Tactic_Do_SplitInfo_splitWith___redArg___lam__22(v_e_1496_, v_useSplitter_boxed_1506_, v_resTy_1498_, v_toPure_1499_, v_onAlt_1500_, v_toBind_1501_, v_inst_1502_, v_inst_1503_, v_inst_1504_, v_u_1505_);
lean_dec_ref(v_e_1496_);
return v_res_1507_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Do_SplitInfo_splitWith___redArg___lam__21(lean_object* v_onAlt_1508_, lean_object* v_idx_1509_, lean_object* v_expAltType_1510_, lean_object* v_altFVars_1511_, lean_object* v___alt_1512_){
_start:
{
lean_object* v___x_1513_; lean_object* v___x_1514_; lean_object* v___x_1515_; lean_object* v___x_1516_; lean_object* v___x_1517_; 
v___x_1513_ = ((lean_object*)(l_Lean_Elab_Tactic_Do_SplitInfo_splitWith___redArg___lam__9___closed__2));
v___x_1514_ = lean_unsigned_to_nat(1u);
v___x_1515_ = lean_nat_add(v_idx_1509_, v___x_1514_);
v___x_1516_ = lean_name_append_index_after(v___x_1513_, v___x_1515_);
v___x_1517_ = lean_apply_4(v_onAlt_1508_, v___x_1516_, v_expAltType_1510_, v_idx_1509_, v_altFVars_1511_);
return v___x_1517_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Do_SplitInfo_splitWith___redArg___lam__21___boxed(lean_object* v_onAlt_1518_, lean_object* v_idx_1519_, lean_object* v_expAltType_1520_, lean_object* v_altFVars_1521_, lean_object* v___alt_1522_){
_start:
{
lean_object* v_res_1523_; 
v_res_1523_ = l_Lean_Elab_Tactic_Do_SplitInfo_splitWith___redArg___lam__21(v_onAlt_1518_, v_idx_1519_, v_expAltType_1520_, v_altFVars_1521_, v___alt_1522_);
lean_dec_ref(v___alt_1522_);
return v_res_1523_;
}
}
LEAN_EXPORT uint8_t l_Lean_Elab_Tactic_Do_SplitInfo_splitWith___redArg___lam__23(lean_object* v_toMatcherInfo_1524_, lean_object* v_i_1525_, lean_object* v_a_1526_, lean_object* v_x_1527_){
_start:
{
uint8_t v___x_1528_; 
v___x_1528_ = l_Lean_Expr_isFVar(v_a_1526_);
if (v___x_1528_ == 0)
{
return v___x_1528_;
}
else
{
lean_object* v_discrInfos_1529_; lean_object* v___x_1530_; uint8_t v___x_1531_; 
v_discrInfos_1529_ = lean_ctor_get(v_toMatcherInfo_1524_, 4);
v___x_1530_ = lean_array_get_size(v_discrInfos_1529_);
v___x_1531_ = lean_nat_dec_lt(v_i_1525_, v___x_1530_);
if (v___x_1531_ == 0)
{
return v___x_1528_;
}
else
{
lean_object* v___x_1532_; 
v___x_1532_ = lean_array_fget_borrowed(v_discrInfos_1529_, v_i_1525_);
if (!lean_is_scalar(v___x_1532_))
{
uint8_t v___x_1533_; 
v___x_1533_ = 0;
return v___x_1533_;
}
else
{
return v___x_1528_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Do_SplitInfo_splitWith___redArg___lam__23___boxed(lean_object* v_toMatcherInfo_1534_, lean_object* v_i_1535_, lean_object* v_a_1536_, lean_object* v_x_1537_){
_start:
{
uint8_t v_res_1538_; lean_object* v_r_1539_; 
v_res_1538_ = l_Lean_Elab_Tactic_Do_SplitInfo_splitWith___redArg___lam__23(v_toMatcherInfo_1534_, v_i_1535_, v_a_1536_, v_x_1537_);
lean_dec_ref(v_a_1536_);
lean_dec(v_i_1535_);
lean_dec_ref(v_toMatcherInfo_1534_);
v_r_1539_ = lean_box(v_res_1538_);
return v_r_1539_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Do_SplitInfo_splitWith___redArg___lam__24(lean_object* v_mask_1540_, lean_object* v_absMotiveBody_1541_, lean_object* v_toPure_1542_, lean_object* v_xs_1543_, lean_object* v___body_1544_){
_start:
{
lean_object* v___x_1545_; lean_object* v___x_1546_; lean_object* v___x_1547_; 
v___x_1545_ = l_Lean_Array_mask___redArg(v_mask_1540_, v_xs_1543_);
v___x_1546_ = lean_expr_instantiate_rev(v_absMotiveBody_1541_, v___x_1545_);
lean_dec(v___x_1545_);
v___x_1547_ = lean_apply_2(v_toPure_1542_, lean_box(0), v___x_1546_);
return v___x_1547_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Do_SplitInfo_splitWith___redArg___lam__24___boxed(lean_object* v_mask_1548_, lean_object* v_absMotiveBody_1549_, lean_object* v_toPure_1550_, lean_object* v_xs_1551_, lean_object* v___body_1552_){
_start:
{
lean_object* v_res_1553_; 
v_res_1553_ = l_Lean_Elab_Tactic_Do_SplitInfo_splitWith___redArg___lam__24(v_mask_1548_, v_absMotiveBody_1549_, v_toPure_1550_, v_xs_1551_, v___body_1552_);
lean_dec_ref(v___body_1552_);
lean_dec_ref(v_absMotiveBody_1549_);
lean_dec_ref(v_mask_1548_);
return v_res_1553_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Do_SplitInfo_splitWith___redArg___lam__25(lean_object* v_toFunctor_1554_, lean_object* v_mask_1555_, lean_object* v_toPure_1556_, lean_object* v_inst_1557_, lean_object* v_inst_1558_, lean_object* v_inst_1559_, lean_object* v_inst_1560_, lean_object* v_inst_1561_, lean_object* v_matcherApp_1562_, uint8_t v_useSplitter_1563_, lean_object* v___f_1564_, lean_object* v___f_1565_, lean_object* v_absMotiveBody_1566_){
_start:
{
lean_object* v_map_1567_; lean_object* v___f_1568_; lean_object* v___x_1569_; lean_object* v___x_1570_; lean_object* v___x_1571_; 
v_map_1567_ = lean_ctor_get(v_toFunctor_1554_, 0);
lean_inc(v_map_1567_);
lean_dec_ref(v_toFunctor_1554_);
lean_inc(v_toPure_1556_);
v___f_1568_ = lean_alloc_closure((void*)(l_Lean_Elab_Tactic_Do_SplitInfo_splitWith___redArg___lam__24___boxed), 5, 3);
lean_closure_set(v___f_1568_, 0, v_mask_1555_);
lean_closure_set(v___f_1568_, 1, v_absMotiveBody_1566_);
lean_closure_set(v___f_1568_, 2, v_toPure_1556_);
v___x_1569_ = lean_apply_1(v_toPure_1556_, lean_box(0));
lean_inc(v___x_1569_);
v___x_1570_ = l_Lean_Meta_MatcherApp_transform___redArg(v_inst_1557_, v_inst_1558_, v_inst_1559_, v_inst_1560_, v_inst_1561_, v_matcherApp_1562_, v_useSplitter_1563_, v_useSplitter_1563_, v___x_1569_, v___f_1568_, v___f_1564_, v___x_1569_);
v___x_1571_ = lean_apply_4(v_map_1567_, lean_box(0), lean_box(0), v___f_1565_, v___x_1570_);
return v___x_1571_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Do_SplitInfo_splitWith___redArg___lam__25___boxed(lean_object* v_toFunctor_1572_, lean_object* v_mask_1573_, lean_object* v_toPure_1574_, lean_object* v_inst_1575_, lean_object* v_inst_1576_, lean_object* v_inst_1577_, lean_object* v_inst_1578_, lean_object* v_inst_1579_, lean_object* v_matcherApp_1580_, lean_object* v_useSplitter_1581_, lean_object* v___f_1582_, lean_object* v___f_1583_, lean_object* v_absMotiveBody_1584_){
_start:
{
uint8_t v_useSplitter_boxed_1585_; lean_object* v_res_1586_; 
v_useSplitter_boxed_1585_ = lean_unbox(v_useSplitter_1581_);
v_res_1586_ = l_Lean_Elab_Tactic_Do_SplitInfo_splitWith___redArg___lam__25(v_toFunctor_1572_, v_mask_1573_, v_toPure_1574_, v_inst_1575_, v_inst_1576_, v_inst_1577_, v_inst_1578_, v_inst_1579_, v_matcherApp_1580_, v_useSplitter_boxed_1585_, v___f_1582_, v___f_1583_, v_absMotiveBody_1584_);
return v_res_1586_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Do_SplitInfo_splitWith___redArg(lean_object* v_inst_1588_, lean_object* v_inst_1589_, lean_object* v_inst_1590_, lean_object* v_inst_1591_, lean_object* v_inst_1592_, lean_object* v_info_1593_, lean_object* v_resTy_1594_, lean_object* v_onAlt_1595_, uint8_t v_useSplitter_1596_){
_start:
{
switch(lean_ptr_tag(v_info_1593_))
{
case 0:
{
lean_object* v_toApplicative_1597_; lean_object* v_toBind_1598_; lean_object* v_toPure_1599_; lean_object* v_e_1600_; lean_object* v___x_1601_; lean_object* v___f_1602_; lean_object* v___x_1603_; lean_object* v___x_1604_; lean_object* v___x_1605_; 
v_toApplicative_1597_ = lean_ctor_get(v_inst_1590_, 0);
lean_dec_ref(v_inst_1592_);
lean_dec_ref(v_inst_1591_);
v_toBind_1598_ = lean_ctor_get(v_inst_1590_, 1);
lean_inc_n(v_toBind_1598_, 2);
v_toPure_1599_ = lean_ctor_get(v_toApplicative_1597_, 1);
lean_inc(v_toPure_1599_);
v_e_1600_ = lean_ctor_get(v_info_1593_, 0);
lean_inc_ref(v_e_1600_);
lean_dec_ref_known(v_info_1593_, 1);
v___x_1601_ = lean_box(v_useSplitter_1596_);
lean_inc(v_inst_1588_);
lean_inc_ref(v_resTy_1594_);
v___f_1602_ = lean_alloc_closure((void*)(l_Lean_Elab_Tactic_Do_SplitInfo_splitWith___redArg___lam__9___boxed), 10, 9);
lean_closure_set(v___f_1602_, 0, v_e_1600_);
lean_closure_set(v___f_1602_, 1, v___x_1601_);
lean_closure_set(v___f_1602_, 2, v_resTy_1594_);
lean_closure_set(v___f_1602_, 3, v_toPure_1599_);
lean_closure_set(v___f_1602_, 4, v_onAlt_1595_);
lean_closure_set(v___f_1602_, 5, v_toBind_1598_);
lean_closure_set(v___f_1602_, 6, v_inst_1588_);
lean_closure_set(v___f_1602_, 7, v_inst_1589_);
lean_closure_set(v___f_1602_, 8, v_inst_1590_);
v___x_1603_ = lean_alloc_closure((void*)(l_Lean_Meta_getLevel___boxed), 6, 1);
lean_closure_set(v___x_1603_, 0, v_resTy_1594_);
v___x_1604_ = lean_apply_2(v_inst_1588_, lean_box(0), v___x_1603_);
v___x_1605_ = lean_apply_4(v_toBind_1598_, lean_box(0), lean_box(0), v___x_1604_, v___f_1602_);
return v___x_1605_;
}
case 1:
{
lean_object* v_toApplicative_1606_; lean_object* v_toBind_1607_; lean_object* v_toPure_1608_; lean_object* v_e_1609_; lean_object* v___f_1610_; lean_object* v___f_1611_; lean_object* v___x_1612_; lean_object* v___x_1613_; lean_object* v___x_1614_; 
v_toApplicative_1606_ = lean_ctor_get(v_inst_1590_, 0);
lean_dec_ref(v_inst_1592_);
lean_dec_ref(v_inst_1591_);
v_toBind_1607_ = lean_ctor_get(v_inst_1590_, 1);
lean_inc_n(v_toBind_1607_, 3);
v_toPure_1608_ = lean_ctor_get(v_toApplicative_1606_, 1);
lean_inc(v_toPure_1608_);
v_e_1609_ = lean_ctor_get(v_info_1593_, 0);
lean_inc_ref(v_e_1609_);
lean_dec_ref_known(v_info_1593_, 1);
lean_inc_ref_n(v_resTy_1594_, 2);
lean_inc(v_onAlt_1595_);
lean_inc_n(v_inst_1588_, 2);
v___f_1610_ = lean_alloc_closure((void*)(l_Lean_Elab_Tactic_Do_SplitInfo_splitWith___redArg___lam__11), 5, 4);
lean_closure_set(v___f_1610_, 0, v_inst_1588_);
lean_closure_set(v___f_1610_, 1, v_onAlt_1595_);
lean_closure_set(v___f_1610_, 2, v_resTy_1594_);
lean_closure_set(v___f_1610_, 3, v_toBind_1607_);
v___f_1611_ = lean_alloc_closure((void*)(l_Lean_Elab_Tactic_Do_SplitInfo_splitWith___redArg___lam__17___boxed), 10, 9);
lean_closure_set(v___f_1611_, 0, v_inst_1588_);
lean_closure_set(v___f_1611_, 1, v_onAlt_1595_);
lean_closure_set(v___f_1611_, 2, v_resTy_1594_);
lean_closure_set(v___f_1611_, 3, v_toBind_1607_);
lean_closure_set(v___f_1611_, 4, v_e_1609_);
lean_closure_set(v___f_1611_, 5, v_toPure_1608_);
lean_closure_set(v___f_1611_, 6, v_inst_1589_);
lean_closure_set(v___f_1611_, 7, v_inst_1590_);
lean_closure_set(v___f_1611_, 8, v___f_1610_);
v___x_1612_ = lean_alloc_closure((void*)(l_Lean_Meta_getLevel___boxed), 6, 1);
lean_closure_set(v___x_1612_, 0, v_resTy_1594_);
v___x_1613_ = lean_apply_2(v_inst_1588_, lean_box(0), v___x_1612_);
v___x_1614_ = lean_apply_4(v_toBind_1607_, lean_box(0), lean_box(0), v___x_1613_, v___f_1611_);
return v___x_1614_;
}
case 2:
{
lean_object* v_toApplicative_1615_; lean_object* v_toBind_1616_; lean_object* v_toPure_1617_; lean_object* v_e_1618_; lean_object* v___x_1619_; lean_object* v___f_1620_; lean_object* v___x_1621_; lean_object* v___x_1622_; lean_object* v___x_1623_; 
v_toApplicative_1615_ = lean_ctor_get(v_inst_1590_, 0);
lean_dec_ref(v_inst_1592_);
lean_dec_ref(v_inst_1591_);
v_toBind_1616_ = lean_ctor_get(v_inst_1590_, 1);
lean_inc_n(v_toBind_1616_, 2);
v_toPure_1617_ = lean_ctor_get(v_toApplicative_1615_, 1);
lean_inc(v_toPure_1617_);
v_e_1618_ = lean_ctor_get(v_info_1593_, 0);
lean_inc_ref(v_e_1618_);
lean_dec_ref_known(v_info_1593_, 1);
v___x_1619_ = lean_box(v_useSplitter_1596_);
lean_inc(v_inst_1588_);
lean_inc_ref(v_resTy_1594_);
v___f_1620_ = lean_alloc_closure((void*)(l_Lean_Elab_Tactic_Do_SplitInfo_splitWith___redArg___lam__22___boxed), 10, 9);
lean_closure_set(v___f_1620_, 0, v_e_1618_);
lean_closure_set(v___f_1620_, 1, v___x_1619_);
lean_closure_set(v___f_1620_, 2, v_resTy_1594_);
lean_closure_set(v___f_1620_, 3, v_toPure_1617_);
lean_closure_set(v___f_1620_, 4, v_onAlt_1595_);
lean_closure_set(v___f_1620_, 5, v_toBind_1616_);
lean_closure_set(v___f_1620_, 6, v_inst_1588_);
lean_closure_set(v___f_1620_, 7, v_inst_1589_);
lean_closure_set(v___f_1620_, 8, v_inst_1590_);
v___x_1621_ = lean_alloc_closure((void*)(l_Lean_Meta_getLevel___boxed), 6, 1);
lean_closure_set(v___x_1621_, 0, v_resTy_1594_);
v___x_1622_ = lean_apply_2(v_inst_1588_, lean_box(0), v___x_1621_);
v___x_1623_ = lean_apply_4(v_toBind_1616_, lean_box(0), lean_box(0), v___x_1622_, v___f_1620_);
return v___x_1623_;
}
case 3:
{
lean_object* v_toApplicative_1624_; lean_object* v_matcherApp_1625_; lean_object* v_toBind_1626_; lean_object* v_toFunctor_1627_; lean_object* v_toPure_1628_; lean_object* v_toMatcherInfo_1629_; lean_object* v_discrs_1630_; lean_object* v___f_1631_; lean_object* v___f_1632_; lean_object* v___f_1633_; lean_object* v___x_1634_; size_t v_sz_1635_; size_t v___x_1636_; lean_object* v_mask_1637_; lean_object* v___x_1638_; lean_object* v___f_1639_; lean_object* v_maskedDiscrs_1640_; lean_object* v___x_1641_; lean_object* v___x_1642_; lean_object* v___x_1643_; 
v_toApplicative_1624_ = lean_ctor_get(v_inst_1590_, 0);
v_matcherApp_1625_ = lean_ctor_get(v_info_1593_, 0);
lean_inc_ref(v_matcherApp_1625_);
lean_dec_ref_known(v_info_1593_, 1);
v_toBind_1626_ = lean_ctor_get(v_inst_1590_, 1);
lean_inc(v_toBind_1626_);
v_toFunctor_1627_ = lean_ctor_get(v_toApplicative_1624_, 0);
lean_inc_ref(v_toFunctor_1627_);
v_toPure_1628_ = lean_ctor_get(v_toApplicative_1624_, 1);
lean_inc(v_toPure_1628_);
v_toMatcherInfo_1629_ = lean_ctor_get(v_matcherApp_1625_, 0);
v_discrs_1630_ = lean_ctor_get(v_matcherApp_1625_, 5);
lean_inc_ref_n(v_discrs_1630_, 2);
v___f_1631_ = lean_alloc_closure((void*)(l_Lean_Elab_Tactic_Do_SplitInfo_splitWith___redArg___lam__21___boxed), 5, 1);
lean_closure_set(v___f_1631_, 0, v_onAlt_1595_);
v___f_1632_ = ((lean_object*)(l_Lean_Elab_Tactic_Do_SplitInfo_splitWith___redArg___closed__0));
lean_inc_ref(v_toMatcherInfo_1629_);
v___f_1633_ = lean_alloc_closure((void*)(l_Lean_Elab_Tactic_Do_SplitInfo_splitWith___redArg___lam__23___boxed), 4, 1);
lean_closure_set(v___f_1633_, 0, v_toMatcherInfo_1629_);
v___x_1634_ = ((lean_object*)(l_Lean_Elab_Tactic_Do_SplitInfo_withAbstract___redArg___lam__23___closed__9));
v_sz_1635_ = lean_array_size(v_discrs_1630_);
v___x_1636_ = ((size_t)0ULL);
v_mask_1637_ = l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map(lean_box(0), lean_box(0), lean_box(0), v___x_1634_, v_discrs_1630_, v___f_1633_, v_sz_1635_, v___x_1636_, v_discrs_1630_);
v___x_1638_ = lean_box(v_useSplitter_1596_);
lean_inc(v_inst_1588_);
lean_inc(v_mask_1637_);
v___f_1639_ = lean_alloc_closure((void*)(l_Lean_Elab_Tactic_Do_SplitInfo_splitWith___redArg___lam__25___boxed), 13, 12);
lean_closure_set(v___f_1639_, 0, v_toFunctor_1627_);
lean_closure_set(v___f_1639_, 1, v_mask_1637_);
lean_closure_set(v___f_1639_, 2, v_toPure_1628_);
lean_closure_set(v___f_1639_, 3, v_inst_1588_);
lean_closure_set(v___f_1639_, 4, v_inst_1589_);
lean_closure_set(v___f_1639_, 5, v_inst_1590_);
lean_closure_set(v___f_1639_, 6, v_inst_1591_);
lean_closure_set(v___f_1639_, 7, v_inst_1592_);
lean_closure_set(v___f_1639_, 8, v_matcherApp_1625_);
lean_closure_set(v___f_1639_, 9, v___x_1638_);
lean_closure_set(v___f_1639_, 10, v___f_1631_);
lean_closure_set(v___f_1639_, 11, v___f_1632_);
v_maskedDiscrs_1640_ = l_Lean_Array_mask___redArg(v_mask_1637_, v_discrs_1630_);
lean_dec(v_mask_1637_);
v___x_1641_ = lean_alloc_closure((void*)(l_Lean_Expr_abstractM___boxed), 7, 2);
lean_closure_set(v___x_1641_, 0, v_resTy_1594_);
lean_closure_set(v___x_1641_, 1, v_maskedDiscrs_1640_);
v___x_1642_ = lean_apply_2(v_inst_1588_, lean_box(0), v___x_1641_);
v___x_1643_ = lean_apply_4(v_toBind_1626_, lean_box(0), lean_box(0), v___x_1642_, v___f_1639_);
return v___x_1643_;
}
default: LEAN_UNREACHABLE();
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Do_SplitInfo_splitWith___redArg___boxed(lean_object* v_inst_1644_, lean_object* v_inst_1645_, lean_object* v_inst_1646_, lean_object* v_inst_1647_, lean_object* v_inst_1648_, lean_object* v_info_1649_, lean_object* v_resTy_1650_, lean_object* v_onAlt_1651_, lean_object* v_useSplitter_1652_){
_start:
{
uint8_t v_useSplitter_boxed_1653_; lean_object* v_res_1654_; 
v_useSplitter_boxed_1653_ = lean_unbox(v_useSplitter_1652_);
v_res_1654_ = l_Lean_Elab_Tactic_Do_SplitInfo_splitWith___redArg(v_inst_1644_, v_inst_1645_, v_inst_1646_, v_inst_1647_, v_inst_1648_, v_info_1649_, v_resTy_1650_, v_onAlt_1651_, v_useSplitter_boxed_1653_);
return v_res_1654_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Do_SplitInfo_splitWith(lean_object* v_n_1655_, lean_object* v_inst_1656_, lean_object* v_inst_1657_, lean_object* v_inst_1658_, lean_object* v_inst_1659_, lean_object* v_inst_1660_, lean_object* v_inst_1661_, lean_object* v_inst_1662_, lean_object* v_inst_1663_, lean_object* v_info_1664_, lean_object* v_resTy_1665_, lean_object* v_onAlt_1666_, uint8_t v_useSplitter_1667_){
_start:
{
lean_object* v___x_1668_; 
v___x_1668_ = l_Lean_Elab_Tactic_Do_SplitInfo_splitWith___redArg(v_inst_1656_, v_inst_1657_, v_inst_1658_, v_inst_1659_, v_inst_1660_, v_info_1664_, v_resTy_1665_, v_onAlt_1666_, v_useSplitter_1667_);
return v___x_1668_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Do_SplitInfo_splitWith___boxed(lean_object* v_n_1669_, lean_object* v_inst_1670_, lean_object* v_inst_1671_, lean_object* v_inst_1672_, lean_object* v_inst_1673_, lean_object* v_inst_1674_, lean_object* v_inst_1675_, lean_object* v_inst_1676_, lean_object* v_inst_1677_, lean_object* v_info_1678_, lean_object* v_resTy_1679_, lean_object* v_onAlt_1680_, lean_object* v_useSplitter_1681_){
_start:
{
uint8_t v_useSplitter_boxed_1682_; lean_object* v_res_1683_; 
v_useSplitter_boxed_1682_ = lean_unbox(v_useSplitter_1681_);
v_res_1683_ = l_Lean_Elab_Tactic_Do_SplitInfo_splitWith(v_n_1669_, v_inst_1670_, v_inst_1671_, v_inst_1672_, v_inst_1673_, v_inst_1674_, v_inst_1675_, v_inst_1676_, v_inst_1677_, v_info_1678_, v_resTy_1679_, v_onAlt_1680_, v_useSplitter_boxed_1682_);
lean_dec_ref(v_inst_1677_);
lean_dec(v_inst_1676_);
lean_dec_ref(v_inst_1675_);
return v_res_1683_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_Do_SplitInfo_simpDiscrs_x3f(lean_object* v_info_1684_, lean_object* v_e_1685_, lean_object* v_a_1686_, lean_object* v_a_1687_, lean_object* v_a_1688_, lean_object* v_a_1689_, lean_object* v_a_1690_, lean_object* v_a_1691_, lean_object* v_a_1692_){
_start:
{
if (lean_ptr_tag(v_info_1684_) == 3)
{
lean_object* v_matcherApp_1694_; lean_object* v_toMatcherInfo_1695_; 
v_matcherApp_1694_ = lean_ctor_get(v_info_1684_, 0);
lean_inc_ref(v_matcherApp_1694_);
lean_dec_ref_known(v_info_1684_, 1);
v_toMatcherInfo_1695_ = lean_ctor_get(v_matcherApp_1694_, 0);
lean_inc_ref(v_toMatcherInfo_1695_);
lean_dec_ref(v_matcherApp_1694_);
return l_Lean_Meta_Simp_simpMatchDiscrs_x3f(v_toMatcherInfo_1695_, v_e_1685_, v_a_1686_, v_a_1687_, v_a_1688_, v_a_1689_, v_a_1690_, v_a_1691_, v_a_1692_);
}
else
{
lean_object* v___x_1698_; uint8_t v_tag_1699_; 
lean_dec_ref(v_info_1684_);
v___x_1698_ = lean_box(0);
v_tag_1699_ = 0;
struct lean_results_1 _res = {v___x_1698_, v_tag_1699_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Do_SplitInfo_simpDiscrs_x3f___boxed(lean_object* v_info_1700_, lean_object* v_e_1701_, lean_object* v_a_1702_, lean_object* v_a_1703_, lean_object* v_a_1704_, lean_object* v_a_1705_, lean_object* v_a_1706_, lean_object* v_a_1707_, lean_object* v_a_1708_, lean_object* v_a_1709_){
_start:
{
lean_object* v_res_1710_; 
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_Do_SplitInfo_simpDiscrs_x3f(v_info_1700_, v_e_1701_, v_a_1702_, v_a_1703_, v_a_1704_, v_a_1705_, v_a_1706_, v_a_1707_, v_a_1708_);
v_res_1710_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1710_, 0, _res.v0);
}
lean_dec(v_a_1708_);
lean_dec_ref(v_a_1707_);
lean_dec(v_a_1706_);
lean_dec_ref(v_a_1705_);
lean_dec(v_a_1704_);
lean_dec_ref(v_a_1703_);
lean_dec(v_a_1702_);
lean_dec_ref(v_e_1701_);
return v_res_1710_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_getMatcherInfo_x3f___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_Tactic_Do_getSplitInfo_x3f_spec__0_spec__2___redArg(lean_object* v_declName_1711_, lean_object* v___y_1712_){
_start:
{
lean_object* v___x_1714_; lean_object* v_env_1715_; lean_object* v___x_1716_; uint8_t v_tag_1717_; 
v___x_1714_ = lean_st_ref_get(v___y_1712_);
v_env_1715_ = lean_ctor_get(v___x_1714_, 0);
lean_inc_ref(v_env_1715_);
lean_dec(v___x_1714_);
v___x_1716_ = l_Lean_Meta_Match_Extension_getMatcherInfo_x3f(v_env_1715_, v_declName_1711_);
lean_dec_ref(v_env_1715_);
v_tag_1717_ = 0;
struct lean_results_1 _res = {v___x_1716_, v_tag_1717_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_getMatcherInfo_x3f___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_Tactic_Do_getSplitInfo_x3f_spec__0_spec__2___redArg___boxed(lean_object* v_declName_1718_, lean_object* v___y_1719_, lean_object* v___y_1720_){
_start:
{
lean_object* v_res_1721_; 
{
struct lean_results_1 _res = l_Lean_Meta_getMatcherInfo_x3f___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_Tactic_Do_getSplitInfo_x3f_spec__0_spec__2___redArg(v_declName_1718_, v___y_1719_);
v_res_1721_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1721_, 0, _res.v0);
}
lean_dec(v___y_1719_);
return v_res_1721_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_Tactic_Do_getSplitInfo_x3f_spec__0_spec__0_spec__1_spec__4_spec__6_spec__8_spec__10_spec__11(lean_object* v_msgData_1722_, lean_object* v___y_1723_, lean_object* v___y_1724_, lean_object* v___y_1725_, lean_object* v___y_1726_){
_start:
{
lean_object* v___x_1728_; lean_object* v_env_1729_; uint8_t v___x_1730_; lean_object* v_env_1731_; lean_object* v___x_1732_; lean_object* v_toCold_1733_; lean_object* v_mctx_1734_; lean_object* v_lctx_1735_; lean_object* v_options_1736_; lean_object* v___x_1737_; lean_object* v___x_1738_; uint8_t v_tag_1739_; 
v___x_1728_ = lean_st_ref_get(v___y_1726_);
v_env_1729_ = lean_ctor_get(v___x_1728_, 0);
lean_inc_ref(v_env_1729_);
lean_dec(v___x_1728_);
v___x_1730_ = 0;
v_env_1731_ = l_Lean_Environment_setRecordingDeps(v_env_1729_, v___x_1730_);
v___x_1732_ = lean_st_ref_get(v___y_1724_);
v_toCold_1733_ = lean_ctor_get(v___y_1725_, 0);
v_mctx_1734_ = lean_ctor_get(v___x_1732_, 0);
lean_inc_ref(v_mctx_1734_);
lean_dec(v___x_1732_);
v_lctx_1735_ = lean_ctor_get(v___y_1723_, 2);
v_options_1736_ = lean_ctor_get(v_toCold_1733_, 2);
lean_inc_ref(v_options_1736_);
lean_inc_ref(v_lctx_1735_);
v___x_1737_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_1737_, 0, v_env_1731_);
lean_ctor_set(v___x_1737_, 1, v_mctx_1734_);
lean_ctor_set(v___x_1737_, 2, v_lctx_1735_);
lean_ctor_set(v___x_1737_, 3, v_options_1736_);
v___x_1738_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_1738_, 0, v___x_1737_);
lean_ctor_set(v___x_1738_, 1, v_msgData_1722_);
v_tag_1739_ = 0;
struct lean_results_1 _res = {v___x_1738_, v_tag_1739_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_Tactic_Do_getSplitInfo_x3f_spec__0_spec__0_spec__1_spec__4_spec__6_spec__8_spec__10_spec__11___boxed(lean_object* v_msgData_1740_, lean_object* v___y_1741_, lean_object* v___y_1742_, lean_object* v___y_1743_, lean_object* v___y_1744_, lean_object* v___y_1745_){
_start:
{
lean_object* v_res_1746_; 
{
struct lean_results_1 _res = l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_Tactic_Do_getSplitInfo_x3f_spec__0_spec__0_spec__1_spec__4_spec__6_spec__8_spec__10_spec__11(v_msgData_1740_, v___y_1741_, v___y_1742_, v___y_1743_, v___y_1744_);
v_res_1746_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1746_, 0, _res.v0);
}
lean_dec(v___y_1744_);
lean_dec_ref(v___y_1743_);
lean_dec(v___y_1742_);
lean_dec_ref(v___y_1741_);
return v_res_1746_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_Tactic_Do_getSplitInfo_x3f_spec__0_spec__0_spec__1_spec__4_spec__6_spec__8_spec__10___redArg(lean_object* v_msg_1747_, lean_object* v___y_1748_, lean_object* v___y_1749_, lean_object* v___y_1750_, lean_object* v___y_1751_){
_start:
{
lean_object* v_ref_1753_; lean_object* v___y_1754_; uint8_t v___y_1755_; lean_object* v___x_1756_; uint8_t v_tag_1757_; 
v_ref_1753_ = lean_ctor_get(v___y_1750_, 2);
{
struct lean_results_1 _res = l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_Tactic_Do_getSplitInfo_x3f_spec__0_spec__0_spec__1_spec__4_spec__6_spec__8_spec__10_spec__11(v_msg_1747_, v___y_1748_, v___y_1749_, v___y_1750_, v___y_1751_);
v___y_1754_ = _res.v0;
v___y_1755_ = _res.v1;
}
lean_inc(v_ref_1753_);
v___x_1756_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1756_, 0, v_ref_1753_);
lean_ctor_set(v___x_1756_, 1, v___y_1754_);
v_tag_1757_ = 1;
struct lean_results_1 _res = {v___x_1756_, v_tag_1757_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_Tactic_Do_getSplitInfo_x3f_spec__0_spec__0_spec__1_spec__4_spec__6_spec__8_spec__10___redArg___boxed(lean_object* v_msg_1758_, lean_object* v___y_1759_, lean_object* v___y_1760_, lean_object* v___y_1761_, lean_object* v___y_1762_, lean_object* v___y_1763_){
_start:
{
lean_object* v_res_1764_; 
{
struct lean_results_1 _res = l_Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_Tactic_Do_getSplitInfo_x3f_spec__0_spec__0_spec__1_spec__4_spec__6_spec__8_spec__10___redArg(v_msg_1758_, v___y_1759_, v___y_1760_, v___y_1761_, v___y_1762_);
v_res_1764_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1764_, 0, _res.v0);
}
lean_dec(v___y_1762_);
lean_dec_ref(v___y_1761_);
lean_dec(v___y_1760_);
lean_dec_ref(v___y_1759_);
return v_res_1764_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_Tactic_Do_getSplitInfo_x3f_spec__0_spec__0_spec__1_spec__4_spec__6_spec__8___redArg(lean_object* v_ref_1765_, lean_object* v_msg_1766_, lean_object* v___y_1767_, lean_object* v___y_1768_, lean_object* v___y_1769_, lean_object* v___y_1770_){
_start:
{
lean_object* v_toCold_1772_; lean_object* v_currRecDepth_1773_; lean_object* v_ref_1774_; uint16_t v_optionFlags_1775_; uint8_t v_suppressElabErrors_1776_; uint8_t v_checkDeprecated_1777_; uint8_t v_isRecordingDeps_1778_; lean_object* v_ref_1779_; lean_object* v___x_1780_; lean_object* v___y_1781_; uint8_t v___y_1782_; 
v_toCold_1772_ = lean_ctor_get(v___y_1769_, 0);
v_currRecDepth_1773_ = lean_ctor_get(v___y_1769_, 1);
v_ref_1774_ = lean_ctor_get(v___y_1769_, 2);
v_optionFlags_1775_ = lean_ctor_get_uint16(v___y_1769_, sizeof(void*)*3);
v_suppressElabErrors_1776_ = lean_ctor_get_uint8(v___y_1769_, sizeof(void*)*3 + 2);
v_checkDeprecated_1777_ = lean_ctor_get_uint8(v___y_1769_, sizeof(void*)*3 + 3);
v_isRecordingDeps_1778_ = lean_ctor_get_uint8(v___y_1769_, sizeof(void*)*3 + 4);
v_ref_1779_ = l_Lean_replaceRef(v_ref_1765_, v_ref_1774_);
lean_inc(v_currRecDepth_1773_);
lean_inc_ref(v_toCold_1772_);
v___x_1780_ = lean_alloc_ctor(0, 3, 5);
lean_ctor_set(v___x_1780_, 0, v_toCold_1772_);
lean_ctor_set(v___x_1780_, 1, v_currRecDepth_1773_);
lean_ctor_set(v___x_1780_, 2, v_ref_1779_);
lean_ctor_set_uint16(v___x_1780_, sizeof(void*)*3, v_optionFlags_1775_);
lean_ctor_set_uint8(v___x_1780_, sizeof(void*)*3 + 2, v_suppressElabErrors_1776_);
lean_ctor_set_uint8(v___x_1780_, sizeof(void*)*3 + 3, v_checkDeprecated_1777_);
lean_ctor_set_uint8(v___x_1780_, sizeof(void*)*3 + 4, v_isRecordingDeps_1778_);
{
struct lean_results_1 _res = l_Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_Tactic_Do_getSplitInfo_x3f_spec__0_spec__0_spec__1_spec__4_spec__6_spec__8_spec__10___redArg(v_msg_1766_, v___y_1767_, v___y_1768_, v___x_1780_, v___y_1770_);
v___y_1781_ = _res.v0;
v___y_1782_ = _res.v1;
}
lean_dec_ref_known(v___x_1780_, 3);
struct lean_results_1 _res = {v___y_1781_, v___y_1782_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_Tactic_Do_getSplitInfo_x3f_spec__0_spec__0_spec__1_spec__4_spec__6_spec__8___redArg___boxed(lean_object* v_ref_1783_, lean_object* v_msg_1784_, lean_object* v___y_1785_, lean_object* v___y_1786_, lean_object* v___y_1787_, lean_object* v___y_1788_, lean_object* v___y_1789_){
_start:
{
lean_object* v_res_1790_; 
{
struct lean_results_1 _res = l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_Tactic_Do_getSplitInfo_x3f_spec__0_spec__0_spec__1_spec__4_spec__6_spec__8___redArg(v_ref_1783_, v_msg_1784_, v___y_1785_, v___y_1786_, v___y_1787_, v___y_1788_);
v_res_1790_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1790_, 0, _res.v0);
}
lean_dec(v___y_1788_);
lean_dec_ref(v___y_1787_);
lean_dec(v___y_1786_);
lean_dec_ref(v___y_1785_);
lean_dec(v_ref_1783_);
return v_res_1790_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_Tactic_Do_getSplitInfo_x3f_spec__0_spec__0_spec__1_spec__4_spec__6_spec__7_spec__8___redArg___closed__0(void){
_start:
{
lean_object* v___x_1791_; 
v___x_1791_ = l_Lean_PersistentHashMap_mkEmptyEntriesArray___redArg();
return v___x_1791_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_Tactic_Do_getSplitInfo_x3f_spec__0_spec__0_spec__1_spec__4_spec__6_spec__7_spec__8___redArg___closed__1(void){
_start:
{
lean_object* v___x_1792_; lean_object* v___x_1793_; 
v___x_1792_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_Tactic_Do_getSplitInfo_x3f_spec__0_spec__0_spec__1_spec__4_spec__6_spec__7_spec__8___redArg___closed__0, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_Tactic_Do_getSplitInfo_x3f_spec__0_spec__0_spec__1_spec__4_spec__6_spec__7_spec__8___redArg___closed__0_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_Tactic_Do_getSplitInfo_x3f_spec__0_spec__0_spec__1_spec__4_spec__6_spec__7_spec__8___redArg___closed__0);
v___x_1793_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1793_, 0, v___x_1792_);
return v___x_1793_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_Tactic_Do_getSplitInfo_x3f_spec__0_spec__0_spec__1_spec__4_spec__6_spec__7_spec__8___redArg___closed__2(void){
_start:
{
lean_object* v___x_1794_; lean_object* v___x_1795_; lean_object* v___x_1796_; 
v___x_1794_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_Tactic_Do_getSplitInfo_x3f_spec__0_spec__0_spec__1_spec__4_spec__6_spec__7_spec__8___redArg___closed__1, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_Tactic_Do_getSplitInfo_x3f_spec__0_spec__0_spec__1_spec__4_spec__6_spec__7_spec__8___redArg___closed__1_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_Tactic_Do_getSplitInfo_x3f_spec__0_spec__0_spec__1_spec__4_spec__6_spec__7_spec__8___redArg___closed__1);
v___x_1795_ = lean_unsigned_to_nat(0u);
v___x_1796_ = lean_alloc_ctor(0, 11, 0);
lean_ctor_set(v___x_1796_, 0, v___x_1795_);
lean_ctor_set(v___x_1796_, 1, v___x_1795_);
lean_ctor_set(v___x_1796_, 2, v___x_1795_);
lean_ctor_set(v___x_1796_, 3, v___x_1795_);
lean_ctor_set(v___x_1796_, 4, v___x_1794_);
lean_ctor_set(v___x_1796_, 5, v___x_1794_);
lean_ctor_set(v___x_1796_, 6, v___x_1794_);
lean_ctor_set(v___x_1796_, 7, v___x_1794_);
lean_ctor_set(v___x_1796_, 8, v___x_1794_);
lean_ctor_set(v___x_1796_, 9, v___x_1794_);
lean_ctor_set(v___x_1796_, 10, v___x_1794_);
return v___x_1796_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_Tactic_Do_getSplitInfo_x3f_spec__0_spec__0_spec__1_spec__4_spec__6_spec__7_spec__8___redArg___closed__3(void){
_start:
{
lean_object* v___x_1797_; lean_object* v___x_1798_; lean_object* v___x_1799_; 
v___x_1797_ = lean_unsigned_to_nat(32u);
v___x_1798_ = lean_mk_empty_array_with_capacity(v___x_1797_);
v___x_1799_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1799_, 0, v___x_1798_);
return v___x_1799_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_Tactic_Do_getSplitInfo_x3f_spec__0_spec__0_spec__1_spec__4_spec__6_spec__7_spec__8___redArg___closed__4(void){
_start:
{
size_t v___x_1800_; lean_object* v___x_1801_; lean_object* v___x_1802_; lean_object* v___x_1803_; lean_object* v___x_1804_; lean_object* v___x_1805_; 
v___x_1800_ = ((size_t)5ULL);
v___x_1801_ = lean_unsigned_to_nat(0u);
v___x_1802_ = lean_unsigned_to_nat(32u);
v___x_1803_ = lean_mk_empty_array_with_capacity(v___x_1802_);
v___x_1804_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_Tactic_Do_getSplitInfo_x3f_spec__0_spec__0_spec__1_spec__4_spec__6_spec__7_spec__8___redArg___closed__3, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_Tactic_Do_getSplitInfo_x3f_spec__0_spec__0_spec__1_spec__4_spec__6_spec__7_spec__8___redArg___closed__3_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_Tactic_Do_getSplitInfo_x3f_spec__0_spec__0_spec__1_spec__4_spec__6_spec__7_spec__8___redArg___closed__3);
v___x_1805_ = lean_alloc_ctor(0, 4, sizeof(size_t)*1);
lean_ctor_set(v___x_1805_, 0, v___x_1804_);
lean_ctor_set(v___x_1805_, 1, v___x_1803_);
lean_ctor_set(v___x_1805_, 2, v___x_1801_);
lean_ctor_set(v___x_1805_, 3, v___x_1801_);
lean_ctor_set_usize(v___x_1805_, 4, v___x_1800_);
return v___x_1805_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_Tactic_Do_getSplitInfo_x3f_spec__0_spec__0_spec__1_spec__4_spec__6_spec__7_spec__8___redArg___closed__5(void){
_start:
{
lean_object* v___x_1806_; lean_object* v___x_1807_; lean_object* v___x_1808_; lean_object* v___x_1809_; 
v___x_1806_ = lean_box(1);
v___x_1807_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_Tactic_Do_getSplitInfo_x3f_spec__0_spec__0_spec__1_spec__4_spec__6_spec__7_spec__8___redArg___closed__4, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_Tactic_Do_getSplitInfo_x3f_spec__0_spec__0_spec__1_spec__4_spec__6_spec__7_spec__8___redArg___closed__4_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_Tactic_Do_getSplitInfo_x3f_spec__0_spec__0_spec__1_spec__4_spec__6_spec__7_spec__8___redArg___closed__4);
v___x_1808_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_Tactic_Do_getSplitInfo_x3f_spec__0_spec__0_spec__1_spec__4_spec__6_spec__7_spec__8___redArg___closed__1, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_Tactic_Do_getSplitInfo_x3f_spec__0_spec__0_spec__1_spec__4_spec__6_spec__7_spec__8___redArg___closed__1_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_Tactic_Do_getSplitInfo_x3f_spec__0_spec__0_spec__1_spec__4_spec__6_spec__7_spec__8___redArg___closed__1);
v___x_1809_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_1809_, 0, v___x_1808_);
lean_ctor_set(v___x_1809_, 1, v___x_1807_);
lean_ctor_set(v___x_1809_, 2, v___x_1806_);
return v___x_1809_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_Tactic_Do_getSplitInfo_x3f_spec__0_spec__0_spec__1_spec__4_spec__6_spec__7_spec__8___redArg___closed__7(void){
_start:
{
lean_object* v___x_1811_; lean_object* v___x_1812_; 
v___x_1811_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_Tactic_Do_getSplitInfo_x3f_spec__0_spec__0_spec__1_spec__4_spec__6_spec__7_spec__8___redArg___closed__6));
v___x_1812_ = l_Lean_stringToMessageData(v___x_1811_);
return v___x_1812_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_Tactic_Do_getSplitInfo_x3f_spec__0_spec__0_spec__1_spec__4_spec__6_spec__7_spec__8___redArg___closed__9(void){
_start:
{
lean_object* v___x_1814_; lean_object* v___x_1815_; 
v___x_1814_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_Tactic_Do_getSplitInfo_x3f_spec__0_spec__0_spec__1_spec__4_spec__6_spec__7_spec__8___redArg___closed__8));
v___x_1815_ = l_Lean_stringToMessageData(v___x_1814_);
return v___x_1815_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_Tactic_Do_getSplitInfo_x3f_spec__0_spec__0_spec__1_spec__4_spec__6_spec__7_spec__8___redArg___closed__11(void){
_start:
{
lean_object* v___x_1817_; lean_object* v___x_1818_; 
v___x_1817_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_Tactic_Do_getSplitInfo_x3f_spec__0_spec__0_spec__1_spec__4_spec__6_spec__7_spec__8___redArg___closed__10));
v___x_1818_ = l_Lean_stringToMessageData(v___x_1817_);
return v___x_1818_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_Tactic_Do_getSplitInfo_x3f_spec__0_spec__0_spec__1_spec__4_spec__6_spec__7_spec__8___redArg___closed__13(void){
_start:
{
lean_object* v___x_1820_; lean_object* v___x_1821_; 
v___x_1820_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_Tactic_Do_getSplitInfo_x3f_spec__0_spec__0_spec__1_spec__4_spec__6_spec__7_spec__8___redArg___closed__12));
v___x_1821_ = l_Lean_stringToMessageData(v___x_1820_);
return v___x_1821_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_Tactic_Do_getSplitInfo_x3f_spec__0_spec__0_spec__1_spec__4_spec__6_spec__7_spec__8___redArg___closed__15(void){
_start:
{
lean_object* v___x_1823_; lean_object* v___x_1824_; 
v___x_1823_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_Tactic_Do_getSplitInfo_x3f_spec__0_spec__0_spec__1_spec__4_spec__6_spec__7_spec__8___redArg___closed__14));
v___x_1824_ = l_Lean_stringToMessageData(v___x_1823_);
return v___x_1824_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_Tactic_Do_getSplitInfo_x3f_spec__0_spec__0_spec__1_spec__4_spec__6_spec__7_spec__8___redArg___closed__17(void){
_start:
{
lean_object* v___x_1826_; lean_object* v___x_1827_; 
v___x_1826_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_Tactic_Do_getSplitInfo_x3f_spec__0_spec__0_spec__1_spec__4_spec__6_spec__7_spec__8___redArg___closed__16));
v___x_1827_ = l_Lean_stringToMessageData(v___x_1826_);
return v___x_1827_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_Tactic_Do_getSplitInfo_x3f_spec__0_spec__0_spec__1_spec__4_spec__6_spec__7_spec__8___redArg___closed__19(void){
_start:
{
lean_object* v___x_1829_; lean_object* v___x_1830_; 
v___x_1829_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_Tactic_Do_getSplitInfo_x3f_spec__0_spec__0_spec__1_spec__4_spec__6_spec__7_spec__8___redArg___closed__18));
v___x_1830_ = l_Lean_stringToMessageData(v___x_1829_);
return v___x_1830_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_Tactic_Do_getSplitInfo_x3f_spec__0_spec__0_spec__1_spec__4_spec__6_spec__7_spec__8___redArg___closed__21(void){
_start:
{
lean_object* v___x_1832_; lean_object* v___x_1833_; 
v___x_1832_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_Tactic_Do_getSplitInfo_x3f_spec__0_spec__0_spec__1_spec__4_spec__6_spec__7_spec__8___redArg___closed__20));
v___x_1833_ = l_Lean_stringToMessageData(v___x_1832_);
return v___x_1833_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_Tactic_Do_getSplitInfo_x3f_spec__0_spec__0_spec__1_spec__4_spec__6_spec__7_spec__8___redArg___closed__23(void){
_start:
{
lean_object* v___x_1835_; lean_object* v___x_1836_; 
v___x_1835_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_Tactic_Do_getSplitInfo_x3f_spec__0_spec__0_spec__1_spec__4_spec__6_spec__7_spec__8___redArg___closed__22));
v___x_1836_ = l_Lean_stringToMessageData(v___x_1835_);
return v___x_1836_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_Tactic_Do_getSplitInfo_x3f_spec__0_spec__0_spec__1_spec__4_spec__6_spec__7_spec__8___redArg___closed__25(void){
_start:
{
lean_object* v___x_1838_; lean_object* v___x_1839_; 
v___x_1838_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_Tactic_Do_getSplitInfo_x3f_spec__0_spec__0_spec__1_spec__4_spec__6_spec__7_spec__8___redArg___closed__24));
v___x_1839_ = l_Lean_stringToMessageData(v___x_1838_);
return v___x_1839_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_Tactic_Do_getSplitInfo_x3f_spec__0_spec__0_spec__1_spec__4_spec__6_spec__7_spec__8___redArg___closed__27(void){
_start:
{
lean_object* v___x_1841_; lean_object* v___x_1842_; 
v___x_1841_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_Tactic_Do_getSplitInfo_x3f_spec__0_spec__0_spec__1_spec__4_spec__6_spec__7_spec__8___redArg___closed__26));
v___x_1842_ = l_Lean_stringToMessageData(v___x_1841_);
return v___x_1842_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_Tactic_Do_getSplitInfo_x3f_spec__0_spec__0_spec__1_spec__4_spec__6_spec__7_spec__8___redArg(lean_object* v_msg_1843_, lean_object* v_declHint_1844_, lean_object* v___y_1845_){
_start:
{
lean_object* v___x_1847_; lean_object* v___x_1848_; lean_object* v_env_1849_; uint8_t v___x_1850_; 
v___x_1847_ = lean_box(0);
v___x_1848_ = lean_st_ref_get(v___y_1845_);
v_env_1849_ = lean_ctor_get(v___x_1848_, 0);
lean_inc_ref(v_env_1849_);
lean_dec(v___x_1848_);
v___x_1850_ = l_Lean_Name_isAnonymous(v_declHint_1844_);
if (v___x_1850_ == 0)
{
uint8_t v_isExporting_1851_; 
v_isExporting_1851_ = lean_ctor_get_uint8(v_env_1849_, sizeof(void*)*13);
if (v_isExporting_1851_ == 0)
{
uint8_t v_tag_1852_; 
lean_dec_ref(v_env_1849_);
lean_dec(v_declHint_1844_);
v_tag_1852_ = 0;
struct lean_results_1 _res = {v_msg_1843_, v_tag_1852_};
return _res;
}
else
{
lean_object* v___x_1853_; uint8_t v___x_1854_; 
lean_inc_ref(v_env_1849_);
v___x_1853_ = l_Lean_Environment_setExporting(v_env_1849_, v___x_1850_);
v___x_1854_ = l_Lean_Environment_contains(v___x_1853_, v_declHint_1844_, v_isExporting_1851_);
if (v___x_1854_ == 0)
{
uint8_t v_tag_1855_; 
lean_dec_ref(v___x_1853_);
lean_dec_ref(v_env_1849_);
lean_dec(v_declHint_1844_);
v_tag_1855_ = 0;
struct lean_results_1 _res = {v_msg_1843_, v_tag_1855_};
return _res;
}
else
{
lean_object* v___x_1856_; lean_object* v___x_1857_; lean_object* v___x_1858_; lean_object* v___x_1859_; lean_object* v___x_1860_; lean_object* v_c_1861_; lean_object* v___x_1862_; 
v___x_1856_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_Tactic_Do_getSplitInfo_x3f_spec__0_spec__0_spec__1_spec__4_spec__6_spec__7_spec__8___redArg___closed__2, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_Tactic_Do_getSplitInfo_x3f_spec__0_spec__0_spec__1_spec__4_spec__6_spec__7_spec__8___redArg___closed__2_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_Tactic_Do_getSplitInfo_x3f_spec__0_spec__0_spec__1_spec__4_spec__6_spec__7_spec__8___redArg___closed__2);
v___x_1857_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_Tactic_Do_getSplitInfo_x3f_spec__0_spec__0_spec__1_spec__4_spec__6_spec__7_spec__8___redArg___closed__5, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_Tactic_Do_getSplitInfo_x3f_spec__0_spec__0_spec__1_spec__4_spec__6_spec__7_spec__8___redArg___closed__5_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_Tactic_Do_getSplitInfo_x3f_spec__0_spec__0_spec__1_spec__4_spec__6_spec__7_spec__8___redArg___closed__5);
v___x_1858_ = l_Lean_Options_empty;
lean_inc_ref(v___x_1853_);
v___x_1859_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_1859_, 0, v___x_1853_);
lean_ctor_set(v___x_1859_, 1, v___x_1856_);
lean_ctor_set(v___x_1859_, 2, v___x_1857_);
lean_ctor_set(v___x_1859_, 3, v___x_1858_);
lean_inc(v_declHint_1844_);
v___x_1860_ = l_Lean_MessageData_ofConstName(v_declHint_1844_, v___x_1850_);
v_c_1861_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v_c_1861_, 0, v___x_1859_);
lean_ctor_set(v_c_1861_, 1, v___x_1860_);
v___x_1862_ = l_Lean_Environment_getModuleIdxFor_x3f(v___x_1853_, v_declHint_1844_);
lean_dec_ref(v___x_1853_);
if (!lean_is_scalar(v___x_1862_))
{
lean_object* v_val_1870_; lean_object* v___x_1871_; lean_object* v_modules_1872_; lean_object* v_moduleNames_1873_; lean_object* v_mod_1874_; uint8_t v___x_1887_; 
v_val_1870_ = lean_ctor_get(v___x_1862_, 0);
lean_inc(v_val_1870_);
lean_dec_ref_known(v___x_1862_, 1);
v___x_1871_ = l_Lean_Environment_header(v_env_1849_);
lean_dec_ref(v_env_1849_);
v_modules_1872_ = lean_ctor_get(v___x_1871_, 3);
lean_inc_ref(v_modules_1872_);
v_moduleNames_1873_ = lean_ctor_get(v___x_1871_, 4);
lean_inc_ref(v_moduleNames_1873_);
lean_dec_ref(v___x_1871_);
v_mod_1874_ = lean_array_get(v___x_1847_, v_moduleNames_1873_, v_val_1870_);
lean_dec_ref(v_moduleNames_1873_);
v___x_1887_ = l_Lean_isPrivateName(v_declHint_1844_);
lean_dec(v_declHint_1844_);
if (v___x_1887_ == 0)
{
lean_object* v___x_1888_; uint8_t v___x_1889_; 
v___x_1888_ = lean_array_get_size(v_modules_1872_);
v___x_1889_ = lean_nat_dec_lt(v_val_1870_, v___x_1888_);
if (v___x_1889_ == 0)
{
lean_dec_ref(v_modules_1872_);
lean_dec(v_val_1870_);
goto v___jp_1875_;
}
else
{
lean_object* v___x_1890_; lean_object* v_toImport_1891_; uint8_t v_isExported_1892_; 
v___x_1890_ = lean_array_fget(v_modules_1872_, v_val_1870_);
lean_dec(v_val_1870_);
lean_dec_ref(v_modules_1872_);
v_toImport_1891_ = lean_ctor_get(v___x_1890_, 0);
lean_inc_ref(v_toImport_1891_);
lean_dec(v___x_1890_);
v_isExported_1892_ = lean_ctor_get_uint8(v_toImport_1891_, sizeof(void*)*1 + 1);
lean_dec_ref(v_toImport_1891_);
if (v_isExported_1892_ == 0)
{
goto v___jp_1875_;
}
else
{
lean_object* v___x_1893_; lean_object* v___x_1894_; lean_object* v___x_1895_; lean_object* v___x_1896_; lean_object* v___x_1897_; lean_object* v___x_1898_; lean_object* v___x_1899_; lean_object* v___x_1900_; lean_object* v___x_1901_; lean_object* v___x_1902_; lean_object* v___x_1903_; lean_object* v___x_1904_; lean_object* v___x_1905_; uint8_t v_tag_1906_; 
v___x_1893_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_Tactic_Do_getSplitInfo_x3f_spec__0_spec__0_spec__1_spec__4_spec__6_spec__7_spec__8___redArg___closed__17, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_Tactic_Do_getSplitInfo_x3f_spec__0_spec__0_spec__1_spec__4_spec__6_spec__7_spec__8___redArg___closed__17_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_Tactic_Do_getSplitInfo_x3f_spec__0_spec__0_spec__1_spec__4_spec__6_spec__7_spec__8___redArg___closed__17);
v___x_1894_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1894_, 0, v___x_1893_);
lean_ctor_set(v___x_1894_, 1, v_c_1861_);
v___x_1895_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_Tactic_Do_getSplitInfo_x3f_spec__0_spec__0_spec__1_spec__4_spec__6_spec__7_spec__8___redArg___closed__19, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_Tactic_Do_getSplitInfo_x3f_spec__0_spec__0_spec__1_spec__4_spec__6_spec__7_spec__8___redArg___closed__19_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_Tactic_Do_getSplitInfo_x3f_spec__0_spec__0_spec__1_spec__4_spec__6_spec__7_spec__8___redArg___closed__19);
v___x_1896_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1896_, 0, v___x_1894_);
lean_ctor_set(v___x_1896_, 1, v___x_1895_);
v___x_1897_ = l_Lean_MessageData_ofName(v_mod_1874_);
lean_inc_ref(v___x_1897_);
v___x_1898_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1898_, 0, v___x_1896_);
lean_ctor_set(v___x_1898_, 1, v___x_1897_);
v___x_1899_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_Tactic_Do_getSplitInfo_x3f_spec__0_spec__0_spec__1_spec__4_spec__6_spec__7_spec__8___redArg___closed__21, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_Tactic_Do_getSplitInfo_x3f_spec__0_spec__0_spec__1_spec__4_spec__6_spec__7_spec__8___redArg___closed__21_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_Tactic_Do_getSplitInfo_x3f_spec__0_spec__0_spec__1_spec__4_spec__6_spec__7_spec__8___redArg___closed__21);
v___x_1900_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1900_, 0, v___x_1898_);
lean_ctor_set(v___x_1900_, 1, v___x_1899_);
v___x_1901_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1901_, 0, v___x_1900_);
lean_ctor_set(v___x_1901_, 1, v___x_1897_);
v___x_1902_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_Tactic_Do_getSplitInfo_x3f_spec__0_spec__0_spec__1_spec__4_spec__6_spec__7_spec__8___redArg___closed__23, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_Tactic_Do_getSplitInfo_x3f_spec__0_spec__0_spec__1_spec__4_spec__6_spec__7_spec__8___redArg___closed__23_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_Tactic_Do_getSplitInfo_x3f_spec__0_spec__0_spec__1_spec__4_spec__6_spec__7_spec__8___redArg___closed__23);
v___x_1903_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1903_, 0, v___x_1901_);
lean_ctor_set(v___x_1903_, 1, v___x_1902_);
v___x_1904_ = l_Lean_MessageData_note(v___x_1903_);
v___x_1905_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1905_, 0, v_msg_1843_);
lean_ctor_set(v___x_1905_, 1, v___x_1904_);
v_tag_1906_ = 0;
struct lean_results_1 _res = {v___x_1905_, v_tag_1906_};
return _res;
}
}
}
else
{
lean_object* v___x_1907_; lean_object* v___x_1908_; lean_object* v___x_1909_; lean_object* v___x_1910_; lean_object* v___x_1911_; lean_object* v___x_1912_; lean_object* v___x_1913_; lean_object* v___x_1914_; lean_object* v___x_1915_; lean_object* v___x_1916_; uint8_t v_tag_1917_; 
lean_dec_ref(v_modules_1872_);
lean_dec(v_val_1870_);
v___x_1907_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_Tactic_Do_getSplitInfo_x3f_spec__0_spec__0_spec__1_spec__4_spec__6_spec__7_spec__8___redArg___closed__7, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_Tactic_Do_getSplitInfo_x3f_spec__0_spec__0_spec__1_spec__4_spec__6_spec__7_spec__8___redArg___closed__7_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_Tactic_Do_getSplitInfo_x3f_spec__0_spec__0_spec__1_spec__4_spec__6_spec__7_spec__8___redArg___closed__7);
v___x_1908_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1908_, 0, v___x_1907_);
lean_ctor_set(v___x_1908_, 1, v_c_1861_);
v___x_1909_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_Tactic_Do_getSplitInfo_x3f_spec__0_spec__0_spec__1_spec__4_spec__6_spec__7_spec__8___redArg___closed__25, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_Tactic_Do_getSplitInfo_x3f_spec__0_spec__0_spec__1_spec__4_spec__6_spec__7_spec__8___redArg___closed__25_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_Tactic_Do_getSplitInfo_x3f_spec__0_spec__0_spec__1_spec__4_spec__6_spec__7_spec__8___redArg___closed__25);
v___x_1910_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1910_, 0, v___x_1908_);
lean_ctor_set(v___x_1910_, 1, v___x_1909_);
v___x_1911_ = l_Lean_MessageData_ofName(v_mod_1874_);
v___x_1912_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1912_, 0, v___x_1910_);
lean_ctor_set(v___x_1912_, 1, v___x_1911_);
v___x_1913_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_Tactic_Do_getSplitInfo_x3f_spec__0_spec__0_spec__1_spec__4_spec__6_spec__7_spec__8___redArg___closed__27, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_Tactic_Do_getSplitInfo_x3f_spec__0_spec__0_spec__1_spec__4_spec__6_spec__7_spec__8___redArg___closed__27_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_Tactic_Do_getSplitInfo_x3f_spec__0_spec__0_spec__1_spec__4_spec__6_spec__7_spec__8___redArg___closed__27);
v___x_1914_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1914_, 0, v___x_1912_);
lean_ctor_set(v___x_1914_, 1, v___x_1913_);
v___x_1915_ = l_Lean_MessageData_note(v___x_1914_);
v___x_1916_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1916_, 0, v_msg_1843_);
lean_ctor_set(v___x_1916_, 1, v___x_1915_);
v_tag_1917_ = 0;
struct lean_results_1 _res = {v___x_1916_, v_tag_1917_};
return _res;
}
v___jp_1875_:
{
lean_object* v___x_1876_; lean_object* v___x_1877_; lean_object* v___x_1878_; lean_object* v___x_1879_; lean_object* v___x_1880_; lean_object* v___x_1881_; lean_object* v___x_1882_; lean_object* v___x_1883_; lean_object* v___x_1884_; lean_object* v___x_1885_; uint8_t v_tag_1886_; 
v___x_1876_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_Tactic_Do_getSplitInfo_x3f_spec__0_spec__0_spec__1_spec__4_spec__6_spec__7_spec__8___redArg___closed__11, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_Tactic_Do_getSplitInfo_x3f_spec__0_spec__0_spec__1_spec__4_spec__6_spec__7_spec__8___redArg___closed__11_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_Tactic_Do_getSplitInfo_x3f_spec__0_spec__0_spec__1_spec__4_spec__6_spec__7_spec__8___redArg___closed__11);
v___x_1877_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1877_, 0, v___x_1876_);
lean_ctor_set(v___x_1877_, 1, v_c_1861_);
v___x_1878_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_Tactic_Do_getSplitInfo_x3f_spec__0_spec__0_spec__1_spec__4_spec__6_spec__7_spec__8___redArg___closed__13, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_Tactic_Do_getSplitInfo_x3f_spec__0_spec__0_spec__1_spec__4_spec__6_spec__7_spec__8___redArg___closed__13_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_Tactic_Do_getSplitInfo_x3f_spec__0_spec__0_spec__1_spec__4_spec__6_spec__7_spec__8___redArg___closed__13);
v___x_1879_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1879_, 0, v___x_1877_);
lean_ctor_set(v___x_1879_, 1, v___x_1878_);
v___x_1880_ = l_Lean_MessageData_ofName(v_mod_1874_);
v___x_1881_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1881_, 0, v___x_1879_);
lean_ctor_set(v___x_1881_, 1, v___x_1880_);
v___x_1882_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_Tactic_Do_getSplitInfo_x3f_spec__0_spec__0_spec__1_spec__4_spec__6_spec__7_spec__8___redArg___closed__15, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_Tactic_Do_getSplitInfo_x3f_spec__0_spec__0_spec__1_spec__4_spec__6_spec__7_spec__8___redArg___closed__15_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_Tactic_Do_getSplitInfo_x3f_spec__0_spec__0_spec__1_spec__4_spec__6_spec__7_spec__8___redArg___closed__15);
v___x_1883_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1883_, 0, v___x_1881_);
lean_ctor_set(v___x_1883_, 1, v___x_1882_);
v___x_1884_ = l_Lean_MessageData_note(v___x_1883_);
v___x_1885_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1885_, 0, v_msg_1843_);
lean_ctor_set(v___x_1885_, 1, v___x_1884_);
v_tag_1886_ = 0;
struct lean_results_1 _res = {v___x_1885_, v_tag_1886_};
return _res;
}
}
else
{
lean_object* v___x_1863_; lean_object* v___x_1864_; lean_object* v___x_1865_; lean_object* v___x_1866_; lean_object* v___x_1867_; lean_object* v___x_1868_; uint8_t v_tag_1869_; 
lean_dec_ref(v_env_1849_);
lean_dec(v_declHint_1844_);
v___x_1863_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_Tactic_Do_getSplitInfo_x3f_spec__0_spec__0_spec__1_spec__4_spec__6_spec__7_spec__8___redArg___closed__7, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_Tactic_Do_getSplitInfo_x3f_spec__0_spec__0_spec__1_spec__4_spec__6_spec__7_spec__8___redArg___closed__7_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_Tactic_Do_getSplitInfo_x3f_spec__0_spec__0_spec__1_spec__4_spec__6_spec__7_spec__8___redArg___closed__7);
v___x_1864_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1864_, 0, v___x_1863_);
lean_ctor_set(v___x_1864_, 1, v_c_1861_);
v___x_1865_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_Tactic_Do_getSplitInfo_x3f_spec__0_spec__0_spec__1_spec__4_spec__6_spec__7_spec__8___redArg___closed__9, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_Tactic_Do_getSplitInfo_x3f_spec__0_spec__0_spec__1_spec__4_spec__6_spec__7_spec__8___redArg___closed__9_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_Tactic_Do_getSplitInfo_x3f_spec__0_spec__0_spec__1_spec__4_spec__6_spec__7_spec__8___redArg___closed__9);
v___x_1866_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1866_, 0, v___x_1864_);
lean_ctor_set(v___x_1866_, 1, v___x_1865_);
v___x_1867_ = l_Lean_MessageData_note(v___x_1866_);
v___x_1868_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1868_, 0, v_msg_1843_);
lean_ctor_set(v___x_1868_, 1, v___x_1867_);
v_tag_1869_ = 0;
struct lean_results_1 _res = {v___x_1868_, v_tag_1869_};
return _res;
}
}
}
}
else
{
uint8_t v_tag_1918_; 
lean_dec_ref(v_env_1849_);
lean_dec(v_declHint_1844_);
v_tag_1918_ = 0;
struct lean_results_1 _res = {v_msg_1843_, v_tag_1918_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_Tactic_Do_getSplitInfo_x3f_spec__0_spec__0_spec__1_spec__4_spec__6_spec__7_spec__8___redArg___boxed(lean_object* v_msg_1919_, lean_object* v_declHint_1920_, lean_object* v___y_1921_, lean_object* v___y_1922_){
_start:
{
lean_object* v_res_1923_; 
{
struct lean_results_1 _res = l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_Tactic_Do_getSplitInfo_x3f_spec__0_spec__0_spec__1_spec__4_spec__6_spec__7_spec__8___redArg(v_msg_1919_, v_declHint_1920_, v___y_1921_);
v_res_1923_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1923_, 0, _res.v0);
}
lean_dec(v___y_1921_);
return v_res_1923_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_Tactic_Do_getSplitInfo_x3f_spec__0_spec__0_spec__1_spec__4_spec__6_spec__7(lean_object* v_msg_1924_, lean_object* v_declHint_1925_, lean_object* v___y_1926_, lean_object* v___y_1927_, lean_object* v___y_1928_, lean_object* v___y_1929_){
_start:
{
lean_object* v___y_1931_; uint8_t v___y_1932_; lean_object* v___x_1933_; lean_object* v___x_1934_; uint8_t v_tag_1935_; 
{
struct lean_results_1 _res = l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_Tactic_Do_getSplitInfo_x3f_spec__0_spec__0_spec__1_spec__4_spec__6_spec__7_spec__8___redArg(v_msg_1924_, v_declHint_1925_, v___y_1929_);
v___y_1931_ = _res.v0;
v___y_1932_ = _res.v1;
}
v___x_1933_ = l_Lean_unknownIdentifierMessageTag;
v___x_1934_ = lean_alloc_ctor(9, 2, 0);
lean_ctor_set(v___x_1934_, 0, v___x_1933_);
lean_ctor_set(v___x_1934_, 1, v___y_1931_);
v_tag_1935_ = 0;
struct lean_results_1 _res = {v___x_1934_, v_tag_1935_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_Tactic_Do_getSplitInfo_x3f_spec__0_spec__0_spec__1_spec__4_spec__6_spec__7___boxed(lean_object* v_msg_1936_, lean_object* v_declHint_1937_, lean_object* v___y_1938_, lean_object* v___y_1939_, lean_object* v___y_1940_, lean_object* v___y_1941_, lean_object* v___y_1942_){
_start:
{
lean_object* v_res_1943_; 
{
struct lean_results_1 _res = l_Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_Tactic_Do_getSplitInfo_x3f_spec__0_spec__0_spec__1_spec__4_spec__6_spec__7(v_msg_1936_, v_declHint_1937_, v___y_1938_, v___y_1939_, v___y_1940_, v___y_1941_);
v_res_1943_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1943_, 0, _res.v0);
}
lean_dec(v___y_1941_);
lean_dec_ref(v___y_1940_);
lean_dec(v___y_1939_);
lean_dec_ref(v___y_1938_);
return v_res_1943_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_Tactic_Do_getSplitInfo_x3f_spec__0_spec__0_spec__1_spec__4_spec__6___redArg(lean_object* v_ref_1944_, lean_object* v_msg_1945_, lean_object* v_declHint_1946_, lean_object* v___y_1947_, lean_object* v___y_1948_, lean_object* v___y_1949_, lean_object* v___y_1950_){
_start:
{
lean_object* v___y_1952_; uint8_t v___y_1953_; 
{
struct lean_results_1 _res = l_Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_Tactic_Do_getSplitInfo_x3f_spec__0_spec__0_spec__1_spec__4_spec__6_spec__7(v_msg_1945_, v_declHint_1946_, v___y_1947_, v___y_1948_, v___y_1949_, v___y_1950_);
v___y_1952_ = _res.v0;
v___y_1953_ = _res.v1;
}
return l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_Tactic_Do_getSplitInfo_x3f_spec__0_spec__0_spec__1_spec__4_spec__6_spec__8___redArg(v_ref_1944_, v___y_1952_, v___y_1947_, v___y_1948_, v___y_1949_, v___y_1950_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_Tactic_Do_getSplitInfo_x3f_spec__0_spec__0_spec__1_spec__4_spec__6___redArg___boxed(lean_object* v_ref_1956_, lean_object* v_msg_1957_, lean_object* v_declHint_1958_, lean_object* v___y_1959_, lean_object* v___y_1960_, lean_object* v___y_1961_, lean_object* v___y_1962_, lean_object* v___y_1963_){
_start:
{
lean_object* v_res_1964_; 
{
struct lean_results_1 _res = l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_Tactic_Do_getSplitInfo_x3f_spec__0_spec__0_spec__1_spec__4_spec__6___redArg(v_ref_1956_, v_msg_1957_, v_declHint_1958_, v___y_1959_, v___y_1960_, v___y_1961_, v___y_1962_);
v_res_1964_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1964_, 0, _res.v0);
}
lean_dec(v___y_1962_);
lean_dec_ref(v___y_1961_);
lean_dec(v___y_1960_);
lean_dec_ref(v___y_1959_);
lean_dec(v_ref_1956_);
return v_res_1964_;
}
}
static lean_object* _init_l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_Tactic_Do_getSplitInfo_x3f_spec__0_spec__0_spec__1_spec__4___redArg___closed__1(void){
_start:
{
lean_object* v___x_1966_; lean_object* v___x_1967_; 
v___x_1966_ = ((lean_object*)(l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_Tactic_Do_getSplitInfo_x3f_spec__0_spec__0_spec__1_spec__4___redArg___closed__0));
v___x_1967_ = l_Lean_stringToMessageData(v___x_1966_);
return v___x_1967_;
}
}
static lean_object* _init_l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_Tactic_Do_getSplitInfo_x3f_spec__0_spec__0_spec__1_spec__4___redArg___closed__3(void){
_start:
{
lean_object* v___x_1969_; lean_object* v___x_1970_; 
v___x_1969_ = ((lean_object*)(l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_Tactic_Do_getSplitInfo_x3f_spec__0_spec__0_spec__1_spec__4___redArg___closed__2));
v___x_1970_ = l_Lean_stringToMessageData(v___x_1969_);
return v___x_1970_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_Tactic_Do_getSplitInfo_x3f_spec__0_spec__0_spec__1_spec__4___redArg(lean_object* v_ref_1971_, lean_object* v_constName_1972_, lean_object* v___y_1973_, lean_object* v___y_1974_, lean_object* v___y_1975_, lean_object* v___y_1976_){
_start:
{
lean_object* v___x_1978_; uint8_t v___x_1979_; lean_object* v___x_1980_; lean_object* v___x_1981_; lean_object* v___x_1982_; lean_object* v___x_1983_; 
v___x_1978_ = lean_obj_once(&l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_Tactic_Do_getSplitInfo_x3f_spec__0_spec__0_spec__1_spec__4___redArg___closed__1, &l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_Tactic_Do_getSplitInfo_x3f_spec__0_spec__0_spec__1_spec__4___redArg___closed__1_once, _init_l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_Tactic_Do_getSplitInfo_x3f_spec__0_spec__0_spec__1_spec__4___redArg___closed__1);
v___x_1979_ = 0;
lean_inc(v_constName_1972_);
v___x_1980_ = l_Lean_MessageData_ofConstName(v_constName_1972_, v___x_1979_);
v___x_1981_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1981_, 0, v___x_1978_);
lean_ctor_set(v___x_1981_, 1, v___x_1980_);
v___x_1982_ = lean_obj_once(&l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_Tactic_Do_getSplitInfo_x3f_spec__0_spec__0_spec__1_spec__4___redArg___closed__3, &l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_Tactic_Do_getSplitInfo_x3f_spec__0_spec__0_spec__1_spec__4___redArg___closed__3_once, _init_l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_Tactic_Do_getSplitInfo_x3f_spec__0_spec__0_spec__1_spec__4___redArg___closed__3);
v___x_1983_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1983_, 0, v___x_1981_);
lean_ctor_set(v___x_1983_, 1, v___x_1982_);
return l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_Tactic_Do_getSplitInfo_x3f_spec__0_spec__0_spec__1_spec__4_spec__6___redArg(v_ref_1971_, v___x_1983_, v_constName_1972_, v___y_1973_, v___y_1974_, v___y_1975_, v___y_1976_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_Tactic_Do_getSplitInfo_x3f_spec__0_spec__0_spec__1_spec__4___redArg___boxed(lean_object* v_ref_1986_, lean_object* v_constName_1987_, lean_object* v___y_1988_, lean_object* v___y_1989_, lean_object* v___y_1990_, lean_object* v___y_1991_, lean_object* v___y_1992_){
_start:
{
lean_object* v_res_1993_; 
{
struct lean_results_1 _res = l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_Tactic_Do_getSplitInfo_x3f_spec__0_spec__0_spec__1_spec__4___redArg(v_ref_1986_, v_constName_1987_, v___y_1988_, v___y_1989_, v___y_1990_, v___y_1991_);
v_res_1993_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1993_, 0, _res.v0);
}
lean_dec(v___y_1991_);
lean_dec_ref(v___y_1990_);
lean_dec(v___y_1989_);
lean_dec_ref(v___y_1988_);
lean_dec(v_ref_1986_);
return v_res_1993_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_Tactic_Do_getSplitInfo_x3f_spec__0_spec__0_spec__1___redArg(lean_object* v_constName_1994_, lean_object* v___y_1995_, lean_object* v___y_1996_, lean_object* v___y_1997_, lean_object* v___y_1998_){
_start:
{
lean_object* v_ref_2000_; 
v_ref_2000_ = lean_ctor_get(v___y_1997_, 2);
return l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_Tactic_Do_getSplitInfo_x3f_spec__0_spec__0_spec__1_spec__4___redArg(v_ref_2000_, v_constName_1994_, v___y_1995_, v___y_1996_, v___y_1997_, v___y_1998_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_Tactic_Do_getSplitInfo_x3f_spec__0_spec__0_spec__1___redArg___boxed(lean_object* v_constName_2003_, lean_object* v___y_2004_, lean_object* v___y_2005_, lean_object* v___y_2006_, lean_object* v___y_2007_, lean_object* v___y_2008_){
_start:
{
lean_object* v_res_2009_; 
{
struct lean_results_1 _res = l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_Tactic_Do_getSplitInfo_x3f_spec__0_spec__0_spec__1___redArg(v_constName_2003_, v___y_2004_, v___y_2005_, v___y_2006_, v___y_2007_);
v_res_2009_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2009_, 0, _res.v0);
}
lean_dec(v___y_2007_);
lean_dec_ref(v___y_2006_);
lean_dec(v___y_2005_);
lean_dec_ref(v___y_2004_);
return v_res_2009_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_Tactic_Do_getSplitInfo_x3f_spec__0_spec__0(lean_object* v_constName_2010_, lean_object* v___y_2011_, lean_object* v___y_2012_, lean_object* v___y_2013_, lean_object* v___y_2014_){
_start:
{
lean_object* v___x_2016_; lean_object* v_env_2017_; uint8_t v___x_2018_; lean_object* v___x_2019_; 
v___x_2016_ = lean_st_ref_get(v___y_2014_);
v_env_2017_ = lean_ctor_get(v___x_2016_, 0);
lean_inc_ref(v_env_2017_);
lean_dec(v___x_2016_);
v___x_2018_ = 0;
v___x_2019_ = l_Lean_Environment_find_x3f(v_env_2017_, v_constName_2010_, v___x_2018_);
lean_dec_ref(v_env_2017_);
if (!lean_is_scalar(v___x_2019_))
{
lean_object* v_val_2022_; uint8_t v_tag_2023_; 
lean_dec(v_constName_2010_);
v_val_2022_ = lean_ctor_get(v___x_2019_, 0);
lean_inc(v_val_2022_);
lean_dec_ref_known(v___x_2019_, 1);
v_tag_2023_ = 0;
struct lean_results_1 _res = {v_val_2022_, v_tag_2023_};
return _res;
}
else
{
return l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_Tactic_Do_getSplitInfo_x3f_spec__0_spec__0_spec__1___redArg(v_constName_2010_, v___y_2011_, v___y_2012_, v___y_2013_, v___y_2014_);
}
}
}
LEAN_EXPORT lean_object* l_Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_Tactic_Do_getSplitInfo_x3f_spec__0_spec__0___boxed(lean_object* v_constName_2024_, lean_object* v___y_2025_, lean_object* v___y_2026_, lean_object* v___y_2027_, lean_object* v___y_2028_, lean_object* v___y_2029_){
_start:
{
lean_object* v_res_2030_; 
{
struct lean_results_1 _res = l_Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_Tactic_Do_getSplitInfo_x3f_spec__0_spec__0(v_constName_2024_, v___y_2025_, v___y_2026_, v___y_2027_, v___y_2028_);
v_res_2030_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2030_, 0, _res.v0);
}
lean_dec(v___y_2028_);
lean_dec_ref(v___y_2027_);
lean_dec(v___y_2026_);
lean_dec_ref(v___y_2025_);
return v_res_2030_;
}
}
LEAN_EXPORT struct lean_results_1 l_panic___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_Tactic_Do_getSplitInfo_x3f_spec__0_spec__1(lean_object* v_msg_2031_, lean_object* v___y_2032_, lean_object* v___y_2033_, lean_object* v___y_2034_, lean_object* v___y_2035_){
_start:
{
lean_object* v___x_2037_; lean_object* v_toApplicative_2038_; lean_object* v_toFunctor_2039_; lean_object* v_toSeq_2040_; lean_object* v_toSeqLeft_2041_; lean_object* v_toSeqRight_2042_; lean_object* v___f_2043_; lean_object* v___f_2044_; lean_object* v___f_2045_; lean_object* v___f_2046_; lean_object* v___x_2047_; lean_object* v___f_2048_; lean_object* v___f_2049_; lean_object* v___f_2050_; lean_object* v___x_2051_; lean_object* v___x_2052_; lean_object* v___x_2053_; lean_object* v_toApplicative_2054_; lean_object* v___x_2056_; uint8_t v_isShared_2057_; uint8_t v_isSharedCheck_2085_; 
v___x_2037_ = lean_obj_once(&l_Lean_Elab_Tactic_Do_SplitInfo_withAbstract___redArg___closed__1, &l_Lean_Elab_Tactic_Do_SplitInfo_withAbstract___redArg___closed__1_once, _init_l_Lean_Elab_Tactic_Do_SplitInfo_withAbstract___redArg___closed__1);
v_toApplicative_2038_ = lean_ctor_get(v___x_2037_, 0);
v_toFunctor_2039_ = lean_ctor_get(v_toApplicative_2038_, 0);
v_toSeq_2040_ = lean_ctor_get(v_toApplicative_2038_, 2);
v_toSeqLeft_2041_ = lean_ctor_get(v_toApplicative_2038_, 3);
v_toSeqRight_2042_ = lean_ctor_get(v_toApplicative_2038_, 4);
v___f_2043_ = ((lean_object*)(l_Lean_Elab_Tactic_Do_SplitInfo_withAbstract___redArg___closed__2));
v___f_2044_ = ((lean_object*)(l_Lean_Elab_Tactic_Do_SplitInfo_withAbstract___redArg___closed__3));
lean_inc_ref_n(v_toFunctor_2039_, 2);
v___f_2045_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__0), 6, 1);
lean_closure_set(v___f_2045_, 0, v_toFunctor_2039_);
v___f_2046_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_2046_, 0, v_toFunctor_2039_);
v___x_2047_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2047_, 0, v___f_2045_);
lean_ctor_set(v___x_2047_, 1, v___f_2046_);
lean_inc(v_toSeqRight_2042_);
v___f_2048_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_2048_, 0, v_toSeqRight_2042_);
lean_inc(v_toSeqLeft_2041_);
v___f_2049_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__3), 6, 1);
lean_closure_set(v___f_2049_, 0, v_toSeqLeft_2041_);
lean_inc(v_toSeq_2040_);
v___f_2050_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__4), 6, 1);
lean_closure_set(v___f_2050_, 0, v_toSeq_2040_);
v___x_2051_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_2051_, 0, v___x_2047_);
lean_ctor_set(v___x_2051_, 1, v___f_2043_);
lean_ctor_set(v___x_2051_, 2, v___f_2050_);
lean_ctor_set(v___x_2051_, 3, v___f_2049_);
lean_ctor_set(v___x_2051_, 4, v___f_2048_);
v___x_2052_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2052_, 0, v___x_2051_);
lean_ctor_set(v___x_2052_, 1, v___f_2044_);
v___x_2053_ = l_StateRefT_x27_instMonad___redArg(v___x_2052_);
v_toApplicative_2054_ = lean_ctor_get(v___x_2053_, 0);
v_isSharedCheck_2085_ = !lean_is_exclusive(v___x_2053_);
if (v_isSharedCheck_2085_ == 0)
{
lean_object* v_unused_2086_; 
v_unused_2086_ = lean_ctor_get(v___x_2053_, 1);
lean_dec(v_unused_2086_);
v___x_2056_ = v___x_2053_;
v_isShared_2057_ = v_isSharedCheck_2085_;
goto v_resetjp_2055_;
}
else
{
lean_inc(v_toApplicative_2054_);
lean_dec(v___x_2053_);
v___x_2056_ = lean_box(0);
v_isShared_2057_ = v_isSharedCheck_2085_;
goto v_resetjp_2055_;
}
v_resetjp_2055_:
{
lean_object* v_toFunctor_2058_; lean_object* v_toSeq_2059_; lean_object* v_toSeqLeft_2060_; lean_object* v_toSeqRight_2061_; lean_object* v___x_2063_; uint8_t v_isShared_2064_; uint8_t v_isSharedCheck_2083_; 
v_toFunctor_2058_ = lean_ctor_get(v_toApplicative_2054_, 0);
v_toSeq_2059_ = lean_ctor_get(v_toApplicative_2054_, 2);
v_toSeqLeft_2060_ = lean_ctor_get(v_toApplicative_2054_, 3);
v_toSeqRight_2061_ = lean_ctor_get(v_toApplicative_2054_, 4);
v_isSharedCheck_2083_ = !lean_is_exclusive(v_toApplicative_2054_);
if (v_isSharedCheck_2083_ == 0)
{
lean_object* v_unused_2084_; 
v_unused_2084_ = lean_ctor_get(v_toApplicative_2054_, 1);
lean_dec(v_unused_2084_);
v___x_2063_ = v_toApplicative_2054_;
v_isShared_2064_ = v_isSharedCheck_2083_;
goto v_resetjp_2062_;
}
else
{
lean_inc(v_toSeqRight_2061_);
lean_inc(v_toSeqLeft_2060_);
lean_inc(v_toSeq_2059_);
lean_inc(v_toFunctor_2058_);
lean_dec(v_toApplicative_2054_);
v___x_2063_ = lean_box(0);
v_isShared_2064_ = v_isSharedCheck_2083_;
goto v_resetjp_2062_;
}
v_resetjp_2062_:
{
lean_object* v___f_2065_; lean_object* v___f_2066_; lean_object* v___f_2067_; lean_object* v___f_2068_; lean_object* v___x_2069_; lean_object* v___f_2070_; lean_object* v___f_2071_; lean_object* v___f_2072_; lean_object* v___x_2074_; 
v___f_2065_ = ((lean_object*)(l_Lean_Elab_Tactic_Do_SplitInfo_withAbstract___redArg___closed__4));
v___f_2066_ = ((lean_object*)(l_Lean_Elab_Tactic_Do_SplitInfo_withAbstract___redArg___closed__5));
lean_inc_ref(v_toFunctor_2058_);
v___f_2067_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__0), 6, 1);
lean_closure_set(v___f_2067_, 0, v_toFunctor_2058_);
v___f_2068_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_2068_, 0, v_toFunctor_2058_);
v___x_2069_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2069_, 0, v___f_2067_);
lean_ctor_set(v___x_2069_, 1, v___f_2068_);
v___f_2070_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_2070_, 0, v_toSeqRight_2061_);
v___f_2071_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__3), 6, 1);
lean_closure_set(v___f_2071_, 0, v_toSeqLeft_2060_);
v___f_2072_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__4), 6, 1);
lean_closure_set(v___f_2072_, 0, v_toSeq_2059_);
if (v_isShared_2064_ == 0)
{
lean_ctor_set(v___x_2063_, 4, v___f_2070_);
lean_ctor_set(v___x_2063_, 3, v___f_2071_);
lean_ctor_set(v___x_2063_, 2, v___f_2072_);
lean_ctor_set(v___x_2063_, 1, v___f_2065_);
lean_ctor_set(v___x_2063_, 0, v___x_2069_);
v___x_2074_ = v___x_2063_;
goto v_reusejp_2073_;
}
else
{
lean_object* v_reuseFailAlloc_2082_; 
v_reuseFailAlloc_2082_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2082_, 0, v___x_2069_);
lean_ctor_set(v_reuseFailAlloc_2082_, 1, v___f_2065_);
lean_ctor_set(v_reuseFailAlloc_2082_, 2, v___f_2072_);
lean_ctor_set(v_reuseFailAlloc_2082_, 3, v___f_2071_);
lean_ctor_set(v_reuseFailAlloc_2082_, 4, v___f_2070_);
v___x_2074_ = v_reuseFailAlloc_2082_;
goto v_reusejp_2073_;
}
v_reusejp_2073_:
{
lean_object* v___x_2076_; 
if (v_isShared_2057_ == 0)
{
lean_ctor_set(v___x_2056_, 1, v___f_2066_);
lean_ctor_set(v___x_2056_, 0, v___x_2074_);
v___x_2076_ = v___x_2056_;
goto v_reusejp_2075_;
}
else
{
lean_object* v_reuseFailAlloc_2081_; 
v_reuseFailAlloc_2081_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2081_, 0, v___x_2074_);
lean_ctor_set(v_reuseFailAlloc_2081_, 1, v___f_2066_);
v___x_2076_ = v_reuseFailAlloc_2081_;
goto v_reusejp_2075_;
}
v_reusejp_2075_:
{
lean_object* v___x_2077_; lean_object* v___x_2078_; lean_object* v___x_2080__overap_2079_; lean_object* v___x_2080_; 
v___x_2077_ = l_Lean_Meta_Match_instInhabitedAltParamInfo_default;
v___x_2078_ = l_instInhabitedOfMonad___redArg(v___x_2076_, v___x_2077_);
v___x_2080__overap_2079_ = lean_panic_fn_borrowed(v___x_2078_, v_msg_2031_);
lean_dec(v___x_2078_);
lean_inc(v___y_2035_);
lean_inc_ref(v___y_2034_);
lean_inc(v___y_2033_);
lean_inc_ref(v___y_2032_);
v___x_2080_ = lean_apply_5(v___x_2080__overap_2079_, v___y_2032_, v___y_2033_, v___y_2034_, v___y_2035_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_2080_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_2080_);
lean_dec_ref(v___x_2080_);
return _res;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_panic___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_Tactic_Do_getSplitInfo_x3f_spec__0_spec__1___boxed(lean_object* v_msg_2087_, lean_object* v___y_2088_, lean_object* v___y_2089_, lean_object* v___y_2090_, lean_object* v___y_2091_, lean_object* v___y_2092_){
_start:
{
lean_object* v_res_2093_; 
{
struct lean_results_1 _res = l_panic___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_Tactic_Do_getSplitInfo_x3f_spec__0_spec__1(v_msg_2087_, v___y_2088_, v___y_2089_, v___y_2090_, v___y_2091_);
v_res_2093_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2093_, 0, _res.v0);
}
lean_dec(v___y_2091_);
lean_dec_ref(v___y_2090_);
lean_dec(v___y_2089_);
lean_dec_ref(v___y_2088_);
return v_res_2093_;
}
}
static lean_object* _init_l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_Tactic_Do_getSplitInfo_x3f_spec__0_spec__3___closed__3(void){
_start:
{
lean_object* v___x_2097_; lean_object* v___x_2098_; lean_object* v___x_2099_; lean_object* v___x_2100_; lean_object* v___x_2101_; lean_object* v___x_2102_; 
v___x_2097_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_Tactic_Do_getSplitInfo_x3f_spec__0_spec__3___closed__2));
v___x_2098_ = lean_unsigned_to_nat(53u);
v___x_2099_ = lean_unsigned_to_nat(62u);
v___x_2100_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_Tactic_Do_getSplitInfo_x3f_spec__0_spec__3___closed__1));
v___x_2101_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_Tactic_Do_getSplitInfo_x3f_spec__0_spec__3___closed__0));
v___x_2102_ = l_mkPanicMessageWithDecl(v___x_2101_, v___x_2100_, v___x_2099_, v___x_2098_, v___x_2097_);
return v___x_2102_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_Tactic_Do_getSplitInfo_x3f_spec__0_spec__3(size_t v_sz_2103_, size_t v_i_2104_, lean_object* v_bs_2105_, lean_object* v___y_2106_, lean_object* v___y_2107_, lean_object* v___y_2108_, lean_object* v___y_2109_){
_start:
{
uint8_t v___x_2111_; 
v___x_2111_ = lean_usize_dec_lt(v_i_2104_, v_sz_2103_);
if (v___x_2111_ == 0)
{
uint8_t v_tag_2112_; 
v_tag_2112_ = 0;
struct lean_results_1 _res = {v_bs_2105_, v_tag_2112_};
return _res;
}
else
{
lean_object* v_v_2113_; lean_object* v___x_2114_; lean_object* v_bs_x27_2115_; lean_object* v_a_2117_; lean_object* v___y_2123_; uint8_t v___y_2124_; 
v_v_2113_ = lean_array_uget(v_bs_2105_, v_i_2104_);
v___x_2114_ = lean_unsigned_to_nat(0u);
v_bs_x27_2115_ = lean_array_uset(v_bs_2105_, v_i_2104_, v___x_2114_);
{
struct lean_results_1 _res = l_Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_Tactic_Do_getSplitInfo_x3f_spec__0_spec__0(v_v_2113_, v___y_2106_, v___y_2107_, v___y_2108_, v___y_2109_);
v___y_2123_ = _res.v0;
v___y_2124_ = _res.v1;
}
if (v___y_2124_ == 0)
{
if (lean_obj_tag(v___y_2123_) == 6)
{
lean_object* v_val_2125_; lean_object* v_numFields_2126_; uint8_t v___x_2127_; lean_object* v___x_2128_; 
v_val_2125_ = lean_ctor_get(v___y_2123_, 0);
lean_inc_ref(v_val_2125_);
lean_dec_ref_known(v___y_2123_, 1);
v_numFields_2126_ = lean_ctor_get(v_val_2125_, 4);
lean_inc(v_numFields_2126_);
lean_dec_ref(v_val_2125_);
v___x_2127_ = 0;
v___x_2128_ = lean_alloc_ctor(0, 2, 1);
lean_ctor_set(v___x_2128_, 0, v_numFields_2126_);
lean_ctor_set(v___x_2128_, 1, v___x_2114_);
lean_ctor_set_uint8(v___x_2128_, sizeof(void*)*2, v___x_2127_);
v_a_2117_ = v___x_2128_;
goto v___jp_2116_;
}
else
{
lean_object* v___x_2129_; lean_object* v___y_2130_; uint8_t v___y_2131_; 
lean_dec(v___y_2123_);
v___x_2129_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_Tactic_Do_getSplitInfo_x3f_spec__0_spec__3___closed__3, &l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_Tactic_Do_getSplitInfo_x3f_spec__0_spec__3___closed__3_once, _init_l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_Tactic_Do_getSplitInfo_x3f_spec__0_spec__3___closed__3);
{
struct lean_results_1 _res = l_panic___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_Tactic_Do_getSplitInfo_x3f_spec__0_spec__1(v___x_2129_, v___y_2106_, v___y_2107_, v___y_2108_, v___y_2109_);
v___y_2130_ = _res.v0;
v___y_2131_ = _res.v1;
}
if (v___y_2131_ == 0)
{
v_a_2117_ = v___y_2130_;
goto v___jp_2116_;
}
else
{
uint8_t v_tag_2132_; 
lean_dec_ref(v_bs_x27_2115_);
v_tag_2132_ = 1;
struct lean_results_1 _res = {v___y_2130_, v_tag_2132_};
return _res;
}
}
}
else
{
uint8_t v_tag_2133_; 
lean_dec_ref(v_bs_x27_2115_);
v_tag_2133_ = 1;
struct lean_results_1 _res = {v___y_2123_, v_tag_2133_};
return _res;
}
v___jp_2116_:
{
size_t v___x_2118_; size_t v___x_2119_; lean_object* v___x_2120_; 
v___x_2118_ = ((size_t)1ULL);
v___x_2119_ = lean_usize_add(v_i_2104_, v___x_2118_);
v___x_2120_ = lean_array_uset(v_bs_x27_2115_, v_i_2104_, v_a_2117_);
v_i_2104_ = v___x_2119_;
v_bs_2105_ = v___x_2120_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_Tactic_Do_getSplitInfo_x3f_spec__0_spec__3___boxed(lean_object* v_sz_2134_, lean_object* v_i_2135_, lean_object* v_bs_2136_, lean_object* v___y_2137_, lean_object* v___y_2138_, lean_object* v___y_2139_, lean_object* v___y_2140_, lean_object* v___y_2141_){
_start:
{
size_t v_sz_boxed_2142_; size_t v_i_boxed_2143_; lean_object* v_res_2144_; 
v_sz_boxed_2142_ = lean_unbox_usize(v_sz_2134_);
lean_dec(v_sz_2134_);
v_i_boxed_2143_ = lean_unbox_usize(v_i_2135_);
lean_dec(v_i_2135_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_Tactic_Do_getSplitInfo_x3f_spec__0_spec__3(v_sz_boxed_2142_, v_i_boxed_2143_, v_bs_2136_, v___y_2137_, v___y_2138_, v___y_2139_, v___y_2140_);
v_res_2144_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2144_, 0, _res.v0);
}
lean_dec(v___y_2140_);
lean_dec_ref(v___y_2139_);
lean_dec(v___y_2138_);
lean_dec_ref(v___y_2137_);
return v_res_2144_;
}
}
static lean_object* _init_l_Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_Tactic_Do_getSplitInfo_x3f_spec__0___closed__0(void){
_start:
{
lean_object* v___x_2145_; lean_object* v___x_2146_; lean_object* v___x_2147_; 
v___x_2145_ = lean_box(0);
v___x_2146_ = lean_unsigned_to_nat(16u);
v___x_2147_ = lean_mk_array(v___x_2146_, v___x_2145_);
return v___x_2147_;
}
}
static lean_object* _init_l_Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_Tactic_Do_getSplitInfo_x3f_spec__0___closed__1(void){
_start:
{
lean_object* v___x_2148_; lean_object* v___x_2149_; lean_object* v___x_2150_; 
v___x_2148_ = lean_obj_once(&l_Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_Tactic_Do_getSplitInfo_x3f_spec__0___closed__0, &l_Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_Tactic_Do_getSplitInfo_x3f_spec__0___closed__0_once, _init_l_Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_Tactic_Do_getSplitInfo_x3f_spec__0___closed__0);
v___x_2149_ = lean_unsigned_to_nat(0u);
v___x_2150_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2150_, 0, v___x_2149_);
lean_ctor_set(v___x_2150_, 1, v___x_2148_);
return v___x_2150_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_Tactic_Do_getSplitInfo_x3f_spec__0(lean_object* v_e_2153_, uint8_t v_alsoCasesOn_2154_, lean_object* v___y_2155_, lean_object* v___y_2156_, lean_object* v___y_2157_, lean_object* v___y_2158_){
_start:
{
uint8_t v___x_2163_; 
v___x_2163_ = l_Lean_Expr_isApp(v_e_2153_);
if (v___x_2163_ == 0)
{
lean_object* v___x_2164_; uint8_t v_tag_2165_; 
v___x_2164_ = lean_box(0);
v_tag_2165_ = 0;
struct lean_results_1 _res = {v___x_2164_, v_tag_2165_};
return _res;
}
else
{
lean_object* v___x_2166_; 
v___x_2166_ = l_Lean_Expr_getAppFn(v_e_2153_);
if (lean_ptr_tag(v___x_2166_) == 4)
{
lean_object* v_declName_2167_; lean_object* v_us_2168_; lean_object* v___x_2169_; lean_object* v___y_2170_; uint8_t v___y_2171_; 
v_declName_2167_ = lean_ctor_get(v___x_2166_, 0);
lean_inc_n(v_declName_2167_, 2);
v_us_2168_ = lean_ctor_get(v___x_2166_, 1);
lean_inc(v_us_2168_);
lean_dec_ref_known(v___x_2166_, 2);
v___x_2169_ = l_Lean_instInhabitedExpr;
{
struct lean_results_1 _res = l_Lean_Meta_getMatcherInfo_x3f___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_Tactic_Do_getSplitInfo_x3f_spec__0_spec__2___redArg(v_declName_2167_, v___y_2158_);
v___y_2170_ = _res.v0;
v___y_2171_ = _res.v1;
}
if (lean_obj_tag(v___y_2170_) == 1)
{
lean_object* v_val_2172_; lean_object* v___x_2174_; uint8_t v_isShared_2175_; uint8_t v_isSharedCheck_2206_; 
v_val_2172_ = lean_ctor_get(v___y_2170_, 0);
v_isSharedCheck_2206_ = !lean_is_exclusive(v___y_2170_);
if (v_isSharedCheck_2206_ == 0)
{
v___x_2174_ = v___y_2170_;
v_isShared_2175_ = v_isSharedCheck_2206_;
goto v_resetjp_2173_;
}
else
{
lean_inc(v_val_2172_);
lean_dec(v___y_2170_);
v___x_2174_ = lean_box(0);
v_isShared_2175_ = v_isSharedCheck_2206_;
goto v_resetjp_2173_;
}
v_resetjp_2173_:
{
lean_object* v___x_2176_; lean_object* v___x_2177_; lean_object* v___x_2178_; lean_object* v___x_2179_; uint8_t v___x_2180_; 
v___x_2176_ = l_Lean_Expr_getAppNumArgs(v_e_2153_);
v___x_2177_ = l___private_Lean_Expr_0__Lean_Expr_getAppArgsAux(v___x_2176_, v_e_2153_);
lean_dec(v___x_2176_);
v___x_2178_ = lean_array_get_size(v___x_2177_);
v___x_2179_ = l_Lean_Meta_Match_MatcherInfo_arity(v_val_2172_);
v___x_2180_ = lean_nat_dec_lt(v___x_2178_, v___x_2179_);
lean_dec(v___x_2179_);
if (v___x_2180_ == 0)
{
lean_object* v_numParams_2181_; lean_object* v_numDiscrs_2182_; lean_object* v___x_2183_; lean_object* v___x_2184_; lean_object* v___x_2185_; lean_object* v___x_2186_; lean_object* v___x_2187_; lean_object* v___x_2188_; lean_object* v___x_2189_; lean_object* v___x_2190_; lean_object* v___x_2191_; lean_object* v___x_2192_; lean_object* v___x_2193_; lean_object* v___x_2194_; lean_object* v___x_2195_; lean_object* v___x_2196_; lean_object* v___x_2197_; lean_object* v___x_2198_; lean_object* v___x_2199_; lean_object* v___x_2201_; 
v_numParams_2181_ = lean_ctor_get(v_val_2172_, 0);
v_numDiscrs_2182_ = lean_ctor_get(v_val_2172_, 1);
v___x_2183_ = lean_array_mk(v_us_2168_);
v___x_2184_ = lean_unsigned_to_nat(0u);
lean_inc(v_numParams_2181_);
v___x_2185_ = l_Array_extract___redArg(v___x_2177_, v___x_2184_, v_numParams_2181_);
v___x_2186_ = l_Lean_Meta_Match_MatcherInfo_getMotivePos(v_val_2172_);
v___x_2187_ = lean_array_get(v___x_2169_, v___x_2177_, v___x_2186_);
lean_dec(v___x_2186_);
v___x_2188_ = lean_unsigned_to_nat(1u);
v___x_2189_ = lean_nat_add(v_numParams_2181_, v___x_2188_);
v___x_2190_ = lean_nat_add(v___x_2189_, v_numDiscrs_2182_);
lean_inc(v___x_2190_);
lean_inc_ref_n(v___x_2177_, 2);
v___x_2191_ = l_Array_toSubarray___redArg(v___x_2177_, v___x_2189_, v___x_2190_);
v___x_2192_ = l_Subarray_copy___redArg(v___x_2191_);
v___x_2193_ = l_Lean_Meta_Match_MatcherInfo_numAlts(v_val_2172_);
v___x_2194_ = lean_nat_add(v___x_2190_, v___x_2193_);
lean_dec(v___x_2193_);
lean_inc(v___x_2194_);
v___x_2195_ = l_Array_toSubarray___redArg(v___x_2177_, v___x_2190_, v___x_2194_);
v___x_2196_ = l_Subarray_copy___redArg(v___x_2195_);
v___x_2197_ = l_Array_toSubarray___redArg(v___x_2177_, v___x_2194_, v___x_2178_);
v___x_2198_ = l_Subarray_copy___redArg(v___x_2197_);
v___x_2199_ = lean_alloc_ctor(0, 8, 0);
lean_ctor_set(v___x_2199_, 0, v_val_2172_);
lean_ctor_set(v___x_2199_, 1, v_declName_2167_);
lean_ctor_set(v___x_2199_, 2, v___x_2183_);
lean_ctor_set(v___x_2199_, 3, v___x_2185_);
lean_ctor_set(v___x_2199_, 4, v___x_2187_);
lean_ctor_set(v___x_2199_, 5, v___x_2192_);
lean_ctor_set(v___x_2199_, 6, v___x_2196_);
lean_ctor_set(v___x_2199_, 7, v___x_2198_);
if (v_isShared_2175_ == 0)
{
lean_ctor_set(v___x_2174_, 0, v___x_2199_);
v___x_2201_ = v___x_2174_;
goto v_reusejp_2200_;
}
else
{
lean_object* v_reuseFailAlloc_2203_; 
v_reuseFailAlloc_2203_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2203_, 0, v___x_2199_);
v___x_2201_ = v_reuseFailAlloc_2203_;
goto v_reusejp_2200_;
}
v_reusejp_2200_:
{
uint8_t v_tag_2202_; 
v_tag_2202_ = 0;
struct lean_results_1 _res = {v___x_2201_, v_tag_2202_};
return _res;
}
}
else
{
lean_object* v___x_2204_; uint8_t v_tag_2205_; 
lean_dec_ref(v___x_2177_);
lean_del_object(v___x_2174_);
lean_dec(v_val_2172_);
lean_dec(v_us_2168_);
lean_dec(v_declName_2167_);
v___x_2204_ = lean_box(0);
v_tag_2205_ = 0;
struct lean_results_1 _res = {v___x_2204_, v_tag_2205_};
return _res;
}
}
}
else
{
lean_object* v___x_2207_; 
lean_dec(v___y_2170_);
v___x_2207_ = lean_st_ref_get(v___y_2158_);
if (v_alsoCasesOn_2154_ == 0)
{
lean_dec(v___x_2207_);
lean_dec(v_us_2168_);
lean_dec(v_declName_2167_);
goto v___jp_2160_;
}
else
{
lean_object* v_env_2208_; uint8_t v___x_2209_; 
v_env_2208_ = lean_ctor_get(v___x_2207_, 0);
lean_inc_ref(v_env_2208_);
lean_dec(v___x_2207_);
lean_inc(v_declName_2167_);
v___x_2209_ = l_Lean_isCasesOnRecursor(v_env_2208_, v_declName_2167_);
lean_dec_ref(v_env_2208_);
if (v___x_2209_ == 0)
{
lean_dec(v_us_2168_);
lean_dec(v_declName_2167_);
goto v___jp_2160_;
}
else
{
lean_object* v_indName_2210_; lean_object* v___y_2211_; uint8_t v___y_2212_; 
v_indName_2210_ = l_Lean_Name_getPrefix(v_declName_2167_);
{
struct lean_results_1 _res = l_Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_Tactic_Do_getSplitInfo_x3f_spec__0_spec__0(v_indName_2210_, v___y_2155_, v___y_2156_, v___y_2157_, v___y_2158_);
v___y_2211_ = _res.v0;
v___y_2212_ = _res.v1;
}
if (v___y_2212_ == 0)
{
if (lean_obj_tag(v___y_2211_) == 5)
{
lean_object* v_val_2213_; lean_object* v___x_2215_; uint8_t v_isShared_2216_; uint8_t v_isSharedCheck_2278_; 
v_val_2213_ = lean_ctor_get(v___y_2211_, 0);
v_isSharedCheck_2278_ = !lean_is_exclusive(v___y_2211_);
if (v_isSharedCheck_2278_ == 0)
{
v___x_2215_ = v___y_2211_;
v_isShared_2216_ = v_isSharedCheck_2278_;
goto v_resetjp_2214_;
}
else
{
lean_inc(v_val_2213_);
lean_dec(v___y_2211_);
v___x_2215_ = lean_box(0);
v_isShared_2216_ = v_isSharedCheck_2278_;
goto v_resetjp_2214_;
}
v_resetjp_2214_:
{
lean_object* v_toConstantVal_2217_; lean_object* v_numParams_2218_; lean_object* v_numIndices_2219_; lean_object* v_ctors_2220_; lean_object* v___x_2221_; lean_object* v___x_2222_; lean_object* v___x_2223_; lean_object* v___x_2224_; lean_object* v___x_2225_; lean_object* v___x_2226_; lean_object* v___x_2227_; lean_object* v___x_2228_; lean_object* v___x_2229_; uint8_t v___x_2230_; 
v_toConstantVal_2217_ = lean_ctor_get(v_val_2213_, 0);
lean_inc_ref(v_toConstantVal_2217_);
v_numParams_2218_ = lean_ctor_get(v_val_2213_, 1);
lean_inc(v_numParams_2218_);
v_numIndices_2219_ = lean_ctor_get(v_val_2213_, 2);
lean_inc(v_numIndices_2219_);
v_ctors_2220_ = lean_ctor_get(v_val_2213_, 4);
lean_inc(v_ctors_2220_);
v___x_2221_ = l_Lean_Expr_getAppNumArgs(v_e_2153_);
v___x_2222_ = l___private_Lean_Expr_0__Lean_Expr_getAppArgsAux(v___x_2221_, v_e_2153_);
lean_dec(v___x_2221_);
v___x_2223_ = lean_unsigned_to_nat(1u);
v___x_2224_ = lean_nat_add(v_numParams_2218_, v___x_2223_);
v___x_2225_ = lean_nat_add(v___x_2224_, v_numIndices_2219_);
v___x_2226_ = lean_nat_add(v___x_2225_, v___x_2223_);
lean_dec(v___x_2225_);
v___x_2227_ = l_Lean_InductiveVal_numCtors(v_val_2213_);
lean_dec_ref(v_val_2213_);
v___x_2228_ = lean_nat_add(v___x_2226_, v___x_2227_);
lean_dec(v___x_2227_);
v___x_2229_ = lean_array_get_size(v___x_2222_);
v___x_2230_ = lean_nat_dec_le(v___x_2228_, v___x_2229_);
if (v___x_2230_ == 0)
{
lean_object* v___x_2231_; uint8_t v_tag_2232_; 
lean_dec(v___x_2228_);
lean_dec(v___x_2226_);
lean_dec(v___x_2224_);
lean_dec_ref(v___x_2222_);
lean_dec(v_ctors_2220_);
lean_dec(v_numIndices_2219_);
lean_dec(v_numParams_2218_);
lean_dec_ref(v_toConstantVal_2217_);
lean_del_object(v___x_2215_);
lean_dec(v_us_2168_);
lean_dec(v_declName_2167_);
v___x_2231_ = lean_box(0);
v_tag_2232_ = 0;
struct lean_results_1 _res = {v___x_2231_, v_tag_2232_};
return _res;
}
else
{
lean_object* v___x_2233_; lean_object* v_params_2234_; lean_object* v_motive_2235_; lean_object* v_discrs_2236_; lean_object* v___x_2237_; lean_object* v___x_2238_; lean_object* v_discrInfos_2239_; lean_object* v_alts_2240_; lean_object* v___y_2242_; lean_object* v___y_2243_; lean_object* v_lower_2269_; lean_object* v_upper_2270_; uint8_t v___x_2277_; 
v___x_2233_ = lean_unsigned_to_nat(0u);
lean_inc(v_numParams_2218_);
lean_inc_ref_n(v___x_2222_, 3);
v_params_2234_ = l_Array_toSubarray___redArg(v___x_2222_, v___x_2233_, v_numParams_2218_);
v_motive_2235_ = lean_array_get(v___x_2169_, v___x_2222_, v_numParams_2218_);
lean_dec(v_numParams_2218_);
lean_inc(v___x_2226_);
v_discrs_2236_ = l_Array_toSubarray___redArg(v___x_2222_, v___x_2224_, v___x_2226_);
v___x_2237_ = lean_nat_add(v_numIndices_2219_, v___x_2223_);
lean_dec(v_numIndices_2219_);
v___x_2238_ = lean_box(0);
v_discrInfos_2239_ = lean_mk_array(v___x_2237_, v___x_2238_);
lean_inc(v___x_2228_);
v_alts_2240_ = l_Array_toSubarray___redArg(v___x_2222_, v___x_2226_, v___x_2228_);
v___x_2277_ = lean_nat_dec_le(v___x_2228_, v___x_2233_);
if (v___x_2277_ == 0)
{
v_lower_2269_ = v___x_2228_;
v_upper_2270_ = v___x_2229_;
goto v___jp_2268_;
}
else
{
lean_dec(v___x_2228_);
v_lower_2269_ = v___x_2233_;
v_upper_2270_ = v___x_2229_;
goto v___jp_2268_;
}
v___jp_2241_:
{
lean_object* v___x_2244_; size_t v_sz_2245_; size_t v___x_2246_; lean_object* v___y_2247_; uint8_t v___y_2248_; 
v___x_2244_ = lean_array_mk(v_ctors_2220_);
v_sz_2245_ = lean_array_size(v___x_2244_);
v___x_2246_ = ((size_t)0ULL);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_Tactic_Do_getSplitInfo_x3f_spec__0_spec__3(v_sz_2245_, v___x_2246_, v___x_2244_, v___y_2155_, v___y_2156_, v___y_2157_, v___y_2158_);
v___y_2247_ = _res.v0;
v___y_2248_ = _res.v1;
}
if (v___y_2248_ == 0)
{
lean_object* v_start_2249_; lean_object* v_stop_2250_; lean_object* v_start_2251_; lean_object* v_stop_2252_; lean_object* v___x_2253_; lean_object* v___x_2254_; lean_object* v___x_2255_; lean_object* v___x_2256_; lean_object* v___x_2257_; lean_object* v___x_2258_; lean_object* v___x_2259_; lean_object* v___x_2260_; lean_object* v___x_2261_; lean_object* v___x_2262_; lean_object* v___x_2264_; 
v_start_2249_ = lean_ctor_get(v_params_2234_, 1);
v_stop_2250_ = lean_ctor_get(v_params_2234_, 2);
v_start_2251_ = lean_ctor_get(v_discrs_2236_, 1);
v_stop_2252_ = lean_ctor_get(v_discrs_2236_, 2);
v___x_2253_ = lean_nat_sub(v_stop_2250_, v_start_2249_);
v___x_2254_ = lean_nat_sub(v_stop_2252_, v_start_2251_);
v___x_2255_ = lean_obj_once(&l_Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_Tactic_Do_getSplitInfo_x3f_spec__0___closed__1, &l_Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_Tactic_Do_getSplitInfo_x3f_spec__0___closed__1_once, _init_l_Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_Tactic_Do_getSplitInfo_x3f_spec__0___closed__1);
v___x_2256_ = lean_alloc_ctor(0, 6, 0);
lean_ctor_set(v___x_2256_, 0, v___x_2253_);
lean_ctor_set(v___x_2256_, 1, v___x_2254_);
lean_ctor_set(v___x_2256_, 2, v___y_2247_);
lean_ctor_set(v___x_2256_, 3, v___y_2243_);
lean_ctor_set(v___x_2256_, 4, v_discrInfos_2239_);
lean_ctor_set(v___x_2256_, 5, v___x_2255_);
v___x_2257_ = lean_array_mk(v_us_2168_);
v___x_2258_ = l_Subarray_copy___redArg(v_params_2234_);
v___x_2259_ = l_Subarray_copy___redArg(v_discrs_2236_);
v___x_2260_ = l_Subarray_copy___redArg(v_alts_2240_);
v___x_2261_ = l_Subarray_copy___redArg(v___y_2242_);
v___x_2262_ = lean_alloc_ctor(0, 8, 0);
lean_ctor_set(v___x_2262_, 0, v___x_2256_);
lean_ctor_set(v___x_2262_, 1, v_declName_2167_);
lean_ctor_set(v___x_2262_, 2, v___x_2257_);
lean_ctor_set(v___x_2262_, 3, v___x_2258_);
lean_ctor_set(v___x_2262_, 4, v_motive_2235_);
lean_ctor_set(v___x_2262_, 5, v___x_2259_);
lean_ctor_set(v___x_2262_, 6, v___x_2260_);
lean_ctor_set(v___x_2262_, 7, v___x_2261_);
if (v_isShared_2216_ == 0)
{
lean_ctor_set_tag(v___x_2215_, 1);
lean_ctor_set(v___x_2215_, 0, v___x_2262_);
v___x_2264_ = v___x_2215_;
goto v_reusejp_2263_;
}
else
{
lean_object* v_reuseFailAlloc_2266_; 
v_reuseFailAlloc_2266_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2266_, 0, v___x_2262_);
v___x_2264_ = v_reuseFailAlloc_2266_;
goto v_reusejp_2263_;
}
v_reusejp_2263_:
{
uint8_t v_tag_2265_; 
v_tag_2265_ = 0;
struct lean_results_1 _res = {v___x_2264_, v_tag_2265_};
return _res;
}
}
else
{
uint8_t v_tag_2267_; 
lean_dec(v___y_2243_);
lean_dec_ref(v___y_2242_);
lean_dec_ref(v_alts_2240_);
lean_dec_ref(v_discrInfos_2239_);
lean_dec_ref(v_discrs_2236_);
lean_dec(v_motive_2235_);
lean_dec_ref(v_params_2234_);
lean_del_object(v___x_2215_);
lean_dec(v_us_2168_);
lean_dec(v_declName_2167_);
v_tag_2267_ = 1;
struct lean_results_1 _res = {v___y_2247_, v_tag_2267_};
return _res;
}
}
v___jp_2268_:
{
lean_object* v_levelParams_2271_; lean_object* v___x_2272_; lean_object* v___x_2273_; lean_object* v___x_2274_; uint8_t v___x_2275_; 
v_levelParams_2271_ = lean_ctor_get(v_toConstantVal_2217_, 1);
lean_inc(v_levelParams_2271_);
lean_dec_ref(v_toConstantVal_2217_);
v___x_2272_ = l_Array_toSubarray___redArg(v___x_2222_, v_lower_2269_, v_upper_2270_);
v___x_2273_ = l_List_lengthTR___redArg(v_levelParams_2271_);
lean_dec(v_levelParams_2271_);
v___x_2274_ = l_List_lengthTR___redArg(v_us_2168_);
v___x_2275_ = lean_nat_dec_eq(v___x_2273_, v___x_2274_);
lean_dec(v___x_2274_);
lean_dec(v___x_2273_);
if (v___x_2275_ == 0)
{
lean_object* v___x_2276_; 
v___x_2276_ = ((lean_object*)(l_Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_Tactic_Do_getSplitInfo_x3f_spec__0___closed__2));
v___y_2242_ = v___x_2272_;
v___y_2243_ = v___x_2276_;
goto v___jp_2241_;
}
else
{
v___y_2242_ = v___x_2272_;
v___y_2243_ = v___x_2238_;
goto v___jp_2241_;
}
}
}
}
}
else
{
lean_object* v___x_2279_; uint8_t v_tag_2280_; 
lean_dec(v___y_2211_);
lean_dec(v_us_2168_);
lean_dec(v_declName_2167_);
v___x_2279_ = lean_box(0);
v_tag_2280_ = 0;
struct lean_results_1 _res = {v___x_2279_, v_tag_2280_};
return _res;
}
}
else
{
uint8_t v_tag_2281_; 
lean_dec(v_us_2168_);
lean_dec(v_declName_2167_);
v_tag_2281_ = 1;
struct lean_results_1 _res = {v___y_2211_, v_tag_2281_};
return _res;
}
}
}
}
}
else
{
lean_dec_ref(v___x_2166_);
goto v___jp_2160_;
}
}
v___jp_2160_:
{
lean_object* v___x_2161_; uint8_t v_tag_2162_; 
v___x_2161_ = lean_box(0);
v_tag_2162_ = 0;
struct lean_results_1 _res = {v___x_2161_, v_tag_2162_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_Tactic_Do_getSplitInfo_x3f_spec__0___boxed(lean_object* v_e_2282_, lean_object* v_alsoCasesOn_2283_, lean_object* v___y_2284_, lean_object* v___y_2285_, lean_object* v___y_2286_, lean_object* v___y_2287_, lean_object* v___y_2288_){
_start:
{
uint8_t v_alsoCasesOn_boxed_2289_; lean_object* v_res_2290_; 
v_alsoCasesOn_boxed_2289_ = lean_unbox(v_alsoCasesOn_2283_);
{
struct lean_results_1 _res = l_Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_Tactic_Do_getSplitInfo_x3f_spec__0(v_e_2282_, v_alsoCasesOn_boxed_2289_, v___y_2284_, v___y_2285_, v___y_2286_, v___y_2287_);
v_res_2290_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2290_, 0, _res.v0);
}
lean_dec(v___y_2287_);
lean_dec_ref(v___y_2286_);
lean_dec(v___y_2285_);
lean_dec_ref(v___y_2284_);
lean_dec_ref(v_e_2282_);
return v_res_2290_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_Do_getSplitInfo_x3f(lean_object* v_e_2291_, lean_object* v_a_2292_, lean_object* v_a_2293_, lean_object* v_a_2294_, lean_object* v_a_2295_){
_start:
{
lean_object* v___x_2297_; uint8_t v___x_2298_; 
v___x_2297_ = ((lean_object*)(l_Lean_Elab_Tactic_Do_SplitInfo_splitterName___closed__1));
v___x_2298_ = l_Lean_Expr_isAppOf(v_e_2291_, v___x_2297_);
if (v___x_2298_ == 0)
{
lean_object* v___x_2299_; uint8_t v___x_2300_; 
v___x_2299_ = ((lean_object*)(l_Lean_Elab_Tactic_Do_SplitInfo_splitterName___closed__3));
v___x_2300_ = l_Lean_Expr_isAppOf(v_e_2291_, v___x_2299_);
if (v___x_2300_ == 0)
{
lean_object* v___x_2301_; uint8_t v___x_2302_; 
v___x_2301_ = ((lean_object*)(l_Lean_Elab_Tactic_Do_SplitInfo_splitterName___closed__5));
v___x_2302_ = l_Lean_Expr_isAppOf(v_e_2291_, v___x_2301_);
if (v___x_2302_ == 0)
{
uint8_t v___x_2303_; lean_object* v___y_2304_; uint8_t v___y_2305_; 
v___x_2303_ = 1;
{
struct lean_results_1 _res = l_Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_Tactic_Do_getSplitInfo_x3f_spec__0(v_e_2291_, v___x_2303_, v_a_2292_, v_a_2293_, v_a_2294_, v_a_2295_);
v___y_2304_ = _res.v0;
v___y_2305_ = _res.v1;
}
lean_dec_ref(v_e_2291_);
if (v___y_2305_ == 0)
{
if (lean_obj_tag(v___y_2304_) == 1)
{
lean_object* v_val_2306_; lean_object* v___x_2308_; uint8_t v_isShared_2309_; uint8_t v_isSharedCheck_2315_; 
v_val_2306_ = lean_ctor_get(v___y_2304_, 0);
v_isSharedCheck_2315_ = !lean_is_exclusive(v___y_2304_);
if (v_isSharedCheck_2315_ == 0)
{
v___x_2308_ = v___y_2304_;
v_isShared_2309_ = v_isSharedCheck_2315_;
goto v_resetjp_2307_;
}
else
{
lean_inc(v_val_2306_);
lean_dec(v___y_2304_);
v___x_2308_ = lean_box(0);
v_isShared_2309_ = v_isSharedCheck_2315_;
goto v_resetjp_2307_;
}
v_resetjp_2307_:
{
lean_object* v___x_2310_; lean_object* v___x_2312_; 
v___x_2310_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_2310_, 0, v_val_2306_);
if (v_isShared_2309_ == 0)
{
lean_ctor_set(v___x_2308_, 0, v___x_2310_);
v___x_2312_ = v___x_2308_;
goto v_reusejp_2311_;
}
else
{
lean_object* v_reuseFailAlloc_2314_; 
v_reuseFailAlloc_2314_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2314_, 0, v___x_2310_);
v___x_2312_ = v_reuseFailAlloc_2314_;
goto v_reusejp_2311_;
}
v_reusejp_2311_:
{
uint8_t v_tag_2313_; 
v_tag_2313_ = 0;
struct lean_results_1 _res = {v___x_2312_, v_tag_2313_};
return _res;
}
}
}
else
{
lean_object* v___x_2316_; uint8_t v_tag_2317_; 
lean_dec(v___y_2304_);
v___x_2316_ = lean_box(0);
v_tag_2317_ = 0;
struct lean_results_1 _res = {v___x_2316_, v_tag_2317_};
return _res;
}
}
else
{
uint8_t v_tag_2318_; 
v_tag_2318_ = 1;
struct lean_results_1 _res = {v___y_2304_, v_tag_2318_};
return _res;
}
}
else
{
lean_object* v___x_2319_; lean_object* v___x_2320_; uint8_t v_tag_2321_; 
v___x_2319_ = lean_alloc_ctor(2, 1, 0);
lean_ctor_set(v___x_2319_, 0, v_e_2291_);
v___x_2320_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2320_, 0, v___x_2319_);
v_tag_2321_ = 0;
struct lean_results_1 _res = {v___x_2320_, v_tag_2321_};
return _res;
}
}
else
{
lean_object* v___x_2322_; lean_object* v___x_2323_; uint8_t v_tag_2324_; 
v___x_2322_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2322_, 0, v_e_2291_);
v___x_2323_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2323_, 0, v___x_2322_);
v_tag_2324_ = 0;
struct lean_results_1 _res = {v___x_2323_, v_tag_2324_};
return _res;
}
}
else
{
lean_object* v___x_2325_; lean_object* v___x_2326_; uint8_t v_tag_2327_; 
v___x_2325_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2325_, 0, v_e_2291_);
v___x_2326_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2326_, 0, v___x_2325_);
v_tag_2327_ = 0;
struct lean_results_1 _res = {v___x_2326_, v_tag_2327_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Do_getSplitInfo_x3f___boxed(lean_object* v_e_2328_, lean_object* v_a_2329_, lean_object* v_a_2330_, lean_object* v_a_2331_, lean_object* v_a_2332_, lean_object* v_a_2333_){
_start:
{
lean_object* v_res_2334_; 
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_Do_getSplitInfo_x3f(v_e_2328_, v_a_2329_, v_a_2330_, v_a_2331_, v_a_2332_);
v_res_2334_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2334_, 0, _res.v0);
}
lean_dec(v_a_2332_);
lean_dec_ref(v_a_2331_);
lean_dec(v_a_2330_);
lean_dec_ref(v_a_2329_);
return v_res_2334_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_getMatcherInfo_x3f___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_Tactic_Do_getSplitInfo_x3f_spec__0_spec__2(lean_object* v_declName_2335_, lean_object* v___y_2336_, lean_object* v___y_2337_, lean_object* v___y_2338_, lean_object* v___y_2339_){
_start:
{
return l_Lean_Meta_getMatcherInfo_x3f___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_Tactic_Do_getSplitInfo_x3f_spec__0_spec__2___redArg(v_declName_2335_, v___y_2339_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_getMatcherInfo_x3f___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_Tactic_Do_getSplitInfo_x3f_spec__0_spec__2___boxed(lean_object* v_declName_2343_, lean_object* v___y_2344_, lean_object* v___y_2345_, lean_object* v___y_2346_, lean_object* v___y_2347_, lean_object* v___y_2348_){
_start:
{
lean_object* v_res_2349_; 
{
struct lean_results_1 _res = l_Lean_Meta_getMatcherInfo_x3f___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_Tactic_Do_getSplitInfo_x3f_spec__0_spec__2(v_declName_2343_, v___y_2344_, v___y_2345_, v___y_2346_, v___y_2347_);
v_res_2349_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2349_, 0, _res.v0);
}
lean_dec(v___y_2347_);
lean_dec_ref(v___y_2346_);
lean_dec(v___y_2345_);
lean_dec_ref(v___y_2344_);
return v_res_2349_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_Tactic_Do_getSplitInfo_x3f_spec__0_spec__0_spec__1(lean_object* v_00_u03b1_2350_, lean_object* v_constName_2351_, lean_object* v___y_2352_, lean_object* v___y_2353_, lean_object* v___y_2354_, lean_object* v___y_2355_){
_start:
{
return l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_Tactic_Do_getSplitInfo_x3f_spec__0_spec__0_spec__1___redArg(v_constName_2351_, v___y_2352_, v___y_2353_, v___y_2354_, v___y_2355_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_Tactic_Do_getSplitInfo_x3f_spec__0_spec__0_spec__1___boxed(lean_object* v_00_u03b1_2359_, lean_object* v_constName_2360_, lean_object* v___y_2361_, lean_object* v___y_2362_, lean_object* v___y_2363_, lean_object* v___y_2364_, lean_object* v___y_2365_){
_start:
{
lean_object* v_res_2366_; 
{
struct lean_results_1 _res = l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_Tactic_Do_getSplitInfo_x3f_spec__0_spec__0_spec__1(v_00_u03b1_2359_, v_constName_2360_, v___y_2361_, v___y_2362_, v___y_2363_, v___y_2364_);
v_res_2366_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2366_, 0, _res.v0);
}
lean_dec(v___y_2364_);
lean_dec_ref(v___y_2363_);
lean_dec(v___y_2362_);
lean_dec_ref(v___y_2361_);
return v_res_2366_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_Tactic_Do_getSplitInfo_x3f_spec__0_spec__0_spec__1_spec__4(lean_object* v_00_u03b1_2367_, lean_object* v_ref_2368_, lean_object* v_constName_2369_, lean_object* v___y_2370_, lean_object* v___y_2371_, lean_object* v___y_2372_, lean_object* v___y_2373_){
_start:
{
return l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_Tactic_Do_getSplitInfo_x3f_spec__0_spec__0_spec__1_spec__4___redArg(v_ref_2368_, v_constName_2369_, v___y_2370_, v___y_2371_, v___y_2372_, v___y_2373_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_Tactic_Do_getSplitInfo_x3f_spec__0_spec__0_spec__1_spec__4___boxed(lean_object* v_00_u03b1_2377_, lean_object* v_ref_2378_, lean_object* v_constName_2379_, lean_object* v___y_2380_, lean_object* v___y_2381_, lean_object* v___y_2382_, lean_object* v___y_2383_, lean_object* v___y_2384_){
_start:
{
lean_object* v_res_2385_; 
{
struct lean_results_1 _res = l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_Tactic_Do_getSplitInfo_x3f_spec__0_spec__0_spec__1_spec__4(v_00_u03b1_2377_, v_ref_2378_, v_constName_2379_, v___y_2380_, v___y_2381_, v___y_2382_, v___y_2383_);
v_res_2385_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2385_, 0, _res.v0);
}
lean_dec(v___y_2383_);
lean_dec_ref(v___y_2382_);
lean_dec(v___y_2381_);
lean_dec_ref(v___y_2380_);
lean_dec(v_ref_2378_);
return v_res_2385_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_Tactic_Do_getSplitInfo_x3f_spec__0_spec__0_spec__1_spec__4_spec__6(lean_object* v_00_u03b1_2386_, lean_object* v_ref_2387_, lean_object* v_msg_2388_, lean_object* v_declHint_2389_, lean_object* v___y_2390_, lean_object* v___y_2391_, lean_object* v___y_2392_, lean_object* v___y_2393_){
_start:
{
return l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_Tactic_Do_getSplitInfo_x3f_spec__0_spec__0_spec__1_spec__4_spec__6___redArg(v_ref_2387_, v_msg_2388_, v_declHint_2389_, v___y_2390_, v___y_2391_, v___y_2392_, v___y_2393_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_Tactic_Do_getSplitInfo_x3f_spec__0_spec__0_spec__1_spec__4_spec__6___boxed(lean_object* v_00_u03b1_2397_, lean_object* v_ref_2398_, lean_object* v_msg_2399_, lean_object* v_declHint_2400_, lean_object* v___y_2401_, lean_object* v___y_2402_, lean_object* v___y_2403_, lean_object* v___y_2404_, lean_object* v___y_2405_){
_start:
{
lean_object* v_res_2406_; 
{
struct lean_results_1 _res = l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_Tactic_Do_getSplitInfo_x3f_spec__0_spec__0_spec__1_spec__4_spec__6(v_00_u03b1_2397_, v_ref_2398_, v_msg_2399_, v_declHint_2400_, v___y_2401_, v___y_2402_, v___y_2403_, v___y_2404_);
v_res_2406_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2406_, 0, _res.v0);
}
lean_dec(v___y_2404_);
lean_dec_ref(v___y_2403_);
lean_dec(v___y_2402_);
lean_dec_ref(v___y_2401_);
lean_dec(v_ref_2398_);
return v_res_2406_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_Tactic_Do_getSplitInfo_x3f_spec__0_spec__0_spec__1_spec__4_spec__6_spec__7_spec__8(lean_object* v_msg_2407_, lean_object* v_declHint_2408_, lean_object* v___y_2409_, lean_object* v___y_2410_, lean_object* v___y_2411_, lean_object* v___y_2412_){
_start:
{
return l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_Tactic_Do_getSplitInfo_x3f_spec__0_spec__0_spec__1_spec__4_spec__6_spec__7_spec__8___redArg(v_msg_2407_, v_declHint_2408_, v___y_2412_);
}
}
LEAN_EXPORT lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_Tactic_Do_getSplitInfo_x3f_spec__0_spec__0_spec__1_spec__4_spec__6_spec__7_spec__8___boxed(lean_object* v_msg_2416_, lean_object* v_declHint_2417_, lean_object* v___y_2418_, lean_object* v___y_2419_, lean_object* v___y_2420_, lean_object* v___y_2421_, lean_object* v___y_2422_){
_start:
{
lean_object* v_res_2423_; 
{
struct lean_results_1 _res = l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_Tactic_Do_getSplitInfo_x3f_spec__0_spec__0_spec__1_spec__4_spec__6_spec__7_spec__8(v_msg_2416_, v_declHint_2417_, v___y_2418_, v___y_2419_, v___y_2420_, v___y_2421_);
v_res_2423_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2423_, 0, _res.v0);
}
lean_dec(v___y_2421_);
lean_dec_ref(v___y_2420_);
lean_dec(v___y_2419_);
lean_dec_ref(v___y_2418_);
return v_res_2423_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_Tactic_Do_getSplitInfo_x3f_spec__0_spec__0_spec__1_spec__4_spec__6_spec__8(lean_object* v_00_u03b1_2424_, lean_object* v_ref_2425_, lean_object* v_msg_2426_, lean_object* v___y_2427_, lean_object* v___y_2428_, lean_object* v___y_2429_, lean_object* v___y_2430_){
_start:
{
return l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_Tactic_Do_getSplitInfo_x3f_spec__0_spec__0_spec__1_spec__4_spec__6_spec__8___redArg(v_ref_2425_, v_msg_2426_, v___y_2427_, v___y_2428_, v___y_2429_, v___y_2430_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_Tactic_Do_getSplitInfo_x3f_spec__0_spec__0_spec__1_spec__4_spec__6_spec__8___boxed(lean_object* v_00_u03b1_2434_, lean_object* v_ref_2435_, lean_object* v_msg_2436_, lean_object* v___y_2437_, lean_object* v___y_2438_, lean_object* v___y_2439_, lean_object* v___y_2440_, lean_object* v___y_2441_){
_start:
{
lean_object* v_res_2442_; 
{
struct lean_results_1 _res = l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_Tactic_Do_getSplitInfo_x3f_spec__0_spec__0_spec__1_spec__4_spec__6_spec__8(v_00_u03b1_2434_, v_ref_2435_, v_msg_2436_, v___y_2437_, v___y_2438_, v___y_2439_, v___y_2440_);
v_res_2442_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2442_, 0, _res.v0);
}
lean_dec(v___y_2440_);
lean_dec_ref(v___y_2439_);
lean_dec(v___y_2438_);
lean_dec_ref(v___y_2437_);
lean_dec(v_ref_2435_);
return v_res_2442_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_Tactic_Do_getSplitInfo_x3f_spec__0_spec__0_spec__1_spec__4_spec__6_spec__8_spec__10(lean_object* v_00_u03b1_2443_, lean_object* v_msg_2444_, lean_object* v___y_2445_, lean_object* v___y_2446_, lean_object* v___y_2447_, lean_object* v___y_2448_){
_start:
{
return l_Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_Tactic_Do_getSplitInfo_x3f_spec__0_spec__0_spec__1_spec__4_spec__6_spec__8_spec__10___redArg(v_msg_2444_, v___y_2445_, v___y_2446_, v___y_2447_, v___y_2448_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_Tactic_Do_getSplitInfo_x3f_spec__0_spec__0_spec__1_spec__4_spec__6_spec__8_spec__10___boxed(lean_object* v_00_u03b1_2452_, lean_object* v_msg_2453_, lean_object* v___y_2454_, lean_object* v___y_2455_, lean_object* v___y_2456_, lean_object* v___y_2457_, lean_object* v___y_2458_){
_start:
{
lean_object* v_res_2459_; 
{
struct lean_results_1 _res = l_Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_Tactic_Do_getSplitInfo_x3f_spec__0_spec__0_spec__1_spec__4_spec__6_spec__8_spec__10(v_00_u03b1_2452_, v_msg_2453_, v___y_2454_, v___y_2455_, v___y_2456_, v___y_2457_);
v_res_2459_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2459_, 0, _res.v0);
}
lean_dec(v___y_2457_);
lean_dec_ref(v___y_2456_);
lean_dec(v___y_2455_);
lean_dec_ref(v___y_2454_);
return v_res_2459_;
}
}
static lean_object* _init_l_Lean_Elab_Tactic_Do_rwIfOrMatcher___closed__1(void){
_start:
{
lean_object* v___x_2461_; lean_object* v___x_2462_; 
v___x_2461_ = ((lean_object*)(l_Lean_Elab_Tactic_Do_rwIfOrMatcher___closed__0));
v___x_2462_ = l_Lean_stringToMessageData(v___x_2461_);
return v___x_2462_;
}
}
static lean_object* _init_l_Lean_Elab_Tactic_Do_rwIfOrMatcher___closed__3(void){
_start:
{
lean_object* v___x_2464_; lean_object* v___x_2465_; 
v___x_2464_ = ((lean_object*)(l_Lean_Elab_Tactic_Do_rwIfOrMatcher___closed__2));
v___x_2465_ = l_Lean_stringToMessageData(v___x_2464_);
return v___x_2465_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_Do_rwIfOrMatcher(lean_object* v_idx_2469_, lean_object* v_e_2470_, lean_object* v_a_2471_, lean_object* v_a_2472_, lean_object* v_a_2473_, lean_object* v_a_2474_){
_start:
{
lean_object* v___y_2477_; lean_object* v___x_2499_; uint8_t v___x_2500_; 
v___x_2499_ = ((lean_object*)(l_Lean_Elab_Tactic_Do_SplitInfo_splitterName___closed__1));
v___x_2500_ = l_Lean_Expr_isAppOf(v_e_2470_, v___x_2499_);
if (v___x_2500_ == 0)
{
lean_object* v___x_2501_; uint8_t v___x_2502_; 
v___x_2501_ = ((lean_object*)(l_Lean_Elab_Tactic_Do_SplitInfo_splitterName___closed__3));
v___x_2502_ = l_Lean_Expr_isAppOf(v_e_2470_, v___x_2501_);
if (v___x_2502_ == 0)
{
lean_object* v___x_2503_; uint8_t v___x_2504_; 
v___x_2503_ = ((lean_object*)(l_Lean_Elab_Tactic_Do_SplitInfo_splitterName___closed__5));
v___x_2504_ = l_Lean_Expr_isAppOf(v_e_2470_, v___x_2503_);
if (v___x_2504_ == 0)
{
return l_Lean_Meta_rwMatcher(v_idx_2469_, v_e_2470_, v_a_2471_, v_a_2472_, v_a_2473_, v_a_2474_);
}
else
{
lean_object* v___x_2507_; lean_object* v___x_2508_; lean_object* v___x_2509_; lean_object* v___x_2510_; lean_object* v_c_2511_; lean_object* v___y_2513_; lean_object* v___x_2531_; uint8_t v___x_2532_; 
v___x_2507_ = lean_unsigned_to_nat(1u);
v___x_2508_ = l_Lean_Expr_getAppNumArgs(v_e_2470_);
v___x_2509_ = lean_nat_sub(v___x_2508_, v___x_2507_);
lean_dec(v___x_2508_);
v___x_2510_ = lean_nat_sub(v___x_2509_, v___x_2507_);
lean_dec(v___x_2509_);
v_c_2511_ = l_Lean_Expr_getRevArg_x21(v_e_2470_, v___x_2510_);
v___x_2531_ = lean_unsigned_to_nat(0u);
v___x_2532_ = lean_nat_dec_eq(v_idx_2469_, v___x_2531_);
if (v___x_2532_ == 0)
{
lean_object* v___x_2533_; 
v___x_2533_ = ((lean_object*)(l_Lean_Elab_Tactic_Do_rwIfOrMatcher___closed__4));
v___y_2513_ = v___x_2533_;
goto v___jp_2512_;
}
else
{
lean_object* v___x_2534_; 
v___x_2534_ = ((lean_object*)(l_Lean_Elab_Tactic_Do_SplitInfo_splitWith___redArg___lam__19___closed__1));
v___y_2513_ = v___x_2534_;
goto v___jp_2512_;
}
v___jp_2512_:
{
lean_object* v___x_2514_; lean_object* v___x_2515_; lean_object* v___y_2516_; uint8_t v___y_2517_; 
v___x_2514_ = lean_box(0);
lean_inc(v___y_2513_);
v___x_2515_ = l_Lean_mkConst(v___y_2513_, v___x_2514_);
{
struct lean_results_1 _res = l_Lean_Meta_mkEq(v_c_2511_, v___x_2515_, v_a_2471_, v_a_2472_, v_a_2473_, v_a_2474_);
v___y_2516_ = _res.v0;
v___y_2517_ = _res.v1;
}
if (v___y_2517_ == 0)
{
lean_object* v___y_2518_; uint8_t v___y_2519_; 
lean_inc(v___y_2516_);
{
struct lean_results_1 _res = l_Lean_Meta_findLocalDeclWithType_x3f(v___y_2516_, v_a_2471_, v_a_2472_, v_a_2473_, v_a_2474_);
v___y_2518_ = _res.v0;
v___y_2519_ = _res.v1;
}
if (v___y_2519_ == 0)
{
if (lean_obj_tag(v___y_2518_) == 1)
{
lean_object* v_val_2520_; lean_object* v___x_2521_; 
lean_dec(v___y_2516_);
v_val_2520_ = lean_ctor_get(v___y_2518_, 0);
lean_inc(v_val_2520_);
lean_dec_ref_known(v___y_2518_, 1);
v___x_2521_ = l_Lean_mkFVar(v_val_2520_);
return l_Lean_Meta_rwIfWith(v___x_2521_, v_e_2470_, v_a_2471_, v_a_2472_, v_a_2473_, v_a_2474_);
}
else
{
lean_object* v___x_2524_; lean_object* v___x_2525_; lean_object* v___x_2526_; 
lean_dec(v___y_2518_);
lean_dec_ref(v_e_2470_);
v___x_2524_ = lean_obj_once(&l_Lean_Elab_Tactic_Do_rwIfOrMatcher___closed__3, &l_Lean_Elab_Tactic_Do_rwIfOrMatcher___closed__3_once, _init_l_Lean_Elab_Tactic_Do_rwIfOrMatcher___closed__3);
v___x_2525_ = l_Lean_MessageData_ofExpr(v___y_2516_);
v___x_2526_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2526_, 0, v___x_2524_);
lean_ctor_set(v___x_2526_, 1, v___x_2525_);
return l_Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_Tactic_Do_getSplitInfo_x3f_spec__0_spec__0_spec__1_spec__4_spec__6_spec__8_spec__10___redArg(v___x_2526_, v_a_2471_, v_a_2472_, v_a_2473_, v_a_2474_);
}
}
else
{
uint8_t v_tag_2529_; 
lean_dec(v___y_2516_);
lean_dec_ref(v_e_2470_);
v_tag_2529_ = 1;
struct lean_results_1 _res = {v___y_2518_, v_tag_2529_};
return _res;
}
}
else
{
uint8_t v_tag_2530_; 
lean_dec_ref(v_e_2470_);
v_tag_2530_ = 1;
struct lean_results_1 _res = {v___y_2516_, v_tag_2530_};
return _res;
}
}
}
}
else
{
goto v___jp_2490_;
}
}
else
{
goto v___jp_2490_;
}
v___jp_2476_:
{
lean_object* v___y_2478_; uint8_t v___y_2479_; 
lean_inc_ref(v___y_2477_);
{
struct lean_results_1 _res = l_Lean_Meta_findLocalDeclWithType_x3f(v___y_2477_, v_a_2471_, v_a_2472_, v_a_2473_, v_a_2474_);
v___y_2478_ = _res.v0;
v___y_2479_ = _res.v1;
}
if (v___y_2479_ == 0)
{
if (lean_obj_tag(v___y_2478_) == 1)
{
lean_object* v_val_2480_; lean_object* v___x_2481_; 
lean_dec_ref(v___y_2477_);
v_val_2480_ = lean_ctor_get(v___y_2478_, 0);
lean_inc(v_val_2480_);
lean_dec_ref_known(v___y_2478_, 1);
v___x_2481_ = l_Lean_mkFVar(v_val_2480_);
return l_Lean_Meta_rwIfWith(v___x_2481_, v_e_2470_, v_a_2471_, v_a_2472_, v_a_2473_, v_a_2474_);
}
else
{
lean_object* v___x_2484_; lean_object* v___x_2485_; lean_object* v___x_2486_; 
lean_dec(v___y_2478_);
lean_dec_ref(v_e_2470_);
v___x_2484_ = lean_obj_once(&l_Lean_Elab_Tactic_Do_rwIfOrMatcher___closed__1, &l_Lean_Elab_Tactic_Do_rwIfOrMatcher___closed__1_once, _init_l_Lean_Elab_Tactic_Do_rwIfOrMatcher___closed__1);
v___x_2485_ = l_Lean_MessageData_ofExpr(v___y_2477_);
v___x_2486_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2486_, 0, v___x_2484_);
lean_ctor_set(v___x_2486_, 1, v___x_2485_);
return l_Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_Tactic_Do_getSplitInfo_x3f_spec__0_spec__0_spec__1_spec__4_spec__6_spec__8_spec__10___redArg(v___x_2486_, v_a_2471_, v_a_2472_, v_a_2473_, v_a_2474_);
}
}
else
{
uint8_t v_tag_2489_; 
lean_dec_ref(v___y_2477_);
lean_dec_ref(v_e_2470_);
v_tag_2489_ = 1;
struct lean_results_1 _res = {v___y_2478_, v_tag_2489_};
return _res;
}
}
v___jp_2490_:
{
lean_object* v___x_2491_; lean_object* v___x_2492_; lean_object* v___x_2493_; lean_object* v___x_2494_; lean_object* v_c_2495_; lean_object* v___x_2496_; uint8_t v___x_2497_; 
v___x_2491_ = lean_unsigned_to_nat(1u);
v___x_2492_ = l_Lean_Expr_getAppNumArgs(v_e_2470_);
v___x_2493_ = lean_nat_sub(v___x_2492_, v___x_2491_);
lean_dec(v___x_2492_);
v___x_2494_ = lean_nat_sub(v___x_2493_, v___x_2491_);
lean_dec(v___x_2493_);
v_c_2495_ = l_Lean_Expr_getRevArg_x21(v_e_2470_, v___x_2494_);
v___x_2496_ = lean_unsigned_to_nat(0u);
v___x_2497_ = lean_nat_dec_eq(v_idx_2469_, v___x_2496_);
if (v___x_2497_ == 0)
{
lean_object* v___x_2498_; 
v___x_2498_ = l_Lean_mkNot(v_c_2495_);
v___y_2477_ = v___x_2498_;
goto v___jp_2476_;
}
else
{
v___y_2477_ = v_c_2495_;
goto v___jp_2476_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Do_rwIfOrMatcher___boxed(lean_object* v_idx_2535_, lean_object* v_e_2536_, lean_object* v_a_2537_, lean_object* v_a_2538_, lean_object* v_a_2539_, lean_object* v_a_2540_, lean_object* v_a_2541_){
_start:
{
lean_object* v_res_2542_; 
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_Do_rwIfOrMatcher(v_idx_2535_, v_e_2536_, v_a_2537_, v_a_2538_, v_a_2539_, v_a_2540_);
v_res_2542_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2542_, 0, _res.v0);
}
lean_dec(v_a_2540_);
lean_dec_ref(v_a_2539_);
lean_dec(v_a_2538_);
lean_dec_ref(v_a_2537_);
lean_dec(v_idx_2535_);
return v_res_2542_;
}
}
lean_object* runtime_initialize_Lean_Meta_Tactic_Simp_Types(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_Match_MatcherApp_Transform(uint8_t builtin);
lean_object* runtime_initialize_Lean_Data_Array(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_Match_Rewrite(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_Tactic_Simp_Rewrite(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_Tactic_Assumption(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lean_Elab_Tactic_Do_VCGen_Split(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Lean_Meta_Tactic_Simp_Types(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Match_MatcherApp_Transform(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Data_Array(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Match_Rewrite(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Tactic_Simp_Rewrite(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Tactic_Assumption(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
l_Lean_Elab_Tactic_Do_instInhabitedSplitInfo_default = _init_l_Lean_Elab_Tactic_Do_instInhabitedSplitInfo_default();
lean_mark_persistent(l_Lean_Elab_Tactic_Do_instInhabitedSplitInfo_default);
l_Lean_Elab_Tactic_Do_instInhabitedSplitInfo = _init_l_Lean_Elab_Tactic_Do_instInhabitedSplitInfo();
lean_mark_persistent(l_Lean_Elab_Tactic_Do_instInhabitedSplitInfo);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lean_Elab_Tactic_Do_VCGen_Split(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Lean_Meta_Tactic_Simp_Types(uint8_t builtin);
lean_object* initialize_Lean_Meta_Match_MatcherApp_Transform(uint8_t builtin);
lean_object* initialize_Lean_Data_Array(uint8_t builtin);
lean_object* initialize_Lean_Meta_Match_Rewrite(uint8_t builtin);
lean_object* initialize_Lean_Meta_Tactic_Simp_Rewrite(uint8_t builtin);
lean_object* initialize_Lean_Meta_Tactic_Assumption(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lean_Elab_Tactic_Do_VCGen_Split(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Lean_Meta_Tactic_Simp_Types(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_Match_MatcherApp_Transform(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Data_Array(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_Match_Rewrite(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_Tactic_Simp_Rewrite(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_Tactic_Assumption(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Elab_Tactic_Do_VCGen_Split(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lean_Elab_Tactic_Do_VCGen_Split(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lean_Elab_Tactic_Do_VCGen_Split(builtin);
}
#ifdef __cplusplus
}
#endif
