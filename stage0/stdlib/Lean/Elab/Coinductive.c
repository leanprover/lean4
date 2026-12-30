// Lean compiler output
// Module: Lean.Elab.Coinductive
// Imports: public import Lean.Elab.PreDefinition.PartialFixpoint public import Lean.Elab.Tactic.Rewrite public import Lean.Meta.Tactic.Simp public import Lean.Linter.UnusedVariables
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
lean_object* l_Lean_Meta_instMonadMetaM___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_Expr_hasMVar(lean_object*);
lean_object* lean_st_ref_get(lean_object*);
lean_object* l_Lean_instantiateExprMVars___at___00Lean_instantiateMVarsCore_spec__0(lean_object*, lean_object*);
lean_object* lean_st_ref_take(lean_object*);
lean_object* lean_st_ref_put(lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr1(lean_object*);
uint8_t l_Lean_Environment_hasUnsafe(lean_object*, lean_object*);
uint64_t l_Lean_instHashableMVarId_hash(lean_object*);
size_t lean_uint64_to_usize(uint64_t);
size_t lean_usize_land(size_t, size_t);
lean_object* lean_usize_to_nat(size_t);
lean_object* lean_array_get_size(lean_object*);
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
lean_object* lean_ensure_exclusive_array(lean_object*);
lean_object* lean_array_fget_borrowed(lean_object*, lean_object*);
lean_object* lean_array_fset_exclusive_no_dec(lean_object*, lean_object*, lean_object*);
lean_object* lean_array_fset(lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_instBEqMVarId_beq(lean_object*, lean_object*);
lean_object* l_Lean_PersistentHashMap_mkCollisionNode___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
size_t lean_usize_shift_right(size_t, size_t);
size_t lean_usize_add(size_t, size_t);
lean_object* lean_array_push(lean_object*, lean_object*);
lean_object* lean_nat_add(lean_object*, lean_object*);
uint8_t lean_usize_dec_le(size_t, size_t);
lean_object* l_Lean_PersistentHashMap_getCollisionNodeSize___redArg(lean_object*);
lean_object* l_Lean_PersistentHashMap_mkEmptyEntries___redArg();
size_t lean_usize_sub(size_t, size_t);
size_t lean_usize_mul(size_t, size_t);
lean_object* l_Lean_Name_str___override(lean_object*, lean_object*);
lean_object* l_Lean_Name_num___override(lean_object*, lean_object*);
lean_object* l_mkPanicMessageWithDecl(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 {
lean_object* v0;
uint8_t v1;
};
struct lean_results_1 l___private_Lean_Meta_Basic_0__Lean_Meta_forallTelescopeReducingImp(lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t lean_usize_dec_lt(size_t, size_t);
lean_object* lean_array_uget(lean_object*, size_t);
lean_object* lean_array_uset(lean_object*, size_t, lean_object*);
lean_object* l_Lean_mkAppN(lean_object*, lean_object*);
lean_object* l_Lean_Core_instMonadCoreM___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Elab_getBetterRef(lean_object*, lean_object*);
lean_object* l_Lean_Environment_setRecordingDeps(lean_object*, uint8_t);
lean_object* l_Lean_Core_instMonadOptionsCoreM_checkedOptions(lean_object*);
extern lean_object* l_Lean_Elab_pp_macroStack;
lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(lean_object*, lean_object*);
lean_object* l_Lean_MessageData_ofSyntax(lean_object*);
lean_object* l_Lean_indentD(lean_object*);
lean_object* lean_array_uget_borrowed(lean_object*, size_t);
uint8_t l_Lean_Name_hasMacroScopes(lean_object*);
lean_object* l_Lean_Name_getPrefix(lean_object*);
lean_object* l_Lean_extractMacroScopes(lean_object*);
lean_object* l_Lean_MacroScopesView_review(lean_object*);
lean_object* l_Lean_mkConst(lean_object*, lean_object*);
lean_object* l_Lean_stringToMessageData(lean_object*);
lean_object* lean_array_fget(lean_object*, lean_object*);
lean_object* l_Lean_MessageData_ofConstName(lean_object*, uint8_t);
lean_object* l_Lean_Environment_findAsync_x3f(lean_object*, lean_object*, uint8_t);
lean_object* l_Lean_AsyncConstantInfo_toConstantInfo(lean_object*);
lean_object* l_instMonadEIO___redArg();
lean_object* l_StateRefT_x27_instMonad___redArg(lean_object*);
lean_object* l_Lean_Core_instMonadCoreM___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_ReaderT_instFunctorOfMonad___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_ReaderT_instFunctorOfMonad___redArg___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_ReaderT_instApplicativeOfMonad___redArg___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_ReaderT_instApplicativeOfMonad___redArg___lam__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_ReaderT_instApplicativeOfMonad___redArg___lam__4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_instMonadMetaM___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Elab_Term_instMonadTermElabM___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Elab_Term_instMonadTermElabM___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_instInhabitedOfMonad___redArg(lean_object*, lean_object*);
lean_object* lean_panic_fn_borrowed(lean_object*, lean_object*);
extern lean_object* l_Lean_instInhabitedInductiveVal_default;
lean_object* l_Lean_Name_mkStr2(lean_object*, lean_object*);
lean_object* l_Lean_Name_append(lean_object*, lean_object*);
uint8_t l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(lean_object*, lean_object*, lean_object*);
lean_object* lean_array_get_borrowed(lean_object*, lean_object*, lean_object*);
size_t lean_array_size(lean_object*);
lean_object* l_List_reverse___redArg(lean_object*);
lean_object* l_Lean_mkLevelParam(lean_object*);
lean_object* l_Array_extract___redArg(lean_object*, lean_object*, lean_object*);
lean_object* l_Array_toSubarray___redArg(lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_mkFreshExprMVar(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Expr_mvarId_x21(lean_object*);
struct lean_results_1 l_Lean_MVarId_getType(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_MVarId_rewrite(lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_MVarId_replaceTargetEq(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_mkLambdaFVars(lean_object*, lean_object*, uint8_t, uint8_t, uint8_t, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Subarray_copy___redArg(lean_object*);
lean_object* l_Lean_MessageData_ofName(lean_object*);
lean_object* l_Lean_MessageData_ofExpr(lean_object*);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
lean_object* l_Lean_PersistentArray_push___redArg(lean_object*, lean_object*);
uint8_t l_Lean_Expr_isApp(lean_object*);
lean_object* l_Lean_Expr_getAppNumArgs(lean_object*);
lean_object* l___private_Lean_Expr_0__Lean_Expr_getAppArgsAux(lean_object*, lean_object*);
lean_object* l_Lean_Expr_replaceFVars(lean_object*, lean_object*, lean_object*);
struct lean_results_1 l___private_Lean_Meta_Basic_0__Lean_Meta_forallTelescopeReducingAuxAux(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_infer_type(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_addDecl(lean_object*, uint8_t, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Elab_Term_addTermInfo_x27(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l___private_Lean_Meta_Basic_0__Lean_Meta_forallTelescopeReducingAux(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l___private_Lean_Meta_Basic_0__Lean_Meta_withMVarContextImp(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_getAttributeImpl(lean_object*, lean_object*);
uint8_t l_Lean_instBEqAttributeApplicationTime_beq(uint8_t, uint8_t);
uint8_t l_Lean_Expr_isAppOf(lean_object*, lean_object*);
size_t lean_usize_of_nat(lean_object*);
uint8_t lean_usize_dec_eq(size_t, size_t);
lean_object* l_Lean_Expr_getAppFn(lean_object*);
lean_object* l_Lean_Expr_constName(lean_object*);
lean_object* l_Array_append___redArg(lean_object*, lean_object*);
lean_object* l_Lean_mkCasesOnName(lean_object*);
lean_object* l_Lean_Environment_find_x3f(lean_object*, lean_object*, uint8_t);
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
extern lean_object* l_Lean_unknownIdentifierMessageTag;
lean_object* l_Lean_replaceRef(lean_object*, lean_object*);
lean_object* l_Lean_Environment_findConstVal_x3f(lean_object*, lean_object*, uint8_t);
lean_object* lean_replace_expr(lean_object*, lean_object*);
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_introNCore(lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_nat_sub(lean_object*, lean_object*);
lean_object* l_Lean_LocalContext_get_x21(lean_object*, lean_object*);
lean_object* l_Lean_LocalDecl_type(lean_object*);
lean_object* l_Lean_mkFVar(lean_object*);
struct lean_results_1 l_Lean_Meta_mkEqMP(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_MVarId_replace(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_MVarId_revert(lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Expr_app___override(lean_object*, lean_object*);
lean_object* l_Lean_ConstantInfo_levelParams(lean_object*);
struct lean_results_1 l_Lean_Meta_mkForallFVars(lean_object*, lean_object*, uint8_t, uint8_t, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Elab_Term_applyAttributes___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
extern lean_object* l_Lean_Elab_Term_LocalNameIndex_empty;
struct lean_results_1 l_Lean_Elab_Term_TermElabM_run___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
extern lean_object* l_Lean_Elab_instInhabitedModifiers_default;
extern lean_object* l_Lean_instInhabitedExpr;
lean_object* l_Lean_Elab_Modifiers_filterAttrs(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_mkCongrFun(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_unfoldDefinition(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_isInductiveCore_x3f(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_mkEq(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_getEqnsFor_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_registerTraceClass(lean_object*, uint8_t, lean_object*);
lean_object* lean_array_mk(lean_object*);
struct lean_results_1 l_Lean_Elab_partialFixpoint(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_array_to_list(lean_object*);
lean_object* l_Lean_MessageData_ofList(lean_object*);
static const lean_string_object l___private_Lean_Elab_Coinductive_0__Lean_Elab_Command_initFn___closed__0_00___x40_Lean_Elab_Coinductive_793488904____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Elab"};
static const lean_object* l___private_Lean_Elab_Coinductive_0__Lean_Elab_Command_initFn___closed__0_00___x40_Lean_Elab_Coinductive_793488904____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Elab_Coinductive_0__Lean_Elab_Command_initFn___closed__0_00___x40_Lean_Elab_Coinductive_793488904____hygCtx___hyg_2__value;
static const lean_string_object l___private_Lean_Elab_Coinductive_0__Lean_Elab_Command_initFn___closed__1_00___x40_Lean_Elab_Coinductive_793488904____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "coinductive"};
static const lean_object* l___private_Lean_Elab_Coinductive_0__Lean_Elab_Command_initFn___closed__1_00___x40_Lean_Elab_Coinductive_793488904____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Elab_Coinductive_0__Lean_Elab_Command_initFn___closed__1_00___x40_Lean_Elab_Coinductive_793488904____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Elab_Coinductive_0__Lean_Elab_Command_initFn___closed__2_00___x40_Lean_Elab_Coinductive_793488904____hygCtx___hyg_2__value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Elab_Coinductive_0__Lean_Elab_Command_initFn___closed__0_00___x40_Lean_Elab_Coinductive_793488904____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(13, 84, 199, 228, 250, 36, 60, 178)}};
static const lean_ctor_object l___private_Lean_Elab_Coinductive_0__Lean_Elab_Command_initFn___closed__2_00___x40_Lean_Elab_Coinductive_793488904____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Coinductive_0__Lean_Elab_Command_initFn___closed__2_00___x40_Lean_Elab_Coinductive_793488904____hygCtx___hyg_2__value_aux_0),((lean_object*)&l___private_Lean_Elab_Coinductive_0__Lean_Elab_Command_initFn___closed__1_00___x40_Lean_Elab_Coinductive_793488904____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(224, 250, 83, 200, 24, 179, 82, 22)}};
static const lean_object* l___private_Lean_Elab_Coinductive_0__Lean_Elab_Command_initFn___closed__2_00___x40_Lean_Elab_Coinductive_793488904____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Elab_Coinductive_0__Lean_Elab_Command_initFn___closed__2_00___x40_Lean_Elab_Coinductive_793488904____hygCtx___hyg_2__value;
static const lean_string_object l___private_Lean_Elab_Coinductive_0__Lean_Elab_Command_initFn___closed__3_00___x40_Lean_Elab_Coinductive_793488904____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "_private"};
static const lean_object* l___private_Lean_Elab_Coinductive_0__Lean_Elab_Command_initFn___closed__3_00___x40_Lean_Elab_Coinductive_793488904____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Elab_Coinductive_0__Lean_Elab_Command_initFn___closed__3_00___x40_Lean_Elab_Coinductive_793488904____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Elab_Coinductive_0__Lean_Elab_Command_initFn___closed__4_00___x40_Lean_Elab_Coinductive_793488904____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Elab_Coinductive_0__Lean_Elab_Command_initFn___closed__3_00___x40_Lean_Elab_Coinductive_793488904____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(103, 214, 75, 80, 34, 198, 193, 153)}};
static const lean_object* l___private_Lean_Elab_Coinductive_0__Lean_Elab_Command_initFn___closed__4_00___x40_Lean_Elab_Coinductive_793488904____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Elab_Coinductive_0__Lean_Elab_Command_initFn___closed__4_00___x40_Lean_Elab_Coinductive_793488904____hygCtx___hyg_2__value;
static const lean_string_object l___private_Lean_Elab_Coinductive_0__Lean_Elab_Command_initFn___closed__5_00___x40_Lean_Elab_Coinductive_793488904____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Lean"};
static const lean_object* l___private_Lean_Elab_Coinductive_0__Lean_Elab_Command_initFn___closed__5_00___x40_Lean_Elab_Coinductive_793488904____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Elab_Coinductive_0__Lean_Elab_Command_initFn___closed__5_00___x40_Lean_Elab_Coinductive_793488904____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Elab_Coinductive_0__Lean_Elab_Command_initFn___closed__6_00___x40_Lean_Elab_Coinductive_793488904____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Coinductive_0__Lean_Elab_Command_initFn___closed__4_00___x40_Lean_Elab_Coinductive_793488904____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Elab_Coinductive_0__Lean_Elab_Command_initFn___closed__5_00___x40_Lean_Elab_Coinductive_793488904____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(90, 18, 126, 130, 18, 214, 172, 143)}};
static const lean_object* l___private_Lean_Elab_Coinductive_0__Lean_Elab_Command_initFn___closed__6_00___x40_Lean_Elab_Coinductive_793488904____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Elab_Coinductive_0__Lean_Elab_Command_initFn___closed__6_00___x40_Lean_Elab_Coinductive_793488904____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Elab_Coinductive_0__Lean_Elab_Command_initFn___closed__7_00___x40_Lean_Elab_Coinductive_793488904____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Coinductive_0__Lean_Elab_Command_initFn___closed__6_00___x40_Lean_Elab_Coinductive_793488904____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Elab_Coinductive_0__Lean_Elab_Command_initFn___closed__0_00___x40_Lean_Elab_Coinductive_793488904____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(216, 59, 67, 7, 118, 215, 141, 75)}};
static const lean_object* l___private_Lean_Elab_Coinductive_0__Lean_Elab_Command_initFn___closed__7_00___x40_Lean_Elab_Coinductive_793488904____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Elab_Coinductive_0__Lean_Elab_Command_initFn___closed__7_00___x40_Lean_Elab_Coinductive_793488904____hygCtx___hyg_2__value;
static const lean_string_object l___private_Lean_Elab_Coinductive_0__Lean_Elab_Command_initFn___closed__8_00___x40_Lean_Elab_Coinductive_793488904____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "Coinductive"};
static const lean_object* l___private_Lean_Elab_Coinductive_0__Lean_Elab_Command_initFn___closed__8_00___x40_Lean_Elab_Coinductive_793488904____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Elab_Coinductive_0__Lean_Elab_Command_initFn___closed__8_00___x40_Lean_Elab_Coinductive_793488904____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Elab_Coinductive_0__Lean_Elab_Command_initFn___closed__9_00___x40_Lean_Elab_Coinductive_793488904____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Coinductive_0__Lean_Elab_Command_initFn___closed__7_00___x40_Lean_Elab_Coinductive_793488904____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Elab_Coinductive_0__Lean_Elab_Command_initFn___closed__8_00___x40_Lean_Elab_Coinductive_793488904____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(66, 151, 120, 159, 3, 29, 155, 48)}};
static const lean_object* l___private_Lean_Elab_Coinductive_0__Lean_Elab_Command_initFn___closed__9_00___x40_Lean_Elab_Coinductive_793488904____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Elab_Coinductive_0__Lean_Elab_Command_initFn___closed__9_00___x40_Lean_Elab_Coinductive_793488904____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Elab_Coinductive_0__Lean_Elab_Command_initFn___closed__10_00___x40_Lean_Elab_Coinductive_793488904____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 2}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Coinductive_0__Lean_Elab_Command_initFn___closed__9_00___x40_Lean_Elab_Coinductive_793488904____hygCtx___hyg_2__value),((lean_object*)(((size_t)(0) << 1) | 1)),LEAN_SCALAR_PTR_LITERAL(35, 130, 159, 181, 44, 62, 204, 36)}};
static const lean_object* l___private_Lean_Elab_Coinductive_0__Lean_Elab_Command_initFn___closed__10_00___x40_Lean_Elab_Coinductive_793488904____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Elab_Coinductive_0__Lean_Elab_Command_initFn___closed__10_00___x40_Lean_Elab_Coinductive_793488904____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Elab_Coinductive_0__Lean_Elab_Command_initFn___closed__11_00___x40_Lean_Elab_Coinductive_793488904____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Coinductive_0__Lean_Elab_Command_initFn___closed__10_00___x40_Lean_Elab_Coinductive_793488904____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Elab_Coinductive_0__Lean_Elab_Command_initFn___closed__5_00___x40_Lean_Elab_Coinductive_793488904____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(110, 111, 66, 57, 94, 45, 50, 171)}};
static const lean_object* l___private_Lean_Elab_Coinductive_0__Lean_Elab_Command_initFn___closed__11_00___x40_Lean_Elab_Coinductive_793488904____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Elab_Coinductive_0__Lean_Elab_Command_initFn___closed__11_00___x40_Lean_Elab_Coinductive_793488904____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Elab_Coinductive_0__Lean_Elab_Command_initFn___closed__12_00___x40_Lean_Elab_Coinductive_793488904____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Coinductive_0__Lean_Elab_Command_initFn___closed__11_00___x40_Lean_Elab_Coinductive_793488904____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Elab_Coinductive_0__Lean_Elab_Command_initFn___closed__0_00___x40_Lean_Elab_Coinductive_793488904____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(60, 175, 17, 102, 142, 128, 198, 201)}};
static const lean_object* l___private_Lean_Elab_Coinductive_0__Lean_Elab_Command_initFn___closed__12_00___x40_Lean_Elab_Coinductive_793488904____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Elab_Coinductive_0__Lean_Elab_Command_initFn___closed__12_00___x40_Lean_Elab_Coinductive_793488904____hygCtx___hyg_2__value;
static const lean_string_object l___private_Lean_Elab_Coinductive_0__Lean_Elab_Command_initFn___closed__13_00___x40_Lean_Elab_Coinductive_793488904____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "Command"};
static const lean_object* l___private_Lean_Elab_Coinductive_0__Lean_Elab_Command_initFn___closed__13_00___x40_Lean_Elab_Coinductive_793488904____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Elab_Coinductive_0__Lean_Elab_Command_initFn___closed__13_00___x40_Lean_Elab_Coinductive_793488904____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Elab_Coinductive_0__Lean_Elab_Command_initFn___closed__14_00___x40_Lean_Elab_Coinductive_793488904____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Coinductive_0__Lean_Elab_Command_initFn___closed__12_00___x40_Lean_Elab_Coinductive_793488904____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Elab_Coinductive_0__Lean_Elab_Command_initFn___closed__13_00___x40_Lean_Elab_Coinductive_793488904____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(9, 209, 191, 44, 117, 223, 160, 247)}};
static const lean_object* l___private_Lean_Elab_Coinductive_0__Lean_Elab_Command_initFn___closed__14_00___x40_Lean_Elab_Coinductive_793488904____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Elab_Coinductive_0__Lean_Elab_Command_initFn___closed__14_00___x40_Lean_Elab_Coinductive_793488904____hygCtx___hyg_2__value;
static const lean_string_object l___private_Lean_Elab_Coinductive_0__Lean_Elab_Command_initFn___closed__15_00___x40_Lean_Elab_Coinductive_793488904____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "initFn"};
static const lean_object* l___private_Lean_Elab_Coinductive_0__Lean_Elab_Command_initFn___closed__15_00___x40_Lean_Elab_Coinductive_793488904____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Elab_Coinductive_0__Lean_Elab_Command_initFn___closed__15_00___x40_Lean_Elab_Coinductive_793488904____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Elab_Coinductive_0__Lean_Elab_Command_initFn___closed__16_00___x40_Lean_Elab_Coinductive_793488904____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Coinductive_0__Lean_Elab_Command_initFn___closed__14_00___x40_Lean_Elab_Coinductive_793488904____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Elab_Coinductive_0__Lean_Elab_Command_initFn___closed__15_00___x40_Lean_Elab_Coinductive_793488904____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(144, 237, 174, 240, 153, 126, 239, 5)}};
static const lean_object* l___private_Lean_Elab_Coinductive_0__Lean_Elab_Command_initFn___closed__16_00___x40_Lean_Elab_Coinductive_793488904____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Elab_Coinductive_0__Lean_Elab_Command_initFn___closed__16_00___x40_Lean_Elab_Coinductive_793488904____hygCtx___hyg_2__value;
static const lean_string_object l___private_Lean_Elab_Coinductive_0__Lean_Elab_Command_initFn___closed__17_00___x40_Lean_Elab_Coinductive_793488904____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "_@"};
static const lean_object* l___private_Lean_Elab_Coinductive_0__Lean_Elab_Command_initFn___closed__17_00___x40_Lean_Elab_Coinductive_793488904____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Elab_Coinductive_0__Lean_Elab_Command_initFn___closed__17_00___x40_Lean_Elab_Coinductive_793488904____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Elab_Coinductive_0__Lean_Elab_Command_initFn___closed__18_00___x40_Lean_Elab_Coinductive_793488904____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Coinductive_0__Lean_Elab_Command_initFn___closed__16_00___x40_Lean_Elab_Coinductive_793488904____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Elab_Coinductive_0__Lean_Elab_Command_initFn___closed__17_00___x40_Lean_Elab_Coinductive_793488904____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(17, 27, 51, 192, 193, 175, 235, 144)}};
static const lean_object* l___private_Lean_Elab_Coinductive_0__Lean_Elab_Command_initFn___closed__18_00___x40_Lean_Elab_Coinductive_793488904____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Elab_Coinductive_0__Lean_Elab_Command_initFn___closed__18_00___x40_Lean_Elab_Coinductive_793488904____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Elab_Coinductive_0__Lean_Elab_Command_initFn___closed__19_00___x40_Lean_Elab_Coinductive_793488904____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Coinductive_0__Lean_Elab_Command_initFn___closed__18_00___x40_Lean_Elab_Coinductive_793488904____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Elab_Coinductive_0__Lean_Elab_Command_initFn___closed__5_00___x40_Lean_Elab_Coinductive_793488904____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(84, 221, 168, 89, 68, 150, 234, 156)}};
static const lean_object* l___private_Lean_Elab_Coinductive_0__Lean_Elab_Command_initFn___closed__19_00___x40_Lean_Elab_Coinductive_793488904____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Elab_Coinductive_0__Lean_Elab_Command_initFn___closed__19_00___x40_Lean_Elab_Coinductive_793488904____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Elab_Coinductive_0__Lean_Elab_Command_initFn___closed__20_00___x40_Lean_Elab_Coinductive_793488904____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Coinductive_0__Lean_Elab_Command_initFn___closed__19_00___x40_Lean_Elab_Coinductive_793488904____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Elab_Coinductive_0__Lean_Elab_Command_initFn___closed__0_00___x40_Lean_Elab_Coinductive_793488904____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(174, 103, 123, 222, 186, 196, 147, 100)}};
static const lean_object* l___private_Lean_Elab_Coinductive_0__Lean_Elab_Command_initFn___closed__20_00___x40_Lean_Elab_Coinductive_793488904____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Elab_Coinductive_0__Lean_Elab_Command_initFn___closed__20_00___x40_Lean_Elab_Coinductive_793488904____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Elab_Coinductive_0__Lean_Elab_Command_initFn___closed__21_00___x40_Lean_Elab_Coinductive_793488904____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Coinductive_0__Lean_Elab_Command_initFn___closed__20_00___x40_Lean_Elab_Coinductive_793488904____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Elab_Coinductive_0__Lean_Elab_Command_initFn___closed__8_00___x40_Lean_Elab_Coinductive_793488904____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(188, 247, 171, 212, 36, 152, 75, 212)}};
static const lean_object* l___private_Lean_Elab_Coinductive_0__Lean_Elab_Command_initFn___closed__21_00___x40_Lean_Elab_Coinductive_793488904____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Elab_Coinductive_0__Lean_Elab_Command_initFn___closed__21_00___x40_Lean_Elab_Coinductive_793488904____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Elab_Coinductive_0__Lean_Elab_Command_initFn___closed__22_00___x40_Lean_Elab_Coinductive_793488904____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 2}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Coinductive_0__Lean_Elab_Command_initFn___closed__21_00___x40_Lean_Elab_Coinductive_793488904____hygCtx___hyg_2__value),((lean_object*)(((size_t)(793488904) << 1) | 1)),LEAN_SCALAR_PTR_LITERAL(116, 33, 50, 188, 4, 44, 82, 154)}};
static const lean_object* l___private_Lean_Elab_Coinductive_0__Lean_Elab_Command_initFn___closed__22_00___x40_Lean_Elab_Coinductive_793488904____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Elab_Coinductive_0__Lean_Elab_Command_initFn___closed__22_00___x40_Lean_Elab_Coinductive_793488904____hygCtx___hyg_2__value;
static const lean_string_object l___private_Lean_Elab_Coinductive_0__Lean_Elab_Command_initFn___closed__23_00___x40_Lean_Elab_Coinductive_793488904____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "_hygCtx"};
static const lean_object* l___private_Lean_Elab_Coinductive_0__Lean_Elab_Command_initFn___closed__23_00___x40_Lean_Elab_Coinductive_793488904____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Elab_Coinductive_0__Lean_Elab_Command_initFn___closed__23_00___x40_Lean_Elab_Coinductive_793488904____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Elab_Coinductive_0__Lean_Elab_Command_initFn___closed__24_00___x40_Lean_Elab_Coinductive_793488904____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Coinductive_0__Lean_Elab_Command_initFn___closed__22_00___x40_Lean_Elab_Coinductive_793488904____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Elab_Coinductive_0__Lean_Elab_Command_initFn___closed__23_00___x40_Lean_Elab_Coinductive_793488904____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(123, 218, 6, 79, 1, 64, 32, 132)}};
static const lean_object* l___private_Lean_Elab_Coinductive_0__Lean_Elab_Command_initFn___closed__24_00___x40_Lean_Elab_Coinductive_793488904____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Elab_Coinductive_0__Lean_Elab_Command_initFn___closed__24_00___x40_Lean_Elab_Coinductive_793488904____hygCtx___hyg_2__value;
static const lean_string_object l___private_Lean_Elab_Coinductive_0__Lean_Elab_Command_initFn___closed__25_00___x40_Lean_Elab_Coinductive_793488904____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "_hyg"};
static const lean_object* l___private_Lean_Elab_Coinductive_0__Lean_Elab_Command_initFn___closed__25_00___x40_Lean_Elab_Coinductive_793488904____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Elab_Coinductive_0__Lean_Elab_Command_initFn___closed__25_00___x40_Lean_Elab_Coinductive_793488904____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Elab_Coinductive_0__Lean_Elab_Command_initFn___closed__26_00___x40_Lean_Elab_Coinductive_793488904____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Coinductive_0__Lean_Elab_Command_initFn___closed__24_00___x40_Lean_Elab_Coinductive_793488904____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Elab_Coinductive_0__Lean_Elab_Command_initFn___closed__25_00___x40_Lean_Elab_Coinductive_793488904____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(91, 217, 196, 13, 214, 247, 225, 210)}};
static const lean_object* l___private_Lean_Elab_Coinductive_0__Lean_Elab_Command_initFn___closed__26_00___x40_Lean_Elab_Coinductive_793488904____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Elab_Coinductive_0__Lean_Elab_Command_initFn___closed__26_00___x40_Lean_Elab_Coinductive_793488904____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Elab_Coinductive_0__Lean_Elab_Command_initFn___closed__27_00___x40_Lean_Elab_Coinductive_793488904____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 2}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Coinductive_0__Lean_Elab_Command_initFn___closed__26_00___x40_Lean_Elab_Coinductive_793488904____hygCtx___hyg_2__value),((lean_object*)(((size_t)(2) << 1) | 1)),LEAN_SCALAR_PTR_LITERAL(174, 151, 118, 109, 52, 19, 96, 242)}};
static const lean_object* l___private_Lean_Elab_Coinductive_0__Lean_Elab_Command_initFn___closed__27_00___x40_Lean_Elab_Coinductive_793488904____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Elab_Coinductive_0__Lean_Elab_Command_initFn___closed__27_00___x40_Lean_Elab_Coinductive_793488904____hygCtx___hyg_2__value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Coinductive_0__Lean_Elab_Command_initFn_00___x40_Lean_Elab_Coinductive_793488904____hygCtx___hyg_2_();
LEAN_EXPORT lean_object* l___private_Lean_Elab_Coinductive_0__Lean_Elab_Command_initFn_00___x40_Lean_Elab_Coinductive_793488904____hygCtx___hyg_2____boxed(lean_object*);
static const lean_array_object l_Lean_Elab_Command_instInhabitedCoinductiveElabData_default___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_Elab_Command_instInhabitedCoinductiveElabData_default___closed__0 = (const lean_object*)&l_Lean_Elab_Command_instInhabitedCoinductiveElabData_default___closed__0_value;
static lean_once_cell_t l_Lean_Elab_Command_instInhabitedCoinductiveElabData_default___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_Command_instInhabitedCoinductiveElabData_default___closed__1;
LEAN_EXPORT lean_object* l_Lean_Elab_Command_instInhabitedCoinductiveElabData_default;
LEAN_EXPORT lean_object* l_Lean_Elab_Command_instInhabitedCoinductiveElabData;
static const lean_string_object l_Lean_Elab_Command_addFunctorPostfix___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "_functor"};
static const lean_object* l_Lean_Elab_Command_addFunctorPostfix___closed__0 = (const lean_object*)&l_Lean_Elab_Command_addFunctorPostfix___closed__0_value;
static const lean_ctor_object l_Lean_Elab_Command_addFunctorPostfix___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Elab_Command_addFunctorPostfix___closed__0_value),LEAN_SCALAR_PTR_LITERAL(225, 229, 169, 91, 229, 240, 88, 134)}};
static const lean_object* l_Lean_Elab_Command_addFunctorPostfix___closed__1 = (const lean_object*)&l_Lean_Elab_Command_addFunctorPostfix___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Elab_Command_addFunctorPostfix(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Command_removeFunctorPostfix(lean_object*);
LEAN_EXPORT lean_object* l_panic___at___00Lean_Elab_Command_removeFunctorPostfixInCtor_spec__0(lean_object*);
static const lean_string_object l_Lean_Elab_Command_removeFunctorPostfixInCtor___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 22, .m_capacity = 22, .m_length = 21, .m_data = "Lean.Elab.Coinductive"};
static const lean_object* l_Lean_Elab_Command_removeFunctorPostfixInCtor___closed__0 = (const lean_object*)&l_Lean_Elab_Command_removeFunctorPostfixInCtor___closed__0_value;
static const lean_string_object l_Lean_Elab_Command_removeFunctorPostfixInCtor___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 45, .m_capacity = 45, .m_length = 44, .m_data = "Lean.Elab.Command.removeFunctorPostfixInCtor"};
static const lean_object* l_Lean_Elab_Command_removeFunctorPostfixInCtor___closed__1 = (const lean_object*)&l_Lean_Elab_Command_removeFunctorPostfixInCtor___closed__1_value;
static const lean_string_object l_Lean_Elab_Command_removeFunctorPostfixInCtor___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 15, .m_capacity = 15, .m_length = 14, .m_data = "UnexpectedName"};
static const lean_object* l_Lean_Elab_Command_removeFunctorPostfixInCtor___closed__2 = (const lean_object*)&l_Lean_Elab_Command_removeFunctorPostfixInCtor___closed__2_value;
static lean_once_cell_t l_Lean_Elab_Command_removeFunctorPostfixInCtor___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_Command_removeFunctorPostfixInCtor___closed__3;
LEAN_EXPORT lean_object* l_Lean_Elab_Command_removeFunctorPostfixInCtor(lean_object*);
static const lean_ctor_object l___private_Lean_Elab_Coinductive_0__Lean_Elab_Command_rewriteGoalUsingEq___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 8, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),LEAN_SCALAR_PTR_LITERAL(2, 1, 0, 0, 0, 0, 0, 0)}};
static const lean_object* l___private_Lean_Elab_Coinductive_0__Lean_Elab_Command_rewriteGoalUsingEq___closed__0 = (const lean_object*)&l___private_Lean_Elab_Coinductive_0__Lean_Elab_Command_rewriteGoalUsingEq___closed__0_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Coinductive_0__Lean_Elab_Command_rewriteGoalUsingEq(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_Coinductive_0__Lean_Elab_Command_rewriteGoalUsingEq___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_instantiateMVars___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_generateEqLemmas_spec__5___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_generateEqLemmas_spec__5___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_instantiateMVars___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_generateEqLemmas_spec__5(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_generateEqLemmas_spec__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_forallTelescopeReducing___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_generateEqLemmas_spec__6___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_forallTelescopeReducing___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_generateEqLemmas_spec__6___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_forallTelescopeReducing___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_generateEqLemmas_spec__6___redArg(lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_forallTelescopeReducing___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_generateEqLemmas_spec__6___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_forallTelescopeReducing___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_generateEqLemmas_spec__6(lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_forallTelescopeReducing___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_generateEqLemmas_spec__6___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_mkDefinitionValInferringUnsafe___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_generateEqLemmas_spec__7___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkDefinitionValInferringUnsafe___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_generateEqLemmas_spec__7___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_mkDefinitionValInferringUnsafe___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_generateEqLemmas_spec__7(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkDefinitionValInferringUnsafe___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_generateEqLemmas_spec__7___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_generateEqLemmas_spec__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_generateEqLemmas_spec__4_spec__5_spec__9_spec__12_spec__13___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_generateEqLemmas_spec__4_spec__5_spec__9_spec__12___redArg(lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_generateEqLemmas_spec__4_spec__5_spec__9___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_generateEqLemmas_spec__4_spec__5_spec__9___redArg___closed__0;
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_generateEqLemmas_spec__4_spec__5_spec__9___redArg(lean_object*, size_t, size_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_generateEqLemmas_spec__4_spec__5_spec__9_spec__13___redArg(size_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_generateEqLemmas_spec__4_spec__5_spec__9_spec__13___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_generateEqLemmas_spec__4_spec__5_spec__9___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_generateEqLemmas_spec__4_spec__5___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_assign___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_generateEqLemmas_spec__4___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_assign___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_generateEqLemmas_spec__4___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_addMessageContextFull___at___00Lean_throwError___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_generateEqLemmas_spec__1_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_throwError___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_generateEqLemmas_spec__1_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_generateEqLemmas_spec__1___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_generateEqLemmas_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_generateEqLemmas_spec__3___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_generateEqLemmas_spec__3___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_generateEqLemmas_spec__2(lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_generateEqLemmas_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_generateEqLemmas_spec__9___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 35, .m_capacity = 35, .m_length = 34, .m_data = "did not generate unfolding theorem"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_generateEqLemmas_spec__9___lam__0___closed__0 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_generateEqLemmas_spec__9___lam__0___closed__0_value;
static lean_once_cell_t l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_generateEqLemmas_spec__9___lam__0___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_generateEqLemmas_spec__9___lam__0___closed__1;
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_generateEqLemmas_spec__9___lam__0___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 18, .m_capacity = 18, .m_length = 17, .m_data = "existential_equiv"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_generateEqLemmas_spec__9___lam__0___closed__2 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_generateEqLemmas_spec__9___lam__0___closed__2_value;
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_generateEqLemmas_spec__9___lam__0___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_generateEqLemmas_spec__9___lam__0___closed__2_value),LEAN_SCALAR_PTR_LITERAL(3, 65, 32, 87, 61, 118, 240, 105)}};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_generateEqLemmas_spec__9___lam__0___closed__3 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_generateEqLemmas_spec__9___lam__0___closed__3_value;
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_generateEqLemmas_spec__9___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_generateEqLemmas_spec__9___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_addTrace___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_generateEqLemmas_spec__8___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 1, .m_capacity = 1, .m_length = 0, .m_data = ""};
static const lean_object* l_Lean_addTrace___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_generateEqLemmas_spec__8___closed__0 = (const lean_object*)&l_Lean_addTrace___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_generateEqLemmas_spec__8___closed__0_value;
static const lean_array_object l_Lean_addTrace___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_generateEqLemmas_spec__8___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_addTrace___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_generateEqLemmas_spec__8___closed__1 = (const lean_object*)&l_Lean_addTrace___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_generateEqLemmas_spec__8___closed__1_value;
LEAN_EXPORT struct lean_results_1 l_Lean_addTrace___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_generateEqLemmas_spec__8(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_generateEqLemmas_spec__8___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_generateEqLemmas_spec__9___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 15, .m_capacity = 15, .m_length = 14, .m_data = "functor_unfold"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_generateEqLemmas_spec__9___closed__0 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_generateEqLemmas_spec__9___closed__0_value;
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_generateEqLemmas_spec__9___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_generateEqLemmas_spec__9___closed__0_value),LEAN_SCALAR_PTR_LITERAL(147, 202, 245, 227, 23, 206, 217, 112)}};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_generateEqLemmas_spec__9___closed__1 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_generateEqLemmas_spec__9___closed__1_value;
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_generateEqLemmas_spec__9___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "trace"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_generateEqLemmas_spec__9___closed__2 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_generateEqLemmas_spec__9___closed__2_value;
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_generateEqLemmas_spec__9___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_generateEqLemmas_spec__9___closed__2_value),LEAN_SCALAR_PTR_LITERAL(212, 145, 141, 177, 67, 149, 127, 197)}};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_generateEqLemmas_spec__9___closed__3 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_generateEqLemmas_spec__9___closed__3_value;
static lean_once_cell_t l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_generateEqLemmas_spec__9___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_generateEqLemmas_spec__9___closed__4;
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_generateEqLemmas_spec__9___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "res: "};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_generateEqLemmas_spec__9___closed__5 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_generateEqLemmas_spec__9___closed__5_value;
static lean_once_cell_t l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_generateEqLemmas_spec__9___closed__6_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_generateEqLemmas_spec__9___closed__6;
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_generateEqLemmas_spec__9(lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_generateEqLemmas_spec__9___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Coinductive_0__Lean_Elab_Command_generateEqLemmas(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_Coinductive_0__Lean_Elab_Command_generateEqLemmas___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_generateEqLemmas_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_generateEqLemmas_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_generateEqLemmas_spec__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_generateEqLemmas_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_assign___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_generateEqLemmas_spec__4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_assign___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_generateEqLemmas_spec__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_generateEqLemmas_spec__4_spec__5(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_generateEqLemmas_spec__4_spec__5_spec__9(lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_generateEqLemmas_spec__4_spec__5_spec__9___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_generateEqLemmas_spec__4_spec__5_spec__9_spec__12(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_generateEqLemmas_spec__4_spec__5_spec__9_spec__13(lean_object*, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_generateEqLemmas_spec__4_spec__5_spec__9_spec__13___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_generateEqLemmas_spec__4_spec__5_spec__9_spec__12_spec__13(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_instantiateMVars___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_generateCoinductiveConstructor_spec__4___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_generateCoinductiveConstructor_spec__4___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_instantiateMVars___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_generateCoinductiveConstructor_spec__4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_generateCoinductiveConstructor_spec__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_forallTelescope___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_generateCoinductiveConstructor_spec__6___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_forallTelescope___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_generateCoinductiveConstructor_spec__6___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_forallTelescope___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_generateCoinductiveConstructor_spec__6___redArg(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_forallTelescope___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_generateCoinductiveConstructor_spec__6___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_forallTelescope___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_generateCoinductiveConstructor_spec__6(lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_forallTelescope___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_generateCoinductiveConstructor_spec__6___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_mkDefinitionValInferringUnsafe___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_generateCoinductiveConstructor_spec__7___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkDefinitionValInferringUnsafe___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_generateCoinductiveConstructor_spec__7___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_mkDefinitionValInferringUnsafe___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_generateCoinductiveConstructor_spec__7(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkDefinitionValInferringUnsafe___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_generateCoinductiveConstructor_spec__7___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_forallBoundedTelescope___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_generateCoinductiveConstructor_spec__8___redArg(lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_forallBoundedTelescope___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_generateCoinductiveConstructor_spec__8___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_forallBoundedTelescope___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_generateCoinductiveConstructor_spec__8(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_forallBoundedTelescope___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_generateCoinductiveConstructor_spec__8___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Coinductive_0__Lean_Elab_Command_generateCoinductiveConstructor___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_Coinductive_0__Lean_Elab_Command_generateCoinductiveConstructor___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_assign___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_generateCoinductiveConstructor_spec__3___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_assign___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_generateCoinductiveConstructor_spec__3___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_addTrace___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_generateCoinductiveConstructor_spec__5___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_generateCoinductiveConstructor_spec__5___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Elab_Coinductive_0__Lean_Elab_Command_generateCoinductiveConstructor___lam__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 35, .m_capacity = 35, .m_length = 34, .m_data = "The conclusion of the constructor "};
static const lean_object* l___private_Lean_Elab_Coinductive_0__Lean_Elab_Command_generateCoinductiveConstructor___lam__1___closed__0 = (const lean_object*)&l___private_Lean_Elab_Coinductive_0__Lean_Elab_Command_generateCoinductiveConstructor___lam__1___closed__0_value;
static lean_once_cell_t l___private_Lean_Elab_Coinductive_0__Lean_Elab_Command_generateCoinductiveConstructor___lam__1___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Elab_Coinductive_0__Lean_Elab_Command_generateCoinductiveConstructor___lam__1___closed__1;
static const lean_string_object l___private_Lean_Elab_Coinductive_0__Lean_Elab_Command_generateCoinductiveConstructor___lam__1___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = " is "};
static const lean_object* l___private_Lean_Elab_Coinductive_0__Lean_Elab_Command_generateCoinductiveConstructor___lam__1___closed__2 = (const lean_object*)&l___private_Lean_Elab_Coinductive_0__Lean_Elab_Command_generateCoinductiveConstructor___lam__1___closed__2_value;
static lean_once_cell_t l___private_Lean_Elab_Coinductive_0__Lean_Elab_Command_generateCoinductiveConstructor___lam__1___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Elab_Coinductive_0__Lean_Elab_Command_generateCoinductiveConstructor___lam__1___closed__3;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Coinductive_0__Lean_Elab_Command_generateCoinductiveConstructor___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_Coinductive_0__Lean_Elab_Command_generateCoinductiveConstructor___lam__1___boxed(lean_object**);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_generateCoinductiveConstructor_spec__2(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_generateCoinductiveConstructor_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_generateCoinductiveConstructor_spec__1(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_generateCoinductiveConstructor_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Elab_Coinductive_0__Lean_Elab_Command_generateCoinductiveConstructor___lam__2___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 44, .m_capacity = 44, .m_length = 43, .m_data = "The elaborated constructor is of the type: "};
static const lean_object* l___private_Lean_Elab_Coinductive_0__Lean_Elab_Command_generateCoinductiveConstructor___lam__2___closed__0 = (const lean_object*)&l___private_Lean_Elab_Coinductive_0__Lean_Elab_Command_generateCoinductiveConstructor___lam__2___closed__0_value;
static lean_once_cell_t l___private_Lean_Elab_Coinductive_0__Lean_Elab_Command_generateCoinductiveConstructor___lam__2___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Elab_Coinductive_0__Lean_Elab_Command_generateCoinductiveConstructor___lam__2___closed__1;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Coinductive_0__Lean_Elab_Command_generateCoinductiveConstructor___lam__2(lean_object*, lean_object*, lean_object*, lean_object*, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_Coinductive_0__Lean_Elab_Command_generateCoinductiveConstructor___lam__2___boxed(lean_object**);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_generateCoinductiveConstructor_spec__0(size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_generateCoinductiveConstructor_spec__0___boxed(lean_object*, lean_object*, lean_object*);
static const lean_closure_object l___private_Lean_Elab_Coinductive_0__Lean_Elab_Command_generateCoinductiveConstructor___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*1, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Lean_Elab_Coinductive_0__Lean_Elab_Command_generateCoinductiveConstructor___lam__0___boxed, .m_arity = 8, .m_num_fixed = 1, .m_objs = {((lean_object*)&l___private_Lean_Elab_Coinductive_0__Lean_Elab_Command_initFn___closed__2_00___x40_Lean_Elab_Coinductive_793488904____hygCtx___hyg_2__value)} };
static const lean_object* l___private_Lean_Elab_Coinductive_0__Lean_Elab_Command_generateCoinductiveConstructor___closed__0 = (const lean_object*)&l___private_Lean_Elab_Coinductive_0__Lean_Elab_Command_generateCoinductiveConstructor___closed__0_value;
static const lean_string_object l___private_Lean_Elab_Coinductive_0__Lean_Elab_Command_generateCoinductiveConstructor___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 25, .m_capacity = 25, .m_length = 24, .m_data = "Generating constructor: "};
static const lean_object* l___private_Lean_Elab_Coinductive_0__Lean_Elab_Command_generateCoinductiveConstructor___closed__1 = (const lean_object*)&l___private_Lean_Elab_Coinductive_0__Lean_Elab_Command_generateCoinductiveConstructor___closed__1_value;
static lean_once_cell_t l___private_Lean_Elab_Coinductive_0__Lean_Elab_Command_generateCoinductiveConstructor___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Elab_Coinductive_0__Lean_Elab_Command_generateCoinductiveConstructor___closed__2;
static const lean_ctor_object l___private_Lean_Elab_Coinductive_0__Lean_Elab_Command_generateCoinductiveConstructor___boxed__const__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*0 + sizeof(size_t)*1, .m_other = 0, .m_tag = 0}, .m_objs = {(lean_object*)(size_t)(0ULL)}};
LEAN_EXPORT const lean_object* l___private_Lean_Elab_Coinductive_0__Lean_Elab_Command_generateCoinductiveConstructor___boxed__const__1 = (const lean_object*)&l___private_Lean_Elab_Coinductive_0__Lean_Elab_Command_generateCoinductiveConstructor___boxed__const__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Coinductive_0__Lean_Elab_Command_generateCoinductiveConstructor(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_Coinductive_0__Lean_Elab_Command_generateCoinductiveConstructor___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_assign___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_generateCoinductiveConstructor_spec__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_assign___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_generateCoinductiveConstructor_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_addTrace___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_generateCoinductiveConstructor_spec__5(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_generateCoinductiveConstructor_spec__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_panic___at___00Lean_getConstInfoCtor___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_generateCoinductiveConstructors_spec__0_spec__1___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_panic___at___00Lean_getConstInfoCtor___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_generateCoinductiveConstructors_spec__0_spec__1___closed__0;
static const lean_closure_object l_panic___at___00Lean_getConstInfoCtor___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_generateCoinductiveConstructors_spec__0_spec__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Core_instMonadCoreM___lam__0___boxed, .m_arity = 5, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_panic___at___00Lean_getConstInfoCtor___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_generateCoinductiveConstructors_spec__0_spec__1___closed__1 = (const lean_object*)&l_panic___at___00Lean_getConstInfoCtor___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_generateCoinductiveConstructors_spec__0_spec__1___closed__1_value;
static const lean_closure_object l_panic___at___00Lean_getConstInfoCtor___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_generateCoinductiveConstructors_spec__0_spec__1___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Core_instMonadCoreM___lam__1___boxed, .m_arity = 7, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_panic___at___00Lean_getConstInfoCtor___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_generateCoinductiveConstructors_spec__0_spec__1___closed__2 = (const lean_object*)&l_panic___at___00Lean_getConstInfoCtor___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_generateCoinductiveConstructors_spec__0_spec__1___closed__2_value;
static const lean_closure_object l_panic___at___00Lean_getConstInfoCtor___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_generateCoinductiveConstructors_spec__0_spec__1___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Meta_instMonadMetaM___lam__0___boxed, .m_arity = 7, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_panic___at___00Lean_getConstInfoCtor___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_generateCoinductiveConstructors_spec__0_spec__1___closed__3 = (const lean_object*)&l_panic___at___00Lean_getConstInfoCtor___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_generateCoinductiveConstructors_spec__0_spec__1___closed__3_value;
static const lean_closure_object l_panic___at___00Lean_getConstInfoCtor___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_generateCoinductiveConstructors_spec__0_spec__1___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Meta_instMonadMetaM___lam__1___boxed, .m_arity = 9, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_panic___at___00Lean_getConstInfoCtor___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_generateCoinductiveConstructors_spec__0_spec__1___closed__4 = (const lean_object*)&l_panic___at___00Lean_getConstInfoCtor___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_generateCoinductiveConstructors_spec__0_spec__1___closed__4_value;
static const lean_closure_object l_panic___at___00Lean_getConstInfoCtor___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_generateCoinductiveConstructors_spec__0_spec__1___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Elab_Term_instMonadTermElabM___lam__0___boxed, .m_arity = 9, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_panic___at___00Lean_getConstInfoCtor___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_generateCoinductiveConstructors_spec__0_spec__1___closed__5 = (const lean_object*)&l_panic___at___00Lean_getConstInfoCtor___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_generateCoinductiveConstructors_spec__0_spec__1___closed__5_value;
static const lean_closure_object l_panic___at___00Lean_getConstInfoCtor___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_generateCoinductiveConstructors_spec__0_spec__1___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Elab_Term_instMonadTermElabM___lam__1___boxed, .m_arity = 11, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_panic___at___00Lean_getConstInfoCtor___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_generateCoinductiveConstructors_spec__0_spec__1___closed__6 = (const lean_object*)&l_panic___at___00Lean_getConstInfoCtor___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_generateCoinductiveConstructors_spec__0_spec__1___closed__6_value;
LEAN_EXPORT struct lean_results_1 l_panic___at___00Lean_getConstInfoCtor___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_generateCoinductiveConstructors_spec__0_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_panic___at___00Lean_getConstInfoCtor___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_generateCoinductiveConstructors_spec__0_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_Option_get___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_getConstInfoCtor___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_generateCoinductiveConstructors_spec__0_spec__0_spec__1_spec__5(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_getConstInfoCtor___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_generateCoinductiveConstructors_spec__0_spec__0_spec__1_spec__5___boxed(lean_object*, lean_object*);
static const lean_ctor_object l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_getConstInfoCtor___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_generateCoinductiveConstructors_spec__0_spec__0_spec__1_spec__6___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(1) << 1) | 1))}};
static const lean_object* l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_getConstInfoCtor___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_generateCoinductiveConstructors_spec__0_spec__0_spec__1_spec__6___closed__0 = (const lean_object*)&l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_getConstInfoCtor___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_generateCoinductiveConstructors_spec__0_spec__0_spec__1_spec__6___closed__0_value;
static const lean_string_object l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_getConstInfoCtor___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_generateCoinductiveConstructors_spec__0_spec__0_spec__1_spec__6___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 16, .m_capacity = 16, .m_length = 15, .m_data = "while expanding"};
static const lean_object* l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_getConstInfoCtor___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_generateCoinductiveConstructors_spec__0_spec__0_spec__1_spec__6___closed__1 = (const lean_object*)&l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_getConstInfoCtor___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_generateCoinductiveConstructors_spec__0_spec__0_spec__1_spec__6___closed__1_value;
static const lean_ctor_object l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_getConstInfoCtor___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_generateCoinductiveConstructors_spec__0_spec__0_spec__1_spec__6___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_getConstInfoCtor___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_generateCoinductiveConstructors_spec__0_spec__0_spec__1_spec__6___closed__1_value)}};
static const lean_object* l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_getConstInfoCtor___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_generateCoinductiveConstructors_spec__0_spec__0_spec__1_spec__6___closed__2 = (const lean_object*)&l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_getConstInfoCtor___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_generateCoinductiveConstructors_spec__0_spec__0_spec__1_spec__6___closed__2_value;
static const lean_ctor_object l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_getConstInfoCtor___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_generateCoinductiveConstructors_spec__0_spec__0_spec__1_spec__6___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)&l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_getConstInfoCtor___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_generateCoinductiveConstructors_spec__0_spec__0_spec__1_spec__6___closed__2_value)}};
static const lean_object* l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_getConstInfoCtor___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_generateCoinductiveConstructors_spec__0_spec__0_spec__1_spec__6___closed__3 = (const lean_object*)&l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_getConstInfoCtor___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_generateCoinductiveConstructors_spec__0_spec__0_spec__1_spec__6___closed__3_value;
LEAN_EXPORT lean_object* l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_getConstInfoCtor___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_generateCoinductiveConstructors_spec__0_spec__0_spec__1_spec__6(lean_object*, lean_object*);
static const lean_string_object l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_getConstInfoCtor___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_generateCoinductiveConstructors_spec__0_spec__0_spec__1___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 25, .m_capacity = 25, .m_length = 24, .m_data = "with resulting expansion"};
static const lean_object* l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_getConstInfoCtor___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_generateCoinductiveConstructors_spec__0_spec__0_spec__1___redArg___closed__0 = (const lean_object*)&l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_getConstInfoCtor___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_generateCoinductiveConstructors_spec__0_spec__0_spec__1___redArg___closed__0_value;
static const lean_ctor_object l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_getConstInfoCtor___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_generateCoinductiveConstructors_spec__0_spec__0_spec__1___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_getConstInfoCtor___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_generateCoinductiveConstructors_spec__0_spec__0_spec__1___redArg___closed__0_value)}};
static const lean_object* l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_getConstInfoCtor___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_generateCoinductiveConstructors_spec__0_spec__0_spec__1___redArg___closed__1 = (const lean_object*)&l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_getConstInfoCtor___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_generateCoinductiveConstructors_spec__0_spec__0_spec__1___redArg___closed__1_value;
static const lean_ctor_object l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_getConstInfoCtor___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_generateCoinductiveConstructors_spec__0_spec__0_spec__1___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)&l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_getConstInfoCtor___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_generateCoinductiveConstructors_spec__0_spec__0_spec__1___redArg___closed__1_value)}};
static const lean_object* l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_getConstInfoCtor___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_generateCoinductiveConstructors_spec__0_spec__0_spec__1___redArg___closed__2 = (const lean_object*)&l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_getConstInfoCtor___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_generateCoinductiveConstructors_spec__0_spec__0_spec__1___redArg___closed__2_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_getConstInfoCtor___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_generateCoinductiveConstructors_spec__0_spec__0_spec__1___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_getConstInfoCtor___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_generateCoinductiveConstructors_spec__0_spec__0_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_getConstInfoCtor___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_generateCoinductiveConstructors_spec__0_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_getConstInfoCtor___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_generateCoinductiveConstructors_spec__0_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_getConstInfoCtor___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_generateCoinductiveConstructors_spec__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "`"};
static const lean_object* l_Lean_getConstInfoCtor___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_generateCoinductiveConstructors_spec__0___closed__0 = (const lean_object*)&l_Lean_getConstInfoCtor___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_generateCoinductiveConstructors_spec__0___closed__0_value;
static lean_once_cell_t l_Lean_getConstInfoCtor___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_generateCoinductiveConstructors_spec__0___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_getConstInfoCtor___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_generateCoinductiveConstructors_spec__0___closed__1;
static const lean_string_object l_Lean_getConstInfoCtor___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_generateCoinductiveConstructors_spec__0___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 23, .m_capacity = 23, .m_length = 22, .m_data = "` is not a constructor"};
static const lean_object* l_Lean_getConstInfoCtor___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_generateCoinductiveConstructors_spec__0___closed__2 = (const lean_object*)&l_Lean_getConstInfoCtor___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_generateCoinductiveConstructors_spec__0___closed__2_value;
static lean_once_cell_t l_Lean_getConstInfoCtor___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_generateCoinductiveConstructors_spec__0___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_getConstInfoCtor___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_generateCoinductiveConstructors_spec__0___closed__3;
static const lean_string_object l_Lean_getConstInfoCtor___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_generateCoinductiveConstructors_spec__0___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 13, .m_data = "Lean.MonadEnv"};
static const lean_object* l_Lean_getConstInfoCtor___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_generateCoinductiveConstructors_spec__0___closed__4 = (const lean_object*)&l_Lean_getConstInfoCtor___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_generateCoinductiveConstructors_spec__0___closed__4_value;
static const lean_string_object l_Lean_getConstInfoCtor___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_generateCoinductiveConstructors_spec__0___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 13, .m_capacity = 13, .m_length = 12, .m_data = "Lean.isCtor\?"};
static const lean_object* l_Lean_getConstInfoCtor___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_generateCoinductiveConstructors_spec__0___closed__5 = (const lean_object*)&l_Lean_getConstInfoCtor___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_generateCoinductiveConstructors_spec__0___closed__5_value;
static const lean_string_object l_Lean_getConstInfoCtor___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_generateCoinductiveConstructors_spec__0___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 34, .m_capacity = 34, .m_length = 33, .m_data = "unreachable code has been reached"};
static const lean_object* l_Lean_getConstInfoCtor___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_generateCoinductiveConstructors_spec__0___closed__6 = (const lean_object*)&l_Lean_getConstInfoCtor___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_generateCoinductiveConstructors_spec__0___closed__6_value;
static lean_once_cell_t l_Lean_getConstInfoCtor___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_generateCoinductiveConstructors_spec__0___closed__7_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_getConstInfoCtor___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_generateCoinductiveConstructors_spec__0___closed__7;
LEAN_EXPORT struct lean_results_1 l_Lean_getConstInfoCtor___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_generateCoinductiveConstructors_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_getConstInfoCtor___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_generateCoinductiveConstructors_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_List_forIn_x27_loop___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_generateCoinductiveConstructors_spec__1___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_generateCoinductiveConstructors_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_generateCoinductiveConstructors_spec__2(lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_generateCoinductiveConstructors_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Coinductive_0__Lean_Elab_Command_generateCoinductiveConstructors(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_Coinductive_0__Lean_Elab_Command_generateCoinductiveConstructors___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_List_forIn_x27_loop___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_generateCoinductiveConstructors_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_generateCoinductiveConstructors_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_getConstInfoCtor___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_generateCoinductiveConstructors_spec__0_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_getConstInfoCtor___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_generateCoinductiveConstructors_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_getConstInfoCtor___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_generateCoinductiveConstructors_spec__0_spec__0_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_getConstInfoCtor___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_generateCoinductiveConstructors_spec__0_spec__0_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_withContext___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_mkCasesOnCoinductive_spec__4___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_mkCasesOnCoinductive_spec__4___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_withContext___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_mkCasesOnCoinductive_spec__4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_mkCasesOnCoinductive_spec__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_forallBoundedTelescope___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_mkCasesOnCoinductive_spec__5___redArg(lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_forallBoundedTelescope___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_mkCasesOnCoinductive_spec__5___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_forallBoundedTelescope___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_mkCasesOnCoinductive_spec__5(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_forallBoundedTelescope___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_mkCasesOnCoinductive_spec__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_mkCasesOnCoinductive_spec__2_spec__2_spec__5_spec__9_spec__12___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_mkCasesOnCoinductive_spec__2_spec__2_spec__5_spec__9_spec__12___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_mkCasesOnCoinductive_spec__2_spec__2_spec__5_spec__9_spec__11_spec__12___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_mkCasesOnCoinductive_spec__2_spec__2_spec__5_spec__9_spec__11_spec__12___redArg___closed__0;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_mkCasesOnCoinductive_spec__2_spec__2_spec__5_spec__9_spec__11_spec__12___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_mkCasesOnCoinductive_spec__2_spec__2_spec__5_spec__9_spec__11_spec__12___redArg___closed__1;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_mkCasesOnCoinductive_spec__2_spec__2_spec__5_spec__9_spec__11_spec__12___redArg___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_mkCasesOnCoinductive_spec__2_spec__2_spec__5_spec__9_spec__11_spec__12___redArg___closed__2;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_mkCasesOnCoinductive_spec__2_spec__2_spec__5_spec__9_spec__11_spec__12___redArg___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_mkCasesOnCoinductive_spec__2_spec__2_spec__5_spec__9_spec__11_spec__12___redArg___closed__3;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_mkCasesOnCoinductive_spec__2_spec__2_spec__5_spec__9_spec__11_spec__12___redArg___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_mkCasesOnCoinductive_spec__2_spec__2_spec__5_spec__9_spec__11_spec__12___redArg___closed__4;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_mkCasesOnCoinductive_spec__2_spec__2_spec__5_spec__9_spec__11_spec__12___redArg___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_mkCasesOnCoinductive_spec__2_spec__2_spec__5_spec__9_spec__11_spec__12___redArg___closed__5;
static const lean_string_object l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_mkCasesOnCoinductive_spec__2_spec__2_spec__5_spec__9_spec__11_spec__12___redArg___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 24, .m_capacity = 24, .m_length = 23, .m_data = "A private declaration `"};
static const lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_mkCasesOnCoinductive_spec__2_spec__2_spec__5_spec__9_spec__11_spec__12___redArg___closed__6 = (const lean_object*)&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_mkCasesOnCoinductive_spec__2_spec__2_spec__5_spec__9_spec__11_spec__12___redArg___closed__6_value;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_mkCasesOnCoinductive_spec__2_spec__2_spec__5_spec__9_spec__11_spec__12___redArg___closed__7_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_mkCasesOnCoinductive_spec__2_spec__2_spec__5_spec__9_spec__11_spec__12___redArg___closed__7;
static const lean_string_object l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_mkCasesOnCoinductive_spec__2_spec__2_spec__5_spec__9_spec__11_spec__12___redArg___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 79, .m_capacity = 79, .m_length = 78, .m_data = "` (from the current module) exists but would need to be public to access here."};
static const lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_mkCasesOnCoinductive_spec__2_spec__2_spec__5_spec__9_spec__11_spec__12___redArg___closed__8 = (const lean_object*)&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_mkCasesOnCoinductive_spec__2_spec__2_spec__5_spec__9_spec__11_spec__12___redArg___closed__8_value;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_mkCasesOnCoinductive_spec__2_spec__2_spec__5_spec__9_spec__11_spec__12___redArg___closed__9_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_mkCasesOnCoinductive_spec__2_spec__2_spec__5_spec__9_spec__11_spec__12___redArg___closed__9;
static const lean_string_object l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_mkCasesOnCoinductive_spec__2_spec__2_spec__5_spec__9_spec__11_spec__12___redArg___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 23, .m_capacity = 23, .m_length = 22, .m_data = "A public declaration `"};
static const lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_mkCasesOnCoinductive_spec__2_spec__2_spec__5_spec__9_spec__11_spec__12___redArg___closed__10 = (const lean_object*)&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_mkCasesOnCoinductive_spec__2_spec__2_spec__5_spec__9_spec__11_spec__12___redArg___closed__10_value;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_mkCasesOnCoinductive_spec__2_spec__2_spec__5_spec__9_spec__11_spec__12___redArg___closed__11_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_mkCasesOnCoinductive_spec__2_spec__2_spec__5_spec__9_spec__11_spec__12___redArg___closed__11;
static const lean_string_object l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_mkCasesOnCoinductive_spec__2_spec__2_spec__5_spec__9_spec__11_spec__12___redArg___closed__12_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 68, .m_capacity = 68, .m_length = 67, .m_data = "` exists but is imported privately; consider adding `public import "};
static const lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_mkCasesOnCoinductive_spec__2_spec__2_spec__5_spec__9_spec__11_spec__12___redArg___closed__12 = (const lean_object*)&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_mkCasesOnCoinductive_spec__2_spec__2_spec__5_spec__9_spec__11_spec__12___redArg___closed__12_value;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_mkCasesOnCoinductive_spec__2_spec__2_spec__5_spec__9_spec__11_spec__12___redArg___closed__13_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_mkCasesOnCoinductive_spec__2_spec__2_spec__5_spec__9_spec__11_spec__12___redArg___closed__13;
static const lean_string_object l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_mkCasesOnCoinductive_spec__2_spec__2_spec__5_spec__9_spec__11_spec__12___redArg___closed__14_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "`."};
static const lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_mkCasesOnCoinductive_spec__2_spec__2_spec__5_spec__9_spec__11_spec__12___redArg___closed__14 = (const lean_object*)&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_mkCasesOnCoinductive_spec__2_spec__2_spec__5_spec__9_spec__11_spec__12___redArg___closed__14_value;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_mkCasesOnCoinductive_spec__2_spec__2_spec__5_spec__9_spec__11_spec__12___redArg___closed__15_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_mkCasesOnCoinductive_spec__2_spec__2_spec__5_spec__9_spec__11_spec__12___redArg___closed__15;
static const lean_string_object l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_mkCasesOnCoinductive_spec__2_spec__2_spec__5_spec__9_spec__11_spec__12___redArg___closed__16_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 16, .m_capacity = 16, .m_length = 15, .m_data = "A declaration `"};
static const lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_mkCasesOnCoinductive_spec__2_spec__2_spec__5_spec__9_spec__11_spec__12___redArg___closed__16 = (const lean_object*)&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_mkCasesOnCoinductive_spec__2_spec__2_spec__5_spec__9_spec__11_spec__12___redArg___closed__16_value;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_mkCasesOnCoinductive_spec__2_spec__2_spec__5_spec__9_spec__11_spec__12___redArg___closed__17_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_mkCasesOnCoinductive_spec__2_spec__2_spec__5_spec__9_spec__11_spec__12___redArg___closed__17;
static const lean_string_object l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_mkCasesOnCoinductive_spec__2_spec__2_spec__5_spec__9_spec__11_spec__12___redArg___closed__18_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 35, .m_capacity = 35, .m_length = 34, .m_data = "` exists in the private scope of `"};
static const lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_mkCasesOnCoinductive_spec__2_spec__2_spec__5_spec__9_spec__11_spec__12___redArg___closed__18 = (const lean_object*)&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_mkCasesOnCoinductive_spec__2_spec__2_spec__5_spec__9_spec__11_spec__12___redArg___closed__18_value;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_mkCasesOnCoinductive_spec__2_spec__2_spec__5_spec__9_spec__11_spec__12___redArg___closed__19_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_mkCasesOnCoinductive_spec__2_spec__2_spec__5_spec__9_spec__11_spec__12___redArg___closed__19;
static const lean_string_object l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_mkCasesOnCoinductive_spec__2_spec__2_spec__5_spec__9_spec__11_spec__12___redArg___closed__20_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 56, .m_capacity = 56, .m_length = 55, .m_data = "`, which is accessible here through `import all`, but `"};
static const lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_mkCasesOnCoinductive_spec__2_spec__2_spec__5_spec__9_spec__11_spec__12___redArg___closed__20 = (const lean_object*)&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_mkCasesOnCoinductive_spec__2_spec__2_spec__5_spec__9_spec__11_spec__12___redArg___closed__20_value;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_mkCasesOnCoinductive_spec__2_spec__2_spec__5_spec__9_spec__11_spec__12___redArg___closed__21_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_mkCasesOnCoinductive_spec__2_spec__2_spec__5_spec__9_spec__11_spec__12___redArg___closed__21;
static const lean_string_object l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_mkCasesOnCoinductive_spec__2_spec__2_spec__5_spec__9_spec__11_spec__12___redArg___closed__22_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 66, .m_capacity = 66, .m_length = 65, .m_data = "` does not export it, so it cannot be accessed in a public scope."};
static const lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_mkCasesOnCoinductive_spec__2_spec__2_spec__5_spec__9_spec__11_spec__12___redArg___closed__22 = (const lean_object*)&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_mkCasesOnCoinductive_spec__2_spec__2_spec__5_spec__9_spec__11_spec__12___redArg___closed__22_value;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_mkCasesOnCoinductive_spec__2_spec__2_spec__5_spec__9_spec__11_spec__12___redArg___closed__23_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_mkCasesOnCoinductive_spec__2_spec__2_spec__5_spec__9_spec__11_spec__12___redArg___closed__23;
static const lean_string_object l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_mkCasesOnCoinductive_spec__2_spec__2_spec__5_spec__9_spec__11_spec__12___redArg___closed__24_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "` (from `"};
static const lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_mkCasesOnCoinductive_spec__2_spec__2_spec__5_spec__9_spec__11_spec__12___redArg___closed__24 = (const lean_object*)&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_mkCasesOnCoinductive_spec__2_spec__2_spec__5_spec__9_spec__11_spec__12___redArg___closed__24_value;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_mkCasesOnCoinductive_spec__2_spec__2_spec__5_spec__9_spec__11_spec__12___redArg___closed__25_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_mkCasesOnCoinductive_spec__2_spec__2_spec__5_spec__9_spec__11_spec__12___redArg___closed__25;
static const lean_string_object l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_mkCasesOnCoinductive_spec__2_spec__2_spec__5_spec__9_spec__11_spec__12___redArg___closed__26_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 54, .m_capacity = 54, .m_length = 53, .m_data = "`) exists but would need to be public to access here."};
static const lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_mkCasesOnCoinductive_spec__2_spec__2_spec__5_spec__9_spec__11_spec__12___redArg___closed__26 = (const lean_object*)&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_mkCasesOnCoinductive_spec__2_spec__2_spec__5_spec__9_spec__11_spec__12___redArg___closed__26_value;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_mkCasesOnCoinductive_spec__2_spec__2_spec__5_spec__9_spec__11_spec__12___redArg___closed__27_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_mkCasesOnCoinductive_spec__2_spec__2_spec__5_spec__9_spec__11_spec__12___redArg___closed__27;
LEAN_EXPORT struct lean_results_1 l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_mkCasesOnCoinductive_spec__2_spec__2_spec__5_spec__9_spec__11_spec__12___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_mkCasesOnCoinductive_spec__2_spec__2_spec__5_spec__9_spec__11_spec__12___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_mkCasesOnCoinductive_spec__2_spec__2_spec__5_spec__9_spec__11(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_mkCasesOnCoinductive_spec__2_spec__2_spec__5_spec__9_spec__11___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_mkCasesOnCoinductive_spec__2_spec__2_spec__5_spec__9___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_mkCasesOnCoinductive_spec__2_spec__2_spec__5_spec__9___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_mkCasesOnCoinductive_spec__2_spec__2_spec__5___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 19, .m_capacity = 19, .m_length = 18, .m_data = "Unknown constant `"};
static const lean_object* l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_mkCasesOnCoinductive_spec__2_spec__2_spec__5___redArg___closed__0 = (const lean_object*)&l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_mkCasesOnCoinductive_spec__2_spec__2_spec__5___redArg___closed__0_value;
static lean_once_cell_t l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_mkCasesOnCoinductive_spec__2_spec__2_spec__5___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_mkCasesOnCoinductive_spec__2_spec__2_spec__5___redArg___closed__1;
LEAN_EXPORT struct lean_results_1 l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_mkCasesOnCoinductive_spec__2_spec__2_spec__5___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_mkCasesOnCoinductive_spec__2_spec__2_spec__5___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_mkCasesOnCoinductive_spec__2_spec__2___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_mkCasesOnCoinductive_spec__2_spec__2___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_getConstInfo___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_mkCasesOnCoinductive_spec__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_getConstInfo___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_mkCasesOnCoinductive_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_mkCasesOnCoinductive_spec__1(lean_object*, lean_object*, size_t, size_t);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_mkCasesOnCoinductive_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_mkCasesOnCoinductive_spec__6___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_mkCasesOnCoinductive_spec__6___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_mkCasesOnCoinductive_spec__6___lam__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_mkCasesOnCoinductive_spec__6___lam__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_mkCasesOnCoinductive_spec__6___lam__3___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 22, .m_capacity = 22, .m_length = 21, .m_data = "Expected one argument"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_mkCasesOnCoinductive_spec__6___lam__3___closed__0 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_mkCasesOnCoinductive_spec__6___lam__3___closed__0_value;
static lean_once_cell_t l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_mkCasesOnCoinductive_spec__6___lam__3___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_mkCasesOnCoinductive_spec__6___lam__3___closed__1;
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_mkCasesOnCoinductive_spec__6___lam__3___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 17, .m_capacity = 17, .m_length = 16, .m_data = "cases_eliminator"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_mkCasesOnCoinductive_spec__6___lam__3___closed__2 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_mkCasesOnCoinductive_spec__6___lam__3___closed__2_value;
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_mkCasesOnCoinductive_spec__6___lam__3___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_mkCasesOnCoinductive_spec__6___lam__3___closed__2_value),LEAN_SCALAR_PTR_LITERAL(244, 14, 239, 189, 147, 54, 173, 250)}};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_mkCasesOnCoinductive_spec__6___lam__3___closed__3 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_mkCasesOnCoinductive_spec__6___lam__3___closed__3_value;
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_mkCasesOnCoinductive_spec__6___lam__3___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 13, .m_capacity = 13, .m_length = 12, .m_data = "elab_as_elim"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_mkCasesOnCoinductive_spec__6___lam__3___closed__4 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_mkCasesOnCoinductive_spec__6___lam__3___closed__4_value;
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_mkCasesOnCoinductive_spec__6___lam__3___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_mkCasesOnCoinductive_spec__6___lam__3___closed__4_value),LEAN_SCALAR_PTR_LITERAL(82, 49, 111, 107, 153, 28, 187, 88)}};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_mkCasesOnCoinductive_spec__6___lam__3___closed__5 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_mkCasesOnCoinductive_spec__6___lam__3___closed__5_value;
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_mkCasesOnCoinductive_spec__6___lam__3___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 26, .m_capacity = 26, .m_length = 25, .m_data = "expected to be quantifier"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_mkCasesOnCoinductive_spec__6___lam__3___closed__6 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_mkCasesOnCoinductive_spec__6___lam__3___closed__6_value;
static lean_once_cell_t l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_mkCasesOnCoinductive_spec__6___lam__3___closed__7_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_mkCasesOnCoinductive_spec__6___lam__3___closed__7;
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_mkCasesOnCoinductive_spec__6___lam__3(lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_mkCasesOnCoinductive_spec__6___lam__3___boxed(lean_object**);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_mkCasesOnCoinductive_spec__6___lam__4(lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_mkCasesOnCoinductive_spec__6___lam__4___boxed(lean_object**);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_mkCasesOnCoinductive_spec__6___lam__5(lean_object*, uint8_t, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_mkCasesOnCoinductive_spec__6___lam__5___boxed(lean_object**);
LEAN_EXPORT uint8_t l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_mkCasesOnCoinductive_spec__6___lam__1(uint8_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_mkCasesOnCoinductive_spec__6___lam__1___boxed(lean_object*, lean_object*);
static const lean_closure_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_mkCasesOnCoinductive_spec__6___lam__6___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*1, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_mkCasesOnCoinductive_spec__6___lam__1___boxed, .m_arity = 2, .m_num_fixed = 1, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1))} };
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_mkCasesOnCoinductive_spec__6___lam__6___closed__0 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_mkCasesOnCoinductive_spec__6___lam__6___closed__0_value;
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_mkCasesOnCoinductive_spec__6___lam__6(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_mkCasesOnCoinductive_spec__6___lam__6___boxed(lean_object**);
LEAN_EXPORT struct lean_results_1 l_Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_mkCasesOnCoinductive_spec__3_spec__4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_mkCasesOnCoinductive_spec__3_spec__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_mkConstWithLevelParams___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_mkCasesOnCoinductive_spec__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkConstWithLevelParams___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_mkCasesOnCoinductive_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_mkCasesOnCoinductive_spec__6___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(1) << 1) | 1))}};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_mkCasesOnCoinductive_spec__6___closed__0 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_mkCasesOnCoinductive_spec__6___closed__0_value;
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_mkCasesOnCoinductive_spec__6(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_mkCasesOnCoinductive_spec__6___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_mkCasesOnCoinductive_spec__0(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_mkCasesOnCoinductive_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Coinductive_0__Lean_Elab_Command_mkCasesOnCoinductive___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_Coinductive_0__Lean_Elab_Command_mkCasesOnCoinductive___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_mkCasesOnCoinductive_spec__7(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_mkCasesOnCoinductive_spec__7___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_array_object l___private_Lean_Elab_Coinductive_0__Lean_Elab_Command_mkCasesOnCoinductive___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l___private_Lean_Elab_Coinductive_0__Lean_Elab_Command_mkCasesOnCoinductive___closed__0 = (const lean_object*)&l___private_Lean_Elab_Coinductive_0__Lean_Elab_Command_mkCasesOnCoinductive___closed__0_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Coinductive_0__Lean_Elab_Command_mkCasesOnCoinductive(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_Coinductive_0__Lean_Elab_Command_mkCasesOnCoinductive___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_mkCasesOnCoinductive_spec__2_spec__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_mkCasesOnCoinductive_spec__2_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_mkCasesOnCoinductive_spec__2_spec__2_spec__5(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_mkCasesOnCoinductive_spec__2_spec__2_spec__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_mkCasesOnCoinductive_spec__2_spec__2_spec__5_spec__9(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_mkCasesOnCoinductive_spec__2_spec__2_spec__5_spec__9___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_mkCasesOnCoinductive_spec__2_spec__2_spec__5_spec__9_spec__11_spec__12(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_mkCasesOnCoinductive_spec__2_spec__2_spec__5_spec__9_spec__11_spec__12___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_mkCasesOnCoinductive_spec__2_spec__2_spec__5_spec__9_spec__12(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_mkCasesOnCoinductive_spec__2_spec__2_spec__5_spec__9_spec__12___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Command_elabCoinductive_spec__4___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "existential"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Command_elabCoinductive_spec__4___redArg___closed__0 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Command_elabCoinductive_spec__4___redArg___closed__0_value;
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Command_elabCoinductive_spec__4___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Command_elabCoinductive_spec__4___redArg___closed__0_value),LEAN_SCALAR_PTR_LITERAL(130, 178, 56, 87, 59, 132, 244, 77)}};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Command_elabCoinductive_spec__4___redArg___closed__1 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Command_elabCoinductive_spec__4___redArg___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Command_elabCoinductive_spec__4___redArg(lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Command_elabCoinductive_spec__4___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Command_elabCoinductive___lam__0(lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Command_elabCoinductive___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_Elab_Command_elabCoinductive_spec__5___redArg___lam__0(lean_object*, uint8_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_Elab_Command_elabCoinductive_spec__5___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_Elab_Command_elabCoinductive_spec__5___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_Elab_Command_elabCoinductive_spec__5___redArg___closed__0;
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_Elab_Command_elabCoinductive_spec__5___redArg(lean_object*, lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_Elab_Command_elabCoinductive_spec__5___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_getConstInfoInduct___at___00Lean_Elab_Command_elabCoinductive_spec__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 27, .m_capacity = 27, .m_length = 26, .m_data = "` is not an inductive type"};
static const lean_object* l_Lean_getConstInfoInduct___at___00Lean_Elab_Command_elabCoinductive_spec__0___closed__0 = (const lean_object*)&l_Lean_getConstInfoInduct___at___00Lean_Elab_Command_elabCoinductive_spec__0___closed__0_value;
static lean_once_cell_t l_Lean_getConstInfoInduct___at___00Lean_Elab_Command_elabCoinductive_spec__0___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_getConstInfoInduct___at___00Lean_Elab_Command_elabCoinductive_spec__0___closed__1;
LEAN_EXPORT struct lean_results_1 l_Lean_getConstInfoInduct___at___00Lean_Elab_Command_elabCoinductive_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_getConstInfoInduct___at___00Lean_Elab_Command_elabCoinductive_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Command_elabCoinductive_spec__1(size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Command_elabCoinductive_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00Lean_Elab_Command_elabCoinductive_spec__7(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Command_elabCoinductive_spec__6(size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Command_elabCoinductive_spec__6___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Command_elabCoinductive_spec__2___lam__0(lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Command_elabCoinductive_spec__2___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Command_elabCoinductive_spec__2(lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Command_elabCoinductive_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Command_elabCoinductive_spec__3(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Command_elabCoinductive_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Elab_Command_elabCoinductive___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 13, .m_data = "Elaborating: "};
static const lean_object* l_Lean_Elab_Command_elabCoinductive___closed__0 = (const lean_object*)&l_Lean_Elab_Command_elabCoinductive___closed__0_value;
static lean_once_cell_t l_Lean_Elab_Command_elabCoinductive___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_Command_elabCoinductive___closed__1;
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Command_elabCoinductive(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Command_elabCoinductive___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Command_elabCoinductive_spec__4(lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Command_elabCoinductive_spec__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_Elab_Command_elabCoinductive_spec__5(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_Elab_Command_elabCoinductive_spec__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Coinductive_0__Lean_Elab_Command_initFn_00___x40_Lean_Elab_Coinductive_793488904____hygCtx___hyg_2_(){
_start:
{
lean_object* v___x_66_; uint8_t v___x_67_; lean_object* v___x_68_; 
v___x_66_ = ((lean_object*)(l___private_Lean_Elab_Coinductive_0__Lean_Elab_Command_initFn___closed__2_00___x40_Lean_Elab_Coinductive_793488904____hygCtx___hyg_2_));
v___x_67_ = 0;
v___x_68_ = ((lean_object*)(l___private_Lean_Elab_Coinductive_0__Lean_Elab_Command_initFn___closed__27_00___x40_Lean_Elab_Coinductive_793488904____hygCtx___hyg_2_));
return l_Lean_registerTraceClass(v___x_66_, v___x_67_, v___x_68_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_Coinductive_0__Lean_Elab_Command_initFn_00___x40_Lean_Elab_Coinductive_793488904____hygCtx___hyg_2____boxed(lean_object* v_a_71_){
_start:
{
lean_object* v_res_72_; 
{
struct lean_results_1 _res = l___private_Lean_Elab_Coinductive_0__Lean_Elab_Command_initFn_00___x40_Lean_Elab_Coinductive_793488904____hygCtx___hyg_2_();
v_res_72_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_72_, 0, _res.v0);
}
return v_res_72_;
}
}
static lean_object* _init_l_Lean_Elab_Command_instInhabitedCoinductiveElabData_default___closed__1(void){
_start:
{
lean_object* v___x_75_; uint8_t v___x_76_; lean_object* v___x_77_; lean_object* v___x_78_; lean_object* v___x_79_; lean_object* v___x_80_; lean_object* v___x_81_; 
v___x_75_ = lean_box(0);
v___x_76_ = 0;
v___x_77_ = ((lean_object*)(l_Lean_Elab_Command_instInhabitedCoinductiveElabData_default___closed__0));
v___x_78_ = l_Lean_Elab_instInhabitedModifiers_default;
v___x_79_ = lean_box(0);
v___x_80_ = lean_box(0);
v___x_81_ = lean_alloc_ctor(0, 6, 1);
lean_ctor_set(v___x_81_, 0, v___x_80_);
lean_ctor_set(v___x_81_, 1, v___x_79_);
lean_ctor_set(v___x_81_, 2, v___x_80_);
lean_ctor_set(v___x_81_, 3, v___x_78_);
lean_ctor_set(v___x_81_, 4, v___x_77_);
lean_ctor_set(v___x_81_, 5, v___x_75_);
lean_ctor_set_uint8(v___x_81_, sizeof(void*)*6, v___x_76_);
return v___x_81_;
}
}
static lean_object* _init_l_Lean_Elab_Command_instInhabitedCoinductiveElabData_default(void){
_start:
{
lean_object* v___x_82_; 
v___x_82_ = lean_obj_once(&l_Lean_Elab_Command_instInhabitedCoinductiveElabData_default___closed__1, &l_Lean_Elab_Command_instInhabitedCoinductiveElabData_default___closed__1_once, _init_l_Lean_Elab_Command_instInhabitedCoinductiveElabData_default___closed__1);
return v___x_82_;
}
}
static lean_object* _init_l_Lean_Elab_Command_instInhabitedCoinductiveElabData(void){
_start:
{
lean_object* v___x_83_; 
v___x_83_ = l_Lean_Elab_Command_instInhabitedCoinductiveElabData_default;
return v___x_83_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Command_addFunctorPostfix(lean_object* v_x_87_){
_start:
{
lean_object* v___x_88_; lean_object* v___x_89_; 
v___x_88_ = ((lean_object*)(l_Lean_Elab_Command_addFunctorPostfix___closed__1));
v___x_89_ = l_Lean_Name_append(v_x_87_, v___x_88_);
return v___x_89_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Command_removeFunctorPostfix(lean_object* v_x_90_){
_start:
{
uint8_t v___x_91_; 
v___x_91_ = l_Lean_Name_hasMacroScopes(v_x_90_);
if (v___x_91_ == 0)
{
lean_object* v___x_92_; 
v___x_92_ = l_Lean_Name_getPrefix(v_x_90_);
lean_dec(v_x_90_);
return v___x_92_;
}
else
{
lean_object* v_view_93_; lean_object* v_name_94_; lean_object* v_imported_95_; lean_object* v_ctx_96_; lean_object* v_scopes_97_; lean_object* v___x_99_; uint8_t v_isShared_100_; uint8_t v_isSharedCheck_106_; 
v_view_93_ = l_Lean_extractMacroScopes(v_x_90_);
v_name_94_ = lean_ctor_get(v_view_93_, 0);
v_imported_95_ = lean_ctor_get(v_view_93_, 1);
v_ctx_96_ = lean_ctor_get(v_view_93_, 2);
v_scopes_97_ = lean_ctor_get(v_view_93_, 3);
v_isSharedCheck_106_ = !lean_is_exclusive(v_view_93_);
if (v_isSharedCheck_106_ == 0)
{
v___x_99_ = v_view_93_;
v_isShared_100_ = v_isSharedCheck_106_;
goto v_resetjp_98_;
}
else
{
lean_inc(v_scopes_97_);
lean_inc(v_ctx_96_);
lean_inc(v_imported_95_);
lean_inc(v_name_94_);
lean_dec(v_view_93_);
v___x_99_ = lean_box(0);
v_isShared_100_ = v_isSharedCheck_106_;
goto v_resetjp_98_;
}
v_resetjp_98_:
{
lean_object* v___x_101_; lean_object* v___x_103_; 
v___x_101_ = l_Lean_Name_getPrefix(v_name_94_);
lean_dec(v_name_94_);
if (v_isShared_100_ == 0)
{
lean_ctor_set(v___x_99_, 0, v___x_101_);
v___x_103_ = v___x_99_;
goto v_reusejp_102_;
}
else
{
lean_object* v_reuseFailAlloc_105_; 
v_reuseFailAlloc_105_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v_reuseFailAlloc_105_, 0, v___x_101_);
lean_ctor_set(v_reuseFailAlloc_105_, 1, v_imported_95_);
lean_ctor_set(v_reuseFailAlloc_105_, 2, v_ctx_96_);
lean_ctor_set(v_reuseFailAlloc_105_, 3, v_scopes_97_);
v___x_103_ = v_reuseFailAlloc_105_;
goto v_reusejp_102_;
}
v_reusejp_102_:
{
lean_object* v___x_104_; 
v___x_104_ = l_Lean_MacroScopesView_review(v___x_103_);
return v___x_104_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_panic___at___00Lean_Elab_Command_removeFunctorPostfixInCtor_spec__0(lean_object* v_msg_107_){
_start:
{
lean_object* v___x_108_; lean_object* v___x_109_; 
v___x_108_ = lean_box(0);
v___x_109_ = lean_panic_fn_borrowed(v___x_108_, v_msg_107_);
return v___x_109_;
}
}
static lean_object* _init_l_Lean_Elab_Command_removeFunctorPostfixInCtor___closed__3(void){
_start:
{
lean_object* v___x_113_; lean_object* v___x_114_; lean_object* v___x_115_; lean_object* v___x_116_; lean_object* v___x_117_; lean_object* v___x_118_; 
v___x_113_ = ((lean_object*)(l_Lean_Elab_Command_removeFunctorPostfixInCtor___closed__2));
v___x_114_ = lean_unsigned_to_nat(13u);
v___x_115_ = lean_unsigned_to_nat(126u);
v___x_116_ = ((lean_object*)(l_Lean_Elab_Command_removeFunctorPostfixInCtor___closed__1));
v___x_117_ = ((lean_object*)(l_Lean_Elab_Command_removeFunctorPostfixInCtor___closed__0));
v___x_118_ = l_mkPanicMessageWithDecl(v___x_117_, v___x_116_, v___x_115_, v___x_114_, v___x_113_);
return v___x_118_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Command_removeFunctorPostfixInCtor(lean_object* v_x_119_){
_start:
{
if (lean_obj_tag(v_x_119_) == 1)
{
lean_object* v_pre_120_; lean_object* v_str_121_; lean_object* v___x_122_; lean_object* v___x_123_; 
v_pre_120_ = lean_ctor_get(v_x_119_, 0);
lean_inc(v_pre_120_);
v_str_121_ = lean_ctor_get(v_x_119_, 1);
lean_inc_ref(v_str_121_);
lean_dec_ref_known(v_x_119_, 2);
v___x_122_ = l_Lean_Elab_Command_removeFunctorPostfix(v_pre_120_);
v___x_123_ = l_Lean_Name_str___override(v___x_122_, v_str_121_);
return v___x_123_;
}
else
{
lean_object* v___x_124_; lean_object* v___x_125_; 
lean_dec(v_x_119_);
v___x_124_ = lean_obj_once(&l_Lean_Elab_Command_removeFunctorPostfixInCtor___closed__3, &l_Lean_Elab_Command_removeFunctorPostfixInCtor___closed__3_once, _init_l_Lean_Elab_Command_removeFunctorPostfixInCtor___closed__3);
v___x_125_ = l_panic___at___00Lean_Elab_Command_removeFunctorPostfixInCtor_spec__0(v___x_124_);
return v___x_125_;
}
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Coinductive_0__Lean_Elab_Command_rewriteGoalUsingEq(lean_object* v_goal_131_, lean_object* v_eq_132_, uint8_t v_symm_133_, lean_object* v_a_134_, lean_object* v_a_135_, lean_object* v_a_136_, lean_object* v_a_137_){
_start:
{
lean_object* v___y_139_; uint8_t v___y_140_; 
lean_inc(v_goal_131_);
{
struct lean_results_1 _res = l_Lean_MVarId_getType(v_goal_131_, v_a_134_, v_a_135_, v_a_136_, v_a_137_);
v___y_139_ = _res.v0;
v___y_140_ = _res.v1;
}
if (v___y_140_ == 0)
{
lean_object* v___x_141_; lean_object* v___y_142_; uint8_t v___y_143_; 
v___x_141_ = ((lean_object*)(l___private_Lean_Elab_Coinductive_0__Lean_Elab_Command_rewriteGoalUsingEq___closed__0));
lean_inc(v_goal_131_);
{
struct lean_results_1 _res = l_Lean_MVarId_rewrite(v_goal_131_, v___y_139_, v_eq_132_, v_symm_133_, v___x_141_, v_a_134_, v_a_135_, v_a_136_, v_a_137_);
v___y_142_ = _res.v0;
v___y_143_ = _res.v1;
}
if (v___y_143_ == 0)
{
lean_object* v_eNew_144_; lean_object* v_eqProof_145_; 
v_eNew_144_ = lean_ctor_get(v___y_142_, 0);
lean_inc_ref(v_eNew_144_);
v_eqProof_145_ = lean_ctor_get(v___y_142_, 1);
lean_inc_ref(v_eqProof_145_);
lean_dec(v___y_142_);
return l_Lean_MVarId_replaceTargetEq(v_goal_131_, v_eNew_144_, v_eqProof_145_, v_a_134_, v_a_135_, v_a_136_, v_a_137_);
}
else
{
uint8_t v_tag_148_; 
lean_dec(v_goal_131_);
v_tag_148_ = 1;
struct lean_results_1 _res = {v___y_142_, v_tag_148_};
return _res;
}
}
else
{
uint8_t v_tag_149_; 
lean_dec_ref(v_eq_132_);
lean_dec(v_goal_131_);
v_tag_149_ = 1;
struct lean_results_1 _res = {v___y_139_, v_tag_149_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_Coinductive_0__Lean_Elab_Command_rewriteGoalUsingEq___boxed(lean_object* v_goal_150_, lean_object* v_eq_151_, lean_object* v_symm_152_, lean_object* v_a_153_, lean_object* v_a_154_, lean_object* v_a_155_, lean_object* v_a_156_, lean_object* v_a_157_){
_start:
{
uint8_t v_symm_boxed_158_; lean_object* v_res_159_; 
v_symm_boxed_158_ = lean_unbox(v_symm_152_);
{
struct lean_results_1 _res = l___private_Lean_Elab_Coinductive_0__Lean_Elab_Command_rewriteGoalUsingEq(v_goal_150_, v_eq_151_, v_symm_boxed_158_, v_a_153_, v_a_154_, v_a_155_, v_a_156_);
v_res_159_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_159_, 0, _res.v0);
}
lean_dec(v_a_156_);
lean_dec_ref(v_a_155_);
lean_dec(v_a_154_);
lean_dec_ref(v_a_153_);
return v_res_159_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_instantiateMVars___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_generateEqLemmas_spec__5___redArg(lean_object* v_e_160_, lean_object* v___y_161_){
_start:
{
uint8_t v___x_163_; 
v___x_163_ = l_Lean_Expr_hasMVar(v_e_160_);
if (v___x_163_ == 0)
{
uint8_t v_tag_164_; 
v_tag_164_ = 0;
struct lean_results_1 _res = {v_e_160_, v_tag_164_};
return _res;
}
else
{
lean_object* v___x_165_; lean_object* v_mctx_166_; lean_object* v___x_167_; lean_object* v_fst_168_; lean_object* v_snd_169_; lean_object* v___x_170_; lean_object* v_cache_171_; lean_object* v_zetaDeltaFVarIds_172_; lean_object* v_postponed_173_; lean_object* v_diag_174_; lean_object* v___x_176_; uint8_t v_isShared_177_; uint8_t v_isSharedCheck_183_; 
v___x_165_ = lean_st_ref_get(v___y_161_);
v_mctx_166_ = lean_ctor_get(v___x_165_, 0);
lean_inc_ref(v_mctx_166_);
lean_dec(v___x_165_);
v___x_167_ = l_Lean_instantiateExprMVars___at___00Lean_instantiateMVarsCore_spec__0(v_e_160_, v_mctx_166_);
v_fst_168_ = lean_ctor_get(v___x_167_, 0);
lean_inc(v_fst_168_);
v_snd_169_ = lean_ctor_get(v___x_167_, 1);
lean_inc(v_snd_169_);
lean_dec_ref(v___x_167_);
v___x_170_ = lean_st_ref_take(v___y_161_);
v_cache_171_ = lean_ctor_get(v___x_170_, 1);
v_zetaDeltaFVarIds_172_ = lean_ctor_get(v___x_170_, 2);
v_postponed_173_ = lean_ctor_get(v___x_170_, 3);
v_diag_174_ = lean_ctor_get(v___x_170_, 4);
v_isSharedCheck_183_ = !lean_is_exclusive(v___x_170_);
if (v_isSharedCheck_183_ == 0)
{
lean_object* v_unused_184_; 
v_unused_184_ = lean_ctor_get(v___x_170_, 0);
lean_dec(v_unused_184_);
v___x_176_ = v___x_170_;
v_isShared_177_ = v_isSharedCheck_183_;
goto v_resetjp_175_;
}
else
{
lean_inc(v_diag_174_);
lean_inc(v_postponed_173_);
lean_inc(v_zetaDeltaFVarIds_172_);
lean_inc(v_cache_171_);
lean_dec(v___x_170_);
v___x_176_ = lean_box(0);
v_isShared_177_ = v_isSharedCheck_183_;
goto v_resetjp_175_;
}
v_resetjp_175_:
{
lean_object* v___x_179_; 
if (v_isShared_177_ == 0)
{
lean_ctor_set(v___x_176_, 0, v_snd_169_);
v___x_179_ = v___x_176_;
goto v_reusejp_178_;
}
else
{
lean_object* v_reuseFailAlloc_182_; 
v_reuseFailAlloc_182_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_182_, 0, v_snd_169_);
lean_ctor_set(v_reuseFailAlloc_182_, 1, v_cache_171_);
lean_ctor_set(v_reuseFailAlloc_182_, 2, v_zetaDeltaFVarIds_172_);
lean_ctor_set(v_reuseFailAlloc_182_, 3, v_postponed_173_);
lean_ctor_set(v_reuseFailAlloc_182_, 4, v_diag_174_);
v___x_179_ = v_reuseFailAlloc_182_;
goto v_reusejp_178_;
}
v_reusejp_178_:
{
lean_object* v___x_180_; uint8_t v_tag_181_; 
v___x_180_ = lean_st_ref_put(v___y_161_, v___x_179_);
v_tag_181_ = 0;
struct lean_results_1 _res = {v_fst_168_, v_tag_181_};
return _res;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_generateEqLemmas_spec__5___redArg___boxed(lean_object* v_e_185_, lean_object* v___y_186_, lean_object* v___y_187_){
_start:
{
lean_object* v_res_188_; 
{
struct lean_results_1 _res = l_Lean_instantiateMVars___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_generateEqLemmas_spec__5___redArg(v_e_185_, v___y_186_);
v_res_188_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_188_, 0, _res.v0);
}
lean_dec(v___y_186_);
return v_res_188_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_instantiateMVars___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_generateEqLemmas_spec__5(lean_object* v_e_189_, lean_object* v___y_190_, lean_object* v___y_191_, lean_object* v___y_192_, lean_object* v___y_193_){
_start:
{
return l_Lean_instantiateMVars___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_generateEqLemmas_spec__5___redArg(v_e_189_, v___y_191_);
}
}
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_generateEqLemmas_spec__5___boxed(lean_object* v_e_197_, lean_object* v___y_198_, lean_object* v___y_199_, lean_object* v___y_200_, lean_object* v___y_201_, lean_object* v___y_202_){
_start:
{
lean_object* v_res_203_; 
{
struct lean_results_1 _res = l_Lean_instantiateMVars___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_generateEqLemmas_spec__5(v_e_197_, v___y_198_, v___y_199_, v___y_200_, v___y_201_);
v_res_203_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_203_, 0, _res.v0);
}
lean_dec(v___y_201_);
lean_dec_ref(v___y_200_);
lean_dec(v___y_199_);
lean_dec_ref(v___y_198_);
return v_res_203_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_forallTelescopeReducing___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_generateEqLemmas_spec__6___redArg___lam__0(lean_object* v_k_204_, lean_object* v_b_205_, lean_object* v_c_206_, lean_object* v___y_207_, lean_object* v___y_208_, lean_object* v___y_209_, lean_object* v___y_210_){
_start:
{
lean_object* v___x_212_; 
lean_inc(v___y_210_);
lean_inc_ref(v___y_209_);
lean_inc(v___y_208_);
lean_inc_ref(v___y_207_);
v___x_212_ = lean_apply_7(v_k_204_, v_b_205_, v_c_206_, v___y_207_, v___y_208_, v___y_209_, v___y_210_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_212_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_212_);
lean_dec_ref(v___x_212_);
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_forallTelescopeReducing___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_generateEqLemmas_spec__6___redArg___lam__0___boxed(lean_object* v_k_213_, lean_object* v_b_214_, lean_object* v_c_215_, lean_object* v___y_216_, lean_object* v___y_217_, lean_object* v___y_218_, lean_object* v___y_219_, lean_object* v___y_220_){
_start:
{
lean_object* v_res_221_; 
{
struct lean_results_1 _res = l_Lean_Meta_forallTelescopeReducing___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_generateEqLemmas_spec__6___redArg___lam__0(v_k_213_, v_b_214_, v_c_215_, v___y_216_, v___y_217_, v___y_218_, v___y_219_);
v_res_221_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_221_, 0, _res.v0);
}
lean_dec(v___y_219_);
lean_dec_ref(v___y_218_);
lean_dec(v___y_217_);
lean_dec_ref(v___y_216_);
return v_res_221_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_forallTelescopeReducing___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_generateEqLemmas_spec__6___redArg(lean_object* v_type_222_, lean_object* v_k_223_, uint8_t v_cleanupAnnotations_224_, uint8_t v_whnfType_225_, lean_object* v___y_226_, lean_object* v___y_227_, lean_object* v___y_228_, lean_object* v___y_229_){
_start:
{
lean_object* v___f_231_; lean_object* v___y_232_; uint8_t v___y_233_; 
v___f_231_ = lean_alloc_closure((void*)(l_Lean_Meta_forallTelescopeReducing___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_generateEqLemmas_spec__6___redArg___lam__0___boxed), 8, 1);
lean_closure_set(v___f_231_, 0, v_k_223_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Basic_0__Lean_Meta_forallTelescopeReducingImp(lean_box(0), v_type_222_, v___f_231_, v_cleanupAnnotations_224_, v_whnfType_225_, v___y_226_, v___y_227_, v___y_228_, v___y_229_);
v___y_232_ = _res.v0;
v___y_233_ = _res.v1;
}
if (v___y_233_ == 0)
{
uint8_t v_tag_234_; 
v_tag_234_ = 0;
struct lean_results_1 _res = {v___y_232_, v_tag_234_};
return _res;
}
else
{
uint8_t v_tag_235_; 
v_tag_235_ = 1;
struct lean_results_1 _res = {v___y_232_, v_tag_235_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_forallTelescopeReducing___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_generateEqLemmas_spec__6___redArg___boxed(lean_object* v_type_236_, lean_object* v_k_237_, lean_object* v_cleanupAnnotations_238_, lean_object* v_whnfType_239_, lean_object* v___y_240_, lean_object* v___y_241_, lean_object* v___y_242_, lean_object* v___y_243_, lean_object* v___y_244_){
_start:
{
uint8_t v_cleanupAnnotations_boxed_245_; uint8_t v_whnfType_boxed_246_; lean_object* v_res_247_; 
v_cleanupAnnotations_boxed_245_ = lean_unbox(v_cleanupAnnotations_238_);
v_whnfType_boxed_246_ = lean_unbox(v_whnfType_239_);
{
struct lean_results_1 _res = l_Lean_Meta_forallTelescopeReducing___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_generateEqLemmas_spec__6___redArg(v_type_236_, v_k_237_, v_cleanupAnnotations_boxed_245_, v_whnfType_boxed_246_, v___y_240_, v___y_241_, v___y_242_, v___y_243_);
v_res_247_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_247_, 0, _res.v0);
}
lean_dec(v___y_243_);
lean_dec_ref(v___y_242_);
lean_dec(v___y_241_);
lean_dec_ref(v___y_240_);
return v_res_247_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_forallTelescopeReducing___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_generateEqLemmas_spec__6(lean_object* v_00_u03b1_248_, lean_object* v_type_249_, lean_object* v_k_250_, uint8_t v_cleanupAnnotations_251_, uint8_t v_whnfType_252_, lean_object* v___y_253_, lean_object* v___y_254_, lean_object* v___y_255_, lean_object* v___y_256_){
_start:
{
return l_Lean_Meta_forallTelescopeReducing___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_generateEqLemmas_spec__6___redArg(v_type_249_, v_k_250_, v_cleanupAnnotations_251_, v_whnfType_252_, v___y_253_, v___y_254_, v___y_255_, v___y_256_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_forallTelescopeReducing___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_generateEqLemmas_spec__6___boxed(lean_object* v_00_u03b1_260_, lean_object* v_type_261_, lean_object* v_k_262_, lean_object* v_cleanupAnnotations_263_, lean_object* v_whnfType_264_, lean_object* v___y_265_, lean_object* v___y_266_, lean_object* v___y_267_, lean_object* v___y_268_, lean_object* v___y_269_){
_start:
{
uint8_t v_cleanupAnnotations_boxed_270_; uint8_t v_whnfType_boxed_271_; lean_object* v_res_272_; 
v_cleanupAnnotations_boxed_270_ = lean_unbox(v_cleanupAnnotations_263_);
v_whnfType_boxed_271_ = lean_unbox(v_whnfType_264_);
{
struct lean_results_1 _res = l_Lean_Meta_forallTelescopeReducing___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_generateEqLemmas_spec__6(v_00_u03b1_260_, v_type_261_, v_k_262_, v_cleanupAnnotations_boxed_270_, v_whnfType_boxed_271_, v___y_265_, v___y_266_, v___y_267_, v___y_268_);
v_res_272_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_272_, 0, _res.v0);
}
lean_dec(v___y_268_);
lean_dec_ref(v___y_267_);
lean_dec(v___y_266_);
lean_dec_ref(v___y_265_);
return v_res_272_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_mkDefinitionValInferringUnsafe___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_generateEqLemmas_spec__7___redArg(lean_object* v_name_273_, lean_object* v_levelParams_274_, lean_object* v_type_275_, lean_object* v_value_276_, lean_object* v_hints_277_, lean_object* v___y_278_){
_start:
{
lean_object* v___x_280_; uint8_t v___y_282_; lean_object* v_env_290_; uint8_t v___x_291_; 
v___x_280_ = lean_st_ref_get(v___y_278_);
v_env_290_ = lean_ctor_get(v___x_280_, 0);
lean_inc_ref_n(v_env_290_, 2);
lean_dec(v___x_280_);
v___x_291_ = l_Lean_Environment_hasUnsafe(v_env_290_, v_type_275_);
if (v___x_291_ == 0)
{
uint8_t v___x_292_; 
v___x_292_ = l_Lean_Environment_hasUnsafe(v_env_290_, v_value_276_);
if (v___x_292_ == 0)
{
uint8_t v___x_293_; 
v___x_293_ = 1;
v___y_282_ = v___x_293_;
goto v___jp_281_;
}
else
{
goto v___jp_288_;
}
}
else
{
lean_dec_ref(v_env_290_);
goto v___jp_288_;
}
v___jp_281_:
{
lean_object* v___x_283_; lean_object* v___x_284_; lean_object* v___x_285_; lean_object* v___x_286_; uint8_t v_tag_287_; 
lean_inc(v_name_273_);
v___x_283_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_283_, 0, v_name_273_);
lean_ctor_set(v___x_283_, 1, v_levelParams_274_);
lean_ctor_set(v___x_283_, 2, v_type_275_);
v___x_284_ = lean_box(0);
v___x_285_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_285_, 0, v_name_273_);
lean_ctor_set(v___x_285_, 1, v___x_284_);
v___x_286_ = lean_alloc_ctor(0, 4, 1);
lean_ctor_set(v___x_286_, 0, v___x_283_);
lean_ctor_set(v___x_286_, 1, v_value_276_);
lean_ctor_set(v___x_286_, 2, v_hints_277_);
lean_ctor_set(v___x_286_, 3, v___x_285_);
lean_ctor_set_uint8(v___x_286_, sizeof(void*)*4, v___y_282_);
v_tag_287_ = 0;
struct lean_results_1 _res = {v___x_286_, v_tag_287_};
return _res;
}
v___jp_288_:
{
uint8_t v___x_289_; 
v___x_289_ = 0;
v___y_282_ = v___x_289_;
goto v___jp_281_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_mkDefinitionValInferringUnsafe___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_generateEqLemmas_spec__7___redArg___boxed(lean_object* v_name_294_, lean_object* v_levelParams_295_, lean_object* v_type_296_, lean_object* v_value_297_, lean_object* v_hints_298_, lean_object* v___y_299_, lean_object* v___y_300_){
_start:
{
lean_object* v_res_301_; 
{
struct lean_results_1 _res = l_Lean_mkDefinitionValInferringUnsafe___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_generateEqLemmas_spec__7___redArg(v_name_294_, v_levelParams_295_, v_type_296_, v_value_297_, v_hints_298_, v___y_299_);
v_res_301_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_301_, 0, _res.v0);
}
lean_dec(v___y_299_);
return v_res_301_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_mkDefinitionValInferringUnsafe___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_generateEqLemmas_spec__7(lean_object* v_name_302_, lean_object* v_levelParams_303_, lean_object* v_type_304_, lean_object* v_value_305_, lean_object* v_hints_306_, lean_object* v___y_307_, lean_object* v___y_308_, lean_object* v___y_309_, lean_object* v___y_310_){
_start:
{
return l_Lean_mkDefinitionValInferringUnsafe___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_generateEqLemmas_spec__7___redArg(v_name_302_, v_levelParams_303_, v_type_304_, v_value_305_, v_hints_306_, v___y_310_);
}
}
LEAN_EXPORT lean_object* l_Lean_mkDefinitionValInferringUnsafe___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_generateEqLemmas_spec__7___boxed(lean_object* v_name_314_, lean_object* v_levelParams_315_, lean_object* v_type_316_, lean_object* v_value_317_, lean_object* v_hints_318_, lean_object* v___y_319_, lean_object* v___y_320_, lean_object* v___y_321_, lean_object* v___y_322_, lean_object* v___y_323_){
_start:
{
lean_object* v_res_324_; 
{
struct lean_results_1 _res = l_Lean_mkDefinitionValInferringUnsafe___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_generateEqLemmas_spec__7(v_name_314_, v_levelParams_315_, v_type_316_, v_value_317_, v_hints_318_, v___y_319_, v___y_320_, v___y_321_, v___y_322_);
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
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_generateEqLemmas_spec__0(lean_object* v_a_325_, lean_object* v_a_326_){
_start:
{
if (!lean_is_scalar(v_a_325_))
{
lean_object* v_head_328_; lean_object* v_tail_329_; lean_object* v___x_331_; uint8_t v_isShared_332_; uint8_t v_isSharedCheck_338_; 
v_head_328_ = lean_ctor_get(v_a_325_, 0);
v_tail_329_ = lean_ctor_get(v_a_325_, 1);
v_isSharedCheck_338_ = !lean_is_exclusive(v_a_325_);
if (v_isSharedCheck_338_ == 0)
{
v___x_331_ = v_a_325_;
v_isShared_332_ = v_isSharedCheck_338_;
goto v_resetjp_330_;
}
else
{
lean_inc(v_tail_329_);
lean_inc(v_head_328_);
lean_dec(v_a_325_);
v___x_331_ = lean_box(0);
v_isShared_332_ = v_isSharedCheck_338_;
goto v_resetjp_330_;
}
v_resetjp_330_:
{
lean_object* v___x_333_; lean_object* v___x_335_; 
v___x_333_ = l_Lean_mkLevelParam(v_head_328_);
if (v_isShared_332_ == 0)
{
lean_ctor_set(v___x_331_, 1, v_a_326_);
lean_ctor_set(v___x_331_, 0, v___x_333_);
v___x_335_ = v___x_331_;
goto v_reusejp_334_;
}
else
{
lean_object* v_reuseFailAlloc_337_; 
v_reuseFailAlloc_337_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_337_, 0, v___x_333_);
lean_ctor_set(v_reuseFailAlloc_337_, 1, v_a_326_);
v___x_335_ = v_reuseFailAlloc_337_;
goto v_reusejp_334_;
}
v_reusejp_334_:
{
v_a_325_ = v_tail_329_;
v_a_326_ = v___x_335_;
goto _start;
}
}
}
else
{
lean_object* v___x_327_; 
v___x_327_ = l_List_reverse___redArg(v_a_326_);
return v___x_327_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_generateEqLemmas_spec__4_spec__5_spec__9_spec__12_spec__13___redArg(lean_object* v_x_339_, lean_object* v_x_340_, lean_object* v_x_341_, lean_object* v_x_342_){
_start:
{
lean_object* v_ks_343_; lean_object* v_vs_344_; lean_object* v___x_346_; uint8_t v_isShared_347_; uint8_t v_isSharedCheck_368_; 
v_ks_343_ = lean_ctor_get(v_x_339_, 0);
v_vs_344_ = lean_ctor_get(v_x_339_, 1);
v_isSharedCheck_368_ = !lean_is_exclusive(v_x_339_);
if (v_isSharedCheck_368_ == 0)
{
v___x_346_ = v_x_339_;
v_isShared_347_ = v_isSharedCheck_368_;
goto v_resetjp_345_;
}
else
{
lean_inc(v_vs_344_);
lean_inc(v_ks_343_);
lean_dec(v_x_339_);
v___x_346_ = lean_box(0);
v_isShared_347_ = v_isSharedCheck_368_;
goto v_resetjp_345_;
}
v_resetjp_345_:
{
lean_object* v___x_348_; uint8_t v___x_349_; 
v___x_348_ = lean_array_get_size(v_ks_343_);
v___x_349_ = lean_nat_dec_lt(v_x_340_, v___x_348_);
if (v___x_349_ == 0)
{
lean_object* v___x_350_; lean_object* v___x_351_; lean_object* v___x_353_; 
lean_dec(v_x_340_);
v___x_350_ = lean_array_push(v_ks_343_, v_x_341_);
v___x_351_ = lean_array_push(v_vs_344_, v_x_342_);
if (v_isShared_347_ == 0)
{
lean_ctor_set(v___x_346_, 1, v___x_351_);
lean_ctor_set(v___x_346_, 0, v___x_350_);
v___x_353_ = v___x_346_;
goto v_reusejp_352_;
}
else
{
lean_object* v_reuseFailAlloc_354_; 
v_reuseFailAlloc_354_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_354_, 0, v___x_350_);
lean_ctor_set(v_reuseFailAlloc_354_, 1, v___x_351_);
v___x_353_ = v_reuseFailAlloc_354_;
goto v_reusejp_352_;
}
v_reusejp_352_:
{
return v___x_353_;
}
}
else
{
lean_object* v_k_x27_355_; uint8_t v___x_356_; 
v_k_x27_355_ = lean_array_fget_borrowed(v_ks_343_, v_x_340_);
v___x_356_ = l_Lean_instBEqMVarId_beq(v_x_341_, v_k_x27_355_);
if (v___x_356_ == 0)
{
lean_object* v___x_358_; 
if (v_isShared_347_ == 0)
{
v___x_358_ = v___x_346_;
goto v_reusejp_357_;
}
else
{
lean_object* v_reuseFailAlloc_362_; 
v_reuseFailAlloc_362_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_362_, 0, v_ks_343_);
lean_ctor_set(v_reuseFailAlloc_362_, 1, v_vs_344_);
v___x_358_ = v_reuseFailAlloc_362_;
goto v_reusejp_357_;
}
v_reusejp_357_:
{
lean_object* v___x_359_; lean_object* v___x_360_; 
v___x_359_ = lean_unsigned_to_nat(1u);
v___x_360_ = lean_nat_add(v_x_340_, v___x_359_);
lean_dec(v_x_340_);
v_x_339_ = v___x_358_;
v_x_340_ = v___x_360_;
goto _start;
}
}
else
{
lean_object* v___x_363_; lean_object* v___x_364_; lean_object* v___x_366_; 
v___x_363_ = lean_array_fset(v_ks_343_, v_x_340_, v_x_341_);
v___x_364_ = lean_array_fset(v_vs_344_, v_x_340_, v_x_342_);
lean_dec(v_x_340_);
if (v_isShared_347_ == 0)
{
lean_ctor_set(v___x_346_, 1, v___x_364_);
lean_ctor_set(v___x_346_, 0, v___x_363_);
v___x_366_ = v___x_346_;
goto v_reusejp_365_;
}
else
{
lean_object* v_reuseFailAlloc_367_; 
v_reuseFailAlloc_367_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_367_, 0, v___x_363_);
lean_ctor_set(v_reuseFailAlloc_367_, 1, v___x_364_);
v___x_366_ = v_reuseFailAlloc_367_;
goto v_reusejp_365_;
}
v_reusejp_365_:
{
return v___x_366_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_generateEqLemmas_spec__4_spec__5_spec__9_spec__12___redArg(lean_object* v_n_369_, lean_object* v_k_370_, lean_object* v_v_371_){
_start:
{
lean_object* v___x_372_; lean_object* v___x_373_; 
v___x_372_ = lean_unsigned_to_nat(0u);
v___x_373_ = l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_generateEqLemmas_spec__4_spec__5_spec__9_spec__12_spec__13___redArg(v_n_369_, v___x_372_, v_k_370_, v_v_371_);
return v___x_373_;
}
}
static lean_object* _init_l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_generateEqLemmas_spec__4_spec__5_spec__9___redArg___closed__0(void){
_start:
{
lean_object* v___x_374_; 
v___x_374_ = l_Lean_PersistentHashMap_mkEmptyEntries___redArg();
return v___x_374_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_generateEqLemmas_spec__4_spec__5_spec__9___redArg(lean_object* v_x_375_, size_t v_x_376_, size_t v_x_377_, lean_object* v_x_378_, lean_object* v_x_379_){
_start:
{
if (lean_ptr_tag(v_x_375_) == 0)
{
lean_object* v_es_380_; size_t v___x_381_; size_t v___x_382_; lean_object* v_j_383_; lean_object* v___x_384_; uint8_t v___x_385_; 
v_es_380_ = lean_ctor_get(v_x_375_, 0);
v___x_381_ = ((size_t)31ULL);
v___x_382_ = lean_usize_land(v_x_376_, v___x_381_);
v_j_383_ = lean_usize_to_nat(v___x_382_);
v___x_384_ = lean_array_get_size(v_es_380_);
v___x_385_ = lean_nat_dec_lt(v_j_383_, v___x_384_);
if (v___x_385_ == 0)
{
lean_dec(v_j_383_);
lean_dec(v_x_379_);
lean_dec(v_x_378_);
return v_x_375_;
}
else
{
lean_object* v___x_387_; uint8_t v_isShared_388_; uint8_t v_isSharedCheck_425_; 
lean_inc_ref(v_es_380_);
v_isSharedCheck_425_ = !lean_is_exclusive(v_x_375_);
if (v_isSharedCheck_425_ == 0)
{
lean_object* v_unused_426_; 
v_unused_426_ = lean_ctor_get(v_x_375_, 0);
lean_dec(v_unused_426_);
v___x_387_ = v_x_375_;
v_isShared_388_ = v_isSharedCheck_425_;
goto v_resetjp_386_;
}
else
{
lean_dec(v_x_375_);
v___x_387_ = lean_box(0);
v_isShared_388_ = v_isSharedCheck_425_;
goto v_resetjp_386_;
}
v_resetjp_386_:
{
lean_object* v_xs_389_; lean_object* v_v_390_; lean_object* v___x_391_; lean_object* v_xs_x27_392_; lean_object* v___y_394_; 
v_xs_389_ = lean_ensure_exclusive_array(v_es_380_);
v_v_390_ = lean_array_fget_borrowed(v_xs_389_, v_j_383_);
v___x_391_ = lean_box(0);
v_xs_x27_392_ = lean_array_fset_exclusive_no_dec(v_xs_389_, v_j_383_, v___x_391_);
switch(lean_obj_tag(v_v_390_))
{
case 0:
{
lean_object* v_key_399_; lean_object* v_val_400_; lean_object* v___x_402_; uint8_t v_isShared_403_; uint8_t v_isSharedCheck_410_; 
v_key_399_ = lean_ctor_get(v_v_390_, 0);
v_val_400_ = lean_ctor_get(v_v_390_, 1);
v_isSharedCheck_410_ = !lean_is_exclusive(v_v_390_);
if (v_isSharedCheck_410_ == 0)
{
v___x_402_ = v_v_390_;
v_isShared_403_ = v_isSharedCheck_410_;
goto v_resetjp_401_;
}
else
{
lean_inc(v_val_400_);
lean_inc(v_key_399_);
lean_dec(v_v_390_);
v___x_402_ = lean_box(0);
v_isShared_403_ = v_isSharedCheck_410_;
goto v_resetjp_401_;
}
v_resetjp_401_:
{
uint8_t v___x_404_; 
v___x_404_ = l_Lean_instBEqMVarId_beq(v_x_378_, v_key_399_);
if (v___x_404_ == 0)
{
lean_object* v___x_405_; lean_object* v___x_406_; 
lean_del_object(v___x_402_);
v___x_405_ = l_Lean_PersistentHashMap_mkCollisionNode___redArg(v_key_399_, v_val_400_, v_x_378_, v_x_379_);
v___x_406_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_406_, 0, v___x_405_);
v___y_394_ = v___x_406_;
goto v___jp_393_;
}
else
{
lean_object* v___x_408_; 
lean_dec(v_val_400_);
lean_dec(v_key_399_);
if (v_isShared_403_ == 0)
{
lean_ctor_set(v___x_402_, 1, v_x_379_);
lean_ctor_set(v___x_402_, 0, v_x_378_);
v___x_408_ = v___x_402_;
goto v_reusejp_407_;
}
else
{
lean_object* v_reuseFailAlloc_409_; 
v_reuseFailAlloc_409_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_409_, 0, v_x_378_);
lean_ctor_set(v_reuseFailAlloc_409_, 1, v_x_379_);
v___x_408_ = v_reuseFailAlloc_409_;
goto v_reusejp_407_;
}
v_reusejp_407_:
{
v___y_394_ = v___x_408_;
goto v___jp_393_;
}
}
}
}
case 1:
{
lean_object* v_node_411_; lean_object* v___x_413_; uint8_t v_isShared_414_; uint8_t v_isSharedCheck_423_; 
v_node_411_ = lean_ctor_get(v_v_390_, 0);
v_isSharedCheck_423_ = !lean_is_exclusive(v_v_390_);
if (v_isSharedCheck_423_ == 0)
{
v___x_413_ = v_v_390_;
v_isShared_414_ = v_isSharedCheck_423_;
goto v_resetjp_412_;
}
else
{
lean_inc(v_node_411_);
lean_dec(v_v_390_);
v___x_413_ = lean_box(0);
v_isShared_414_ = v_isSharedCheck_423_;
goto v_resetjp_412_;
}
v_resetjp_412_:
{
size_t v___x_415_; size_t v___x_416_; size_t v___x_417_; size_t v___x_418_; lean_object* v___x_419_; lean_object* v___x_421_; 
v___x_415_ = ((size_t)5ULL);
v___x_416_ = lean_usize_shift_right(v_x_376_, v___x_415_);
v___x_417_ = ((size_t)1ULL);
v___x_418_ = lean_usize_add(v_x_377_, v___x_417_);
v___x_419_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_generateEqLemmas_spec__4_spec__5_spec__9___redArg(v_node_411_, v___x_416_, v___x_418_, v_x_378_, v_x_379_);
if (v_isShared_414_ == 0)
{
lean_ctor_set(v___x_413_, 0, v___x_419_);
v___x_421_ = v___x_413_;
goto v_reusejp_420_;
}
else
{
lean_object* v_reuseFailAlloc_422_; 
v_reuseFailAlloc_422_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_422_, 0, v___x_419_);
v___x_421_ = v_reuseFailAlloc_422_;
goto v_reusejp_420_;
}
v_reusejp_420_:
{
v___y_394_ = v___x_421_;
goto v___jp_393_;
}
}
}
case 2:
{
lean_object* v___x_424_; 
v___x_424_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_424_, 0, v_x_378_);
lean_ctor_set(v___x_424_, 1, v_x_379_);
v___y_394_ = v___x_424_;
goto v___jp_393_;
}
default: LEAN_UNREACHABLE();
}
v___jp_393_:
{
lean_object* v___x_395_; lean_object* v___x_397_; 
v___x_395_ = lean_array_fset(v_xs_x27_392_, v_j_383_, v___y_394_);
lean_dec(v_j_383_);
if (v_isShared_388_ == 0)
{
lean_ctor_set(v___x_387_, 0, v___x_395_);
v___x_397_ = v___x_387_;
goto v_reusejp_396_;
}
else
{
lean_object* v_reuseFailAlloc_398_; 
v_reuseFailAlloc_398_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_398_, 0, v___x_395_);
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
else
{
lean_object* v_ks_427_; lean_object* v_vs_428_; lean_object* v___x_430_; uint8_t v_isShared_431_; uint8_t v_isSharedCheck_446_; 
v_ks_427_ = lean_ctor_get(v_x_375_, 0);
v_vs_428_ = lean_ctor_get(v_x_375_, 1);
v_isSharedCheck_446_ = !lean_is_exclusive(v_x_375_);
if (v_isSharedCheck_446_ == 0)
{
v___x_430_ = v_x_375_;
v_isShared_431_ = v_isSharedCheck_446_;
goto v_resetjp_429_;
}
else
{
lean_inc(v_vs_428_);
lean_inc(v_ks_427_);
lean_dec(v_x_375_);
v___x_430_ = lean_box(0);
v_isShared_431_ = v_isSharedCheck_446_;
goto v_resetjp_429_;
}
v_resetjp_429_:
{
lean_object* v___x_433_; 
if (v_isShared_431_ == 0)
{
v___x_433_ = v___x_430_;
goto v_reusejp_432_;
}
else
{
lean_object* v_reuseFailAlloc_445_; 
v_reuseFailAlloc_445_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_445_, 0, v_ks_427_);
lean_ctor_set(v_reuseFailAlloc_445_, 1, v_vs_428_);
v___x_433_ = v_reuseFailAlloc_445_;
goto v_reusejp_432_;
}
v_reusejp_432_:
{
lean_object* v_newNode_434_; size_t v___x_435_; uint8_t v___x_436_; 
v_newNode_434_ = l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_generateEqLemmas_spec__4_spec__5_spec__9_spec__12___redArg(v___x_433_, v_x_378_, v_x_379_);
v___x_435_ = ((size_t)7ULL);
v___x_436_ = lean_usize_dec_le(v___x_435_, v_x_377_);
if (v___x_436_ == 0)
{
lean_object* v___x_437_; lean_object* v___x_438_; uint8_t v___x_439_; 
v___x_437_ = l_Lean_PersistentHashMap_getCollisionNodeSize___redArg(v_newNode_434_);
v___x_438_ = lean_unsigned_to_nat(4u);
v___x_439_ = lean_nat_dec_lt(v___x_437_, v___x_438_);
lean_dec(v___x_437_);
if (v___x_439_ == 0)
{
lean_object* v_ks_440_; lean_object* v_vs_441_; lean_object* v___x_442_; lean_object* v___x_443_; lean_object* v___x_444_; 
v_ks_440_ = lean_ctor_get(v_newNode_434_, 0);
lean_inc_ref(v_ks_440_);
v_vs_441_ = lean_ctor_get(v_newNode_434_, 1);
lean_inc_ref(v_vs_441_);
lean_dec_ref(v_newNode_434_);
v___x_442_ = lean_unsigned_to_nat(0u);
v___x_443_ = lean_obj_once(&l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_generateEqLemmas_spec__4_spec__5_spec__9___redArg___closed__0, &l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_generateEqLemmas_spec__4_spec__5_spec__9___redArg___closed__0_once, _init_l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_generateEqLemmas_spec__4_spec__5_spec__9___redArg___closed__0);
v___x_444_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_generateEqLemmas_spec__4_spec__5_spec__9_spec__13___redArg(v_x_377_, v_ks_440_, v_vs_441_, v___x_442_, v___x_443_);
lean_dec_ref(v_vs_441_);
lean_dec_ref(v_ks_440_);
return v___x_444_;
}
else
{
return v_newNode_434_;
}
}
else
{
return v_newNode_434_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_generateEqLemmas_spec__4_spec__5_spec__9_spec__13___redArg(size_t v_depth_447_, lean_object* v_keys_448_, lean_object* v_vals_449_, lean_object* v_i_450_, lean_object* v_entries_451_){
_start:
{
lean_object* v___x_452_; uint8_t v___x_453_; 
v___x_452_ = lean_array_get_size(v_keys_448_);
v___x_453_ = lean_nat_dec_lt(v_i_450_, v___x_452_);
if (v___x_453_ == 0)
{
lean_dec(v_i_450_);
return v_entries_451_;
}
else
{
lean_object* v_k_454_; lean_object* v_v_455_; uint64_t v___x_456_; size_t v_h_457_; size_t v___x_458_; lean_object* v___x_459_; size_t v___x_460_; size_t v___x_461_; size_t v___x_462_; size_t v_h_463_; lean_object* v___x_464_; lean_object* v___x_465_; 
v_k_454_ = lean_array_fget_borrowed(v_keys_448_, v_i_450_);
v_v_455_ = lean_array_fget_borrowed(v_vals_449_, v_i_450_);
v___x_456_ = l_Lean_instHashableMVarId_hash(v_k_454_);
v_h_457_ = lean_uint64_to_usize(v___x_456_);
v___x_458_ = ((size_t)5ULL);
v___x_459_ = lean_unsigned_to_nat(1u);
v___x_460_ = ((size_t)1ULL);
v___x_461_ = lean_usize_sub(v_depth_447_, v___x_460_);
v___x_462_ = lean_usize_mul(v___x_458_, v___x_461_);
v_h_463_ = lean_usize_shift_right(v_h_457_, v___x_462_);
v___x_464_ = lean_nat_add(v_i_450_, v___x_459_);
lean_dec(v_i_450_);
lean_inc(v_v_455_);
lean_inc(v_k_454_);
v___x_465_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_generateEqLemmas_spec__4_spec__5_spec__9___redArg(v_entries_451_, v_h_463_, v_depth_447_, v_k_454_, v_v_455_);
v_i_450_ = v___x_464_;
v_entries_451_ = v___x_465_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_generateEqLemmas_spec__4_spec__5_spec__9_spec__13___redArg___boxed(lean_object* v_depth_467_, lean_object* v_keys_468_, lean_object* v_vals_469_, lean_object* v_i_470_, lean_object* v_entries_471_){
_start:
{
size_t v_depth_boxed_472_; lean_object* v_res_473_; 
v_depth_boxed_472_ = lean_unbox_usize(v_depth_467_);
lean_dec(v_depth_467_);
v_res_473_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_generateEqLemmas_spec__4_spec__5_spec__9_spec__13___redArg(v_depth_boxed_472_, v_keys_468_, v_vals_469_, v_i_470_, v_entries_471_);
lean_dec_ref(v_vals_469_);
lean_dec_ref(v_keys_468_);
return v_res_473_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_generateEqLemmas_spec__4_spec__5_spec__9___redArg___boxed(lean_object* v_x_474_, lean_object* v_x_475_, lean_object* v_x_476_, lean_object* v_x_477_, lean_object* v_x_478_){
_start:
{
size_t v_x_7511__boxed_479_; size_t v_x_7512__boxed_480_; lean_object* v_res_481_; 
v_x_7511__boxed_479_ = lean_unbox_usize(v_x_475_);
lean_dec(v_x_475_);
v_x_7512__boxed_480_ = lean_unbox_usize(v_x_476_);
lean_dec(v_x_476_);
v_res_481_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_generateEqLemmas_spec__4_spec__5_spec__9___redArg(v_x_474_, v_x_7511__boxed_479_, v_x_7512__boxed_480_, v_x_477_, v_x_478_);
return v_res_481_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_generateEqLemmas_spec__4_spec__5___redArg(lean_object* v_x_482_, lean_object* v_x_483_, lean_object* v_x_484_){
_start:
{
uint64_t v___x_485_; size_t v___x_486_; size_t v___x_487_; lean_object* v___x_488_; 
v___x_485_ = l_Lean_instHashableMVarId_hash(v_x_483_);
v___x_486_ = lean_uint64_to_usize(v___x_485_);
v___x_487_ = ((size_t)1ULL);
v___x_488_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_generateEqLemmas_spec__4_spec__5_spec__9___redArg(v_x_482_, v___x_486_, v___x_487_, v_x_483_, v_x_484_);
return v___x_488_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_assign___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_generateEqLemmas_spec__4___redArg(lean_object* v_mvarId_489_, lean_object* v_val_490_, lean_object* v___y_491_){
_start:
{
lean_object* v___x_493_; lean_object* v_mctx_494_; lean_object* v_cache_495_; lean_object* v_zetaDeltaFVarIds_496_; lean_object* v_postponed_497_; lean_object* v_diag_498_; lean_object* v___x_500_; uint8_t v_isShared_501_; uint8_t v_isSharedCheck_527_; 
v___x_493_ = lean_st_ref_take(v___y_491_);
v_mctx_494_ = lean_ctor_get(v___x_493_, 0);
v_cache_495_ = lean_ctor_get(v___x_493_, 1);
v_zetaDeltaFVarIds_496_ = lean_ctor_get(v___x_493_, 2);
v_postponed_497_ = lean_ctor_get(v___x_493_, 3);
v_diag_498_ = lean_ctor_get(v___x_493_, 4);
v_isSharedCheck_527_ = !lean_is_exclusive(v___x_493_);
if (v_isSharedCheck_527_ == 0)
{
v___x_500_ = v___x_493_;
v_isShared_501_ = v_isSharedCheck_527_;
goto v_resetjp_499_;
}
else
{
lean_inc(v_diag_498_);
lean_inc(v_postponed_497_);
lean_inc(v_zetaDeltaFVarIds_496_);
lean_inc(v_cache_495_);
lean_inc(v_mctx_494_);
lean_dec(v___x_493_);
v___x_500_ = lean_box(0);
v_isShared_501_ = v_isSharedCheck_527_;
goto v_resetjp_499_;
}
v_resetjp_499_:
{
lean_object* v_depth_502_; lean_object* v_levelAssignDepth_503_; lean_object* v_lmvarCounter_504_; lean_object* v_mvarCounter_505_; lean_object* v_lDecls_506_; lean_object* v_decls_507_; lean_object* v_userNames_508_; lean_object* v_lAssignment_509_; lean_object* v_eAssignment_510_; lean_object* v_dAssignment_511_; lean_object* v_instanceTypedMVars_512_; lean_object* v___x_514_; uint8_t v_isShared_515_; uint8_t v_isSharedCheck_526_; 
v_depth_502_ = lean_ctor_get(v_mctx_494_, 0);
v_levelAssignDepth_503_ = lean_ctor_get(v_mctx_494_, 1);
v_lmvarCounter_504_ = lean_ctor_get(v_mctx_494_, 2);
v_mvarCounter_505_ = lean_ctor_get(v_mctx_494_, 3);
v_lDecls_506_ = lean_ctor_get(v_mctx_494_, 4);
v_decls_507_ = lean_ctor_get(v_mctx_494_, 5);
v_userNames_508_ = lean_ctor_get(v_mctx_494_, 6);
v_lAssignment_509_ = lean_ctor_get(v_mctx_494_, 7);
v_eAssignment_510_ = lean_ctor_get(v_mctx_494_, 8);
v_dAssignment_511_ = lean_ctor_get(v_mctx_494_, 9);
v_instanceTypedMVars_512_ = lean_ctor_get(v_mctx_494_, 10);
v_isSharedCheck_526_ = !lean_is_exclusive(v_mctx_494_);
if (v_isSharedCheck_526_ == 0)
{
v___x_514_ = v_mctx_494_;
v_isShared_515_ = v_isSharedCheck_526_;
goto v_resetjp_513_;
}
else
{
lean_inc(v_instanceTypedMVars_512_);
lean_inc(v_dAssignment_511_);
lean_inc(v_eAssignment_510_);
lean_inc(v_lAssignment_509_);
lean_inc(v_userNames_508_);
lean_inc(v_decls_507_);
lean_inc(v_lDecls_506_);
lean_inc(v_mvarCounter_505_);
lean_inc(v_lmvarCounter_504_);
lean_inc(v_levelAssignDepth_503_);
lean_inc(v_depth_502_);
lean_dec(v_mctx_494_);
v___x_514_ = lean_box(0);
v_isShared_515_ = v_isSharedCheck_526_;
goto v_resetjp_513_;
}
v_resetjp_513_:
{
lean_object* v___x_516_; lean_object* v___x_517_; lean_object* v___x_519_; 
v___x_516_ = lean_box(0);
v___x_517_ = l_Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_generateEqLemmas_spec__4_spec__5___redArg(v_eAssignment_510_, v_mvarId_489_, v_val_490_);
if (v_isShared_515_ == 0)
{
lean_ctor_set(v___x_514_, 8, v___x_517_);
v___x_519_ = v___x_514_;
goto v_reusejp_518_;
}
else
{
lean_object* v_reuseFailAlloc_525_; 
v_reuseFailAlloc_525_ = lean_alloc_ctor(0, 11, 0);
lean_ctor_set(v_reuseFailAlloc_525_, 0, v_depth_502_);
lean_ctor_set(v_reuseFailAlloc_525_, 1, v_levelAssignDepth_503_);
lean_ctor_set(v_reuseFailAlloc_525_, 2, v_lmvarCounter_504_);
lean_ctor_set(v_reuseFailAlloc_525_, 3, v_mvarCounter_505_);
lean_ctor_set(v_reuseFailAlloc_525_, 4, v_lDecls_506_);
lean_ctor_set(v_reuseFailAlloc_525_, 5, v_decls_507_);
lean_ctor_set(v_reuseFailAlloc_525_, 6, v_userNames_508_);
lean_ctor_set(v_reuseFailAlloc_525_, 7, v_lAssignment_509_);
lean_ctor_set(v_reuseFailAlloc_525_, 8, v___x_517_);
lean_ctor_set(v_reuseFailAlloc_525_, 9, v_dAssignment_511_);
lean_ctor_set(v_reuseFailAlloc_525_, 10, v_instanceTypedMVars_512_);
v___x_519_ = v_reuseFailAlloc_525_;
goto v_reusejp_518_;
}
v_reusejp_518_:
{
lean_object* v___x_521_; 
if (v_isShared_501_ == 0)
{
lean_ctor_set(v___x_500_, 0, v___x_519_);
v___x_521_ = v___x_500_;
goto v_reusejp_520_;
}
else
{
lean_object* v_reuseFailAlloc_524_; 
v_reuseFailAlloc_524_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_524_, 0, v___x_519_);
lean_ctor_set(v_reuseFailAlloc_524_, 1, v_cache_495_);
lean_ctor_set(v_reuseFailAlloc_524_, 2, v_zetaDeltaFVarIds_496_);
lean_ctor_set(v_reuseFailAlloc_524_, 3, v_postponed_497_);
lean_ctor_set(v_reuseFailAlloc_524_, 4, v_diag_498_);
v___x_521_ = v_reuseFailAlloc_524_;
goto v_reusejp_520_;
}
v_reusejp_520_:
{
lean_object* v___x_522_; uint8_t v_tag_523_; 
v___x_522_ = lean_st_ref_put(v___y_491_, v___x_521_);
v_tag_523_ = 0;
struct lean_results_1 _res = {v___x_516_, v_tag_523_};
return _res;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_assign___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_generateEqLemmas_spec__4___redArg___boxed(lean_object* v_mvarId_528_, lean_object* v_val_529_, lean_object* v___y_530_, lean_object* v___y_531_){
_start:
{
lean_object* v_res_532_; 
{
struct lean_results_1 _res = l_Lean_MVarId_assign___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_generateEqLemmas_spec__4___redArg(v_mvarId_528_, v_val_529_, v___y_530_);
v_res_532_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_532_, 0, _res.v0);
}
lean_dec(v___y_530_);
return v_res_532_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_addMessageContextFull___at___00Lean_throwError___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_generateEqLemmas_spec__1_spec__1(lean_object* v_msgData_533_, lean_object* v___y_534_, lean_object* v___y_535_, lean_object* v___y_536_, lean_object* v___y_537_){
_start:
{
lean_object* v___x_539_; lean_object* v_env_540_; uint8_t v___x_541_; lean_object* v_env_542_; lean_object* v___x_543_; lean_object* v_toCold_544_; lean_object* v_mctx_545_; lean_object* v_lctx_546_; lean_object* v_options_547_; lean_object* v___x_548_; lean_object* v___x_549_; uint8_t v_tag_550_; 
v___x_539_ = lean_st_ref_get(v___y_537_);
v_env_540_ = lean_ctor_get(v___x_539_, 0);
lean_inc_ref(v_env_540_);
lean_dec(v___x_539_);
v___x_541_ = 0;
v_env_542_ = l_Lean_Environment_setRecordingDeps(v_env_540_, v___x_541_);
v___x_543_ = lean_st_ref_get(v___y_535_);
v_toCold_544_ = lean_ctor_get(v___y_536_, 0);
v_mctx_545_ = lean_ctor_get(v___x_543_, 0);
lean_inc_ref(v_mctx_545_);
lean_dec(v___x_543_);
v_lctx_546_ = lean_ctor_get(v___y_534_, 2);
v_options_547_ = lean_ctor_get(v_toCold_544_, 2);
lean_inc_ref(v_options_547_);
lean_inc_ref(v_lctx_546_);
v___x_548_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_548_, 0, v_env_542_);
lean_ctor_set(v___x_548_, 1, v_mctx_545_);
lean_ctor_set(v___x_548_, 2, v_lctx_546_);
lean_ctor_set(v___x_548_, 3, v_options_547_);
v___x_549_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_549_, 0, v___x_548_);
lean_ctor_set(v___x_549_, 1, v_msgData_533_);
v_tag_550_ = 0;
struct lean_results_1 _res = {v___x_549_, v_tag_550_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_throwError___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_generateEqLemmas_spec__1_spec__1___boxed(lean_object* v_msgData_551_, lean_object* v___y_552_, lean_object* v___y_553_, lean_object* v___y_554_, lean_object* v___y_555_, lean_object* v___y_556_){
_start:
{
lean_object* v_res_557_; 
{
struct lean_results_1 _res = l_Lean_addMessageContextFull___at___00Lean_throwError___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_generateEqLemmas_spec__1_spec__1(v_msgData_551_, v___y_552_, v___y_553_, v___y_554_, v___y_555_);
v_res_557_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_557_, 0, _res.v0);
}
lean_dec(v___y_555_);
lean_dec_ref(v___y_554_);
lean_dec(v___y_553_);
lean_dec_ref(v___y_552_);
return v_res_557_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_generateEqLemmas_spec__1___redArg(lean_object* v_msg_558_, lean_object* v___y_559_, lean_object* v___y_560_, lean_object* v___y_561_, lean_object* v___y_562_){
_start:
{
lean_object* v_ref_564_; lean_object* v___y_565_; uint8_t v___y_566_; lean_object* v___x_567_; uint8_t v_tag_568_; 
v_ref_564_ = lean_ctor_get(v___y_561_, 2);
{
struct lean_results_1 _res = l_Lean_addMessageContextFull___at___00Lean_throwError___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_generateEqLemmas_spec__1_spec__1(v_msg_558_, v___y_559_, v___y_560_, v___y_561_, v___y_562_);
v___y_565_ = _res.v0;
v___y_566_ = _res.v1;
}
lean_inc(v_ref_564_);
v___x_567_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_567_, 0, v_ref_564_);
lean_ctor_set(v___x_567_, 1, v___y_565_);
v_tag_568_ = 1;
struct lean_results_1 _res = {v___x_567_, v_tag_568_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_generateEqLemmas_spec__1___redArg___boxed(lean_object* v_msg_569_, lean_object* v___y_570_, lean_object* v___y_571_, lean_object* v___y_572_, lean_object* v___y_573_, lean_object* v___y_574_){
_start:
{
lean_object* v_res_575_; 
{
struct lean_results_1 _res = l_Lean_throwError___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_generateEqLemmas_spec__1___redArg(v_msg_569_, v___y_570_, v___y_571_, v___y_572_, v___y_573_);
v_res_575_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_575_, 0, _res.v0);
}
lean_dec(v___y_573_);
lean_dec_ref(v___y_572_);
lean_dec(v___y_571_);
lean_dec_ref(v___y_570_);
return v_res_575_;
}
}
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_generateEqLemmas_spec__3___redArg(lean_object* v_a_576_, lean_object* v_b_577_, lean_object* v___y_578_, lean_object* v___y_579_, lean_object* v___y_580_, lean_object* v___y_581_){
_start:
{
lean_object* v_array_583_; lean_object* v_start_584_; lean_object* v_stop_585_; lean_object* v___x_587_; uint8_t v_isShared_588_; uint8_t v_isSharedCheck_601_; 
v_array_583_ = lean_ctor_get(v_a_576_, 0);
v_start_584_ = lean_ctor_get(v_a_576_, 1);
v_stop_585_ = lean_ctor_get(v_a_576_, 2);
v_isSharedCheck_601_ = !lean_is_exclusive(v_a_576_);
if (v_isSharedCheck_601_ == 0)
{
v___x_587_ = v_a_576_;
v_isShared_588_ = v_isSharedCheck_601_;
goto v_resetjp_586_;
}
else
{
lean_inc(v_stop_585_);
lean_inc(v_start_584_);
lean_inc(v_array_583_);
lean_dec(v_a_576_);
v___x_587_ = lean_box(0);
v_isShared_588_ = v_isSharedCheck_601_;
goto v_resetjp_586_;
}
v_resetjp_586_:
{
uint8_t v___x_589_; 
v___x_589_ = lean_nat_dec_lt(v_start_584_, v_stop_585_);
if (v___x_589_ == 0)
{
uint8_t v_tag_590_; 
lean_del_object(v___x_587_);
lean_dec(v_stop_585_);
lean_dec(v_start_584_);
lean_dec_ref(v_array_583_);
v_tag_590_ = 0;
struct lean_results_1 _res = {v_b_577_, v_tag_590_};
return _res;
}
else
{
lean_object* v___x_591_; lean_object* v___x_592_; lean_object* v___x_594_; 
v___x_591_ = lean_unsigned_to_nat(1u);
v___x_592_ = lean_nat_add(v_start_584_, v___x_591_);
lean_inc_ref(v_array_583_);
if (v_isShared_588_ == 0)
{
lean_ctor_set(v___x_587_, 1, v___x_592_);
v___x_594_ = v___x_587_;
goto v_reusejp_593_;
}
else
{
lean_object* v_reuseFailAlloc_600_; 
v_reuseFailAlloc_600_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_600_, 0, v_array_583_);
lean_ctor_set(v_reuseFailAlloc_600_, 1, v___x_592_);
lean_ctor_set(v_reuseFailAlloc_600_, 2, v_stop_585_);
v___x_594_ = v_reuseFailAlloc_600_;
goto v_reusejp_593_;
}
v_reusejp_593_:
{
lean_object* v___x_595_; lean_object* v___y_596_; uint8_t v___y_597_; 
v___x_595_ = lean_array_fget(v_array_583_, v_start_584_);
lean_dec(v_start_584_);
lean_dec_ref(v_array_583_);
{
struct lean_results_1 _res = l_Lean_Meta_mkCongrFun(v_b_577_, v___x_595_, v___y_578_, v___y_579_, v___y_580_, v___y_581_);
v___y_596_ = _res.v0;
v___y_597_ = _res.v1;
}
if (v___y_597_ == 0)
{
v_a_576_ = v___x_594_;
v_b_577_ = v___y_596_;
goto _start;
}
else
{
lean_dec_ref(v___x_594_);
struct lean_results_1 _res = {v___y_596_, v___y_597_};
return _res;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_generateEqLemmas_spec__3___redArg___boxed(lean_object* v_a_602_, lean_object* v_b_603_, lean_object* v___y_604_, lean_object* v___y_605_, lean_object* v___y_606_, lean_object* v___y_607_, lean_object* v___y_608_){
_start:
{
lean_object* v_res_609_; 
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_generateEqLemmas_spec__3___redArg(v_a_602_, v_b_603_, v___y_604_, v___y_605_, v___y_606_, v___y_607_);
v_res_609_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_609_, 0, _res.v0);
}
lean_dec(v___y_607_);
lean_dec_ref(v___y_606_);
lean_dec(v___y_605_);
lean_dec_ref(v___y_604_);
return v_res_609_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_generateEqLemmas_spec__2(lean_object* v_levels_610_, lean_object* v___x_611_, size_t v_sz_612_, size_t v_i_613_, lean_object* v_bs_614_){
_start:
{
uint8_t v___x_615_; 
v___x_615_ = lean_usize_dec_lt(v_i_613_, v_sz_612_);
if (v___x_615_ == 0)
{
lean_dec(v_levels_610_);
return v_bs_614_;
}
else
{
lean_object* v_v_616_; lean_object* v_toConstantVal_617_; lean_object* v_name_618_; lean_object* v___x_619_; lean_object* v_bs_x27_620_; lean_object* v___x_621_; lean_object* v___x_622_; lean_object* v___x_623_; size_t v___x_624_; size_t v___x_625_; lean_object* v___x_626_; 
v_v_616_ = lean_array_uget_borrowed(v_bs_614_, v_i_613_);
v_toConstantVal_617_ = lean_ctor_get(v_v_616_, 0);
v_name_618_ = lean_ctor_get(v_toConstantVal_617_, 0);
lean_inc(v_name_618_);
v___x_619_ = lean_unsigned_to_nat(0u);
v_bs_x27_620_ = lean_array_uset(v_bs_614_, v_i_613_, v___x_619_);
v___x_621_ = l_Lean_Elab_Command_removeFunctorPostfix(v_name_618_);
lean_inc(v_levels_610_);
v___x_622_ = l_Lean_mkConst(v___x_621_, v_levels_610_);
v___x_623_ = l_Lean_mkAppN(v___x_622_, v___x_611_);
v___x_624_ = ((size_t)1ULL);
v___x_625_ = lean_usize_add(v_i_613_, v___x_624_);
v___x_626_ = lean_array_uset(v_bs_x27_620_, v_i_613_, v___x_623_);
v_i_613_ = v___x_625_;
v_bs_614_ = v___x_626_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_generateEqLemmas_spec__2___boxed(lean_object* v_levels_628_, lean_object* v___x_629_, lean_object* v_sz_630_, lean_object* v_i_631_, lean_object* v_bs_632_){
_start:
{
size_t v_sz_boxed_633_; size_t v_i_boxed_634_; lean_object* v_res_635_; 
v_sz_boxed_633_ = lean_unbox_usize(v_sz_630_);
lean_dec(v_sz_630_);
v_i_boxed_634_ = lean_unbox_usize(v_i_631_);
lean_dec(v_i_631_);
v_res_635_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_generateEqLemmas_spec__2(v_levels_628_, v___x_629_, v_sz_boxed_633_, v_i_boxed_634_, v_bs_632_);
lean_dec_ref(v___x_629_);
return v_res_635_;
}
}
static lean_object* _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_generateEqLemmas_spec__9___lam__0___closed__1(void){
_start:
{
lean_object* v___x_637_; lean_object* v___x_638_; 
v___x_637_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_generateEqLemmas_spec__9___lam__0___closed__0));
v___x_638_ = l_Lean_stringToMessageData(v___x_637_);
return v___x_638_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_generateEqLemmas_spec__9___lam__0(lean_object* v_infos_642_, lean_object* v_numParams_643_, lean_object* v___x_644_, lean_object* v_name_645_, lean_object* v_levels_646_, lean_object* v_args_647_, lean_object* v_x_648_, lean_object* v___y_649_, lean_object* v___y_650_, lean_object* v___y_651_, lean_object* v___y_652_){
_start:
{
lean_object* v___y_655_; lean_object* v___y_656_; lean_object* v___y_657_; lean_object* v___y_658_; lean_object* v___x_662_; lean_object* v___x_663_; lean_object* v___x_664_; lean_object* v___x_665_; lean_object* v___x_666_; lean_object* v___x_667_; lean_object* v___x_668_; lean_object* v___x_669_; lean_object* v___x_670_; lean_object* v___x_671_; lean_object* v___x_672_; size_t v_sz_673_; size_t v___x_674_; lean_object* v___x_675_; lean_object* v___x_676_; lean_object* v___x_677_; lean_object* v___x_678_; lean_object* v___x_679_; lean_object* v___y_680_; uint8_t v___y_681_; 
v___x_662_ = lean_array_get_size(v_infos_642_);
v___x_663_ = lean_nat_sub(v_numParams_643_, v___x_662_);
lean_inc(v___x_644_);
lean_inc_ref(v_args_647_);
v___x_664_ = l_Array_toSubarray___redArg(v_args_647_, v___x_644_, v___x_663_);
v___x_665_ = lean_array_get_size(v_args_647_);
v___x_666_ = l_Array_toSubarray___redArg(v_args_647_, v_numParams_643_, v___x_665_);
lean_inc_n(v_name_645_, 2);
v___x_667_ = l_Lean_Elab_Command_removeFunctorPostfix(v_name_645_);
lean_inc_n(v_levels_646_, 3);
lean_inc(v___x_667_);
v___x_668_ = l_Lean_mkConst(v___x_667_, v_levels_646_);
v___x_669_ = l_Subarray_copy___redArg(v___x_664_);
v___x_670_ = l_Lean_mkAppN(v___x_668_, v___x_669_);
lean_inc_ref(v___x_666_);
v___x_671_ = l_Subarray_copy___redArg(v___x_666_);
v___x_672_ = l_Lean_mkAppN(v___x_670_, v___x_671_);
v_sz_673_ = lean_array_size(v_infos_642_);
v___x_674_ = ((size_t)0ULL);
v___x_675_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_generateEqLemmas_spec__2(v_levels_646_, v___x_669_, v_sz_673_, v___x_674_, v_infos_642_);
v___x_676_ = l_Lean_mkConst(v_name_645_, v_levels_646_);
lean_inc_ref(v___x_669_);
v___x_677_ = l_Array_append___redArg(v___x_669_, v___x_675_);
lean_dec_ref(v___x_675_);
v___x_678_ = l_Array_append___redArg(v___x_677_, v___x_671_);
v___x_679_ = l_Lean_mkAppN(v___x_676_, v___x_678_);
lean_dec_ref(v___x_678_);
{
struct lean_results_1 _res = l_Lean_Meta_mkEq(v___x_672_, v___x_679_, v___y_649_, v___y_650_, v___y_651_, v___y_652_);
v___y_680_ = _res.v0;
v___y_681_ = _res.v1;
}
if (v___y_681_ == 0)
{
lean_object* v___x_682_; uint8_t v___x_683_; lean_object* v___x_684_; lean_object* v___y_685_; uint8_t v___y_686_; 
v___x_682_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_682_, 0, v___y_680_);
v___x_683_ = 0;
v___x_684_ = lean_box(0);
{
struct lean_results_1 _res = l_Lean_Meta_mkFreshExprMVar(v___x_682_, v___x_683_, v___x_684_, v___y_649_, v___y_650_, v___y_651_, v___y_652_);
v___y_685_ = _res.v0;
v___y_686_ = _res.v1;
}
if (v___y_686_ == 0)
{
lean_object* v___x_687_; lean_object* v___y_688_; uint8_t v___y_689_; 
v___x_687_ = l_Lean_Expr_mvarId_x21(v___y_685_);
{
struct lean_results_1 _res = l_Lean_Meta_getEqnsFor_x3f(v___x_667_, v___y_649_, v___y_650_, v___y_651_, v___y_652_);
v___y_688_ = _res.v0;
v___y_689_ = _res.v1;
}
if (v___y_689_ == 0)
{
if (lean_obj_tag(v___y_688_) == 1)
{
lean_object* v_val_690_; lean_object* v___x_691_; lean_object* v___x_692_; uint8_t v___x_693_; 
v_val_690_ = lean_ctor_get(v___y_688_, 0);
lean_inc(v_val_690_);
lean_dec_ref_known(v___y_688_, 1);
v___x_691_ = lean_array_get_size(v_val_690_);
v___x_692_ = lean_unsigned_to_nat(1u);
v___x_693_ = lean_nat_dec_eq(v___x_691_, v___x_692_);
if (v___x_693_ == 0)
{
lean_dec(v_val_690_);
lean_dec(v___x_687_);
lean_dec(v___y_685_);
lean_dec_ref(v___x_671_);
lean_dec_ref(v___x_669_);
lean_dec_ref(v___x_666_);
lean_dec(v_levels_646_);
lean_dec(v_name_645_);
lean_dec(v___x_644_);
v___y_655_ = v___y_649_;
v___y_656_ = v___y_650_;
v___y_657_ = v___y_651_;
v___y_658_ = v___y_652_;
goto v___jp_654_;
}
else
{
lean_object* v___x_694_; lean_object* v___x_695_; lean_object* v___x_696_; lean_object* v___x_697_; lean_object* v___x_698_; lean_object* v___x_699_; lean_object* v___y_700_; uint8_t v___y_701_; 
v___x_694_ = lean_array_fget(v_val_690_, v___x_644_);
lean_dec(v___x_644_);
lean_dec(v_val_690_);
v___x_695_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_generateEqLemmas_spec__9___lam__0___closed__3));
v___x_696_ = l_Lean_Name_append(v_name_645_, v___x_695_);
lean_inc(v_levels_646_);
v___x_697_ = l_Lean_mkConst(v___x_696_, v_levels_646_);
v___x_698_ = l_Lean_mkConst(v___x_694_, v_levels_646_);
v___x_699_ = l_Lean_mkAppN(v___x_698_, v___x_669_);
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_generateEqLemmas_spec__3___redArg(v___x_666_, v___x_699_, v___y_649_, v___y_650_, v___y_651_, v___y_652_);
v___y_700_ = _res.v0;
v___y_701_ = _res.v1;
}
if (v___y_701_ == 0)
{
uint8_t v___x_702_; lean_object* v___y_703_; uint8_t v___y_704_; 
v___x_702_ = 0;
{
struct lean_results_1 _res = l___private_Lean_Elab_Coinductive_0__Lean_Elab_Command_rewriteGoalUsingEq(v___x_687_, v___x_697_, v___x_702_, v___y_649_, v___y_650_, v___y_651_, v___y_652_);
v___y_703_ = _res.v0;
v___y_704_ = _res.v1;
}
if (v___y_704_ == 0)
{
lean_object* v___y_705_; uint8_t v___y_706_; 
{
struct lean_results_1 _res = l_Lean_MVarId_assign___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_generateEqLemmas_spec__4___redArg(v___y_703_, v___y_700_, v___y_650_);
v___y_705_ = _res.v0;
v___y_706_ = _res.v1;
}
if (v___y_706_ == 0)
{
lean_object* v___y_707_; uint8_t v___y_708_; 
lean_dec(v___y_705_);
{
struct lean_results_1 _res = l_Lean_instantiateMVars___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_generateEqLemmas_spec__5___redArg(v___y_685_, v___y_650_);
v___y_707_ = _res.v0;
v___y_708_ = _res.v1;
}
if (v___y_708_ == 0)
{
lean_object* v___x_709_; uint8_t v___x_710_; lean_object* v___y_711_; uint8_t v___y_712_; 
v___x_709_ = l_Array_append___redArg(v___x_669_, v___x_671_);
lean_dec_ref(v___x_671_);
v___x_710_ = 1;
{
struct lean_results_1 _res = l_Lean_Meta_mkLambdaFVars(v___x_709_, v___y_707_, v___x_702_, v___x_693_, v___x_702_, v___x_693_, v___x_710_, v___y_649_, v___y_650_, v___y_651_, v___y_652_);
v___y_711_ = _res.v0;
v___y_712_ = _res.v1;
}
lean_dec_ref(v___x_709_);
struct lean_results_1 _res = {v___y_711_, v___y_712_};
return _res;
}
else
{
lean_dec_ref(v___x_671_);
lean_dec_ref(v___x_669_);
struct lean_results_1 _res = {v___y_707_, v___y_708_};
return _res;
}
}
else
{
uint8_t v_tag_713_; 
lean_dec(v___y_685_);
lean_dec_ref(v___x_671_);
lean_dec_ref(v___x_669_);
v_tag_713_ = 1;
struct lean_results_1 _res = {v___y_705_, v_tag_713_};
return _res;
}
}
else
{
uint8_t v_tag_714_; 
lean_dec(v___y_700_);
lean_dec(v___y_685_);
lean_dec_ref(v___x_671_);
lean_dec_ref(v___x_669_);
v_tag_714_ = 1;
struct lean_results_1 _res = {v___y_703_, v_tag_714_};
return _res;
}
}
else
{
lean_dec_ref(v___x_697_);
lean_dec(v___x_687_);
lean_dec(v___y_685_);
lean_dec_ref(v___x_671_);
lean_dec_ref(v___x_669_);
struct lean_results_1 _res = {v___y_700_, v___y_701_};
return _res;
}
}
}
else
{
lean_dec(v___y_688_);
lean_dec(v___x_687_);
lean_dec(v___y_685_);
lean_dec_ref(v___x_671_);
lean_dec_ref(v___x_669_);
lean_dec_ref(v___x_666_);
lean_dec(v_levels_646_);
lean_dec(v_name_645_);
lean_dec(v___x_644_);
v___y_655_ = v___y_649_;
v___y_656_ = v___y_650_;
v___y_657_ = v___y_651_;
v___y_658_ = v___y_652_;
goto v___jp_654_;
}
}
else
{
uint8_t v_tag_715_; 
lean_dec(v___x_687_);
lean_dec(v___y_685_);
lean_dec_ref(v___x_671_);
lean_dec_ref(v___x_669_);
lean_dec_ref(v___x_666_);
lean_dec(v_levels_646_);
lean_dec(v_name_645_);
lean_dec(v___x_644_);
v_tag_715_ = 1;
struct lean_results_1 _res = {v___y_688_, v_tag_715_};
return _res;
}
}
else
{
lean_dec_ref(v___x_671_);
lean_dec_ref(v___x_669_);
lean_dec(v___x_667_);
lean_dec_ref(v___x_666_);
lean_dec(v_levels_646_);
lean_dec(v_name_645_);
lean_dec(v___x_644_);
struct lean_results_1 _res = {v___y_685_, v___y_686_};
return _res;
}
}
else
{
lean_dec_ref(v___x_671_);
lean_dec_ref(v___x_669_);
lean_dec(v___x_667_);
lean_dec_ref(v___x_666_);
lean_dec(v_levels_646_);
lean_dec(v_name_645_);
lean_dec(v___x_644_);
struct lean_results_1 _res = {v___y_680_, v___y_681_};
return _res;
}
v___jp_654_:
{
lean_object* v___x_659_; 
v___x_659_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_generateEqLemmas_spec__9___lam__0___closed__1, &l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_generateEqLemmas_spec__9___lam__0___closed__1_once, _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_generateEqLemmas_spec__9___lam__0___closed__1);
return l_Lean_throwError___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_generateEqLemmas_spec__1___redArg(v___x_659_, v___y_655_, v___y_656_, v___y_657_, v___y_658_);
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_generateEqLemmas_spec__9___lam__0___boxed(lean_object* v_infos_716_, lean_object* v_numParams_717_, lean_object* v___x_718_, lean_object* v_name_719_, lean_object* v_levels_720_, lean_object* v_args_721_, lean_object* v_x_722_, lean_object* v___y_723_, lean_object* v___y_724_, lean_object* v___y_725_, lean_object* v___y_726_, lean_object* v___y_727_){
_start:
{
lean_object* v_res_728_; 
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_generateEqLemmas_spec__9___lam__0(v_infos_716_, v_numParams_717_, v___x_718_, v_name_719_, v_levels_720_, v_args_721_, v_x_722_, v___y_723_, v___y_724_, v___y_725_, v___y_726_);
v_res_728_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_728_, 0, _res.v0);
}
lean_dec(v___y_726_);
lean_dec_ref(v___y_725_);
lean_dec(v___y_724_);
lean_dec_ref(v___y_723_);
lean_dec_ref(v_x_722_);
return v_res_728_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_addTrace___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_generateEqLemmas_spec__8(lean_object* v_cls_732_, lean_object* v_msg_733_, lean_object* v___y_734_, lean_object* v___y_735_, lean_object* v___y_736_, lean_object* v___y_737_){
_start:
{
lean_object* v_ref_739_; lean_object* v___y_740_; uint8_t v___y_741_; lean_object* v___x_742_; lean_object* v_traceState_743_; lean_object* v_env_744_; lean_object* v_nextMacroScope_745_; lean_object* v_ngen_746_; lean_object* v_auxDeclNGen_747_; lean_object* v_cache_748_; lean_object* v_recordedDeps_749_; lean_object* v_messages_750_; lean_object* v_infoState_751_; lean_object* v_snapshotTasks_752_; lean_object* v___x_754_; uint8_t v_isShared_755_; uint8_t v_isSharedCheck_780_; 
v_ref_739_ = lean_ctor_get(v___y_736_, 2);
{
struct lean_results_1 _res = l_Lean_addMessageContextFull___at___00Lean_throwError___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_generateEqLemmas_spec__1_spec__1(v_msg_733_, v___y_734_, v___y_735_, v___y_736_, v___y_737_);
v___y_740_ = _res.v0;
v___y_741_ = _res.v1;
}
v___x_742_ = lean_st_ref_take(v___y_737_);
v_traceState_743_ = lean_ctor_get(v___x_742_, 4);
v_env_744_ = lean_ctor_get(v___x_742_, 0);
v_nextMacroScope_745_ = lean_ctor_get(v___x_742_, 1);
v_ngen_746_ = lean_ctor_get(v___x_742_, 2);
v_auxDeclNGen_747_ = lean_ctor_get(v___x_742_, 3);
v_cache_748_ = lean_ctor_get(v___x_742_, 5);
v_recordedDeps_749_ = lean_ctor_get(v___x_742_, 6);
v_messages_750_ = lean_ctor_get(v___x_742_, 7);
v_infoState_751_ = lean_ctor_get(v___x_742_, 8);
v_snapshotTasks_752_ = lean_ctor_get(v___x_742_, 9);
v_isSharedCheck_780_ = !lean_is_exclusive(v___x_742_);
if (v_isSharedCheck_780_ == 0)
{
v___x_754_ = v___x_742_;
v_isShared_755_ = v_isSharedCheck_780_;
goto v_resetjp_753_;
}
else
{
lean_inc(v_snapshotTasks_752_);
lean_inc(v_infoState_751_);
lean_inc(v_messages_750_);
lean_inc(v_recordedDeps_749_);
lean_inc(v_cache_748_);
lean_inc(v_traceState_743_);
lean_inc(v_auxDeclNGen_747_);
lean_inc(v_ngen_746_);
lean_inc(v_nextMacroScope_745_);
lean_inc(v_env_744_);
lean_dec(v___x_742_);
v___x_754_ = lean_box(0);
v_isShared_755_ = v_isSharedCheck_780_;
goto v_resetjp_753_;
}
v_resetjp_753_:
{
uint64_t v_tid_756_; lean_object* v_traces_757_; lean_object* v___x_759_; uint8_t v_isShared_760_; uint8_t v_isSharedCheck_779_; 
v_tid_756_ = lean_ctor_get_uint64(v_traceState_743_, sizeof(void*)*1);
v_traces_757_ = lean_ctor_get(v_traceState_743_, 0);
v_isSharedCheck_779_ = !lean_is_exclusive(v_traceState_743_);
if (v_isSharedCheck_779_ == 0)
{
v___x_759_ = v_traceState_743_;
v_isShared_760_ = v_isSharedCheck_779_;
goto v_resetjp_758_;
}
else
{
lean_inc(v_traces_757_);
lean_dec(v_traceState_743_);
v___x_759_ = lean_box(0);
v_isShared_760_ = v_isSharedCheck_779_;
goto v_resetjp_758_;
}
v_resetjp_758_:
{
lean_object* v___x_761_; lean_object* v___x_762_; double v___x_763_; uint8_t v___x_764_; lean_object* v___x_765_; lean_object* v___x_766_; lean_object* v___x_767_; lean_object* v___x_768_; lean_object* v___x_769_; lean_object* v___x_770_; lean_object* v___x_772_; 
v___x_761_ = lean_box(0);
v___x_762_ = lean_box(0);
v___x_763_ = lean_float_of_bits(0ULL);
v___x_764_ = 0;
v___x_765_ = ((lean_object*)(l_Lean_addTrace___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_generateEqLemmas_spec__8___closed__0));
v___x_766_ = lean_alloc_ctor(0, 3, 17);
lean_ctor_set(v___x_766_, 0, v_cls_732_);
lean_ctor_set(v___x_766_, 1, v___x_762_);
lean_ctor_set(v___x_766_, 2, v___x_765_);
lean_ctor_set_float(v___x_766_, sizeof(void*)*3, v___x_763_);
lean_ctor_set_float(v___x_766_, sizeof(void*)*3 + 8, v___x_763_);
lean_ctor_set_uint8(v___x_766_, sizeof(void*)*3 + 16, v___x_764_);
v___x_767_ = ((lean_object*)(l_Lean_addTrace___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_generateEqLemmas_spec__8___closed__1));
v___x_768_ = lean_alloc_ctor(10, 3, 0);
lean_ctor_set(v___x_768_, 0, v___x_766_);
lean_ctor_set(v___x_768_, 1, v___y_740_);
lean_ctor_set(v___x_768_, 2, v___x_767_);
lean_inc(v_ref_739_);
v___x_769_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_769_, 0, v_ref_739_);
lean_ctor_set(v___x_769_, 1, v___x_768_);
v___x_770_ = l_Lean_PersistentArray_push___redArg(v_traces_757_, v___x_769_);
if (v_isShared_760_ == 0)
{
lean_ctor_set(v___x_759_, 0, v___x_770_);
v___x_772_ = v___x_759_;
goto v_reusejp_771_;
}
else
{
lean_object* v_reuseFailAlloc_778_; 
v_reuseFailAlloc_778_ = lean_alloc_ctor(0, 1, 8);
lean_ctor_set(v_reuseFailAlloc_778_, 0, v___x_770_);
lean_ctor_set_uint64(v_reuseFailAlloc_778_, sizeof(void*)*1, v_tid_756_);
v___x_772_ = v_reuseFailAlloc_778_;
goto v_reusejp_771_;
}
v_reusejp_771_:
{
lean_object* v___x_774_; 
if (v_isShared_755_ == 0)
{
lean_ctor_set(v___x_754_, 4, v___x_772_);
v___x_774_ = v___x_754_;
goto v_reusejp_773_;
}
else
{
lean_object* v_reuseFailAlloc_777_; 
v_reuseFailAlloc_777_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_777_, 0, v_env_744_);
lean_ctor_set(v_reuseFailAlloc_777_, 1, v_nextMacroScope_745_);
lean_ctor_set(v_reuseFailAlloc_777_, 2, v_ngen_746_);
lean_ctor_set(v_reuseFailAlloc_777_, 3, v_auxDeclNGen_747_);
lean_ctor_set(v_reuseFailAlloc_777_, 4, v___x_772_);
lean_ctor_set(v_reuseFailAlloc_777_, 5, v_cache_748_);
lean_ctor_set(v_reuseFailAlloc_777_, 6, v_recordedDeps_749_);
lean_ctor_set(v_reuseFailAlloc_777_, 7, v_messages_750_);
lean_ctor_set(v_reuseFailAlloc_777_, 8, v_infoState_751_);
lean_ctor_set(v_reuseFailAlloc_777_, 9, v_snapshotTasks_752_);
v___x_774_ = v_reuseFailAlloc_777_;
goto v_reusejp_773_;
}
v_reusejp_773_:
{
lean_object* v___x_775_; uint8_t v_tag_776_; 
v___x_775_ = lean_st_ref_put(v___y_737_, v___x_774_);
v_tag_776_ = 0;
struct lean_results_1 _res = {v___x_761_, v_tag_776_};
return _res;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_generateEqLemmas_spec__8___boxed(lean_object* v_cls_781_, lean_object* v_msg_782_, lean_object* v___y_783_, lean_object* v___y_784_, lean_object* v___y_785_, lean_object* v___y_786_, lean_object* v___y_787_){
_start:
{
lean_object* v_res_788_; 
{
struct lean_results_1 _res = l_Lean_addTrace___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_generateEqLemmas_spec__8(v_cls_781_, v_msg_782_, v___y_783_, v___y_784_, v___y_785_, v___y_786_);
v_res_788_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_788_, 0, _res.v0);
}
lean_dec(v___y_786_);
lean_dec_ref(v___y_785_);
lean_dec(v___y_784_);
lean_dec_ref(v___y_783_);
return v_res_788_;
}
}
static lean_object* _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_generateEqLemmas_spec__9___closed__4(void){
_start:
{
lean_object* v___x_795_; lean_object* v___x_796_; lean_object* v___x_797_; 
v___x_795_ = ((lean_object*)(l___private_Lean_Elab_Coinductive_0__Lean_Elab_Command_initFn___closed__2_00___x40_Lean_Elab_Coinductive_793488904____hygCtx___hyg_2_));
v___x_796_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_generateEqLemmas_spec__9___closed__3));
v___x_797_ = l_Lean_Name_append(v___x_796_, v___x_795_);
return v___x_797_;
}
}
static lean_object* _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_generateEqLemmas_spec__9___closed__6(void){
_start:
{
lean_object* v___x_799_; lean_object* v___x_800_; 
v___x_799_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_generateEqLemmas_spec__9___closed__5));
v___x_800_ = l_Lean_stringToMessageData(v___x_799_);
return v___x_800_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_generateEqLemmas_spec__9(lean_object* v_infos_801_, lean_object* v_levels_802_, lean_object* v_as_803_, size_t v_sz_804_, size_t v_i_805_, lean_object* v_b_806_, lean_object* v___y_807_, lean_object* v___y_808_, lean_object* v___y_809_, lean_object* v___y_810_){
_start:
{
uint8_t v___x_812_; 
v___x_812_ = lean_usize_dec_lt(v_i_805_, v_sz_804_);
if (v___x_812_ == 0)
{
uint8_t v_tag_813_; 
lean_dec(v_levels_802_);
lean_dec_ref(v_infos_801_);
v_tag_813_ = 0;
struct lean_results_1 _res = {v_b_806_, v_tag_813_};
return _res;
}
else
{
lean_object* v_a_814_; lean_object* v_toConstantVal_815_; lean_object* v_numParams_816_; lean_object* v_name_817_; lean_object* v_levelParams_818_; lean_object* v_type_819_; lean_object* v___x_820_; lean_object* v___x_821_; lean_object* v___f_822_; uint8_t v___x_823_; lean_object* v___y_824_; uint8_t v___y_825_; 
v_a_814_ = lean_array_uget_borrowed(v_as_803_, v_i_805_);
v_toConstantVal_815_ = lean_ctor_get(v_a_814_, 0);
v_numParams_816_ = lean_ctor_get(v_a_814_, 1);
v_name_817_ = lean_ctor_get(v_toConstantVal_815_, 0);
v_levelParams_818_ = lean_ctor_get(v_toConstantVal_815_, 1);
v_type_819_ = lean_ctor_get(v_toConstantVal_815_, 2);
v___x_820_ = lean_unsigned_to_nat(0u);
v___x_821_ = lean_box(0);
lean_inc(v_levels_802_);
lean_inc(v_name_817_);
lean_inc(v_numParams_816_);
lean_inc_ref(v_infos_801_);
v___f_822_ = lean_alloc_closure((void*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_generateEqLemmas_spec__9___lam__0___boxed), 12, 5);
lean_closure_set(v___f_822_, 0, v_infos_801_);
lean_closure_set(v___f_822_, 1, v_numParams_816_);
lean_closure_set(v___f_822_, 2, v___x_820_);
lean_closure_set(v___f_822_, 3, v_name_817_);
lean_closure_set(v___f_822_, 4, v_levels_802_);
v___x_823_ = 0;
lean_inc_ref(v_type_819_);
{
struct lean_results_1 _res = l_Lean_Meta_forallTelescopeReducing___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_generateEqLemmas_spec__6___redArg(v_type_819_, v___f_822_, v___x_823_, v___x_823_, v___y_807_, v___y_808_, v___y_809_, v___y_810_);
v___y_824_ = _res.v0;
v___y_825_ = _res.v1;
}
if (v___y_825_ == 0)
{
lean_object* v___y_827_; lean_object* v___y_828_; lean_object* v___y_829_; lean_object* v___y_830_; lean_object* v_toCold_855_; lean_object* v_options_856_; uint8_t v_hasTrace_857_; 
v_toCold_855_ = lean_ctor_get(v___y_809_, 0);
v_options_856_ = lean_ctor_get(v_toCold_855_, 2);
v_hasTrace_857_ = lean_ctor_get_uint8(v_options_856_, sizeof(void*)*1);
if (v_hasTrace_857_ == 0)
{
v___y_827_ = v___y_807_;
v___y_828_ = v___y_808_;
v___y_829_ = v___y_809_;
v___y_830_ = v___y_810_;
goto v___jp_826_;
}
else
{
lean_object* v_inheritedTraceOptions_858_; lean_object* v___x_859_; lean_object* v___x_860_; uint8_t v___x_861_; 
v_inheritedTraceOptions_858_ = lean_ctor_get(v_toCold_855_, 11);
v___x_859_ = ((lean_object*)(l___private_Lean_Elab_Coinductive_0__Lean_Elab_Command_initFn___closed__2_00___x40_Lean_Elab_Coinductive_793488904____hygCtx___hyg_2_));
v___x_860_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_generateEqLemmas_spec__9___closed__4, &l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_generateEqLemmas_spec__9___closed__4_once, _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_generateEqLemmas_spec__9___closed__4);
v___x_861_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_858_, v_options_856_, v___x_860_);
if (v___x_861_ == 0)
{
v___y_827_ = v___y_807_;
v___y_828_ = v___y_808_;
v___y_829_ = v___y_809_;
v___y_830_ = v___y_810_;
goto v___jp_826_;
}
else
{
lean_object* v___x_862_; lean_object* v___x_863_; lean_object* v___x_864_; lean_object* v___y_865_; uint8_t v___y_866_; 
v___x_862_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_generateEqLemmas_spec__9___closed__6, &l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_generateEqLemmas_spec__9___closed__6_once, _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_generateEqLemmas_spec__9___closed__6);
lean_inc(v___y_824_);
v___x_863_ = l_Lean_MessageData_ofExpr(v___y_824_);
v___x_864_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_864_, 0, v___x_862_);
lean_ctor_set(v___x_864_, 1, v___x_863_);
{
struct lean_results_1 _res = l_Lean_addTrace___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_generateEqLemmas_spec__8(v___x_859_, v___x_864_, v___y_807_, v___y_808_, v___y_809_, v___y_810_);
v___y_865_ = _res.v0;
v___y_866_ = _res.v1;
}
if (v___y_866_ == 0)
{
lean_dec(v___y_865_);
v___y_827_ = v___y_807_;
v___y_828_ = v___y_808_;
v___y_829_ = v___y_809_;
v___y_830_ = v___y_810_;
goto v___jp_826_;
}
else
{
lean_dec(v___y_824_);
lean_dec(v_levels_802_);
lean_dec_ref(v_infos_801_);
struct lean_results_1 _res = {v___y_865_, v___y_866_};
return _res;
}
}
}
v___jp_826_:
{
lean_object* v___x_831_; 
lean_inc(v___y_824_);
v___x_831_ = lean_infer_type(v___y_824_, v___y_827_, v___y_828_, v___y_829_, v___y_830_);
if (lean_ptr_tag(v___x_831_) == 0)
{
lean_object* v_a_832_; lean_object* v___x_834_; uint8_t v_isShared_835_; uint8_t v_isSharedCheck_852_; 
v_a_832_ = lean_ctor_get(v___x_831_, 0);
v_isSharedCheck_852_ = !lean_is_exclusive(v___x_831_);
if (v_isSharedCheck_852_ == 0)
{
v___x_834_ = v___x_831_;
v_isShared_835_ = v_isSharedCheck_852_;
goto v_resetjp_833_;
}
else
{
lean_inc(v_a_832_);
lean_dec(v___x_831_);
v___x_834_ = lean_box(0);
v_isShared_835_ = v_isSharedCheck_852_;
goto v_resetjp_833_;
}
v_resetjp_833_:
{
lean_object* v___x_836_; lean_object* v___x_837_; lean_object* v___x_838_; lean_object* v___x_839_; lean_object* v___y_840_; uint8_t v___y_841_; 
lean_inc(v_name_817_);
v___x_836_ = l_Lean_Elab_Command_removeFunctorPostfix(v_name_817_);
v___x_837_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_generateEqLemmas_spec__9___closed__1));
v___x_838_ = l_Lean_Name_append(v___x_836_, v___x_837_);
v___x_839_ = lean_box(0);
lean_inc(v_levelParams_818_);
{
struct lean_results_1 _res = l_Lean_mkDefinitionValInferringUnsafe___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_generateEqLemmas_spec__7___redArg(v___x_838_, v_levelParams_818_, v_a_832_, v___y_824_, v___x_839_, v___y_830_);
v___y_840_ = _res.v0;
v___y_841_ = _res.v1;
}
if (v___y_841_ == 0)
{
lean_object* v___x_843_; 
if (v_isShared_835_ == 0)
{
lean_ctor_set_tag(v___x_834_, 1);
lean_ctor_set(v___x_834_, 0, v___y_840_);
v___x_843_ = v___x_834_;
goto v_reusejp_842_;
}
else
{
lean_object* v_reuseFailAlloc_850_; 
v_reuseFailAlloc_850_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_850_, 0, v___y_840_);
v___x_843_ = v_reuseFailAlloc_850_;
goto v_reusejp_842_;
}
v_reusejp_842_:
{
lean_object* v___y_844_; uint8_t v___y_845_; 
{
struct lean_results_1 _res = l_Lean_addDecl(v___x_843_, v___x_823_, v___y_829_, v___y_830_);
v___y_844_ = _res.v0;
v___y_845_ = _res.v1;
}
if (v___y_845_ == 0)
{
size_t v___x_846_; size_t v___x_847_; 
lean_dec(v___y_844_);
v___x_846_ = ((size_t)1ULL);
v___x_847_ = lean_usize_add(v_i_805_, v___x_846_);
v_i_805_ = v___x_847_;
v_b_806_ = v___x_821_;
goto _start;
}
else
{
lean_dec(v_levels_802_);
lean_dec_ref(v_infos_801_);
struct lean_results_1 _res = {v___y_844_, v___y_845_};
return _res;
}
}
}
else
{
uint8_t v_tag_851_; 
lean_del_object(v___x_834_);
lean_dec(v_levels_802_);
lean_dec_ref(v_infos_801_);
v_tag_851_ = 1;
struct lean_results_1 _res = {v___y_840_, v_tag_851_};
return _res;
}
}
}
else
{
lean_object* v_a_853_; uint8_t v_tag_854_; 
lean_dec(v___y_824_);
lean_dec(v_levels_802_);
lean_dec_ref(v_infos_801_);
v_a_853_ = lean_ctor_get(v___x_831_, 0);
lean_inc(v_a_853_);
lean_dec_ref_known(v___x_831_, 1);
v_tag_854_ = 1;
struct lean_results_1 _res = {v_a_853_, v_tag_854_};
return _res;
}
}
}
else
{
uint8_t v_tag_867_; 
lean_dec(v_levels_802_);
lean_dec_ref(v_infos_801_);
v_tag_867_ = 1;
struct lean_results_1 _res = {v___y_824_, v_tag_867_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_generateEqLemmas_spec__9___boxed(lean_object* v_infos_868_, lean_object* v_levels_869_, lean_object* v_as_870_, lean_object* v_sz_871_, lean_object* v_i_872_, lean_object* v_b_873_, lean_object* v___y_874_, lean_object* v___y_875_, lean_object* v___y_876_, lean_object* v___y_877_, lean_object* v___y_878_){
_start:
{
size_t v_sz_boxed_879_; size_t v_i_boxed_880_; lean_object* v_res_881_; 
v_sz_boxed_879_ = lean_unbox_usize(v_sz_871_);
lean_dec(v_sz_871_);
v_i_boxed_880_ = lean_unbox_usize(v_i_872_);
lean_dec(v_i_872_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_generateEqLemmas_spec__9(v_infos_868_, v_levels_869_, v_as_870_, v_sz_boxed_879_, v_i_boxed_880_, v_b_873_, v___y_874_, v___y_875_, v___y_876_, v___y_877_);
v_res_881_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_881_, 0, _res.v0);
}
lean_dec(v___y_877_);
lean_dec_ref(v___y_876_);
lean_dec(v___y_875_);
lean_dec_ref(v___y_874_);
lean_dec_ref(v_as_870_);
return v_res_881_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Coinductive_0__Lean_Elab_Command_generateEqLemmas(lean_object* v_infos_882_, lean_object* v_a_883_, lean_object* v_a_884_, lean_object* v_a_885_, lean_object* v_a_886_){
_start:
{
lean_object* v___x_888_; lean_object* v___x_889_; lean_object* v___x_890_; lean_object* v_toConstantVal_891_; lean_object* v_levelParams_892_; lean_object* v___x_893_; lean_object* v_levels_894_; lean_object* v___x_895_; size_t v_sz_896_; size_t v___x_897_; lean_object* v___y_898_; uint8_t v___y_899_; 
v___x_888_ = l_Lean_instInhabitedInductiveVal_default;
v___x_889_ = lean_unsigned_to_nat(0u);
v___x_890_ = lean_array_get_borrowed(v___x_888_, v_infos_882_, v___x_889_);
v_toConstantVal_891_ = lean_ctor_get(v___x_890_, 0);
v_levelParams_892_ = lean_ctor_get(v_toConstantVal_891_, 1);
v___x_893_ = lean_box(0);
lean_inc(v_levelParams_892_);
v_levels_894_ = l_List_mapTR_loop___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_generateEqLemmas_spec__0(v_levelParams_892_, v___x_893_);
v___x_895_ = lean_box(0);
v_sz_896_ = lean_array_size(v_infos_882_);
v___x_897_ = ((size_t)0ULL);
lean_inc_ref(v_infos_882_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_generateEqLemmas_spec__9(v_infos_882_, v_levels_894_, v_infos_882_, v_sz_896_, v___x_897_, v___x_895_, v_a_883_, v_a_884_, v_a_885_, v_a_886_);
v___y_898_ = _res.v0;
v___y_899_ = _res.v1;
}
lean_dec_ref(v_infos_882_);
if (v___y_899_ == 0)
{
uint8_t v_tag_900_; 
lean_dec(v___y_898_);
v_tag_900_ = 0;
struct lean_results_1 _res = {v___x_895_, v_tag_900_};
return _res;
}
else
{
struct lean_results_1 _res = {v___y_898_, v___y_899_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_Coinductive_0__Lean_Elab_Command_generateEqLemmas___boxed(lean_object* v_infos_901_, lean_object* v_a_902_, lean_object* v_a_903_, lean_object* v_a_904_, lean_object* v_a_905_, lean_object* v_a_906_){
_start:
{
lean_object* v_res_907_; 
{
struct lean_results_1 _res = l___private_Lean_Elab_Coinductive_0__Lean_Elab_Command_generateEqLemmas(v_infos_901_, v_a_902_, v_a_903_, v_a_904_, v_a_905_);
v_res_907_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_907_, 0, _res.v0);
}
lean_dec(v_a_905_);
lean_dec_ref(v_a_904_);
lean_dec(v_a_903_);
lean_dec_ref(v_a_902_);
return v_res_907_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_generateEqLemmas_spec__1(lean_object* v_00_u03b1_908_, lean_object* v_msg_909_, lean_object* v___y_910_, lean_object* v___y_911_, lean_object* v___y_912_, lean_object* v___y_913_){
_start:
{
return l_Lean_throwError___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_generateEqLemmas_spec__1___redArg(v_msg_909_, v___y_910_, v___y_911_, v___y_912_, v___y_913_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_generateEqLemmas_spec__1___boxed(lean_object* v_00_u03b1_917_, lean_object* v_msg_918_, lean_object* v___y_919_, lean_object* v___y_920_, lean_object* v___y_921_, lean_object* v___y_922_, lean_object* v___y_923_){
_start:
{
lean_object* v_res_924_; 
{
struct lean_results_1 _res = l_Lean_throwError___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_generateEqLemmas_spec__1(v_00_u03b1_917_, v_msg_918_, v___y_919_, v___y_920_, v___y_921_, v___y_922_);
v_res_924_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_924_, 0, _res.v0);
}
lean_dec(v___y_922_);
lean_dec_ref(v___y_921_);
lean_dec(v___y_920_);
lean_dec_ref(v___y_919_);
return v_res_924_;
}
}
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_generateEqLemmas_spec__3(lean_object* v_inst_925_, lean_object* v_R_926_, lean_object* v_a_927_, lean_object* v_b_928_, lean_object* v_c_929_, lean_object* v___y_930_, lean_object* v___y_931_, lean_object* v___y_932_, lean_object* v___y_933_){
_start:
{
return l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_generateEqLemmas_spec__3___redArg(v_a_927_, v_b_928_, v___y_930_, v___y_931_, v___y_932_, v___y_933_);
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_generateEqLemmas_spec__3___boxed(lean_object* v_inst_937_, lean_object* v_R_938_, lean_object* v_a_939_, lean_object* v_b_940_, lean_object* v_c_941_, lean_object* v___y_942_, lean_object* v___y_943_, lean_object* v___y_944_, lean_object* v___y_945_, lean_object* v___y_946_){
_start:
{
lean_object* v_res_947_; 
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_generateEqLemmas_spec__3(v_inst_937_, v_R_938_, v_a_939_, v_b_940_, v_c_941_, v___y_942_, v___y_943_, v___y_944_, v___y_945_);
v_res_947_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_947_, 0, _res.v0);
}
lean_dec(v___y_945_);
lean_dec_ref(v___y_944_);
lean_dec(v___y_943_);
lean_dec_ref(v___y_942_);
return v_res_947_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_assign___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_generateEqLemmas_spec__4(lean_object* v_mvarId_948_, lean_object* v_val_949_, lean_object* v___y_950_, lean_object* v___y_951_, lean_object* v___y_952_, lean_object* v___y_953_){
_start:
{
return l_Lean_MVarId_assign___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_generateEqLemmas_spec__4___redArg(v_mvarId_948_, v_val_949_, v___y_951_);
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_assign___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_generateEqLemmas_spec__4___boxed(lean_object* v_mvarId_957_, lean_object* v_val_958_, lean_object* v___y_959_, lean_object* v___y_960_, lean_object* v___y_961_, lean_object* v___y_962_, lean_object* v___y_963_){
_start:
{
lean_object* v_res_964_; 
{
struct lean_results_1 _res = l_Lean_MVarId_assign___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_generateEqLemmas_spec__4(v_mvarId_957_, v_val_958_, v___y_959_, v___y_960_, v___y_961_, v___y_962_);
v_res_964_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_964_, 0, _res.v0);
}
lean_dec(v___y_962_);
lean_dec_ref(v___y_961_);
lean_dec(v___y_960_);
lean_dec_ref(v___y_959_);
return v_res_964_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_generateEqLemmas_spec__4_spec__5(lean_object* v_00_u03b2_965_, lean_object* v_x_966_, lean_object* v_x_967_, lean_object* v_x_968_){
_start:
{
lean_object* v___x_969_; 
v___x_969_ = l_Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_generateEqLemmas_spec__4_spec__5___redArg(v_x_966_, v_x_967_, v_x_968_);
return v___x_969_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_generateEqLemmas_spec__4_spec__5_spec__9(lean_object* v_00_u03b2_970_, lean_object* v_x_971_, size_t v_x_972_, size_t v_x_973_, lean_object* v_x_974_, lean_object* v_x_975_){
_start:
{
lean_object* v___x_976_; 
v___x_976_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_generateEqLemmas_spec__4_spec__5_spec__9___redArg(v_x_971_, v_x_972_, v_x_973_, v_x_974_, v_x_975_);
return v___x_976_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_generateEqLemmas_spec__4_spec__5_spec__9___boxed(lean_object* v_00_u03b2_977_, lean_object* v_x_978_, lean_object* v_x_979_, lean_object* v_x_980_, lean_object* v_x_981_, lean_object* v_x_982_){
_start:
{
size_t v_x_8378__boxed_983_; size_t v_x_8379__boxed_984_; lean_object* v_res_985_; 
v_x_8378__boxed_983_ = lean_unbox_usize(v_x_979_);
lean_dec(v_x_979_);
v_x_8379__boxed_984_ = lean_unbox_usize(v_x_980_);
lean_dec(v_x_980_);
v_res_985_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_generateEqLemmas_spec__4_spec__5_spec__9(v_00_u03b2_977_, v_x_978_, v_x_8378__boxed_983_, v_x_8379__boxed_984_, v_x_981_, v_x_982_);
return v_res_985_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_generateEqLemmas_spec__4_spec__5_spec__9_spec__12(lean_object* v_00_u03b2_986_, lean_object* v_n_987_, lean_object* v_k_988_, lean_object* v_v_989_){
_start:
{
lean_object* v___x_990_; 
v___x_990_ = l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_generateEqLemmas_spec__4_spec__5_spec__9_spec__12___redArg(v_n_987_, v_k_988_, v_v_989_);
return v___x_990_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_generateEqLemmas_spec__4_spec__5_spec__9_spec__13(lean_object* v_00_u03b2_991_, size_t v_depth_992_, lean_object* v_keys_993_, lean_object* v_vals_994_, lean_object* v_heq_995_, lean_object* v_i_996_, lean_object* v_entries_997_){
_start:
{
lean_object* v___x_998_; 
v___x_998_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_generateEqLemmas_spec__4_spec__5_spec__9_spec__13___redArg(v_depth_992_, v_keys_993_, v_vals_994_, v_i_996_, v_entries_997_);
return v___x_998_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_generateEqLemmas_spec__4_spec__5_spec__9_spec__13___boxed(lean_object* v_00_u03b2_999_, lean_object* v_depth_1000_, lean_object* v_keys_1001_, lean_object* v_vals_1002_, lean_object* v_heq_1003_, lean_object* v_i_1004_, lean_object* v_entries_1005_){
_start:
{
size_t v_depth_boxed_1006_; lean_object* v_res_1007_; 
v_depth_boxed_1006_ = lean_unbox_usize(v_depth_1000_);
lean_dec(v_depth_1000_);
v_res_1007_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_generateEqLemmas_spec__4_spec__5_spec__9_spec__13(v_00_u03b2_999_, v_depth_boxed_1006_, v_keys_1001_, v_vals_1002_, v_heq_1003_, v_i_1004_, v_entries_1005_);
lean_dec_ref(v_vals_1002_);
lean_dec_ref(v_keys_1001_);
return v_res_1007_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_generateEqLemmas_spec__4_spec__5_spec__9_spec__12_spec__13(lean_object* v_00_u03b2_1008_, lean_object* v_x_1009_, lean_object* v_x_1010_, lean_object* v_x_1011_, lean_object* v_x_1012_){
_start:
{
lean_object* v___x_1013_; 
v___x_1013_ = l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_generateEqLemmas_spec__4_spec__5_spec__9_spec__12_spec__13___redArg(v_x_1009_, v_x_1010_, v_x_1011_, v_x_1012_);
return v___x_1013_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_instantiateMVars___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_generateCoinductiveConstructor_spec__4___redArg(lean_object* v_e_1014_, lean_object* v___y_1015_){
_start:
{
uint8_t v___x_1017_; 
v___x_1017_ = l_Lean_Expr_hasMVar(v_e_1014_);
if (v___x_1017_ == 0)
{
uint8_t v_tag_1018_; 
v_tag_1018_ = 0;
struct lean_results_1 _res = {v_e_1014_, v_tag_1018_};
return _res;
}
else
{
lean_object* v___x_1019_; lean_object* v_mctx_1020_; lean_object* v___x_1021_; lean_object* v_fst_1022_; lean_object* v_snd_1023_; lean_object* v___x_1024_; lean_object* v_cache_1025_; lean_object* v_zetaDeltaFVarIds_1026_; lean_object* v_postponed_1027_; lean_object* v_diag_1028_; lean_object* v___x_1030_; uint8_t v_isShared_1031_; uint8_t v_isSharedCheck_1037_; 
v___x_1019_ = lean_st_ref_get(v___y_1015_);
v_mctx_1020_ = lean_ctor_get(v___x_1019_, 0);
lean_inc_ref(v_mctx_1020_);
lean_dec(v___x_1019_);
v___x_1021_ = l_Lean_instantiateExprMVars___at___00Lean_instantiateMVarsCore_spec__0(v_e_1014_, v_mctx_1020_);
v_fst_1022_ = lean_ctor_get(v___x_1021_, 0);
lean_inc(v_fst_1022_);
v_snd_1023_ = lean_ctor_get(v___x_1021_, 1);
lean_inc(v_snd_1023_);
lean_dec_ref(v___x_1021_);
v___x_1024_ = lean_st_ref_take(v___y_1015_);
v_cache_1025_ = lean_ctor_get(v___x_1024_, 1);
v_zetaDeltaFVarIds_1026_ = lean_ctor_get(v___x_1024_, 2);
v_postponed_1027_ = lean_ctor_get(v___x_1024_, 3);
v_diag_1028_ = lean_ctor_get(v___x_1024_, 4);
v_isSharedCheck_1037_ = !lean_is_exclusive(v___x_1024_);
if (v_isSharedCheck_1037_ == 0)
{
lean_object* v_unused_1038_; 
v_unused_1038_ = lean_ctor_get(v___x_1024_, 0);
lean_dec(v_unused_1038_);
v___x_1030_ = v___x_1024_;
v_isShared_1031_ = v_isSharedCheck_1037_;
goto v_resetjp_1029_;
}
else
{
lean_inc(v_diag_1028_);
lean_inc(v_postponed_1027_);
lean_inc(v_zetaDeltaFVarIds_1026_);
lean_inc(v_cache_1025_);
lean_dec(v___x_1024_);
v___x_1030_ = lean_box(0);
v_isShared_1031_ = v_isSharedCheck_1037_;
goto v_resetjp_1029_;
}
v_resetjp_1029_:
{
lean_object* v___x_1033_; 
if (v_isShared_1031_ == 0)
{
lean_ctor_set(v___x_1030_, 0, v_snd_1023_);
v___x_1033_ = v___x_1030_;
goto v_reusejp_1032_;
}
else
{
lean_object* v_reuseFailAlloc_1036_; 
v_reuseFailAlloc_1036_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1036_, 0, v_snd_1023_);
lean_ctor_set(v_reuseFailAlloc_1036_, 1, v_cache_1025_);
lean_ctor_set(v_reuseFailAlloc_1036_, 2, v_zetaDeltaFVarIds_1026_);
lean_ctor_set(v_reuseFailAlloc_1036_, 3, v_postponed_1027_);
lean_ctor_set(v_reuseFailAlloc_1036_, 4, v_diag_1028_);
v___x_1033_ = v_reuseFailAlloc_1036_;
goto v_reusejp_1032_;
}
v_reusejp_1032_:
{
lean_object* v___x_1034_; uint8_t v_tag_1035_; 
v___x_1034_ = lean_st_ref_put(v___y_1015_, v___x_1033_);
v_tag_1035_ = 0;
struct lean_results_1 _res = {v_fst_1022_, v_tag_1035_};
return _res;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_generateCoinductiveConstructor_spec__4___redArg___boxed(lean_object* v_e_1039_, lean_object* v___y_1040_, lean_object* v___y_1041_){
_start:
{
lean_object* v_res_1042_; 
{
struct lean_results_1 _res = l_Lean_instantiateMVars___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_generateCoinductiveConstructor_spec__4___redArg(v_e_1039_, v___y_1040_);
v_res_1042_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1042_, 0, _res.v0);
}
lean_dec(v___y_1040_);
return v_res_1042_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_instantiateMVars___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_generateCoinductiveConstructor_spec__4(lean_object* v_e_1043_, lean_object* v___y_1044_, lean_object* v___y_1045_, lean_object* v___y_1046_, lean_object* v___y_1047_, lean_object* v___y_1048_, lean_object* v___y_1049_){
_start:
{
return l_Lean_instantiateMVars___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_generateCoinductiveConstructor_spec__4___redArg(v_e_1043_, v___y_1047_);
}
}
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_generateCoinductiveConstructor_spec__4___boxed(lean_object* v_e_1053_, lean_object* v___y_1054_, lean_object* v___y_1055_, lean_object* v___y_1056_, lean_object* v___y_1057_, lean_object* v___y_1058_, lean_object* v___y_1059_, lean_object* v___y_1060_){
_start:
{
lean_object* v_res_1061_; 
{
struct lean_results_1 _res = l_Lean_instantiateMVars___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_generateCoinductiveConstructor_spec__4(v_e_1053_, v___y_1054_, v___y_1055_, v___y_1056_, v___y_1057_, v___y_1058_, v___y_1059_);
v_res_1061_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1061_, 0, _res.v0);
}
lean_dec(v___y_1059_);
lean_dec_ref(v___y_1058_);
lean_dec(v___y_1057_);
lean_dec_ref(v___y_1056_);
lean_dec(v___y_1055_);
lean_dec_ref(v___y_1054_);
return v_res_1061_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_forallTelescope___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_generateCoinductiveConstructor_spec__6___redArg___lam__0(lean_object* v_k_1062_, lean_object* v___y_1063_, lean_object* v___y_1064_, lean_object* v_b_1065_, lean_object* v_c_1066_, lean_object* v___y_1067_, lean_object* v___y_1068_, lean_object* v___y_1069_, lean_object* v___y_1070_){
_start:
{
lean_object* v___x_1072_; 
lean_inc(v___y_1070_);
lean_inc_ref(v___y_1069_);
lean_inc(v___y_1068_);
lean_inc_ref(v___y_1067_);
lean_inc(v___y_1064_);
lean_inc_ref(v___y_1063_);
v___x_1072_ = lean_apply_9(v_k_1062_, v_b_1065_, v_c_1066_, v___y_1063_, v___y_1064_, v___y_1067_, v___y_1068_, v___y_1069_, v___y_1070_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_1072_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_1072_);
lean_dec_ref(v___x_1072_);
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_forallTelescope___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_generateCoinductiveConstructor_spec__6___redArg___lam__0___boxed(lean_object* v_k_1073_, lean_object* v___y_1074_, lean_object* v___y_1075_, lean_object* v_b_1076_, lean_object* v_c_1077_, lean_object* v___y_1078_, lean_object* v___y_1079_, lean_object* v___y_1080_, lean_object* v___y_1081_, lean_object* v___y_1082_){
_start:
{
lean_object* v_res_1083_; 
{
struct lean_results_1 _res = l_Lean_Meta_forallTelescope___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_generateCoinductiveConstructor_spec__6___redArg___lam__0(v_k_1073_, v___y_1074_, v___y_1075_, v_b_1076_, v_c_1077_, v___y_1078_, v___y_1079_, v___y_1080_, v___y_1081_);
v_res_1083_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1083_, 0, _res.v0);
}
lean_dec(v___y_1081_);
lean_dec_ref(v___y_1080_);
lean_dec(v___y_1079_);
lean_dec_ref(v___y_1078_);
lean_dec(v___y_1075_);
lean_dec_ref(v___y_1074_);
return v_res_1083_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_forallTelescope___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_generateCoinductiveConstructor_spec__6___redArg(lean_object* v_type_1084_, lean_object* v_k_1085_, uint8_t v_cleanupAnnotations_1086_, lean_object* v___y_1087_, lean_object* v___y_1088_, lean_object* v___y_1089_, lean_object* v___y_1090_, lean_object* v___y_1091_, lean_object* v___y_1092_){
_start:
{
lean_object* v___f_1094_; uint8_t v___x_1095_; lean_object* v___x_1096_; lean_object* v___y_1097_; uint8_t v___y_1098_; 
lean_inc(v___y_1088_);
lean_inc_ref(v___y_1087_);
v___f_1094_ = lean_alloc_closure((void*)(l_Lean_Meta_forallTelescope___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_generateCoinductiveConstructor_spec__6___redArg___lam__0___boxed), 10, 3);
lean_closure_set(v___f_1094_, 0, v_k_1085_);
lean_closure_set(v___f_1094_, 1, v___y_1087_);
lean_closure_set(v___f_1094_, 2, v___y_1088_);
v___x_1095_ = 0;
v___x_1096_ = lean_box(0);
{
struct lean_results_1 _res = l___private_Lean_Meta_Basic_0__Lean_Meta_forallTelescopeReducingAuxAux(lean_box(0), v___x_1095_, v___x_1096_, v_type_1084_, v___f_1094_, v_cleanupAnnotations_1086_, v___x_1095_, v___y_1089_, v___y_1090_, v___y_1091_, v___y_1092_);
v___y_1097_ = _res.v0;
v___y_1098_ = _res.v1;
}
if (v___y_1098_ == 0)
{
struct lean_results_1 _res = {v___y_1097_, v___y_1098_};
return _res;
}
else
{
uint8_t v_tag_1099_; 
v_tag_1099_ = 1;
struct lean_results_1 _res = {v___y_1097_, v_tag_1099_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_forallTelescope___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_generateCoinductiveConstructor_spec__6___redArg___boxed(lean_object* v_type_1100_, lean_object* v_k_1101_, lean_object* v_cleanupAnnotations_1102_, lean_object* v___y_1103_, lean_object* v___y_1104_, lean_object* v___y_1105_, lean_object* v___y_1106_, lean_object* v___y_1107_, lean_object* v___y_1108_, lean_object* v___y_1109_){
_start:
{
uint8_t v_cleanupAnnotations_boxed_1110_; lean_object* v_res_1111_; 
v_cleanupAnnotations_boxed_1110_ = lean_unbox(v_cleanupAnnotations_1102_);
{
struct lean_results_1 _res = l_Lean_Meta_forallTelescope___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_generateCoinductiveConstructor_spec__6___redArg(v_type_1100_, v_k_1101_, v_cleanupAnnotations_boxed_1110_, v___y_1103_, v___y_1104_, v___y_1105_, v___y_1106_, v___y_1107_, v___y_1108_);
v_res_1111_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1111_, 0, _res.v0);
}
lean_dec(v___y_1108_);
lean_dec_ref(v___y_1107_);
lean_dec(v___y_1106_);
lean_dec_ref(v___y_1105_);
lean_dec(v___y_1104_);
lean_dec_ref(v___y_1103_);
return v_res_1111_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_forallTelescope___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_generateCoinductiveConstructor_spec__6(lean_object* v_00_u03b1_1112_, lean_object* v_type_1113_, lean_object* v_k_1114_, uint8_t v_cleanupAnnotations_1115_, lean_object* v___y_1116_, lean_object* v___y_1117_, lean_object* v___y_1118_, lean_object* v___y_1119_, lean_object* v___y_1120_, lean_object* v___y_1121_){
_start:
{
return l_Lean_Meta_forallTelescope___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_generateCoinductiveConstructor_spec__6___redArg(v_type_1113_, v_k_1114_, v_cleanupAnnotations_1115_, v___y_1116_, v___y_1117_, v___y_1118_, v___y_1119_, v___y_1120_, v___y_1121_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_forallTelescope___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_generateCoinductiveConstructor_spec__6___boxed(lean_object* v_00_u03b1_1125_, lean_object* v_type_1126_, lean_object* v_k_1127_, lean_object* v_cleanupAnnotations_1128_, lean_object* v___y_1129_, lean_object* v___y_1130_, lean_object* v___y_1131_, lean_object* v___y_1132_, lean_object* v___y_1133_, lean_object* v___y_1134_, lean_object* v___y_1135_){
_start:
{
uint8_t v_cleanupAnnotations_boxed_1136_; lean_object* v_res_1137_; 
v_cleanupAnnotations_boxed_1136_ = lean_unbox(v_cleanupAnnotations_1128_);
{
struct lean_results_1 _res = l_Lean_Meta_forallTelescope___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_generateCoinductiveConstructor_spec__6(v_00_u03b1_1125_, v_type_1126_, v_k_1127_, v_cleanupAnnotations_boxed_1136_, v___y_1129_, v___y_1130_, v___y_1131_, v___y_1132_, v___y_1133_, v___y_1134_);
v_res_1137_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1137_, 0, _res.v0);
}
lean_dec(v___y_1134_);
lean_dec_ref(v___y_1133_);
lean_dec(v___y_1132_);
lean_dec_ref(v___y_1131_);
lean_dec(v___y_1130_);
lean_dec_ref(v___y_1129_);
return v_res_1137_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_mkDefinitionValInferringUnsafe___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_generateCoinductiveConstructor_spec__7___redArg(lean_object* v_name_1138_, lean_object* v_levelParams_1139_, lean_object* v_type_1140_, lean_object* v_value_1141_, lean_object* v_hints_1142_, lean_object* v___y_1143_){
_start:
{
lean_object* v___x_1145_; uint8_t v___y_1147_; lean_object* v_env_1155_; uint8_t v___x_1156_; 
v___x_1145_ = lean_st_ref_get(v___y_1143_);
v_env_1155_ = lean_ctor_get(v___x_1145_, 0);
lean_inc_ref_n(v_env_1155_, 2);
lean_dec(v___x_1145_);
v___x_1156_ = l_Lean_Environment_hasUnsafe(v_env_1155_, v_type_1140_);
if (v___x_1156_ == 0)
{
uint8_t v___x_1157_; 
v___x_1157_ = l_Lean_Environment_hasUnsafe(v_env_1155_, v_value_1141_);
if (v___x_1157_ == 0)
{
uint8_t v___x_1158_; 
v___x_1158_ = 1;
v___y_1147_ = v___x_1158_;
goto v___jp_1146_;
}
else
{
goto v___jp_1153_;
}
}
else
{
lean_dec_ref(v_env_1155_);
goto v___jp_1153_;
}
v___jp_1146_:
{
lean_object* v___x_1148_; lean_object* v___x_1149_; lean_object* v___x_1150_; lean_object* v___x_1151_; uint8_t v_tag_1152_; 
lean_inc(v_name_1138_);
v___x_1148_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_1148_, 0, v_name_1138_);
lean_ctor_set(v___x_1148_, 1, v_levelParams_1139_);
lean_ctor_set(v___x_1148_, 2, v_type_1140_);
v___x_1149_ = lean_box(0);
v___x_1150_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1150_, 0, v_name_1138_);
lean_ctor_set(v___x_1150_, 1, v___x_1149_);
v___x_1151_ = lean_alloc_ctor(0, 4, 1);
lean_ctor_set(v___x_1151_, 0, v___x_1148_);
lean_ctor_set(v___x_1151_, 1, v_value_1141_);
lean_ctor_set(v___x_1151_, 2, v_hints_1142_);
lean_ctor_set(v___x_1151_, 3, v___x_1150_);
lean_ctor_set_uint8(v___x_1151_, sizeof(void*)*4, v___y_1147_);
v_tag_1152_ = 0;
struct lean_results_1 _res = {v___x_1151_, v_tag_1152_};
return _res;
}
v___jp_1153_:
{
uint8_t v___x_1154_; 
v___x_1154_ = 0;
v___y_1147_ = v___x_1154_;
goto v___jp_1146_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_mkDefinitionValInferringUnsafe___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_generateCoinductiveConstructor_spec__7___redArg___boxed(lean_object* v_name_1159_, lean_object* v_levelParams_1160_, lean_object* v_type_1161_, lean_object* v_value_1162_, lean_object* v_hints_1163_, lean_object* v___y_1164_, lean_object* v___y_1165_){
_start:
{
lean_object* v_res_1166_; 
{
struct lean_results_1 _res = l_Lean_mkDefinitionValInferringUnsafe___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_generateCoinductiveConstructor_spec__7___redArg(v_name_1159_, v_levelParams_1160_, v_type_1161_, v_value_1162_, v_hints_1163_, v___y_1164_);
v_res_1166_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1166_, 0, _res.v0);
}
lean_dec(v___y_1164_);
return v_res_1166_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_mkDefinitionValInferringUnsafe___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_generateCoinductiveConstructor_spec__7(lean_object* v_name_1167_, lean_object* v_levelParams_1168_, lean_object* v_type_1169_, lean_object* v_value_1170_, lean_object* v_hints_1171_, lean_object* v___y_1172_, lean_object* v___y_1173_, lean_object* v___y_1174_, lean_object* v___y_1175_, lean_object* v___y_1176_, lean_object* v___y_1177_){
_start:
{
return l_Lean_mkDefinitionValInferringUnsafe___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_generateCoinductiveConstructor_spec__7___redArg(v_name_1167_, v_levelParams_1168_, v_type_1169_, v_value_1170_, v_hints_1171_, v___y_1177_);
}
}
LEAN_EXPORT lean_object* l_Lean_mkDefinitionValInferringUnsafe___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_generateCoinductiveConstructor_spec__7___boxed(lean_object* v_name_1181_, lean_object* v_levelParams_1182_, lean_object* v_type_1183_, lean_object* v_value_1184_, lean_object* v_hints_1185_, lean_object* v___y_1186_, lean_object* v___y_1187_, lean_object* v___y_1188_, lean_object* v___y_1189_, lean_object* v___y_1190_, lean_object* v___y_1191_, lean_object* v___y_1192_){
_start:
{
lean_object* v_res_1193_; 
{
struct lean_results_1 _res = l_Lean_mkDefinitionValInferringUnsafe___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_generateCoinductiveConstructor_spec__7(v_name_1181_, v_levelParams_1182_, v_type_1183_, v_value_1184_, v_hints_1185_, v___y_1186_, v___y_1187_, v___y_1188_, v___y_1189_, v___y_1190_, v___y_1191_);
v_res_1193_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1193_, 0, _res.v0);
}
lean_dec(v___y_1191_);
lean_dec_ref(v___y_1190_);
lean_dec(v___y_1189_);
lean_dec_ref(v___y_1188_);
lean_dec(v___y_1187_);
lean_dec_ref(v___y_1186_);
return v_res_1193_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_forallBoundedTelescope___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_generateCoinductiveConstructor_spec__8___redArg(lean_object* v_type_1194_, lean_object* v_maxFVars_x3f_1195_, lean_object* v_k_1196_, uint8_t v_cleanupAnnotations_1197_, uint8_t v_whnfType_1198_, lean_object* v___y_1199_, lean_object* v___y_1200_, lean_object* v___y_1201_, lean_object* v___y_1202_, lean_object* v___y_1203_, lean_object* v___y_1204_){
_start:
{
lean_object* v___f_1206_; lean_object* v___y_1207_; uint8_t v___y_1208_; 
lean_inc(v___y_1200_);
lean_inc_ref(v___y_1199_);
v___f_1206_ = lean_alloc_closure((void*)(l_Lean_Meta_forallTelescope___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_generateCoinductiveConstructor_spec__6___redArg___lam__0___boxed), 10, 3);
lean_closure_set(v___f_1206_, 0, v_k_1196_);
lean_closure_set(v___f_1206_, 1, v___y_1199_);
lean_closure_set(v___f_1206_, 2, v___y_1200_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Basic_0__Lean_Meta_forallTelescopeReducingAux(lean_box(0), v_type_1194_, v_maxFVars_x3f_1195_, v___f_1206_, v_cleanupAnnotations_1197_, v_whnfType_1198_, v___y_1201_, v___y_1202_, v___y_1203_, v___y_1204_);
v___y_1207_ = _res.v0;
v___y_1208_ = _res.v1;
}
if (v___y_1208_ == 0)
{
struct lean_results_1 _res = {v___y_1207_, v___y_1208_};
return _res;
}
else
{
uint8_t v_tag_1209_; 
v_tag_1209_ = 1;
struct lean_results_1 _res = {v___y_1207_, v_tag_1209_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_forallBoundedTelescope___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_generateCoinductiveConstructor_spec__8___redArg___boxed(lean_object* v_type_1210_, lean_object* v_maxFVars_x3f_1211_, lean_object* v_k_1212_, lean_object* v_cleanupAnnotations_1213_, lean_object* v_whnfType_1214_, lean_object* v___y_1215_, lean_object* v___y_1216_, lean_object* v___y_1217_, lean_object* v___y_1218_, lean_object* v___y_1219_, lean_object* v___y_1220_, lean_object* v___y_1221_){
_start:
{
uint8_t v_cleanupAnnotations_boxed_1222_; uint8_t v_whnfType_boxed_1223_; lean_object* v_res_1224_; 
v_cleanupAnnotations_boxed_1222_ = lean_unbox(v_cleanupAnnotations_1213_);
v_whnfType_boxed_1223_ = lean_unbox(v_whnfType_1214_);
{
struct lean_results_1 _res = l_Lean_Meta_forallBoundedTelescope___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_generateCoinductiveConstructor_spec__8___redArg(v_type_1210_, v_maxFVars_x3f_1211_, v_k_1212_, v_cleanupAnnotations_boxed_1222_, v_whnfType_boxed_1223_, v___y_1215_, v___y_1216_, v___y_1217_, v___y_1218_, v___y_1219_, v___y_1220_);
v_res_1224_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1224_, 0, _res.v0);
}
lean_dec(v___y_1220_);
lean_dec_ref(v___y_1219_);
lean_dec(v___y_1218_);
lean_dec_ref(v___y_1217_);
lean_dec(v___y_1216_);
lean_dec_ref(v___y_1215_);
return v_res_1224_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_forallBoundedTelescope___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_generateCoinductiveConstructor_spec__8(lean_object* v_00_u03b1_1225_, lean_object* v_type_1226_, lean_object* v_maxFVars_x3f_1227_, lean_object* v_k_1228_, uint8_t v_cleanupAnnotations_1229_, uint8_t v_whnfType_1230_, lean_object* v___y_1231_, lean_object* v___y_1232_, lean_object* v___y_1233_, lean_object* v___y_1234_, lean_object* v___y_1235_, lean_object* v___y_1236_){
_start:
{
return l_Lean_Meta_forallBoundedTelescope___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_generateCoinductiveConstructor_spec__8___redArg(v_type_1226_, v_maxFVars_x3f_1227_, v_k_1228_, v_cleanupAnnotations_1229_, v_whnfType_1230_, v___y_1231_, v___y_1232_, v___y_1233_, v___y_1234_, v___y_1235_, v___y_1236_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_forallBoundedTelescope___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_generateCoinductiveConstructor_spec__8___boxed(lean_object* v_00_u03b1_1240_, lean_object* v_type_1241_, lean_object* v_maxFVars_x3f_1242_, lean_object* v_k_1243_, lean_object* v_cleanupAnnotations_1244_, lean_object* v_whnfType_1245_, lean_object* v___y_1246_, lean_object* v___y_1247_, lean_object* v___y_1248_, lean_object* v___y_1249_, lean_object* v___y_1250_, lean_object* v___y_1251_, lean_object* v___y_1252_){
_start:
{
uint8_t v_cleanupAnnotations_boxed_1253_; uint8_t v_whnfType_boxed_1254_; lean_object* v_res_1255_; 
v_cleanupAnnotations_boxed_1253_ = lean_unbox(v_cleanupAnnotations_1244_);
v_whnfType_boxed_1254_ = lean_unbox(v_whnfType_1245_);
{
struct lean_results_1 _res = l_Lean_Meta_forallBoundedTelescope___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_generateCoinductiveConstructor_spec__8(v_00_u03b1_1240_, v_type_1241_, v_maxFVars_x3f_1242_, v_k_1243_, v_cleanupAnnotations_boxed_1253_, v_whnfType_boxed_1254_, v___y_1246_, v___y_1247_, v___y_1248_, v___y_1249_, v___y_1250_, v___y_1251_);
v_res_1255_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1255_, 0, _res.v0);
}
lean_dec(v___y_1251_);
lean_dec_ref(v___y_1250_);
lean_dec(v___y_1249_);
lean_dec_ref(v___y_1248_);
lean_dec(v___y_1247_);
lean_dec_ref(v___y_1246_);
return v_res_1255_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Coinductive_0__Lean_Elab_Command_generateCoinductiveConstructor___lam__0(lean_object* v_cls_1256_, lean_object* v___y_1257_, lean_object* v___y_1258_, lean_object* v___y_1259_, lean_object* v___y_1260_, lean_object* v___y_1261_, lean_object* v___y_1262_){
_start:
{
lean_object* v_toCold_1264_; lean_object* v_options_1265_; uint8_t v_hasTrace_1266_; 
v_toCold_1264_ = lean_ctor_get(v___y_1261_, 0);
v_options_1265_ = lean_ctor_get(v_toCold_1264_, 2);
v_hasTrace_1266_ = lean_ctor_get_uint8(v_options_1265_, sizeof(void*)*1);
if (v_hasTrace_1266_ == 0)
{
uint8_t v_tag_1267_; lean_object* v___x_1268_; 
lean_dec(v_cls_1256_);
v_tag_1267_ = 0;
v___x_1268_ = lean_box(v_hasTrace_1266_);
struct lean_results_1 _res = {v___x_1268_, v_tag_1267_};
return _res;
}
else
{
lean_object* v_inheritedTraceOptions_1269_; lean_object* v___x_1270_; lean_object* v___x_1271_; uint8_t v___x_1272_; uint8_t v_tag_1273_; lean_object* v___x_1274_; 
v_inheritedTraceOptions_1269_ = lean_ctor_get(v_toCold_1264_, 11);
v___x_1270_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_generateEqLemmas_spec__9___closed__3));
v___x_1271_ = l_Lean_Name_append(v___x_1270_, v_cls_1256_);
v___x_1272_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_1269_, v_options_1265_, v___x_1271_);
lean_dec(v___x_1271_);
v_tag_1273_ = 0;
v___x_1274_ = lean_box(v___x_1272_);
struct lean_results_1 _res = {v___x_1274_, v_tag_1273_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_Coinductive_0__Lean_Elab_Command_generateCoinductiveConstructor___lam__0___boxed(lean_object* v_cls_1275_, lean_object* v___y_1276_, lean_object* v___y_1277_, lean_object* v___y_1278_, lean_object* v___y_1279_, lean_object* v___y_1280_, lean_object* v___y_1281_, lean_object* v___y_1282_){
_start:
{
lean_object* v_res_1283_; 
{
struct lean_results_1 _res = l___private_Lean_Elab_Coinductive_0__Lean_Elab_Command_generateCoinductiveConstructor___lam__0(v_cls_1275_, v___y_1276_, v___y_1277_, v___y_1278_, v___y_1279_, v___y_1280_, v___y_1281_);
v_res_1283_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1283_, 0, _res.v0);
}
lean_dec(v___y_1281_);
lean_dec_ref(v___y_1280_);
lean_dec(v___y_1279_);
lean_dec_ref(v___y_1278_);
lean_dec(v___y_1277_);
lean_dec_ref(v___y_1276_);
return v_res_1283_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_assign___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_generateCoinductiveConstructor_spec__3___redArg(lean_object* v_mvarId_1284_, lean_object* v_val_1285_, lean_object* v___y_1286_){
_start:
{
lean_object* v___x_1288_; lean_object* v_mctx_1289_; lean_object* v_cache_1290_; lean_object* v_zetaDeltaFVarIds_1291_; lean_object* v_postponed_1292_; lean_object* v_diag_1293_; lean_object* v___x_1295_; uint8_t v_isShared_1296_; uint8_t v_isSharedCheck_1322_; 
v___x_1288_ = lean_st_ref_take(v___y_1286_);
v_mctx_1289_ = lean_ctor_get(v___x_1288_, 0);
v_cache_1290_ = lean_ctor_get(v___x_1288_, 1);
v_zetaDeltaFVarIds_1291_ = lean_ctor_get(v___x_1288_, 2);
v_postponed_1292_ = lean_ctor_get(v___x_1288_, 3);
v_diag_1293_ = lean_ctor_get(v___x_1288_, 4);
v_isSharedCheck_1322_ = !lean_is_exclusive(v___x_1288_);
if (v_isSharedCheck_1322_ == 0)
{
v___x_1295_ = v___x_1288_;
v_isShared_1296_ = v_isSharedCheck_1322_;
goto v_resetjp_1294_;
}
else
{
lean_inc(v_diag_1293_);
lean_inc(v_postponed_1292_);
lean_inc(v_zetaDeltaFVarIds_1291_);
lean_inc(v_cache_1290_);
lean_inc(v_mctx_1289_);
lean_dec(v___x_1288_);
v___x_1295_ = lean_box(0);
v_isShared_1296_ = v_isSharedCheck_1322_;
goto v_resetjp_1294_;
}
v_resetjp_1294_:
{
lean_object* v_depth_1297_; lean_object* v_levelAssignDepth_1298_; lean_object* v_lmvarCounter_1299_; lean_object* v_mvarCounter_1300_; lean_object* v_lDecls_1301_; lean_object* v_decls_1302_; lean_object* v_userNames_1303_; lean_object* v_lAssignment_1304_; lean_object* v_eAssignment_1305_; lean_object* v_dAssignment_1306_; lean_object* v_instanceTypedMVars_1307_; lean_object* v___x_1309_; uint8_t v_isShared_1310_; uint8_t v_isSharedCheck_1321_; 
v_depth_1297_ = lean_ctor_get(v_mctx_1289_, 0);
v_levelAssignDepth_1298_ = lean_ctor_get(v_mctx_1289_, 1);
v_lmvarCounter_1299_ = lean_ctor_get(v_mctx_1289_, 2);
v_mvarCounter_1300_ = lean_ctor_get(v_mctx_1289_, 3);
v_lDecls_1301_ = lean_ctor_get(v_mctx_1289_, 4);
v_decls_1302_ = lean_ctor_get(v_mctx_1289_, 5);
v_userNames_1303_ = lean_ctor_get(v_mctx_1289_, 6);
v_lAssignment_1304_ = lean_ctor_get(v_mctx_1289_, 7);
v_eAssignment_1305_ = lean_ctor_get(v_mctx_1289_, 8);
v_dAssignment_1306_ = lean_ctor_get(v_mctx_1289_, 9);
v_instanceTypedMVars_1307_ = lean_ctor_get(v_mctx_1289_, 10);
v_isSharedCheck_1321_ = !lean_is_exclusive(v_mctx_1289_);
if (v_isSharedCheck_1321_ == 0)
{
v___x_1309_ = v_mctx_1289_;
v_isShared_1310_ = v_isSharedCheck_1321_;
goto v_resetjp_1308_;
}
else
{
lean_inc(v_instanceTypedMVars_1307_);
lean_inc(v_dAssignment_1306_);
lean_inc(v_eAssignment_1305_);
lean_inc(v_lAssignment_1304_);
lean_inc(v_userNames_1303_);
lean_inc(v_decls_1302_);
lean_inc(v_lDecls_1301_);
lean_inc(v_mvarCounter_1300_);
lean_inc(v_lmvarCounter_1299_);
lean_inc(v_levelAssignDepth_1298_);
lean_inc(v_depth_1297_);
lean_dec(v_mctx_1289_);
v___x_1309_ = lean_box(0);
v_isShared_1310_ = v_isSharedCheck_1321_;
goto v_resetjp_1308_;
}
v_resetjp_1308_:
{
lean_object* v___x_1311_; lean_object* v___x_1312_; lean_object* v___x_1314_; 
v___x_1311_ = lean_box(0);
v___x_1312_ = l_Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_generateEqLemmas_spec__4_spec__5___redArg(v_eAssignment_1305_, v_mvarId_1284_, v_val_1285_);
if (v_isShared_1310_ == 0)
{
lean_ctor_set(v___x_1309_, 8, v___x_1312_);
v___x_1314_ = v___x_1309_;
goto v_reusejp_1313_;
}
else
{
lean_object* v_reuseFailAlloc_1320_; 
v_reuseFailAlloc_1320_ = lean_alloc_ctor(0, 11, 0);
lean_ctor_set(v_reuseFailAlloc_1320_, 0, v_depth_1297_);
lean_ctor_set(v_reuseFailAlloc_1320_, 1, v_levelAssignDepth_1298_);
lean_ctor_set(v_reuseFailAlloc_1320_, 2, v_lmvarCounter_1299_);
lean_ctor_set(v_reuseFailAlloc_1320_, 3, v_mvarCounter_1300_);
lean_ctor_set(v_reuseFailAlloc_1320_, 4, v_lDecls_1301_);
lean_ctor_set(v_reuseFailAlloc_1320_, 5, v_decls_1302_);
lean_ctor_set(v_reuseFailAlloc_1320_, 6, v_userNames_1303_);
lean_ctor_set(v_reuseFailAlloc_1320_, 7, v_lAssignment_1304_);
lean_ctor_set(v_reuseFailAlloc_1320_, 8, v___x_1312_);
lean_ctor_set(v_reuseFailAlloc_1320_, 9, v_dAssignment_1306_);
lean_ctor_set(v_reuseFailAlloc_1320_, 10, v_instanceTypedMVars_1307_);
v___x_1314_ = v_reuseFailAlloc_1320_;
goto v_reusejp_1313_;
}
v_reusejp_1313_:
{
lean_object* v___x_1316_; 
if (v_isShared_1296_ == 0)
{
lean_ctor_set(v___x_1295_, 0, v___x_1314_);
v___x_1316_ = v___x_1295_;
goto v_reusejp_1315_;
}
else
{
lean_object* v_reuseFailAlloc_1319_; 
v_reuseFailAlloc_1319_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1319_, 0, v___x_1314_);
lean_ctor_set(v_reuseFailAlloc_1319_, 1, v_cache_1290_);
lean_ctor_set(v_reuseFailAlloc_1319_, 2, v_zetaDeltaFVarIds_1291_);
lean_ctor_set(v_reuseFailAlloc_1319_, 3, v_postponed_1292_);
lean_ctor_set(v_reuseFailAlloc_1319_, 4, v_diag_1293_);
v___x_1316_ = v_reuseFailAlloc_1319_;
goto v_reusejp_1315_;
}
v_reusejp_1315_:
{
lean_object* v___x_1317_; uint8_t v_tag_1318_; 
v___x_1317_ = lean_st_ref_put(v___y_1286_, v___x_1316_);
v_tag_1318_ = 0;
struct lean_results_1 _res = {v___x_1311_, v_tag_1318_};
return _res;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_assign___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_generateCoinductiveConstructor_spec__3___redArg___boxed(lean_object* v_mvarId_1323_, lean_object* v_val_1324_, lean_object* v___y_1325_, lean_object* v___y_1326_){
_start:
{
lean_object* v_res_1327_; 
{
struct lean_results_1 _res = l_Lean_MVarId_assign___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_generateCoinductiveConstructor_spec__3___redArg(v_mvarId_1323_, v_val_1324_, v___y_1325_);
v_res_1327_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1327_, 0, _res.v0);
}
lean_dec(v___y_1325_);
return v_res_1327_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_addTrace___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_generateCoinductiveConstructor_spec__5___redArg(lean_object* v_cls_1328_, lean_object* v_msg_1329_, lean_object* v___y_1330_, lean_object* v___y_1331_, lean_object* v___y_1332_, lean_object* v___y_1333_){
_start:
{
lean_object* v_ref_1335_; lean_object* v___y_1336_; uint8_t v___y_1337_; lean_object* v___x_1338_; lean_object* v_traceState_1339_; lean_object* v_env_1340_; lean_object* v_nextMacroScope_1341_; lean_object* v_ngen_1342_; lean_object* v_auxDeclNGen_1343_; lean_object* v_cache_1344_; lean_object* v_recordedDeps_1345_; lean_object* v_messages_1346_; lean_object* v_infoState_1347_; lean_object* v_snapshotTasks_1348_; lean_object* v___x_1350_; uint8_t v_isShared_1351_; uint8_t v_isSharedCheck_1376_; 
v_ref_1335_ = lean_ctor_get(v___y_1332_, 2);
{
struct lean_results_1 _res = l_Lean_addMessageContextFull___at___00Lean_throwError___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_generateEqLemmas_spec__1_spec__1(v_msg_1329_, v___y_1330_, v___y_1331_, v___y_1332_, v___y_1333_);
v___y_1336_ = _res.v0;
v___y_1337_ = _res.v1;
}
v___x_1338_ = lean_st_ref_take(v___y_1333_);
v_traceState_1339_ = lean_ctor_get(v___x_1338_, 4);
v_env_1340_ = lean_ctor_get(v___x_1338_, 0);
v_nextMacroScope_1341_ = lean_ctor_get(v___x_1338_, 1);
v_ngen_1342_ = lean_ctor_get(v___x_1338_, 2);
v_auxDeclNGen_1343_ = lean_ctor_get(v___x_1338_, 3);
v_cache_1344_ = lean_ctor_get(v___x_1338_, 5);
v_recordedDeps_1345_ = lean_ctor_get(v___x_1338_, 6);
v_messages_1346_ = lean_ctor_get(v___x_1338_, 7);
v_infoState_1347_ = lean_ctor_get(v___x_1338_, 8);
v_snapshotTasks_1348_ = lean_ctor_get(v___x_1338_, 9);
v_isSharedCheck_1376_ = !lean_is_exclusive(v___x_1338_);
if (v_isSharedCheck_1376_ == 0)
{
v___x_1350_ = v___x_1338_;
v_isShared_1351_ = v_isSharedCheck_1376_;
goto v_resetjp_1349_;
}
else
{
lean_inc(v_snapshotTasks_1348_);
lean_inc(v_infoState_1347_);
lean_inc(v_messages_1346_);
lean_inc(v_recordedDeps_1345_);
lean_inc(v_cache_1344_);
lean_inc(v_traceState_1339_);
lean_inc(v_auxDeclNGen_1343_);
lean_inc(v_ngen_1342_);
lean_inc(v_nextMacroScope_1341_);
lean_inc(v_env_1340_);
lean_dec(v___x_1338_);
v___x_1350_ = lean_box(0);
v_isShared_1351_ = v_isSharedCheck_1376_;
goto v_resetjp_1349_;
}
v_resetjp_1349_:
{
uint64_t v_tid_1352_; lean_object* v_traces_1353_; lean_object* v___x_1355_; uint8_t v_isShared_1356_; uint8_t v_isSharedCheck_1375_; 
v_tid_1352_ = lean_ctor_get_uint64(v_traceState_1339_, sizeof(void*)*1);
v_traces_1353_ = lean_ctor_get(v_traceState_1339_, 0);
v_isSharedCheck_1375_ = !lean_is_exclusive(v_traceState_1339_);
if (v_isSharedCheck_1375_ == 0)
{
v___x_1355_ = v_traceState_1339_;
v_isShared_1356_ = v_isSharedCheck_1375_;
goto v_resetjp_1354_;
}
else
{
lean_inc(v_traces_1353_);
lean_dec(v_traceState_1339_);
v___x_1355_ = lean_box(0);
v_isShared_1356_ = v_isSharedCheck_1375_;
goto v_resetjp_1354_;
}
v_resetjp_1354_:
{
lean_object* v___x_1357_; lean_object* v___x_1358_; double v___x_1359_; uint8_t v___x_1360_; lean_object* v___x_1361_; lean_object* v___x_1362_; lean_object* v___x_1363_; lean_object* v___x_1364_; lean_object* v___x_1365_; lean_object* v___x_1366_; lean_object* v___x_1368_; 
v___x_1357_ = lean_box(0);
v___x_1358_ = lean_box(0);
v___x_1359_ = lean_float_of_bits(0ULL);
v___x_1360_ = 0;
v___x_1361_ = ((lean_object*)(l_Lean_addTrace___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_generateEqLemmas_spec__8___closed__0));
v___x_1362_ = lean_alloc_ctor(0, 3, 17);
lean_ctor_set(v___x_1362_, 0, v_cls_1328_);
lean_ctor_set(v___x_1362_, 1, v___x_1358_);
lean_ctor_set(v___x_1362_, 2, v___x_1361_);
lean_ctor_set_float(v___x_1362_, sizeof(void*)*3, v___x_1359_);
lean_ctor_set_float(v___x_1362_, sizeof(void*)*3 + 8, v___x_1359_);
lean_ctor_set_uint8(v___x_1362_, sizeof(void*)*3 + 16, v___x_1360_);
v___x_1363_ = ((lean_object*)(l_Lean_addTrace___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_generateEqLemmas_spec__8___closed__1));
v___x_1364_ = lean_alloc_ctor(10, 3, 0);
lean_ctor_set(v___x_1364_, 0, v___x_1362_);
lean_ctor_set(v___x_1364_, 1, v___y_1336_);
lean_ctor_set(v___x_1364_, 2, v___x_1363_);
lean_inc(v_ref_1335_);
v___x_1365_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1365_, 0, v_ref_1335_);
lean_ctor_set(v___x_1365_, 1, v___x_1364_);
v___x_1366_ = l_Lean_PersistentArray_push___redArg(v_traces_1353_, v___x_1365_);
if (v_isShared_1356_ == 0)
{
lean_ctor_set(v___x_1355_, 0, v___x_1366_);
v___x_1368_ = v___x_1355_;
goto v_reusejp_1367_;
}
else
{
lean_object* v_reuseFailAlloc_1374_; 
v_reuseFailAlloc_1374_ = lean_alloc_ctor(0, 1, 8);
lean_ctor_set(v_reuseFailAlloc_1374_, 0, v___x_1366_);
lean_ctor_set_uint64(v_reuseFailAlloc_1374_, sizeof(void*)*1, v_tid_1352_);
v___x_1368_ = v_reuseFailAlloc_1374_;
goto v_reusejp_1367_;
}
v_reusejp_1367_:
{
lean_object* v___x_1370_; 
if (v_isShared_1351_ == 0)
{
lean_ctor_set(v___x_1350_, 4, v___x_1368_);
v___x_1370_ = v___x_1350_;
goto v_reusejp_1369_;
}
else
{
lean_object* v_reuseFailAlloc_1373_; 
v_reuseFailAlloc_1373_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_1373_, 0, v_env_1340_);
lean_ctor_set(v_reuseFailAlloc_1373_, 1, v_nextMacroScope_1341_);
lean_ctor_set(v_reuseFailAlloc_1373_, 2, v_ngen_1342_);
lean_ctor_set(v_reuseFailAlloc_1373_, 3, v_auxDeclNGen_1343_);
lean_ctor_set(v_reuseFailAlloc_1373_, 4, v___x_1368_);
lean_ctor_set(v_reuseFailAlloc_1373_, 5, v_cache_1344_);
lean_ctor_set(v_reuseFailAlloc_1373_, 6, v_recordedDeps_1345_);
lean_ctor_set(v_reuseFailAlloc_1373_, 7, v_messages_1346_);
lean_ctor_set(v_reuseFailAlloc_1373_, 8, v_infoState_1347_);
lean_ctor_set(v_reuseFailAlloc_1373_, 9, v_snapshotTasks_1348_);
v___x_1370_ = v_reuseFailAlloc_1373_;
goto v_reusejp_1369_;
}
v_reusejp_1369_:
{
lean_object* v___x_1371_; uint8_t v_tag_1372_; 
v___x_1371_ = lean_st_ref_put(v___y_1333_, v___x_1370_);
v_tag_1372_ = 0;
struct lean_results_1 _res = {v___x_1357_, v_tag_1372_};
return _res;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_generateCoinductiveConstructor_spec__5___redArg___boxed(lean_object* v_cls_1377_, lean_object* v_msg_1378_, lean_object* v___y_1379_, lean_object* v___y_1380_, lean_object* v___y_1381_, lean_object* v___y_1382_, lean_object* v___y_1383_){
_start:
{
lean_object* v_res_1384_; 
{
struct lean_results_1 _res = l_Lean_addTrace___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_generateCoinductiveConstructor_spec__5___redArg(v_cls_1377_, v_msg_1378_, v___y_1379_, v___y_1380_, v___y_1381_, v___y_1382_);
v_res_1384_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1384_, 0, _res.v0);
}
lean_dec(v___y_1382_);
lean_dec_ref(v___y_1381_);
lean_dec(v___y_1380_);
lean_dec_ref(v___y_1379_);
return v_res_1384_;
}
}
static lean_object* _init_l___private_Lean_Elab_Coinductive_0__Lean_Elab_Command_generateCoinductiveConstructor___lam__1___closed__1(void){
_start:
{
lean_object* v___x_1386_; lean_object* v___x_1387_; 
v___x_1386_ = ((lean_object*)(l___private_Lean_Elab_Coinductive_0__Lean_Elab_Command_generateCoinductiveConstructor___lam__1___closed__0));
v___x_1387_ = l_Lean_stringToMessageData(v___x_1386_);
return v___x_1387_;
}
}
static lean_object* _init_l___private_Lean_Elab_Coinductive_0__Lean_Elab_Command_generateCoinductiveConstructor___lam__1___closed__3(void){
_start:
{
lean_object* v___x_1389_; lean_object* v___x_1390_; 
v___x_1389_ = ((lean_object*)(l___private_Lean_Elab_Coinductive_0__Lean_Elab_Command_generateCoinductiveConstructor___lam__1___closed__2));
v___x_1390_ = l_Lean_stringToMessageData(v___x_1389_);
return v___x_1390_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Coinductive_0__Lean_Elab_Command_generateCoinductiveConstructor___lam__1(lean_object* v___x_1391_, lean_object* v___x_1392_, lean_object* v_name_1393_, lean_object* v___x_1394_, lean_object* v_numParams_1395_, lean_object* v___x_1396_, lean_object* v_name_1397_, lean_object* v_cls_1398_, lean_object* v___x_1399_, lean_object* v_fields_1400_, lean_object* v_bodyExpr_1401_, lean_object* v___y_1402_, lean_object* v___y_1403_, lean_object* v___y_1404_, lean_object* v___y_1405_, lean_object* v___y_1406_, lean_object* v___y_1407_){
_start:
{
lean_object* v___y_1410_; lean_object* v___y_1411_; lean_object* v___y_1449_; uint8_t v___x_1475_; 
v___x_1475_ = l_Lean_Expr_isApp(v_bodyExpr_1401_);
if (v___x_1475_ == 0)
{
lean_object* v___x_1476_; 
v___x_1476_ = lean_mk_empty_array_with_capacity(v___x_1399_);
v___y_1449_ = v___x_1476_;
goto v___jp_1448_;
}
else
{
lean_object* v___x_1477_; lean_object* v___x_1478_; 
v___x_1477_ = l_Lean_Expr_getAppNumArgs(v_bodyExpr_1401_);
v___x_1478_ = l___private_Lean_Expr_0__Lean_Expr_getAppArgsAux(v___x_1477_, v_bodyExpr_1401_);
lean_dec(v___x_1477_);
v___y_1449_ = v___x_1478_;
goto v___jp_1448_;
}
v___jp_1409_:
{
lean_object* v___x_1412_; uint8_t v___x_1413_; lean_object* v___x_1414_; lean_object* v___y_1415_; uint8_t v___y_1416_; 
v___x_1412_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1412_, 0, v___y_1411_);
v___x_1413_ = 0;
v___x_1414_ = lean_box(0);
{
struct lean_results_1 _res = l_Lean_Meta_mkFreshExprMVar(v___x_1412_, v___x_1413_, v___x_1414_, v___y_1404_, v___y_1405_, v___y_1406_, v___y_1407_);
v___y_1415_ = _res.v0;
v___y_1416_ = _res.v1;
}
if (v___y_1416_ == 0)
{
lean_object* v___x_1417_; lean_object* v___x_1418_; lean_object* v___x_1419_; lean_object* v___x_1420_; lean_object* v___x_1421_; lean_object* v___y_1422_; uint8_t v___y_1423_; 
v___x_1417_ = l_Lean_Expr_mvarId_x21(v___y_1415_);
v___x_1418_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_generateEqLemmas_spec__9___closed__1));
v___x_1419_ = l_Lean_Name_append(v___y_1410_, v___x_1418_);
lean_inc(v___x_1391_);
v___x_1420_ = l_Lean_mkConst(v___x_1419_, v___x_1391_);
v___x_1421_ = l_Lean_mkAppN(v___x_1420_, v___x_1392_);
lean_inc(v___x_1417_);
{
struct lean_results_1 _res = l_Lean_MVarId_getType(v___x_1417_, v___y_1404_, v___y_1405_, v___y_1406_, v___y_1407_);
v___y_1422_ = _res.v0;
v___y_1423_ = _res.v1;
}
if (v___y_1423_ == 0)
{
uint8_t v___x_1424_; uint8_t v___x_1425_; lean_object* v___x_1426_; lean_object* v___y_1427_; uint8_t v___y_1428_; 
v___x_1424_ = 0;
v___x_1425_ = 1;
v___x_1426_ = ((lean_object*)(l___private_Lean_Elab_Coinductive_0__Lean_Elab_Command_rewriteGoalUsingEq___closed__0));
lean_inc(v___x_1417_);
{
struct lean_results_1 _res = l_Lean_MVarId_rewrite(v___x_1417_, v___y_1422_, v___x_1421_, v___x_1424_, v___x_1426_, v___y_1404_, v___y_1405_, v___y_1406_, v___y_1407_);
v___y_1427_ = _res.v0;
v___y_1428_ = _res.v1;
}
if (v___y_1428_ == 0)
{
lean_object* v_eNew_1429_; lean_object* v_eqProof_1430_; lean_object* v___y_1431_; uint8_t v___y_1432_; 
v_eNew_1429_ = lean_ctor_get(v___y_1427_, 0);
lean_inc_ref(v_eNew_1429_);
v_eqProof_1430_ = lean_ctor_get(v___y_1427_, 1);
lean_inc_ref(v_eqProof_1430_);
lean_dec(v___y_1427_);
{
struct lean_results_1 _res = l_Lean_MVarId_replaceTargetEq(v___x_1417_, v_eNew_1429_, v_eqProof_1430_, v___y_1404_, v___y_1405_, v___y_1406_, v___y_1407_);
v___y_1431_ = _res.v0;
v___y_1432_ = _res.v1;
}
if (v___y_1432_ == 0)
{
lean_object* v___x_1433_; lean_object* v___x_1434_; lean_object* v___x_1435_; lean_object* v___x_1436_; lean_object* v___y_1437_; uint8_t v___y_1438_; lean_object* v___y_1439_; uint8_t v___y_1440_; uint8_t v___x_1441_; lean_object* v___y_1442_; uint8_t v___y_1443_; 
v___x_1433_ = l_Lean_mkConst(v_name_1393_, v___x_1391_);
v___x_1434_ = l_Lean_mkAppN(v___x_1433_, v___x_1392_);
v___x_1435_ = l_Lean_mkAppN(v___x_1434_, v___x_1394_);
v___x_1436_ = l_Lean_mkAppN(v___x_1435_, v_fields_1400_);
{
struct lean_results_1 _res = l_Lean_MVarId_assign___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_generateCoinductiveConstructor_spec__3___redArg(v___y_1431_, v___x_1436_, v___y_1405_);
v___y_1437_ = _res.v0;
v___y_1438_ = _res.v1;
}
lean_dec(v___y_1437_);
{
struct lean_results_1 _res = l_Lean_instantiateMVars___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_generateCoinductiveConstructor_spec__4___redArg(v___y_1415_, v___y_1405_);
v___y_1439_ = _res.v0;
v___y_1440_ = _res.v1;
}
v___x_1441_ = 1;
{
struct lean_results_1 _res = l_Lean_Meta_mkLambdaFVars(v_fields_1400_, v___y_1439_, v___x_1424_, v___x_1425_, v___x_1424_, v___x_1425_, v___x_1441_, v___y_1404_, v___y_1405_, v___y_1406_, v___y_1407_);
v___y_1442_ = _res.v0;
v___y_1443_ = _res.v1;
}
if (v___y_1443_ == 0)
{
return l_Lean_Meta_mkLambdaFVars(v___x_1392_, v___y_1442_, v___x_1424_, v___x_1425_, v___x_1424_, v___x_1425_, v___x_1441_, v___y_1404_, v___y_1405_, v___y_1406_, v___y_1407_);
}
else
{
struct lean_results_1 _res = {v___y_1442_, v___y_1443_};
return _res;
}
}
else
{
uint8_t v_tag_1446_; 
lean_dec(v___y_1415_);
lean_dec(v_name_1393_);
lean_dec(v___x_1391_);
v_tag_1446_ = 1;
struct lean_results_1 _res = {v___y_1431_, v_tag_1446_};
return _res;
}
}
else
{
uint8_t v_tag_1447_; 
lean_dec(v___x_1417_);
lean_dec(v___y_1415_);
lean_dec(v_name_1393_);
lean_dec(v___x_1391_);
v_tag_1447_ = 1;
struct lean_results_1 _res = {v___y_1427_, v_tag_1447_};
return _res;
}
}
else
{
lean_dec_ref(v___x_1421_);
lean_dec(v___x_1417_);
lean_dec(v___y_1415_);
lean_dec(v_name_1393_);
lean_dec(v___x_1391_);
struct lean_results_1 _res = {v___y_1422_, v___y_1423_};
return _res;
}
}
else
{
lean_dec(v___y_1410_);
lean_dec(v_name_1393_);
lean_dec(v___x_1391_);
struct lean_results_1 _res = {v___y_1415_, v___y_1416_};
return _res;
}
}
v___jp_1448_:
{
lean_object* v_toCold_1450_; lean_object* v_options_1451_; lean_object* v_inheritedTraceOptions_1452_; uint8_t v_hasTrace_1453_; lean_object* v___x_1454_; lean_object* v___x_1455_; lean_object* v___x_1456_; lean_object* v___x_1457_; lean_object* v___x_1458_; lean_object* v___x_1459_; lean_object* v___x_1460_; lean_object* v___x_1461_; 
v_toCold_1450_ = lean_ctor_get(v___y_1406_, 0);
v_options_1451_ = lean_ctor_get(v_toCold_1450_, 2);
v_inheritedTraceOptions_1452_ = lean_ctor_get(v_toCold_1450_, 11);
v_hasTrace_1453_ = lean_ctor_get_uint8(v_options_1451_, sizeof(void*)*1);
v___x_1454_ = lean_array_get_size(v___y_1449_);
v___x_1455_ = lean_nat_add(v_numParams_1395_, v___x_1396_);
v___x_1456_ = l_Array_toSubarray___redArg(v___y_1449_, v___x_1455_, v___x_1454_);
v___x_1457_ = l_Lean_Elab_Command_removeFunctorPostfix(v_name_1397_);
lean_inc(v___x_1391_);
lean_inc(v___x_1457_);
v___x_1458_ = l_Lean_mkConst(v___x_1457_, v___x_1391_);
v___x_1459_ = l_Lean_mkAppN(v___x_1458_, v___x_1392_);
v___x_1460_ = l_Subarray_copy___redArg(v___x_1456_);
v___x_1461_ = l_Lean_mkAppN(v___x_1459_, v___x_1460_);
lean_dec_ref(v___x_1460_);
if (v_hasTrace_1453_ == 0)
{
lean_dec(v_cls_1398_);
v___y_1410_ = v___x_1457_;
v___y_1411_ = v___x_1461_;
goto v___jp_1409_;
}
else
{
lean_object* v___x_1462_; lean_object* v___x_1463_; uint8_t v___x_1464_; 
v___x_1462_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_generateEqLemmas_spec__9___closed__3));
lean_inc(v_cls_1398_);
v___x_1463_ = l_Lean_Name_append(v___x_1462_, v_cls_1398_);
v___x_1464_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_1452_, v_options_1451_, v___x_1463_);
lean_dec(v___x_1463_);
if (v___x_1464_ == 0)
{
lean_dec(v_cls_1398_);
v___y_1410_ = v___x_1457_;
v___y_1411_ = v___x_1461_;
goto v___jp_1409_;
}
else
{
lean_object* v___x_1465_; lean_object* v___x_1466_; lean_object* v___x_1467_; lean_object* v___x_1468_; lean_object* v___x_1469_; lean_object* v___x_1470_; lean_object* v___x_1471_; lean_object* v___y_1472_; uint8_t v___y_1473_; 
v___x_1465_ = lean_obj_once(&l___private_Lean_Elab_Coinductive_0__Lean_Elab_Command_generateCoinductiveConstructor___lam__1___closed__1, &l___private_Lean_Elab_Coinductive_0__Lean_Elab_Command_generateCoinductiveConstructor___lam__1___closed__1_once, _init_l___private_Lean_Elab_Coinductive_0__Lean_Elab_Command_generateCoinductiveConstructor___lam__1___closed__1);
lean_inc(v_name_1393_);
v___x_1466_ = l_Lean_MessageData_ofName(v_name_1393_);
v___x_1467_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1467_, 0, v___x_1465_);
lean_ctor_set(v___x_1467_, 1, v___x_1466_);
v___x_1468_ = lean_obj_once(&l___private_Lean_Elab_Coinductive_0__Lean_Elab_Command_generateCoinductiveConstructor___lam__1___closed__3, &l___private_Lean_Elab_Coinductive_0__Lean_Elab_Command_generateCoinductiveConstructor___lam__1___closed__3_once, _init_l___private_Lean_Elab_Coinductive_0__Lean_Elab_Command_generateCoinductiveConstructor___lam__1___closed__3);
v___x_1469_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1469_, 0, v___x_1467_);
lean_ctor_set(v___x_1469_, 1, v___x_1468_);
lean_inc_ref(v___x_1461_);
v___x_1470_ = l_Lean_MessageData_ofExpr(v___x_1461_);
v___x_1471_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1471_, 0, v___x_1469_);
lean_ctor_set(v___x_1471_, 1, v___x_1470_);
{
struct lean_results_1 _res = l_Lean_addTrace___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_generateCoinductiveConstructor_spec__5___redArg(v_cls_1398_, v___x_1471_, v___y_1404_, v___y_1405_, v___y_1406_, v___y_1407_);
v___y_1472_ = _res.v0;
v___y_1473_ = _res.v1;
}
if (v___y_1473_ == 0)
{
lean_dec(v___y_1472_);
v___y_1410_ = v___x_1457_;
v___y_1411_ = v___x_1461_;
goto v___jp_1409_;
}
else
{
uint8_t v_tag_1474_; 
lean_dec_ref(v___x_1461_);
lean_dec(v___x_1457_);
lean_dec(v_name_1393_);
lean_dec(v___x_1391_);
v_tag_1474_ = 1;
struct lean_results_1 _res = {v___y_1472_, v_tag_1474_};
return _res;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_Coinductive_0__Lean_Elab_Command_generateCoinductiveConstructor___lam__1___boxed(lean_object** _args){
lean_object* v___x_1479_ = _args[0];
lean_object* v___x_1480_ = _args[1];
lean_object* v_name_1481_ = _args[2];
lean_object* v___x_1482_ = _args[3];
lean_object* v_numParams_1483_ = _args[4];
lean_object* v___x_1484_ = _args[5];
lean_object* v_name_1485_ = _args[6];
lean_object* v_cls_1486_ = _args[7];
lean_object* v___x_1487_ = _args[8];
lean_object* v_fields_1488_ = _args[9];
lean_object* v_bodyExpr_1489_ = _args[10];
lean_object* v___y_1490_ = _args[11];
lean_object* v___y_1491_ = _args[12];
lean_object* v___y_1492_ = _args[13];
lean_object* v___y_1493_ = _args[14];
lean_object* v___y_1494_ = _args[15];
lean_object* v___y_1495_ = _args[16];
lean_object* v___y_1496_ = _args[17];
_start:
{
lean_object* v_res_1497_; 
{
struct lean_results_1 _res = l___private_Lean_Elab_Coinductive_0__Lean_Elab_Command_generateCoinductiveConstructor___lam__1(v___x_1479_, v___x_1480_, v_name_1481_, v___x_1482_, v_numParams_1483_, v___x_1484_, v_name_1485_, v_cls_1486_, v___x_1487_, v_fields_1488_, v_bodyExpr_1489_, v___y_1490_, v___y_1491_, v___y_1492_, v___y_1493_, v___y_1494_, v___y_1495_);
v_res_1497_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1497_, 0, _res.v0);
}
lean_dec(v___y_1495_);
lean_dec_ref(v___y_1494_);
lean_dec(v___y_1493_);
lean_dec_ref(v___y_1492_);
lean_dec(v___y_1491_);
lean_dec_ref(v___y_1490_);
lean_dec_ref(v_bodyExpr_1489_);
lean_dec_ref(v_fields_1488_);
lean_dec(v___x_1487_);
lean_dec(v___x_1484_);
lean_dec(v_numParams_1483_);
lean_dec_ref(v___x_1482_);
lean_dec_ref(v___x_1480_);
return v_res_1497_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_generateCoinductiveConstructor_spec__2(lean_object* v___x_1498_, size_t v_sz_1499_, size_t v_i_1500_, lean_object* v_bs_1501_){
_start:
{
uint8_t v___x_1502_; 
v___x_1502_ = lean_usize_dec_lt(v_i_1500_, v_sz_1499_);
if (v___x_1502_ == 0)
{
return v_bs_1501_;
}
else
{
lean_object* v_v_1503_; lean_object* v___x_1504_; lean_object* v_bs_x27_1505_; lean_object* v___x_1506_; size_t v___x_1507_; size_t v___x_1508_; lean_object* v___x_1509_; 
v_v_1503_ = lean_array_uget(v_bs_1501_, v_i_1500_);
v___x_1504_ = lean_unsigned_to_nat(0u);
v_bs_x27_1505_ = lean_array_uset(v_bs_1501_, v_i_1500_, v___x_1504_);
v___x_1506_ = l_Lean_mkAppN(v_v_1503_, v___x_1498_);
v___x_1507_ = ((size_t)1ULL);
v___x_1508_ = lean_usize_add(v_i_1500_, v___x_1507_);
v___x_1509_ = lean_array_uset(v_bs_x27_1505_, v_i_1500_, v___x_1506_);
v_i_1500_ = v___x_1508_;
v_bs_1501_ = v___x_1509_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_generateCoinductiveConstructor_spec__2___boxed(lean_object* v___x_1511_, lean_object* v_sz_1512_, lean_object* v_i_1513_, lean_object* v_bs_1514_){
_start:
{
size_t v_sz_boxed_1515_; size_t v_i_boxed_1516_; lean_object* v_res_1517_; 
v_sz_boxed_1515_ = lean_unbox_usize(v_sz_1512_);
lean_dec(v_sz_1512_);
v_i_boxed_1516_ = lean_unbox_usize(v_i_1513_);
lean_dec(v_i_1513_);
v_res_1517_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_generateCoinductiveConstructor_spec__2(v___x_1511_, v_sz_boxed_1515_, v_i_boxed_1516_, v_bs_1514_);
lean_dec_ref(v___x_1511_);
return v_res_1517_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_generateCoinductiveConstructor_spec__1(lean_object* v___x_1518_, size_t v_sz_1519_, size_t v_i_1520_, lean_object* v_bs_1521_){
_start:
{
uint8_t v___x_1522_; 
v___x_1522_ = lean_usize_dec_lt(v_i_1520_, v_sz_1519_);
if (v___x_1522_ == 0)
{
lean_dec(v___x_1518_);
return v_bs_1521_;
}
else
{
lean_object* v_v_1523_; lean_object* v___x_1524_; lean_object* v_bs_x27_1525_; lean_object* v___x_1526_; size_t v___x_1527_; size_t v___x_1528_; lean_object* v___x_1529_; 
v_v_1523_ = lean_array_uget(v_bs_1521_, v_i_1520_);
v___x_1524_ = lean_unsigned_to_nat(0u);
v_bs_x27_1525_ = lean_array_uset(v_bs_1521_, v_i_1520_, v___x_1524_);
lean_inc(v___x_1518_);
v___x_1526_ = l_Lean_mkConst(v_v_1523_, v___x_1518_);
v___x_1527_ = ((size_t)1ULL);
v___x_1528_ = lean_usize_add(v_i_1520_, v___x_1527_);
v___x_1529_ = lean_array_uset(v_bs_x27_1525_, v_i_1520_, v___x_1526_);
v_i_1520_ = v___x_1528_;
v_bs_1521_ = v___x_1529_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_generateCoinductiveConstructor_spec__1___boxed(lean_object* v___x_1531_, lean_object* v_sz_1532_, lean_object* v_i_1533_, lean_object* v_bs_1534_){
_start:
{
size_t v_sz_boxed_1535_; size_t v_i_boxed_1536_; lean_object* v_res_1537_; 
v_sz_boxed_1535_ = lean_unbox_usize(v_sz_1532_);
lean_dec(v_sz_1532_);
v_i_boxed_1536_ = lean_unbox_usize(v_i_1533_);
lean_dec(v_i_1533_);
v_res_1537_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_generateCoinductiveConstructor_spec__1(v___x_1531_, v_sz_boxed_1535_, v_i_boxed_1536_, v_bs_1534_);
return v_res_1537_;
}
}
static lean_object* _init_l___private_Lean_Elab_Coinductive_0__Lean_Elab_Command_generateCoinductiveConstructor___lam__2___closed__1(void){
_start:
{
lean_object* v___x_1539_; lean_object* v___x_1540_; 
v___x_1539_ = ((lean_object*)(l___private_Lean_Elab_Coinductive_0__Lean_Elab_Command_generateCoinductiveConstructor___lam__2___closed__0));
v___x_1540_ = l_Lean_stringToMessageData(v___x_1539_);
return v___x_1540_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Coinductive_0__Lean_Elab_Command_generateCoinductiveConstructor___lam__2(lean_object* v___x_1541_, lean_object* v_numParams_1542_, lean_object* v___x_1543_, lean_object* v___x_1544_, size_t v___x_1545_, lean_object* v_name_1546_, lean_object* v___x_1547_, lean_object* v_name_1548_, lean_object* v_cls_1549_, lean_object* v_levelParams_1550_, lean_object* v_ctorSyntax_1551_, lean_object* v___f_1552_, lean_object* v_args_1553_, lean_object* v_body_1554_, lean_object* v___y_1555_, lean_object* v___y_1556_, lean_object* v___y_1557_, lean_object* v___y_1558_, lean_object* v___y_1559_, lean_object* v___y_1560_){
_start:
{
lean_object* v___x_1562_; lean_object* v___x_1563_; lean_object* v___x_1564_; size_t v_sz_1565_; lean_object* v___x_1566_; size_t v_sz_1567_; lean_object* v___x_1568_; lean_object* v___f_1569_; lean_object* v___x_1570_; lean_object* v___x_1571_; uint8_t v___x_1572_; lean_object* v___y_1573_; uint8_t v___y_1574_; 
lean_inc_n(v_numParams_1542_, 2);
lean_inc(v___x_1541_);
v___x_1562_ = l_Array_extract___redArg(v_args_1553_, v___x_1541_, v_numParams_1542_);
v___x_1563_ = lean_array_get_size(v_args_1553_);
v___x_1564_ = l_Array_toSubarray___redArg(v_args_1553_, v_numParams_1542_, v___x_1563_);
v_sz_1565_ = lean_array_size(v___x_1543_);
lean_inc(v___x_1544_);
v___x_1566_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_generateCoinductiveConstructor_spec__1(v___x_1544_, v_sz_1565_, v___x_1545_, v___x_1543_);
v_sz_1567_ = lean_array_size(v___x_1566_);
v___x_1568_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_generateCoinductiveConstructor_spec__2(v___x_1562_, v_sz_1567_, v___x_1545_, v___x_1566_);
lean_inc(v_cls_1549_);
lean_inc_ref(v___x_1568_);
lean_inc(v_name_1546_);
v___f_1569_ = lean_alloc_closure((void*)(l___private_Lean_Elab_Coinductive_0__Lean_Elab_Command_generateCoinductiveConstructor___lam__1___boxed), 18, 9);
lean_closure_set(v___f_1569_, 0, v___x_1544_);
lean_closure_set(v___f_1569_, 1, v___x_1562_);
lean_closure_set(v___f_1569_, 2, v_name_1546_);
lean_closure_set(v___f_1569_, 3, v___x_1568_);
lean_closure_set(v___f_1569_, 4, v_numParams_1542_);
lean_closure_set(v___f_1569_, 5, v___x_1547_);
lean_closure_set(v___f_1569_, 6, v_name_1548_);
lean_closure_set(v___f_1569_, 7, v_cls_1549_);
lean_closure_set(v___f_1569_, 8, v___x_1541_);
v___x_1570_ = l_Subarray_copy___redArg(v___x_1564_);
v___x_1571_ = l_Lean_Expr_replaceFVars(v_body_1554_, v___x_1570_, v___x_1568_);
lean_dec_ref(v___x_1568_);
lean_dec_ref(v___x_1570_);
v___x_1572_ = 0;
{
struct lean_results_1 _res = l_Lean_Meta_forallTelescope___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_generateCoinductiveConstructor_spec__6___redArg(v___x_1571_, v___f_1569_, v___x_1572_, v___y_1555_, v___y_1556_, v___y_1557_, v___y_1558_, v___y_1559_, v___y_1560_);
v___y_1573_ = _res.v0;
v___y_1574_ = _res.v1;
}
if (v___y_1574_ == 0)
{
lean_object* v___x_1575_; 
lean_inc(v___y_1573_);
v___x_1575_ = lean_infer_type(v___y_1573_, v___y_1557_, v___y_1558_, v___y_1559_, v___y_1560_);
if (lean_ptr_tag(v___x_1575_) == 0)
{
lean_object* v_a_1576_; lean_object* v___x_1578_; uint8_t v_isShared_1579_; uint8_t v_isSharedCheck_1611_; 
v_a_1576_ = lean_ctor_get(v___x_1575_, 0);
v_isSharedCheck_1611_ = !lean_is_exclusive(v___x_1575_);
if (v_isSharedCheck_1611_ == 0)
{
v___x_1578_ = v___x_1575_;
v_isShared_1579_ = v_isSharedCheck_1611_;
goto v_resetjp_1577_;
}
else
{
lean_inc(v_a_1576_);
lean_dec(v___x_1575_);
v___x_1578_ = lean_box(0);
v_isShared_1579_ = v_isSharedCheck_1611_;
goto v_resetjp_1577_;
}
v_resetjp_1577_:
{
lean_object* v___y_1581_; lean_object* v___y_1582_; lean_object* v___y_1583_; lean_object* v___y_1584_; lean_object* v___y_1585_; lean_object* v___y_1586_; lean_object* v___x_1601_; 
lean_inc(v___y_1560_);
lean_inc_ref(v___y_1559_);
lean_inc(v___y_1558_);
lean_inc_ref(v___y_1557_);
lean_inc(v___y_1556_);
lean_inc_ref(v___y_1555_);
v___x_1601_ = lean_apply_7(v___f_1552_, v___y_1555_, v___y_1556_, v___y_1557_, v___y_1558_, v___y_1559_, v___y_1560_, lean_box(0));
if (lean_ptr_tag(v___x_1601_) == 0)
{
lean_object* v_a_1602_; uint8_t v___x_1603_; 
v_a_1602_ = lean_ctor_get(v___x_1601_, 0);
lean_inc(v_a_1602_);
lean_dec_ref_known(v___x_1601_, 1);
v___x_1603_ = lean_unbox(v_a_1602_);
lean_dec(v_a_1602_);
if (v___x_1603_ == 0)
{
lean_dec(v_cls_1549_);
v___y_1581_ = v___y_1555_;
v___y_1582_ = v___y_1556_;
v___y_1583_ = v___y_1557_;
v___y_1584_ = v___y_1558_;
v___y_1585_ = v___y_1559_;
v___y_1586_ = v___y_1560_;
goto v___jp_1580_;
}
else
{
lean_object* v___x_1604_; lean_object* v___x_1605_; lean_object* v___x_1606_; lean_object* v___y_1607_; uint8_t v___y_1608_; 
v___x_1604_ = lean_obj_once(&l___private_Lean_Elab_Coinductive_0__Lean_Elab_Command_generateCoinductiveConstructor___lam__2___closed__1, &l___private_Lean_Elab_Coinductive_0__Lean_Elab_Command_generateCoinductiveConstructor___lam__2___closed__1_once, _init_l___private_Lean_Elab_Coinductive_0__Lean_Elab_Command_generateCoinductiveConstructor___lam__2___closed__1);
lean_inc(v_a_1576_);
v___x_1605_ = l_Lean_MessageData_ofExpr(v_a_1576_);
v___x_1606_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1606_, 0, v___x_1604_);
lean_ctor_set(v___x_1606_, 1, v___x_1605_);
{
struct lean_results_1 _res = l_Lean_addTrace___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_generateCoinductiveConstructor_spec__5___redArg(v_cls_1549_, v___x_1606_, v___y_1557_, v___y_1558_, v___y_1559_, v___y_1560_);
v___y_1607_ = _res.v0;
v___y_1608_ = _res.v1;
}
if (v___y_1608_ == 0)
{
lean_dec(v___y_1607_);
v___y_1581_ = v___y_1555_;
v___y_1582_ = v___y_1556_;
v___y_1583_ = v___y_1557_;
v___y_1584_ = v___y_1558_;
v___y_1585_ = v___y_1559_;
v___y_1586_ = v___y_1560_;
goto v___jp_1580_;
}
else
{
lean_del_object(v___x_1578_);
lean_dec(v_a_1576_);
lean_dec(v___y_1573_);
lean_dec(v_ctorSyntax_1551_);
lean_dec(v_levelParams_1550_);
lean_dec(v_name_1546_);
struct lean_results_1 _res = {v___y_1607_, v___y_1608_};
return _res;
}
}
}
else
{
lean_object* v_a_1609_; uint8_t v_tag_1610_; 
lean_del_object(v___x_1578_);
lean_dec(v_a_1576_);
lean_dec(v___y_1573_);
lean_dec(v_ctorSyntax_1551_);
lean_dec(v_levelParams_1550_);
lean_dec(v_cls_1549_);
lean_dec(v_name_1546_);
v_a_1609_ = lean_ctor_get(v___x_1601_, 0);
lean_inc(v_a_1609_);
lean_dec_ref_known(v___x_1601_, 1);
v_tag_1610_ = 1;
struct lean_results_1 _res = {v_a_1609_, v_tag_1610_};
return _res;
}
v___jp_1580_:
{
lean_object* v___x_1587_; lean_object* v___x_1588_; lean_object* v___y_1589_; uint8_t v___y_1590_; lean_object* v___x_1592_; 
v___x_1587_ = l_Lean_Elab_Command_removeFunctorPostfixInCtor(v_name_1546_);
v___x_1588_ = lean_box(0);
lean_inc(v___y_1573_);
{
struct lean_results_1 _res = l_Lean_mkDefinitionValInferringUnsafe___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_generateCoinductiveConstructor_spec__7___redArg(v___x_1587_, v_levelParams_1550_, v_a_1576_, v___y_1573_, v___x_1588_, v___y_1586_);
v___y_1589_ = _res.v0;
v___y_1590_ = _res.v1;
}
if (v_isShared_1579_ == 0)
{
lean_ctor_set_tag(v___x_1578_, 1);
lean_ctor_set(v___x_1578_, 0, v___y_1589_);
v___x_1592_ = v___x_1578_;
goto v_reusejp_1591_;
}
else
{
lean_object* v_reuseFailAlloc_1600_; 
v_reuseFailAlloc_1600_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1600_, 0, v___y_1589_);
v___x_1592_ = v_reuseFailAlloc_1600_;
goto v_reusejp_1591_;
}
v_reusejp_1591_:
{
lean_object* v___y_1593_; uint8_t v___y_1594_; 
{
struct lean_results_1 _res = l_Lean_addDecl(v___x_1592_, v___x_1572_, v___y_1585_, v___y_1586_);
v___y_1593_ = _res.v0;
v___y_1594_ = _res.v1;
}
if (v___y_1594_ == 0)
{
lean_object* v___x_1595_; lean_object* v___x_1596_; uint8_t v___x_1597_; 
lean_dec(v___y_1593_);
v___x_1595_ = lean_box(0);
v___x_1596_ = lean_box(0);
v___x_1597_ = 1;
return l_Lean_Elab_Term_addTermInfo_x27(v_ctorSyntax_1551_, v___y_1573_, v___x_1595_, v___x_1595_, v___x_1596_, v___x_1597_, v___x_1572_, v___y_1581_, v___y_1582_, v___y_1583_, v___y_1584_, v___y_1585_, v___y_1586_);
}
else
{
lean_dec(v___y_1573_);
lean_dec(v_ctorSyntax_1551_);
struct lean_results_1 _res = {v___y_1593_, v___y_1594_};
return _res;
}
}
}
}
}
else
{
lean_object* v_a_1612_; uint8_t v_tag_1613_; 
lean_dec(v___y_1573_);
lean_dec_ref(v___f_1552_);
lean_dec(v_ctorSyntax_1551_);
lean_dec(v_levelParams_1550_);
lean_dec(v_cls_1549_);
lean_dec(v_name_1546_);
v_a_1612_ = lean_ctor_get(v___x_1575_, 0);
lean_inc(v_a_1612_);
lean_dec_ref_known(v___x_1575_, 1);
v_tag_1613_ = 1;
struct lean_results_1 _res = {v_a_1612_, v_tag_1613_};
return _res;
}
}
else
{
uint8_t v_tag_1614_; 
lean_dec_ref(v___f_1552_);
lean_dec(v_ctorSyntax_1551_);
lean_dec(v_levelParams_1550_);
lean_dec(v_cls_1549_);
lean_dec(v_name_1546_);
v_tag_1614_ = 1;
struct lean_results_1 _res = {v___y_1573_, v_tag_1614_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_Coinductive_0__Lean_Elab_Command_generateCoinductiveConstructor___lam__2___boxed(lean_object** _args){
lean_object* v___x_1615_ = _args[0];
lean_object* v_numParams_1616_ = _args[1];
lean_object* v___x_1617_ = _args[2];
lean_object* v___x_1618_ = _args[3];
lean_object* v___x_1619_ = _args[4];
lean_object* v_name_1620_ = _args[5];
lean_object* v___x_1621_ = _args[6];
lean_object* v_name_1622_ = _args[7];
lean_object* v_cls_1623_ = _args[8];
lean_object* v_levelParams_1624_ = _args[9];
lean_object* v_ctorSyntax_1625_ = _args[10];
lean_object* v___f_1626_ = _args[11];
lean_object* v_args_1627_ = _args[12];
lean_object* v_body_1628_ = _args[13];
lean_object* v___y_1629_ = _args[14];
lean_object* v___y_1630_ = _args[15];
lean_object* v___y_1631_ = _args[16];
lean_object* v___y_1632_ = _args[17];
lean_object* v___y_1633_ = _args[18];
lean_object* v___y_1634_ = _args[19];
lean_object* v___y_1635_ = _args[20];
_start:
{
size_t v___x_7758__boxed_1636_; lean_object* v_res_1637_; 
v___x_7758__boxed_1636_ = lean_unbox_usize(v___x_1619_);
lean_dec(v___x_1619_);
{
struct lean_results_1 _res = l___private_Lean_Elab_Coinductive_0__Lean_Elab_Command_generateCoinductiveConstructor___lam__2(v___x_1615_, v_numParams_1616_, v___x_1617_, v___x_1618_, v___x_7758__boxed_1636_, v_name_1620_, v___x_1621_, v_name_1622_, v_cls_1623_, v_levelParams_1624_, v_ctorSyntax_1625_, v___f_1626_, v_args_1627_, v_body_1628_, v___y_1629_, v___y_1630_, v___y_1631_, v___y_1632_, v___y_1633_, v___y_1634_);
v_res_1637_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1637_, 0, _res.v0);
}
lean_dec(v___y_1634_);
lean_dec_ref(v___y_1633_);
lean_dec(v___y_1632_);
lean_dec_ref(v___y_1631_);
lean_dec(v___y_1630_);
lean_dec_ref(v___y_1629_);
lean_dec_ref(v_body_1628_);
return v_res_1637_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_generateCoinductiveConstructor_spec__0(size_t v_sz_1638_, size_t v_i_1639_, lean_object* v_bs_1640_){
_start:
{
uint8_t v___x_1641_; 
v___x_1641_ = lean_usize_dec_lt(v_i_1639_, v_sz_1638_);
if (v___x_1641_ == 0)
{
return v_bs_1640_;
}
else
{
lean_object* v_v_1642_; lean_object* v_toConstantVal_1643_; lean_object* v_name_1644_; lean_object* v___x_1645_; lean_object* v_bs_x27_1646_; lean_object* v___x_1647_; size_t v___x_1648_; size_t v___x_1649_; lean_object* v___x_1650_; 
v_v_1642_ = lean_array_uget_borrowed(v_bs_1640_, v_i_1639_);
v_toConstantVal_1643_ = lean_ctor_get(v_v_1642_, 0);
v_name_1644_ = lean_ctor_get(v_toConstantVal_1643_, 0);
lean_inc(v_name_1644_);
v___x_1645_ = lean_unsigned_to_nat(0u);
v_bs_x27_1646_ = lean_array_uset(v_bs_1640_, v_i_1639_, v___x_1645_);
v___x_1647_ = l_Lean_Elab_Command_removeFunctorPostfix(v_name_1644_);
v___x_1648_ = ((size_t)1ULL);
v___x_1649_ = lean_usize_add(v_i_1639_, v___x_1648_);
v___x_1650_ = lean_array_uset(v_bs_x27_1646_, v_i_1639_, v___x_1647_);
v_i_1639_ = v___x_1649_;
v_bs_1640_ = v___x_1650_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_generateCoinductiveConstructor_spec__0___boxed(lean_object* v_sz_1652_, lean_object* v_i_1653_, lean_object* v_bs_1654_){
_start:
{
size_t v_sz_boxed_1655_; size_t v_i_boxed_1656_; lean_object* v_res_1657_; 
v_sz_boxed_1655_ = lean_unbox_usize(v_sz_1652_);
lean_dec(v_sz_1652_);
v_i_boxed_1656_ = lean_unbox_usize(v_i_1653_);
lean_dec(v_i_1653_);
v_res_1657_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_generateCoinductiveConstructor_spec__0(v_sz_boxed_1655_, v_i_boxed_1656_, v_bs_1654_);
return v_res_1657_;
}
}
static lean_object* _init_l___private_Lean_Elab_Coinductive_0__Lean_Elab_Command_generateCoinductiveConstructor___closed__2(void){
_start:
{
lean_object* v___x_1661_; lean_object* v___x_1662_; 
v___x_1661_ = ((lean_object*)(l___private_Lean_Elab_Coinductive_0__Lean_Elab_Command_generateCoinductiveConstructor___closed__1));
v___x_1662_ = l_Lean_stringToMessageData(v___x_1661_);
return v___x_1662_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Coinductive_0__Lean_Elab_Command_generateCoinductiveConstructor(lean_object* v_infos_1665_, lean_object* v_ctorSyntax_1666_, lean_object* v_numParams_1667_, lean_object* v_name_1668_, lean_object* v_ctor_1669_, lean_object* v_a_1670_, lean_object* v_a_1671_, lean_object* v_a_1672_, lean_object* v_a_1673_, lean_object* v_a_1674_, lean_object* v_a_1675_){
_start:
{
lean_object* v___x_1677_; lean_object* v_cls_1678_; lean_object* v___f_1679_; lean_object* v___y_1681_; lean_object* v___y_1682_; lean_object* v___y_1683_; lean_object* v___y_1684_; lean_object* v___y_1685_; lean_object* v___y_1686_; lean_object* v___y_1708_; uint8_t v___y_1709_; uint8_t v___x_1710_; 
v___x_1677_ = l_Lean_instInhabitedInductiveVal_default;
v_cls_1678_ = ((lean_object*)(l___private_Lean_Elab_Coinductive_0__Lean_Elab_Command_initFn___closed__2_00___x40_Lean_Elab_Coinductive_793488904____hygCtx___hyg_2_));
v___f_1679_ = ((lean_object*)(l___private_Lean_Elab_Coinductive_0__Lean_Elab_Command_generateCoinductiveConstructor___closed__0));
{
struct lean_results_1 _res = l___private_Lean_Elab_Coinductive_0__Lean_Elab_Command_generateCoinductiveConstructor___lam__0(v_cls_1678_, v_a_1670_, v_a_1671_, v_a_1672_, v_a_1673_, v_a_1674_, v_a_1675_);
v___y_1708_ = _res.v0;
v___y_1709_ = _res.v1;
}
v___x_1710_ = lean_unbox(v___y_1708_);
lean_dec(v___y_1708_);
if (v___x_1710_ == 0)
{
v___y_1681_ = v_a_1670_;
v___y_1682_ = v_a_1671_;
v___y_1683_ = v_a_1672_;
v___y_1684_ = v_a_1673_;
v___y_1685_ = v_a_1674_;
v___y_1686_ = v_a_1675_;
goto v___jp_1680_;
}
else
{
lean_object* v_toConstantVal_1711_; lean_object* v_name_1712_; lean_object* v___x_1713_; lean_object* v___x_1714_; lean_object* v___x_1715_; lean_object* v___x_1716_; lean_object* v___y_1717_; uint8_t v___y_1718_; 
v_toConstantVal_1711_ = lean_ctor_get(v_ctor_1669_, 0);
v_name_1712_ = lean_ctor_get(v_toConstantVal_1711_, 0);
v___x_1713_ = lean_obj_once(&l___private_Lean_Elab_Coinductive_0__Lean_Elab_Command_generateCoinductiveConstructor___closed__2, &l___private_Lean_Elab_Coinductive_0__Lean_Elab_Command_generateCoinductiveConstructor___closed__2_once, _init_l___private_Lean_Elab_Coinductive_0__Lean_Elab_Command_generateCoinductiveConstructor___closed__2);
lean_inc(v_name_1712_);
v___x_1714_ = l_Lean_Elab_Command_removeFunctorPostfixInCtor(v_name_1712_);
v___x_1715_ = l_Lean_MessageData_ofName(v___x_1714_);
v___x_1716_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1716_, 0, v___x_1713_);
lean_ctor_set(v___x_1716_, 1, v___x_1715_);
{
struct lean_results_1 _res = l_Lean_addTrace___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_generateCoinductiveConstructor_spec__5___redArg(v_cls_1678_, v___x_1716_, v_a_1672_, v_a_1673_, v_a_1674_, v_a_1675_);
v___y_1717_ = _res.v0;
v___y_1718_ = _res.v1;
}
if (v___y_1718_ == 0)
{
lean_dec(v___y_1717_);
v___y_1681_ = v_a_1670_;
v___y_1682_ = v_a_1671_;
v___y_1683_ = v_a_1672_;
v___y_1684_ = v_a_1673_;
v___y_1685_ = v_a_1674_;
v___y_1686_ = v_a_1675_;
goto v___jp_1680_;
}
else
{
lean_dec_ref(v_ctor_1669_);
lean_dec(v_name_1668_);
lean_dec(v_numParams_1667_);
lean_dec(v_ctorSyntax_1666_);
lean_dec_ref(v_infos_1665_);
struct lean_results_1 _res = {v___y_1717_, v___y_1718_};
return _res;
}
}
v___jp_1680_:
{
lean_object* v___x_1687_; lean_object* v___x_1688_; lean_object* v_toConstantVal_1689_; lean_object* v_toConstantVal_1690_; lean_object* v_levelParams_1691_; lean_object* v_name_1692_; lean_object* v_levelParams_1693_; lean_object* v_type_1694_; lean_object* v___x_1695_; size_t v_sz_1696_; size_t v___x_1697_; lean_object* v___x_1698_; lean_object* v___x_1699_; lean_object* v___x_1700_; lean_object* v___x_1701_; lean_object* v___f_1702_; lean_object* v___x_1703_; lean_object* v___x_1704_; uint8_t v___x_1705_; 
v___x_1687_ = lean_unsigned_to_nat(0u);
v___x_1688_ = lean_array_get_borrowed(v___x_1677_, v_infos_1665_, v___x_1687_);
v_toConstantVal_1689_ = lean_ctor_get(v___x_1688_, 0);
v_toConstantVal_1690_ = lean_ctor_get(v_ctor_1669_, 0);
lean_inc_ref(v_toConstantVal_1690_);
lean_dec_ref(v_ctor_1669_);
v_levelParams_1691_ = lean_ctor_get(v_toConstantVal_1689_, 1);
lean_inc(v_levelParams_1691_);
v_name_1692_ = lean_ctor_get(v_toConstantVal_1690_, 0);
lean_inc(v_name_1692_);
v_levelParams_1693_ = lean_ctor_get(v_toConstantVal_1690_, 1);
lean_inc(v_levelParams_1693_);
v_type_1694_ = lean_ctor_get(v_toConstantVal_1690_, 2);
lean_inc_ref(v_type_1694_);
lean_dec_ref(v_toConstantVal_1690_);
v___x_1695_ = lean_array_get_size(v_infos_1665_);
v_sz_1696_ = lean_array_size(v_infos_1665_);
v___x_1697_ = ((size_t)0ULL);
v___x_1698_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_generateCoinductiveConstructor_spec__0(v_sz_1696_, v___x_1697_, v_infos_1665_);
v___x_1699_ = lean_box(0);
v___x_1700_ = l_List_mapTR_loop___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_generateEqLemmas_spec__0(v_levelParams_1691_, v___x_1699_);
v___x_1701_ = ((lean_object*)(l___private_Lean_Elab_Coinductive_0__Lean_Elab_Command_generateCoinductiveConstructor___boxed__const__1));
lean_inc(v_numParams_1667_);
v___f_1702_ = lean_alloc_closure((void*)(l___private_Lean_Elab_Coinductive_0__Lean_Elab_Command_generateCoinductiveConstructor___lam__2___boxed), 21, 12);
lean_closure_set(v___f_1702_, 0, v___x_1687_);
lean_closure_set(v___f_1702_, 1, v_numParams_1667_);
lean_closure_set(v___f_1702_, 2, v___x_1698_);
lean_closure_set(v___f_1702_, 3, v___x_1700_);
lean_closure_set(v___f_1702_, 4, v___x_1701_);
lean_closure_set(v___f_1702_, 5, v_name_1692_);
lean_closure_set(v___f_1702_, 6, v___x_1695_);
lean_closure_set(v___f_1702_, 7, v_name_1668_);
lean_closure_set(v___f_1702_, 8, v_cls_1678_);
lean_closure_set(v___f_1702_, 9, v_levelParams_1693_);
lean_closure_set(v___f_1702_, 10, v_ctorSyntax_1666_);
lean_closure_set(v___f_1702_, 11, v___f_1679_);
v___x_1703_ = lean_nat_add(v_numParams_1667_, v___x_1695_);
lean_dec(v_numParams_1667_);
v___x_1704_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1704_, 0, v___x_1703_);
v___x_1705_ = 0;
return l_Lean_Meta_forallBoundedTelescope___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_generateCoinductiveConstructor_spec__8___redArg(v_type_1694_, v___x_1704_, v___f_1702_, v___x_1705_, v___x_1705_, v___y_1681_, v___y_1682_, v___y_1683_, v___y_1684_, v___y_1685_, v___y_1686_);
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_Coinductive_0__Lean_Elab_Command_generateCoinductiveConstructor___boxed(lean_object* v_infos_1719_, lean_object* v_ctorSyntax_1720_, lean_object* v_numParams_1721_, lean_object* v_name_1722_, lean_object* v_ctor_1723_, lean_object* v_a_1724_, lean_object* v_a_1725_, lean_object* v_a_1726_, lean_object* v_a_1727_, lean_object* v_a_1728_, lean_object* v_a_1729_, lean_object* v_a_1730_){
_start:
{
lean_object* v_res_1731_; 
{
struct lean_results_1 _res = l___private_Lean_Elab_Coinductive_0__Lean_Elab_Command_generateCoinductiveConstructor(v_infos_1719_, v_ctorSyntax_1720_, v_numParams_1721_, v_name_1722_, v_ctor_1723_, v_a_1724_, v_a_1725_, v_a_1726_, v_a_1727_, v_a_1728_, v_a_1729_);
v_res_1731_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1731_, 0, _res.v0);
}
lean_dec(v_a_1729_);
lean_dec_ref(v_a_1728_);
lean_dec(v_a_1727_);
lean_dec_ref(v_a_1726_);
lean_dec(v_a_1725_);
lean_dec_ref(v_a_1724_);
return v_res_1731_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_assign___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_generateCoinductiveConstructor_spec__3(lean_object* v_mvarId_1732_, lean_object* v_val_1733_, lean_object* v___y_1734_, lean_object* v___y_1735_, lean_object* v___y_1736_, lean_object* v___y_1737_, lean_object* v___y_1738_, lean_object* v___y_1739_){
_start:
{
return l_Lean_MVarId_assign___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_generateCoinductiveConstructor_spec__3___redArg(v_mvarId_1732_, v_val_1733_, v___y_1737_);
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_assign___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_generateCoinductiveConstructor_spec__3___boxed(lean_object* v_mvarId_1743_, lean_object* v_val_1744_, lean_object* v___y_1745_, lean_object* v___y_1746_, lean_object* v___y_1747_, lean_object* v___y_1748_, lean_object* v___y_1749_, lean_object* v___y_1750_, lean_object* v___y_1751_){
_start:
{
lean_object* v_res_1752_; 
{
struct lean_results_1 _res = l_Lean_MVarId_assign___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_generateCoinductiveConstructor_spec__3(v_mvarId_1743_, v_val_1744_, v___y_1745_, v___y_1746_, v___y_1747_, v___y_1748_, v___y_1749_, v___y_1750_);
v_res_1752_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1752_, 0, _res.v0);
}
lean_dec(v___y_1750_);
lean_dec_ref(v___y_1749_);
lean_dec(v___y_1748_);
lean_dec_ref(v___y_1747_);
lean_dec(v___y_1746_);
lean_dec_ref(v___y_1745_);
return v_res_1752_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_addTrace___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_generateCoinductiveConstructor_spec__5(lean_object* v_cls_1753_, lean_object* v_msg_1754_, lean_object* v___y_1755_, lean_object* v___y_1756_, lean_object* v___y_1757_, lean_object* v___y_1758_, lean_object* v___y_1759_, lean_object* v___y_1760_){
_start:
{
return l_Lean_addTrace___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_generateCoinductiveConstructor_spec__5___redArg(v_cls_1753_, v_msg_1754_, v___y_1757_, v___y_1758_, v___y_1759_, v___y_1760_);
}
}
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_generateCoinductiveConstructor_spec__5___boxed(lean_object* v_cls_1764_, lean_object* v_msg_1765_, lean_object* v___y_1766_, lean_object* v___y_1767_, lean_object* v___y_1768_, lean_object* v___y_1769_, lean_object* v___y_1770_, lean_object* v___y_1771_, lean_object* v___y_1772_){
_start:
{
lean_object* v_res_1773_; 
{
struct lean_results_1 _res = l_Lean_addTrace___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_generateCoinductiveConstructor_spec__5(v_cls_1764_, v_msg_1765_, v___y_1766_, v___y_1767_, v___y_1768_, v___y_1769_, v___y_1770_, v___y_1771_);
v_res_1773_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1773_, 0, _res.v0);
}
lean_dec(v___y_1771_);
lean_dec_ref(v___y_1770_);
lean_dec(v___y_1769_);
lean_dec_ref(v___y_1768_);
lean_dec(v___y_1767_);
lean_dec_ref(v___y_1766_);
return v_res_1773_;
}
}
static lean_object* _init_l_panic___at___00Lean_getConstInfoCtor___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_generateCoinductiveConstructors_spec__0_spec__1___closed__0(void){
_start:
{
lean_object* v___x_1774_; 
v___x_1774_ = l_instMonadEIO___redArg();
return v___x_1774_;
}
}
LEAN_EXPORT struct lean_results_1 l_panic___at___00Lean_getConstInfoCtor___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_generateCoinductiveConstructors_spec__0_spec__1(lean_object* v_msg_1781_, lean_object* v___y_1782_, lean_object* v___y_1783_, lean_object* v___y_1784_, lean_object* v___y_1785_, lean_object* v___y_1786_, lean_object* v___y_1787_){
_start:
{
lean_object* v___x_1789_; lean_object* v___x_1790_; lean_object* v_toApplicative_1791_; lean_object* v___x_1793_; uint8_t v_isShared_1794_; uint8_t v_isSharedCheck_1882_; 
v___x_1789_ = lean_obj_once(&l_panic___at___00Lean_getConstInfoCtor___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_generateCoinductiveConstructors_spec__0_spec__1___closed__0, &l_panic___at___00Lean_getConstInfoCtor___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_generateCoinductiveConstructors_spec__0_spec__1___closed__0_once, _init_l_panic___at___00Lean_getConstInfoCtor___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_generateCoinductiveConstructors_spec__0_spec__1___closed__0);
v___x_1790_ = l_StateRefT_x27_instMonad___redArg(v___x_1789_);
v_toApplicative_1791_ = lean_ctor_get(v___x_1790_, 0);
v_isSharedCheck_1882_ = !lean_is_exclusive(v___x_1790_);
if (v_isSharedCheck_1882_ == 0)
{
lean_object* v_unused_1883_; 
v_unused_1883_ = lean_ctor_get(v___x_1790_, 1);
lean_dec(v_unused_1883_);
v___x_1793_ = v___x_1790_;
v_isShared_1794_ = v_isSharedCheck_1882_;
goto v_resetjp_1792_;
}
else
{
lean_inc(v_toApplicative_1791_);
lean_dec(v___x_1790_);
v___x_1793_ = lean_box(0);
v_isShared_1794_ = v_isSharedCheck_1882_;
goto v_resetjp_1792_;
}
v_resetjp_1792_:
{
lean_object* v_toFunctor_1795_; lean_object* v_toSeq_1796_; lean_object* v_toSeqLeft_1797_; lean_object* v_toSeqRight_1798_; lean_object* v___x_1800_; uint8_t v_isShared_1801_; uint8_t v_isSharedCheck_1880_; 
v_toFunctor_1795_ = lean_ctor_get(v_toApplicative_1791_, 0);
v_toSeq_1796_ = lean_ctor_get(v_toApplicative_1791_, 2);
v_toSeqLeft_1797_ = lean_ctor_get(v_toApplicative_1791_, 3);
v_toSeqRight_1798_ = lean_ctor_get(v_toApplicative_1791_, 4);
v_isSharedCheck_1880_ = !lean_is_exclusive(v_toApplicative_1791_);
if (v_isSharedCheck_1880_ == 0)
{
lean_object* v_unused_1881_; 
v_unused_1881_ = lean_ctor_get(v_toApplicative_1791_, 1);
lean_dec(v_unused_1881_);
v___x_1800_ = v_toApplicative_1791_;
v_isShared_1801_ = v_isSharedCheck_1880_;
goto v_resetjp_1799_;
}
else
{
lean_inc(v_toSeqRight_1798_);
lean_inc(v_toSeqLeft_1797_);
lean_inc(v_toSeq_1796_);
lean_inc(v_toFunctor_1795_);
lean_dec(v_toApplicative_1791_);
v___x_1800_ = lean_box(0);
v_isShared_1801_ = v_isSharedCheck_1880_;
goto v_resetjp_1799_;
}
v_resetjp_1799_:
{
lean_object* v___f_1802_; lean_object* v___f_1803_; lean_object* v___f_1804_; lean_object* v___f_1805_; lean_object* v___x_1806_; lean_object* v___f_1807_; lean_object* v___f_1808_; lean_object* v___f_1809_; lean_object* v___x_1811_; 
v___f_1802_ = ((lean_object*)(l_panic___at___00Lean_getConstInfoCtor___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_generateCoinductiveConstructors_spec__0_spec__1___closed__1));
v___f_1803_ = ((lean_object*)(l_panic___at___00Lean_getConstInfoCtor___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_generateCoinductiveConstructors_spec__0_spec__1___closed__2));
lean_inc_ref(v_toFunctor_1795_);
v___f_1804_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__0), 6, 1);
lean_closure_set(v___f_1804_, 0, v_toFunctor_1795_);
v___f_1805_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_1805_, 0, v_toFunctor_1795_);
v___x_1806_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1806_, 0, v___f_1804_);
lean_ctor_set(v___x_1806_, 1, v___f_1805_);
v___f_1807_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_1807_, 0, v_toSeqRight_1798_);
v___f_1808_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__3), 6, 1);
lean_closure_set(v___f_1808_, 0, v_toSeqLeft_1797_);
v___f_1809_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__4), 6, 1);
lean_closure_set(v___f_1809_, 0, v_toSeq_1796_);
if (v_isShared_1801_ == 0)
{
lean_ctor_set(v___x_1800_, 4, v___f_1807_);
lean_ctor_set(v___x_1800_, 3, v___f_1808_);
lean_ctor_set(v___x_1800_, 2, v___f_1809_);
lean_ctor_set(v___x_1800_, 1, v___f_1802_);
lean_ctor_set(v___x_1800_, 0, v___x_1806_);
v___x_1811_ = v___x_1800_;
goto v_reusejp_1810_;
}
else
{
lean_object* v_reuseFailAlloc_1879_; 
v_reuseFailAlloc_1879_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1879_, 0, v___x_1806_);
lean_ctor_set(v_reuseFailAlloc_1879_, 1, v___f_1802_);
lean_ctor_set(v_reuseFailAlloc_1879_, 2, v___f_1809_);
lean_ctor_set(v_reuseFailAlloc_1879_, 3, v___f_1808_);
lean_ctor_set(v_reuseFailAlloc_1879_, 4, v___f_1807_);
v___x_1811_ = v_reuseFailAlloc_1879_;
goto v_reusejp_1810_;
}
v_reusejp_1810_:
{
lean_object* v___x_1813_; 
if (v_isShared_1794_ == 0)
{
lean_ctor_set(v___x_1793_, 1, v___f_1803_);
lean_ctor_set(v___x_1793_, 0, v___x_1811_);
v___x_1813_ = v___x_1793_;
goto v_reusejp_1812_;
}
else
{
lean_object* v_reuseFailAlloc_1878_; 
v_reuseFailAlloc_1878_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1878_, 0, v___x_1811_);
lean_ctor_set(v_reuseFailAlloc_1878_, 1, v___f_1803_);
v___x_1813_ = v_reuseFailAlloc_1878_;
goto v_reusejp_1812_;
}
v_reusejp_1812_:
{
lean_object* v___x_1814_; lean_object* v_toApplicative_1815_; lean_object* v___x_1817_; uint8_t v_isShared_1818_; uint8_t v_isSharedCheck_1876_; 
v___x_1814_ = l_StateRefT_x27_instMonad___redArg(v___x_1813_);
v_toApplicative_1815_ = lean_ctor_get(v___x_1814_, 0);
v_isSharedCheck_1876_ = !lean_is_exclusive(v___x_1814_);
if (v_isSharedCheck_1876_ == 0)
{
lean_object* v_unused_1877_; 
v_unused_1877_ = lean_ctor_get(v___x_1814_, 1);
lean_dec(v_unused_1877_);
v___x_1817_ = v___x_1814_;
v_isShared_1818_ = v_isSharedCheck_1876_;
goto v_resetjp_1816_;
}
else
{
lean_inc(v_toApplicative_1815_);
lean_dec(v___x_1814_);
v___x_1817_ = lean_box(0);
v_isShared_1818_ = v_isSharedCheck_1876_;
goto v_resetjp_1816_;
}
v_resetjp_1816_:
{
lean_object* v_toFunctor_1819_; lean_object* v_toSeq_1820_; lean_object* v_toSeqLeft_1821_; lean_object* v_toSeqRight_1822_; lean_object* v___x_1824_; uint8_t v_isShared_1825_; uint8_t v_isSharedCheck_1874_; 
v_toFunctor_1819_ = lean_ctor_get(v_toApplicative_1815_, 0);
v_toSeq_1820_ = lean_ctor_get(v_toApplicative_1815_, 2);
v_toSeqLeft_1821_ = lean_ctor_get(v_toApplicative_1815_, 3);
v_toSeqRight_1822_ = lean_ctor_get(v_toApplicative_1815_, 4);
v_isSharedCheck_1874_ = !lean_is_exclusive(v_toApplicative_1815_);
if (v_isSharedCheck_1874_ == 0)
{
lean_object* v_unused_1875_; 
v_unused_1875_ = lean_ctor_get(v_toApplicative_1815_, 1);
lean_dec(v_unused_1875_);
v___x_1824_ = v_toApplicative_1815_;
v_isShared_1825_ = v_isSharedCheck_1874_;
goto v_resetjp_1823_;
}
else
{
lean_inc(v_toSeqRight_1822_);
lean_inc(v_toSeqLeft_1821_);
lean_inc(v_toSeq_1820_);
lean_inc(v_toFunctor_1819_);
lean_dec(v_toApplicative_1815_);
v___x_1824_ = lean_box(0);
v_isShared_1825_ = v_isSharedCheck_1874_;
goto v_resetjp_1823_;
}
v_resetjp_1823_:
{
lean_object* v___f_1826_; lean_object* v___f_1827_; lean_object* v___f_1828_; lean_object* v___f_1829_; lean_object* v___x_1830_; lean_object* v___f_1831_; lean_object* v___f_1832_; lean_object* v___f_1833_; lean_object* v___x_1835_; 
v___f_1826_ = ((lean_object*)(l_panic___at___00Lean_getConstInfoCtor___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_generateCoinductiveConstructors_spec__0_spec__1___closed__3));
v___f_1827_ = ((lean_object*)(l_panic___at___00Lean_getConstInfoCtor___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_generateCoinductiveConstructors_spec__0_spec__1___closed__4));
lean_inc_ref(v_toFunctor_1819_);
v___f_1828_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__0), 6, 1);
lean_closure_set(v___f_1828_, 0, v_toFunctor_1819_);
v___f_1829_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_1829_, 0, v_toFunctor_1819_);
v___x_1830_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1830_, 0, v___f_1828_);
lean_ctor_set(v___x_1830_, 1, v___f_1829_);
v___f_1831_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_1831_, 0, v_toSeqRight_1822_);
v___f_1832_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__3), 6, 1);
lean_closure_set(v___f_1832_, 0, v_toSeqLeft_1821_);
v___f_1833_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__4), 6, 1);
lean_closure_set(v___f_1833_, 0, v_toSeq_1820_);
if (v_isShared_1825_ == 0)
{
lean_ctor_set(v___x_1824_, 4, v___f_1831_);
lean_ctor_set(v___x_1824_, 3, v___f_1832_);
lean_ctor_set(v___x_1824_, 2, v___f_1833_);
lean_ctor_set(v___x_1824_, 1, v___f_1826_);
lean_ctor_set(v___x_1824_, 0, v___x_1830_);
v___x_1835_ = v___x_1824_;
goto v_reusejp_1834_;
}
else
{
lean_object* v_reuseFailAlloc_1873_; 
v_reuseFailAlloc_1873_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1873_, 0, v___x_1830_);
lean_ctor_set(v_reuseFailAlloc_1873_, 1, v___f_1826_);
lean_ctor_set(v_reuseFailAlloc_1873_, 2, v___f_1833_);
lean_ctor_set(v_reuseFailAlloc_1873_, 3, v___f_1832_);
lean_ctor_set(v_reuseFailAlloc_1873_, 4, v___f_1831_);
v___x_1835_ = v_reuseFailAlloc_1873_;
goto v_reusejp_1834_;
}
v_reusejp_1834_:
{
lean_object* v___x_1837_; 
if (v_isShared_1818_ == 0)
{
lean_ctor_set(v___x_1817_, 1, v___f_1827_);
lean_ctor_set(v___x_1817_, 0, v___x_1835_);
v___x_1837_ = v___x_1817_;
goto v_reusejp_1836_;
}
else
{
lean_object* v_reuseFailAlloc_1872_; 
v_reuseFailAlloc_1872_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1872_, 0, v___x_1835_);
lean_ctor_set(v_reuseFailAlloc_1872_, 1, v___f_1827_);
v___x_1837_ = v_reuseFailAlloc_1872_;
goto v_reusejp_1836_;
}
v_reusejp_1836_:
{
lean_object* v___x_1838_; lean_object* v_toApplicative_1839_; lean_object* v___x_1841_; uint8_t v_isShared_1842_; uint8_t v_isSharedCheck_1870_; 
v___x_1838_ = l_StateRefT_x27_instMonad___redArg(v___x_1837_);
v_toApplicative_1839_ = lean_ctor_get(v___x_1838_, 0);
v_isSharedCheck_1870_ = !lean_is_exclusive(v___x_1838_);
if (v_isSharedCheck_1870_ == 0)
{
lean_object* v_unused_1871_; 
v_unused_1871_ = lean_ctor_get(v___x_1838_, 1);
lean_dec(v_unused_1871_);
v___x_1841_ = v___x_1838_;
v_isShared_1842_ = v_isSharedCheck_1870_;
goto v_resetjp_1840_;
}
else
{
lean_inc(v_toApplicative_1839_);
lean_dec(v___x_1838_);
v___x_1841_ = lean_box(0);
v_isShared_1842_ = v_isSharedCheck_1870_;
goto v_resetjp_1840_;
}
v_resetjp_1840_:
{
lean_object* v_toFunctor_1843_; lean_object* v_toSeq_1844_; lean_object* v_toSeqLeft_1845_; lean_object* v_toSeqRight_1846_; lean_object* v___x_1848_; uint8_t v_isShared_1849_; uint8_t v_isSharedCheck_1868_; 
v_toFunctor_1843_ = lean_ctor_get(v_toApplicative_1839_, 0);
v_toSeq_1844_ = lean_ctor_get(v_toApplicative_1839_, 2);
v_toSeqLeft_1845_ = lean_ctor_get(v_toApplicative_1839_, 3);
v_toSeqRight_1846_ = lean_ctor_get(v_toApplicative_1839_, 4);
v_isSharedCheck_1868_ = !lean_is_exclusive(v_toApplicative_1839_);
if (v_isSharedCheck_1868_ == 0)
{
lean_object* v_unused_1869_; 
v_unused_1869_ = lean_ctor_get(v_toApplicative_1839_, 1);
lean_dec(v_unused_1869_);
v___x_1848_ = v_toApplicative_1839_;
v_isShared_1849_ = v_isSharedCheck_1868_;
goto v_resetjp_1847_;
}
else
{
lean_inc(v_toSeqRight_1846_);
lean_inc(v_toSeqLeft_1845_);
lean_inc(v_toSeq_1844_);
lean_inc(v_toFunctor_1843_);
lean_dec(v_toApplicative_1839_);
v___x_1848_ = lean_box(0);
v_isShared_1849_ = v_isSharedCheck_1868_;
goto v_resetjp_1847_;
}
v_resetjp_1847_:
{
lean_object* v___f_1850_; lean_object* v___f_1851_; lean_object* v___f_1852_; lean_object* v___f_1853_; lean_object* v___x_1854_; lean_object* v___f_1855_; lean_object* v___f_1856_; lean_object* v___f_1857_; lean_object* v___x_1859_; 
v___f_1850_ = ((lean_object*)(l_panic___at___00Lean_getConstInfoCtor___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_generateCoinductiveConstructors_spec__0_spec__1___closed__5));
v___f_1851_ = ((lean_object*)(l_panic___at___00Lean_getConstInfoCtor___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_generateCoinductiveConstructors_spec__0_spec__1___closed__6));
lean_inc_ref(v_toFunctor_1843_);
v___f_1852_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__0), 6, 1);
lean_closure_set(v___f_1852_, 0, v_toFunctor_1843_);
v___f_1853_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_1853_, 0, v_toFunctor_1843_);
v___x_1854_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1854_, 0, v___f_1852_);
lean_ctor_set(v___x_1854_, 1, v___f_1853_);
v___f_1855_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_1855_, 0, v_toSeqRight_1846_);
v___f_1856_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__3), 6, 1);
lean_closure_set(v___f_1856_, 0, v_toSeqLeft_1845_);
v___f_1857_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__4), 6, 1);
lean_closure_set(v___f_1857_, 0, v_toSeq_1844_);
if (v_isShared_1849_ == 0)
{
lean_ctor_set(v___x_1848_, 4, v___f_1855_);
lean_ctor_set(v___x_1848_, 3, v___f_1856_);
lean_ctor_set(v___x_1848_, 2, v___f_1857_);
lean_ctor_set(v___x_1848_, 1, v___f_1850_);
lean_ctor_set(v___x_1848_, 0, v___x_1854_);
v___x_1859_ = v___x_1848_;
goto v_reusejp_1858_;
}
else
{
lean_object* v_reuseFailAlloc_1867_; 
v_reuseFailAlloc_1867_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1867_, 0, v___x_1854_);
lean_ctor_set(v_reuseFailAlloc_1867_, 1, v___f_1850_);
lean_ctor_set(v_reuseFailAlloc_1867_, 2, v___f_1857_);
lean_ctor_set(v_reuseFailAlloc_1867_, 3, v___f_1856_);
lean_ctor_set(v_reuseFailAlloc_1867_, 4, v___f_1855_);
v___x_1859_ = v_reuseFailAlloc_1867_;
goto v_reusejp_1858_;
}
v_reusejp_1858_:
{
lean_object* v___x_1861_; 
if (v_isShared_1842_ == 0)
{
lean_ctor_set(v___x_1841_, 1, v___f_1851_);
lean_ctor_set(v___x_1841_, 0, v___x_1859_);
v___x_1861_ = v___x_1841_;
goto v_reusejp_1860_;
}
else
{
lean_object* v_reuseFailAlloc_1866_; 
v_reuseFailAlloc_1866_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1866_, 0, v___x_1859_);
lean_ctor_set(v_reuseFailAlloc_1866_, 1, v___f_1851_);
v___x_1861_ = v_reuseFailAlloc_1866_;
goto v_reusejp_1860_;
}
v_reusejp_1860_:
{
lean_object* v___x_1862_; lean_object* v___x_1863_; lean_object* v___x_2865__overap_1864_; lean_object* v___x_1865_; 
v___x_1862_ = lean_box(0);
v___x_1863_ = l_instInhabitedOfMonad___redArg(v___x_1861_, v___x_1862_);
v___x_2865__overap_1864_ = lean_panic_fn_borrowed(v___x_1863_, v_msg_1781_);
lean_dec(v___x_1863_);
lean_inc(v___y_1787_);
lean_inc_ref(v___y_1786_);
lean_inc(v___y_1785_);
lean_inc_ref(v___y_1784_);
lean_inc(v___y_1783_);
lean_inc_ref(v___y_1782_);
v___x_1865_ = lean_apply_7(v___x_2865__overap_1864_, v___y_1782_, v___y_1783_, v___y_1784_, v___y_1785_, v___y_1786_, v___y_1787_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_1865_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_1865_);
lean_dec_ref(v___x_1865_);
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
}
}
}
}
LEAN_EXPORT lean_object* l_panic___at___00Lean_getConstInfoCtor___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_generateCoinductiveConstructors_spec__0_spec__1___boxed(lean_object* v_msg_1884_, lean_object* v___y_1885_, lean_object* v___y_1886_, lean_object* v___y_1887_, lean_object* v___y_1888_, lean_object* v___y_1889_, lean_object* v___y_1890_, lean_object* v___y_1891_){
_start:
{
lean_object* v_res_1892_; 
{
struct lean_results_1 _res = l_panic___at___00Lean_getConstInfoCtor___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_generateCoinductiveConstructors_spec__0_spec__1(v_msg_1884_, v___y_1885_, v___y_1886_, v___y_1887_, v___y_1888_, v___y_1889_, v___y_1890_);
v_res_1892_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1892_, 0, _res.v0);
}
lean_dec(v___y_1890_);
lean_dec_ref(v___y_1889_);
lean_dec(v___y_1888_);
lean_dec_ref(v___y_1887_);
lean_dec(v___y_1886_);
lean_dec_ref(v___y_1885_);
return v_res_1892_;
}
}
LEAN_EXPORT uint8_t l_Lean_Option_get___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_getConstInfoCtor___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_generateCoinductiveConstructors_spec__0_spec__0_spec__1_spec__5(lean_object* v_opts_1893_, lean_object* v_opt_1894_){
_start:
{
lean_object* v_name_1895_; lean_object* v_defValue_1896_; lean_object* v_map_1897_; lean_object* v___x_1898_; 
v_name_1895_ = lean_ctor_get(v_opt_1894_, 0);
v_defValue_1896_ = lean_ctor_get(v_opt_1894_, 1);
v_map_1897_ = lean_ctor_get(v_opts_1893_, 0);
v___x_1898_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(v_map_1897_, v_name_1895_);
if (!lean_is_scalar(v___x_1898_))
{
lean_object* v_val_1900_; 
v_val_1900_ = lean_ctor_get(v___x_1898_, 0);
lean_inc(v_val_1900_);
lean_dec_ref_known(v___x_1898_, 1);
if (lean_obj_tag(v_val_1900_) == 1)
{
uint8_t v_v_1901_; 
v_v_1901_ = lean_ctor_get_uint8(v_val_1900_, 0);
lean_dec_ref_known(v_val_1900_, 0);
return v_v_1901_;
}
else
{
uint8_t v___x_1902_; 
lean_dec(v_val_1900_);
v___x_1902_ = lean_unbox(v_defValue_1896_);
return v___x_1902_;
}
}
else
{
uint8_t v___x_1899_; 
v___x_1899_ = lean_unbox(v_defValue_1896_);
return v___x_1899_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_getConstInfoCtor___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_generateCoinductiveConstructors_spec__0_spec__0_spec__1_spec__5___boxed(lean_object* v_opts_1903_, lean_object* v_opt_1904_){
_start:
{
uint8_t v_res_1905_; lean_object* v_r_1906_; 
v_res_1905_ = l_Lean_Option_get___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_getConstInfoCtor___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_generateCoinductiveConstructors_spec__0_spec__0_spec__1_spec__5(v_opts_1903_, v_opt_1904_);
lean_dec_ref(v_opt_1904_);
lean_dec_ref(v_opts_1903_);
v_r_1906_ = lean_box(v_res_1905_);
return v_r_1906_;
}
}
LEAN_EXPORT lean_object* l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_getConstInfoCtor___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_generateCoinductiveConstructors_spec__0_spec__0_spec__1_spec__6(lean_object* v_x_1914_, lean_object* v_x_1915_){
_start:
{
if (!lean_is_scalar(v_x_1915_))
{
lean_object* v_head_1916_; lean_object* v_tail_1917_; lean_object* v___x_1919_; uint8_t v_isShared_1920_; uint8_t v_isSharedCheck_1939_; 
v_head_1916_ = lean_ctor_get(v_x_1915_, 0);
v_tail_1917_ = lean_ctor_get(v_x_1915_, 1);
v_isSharedCheck_1939_ = !lean_is_exclusive(v_x_1915_);
if (v_isSharedCheck_1939_ == 0)
{
v___x_1919_ = v_x_1915_;
v_isShared_1920_ = v_isSharedCheck_1939_;
goto v_resetjp_1918_;
}
else
{
lean_inc(v_tail_1917_);
lean_inc(v_head_1916_);
lean_dec(v_x_1915_);
v___x_1919_ = lean_box(0);
v_isShared_1920_ = v_isSharedCheck_1939_;
goto v_resetjp_1918_;
}
v_resetjp_1918_:
{
lean_object* v_before_1921_; lean_object* v___x_1923_; uint8_t v_isShared_1924_; uint8_t v_isSharedCheck_1937_; 
v_before_1921_ = lean_ctor_get(v_head_1916_, 0);
v_isSharedCheck_1937_ = !lean_is_exclusive(v_head_1916_);
if (v_isSharedCheck_1937_ == 0)
{
lean_object* v_unused_1938_; 
v_unused_1938_ = lean_ctor_get(v_head_1916_, 1);
lean_dec(v_unused_1938_);
v___x_1923_ = v_head_1916_;
v_isShared_1924_ = v_isSharedCheck_1937_;
goto v_resetjp_1922_;
}
else
{
lean_inc(v_before_1921_);
lean_dec(v_head_1916_);
v___x_1923_ = lean_box(0);
v_isShared_1924_ = v_isSharedCheck_1937_;
goto v_resetjp_1922_;
}
v_resetjp_1922_:
{
lean_object* v___x_1925_; lean_object* v___x_1927_; 
v___x_1925_ = ((lean_object*)(l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_getConstInfoCtor___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_generateCoinductiveConstructors_spec__0_spec__0_spec__1_spec__6___closed__0));
if (v_isShared_1924_ == 0)
{
lean_ctor_set_tag(v___x_1923_, 8);
lean_ctor_set(v___x_1923_, 1, v___x_1925_);
lean_ctor_set(v___x_1923_, 0, v_x_1914_);
v___x_1927_ = v___x_1923_;
goto v_reusejp_1926_;
}
else
{
lean_object* v_reuseFailAlloc_1936_; 
v_reuseFailAlloc_1936_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1936_, 0, v_x_1914_);
lean_ctor_set(v_reuseFailAlloc_1936_, 1, v___x_1925_);
v___x_1927_ = v_reuseFailAlloc_1936_;
goto v_reusejp_1926_;
}
v_reusejp_1926_:
{
lean_object* v___x_1928_; lean_object* v___x_1930_; 
v___x_1928_ = ((lean_object*)(l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_getConstInfoCtor___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_generateCoinductiveConstructors_spec__0_spec__0_spec__1_spec__6___closed__3));
if (v_isShared_1920_ == 0)
{
lean_ctor_set_tag(v___x_1919_, 8);
lean_ctor_set(v___x_1919_, 1, v___x_1928_);
lean_ctor_set(v___x_1919_, 0, v___x_1927_);
v___x_1930_ = v___x_1919_;
goto v_reusejp_1929_;
}
else
{
lean_object* v_reuseFailAlloc_1935_; 
v_reuseFailAlloc_1935_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1935_, 0, v___x_1927_);
lean_ctor_set(v_reuseFailAlloc_1935_, 1, v___x_1928_);
v___x_1930_ = v_reuseFailAlloc_1935_;
goto v_reusejp_1929_;
}
v_reusejp_1929_:
{
lean_object* v___x_1931_; lean_object* v___x_1932_; lean_object* v___x_1933_; 
v___x_1931_ = l_Lean_MessageData_ofSyntax(v_before_1921_);
v___x_1932_ = l_Lean_indentD(v___x_1931_);
v___x_1933_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1933_, 0, v___x_1930_);
lean_ctor_set(v___x_1933_, 1, v___x_1932_);
v_x_1914_ = v___x_1933_;
v_x_1915_ = v_tail_1917_;
goto _start;
}
}
}
}
}
else
{
return v_x_1914_;
}
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_getConstInfoCtor___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_generateCoinductiveConstructors_spec__0_spec__0_spec__1___redArg(lean_object* v_msgData_1945_, lean_object* v_macroStack_1946_, lean_object* v___y_1947_){
_start:
{
lean_object* v___x_1949_; lean_object* v___x_1950_; uint8_t v___x_1951_; 
v___x_1949_ = l_Lean_Core_instMonadOptionsCoreM_checkedOptions(v___y_1947_);
v___x_1950_ = l_Lean_Elab_pp_macroStack;
v___x_1951_ = l_Lean_Option_get___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_getConstInfoCtor___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_generateCoinductiveConstructors_spec__0_spec__0_spec__1_spec__5(v___x_1949_, v___x_1950_);
lean_dec_ref(v___x_1949_);
if (v___x_1951_ == 0)
{
uint8_t v_tag_1952_; 
lean_dec(v_macroStack_1946_);
v_tag_1952_ = 0;
struct lean_results_1 _res = {v_msgData_1945_, v_tag_1952_};
return _res;
}
else
{
if (!lean_is_scalar(v_macroStack_1946_))
{
lean_object* v_head_1954_; lean_object* v_after_1955_; lean_object* v___x_1957_; uint8_t v_isShared_1958_; uint8_t v_isSharedCheck_1970_; 
v_head_1954_ = lean_ctor_get(v_macroStack_1946_, 0);
lean_inc(v_head_1954_);
v_after_1955_ = lean_ctor_get(v_head_1954_, 1);
v_isSharedCheck_1970_ = !lean_is_exclusive(v_head_1954_);
if (v_isSharedCheck_1970_ == 0)
{
lean_object* v_unused_1971_; 
v_unused_1971_ = lean_ctor_get(v_head_1954_, 0);
lean_dec(v_unused_1971_);
v___x_1957_ = v_head_1954_;
v_isShared_1958_ = v_isSharedCheck_1970_;
goto v_resetjp_1956_;
}
else
{
lean_inc(v_after_1955_);
lean_dec(v_head_1954_);
v___x_1957_ = lean_box(0);
v_isShared_1958_ = v_isSharedCheck_1970_;
goto v_resetjp_1956_;
}
v_resetjp_1956_:
{
lean_object* v___x_1959_; lean_object* v___x_1961_; 
v___x_1959_ = ((lean_object*)(l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_getConstInfoCtor___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_generateCoinductiveConstructors_spec__0_spec__0_spec__1_spec__6___closed__0));
if (v_isShared_1958_ == 0)
{
lean_ctor_set_tag(v___x_1957_, 8);
lean_ctor_set(v___x_1957_, 1, v___x_1959_);
lean_ctor_set(v___x_1957_, 0, v_msgData_1945_);
v___x_1961_ = v___x_1957_;
goto v_reusejp_1960_;
}
else
{
lean_object* v_reuseFailAlloc_1969_; 
v_reuseFailAlloc_1969_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1969_, 0, v_msgData_1945_);
lean_ctor_set(v_reuseFailAlloc_1969_, 1, v___x_1959_);
v___x_1961_ = v_reuseFailAlloc_1969_;
goto v_reusejp_1960_;
}
v_reusejp_1960_:
{
lean_object* v___x_1962_; lean_object* v___x_1963_; lean_object* v___x_1964_; lean_object* v___x_1965_; lean_object* v_msgData_1966_; lean_object* v___x_1967_; uint8_t v_tag_1968_; 
v___x_1962_ = ((lean_object*)(l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_getConstInfoCtor___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_generateCoinductiveConstructors_spec__0_spec__0_spec__1___redArg___closed__2));
v___x_1963_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1963_, 0, v___x_1961_);
lean_ctor_set(v___x_1963_, 1, v___x_1962_);
v___x_1964_ = l_Lean_MessageData_ofSyntax(v_after_1955_);
v___x_1965_ = l_Lean_indentD(v___x_1964_);
v_msgData_1966_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v_msgData_1966_, 0, v___x_1963_);
lean_ctor_set(v_msgData_1966_, 1, v___x_1965_);
v___x_1967_ = l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_getConstInfoCtor___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_generateCoinductiveConstructors_spec__0_spec__0_spec__1_spec__6(v_msgData_1966_, v_macroStack_1946_);
v_tag_1968_ = 0;
struct lean_results_1 _res = {v___x_1967_, v_tag_1968_};
return _res;
}
}
}
else
{
uint8_t v_tag_1953_; 
v_tag_1953_ = 0;
struct lean_results_1 _res = {v_msgData_1945_, v_tag_1953_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_getConstInfoCtor___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_generateCoinductiveConstructors_spec__0_spec__0_spec__1___redArg___boxed(lean_object* v_msgData_1972_, lean_object* v_macroStack_1973_, lean_object* v___y_1974_, lean_object* v___y_1975_){
_start:
{
lean_object* v_res_1976_; 
{
struct lean_results_1 _res = l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_getConstInfoCtor___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_generateCoinductiveConstructors_spec__0_spec__0_spec__1___redArg(v_msgData_1972_, v_macroStack_1973_, v___y_1974_);
v_res_1976_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1976_, 0, _res.v0);
}
lean_dec_ref(v___y_1974_);
return v_res_1976_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_getConstInfoCtor___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_generateCoinductiveConstructors_spec__0_spec__0___redArg(lean_object* v_msg_1977_, lean_object* v___y_1978_, lean_object* v___y_1979_, lean_object* v___y_1980_, lean_object* v___y_1981_, lean_object* v___y_1982_, lean_object* v___y_1983_){
_start:
{
lean_object* v_ref_1985_; lean_object* v_macroStack_1986_; lean_object* v___x_1987_; lean_object* v___y_1988_; uint8_t v___y_1989_; lean_object* v___y_1990_; uint8_t v___y_1991_; lean_object* v___x_1992_; uint8_t v_tag_1993_; 
v_ref_1985_ = lean_ctor_get(v___y_1982_, 2);
v_macroStack_1986_ = lean_ctor_get(v___y_1978_, 1);
v___x_1987_ = l_Lean_Elab_getBetterRef(v_ref_1985_, v_macroStack_1986_);
{
struct lean_results_1 _res = l_Lean_addMessageContextFull___at___00Lean_throwError___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_generateEqLemmas_spec__1_spec__1(v_msg_1977_, v___y_1980_, v___y_1981_, v___y_1982_, v___y_1983_);
v___y_1988_ = _res.v0;
v___y_1989_ = _res.v1;
}
lean_inc(v_macroStack_1986_);
{
struct lean_results_1 _res = l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_getConstInfoCtor___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_generateCoinductiveConstructors_spec__0_spec__0_spec__1___redArg(v___y_1988_, v_macroStack_1986_, v___y_1982_);
v___y_1990_ = _res.v0;
v___y_1991_ = _res.v1;
}
v___x_1992_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1992_, 0, v___x_1987_);
lean_ctor_set(v___x_1992_, 1, v___y_1990_);
v_tag_1993_ = 1;
struct lean_results_1 _res = {v___x_1992_, v_tag_1993_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_getConstInfoCtor___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_generateCoinductiveConstructors_spec__0_spec__0___redArg___boxed(lean_object* v_msg_1994_, lean_object* v___y_1995_, lean_object* v___y_1996_, lean_object* v___y_1997_, lean_object* v___y_1998_, lean_object* v___y_1999_, lean_object* v___y_2000_, lean_object* v___y_2001_){
_start:
{
lean_object* v_res_2002_; 
{
struct lean_results_1 _res = l_Lean_throwError___at___00Lean_getConstInfoCtor___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_generateCoinductiveConstructors_spec__0_spec__0___redArg(v_msg_1994_, v___y_1995_, v___y_1996_, v___y_1997_, v___y_1998_, v___y_1999_, v___y_2000_);
v_res_2002_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2002_, 0, _res.v0);
}
lean_dec(v___y_2000_);
lean_dec_ref(v___y_1999_);
lean_dec(v___y_1998_);
lean_dec_ref(v___y_1997_);
lean_dec(v___y_1996_);
lean_dec_ref(v___y_1995_);
return v_res_2002_;
}
}
static lean_object* _init_l_Lean_getConstInfoCtor___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_generateCoinductiveConstructors_spec__0___closed__1(void){
_start:
{
lean_object* v___x_2004_; lean_object* v___x_2005_; 
v___x_2004_ = ((lean_object*)(l_Lean_getConstInfoCtor___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_generateCoinductiveConstructors_spec__0___closed__0));
v___x_2005_ = l_Lean_stringToMessageData(v___x_2004_);
return v___x_2005_;
}
}
static lean_object* _init_l_Lean_getConstInfoCtor___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_generateCoinductiveConstructors_spec__0___closed__3(void){
_start:
{
lean_object* v___x_2007_; lean_object* v___x_2008_; 
v___x_2007_ = ((lean_object*)(l_Lean_getConstInfoCtor___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_generateCoinductiveConstructors_spec__0___closed__2));
v___x_2008_ = l_Lean_stringToMessageData(v___x_2007_);
return v___x_2008_;
}
}
static lean_object* _init_l_Lean_getConstInfoCtor___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_generateCoinductiveConstructors_spec__0___closed__7(void){
_start:
{
lean_object* v___x_2012_; lean_object* v___x_2013_; lean_object* v___x_2014_; lean_object* v___x_2015_; lean_object* v___x_2016_; lean_object* v___x_2017_; 
v___x_2012_ = ((lean_object*)(l_Lean_getConstInfoCtor___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_generateCoinductiveConstructors_spec__0___closed__6));
v___x_2013_ = lean_unsigned_to_nat(11u);
v___x_2014_ = lean_unsigned_to_nat(122u);
v___x_2015_ = ((lean_object*)(l_Lean_getConstInfoCtor___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_generateCoinductiveConstructors_spec__0___closed__5));
v___x_2016_ = ((lean_object*)(l_Lean_getConstInfoCtor___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_generateCoinductiveConstructors_spec__0___closed__4));
v___x_2017_ = l_mkPanicMessageWithDecl(v___x_2016_, v___x_2015_, v___x_2014_, v___x_2013_, v___x_2012_);
return v___x_2017_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_getConstInfoCtor___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_generateCoinductiveConstructors_spec__0(lean_object* v_constName_2018_, lean_object* v___y_2019_, lean_object* v___y_2020_, lean_object* v___y_2021_, lean_object* v___y_2022_, lean_object* v___y_2023_, lean_object* v___y_2024_){
_start:
{
lean_object* v___x_2035_; lean_object* v_env_2036_; uint8_t v___x_2037_; lean_object* v___x_2038_; 
v___x_2035_ = lean_st_ref_get(v___y_2024_);
v_env_2036_ = lean_ctor_get(v___x_2035_, 0);
lean_inc_ref(v_env_2036_);
lean_dec(v___x_2035_);
v___x_2037_ = 0;
v___x_2038_ = l_Lean_Environment_findAsync_x3f(v_env_2036_, v_constName_2018_, v___x_2037_);
lean_dec_ref(v_env_2036_);
if (lean_obj_tag(v___x_2038_) == 1)
{
lean_object* v_val_2039_; uint8_t v_kind_2040_; 
v_val_2039_ = lean_ctor_get(v___x_2038_, 0);
lean_inc(v_val_2039_);
lean_dec_ref_known(v___x_2038_, 1);
v_kind_2040_ = lean_ctor_get_uint8(v_val_2039_, sizeof(void*)*3);
if (v_kind_2040_ == 6)
{
lean_object* v___x_2041_; 
v___x_2041_ = l_Lean_AsyncConstantInfo_toConstantInfo(v_val_2039_);
if (lean_ptr_tag(v___x_2041_) == 6)
{
lean_object* v_val_2042_; uint8_t v_tag_2043_; 
lean_dec(v_constName_2018_);
v_val_2042_ = lean_ctor_get(v___x_2041_, 0);
lean_inc_ref(v_val_2042_);
lean_dec_ref_known(v___x_2041_, 1);
v_tag_2043_ = 0;
struct lean_results_1 _res = {v_val_2042_, v_tag_2043_};
return _res;
}
else
{
lean_object* v___x_2044_; lean_object* v___y_2045_; uint8_t v___y_2046_; 
lean_dec_ref(v___x_2041_);
v___x_2044_ = lean_obj_once(&l_Lean_getConstInfoCtor___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_generateCoinductiveConstructors_spec__0___closed__7, &l_Lean_getConstInfoCtor___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_generateCoinductiveConstructors_spec__0___closed__7_once, _init_l_Lean_getConstInfoCtor___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_generateCoinductiveConstructors_spec__0___closed__7);
{
struct lean_results_1 _res = l_panic___at___00Lean_getConstInfoCtor___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_generateCoinductiveConstructors_spec__0_spec__1(v___x_2044_, v___y_2019_, v___y_2020_, v___y_2021_, v___y_2022_, v___y_2023_, v___y_2024_);
v___y_2045_ = _res.v0;
v___y_2046_ = _res.v1;
}
if (v___y_2046_ == 0)
{
if (!lean_is_scalar(v___y_2045_))
{
lean_object* v_val_2047_; uint8_t v_tag_2048_; 
lean_dec(v_constName_2018_);
v_val_2047_ = lean_ctor_get(v___y_2045_, 0);
lean_inc(v_val_2047_);
lean_dec_ref_known(v___y_2045_, 1);
v_tag_2048_ = 0;
struct lean_results_1 _res = {v_val_2047_, v_tag_2048_};
return _res;
}
else
{
goto v___jp_2026_;
}
}
else
{
uint8_t v_tag_2049_; 
lean_dec(v_constName_2018_);
v_tag_2049_ = 1;
struct lean_results_1 _res = {v___y_2045_, v_tag_2049_};
return _res;
}
}
}
else
{
lean_dec(v_val_2039_);
goto v___jp_2026_;
}
}
else
{
lean_dec(v___x_2038_);
goto v___jp_2026_;
}
v___jp_2026_:
{
lean_object* v___x_2027_; uint8_t v___x_2028_; lean_object* v___x_2029_; lean_object* v___x_2030_; lean_object* v___x_2031_; lean_object* v___x_2032_; 
v___x_2027_ = lean_obj_once(&l_Lean_getConstInfoCtor___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_generateCoinductiveConstructors_spec__0___closed__1, &l_Lean_getConstInfoCtor___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_generateCoinductiveConstructors_spec__0___closed__1_once, _init_l_Lean_getConstInfoCtor___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_generateCoinductiveConstructors_spec__0___closed__1);
v___x_2028_ = 0;
v___x_2029_ = l_Lean_MessageData_ofConstName(v_constName_2018_, v___x_2028_);
v___x_2030_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2030_, 0, v___x_2027_);
lean_ctor_set(v___x_2030_, 1, v___x_2029_);
v___x_2031_ = lean_obj_once(&l_Lean_getConstInfoCtor___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_generateCoinductiveConstructors_spec__0___closed__3, &l_Lean_getConstInfoCtor___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_generateCoinductiveConstructors_spec__0___closed__3_once, _init_l_Lean_getConstInfoCtor___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_generateCoinductiveConstructors_spec__0___closed__3);
v___x_2032_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2032_, 0, v___x_2030_);
lean_ctor_set(v___x_2032_, 1, v___x_2031_);
return l_Lean_throwError___at___00Lean_getConstInfoCtor___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_generateCoinductiveConstructors_spec__0_spec__0___redArg(v___x_2032_, v___y_2019_, v___y_2020_, v___y_2021_, v___y_2022_, v___y_2023_, v___y_2024_);
}
}
}
LEAN_EXPORT lean_object* l_Lean_getConstInfoCtor___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_generateCoinductiveConstructors_spec__0___boxed(lean_object* v_constName_2050_, lean_object* v___y_2051_, lean_object* v___y_2052_, lean_object* v___y_2053_, lean_object* v___y_2054_, lean_object* v___y_2055_, lean_object* v___y_2056_, lean_object* v___y_2057_){
_start:
{
lean_object* v_res_2058_; 
{
struct lean_results_1 _res = l_Lean_getConstInfoCtor___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_generateCoinductiveConstructors_spec__0(v_constName_2050_, v___y_2051_, v___y_2052_, v___y_2053_, v___y_2054_, v___y_2055_, v___y_2056_);
v_res_2058_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2058_, 0, _res.v0);
}
lean_dec(v___y_2056_);
lean_dec_ref(v___y_2055_);
lean_dec(v___y_2054_);
lean_dec_ref(v___y_2053_);
lean_dec(v___y_2052_);
lean_dec_ref(v___y_2051_);
return v_res_2058_;
}
}
LEAN_EXPORT struct lean_results_1 l_List_forIn_x27_loop___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_generateCoinductiveConstructors_spec__1___redArg(lean_object* v_a_2059_, lean_object* v_infos_2060_, lean_object* v_numParams_2061_, lean_object* v_as_x27_2062_, lean_object* v_b_2063_, lean_object* v___y_2064_, lean_object* v___y_2065_, lean_object* v___y_2066_, lean_object* v___y_2067_, lean_object* v___y_2068_, lean_object* v___y_2069_){
_start:
{
if (!lean_is_scalar(v_as_x27_2062_))
{
lean_object* v_head_2072_; lean_object* v_tail_2073_; lean_object* v_array_2074_; lean_object* v_start_2075_; lean_object* v_stop_2076_; uint8_t v___x_2077_; 
v_head_2072_ = lean_ctor_get(v_as_x27_2062_, 0);
v_tail_2073_ = lean_ctor_get(v_as_x27_2062_, 1);
v_array_2074_ = lean_ctor_get(v_b_2063_, 0);
v_start_2075_ = lean_ctor_get(v_b_2063_, 1);
v_stop_2076_ = lean_ctor_get(v_b_2063_, 2);
v___x_2077_ = lean_nat_dec_lt(v_start_2075_, v_stop_2076_);
if (v___x_2077_ == 0)
{
uint8_t v_tag_2078_; 
lean_dec(v_numParams_2061_);
lean_dec_ref(v_infos_2060_);
lean_dec_ref(v_a_2059_);
v_tag_2078_ = 0;
struct lean_results_1 _res = {v_b_2063_, v_tag_2078_};
return _res;
}
else
{
lean_object* v___x_2080_; uint8_t v_isShared_2081_; uint8_t v_isSharedCheck_2098_; 
lean_inc(v_stop_2076_);
lean_inc(v_start_2075_);
lean_inc_ref(v_array_2074_);
v_isSharedCheck_2098_ = !lean_is_exclusive(v_b_2063_);
if (v_isSharedCheck_2098_ == 0)
{
lean_object* v_unused_2099_; lean_object* v_unused_2100_; lean_object* v_unused_2101_; 
v_unused_2099_ = lean_ctor_get(v_b_2063_, 2);
lean_dec(v_unused_2099_);
v_unused_2100_ = lean_ctor_get(v_b_2063_, 1);
lean_dec(v_unused_2100_);
v_unused_2101_ = lean_ctor_get(v_b_2063_, 0);
lean_dec(v_unused_2101_);
v___x_2080_ = v_b_2063_;
v_isShared_2081_ = v_isSharedCheck_2098_;
goto v_resetjp_2079_;
}
else
{
lean_dec(v_b_2063_);
v___x_2080_ = lean_box(0);
v_isShared_2081_ = v_isSharedCheck_2098_;
goto v_resetjp_2079_;
}
v_resetjp_2079_:
{
lean_object* v___x_2082_; lean_object* v___x_2083_; lean_object* v___x_2084_; lean_object* v___x_2086_; 
v___x_2082_ = lean_array_fget(v_array_2074_, v_start_2075_);
v___x_2083_ = lean_unsigned_to_nat(1u);
v___x_2084_ = lean_nat_add(v_start_2075_, v___x_2083_);
lean_dec(v_start_2075_);
if (v_isShared_2081_ == 0)
{
lean_ctor_set(v___x_2080_, 1, v___x_2084_);
v___x_2086_ = v___x_2080_;
goto v_reusejp_2085_;
}
else
{
lean_object* v_reuseFailAlloc_2097_; 
v_reuseFailAlloc_2097_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_2097_, 0, v_array_2074_);
lean_ctor_set(v_reuseFailAlloc_2097_, 1, v___x_2084_);
lean_ctor_set(v_reuseFailAlloc_2097_, 2, v_stop_2076_);
v___x_2086_ = v_reuseFailAlloc_2097_;
goto v_reusejp_2085_;
}
v_reusejp_2085_:
{
lean_object* v___y_2087_; uint8_t v___y_2088_; 
lean_inc(v_head_2072_);
{
struct lean_results_1 _res = l_Lean_getConstInfoCtor___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_generateCoinductiveConstructors_spec__0(v_head_2072_, v___y_2064_, v___y_2065_, v___y_2066_, v___y_2067_, v___y_2068_, v___y_2069_);
v___y_2087_ = _res.v0;
v___y_2088_ = _res.v1;
}
if (v___y_2088_ == 0)
{
lean_object* v_toConstantVal_2089_; lean_object* v_name_2090_; lean_object* v___y_2091_; uint8_t v___y_2092_; 
v_toConstantVal_2089_ = lean_ctor_get(v_a_2059_, 0);
v_name_2090_ = lean_ctor_get(v_toConstantVal_2089_, 0);
lean_inc(v_name_2090_);
lean_inc(v_numParams_2061_);
lean_inc_ref(v_infos_2060_);
{
struct lean_results_1 _res = l___private_Lean_Elab_Coinductive_0__Lean_Elab_Command_generateCoinductiveConstructor(v_infos_2060_, v___x_2082_, v_numParams_2061_, v_name_2090_, v___y_2087_, v___y_2064_, v___y_2065_, v___y_2066_, v___y_2067_, v___y_2068_, v___y_2069_);
v___y_2091_ = _res.v0;
v___y_2092_ = _res.v1;
}
if (v___y_2092_ == 0)
{
lean_dec(v___y_2091_);
v_as_x27_2062_ = v_tail_2073_;
v_b_2063_ = v___x_2086_;
goto _start;
}
else
{
uint8_t v_tag_2095_; 
lean_dec_ref(v___x_2086_);
lean_dec(v_numParams_2061_);
lean_dec_ref(v_infos_2060_);
lean_dec_ref(v_a_2059_);
v_tag_2095_ = 1;
struct lean_results_1 _res = {v___y_2091_, v_tag_2095_};
return _res;
}
}
else
{
uint8_t v_tag_2096_; 
lean_dec_ref(v___x_2086_);
lean_dec(v___x_2082_);
lean_dec(v_numParams_2061_);
lean_dec_ref(v_infos_2060_);
lean_dec_ref(v_a_2059_);
v_tag_2096_ = 1;
struct lean_results_1 _res = {v___y_2087_, v_tag_2096_};
return _res;
}
}
}
}
}
else
{
uint8_t v_tag_2071_; 
lean_dec(v_numParams_2061_);
lean_dec_ref(v_infos_2060_);
lean_dec_ref(v_a_2059_);
v_tag_2071_ = 0;
struct lean_results_1 _res = {v_b_2063_, v_tag_2071_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_generateCoinductiveConstructors_spec__1___redArg___boxed(lean_object* v_a_2102_, lean_object* v_infos_2103_, lean_object* v_numParams_2104_, lean_object* v_as_x27_2105_, lean_object* v_b_2106_, lean_object* v___y_2107_, lean_object* v___y_2108_, lean_object* v___y_2109_, lean_object* v___y_2110_, lean_object* v___y_2111_, lean_object* v___y_2112_, lean_object* v___y_2113_){
_start:
{
lean_object* v_res_2114_; 
{
struct lean_results_1 _res = l_List_forIn_x27_loop___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_generateCoinductiveConstructors_spec__1___redArg(v_a_2102_, v_infos_2103_, v_numParams_2104_, v_as_x27_2105_, v_b_2106_, v___y_2107_, v___y_2108_, v___y_2109_, v___y_2110_, v___y_2111_, v___y_2112_);
v_res_2114_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2114_, 0, _res.v0);
}
lean_dec(v___y_2112_);
lean_dec_ref(v___y_2111_);
lean_dec(v___y_2110_);
lean_dec_ref(v___y_2109_);
lean_dec(v___y_2108_);
lean_dec_ref(v___y_2107_);
lean_dec(v_as_x27_2105_);
return v_res_2114_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_generateCoinductiveConstructors_spec__2(lean_object* v_infos_2115_, lean_object* v_numParams_2116_, lean_object* v_as_2117_, size_t v_sz_2118_, size_t v_i_2119_, lean_object* v_b_2120_, lean_object* v___y_2121_, lean_object* v___y_2122_, lean_object* v___y_2123_, lean_object* v___y_2124_, lean_object* v___y_2125_, lean_object* v___y_2126_){
_start:
{
uint8_t v___x_2128_; 
v___x_2128_ = lean_usize_dec_lt(v_i_2119_, v_sz_2118_);
if (v___x_2128_ == 0)
{
uint8_t v_tag_2129_; 
lean_dec(v_numParams_2116_);
lean_dec_ref(v_infos_2115_);
v_tag_2129_ = 0;
struct lean_results_1 _res = {v_b_2120_, v_tag_2129_};
return _res;
}
else
{
lean_object* v_array_2130_; lean_object* v_start_2131_; lean_object* v_stop_2132_; uint8_t v___x_2133_; 
v_array_2130_ = lean_ctor_get(v_b_2120_, 0);
v_start_2131_ = lean_ctor_get(v_b_2120_, 1);
v_stop_2132_ = lean_ctor_get(v_b_2120_, 2);
v___x_2133_ = lean_nat_dec_lt(v_start_2131_, v_stop_2132_);
if (v___x_2133_ == 0)
{
uint8_t v_tag_2134_; 
lean_dec(v_numParams_2116_);
lean_dec_ref(v_infos_2115_);
v_tag_2134_ = 0;
struct lean_results_1 _res = {v_b_2120_, v_tag_2134_};
return _res;
}
else
{
lean_object* v___x_2136_; uint8_t v_isShared_2137_; uint8_t v_isSharedCheck_2157_; 
lean_inc(v_stop_2132_);
lean_inc(v_start_2131_);
lean_inc_ref(v_array_2130_);
v_isSharedCheck_2157_ = !lean_is_exclusive(v_b_2120_);
if (v_isSharedCheck_2157_ == 0)
{
lean_object* v_unused_2158_; lean_object* v_unused_2159_; lean_object* v_unused_2160_; 
v_unused_2158_ = lean_ctor_get(v_b_2120_, 2);
lean_dec(v_unused_2158_);
v_unused_2159_ = lean_ctor_get(v_b_2120_, 1);
lean_dec(v_unused_2159_);
v_unused_2160_ = lean_ctor_get(v_b_2120_, 0);
lean_dec(v_unused_2160_);
v___x_2136_ = v_b_2120_;
v_isShared_2137_ = v_isSharedCheck_2157_;
goto v_resetjp_2135_;
}
else
{
lean_dec(v_b_2120_);
v___x_2136_ = lean_box(0);
v_isShared_2137_ = v_isSharedCheck_2157_;
goto v_resetjp_2135_;
}
v_resetjp_2135_:
{
lean_object* v___x_2138_; lean_object* v_ctorSyntax_2139_; lean_object* v_a_2140_; lean_object* v_ctors_2141_; lean_object* v___x_2142_; lean_object* v___x_2143_; lean_object* v___x_2144_; lean_object* v___x_2146_; 
v___x_2138_ = lean_array_fget_borrowed(v_array_2130_, v_start_2131_);
v_ctorSyntax_2139_ = lean_ctor_get(v___x_2138_, 4);
lean_inc_ref(v_ctorSyntax_2139_);
v_a_2140_ = lean_array_uget_borrowed(v_as_2117_, v_i_2119_);
v_ctors_2141_ = lean_ctor_get(v_a_2140_, 4);
v___x_2142_ = lean_array_get_size(v_ctorSyntax_2139_);
v___x_2143_ = lean_unsigned_to_nat(1u);
v___x_2144_ = lean_nat_add(v_start_2131_, v___x_2143_);
lean_dec(v_start_2131_);
if (v_isShared_2137_ == 0)
{
lean_ctor_set(v___x_2136_, 1, v___x_2144_);
v___x_2146_ = v___x_2136_;
goto v_reusejp_2145_;
}
else
{
lean_object* v_reuseFailAlloc_2156_; 
v_reuseFailAlloc_2156_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_2156_, 0, v_array_2130_);
lean_ctor_set(v_reuseFailAlloc_2156_, 1, v___x_2144_);
lean_ctor_set(v_reuseFailAlloc_2156_, 2, v_stop_2132_);
v___x_2146_ = v_reuseFailAlloc_2156_;
goto v_reusejp_2145_;
}
v_reusejp_2145_:
{
lean_object* v___x_2147_; lean_object* v___x_2148_; lean_object* v___y_2149_; uint8_t v___y_2150_; 
v___x_2147_ = lean_unsigned_to_nat(0u);
v___x_2148_ = l_Array_toSubarray___redArg(v_ctorSyntax_2139_, v___x_2147_, v___x_2142_);
lean_inc(v_numParams_2116_);
lean_inc_ref(v_infos_2115_);
lean_inc(v_a_2140_);
{
struct lean_results_1 _res = l_List_forIn_x27_loop___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_generateCoinductiveConstructors_spec__1___redArg(v_a_2140_, v_infos_2115_, v_numParams_2116_, v_ctors_2141_, v___x_2148_, v___y_2121_, v___y_2122_, v___y_2123_, v___y_2124_, v___y_2125_, v___y_2126_);
v___y_2149_ = _res.v0;
v___y_2150_ = _res.v1;
}
if (v___y_2150_ == 0)
{
size_t v___x_2151_; size_t v___x_2152_; 
lean_dec(v___y_2149_);
v___x_2151_ = ((size_t)1ULL);
v___x_2152_ = lean_usize_add(v_i_2119_, v___x_2151_);
v_i_2119_ = v___x_2152_;
v_b_2120_ = v___x_2146_;
goto _start;
}
else
{
uint8_t v_tag_2155_; 
lean_dec_ref(v___x_2146_);
lean_dec(v_numParams_2116_);
lean_dec_ref(v_infos_2115_);
v_tag_2155_ = 1;
struct lean_results_1 _res = {v___y_2149_, v_tag_2155_};
return _res;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_generateCoinductiveConstructors_spec__2___boxed(lean_object* v_infos_2161_, lean_object* v_numParams_2162_, lean_object* v_as_2163_, lean_object* v_sz_2164_, lean_object* v_i_2165_, lean_object* v_b_2166_, lean_object* v___y_2167_, lean_object* v___y_2168_, lean_object* v___y_2169_, lean_object* v___y_2170_, lean_object* v___y_2171_, lean_object* v___y_2172_, lean_object* v___y_2173_){
_start:
{
size_t v_sz_boxed_2174_; size_t v_i_boxed_2175_; lean_object* v_res_2176_; 
v_sz_boxed_2174_ = lean_unbox_usize(v_sz_2164_);
lean_dec(v_sz_2164_);
v_i_boxed_2175_ = lean_unbox_usize(v_i_2165_);
lean_dec(v_i_2165_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_generateCoinductiveConstructors_spec__2(v_infos_2161_, v_numParams_2162_, v_as_2163_, v_sz_boxed_2174_, v_i_boxed_2175_, v_b_2166_, v___y_2167_, v___y_2168_, v___y_2169_, v___y_2170_, v___y_2171_, v___y_2172_);
v_res_2176_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2176_, 0, _res.v0);
}
lean_dec(v___y_2172_);
lean_dec_ref(v___y_2171_);
lean_dec(v___y_2170_);
lean_dec_ref(v___y_2169_);
lean_dec(v___y_2168_);
lean_dec_ref(v___y_2167_);
lean_dec_ref(v_as_2163_);
return v_res_2176_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Coinductive_0__Lean_Elab_Command_generateCoinductiveConstructors(lean_object* v_numParams_2177_, lean_object* v_infos_2178_, lean_object* v_coinductiveElabData_2179_, lean_object* v_a_2180_, lean_object* v_a_2181_, lean_object* v_a_2182_, lean_object* v_a_2183_, lean_object* v_a_2184_, lean_object* v_a_2185_){
_start:
{
lean_object* v___x_2187_; lean_object* v___x_2188_; lean_object* v___x_2189_; size_t v_sz_2190_; size_t v___x_2191_; lean_object* v___y_2192_; uint8_t v___y_2193_; 
v___x_2187_ = lean_unsigned_to_nat(0u);
v___x_2188_ = lean_array_get_size(v_coinductiveElabData_2179_);
v___x_2189_ = l_Array_toSubarray___redArg(v_coinductiveElabData_2179_, v___x_2187_, v___x_2188_);
v_sz_2190_ = lean_array_size(v_infos_2178_);
v___x_2191_ = ((size_t)0ULL);
lean_inc_ref(v_infos_2178_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_generateCoinductiveConstructors_spec__2(v_infos_2178_, v_numParams_2177_, v_infos_2178_, v_sz_2190_, v___x_2191_, v___x_2189_, v_a_2180_, v_a_2181_, v_a_2182_, v_a_2183_, v_a_2184_, v_a_2185_);
v___y_2192_ = _res.v0;
v___y_2193_ = _res.v1;
}
lean_dec_ref(v_infos_2178_);
if (v___y_2193_ == 0)
{
lean_object* v___x_2194_; uint8_t v_tag_2195_; 
lean_dec(v___y_2192_);
v___x_2194_ = lean_box(0);
v_tag_2195_ = 0;
struct lean_results_1 _res = {v___x_2194_, v_tag_2195_};
return _res;
}
else
{
uint8_t v_tag_2196_; 
v_tag_2196_ = 1;
struct lean_results_1 _res = {v___y_2192_, v_tag_2196_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_Coinductive_0__Lean_Elab_Command_generateCoinductiveConstructors___boxed(lean_object* v_numParams_2197_, lean_object* v_infos_2198_, lean_object* v_coinductiveElabData_2199_, lean_object* v_a_2200_, lean_object* v_a_2201_, lean_object* v_a_2202_, lean_object* v_a_2203_, lean_object* v_a_2204_, lean_object* v_a_2205_, lean_object* v_a_2206_){
_start:
{
lean_object* v_res_2207_; 
{
struct lean_results_1 _res = l___private_Lean_Elab_Coinductive_0__Lean_Elab_Command_generateCoinductiveConstructors(v_numParams_2197_, v_infos_2198_, v_coinductiveElabData_2199_, v_a_2200_, v_a_2201_, v_a_2202_, v_a_2203_, v_a_2204_, v_a_2205_);
v_res_2207_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2207_, 0, _res.v0);
}
lean_dec(v_a_2205_);
lean_dec_ref(v_a_2204_);
lean_dec(v_a_2203_);
lean_dec_ref(v_a_2202_);
lean_dec(v_a_2201_);
lean_dec_ref(v_a_2200_);
return v_res_2207_;
}
}
LEAN_EXPORT struct lean_results_1 l_List_forIn_x27_loop___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_generateCoinductiveConstructors_spec__1(lean_object* v_a_2208_, lean_object* v_infos_2209_, lean_object* v_numParams_2210_, lean_object* v_as_2211_, lean_object* v_as_x27_2212_, lean_object* v_b_2213_, lean_object* v_a_2214_, lean_object* v___y_2215_, lean_object* v___y_2216_, lean_object* v___y_2217_, lean_object* v___y_2218_, lean_object* v___y_2219_, lean_object* v___y_2220_){
_start:
{
return l_List_forIn_x27_loop___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_generateCoinductiveConstructors_spec__1___redArg(v_a_2208_, v_infos_2209_, v_numParams_2210_, v_as_x27_2212_, v_b_2213_, v___y_2215_, v___y_2216_, v___y_2217_, v___y_2218_, v___y_2219_, v___y_2220_);
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_generateCoinductiveConstructors_spec__1___boxed(lean_object* v_a_2224_, lean_object* v_infos_2225_, lean_object* v_numParams_2226_, lean_object* v_as_2227_, lean_object* v_as_x27_2228_, lean_object* v_b_2229_, lean_object* v_a_2230_, lean_object* v___y_2231_, lean_object* v___y_2232_, lean_object* v___y_2233_, lean_object* v___y_2234_, lean_object* v___y_2235_, lean_object* v___y_2236_, lean_object* v___y_2237_){
_start:
{
lean_object* v_res_2238_; 
{
struct lean_results_1 _res = l_List_forIn_x27_loop___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_generateCoinductiveConstructors_spec__1(v_a_2224_, v_infos_2225_, v_numParams_2226_, v_as_2227_, v_as_x27_2228_, v_b_2229_, v_a_2230_, v___y_2231_, v___y_2232_, v___y_2233_, v___y_2234_, v___y_2235_, v___y_2236_);
v_res_2238_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2238_, 0, _res.v0);
}
lean_dec(v___y_2236_);
lean_dec_ref(v___y_2235_);
lean_dec(v___y_2234_);
lean_dec_ref(v___y_2233_);
lean_dec(v___y_2232_);
lean_dec_ref(v___y_2231_);
lean_dec(v_as_x27_2228_);
lean_dec(v_as_2227_);
return v_res_2238_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_getConstInfoCtor___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_generateCoinductiveConstructors_spec__0_spec__0(lean_object* v_00_u03b1_2239_, lean_object* v_msg_2240_, lean_object* v___y_2241_, lean_object* v___y_2242_, lean_object* v___y_2243_, lean_object* v___y_2244_, lean_object* v___y_2245_, lean_object* v___y_2246_){
_start:
{
return l_Lean_throwError___at___00Lean_getConstInfoCtor___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_generateCoinductiveConstructors_spec__0_spec__0___redArg(v_msg_2240_, v___y_2241_, v___y_2242_, v___y_2243_, v___y_2244_, v___y_2245_, v___y_2246_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_getConstInfoCtor___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_generateCoinductiveConstructors_spec__0_spec__0___boxed(lean_object* v_00_u03b1_2250_, lean_object* v_msg_2251_, lean_object* v___y_2252_, lean_object* v___y_2253_, lean_object* v___y_2254_, lean_object* v___y_2255_, lean_object* v___y_2256_, lean_object* v___y_2257_, lean_object* v___y_2258_){
_start:
{
lean_object* v_res_2259_; 
{
struct lean_results_1 _res = l_Lean_throwError___at___00Lean_getConstInfoCtor___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_generateCoinductiveConstructors_spec__0_spec__0(v_00_u03b1_2250_, v_msg_2251_, v___y_2252_, v___y_2253_, v___y_2254_, v___y_2255_, v___y_2256_, v___y_2257_);
v_res_2259_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2259_, 0, _res.v0);
}
lean_dec(v___y_2257_);
lean_dec_ref(v___y_2256_);
lean_dec(v___y_2255_);
lean_dec_ref(v___y_2254_);
lean_dec(v___y_2253_);
lean_dec_ref(v___y_2252_);
return v_res_2259_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_getConstInfoCtor___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_generateCoinductiveConstructors_spec__0_spec__0_spec__1(lean_object* v_msgData_2260_, lean_object* v_macroStack_2261_, lean_object* v___y_2262_, lean_object* v___y_2263_, lean_object* v___y_2264_, lean_object* v___y_2265_, lean_object* v___y_2266_, lean_object* v___y_2267_){
_start:
{
return l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_getConstInfoCtor___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_generateCoinductiveConstructors_spec__0_spec__0_spec__1___redArg(v_msgData_2260_, v_macroStack_2261_, v___y_2266_);
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_getConstInfoCtor___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_generateCoinductiveConstructors_spec__0_spec__0_spec__1___boxed(lean_object* v_msgData_2271_, lean_object* v_macroStack_2272_, lean_object* v___y_2273_, lean_object* v___y_2274_, lean_object* v___y_2275_, lean_object* v___y_2276_, lean_object* v___y_2277_, lean_object* v___y_2278_, lean_object* v___y_2279_){
_start:
{
lean_object* v_res_2280_; 
{
struct lean_results_1 _res = l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_getConstInfoCtor___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_generateCoinductiveConstructors_spec__0_spec__0_spec__1(v_msgData_2271_, v_macroStack_2272_, v___y_2273_, v___y_2274_, v___y_2275_, v___y_2276_, v___y_2277_, v___y_2278_);
v_res_2280_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2280_, 0, _res.v0);
}
lean_dec(v___y_2278_);
lean_dec_ref(v___y_2277_);
lean_dec(v___y_2276_);
lean_dec_ref(v___y_2275_);
lean_dec(v___y_2274_);
lean_dec_ref(v___y_2273_);
return v_res_2280_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_withContext___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_mkCasesOnCoinductive_spec__4___redArg(lean_object* v_mvarId_2281_, lean_object* v_x_2282_, lean_object* v___y_2283_, lean_object* v___y_2284_, lean_object* v___y_2285_, lean_object* v___y_2286_){
_start:
{
lean_object* v___y_2288_; uint8_t v___y_2289_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Basic_0__Lean_Meta_withMVarContextImp(lean_box(0), v_mvarId_2281_, v_x_2282_, v___y_2283_, v___y_2284_, v___y_2285_, v___y_2286_);
v___y_2288_ = _res.v0;
v___y_2289_ = _res.v1;
}
if (v___y_2289_ == 0)
{
uint8_t v_tag_2290_; 
v_tag_2290_ = 0;
struct lean_results_1 _res = {v___y_2288_, v_tag_2290_};
return _res;
}
else
{
uint8_t v_tag_2291_; 
v_tag_2291_ = 1;
struct lean_results_1 _res = {v___y_2288_, v_tag_2291_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_mkCasesOnCoinductive_spec__4___redArg___boxed(lean_object* v_mvarId_2292_, lean_object* v_x_2293_, lean_object* v___y_2294_, lean_object* v___y_2295_, lean_object* v___y_2296_, lean_object* v___y_2297_, lean_object* v___y_2298_){
_start:
{
lean_object* v_res_2299_; 
{
struct lean_results_1 _res = l_Lean_MVarId_withContext___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_mkCasesOnCoinductive_spec__4___redArg(v_mvarId_2292_, v_x_2293_, v___y_2294_, v___y_2295_, v___y_2296_, v___y_2297_);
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
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_withContext___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_mkCasesOnCoinductive_spec__4(lean_object* v_00_u03b1_2300_, lean_object* v_mvarId_2301_, lean_object* v_x_2302_, lean_object* v___y_2303_, lean_object* v___y_2304_, lean_object* v___y_2305_, lean_object* v___y_2306_){
_start:
{
return l_Lean_MVarId_withContext___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_mkCasesOnCoinductive_spec__4___redArg(v_mvarId_2301_, v_x_2302_, v___y_2303_, v___y_2304_, v___y_2305_, v___y_2306_);
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_mkCasesOnCoinductive_spec__4___boxed(lean_object* v_00_u03b1_2310_, lean_object* v_mvarId_2311_, lean_object* v_x_2312_, lean_object* v___y_2313_, lean_object* v___y_2314_, lean_object* v___y_2315_, lean_object* v___y_2316_, lean_object* v___y_2317_){
_start:
{
lean_object* v_res_2318_; 
{
struct lean_results_1 _res = l_Lean_MVarId_withContext___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_mkCasesOnCoinductive_spec__4(v_00_u03b1_2310_, v_mvarId_2311_, v_x_2312_, v___y_2313_, v___y_2314_, v___y_2315_, v___y_2316_);
v_res_2318_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2318_, 0, _res.v0);
}
lean_dec(v___y_2316_);
lean_dec_ref(v___y_2315_);
lean_dec(v___y_2314_);
lean_dec_ref(v___y_2313_);
return v_res_2318_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_forallBoundedTelescope___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_mkCasesOnCoinductive_spec__5___redArg(lean_object* v_type_2319_, lean_object* v_maxFVars_x3f_2320_, lean_object* v_k_2321_, uint8_t v_cleanupAnnotations_2322_, uint8_t v_whnfType_2323_, lean_object* v___y_2324_, lean_object* v___y_2325_, lean_object* v___y_2326_, lean_object* v___y_2327_){
_start:
{
lean_object* v___f_2329_; lean_object* v___y_2330_; uint8_t v___y_2331_; 
v___f_2329_ = lean_alloc_closure((void*)(l_Lean_Meta_forallTelescopeReducing___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_generateEqLemmas_spec__6___redArg___lam__0___boxed), 8, 1);
lean_closure_set(v___f_2329_, 0, v_k_2321_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Basic_0__Lean_Meta_forallTelescopeReducingAux(lean_box(0), v_type_2319_, v_maxFVars_x3f_2320_, v___f_2329_, v_cleanupAnnotations_2322_, v_whnfType_2323_, v___y_2324_, v___y_2325_, v___y_2326_, v___y_2327_);
v___y_2330_ = _res.v0;
v___y_2331_ = _res.v1;
}
if (v___y_2331_ == 0)
{
uint8_t v_tag_2332_; 
v_tag_2332_ = 0;
struct lean_results_1 _res = {v___y_2330_, v_tag_2332_};
return _res;
}
else
{
uint8_t v_tag_2333_; 
v_tag_2333_ = 1;
struct lean_results_1 _res = {v___y_2330_, v_tag_2333_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_forallBoundedTelescope___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_mkCasesOnCoinductive_spec__5___redArg___boxed(lean_object* v_type_2334_, lean_object* v_maxFVars_x3f_2335_, lean_object* v_k_2336_, lean_object* v_cleanupAnnotations_2337_, lean_object* v_whnfType_2338_, lean_object* v___y_2339_, lean_object* v___y_2340_, lean_object* v___y_2341_, lean_object* v___y_2342_, lean_object* v___y_2343_){
_start:
{
uint8_t v_cleanupAnnotations_boxed_2344_; uint8_t v_whnfType_boxed_2345_; lean_object* v_res_2346_; 
v_cleanupAnnotations_boxed_2344_ = lean_unbox(v_cleanupAnnotations_2337_);
v_whnfType_boxed_2345_ = lean_unbox(v_whnfType_2338_);
{
struct lean_results_1 _res = l_Lean_Meta_forallBoundedTelescope___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_mkCasesOnCoinductive_spec__5___redArg(v_type_2334_, v_maxFVars_x3f_2335_, v_k_2336_, v_cleanupAnnotations_boxed_2344_, v_whnfType_boxed_2345_, v___y_2339_, v___y_2340_, v___y_2341_, v___y_2342_);
v_res_2346_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2346_, 0, _res.v0);
}
lean_dec(v___y_2342_);
lean_dec_ref(v___y_2341_);
lean_dec(v___y_2340_);
lean_dec_ref(v___y_2339_);
return v_res_2346_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_forallBoundedTelescope___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_mkCasesOnCoinductive_spec__5(lean_object* v_00_u03b1_2347_, lean_object* v_type_2348_, lean_object* v_maxFVars_x3f_2349_, lean_object* v_k_2350_, uint8_t v_cleanupAnnotations_2351_, uint8_t v_whnfType_2352_, lean_object* v___y_2353_, lean_object* v___y_2354_, lean_object* v___y_2355_, lean_object* v___y_2356_){
_start:
{
return l_Lean_Meta_forallBoundedTelescope___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_mkCasesOnCoinductive_spec__5___redArg(v_type_2348_, v_maxFVars_x3f_2349_, v_k_2350_, v_cleanupAnnotations_2351_, v_whnfType_2352_, v___y_2353_, v___y_2354_, v___y_2355_, v___y_2356_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_forallBoundedTelescope___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_mkCasesOnCoinductive_spec__5___boxed(lean_object* v_00_u03b1_2360_, lean_object* v_type_2361_, lean_object* v_maxFVars_x3f_2362_, lean_object* v_k_2363_, lean_object* v_cleanupAnnotations_2364_, lean_object* v_whnfType_2365_, lean_object* v___y_2366_, lean_object* v___y_2367_, lean_object* v___y_2368_, lean_object* v___y_2369_, lean_object* v___y_2370_){
_start:
{
uint8_t v_cleanupAnnotations_boxed_2371_; uint8_t v_whnfType_boxed_2372_; lean_object* v_res_2373_; 
v_cleanupAnnotations_boxed_2371_ = lean_unbox(v_cleanupAnnotations_2364_);
v_whnfType_boxed_2372_ = lean_unbox(v_whnfType_2365_);
{
struct lean_results_1 _res = l_Lean_Meta_forallBoundedTelescope___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_mkCasesOnCoinductive_spec__5(v_00_u03b1_2360_, v_type_2361_, v_maxFVars_x3f_2362_, v_k_2363_, v_cleanupAnnotations_boxed_2371_, v_whnfType_boxed_2372_, v___y_2366_, v___y_2367_, v___y_2368_, v___y_2369_);
v_res_2373_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2373_, 0, _res.v0);
}
lean_dec(v___y_2369_);
lean_dec_ref(v___y_2368_);
lean_dec(v___y_2367_);
lean_dec_ref(v___y_2366_);
return v_res_2373_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_mkCasesOnCoinductive_spec__2_spec__2_spec__5_spec__9_spec__12___redArg(lean_object* v_ref_2374_, lean_object* v_msg_2375_, lean_object* v___y_2376_, lean_object* v___y_2377_, lean_object* v___y_2378_, lean_object* v___y_2379_){
_start:
{
lean_object* v_toCold_2381_; lean_object* v_currRecDepth_2382_; lean_object* v_ref_2383_; uint16_t v_optionFlags_2384_; uint8_t v_suppressElabErrors_2385_; uint8_t v_checkDeprecated_2386_; uint8_t v_isRecordingDeps_2387_; lean_object* v_ref_2388_; lean_object* v___x_2389_; lean_object* v___y_2390_; uint8_t v___y_2391_; 
v_toCold_2381_ = lean_ctor_get(v___y_2378_, 0);
v_currRecDepth_2382_ = lean_ctor_get(v___y_2378_, 1);
v_ref_2383_ = lean_ctor_get(v___y_2378_, 2);
v_optionFlags_2384_ = lean_ctor_get_uint16(v___y_2378_, sizeof(void*)*3);
v_suppressElabErrors_2385_ = lean_ctor_get_uint8(v___y_2378_, sizeof(void*)*3 + 2);
v_checkDeprecated_2386_ = lean_ctor_get_uint8(v___y_2378_, sizeof(void*)*3 + 3);
v_isRecordingDeps_2387_ = lean_ctor_get_uint8(v___y_2378_, sizeof(void*)*3 + 4);
v_ref_2388_ = l_Lean_replaceRef(v_ref_2374_, v_ref_2383_);
lean_inc(v_currRecDepth_2382_);
lean_inc_ref(v_toCold_2381_);
v___x_2389_ = lean_alloc_ctor(0, 3, 5);
lean_ctor_set(v___x_2389_, 0, v_toCold_2381_);
lean_ctor_set(v___x_2389_, 1, v_currRecDepth_2382_);
lean_ctor_set(v___x_2389_, 2, v_ref_2388_);
lean_ctor_set_uint16(v___x_2389_, sizeof(void*)*3, v_optionFlags_2384_);
lean_ctor_set_uint8(v___x_2389_, sizeof(void*)*3 + 2, v_suppressElabErrors_2385_);
lean_ctor_set_uint8(v___x_2389_, sizeof(void*)*3 + 3, v_checkDeprecated_2386_);
lean_ctor_set_uint8(v___x_2389_, sizeof(void*)*3 + 4, v_isRecordingDeps_2387_);
{
struct lean_results_1 _res = l_Lean_throwError___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_generateEqLemmas_spec__1___redArg(v_msg_2375_, v___y_2376_, v___y_2377_, v___x_2389_, v___y_2379_);
v___y_2390_ = _res.v0;
v___y_2391_ = _res.v1;
}
lean_dec_ref_known(v___x_2389_, 3);
struct lean_results_1 _res = {v___y_2390_, v___y_2391_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_mkCasesOnCoinductive_spec__2_spec__2_spec__5_spec__9_spec__12___redArg___boxed(lean_object* v_ref_2392_, lean_object* v_msg_2393_, lean_object* v___y_2394_, lean_object* v___y_2395_, lean_object* v___y_2396_, lean_object* v___y_2397_, lean_object* v___y_2398_){
_start:
{
lean_object* v_res_2399_; 
{
struct lean_results_1 _res = l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_mkCasesOnCoinductive_spec__2_spec__2_spec__5_spec__9_spec__12___redArg(v_ref_2392_, v_msg_2393_, v___y_2394_, v___y_2395_, v___y_2396_, v___y_2397_);
v_res_2399_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2399_, 0, _res.v0);
}
lean_dec(v___y_2397_);
lean_dec_ref(v___y_2396_);
lean_dec(v___y_2395_);
lean_dec_ref(v___y_2394_);
lean_dec(v_ref_2392_);
return v_res_2399_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_mkCasesOnCoinductive_spec__2_spec__2_spec__5_spec__9_spec__11_spec__12___redArg___closed__0(void){
_start:
{
lean_object* v___x_2400_; 
v___x_2400_ = l_Lean_PersistentHashMap_mkEmptyEntriesArray___redArg();
return v___x_2400_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_mkCasesOnCoinductive_spec__2_spec__2_spec__5_spec__9_spec__11_spec__12___redArg___closed__1(void){
_start:
{
lean_object* v___x_2401_; lean_object* v___x_2402_; 
v___x_2401_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_mkCasesOnCoinductive_spec__2_spec__2_spec__5_spec__9_spec__11_spec__12___redArg___closed__0, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_mkCasesOnCoinductive_spec__2_spec__2_spec__5_spec__9_spec__11_spec__12___redArg___closed__0_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_mkCasesOnCoinductive_spec__2_spec__2_spec__5_spec__9_spec__11_spec__12___redArg___closed__0);
v___x_2402_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2402_, 0, v___x_2401_);
return v___x_2402_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_mkCasesOnCoinductive_spec__2_spec__2_spec__5_spec__9_spec__11_spec__12___redArg___closed__2(void){
_start:
{
lean_object* v___x_2403_; lean_object* v___x_2404_; lean_object* v___x_2405_; 
v___x_2403_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_mkCasesOnCoinductive_spec__2_spec__2_spec__5_spec__9_spec__11_spec__12___redArg___closed__1, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_mkCasesOnCoinductive_spec__2_spec__2_spec__5_spec__9_spec__11_spec__12___redArg___closed__1_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_mkCasesOnCoinductive_spec__2_spec__2_spec__5_spec__9_spec__11_spec__12___redArg___closed__1);
v___x_2404_ = lean_unsigned_to_nat(0u);
v___x_2405_ = lean_alloc_ctor(0, 11, 0);
lean_ctor_set(v___x_2405_, 0, v___x_2404_);
lean_ctor_set(v___x_2405_, 1, v___x_2404_);
lean_ctor_set(v___x_2405_, 2, v___x_2404_);
lean_ctor_set(v___x_2405_, 3, v___x_2404_);
lean_ctor_set(v___x_2405_, 4, v___x_2403_);
lean_ctor_set(v___x_2405_, 5, v___x_2403_);
lean_ctor_set(v___x_2405_, 6, v___x_2403_);
lean_ctor_set(v___x_2405_, 7, v___x_2403_);
lean_ctor_set(v___x_2405_, 8, v___x_2403_);
lean_ctor_set(v___x_2405_, 9, v___x_2403_);
lean_ctor_set(v___x_2405_, 10, v___x_2403_);
return v___x_2405_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_mkCasesOnCoinductive_spec__2_spec__2_spec__5_spec__9_spec__11_spec__12___redArg___closed__3(void){
_start:
{
lean_object* v___x_2406_; lean_object* v___x_2407_; lean_object* v___x_2408_; 
v___x_2406_ = lean_unsigned_to_nat(32u);
v___x_2407_ = lean_mk_empty_array_with_capacity(v___x_2406_);
v___x_2408_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2408_, 0, v___x_2407_);
return v___x_2408_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_mkCasesOnCoinductive_spec__2_spec__2_spec__5_spec__9_spec__11_spec__12___redArg___closed__4(void){
_start:
{
size_t v___x_2409_; lean_object* v___x_2410_; lean_object* v___x_2411_; lean_object* v___x_2412_; lean_object* v___x_2413_; lean_object* v___x_2414_; 
v___x_2409_ = ((size_t)5ULL);
v___x_2410_ = lean_unsigned_to_nat(0u);
v___x_2411_ = lean_unsigned_to_nat(32u);
v___x_2412_ = lean_mk_empty_array_with_capacity(v___x_2411_);
v___x_2413_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_mkCasesOnCoinductive_spec__2_spec__2_spec__5_spec__9_spec__11_spec__12___redArg___closed__3, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_mkCasesOnCoinductive_spec__2_spec__2_spec__5_spec__9_spec__11_spec__12___redArg___closed__3_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_mkCasesOnCoinductive_spec__2_spec__2_spec__5_spec__9_spec__11_spec__12___redArg___closed__3);
v___x_2414_ = lean_alloc_ctor(0, 4, sizeof(size_t)*1);
lean_ctor_set(v___x_2414_, 0, v___x_2413_);
lean_ctor_set(v___x_2414_, 1, v___x_2412_);
lean_ctor_set(v___x_2414_, 2, v___x_2410_);
lean_ctor_set(v___x_2414_, 3, v___x_2410_);
lean_ctor_set_usize(v___x_2414_, 4, v___x_2409_);
return v___x_2414_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_mkCasesOnCoinductive_spec__2_spec__2_spec__5_spec__9_spec__11_spec__12___redArg___closed__5(void){
_start:
{
lean_object* v___x_2415_; lean_object* v___x_2416_; lean_object* v___x_2417_; lean_object* v___x_2418_; 
v___x_2415_ = lean_box(1);
v___x_2416_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_mkCasesOnCoinductive_spec__2_spec__2_spec__5_spec__9_spec__11_spec__12___redArg___closed__4, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_mkCasesOnCoinductive_spec__2_spec__2_spec__5_spec__9_spec__11_spec__12___redArg___closed__4_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_mkCasesOnCoinductive_spec__2_spec__2_spec__5_spec__9_spec__11_spec__12___redArg___closed__4);
v___x_2417_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_mkCasesOnCoinductive_spec__2_spec__2_spec__5_spec__9_spec__11_spec__12___redArg___closed__1, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_mkCasesOnCoinductive_spec__2_spec__2_spec__5_spec__9_spec__11_spec__12___redArg___closed__1_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_mkCasesOnCoinductive_spec__2_spec__2_spec__5_spec__9_spec__11_spec__12___redArg___closed__1);
v___x_2418_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_2418_, 0, v___x_2417_);
lean_ctor_set(v___x_2418_, 1, v___x_2416_);
lean_ctor_set(v___x_2418_, 2, v___x_2415_);
return v___x_2418_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_mkCasesOnCoinductive_spec__2_spec__2_spec__5_spec__9_spec__11_spec__12___redArg___closed__7(void){
_start:
{
lean_object* v___x_2420_; lean_object* v___x_2421_; 
v___x_2420_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_mkCasesOnCoinductive_spec__2_spec__2_spec__5_spec__9_spec__11_spec__12___redArg___closed__6));
v___x_2421_ = l_Lean_stringToMessageData(v___x_2420_);
return v___x_2421_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_mkCasesOnCoinductive_spec__2_spec__2_spec__5_spec__9_spec__11_spec__12___redArg___closed__9(void){
_start:
{
lean_object* v___x_2423_; lean_object* v___x_2424_; 
v___x_2423_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_mkCasesOnCoinductive_spec__2_spec__2_spec__5_spec__9_spec__11_spec__12___redArg___closed__8));
v___x_2424_ = l_Lean_stringToMessageData(v___x_2423_);
return v___x_2424_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_mkCasesOnCoinductive_spec__2_spec__2_spec__5_spec__9_spec__11_spec__12___redArg___closed__11(void){
_start:
{
lean_object* v___x_2426_; lean_object* v___x_2427_; 
v___x_2426_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_mkCasesOnCoinductive_spec__2_spec__2_spec__5_spec__9_spec__11_spec__12___redArg___closed__10));
v___x_2427_ = l_Lean_stringToMessageData(v___x_2426_);
return v___x_2427_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_mkCasesOnCoinductive_spec__2_spec__2_spec__5_spec__9_spec__11_spec__12___redArg___closed__13(void){
_start:
{
lean_object* v___x_2429_; lean_object* v___x_2430_; 
v___x_2429_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_mkCasesOnCoinductive_spec__2_spec__2_spec__5_spec__9_spec__11_spec__12___redArg___closed__12));
v___x_2430_ = l_Lean_stringToMessageData(v___x_2429_);
return v___x_2430_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_mkCasesOnCoinductive_spec__2_spec__2_spec__5_spec__9_spec__11_spec__12___redArg___closed__15(void){
_start:
{
lean_object* v___x_2432_; lean_object* v___x_2433_; 
v___x_2432_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_mkCasesOnCoinductive_spec__2_spec__2_spec__5_spec__9_spec__11_spec__12___redArg___closed__14));
v___x_2433_ = l_Lean_stringToMessageData(v___x_2432_);
return v___x_2433_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_mkCasesOnCoinductive_spec__2_spec__2_spec__5_spec__9_spec__11_spec__12___redArg___closed__17(void){
_start:
{
lean_object* v___x_2435_; lean_object* v___x_2436_; 
v___x_2435_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_mkCasesOnCoinductive_spec__2_spec__2_spec__5_spec__9_spec__11_spec__12___redArg___closed__16));
v___x_2436_ = l_Lean_stringToMessageData(v___x_2435_);
return v___x_2436_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_mkCasesOnCoinductive_spec__2_spec__2_spec__5_spec__9_spec__11_spec__12___redArg___closed__19(void){
_start:
{
lean_object* v___x_2438_; lean_object* v___x_2439_; 
v___x_2438_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_mkCasesOnCoinductive_spec__2_spec__2_spec__5_spec__9_spec__11_spec__12___redArg___closed__18));
v___x_2439_ = l_Lean_stringToMessageData(v___x_2438_);
return v___x_2439_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_mkCasesOnCoinductive_spec__2_spec__2_spec__5_spec__9_spec__11_spec__12___redArg___closed__21(void){
_start:
{
lean_object* v___x_2441_; lean_object* v___x_2442_; 
v___x_2441_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_mkCasesOnCoinductive_spec__2_spec__2_spec__5_spec__9_spec__11_spec__12___redArg___closed__20));
v___x_2442_ = l_Lean_stringToMessageData(v___x_2441_);
return v___x_2442_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_mkCasesOnCoinductive_spec__2_spec__2_spec__5_spec__9_spec__11_spec__12___redArg___closed__23(void){
_start:
{
lean_object* v___x_2444_; lean_object* v___x_2445_; 
v___x_2444_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_mkCasesOnCoinductive_spec__2_spec__2_spec__5_spec__9_spec__11_spec__12___redArg___closed__22));
v___x_2445_ = l_Lean_stringToMessageData(v___x_2444_);
return v___x_2445_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_mkCasesOnCoinductive_spec__2_spec__2_spec__5_spec__9_spec__11_spec__12___redArg___closed__25(void){
_start:
{
lean_object* v___x_2447_; lean_object* v___x_2448_; 
v___x_2447_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_mkCasesOnCoinductive_spec__2_spec__2_spec__5_spec__9_spec__11_spec__12___redArg___closed__24));
v___x_2448_ = l_Lean_stringToMessageData(v___x_2447_);
return v___x_2448_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_mkCasesOnCoinductive_spec__2_spec__2_spec__5_spec__9_spec__11_spec__12___redArg___closed__27(void){
_start:
{
lean_object* v___x_2450_; lean_object* v___x_2451_; 
v___x_2450_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_mkCasesOnCoinductive_spec__2_spec__2_spec__5_spec__9_spec__11_spec__12___redArg___closed__26));
v___x_2451_ = l_Lean_stringToMessageData(v___x_2450_);
return v___x_2451_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_mkCasesOnCoinductive_spec__2_spec__2_spec__5_spec__9_spec__11_spec__12___redArg(lean_object* v_msg_2452_, lean_object* v_declHint_2453_, lean_object* v___y_2454_){
_start:
{
lean_object* v___x_2456_; lean_object* v___x_2457_; lean_object* v_env_2458_; uint8_t v___x_2459_; 
v___x_2456_ = lean_box(0);
v___x_2457_ = lean_st_ref_get(v___y_2454_);
v_env_2458_ = lean_ctor_get(v___x_2457_, 0);
lean_inc_ref(v_env_2458_);
lean_dec(v___x_2457_);
v___x_2459_ = l_Lean_Name_isAnonymous(v_declHint_2453_);
if (v___x_2459_ == 0)
{
uint8_t v_isExporting_2460_; 
v_isExporting_2460_ = lean_ctor_get_uint8(v_env_2458_, sizeof(void*)*13);
if (v_isExporting_2460_ == 0)
{
uint8_t v_tag_2461_; 
lean_dec_ref(v_env_2458_);
lean_dec(v_declHint_2453_);
v_tag_2461_ = 0;
struct lean_results_1 _res = {v_msg_2452_, v_tag_2461_};
return _res;
}
else
{
lean_object* v___x_2462_; uint8_t v___x_2463_; 
lean_inc_ref(v_env_2458_);
v___x_2462_ = l_Lean_Environment_setExporting(v_env_2458_, v___x_2459_);
v___x_2463_ = l_Lean_Environment_contains(v___x_2462_, v_declHint_2453_, v_isExporting_2460_);
if (v___x_2463_ == 0)
{
uint8_t v_tag_2464_; 
lean_dec_ref(v___x_2462_);
lean_dec_ref(v_env_2458_);
lean_dec(v_declHint_2453_);
v_tag_2464_ = 0;
struct lean_results_1 _res = {v_msg_2452_, v_tag_2464_};
return _res;
}
else
{
lean_object* v___x_2465_; lean_object* v___x_2466_; lean_object* v___x_2467_; lean_object* v___x_2468_; lean_object* v___x_2469_; lean_object* v_c_2470_; lean_object* v___x_2471_; 
v___x_2465_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_mkCasesOnCoinductive_spec__2_spec__2_spec__5_spec__9_spec__11_spec__12___redArg___closed__2, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_mkCasesOnCoinductive_spec__2_spec__2_spec__5_spec__9_spec__11_spec__12___redArg___closed__2_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_mkCasesOnCoinductive_spec__2_spec__2_spec__5_spec__9_spec__11_spec__12___redArg___closed__2);
v___x_2466_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_mkCasesOnCoinductive_spec__2_spec__2_spec__5_spec__9_spec__11_spec__12___redArg___closed__5, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_mkCasesOnCoinductive_spec__2_spec__2_spec__5_spec__9_spec__11_spec__12___redArg___closed__5_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_mkCasesOnCoinductive_spec__2_spec__2_spec__5_spec__9_spec__11_spec__12___redArg___closed__5);
v___x_2467_ = l_Lean_Options_empty;
lean_inc_ref(v___x_2462_);
v___x_2468_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_2468_, 0, v___x_2462_);
lean_ctor_set(v___x_2468_, 1, v___x_2465_);
lean_ctor_set(v___x_2468_, 2, v___x_2466_);
lean_ctor_set(v___x_2468_, 3, v___x_2467_);
lean_inc(v_declHint_2453_);
v___x_2469_ = l_Lean_MessageData_ofConstName(v_declHint_2453_, v___x_2459_);
v_c_2470_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v_c_2470_, 0, v___x_2468_);
lean_ctor_set(v_c_2470_, 1, v___x_2469_);
v___x_2471_ = l_Lean_Environment_getModuleIdxFor_x3f(v___x_2462_, v_declHint_2453_);
lean_dec_ref(v___x_2462_);
if (!lean_is_scalar(v___x_2471_))
{
lean_object* v_val_2479_; lean_object* v___x_2480_; lean_object* v_modules_2481_; lean_object* v_moduleNames_2482_; lean_object* v_mod_2483_; uint8_t v___x_2496_; 
v_val_2479_ = lean_ctor_get(v___x_2471_, 0);
lean_inc(v_val_2479_);
lean_dec_ref_known(v___x_2471_, 1);
v___x_2480_ = l_Lean_Environment_header(v_env_2458_);
lean_dec_ref(v_env_2458_);
v_modules_2481_ = lean_ctor_get(v___x_2480_, 3);
lean_inc_ref(v_modules_2481_);
v_moduleNames_2482_ = lean_ctor_get(v___x_2480_, 4);
lean_inc_ref(v_moduleNames_2482_);
lean_dec_ref(v___x_2480_);
v_mod_2483_ = lean_array_get(v___x_2456_, v_moduleNames_2482_, v_val_2479_);
lean_dec_ref(v_moduleNames_2482_);
v___x_2496_ = l_Lean_isPrivateName(v_declHint_2453_);
lean_dec(v_declHint_2453_);
if (v___x_2496_ == 0)
{
lean_object* v___x_2497_; uint8_t v___x_2498_; 
v___x_2497_ = lean_array_get_size(v_modules_2481_);
v___x_2498_ = lean_nat_dec_lt(v_val_2479_, v___x_2497_);
if (v___x_2498_ == 0)
{
lean_dec_ref(v_modules_2481_);
lean_dec(v_val_2479_);
goto v___jp_2484_;
}
else
{
lean_object* v___x_2499_; lean_object* v_toImport_2500_; uint8_t v_isExported_2501_; 
v___x_2499_ = lean_array_fget(v_modules_2481_, v_val_2479_);
lean_dec(v_val_2479_);
lean_dec_ref(v_modules_2481_);
v_toImport_2500_ = lean_ctor_get(v___x_2499_, 0);
lean_inc_ref(v_toImport_2500_);
lean_dec(v___x_2499_);
v_isExported_2501_ = lean_ctor_get_uint8(v_toImport_2500_, sizeof(void*)*1 + 1);
lean_dec_ref(v_toImport_2500_);
if (v_isExported_2501_ == 0)
{
goto v___jp_2484_;
}
else
{
lean_object* v___x_2502_; lean_object* v___x_2503_; lean_object* v___x_2504_; lean_object* v___x_2505_; lean_object* v___x_2506_; lean_object* v___x_2507_; lean_object* v___x_2508_; lean_object* v___x_2509_; lean_object* v___x_2510_; lean_object* v___x_2511_; lean_object* v___x_2512_; lean_object* v___x_2513_; lean_object* v___x_2514_; uint8_t v_tag_2515_; 
v___x_2502_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_mkCasesOnCoinductive_spec__2_spec__2_spec__5_spec__9_spec__11_spec__12___redArg___closed__17, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_mkCasesOnCoinductive_spec__2_spec__2_spec__5_spec__9_spec__11_spec__12___redArg___closed__17_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_mkCasesOnCoinductive_spec__2_spec__2_spec__5_spec__9_spec__11_spec__12___redArg___closed__17);
v___x_2503_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2503_, 0, v___x_2502_);
lean_ctor_set(v___x_2503_, 1, v_c_2470_);
v___x_2504_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_mkCasesOnCoinductive_spec__2_spec__2_spec__5_spec__9_spec__11_spec__12___redArg___closed__19, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_mkCasesOnCoinductive_spec__2_spec__2_spec__5_spec__9_spec__11_spec__12___redArg___closed__19_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_mkCasesOnCoinductive_spec__2_spec__2_spec__5_spec__9_spec__11_spec__12___redArg___closed__19);
v___x_2505_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2505_, 0, v___x_2503_);
lean_ctor_set(v___x_2505_, 1, v___x_2504_);
v___x_2506_ = l_Lean_MessageData_ofName(v_mod_2483_);
lean_inc_ref(v___x_2506_);
v___x_2507_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2507_, 0, v___x_2505_);
lean_ctor_set(v___x_2507_, 1, v___x_2506_);
v___x_2508_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_mkCasesOnCoinductive_spec__2_spec__2_spec__5_spec__9_spec__11_spec__12___redArg___closed__21, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_mkCasesOnCoinductive_spec__2_spec__2_spec__5_spec__9_spec__11_spec__12___redArg___closed__21_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_mkCasesOnCoinductive_spec__2_spec__2_spec__5_spec__9_spec__11_spec__12___redArg___closed__21);
v___x_2509_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2509_, 0, v___x_2507_);
lean_ctor_set(v___x_2509_, 1, v___x_2508_);
v___x_2510_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2510_, 0, v___x_2509_);
lean_ctor_set(v___x_2510_, 1, v___x_2506_);
v___x_2511_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_mkCasesOnCoinductive_spec__2_spec__2_spec__5_spec__9_spec__11_spec__12___redArg___closed__23, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_mkCasesOnCoinductive_spec__2_spec__2_spec__5_spec__9_spec__11_spec__12___redArg___closed__23_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_mkCasesOnCoinductive_spec__2_spec__2_spec__5_spec__9_spec__11_spec__12___redArg___closed__23);
v___x_2512_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2512_, 0, v___x_2510_);
lean_ctor_set(v___x_2512_, 1, v___x_2511_);
v___x_2513_ = l_Lean_MessageData_note(v___x_2512_);
v___x_2514_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2514_, 0, v_msg_2452_);
lean_ctor_set(v___x_2514_, 1, v___x_2513_);
v_tag_2515_ = 0;
struct lean_results_1 _res = {v___x_2514_, v_tag_2515_};
return _res;
}
}
}
else
{
lean_object* v___x_2516_; lean_object* v___x_2517_; lean_object* v___x_2518_; lean_object* v___x_2519_; lean_object* v___x_2520_; lean_object* v___x_2521_; lean_object* v___x_2522_; lean_object* v___x_2523_; lean_object* v___x_2524_; lean_object* v___x_2525_; uint8_t v_tag_2526_; 
lean_dec_ref(v_modules_2481_);
lean_dec(v_val_2479_);
v___x_2516_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_mkCasesOnCoinductive_spec__2_spec__2_spec__5_spec__9_spec__11_spec__12___redArg___closed__7, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_mkCasesOnCoinductive_spec__2_spec__2_spec__5_spec__9_spec__11_spec__12___redArg___closed__7_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_mkCasesOnCoinductive_spec__2_spec__2_spec__5_spec__9_spec__11_spec__12___redArg___closed__7);
v___x_2517_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2517_, 0, v___x_2516_);
lean_ctor_set(v___x_2517_, 1, v_c_2470_);
v___x_2518_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_mkCasesOnCoinductive_spec__2_spec__2_spec__5_spec__9_spec__11_spec__12___redArg___closed__25, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_mkCasesOnCoinductive_spec__2_spec__2_spec__5_spec__9_spec__11_spec__12___redArg___closed__25_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_mkCasesOnCoinductive_spec__2_spec__2_spec__5_spec__9_spec__11_spec__12___redArg___closed__25);
v___x_2519_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2519_, 0, v___x_2517_);
lean_ctor_set(v___x_2519_, 1, v___x_2518_);
v___x_2520_ = l_Lean_MessageData_ofName(v_mod_2483_);
v___x_2521_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2521_, 0, v___x_2519_);
lean_ctor_set(v___x_2521_, 1, v___x_2520_);
v___x_2522_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_mkCasesOnCoinductive_spec__2_spec__2_spec__5_spec__9_spec__11_spec__12___redArg___closed__27, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_mkCasesOnCoinductive_spec__2_spec__2_spec__5_spec__9_spec__11_spec__12___redArg___closed__27_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_mkCasesOnCoinductive_spec__2_spec__2_spec__5_spec__9_spec__11_spec__12___redArg___closed__27);
v___x_2523_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2523_, 0, v___x_2521_);
lean_ctor_set(v___x_2523_, 1, v___x_2522_);
v___x_2524_ = l_Lean_MessageData_note(v___x_2523_);
v___x_2525_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2525_, 0, v_msg_2452_);
lean_ctor_set(v___x_2525_, 1, v___x_2524_);
v_tag_2526_ = 0;
struct lean_results_1 _res = {v___x_2525_, v_tag_2526_};
return _res;
}
v___jp_2484_:
{
lean_object* v___x_2485_; lean_object* v___x_2486_; lean_object* v___x_2487_; lean_object* v___x_2488_; lean_object* v___x_2489_; lean_object* v___x_2490_; lean_object* v___x_2491_; lean_object* v___x_2492_; lean_object* v___x_2493_; lean_object* v___x_2494_; uint8_t v_tag_2495_; 
v___x_2485_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_mkCasesOnCoinductive_spec__2_spec__2_spec__5_spec__9_spec__11_spec__12___redArg___closed__11, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_mkCasesOnCoinductive_spec__2_spec__2_spec__5_spec__9_spec__11_spec__12___redArg___closed__11_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_mkCasesOnCoinductive_spec__2_spec__2_spec__5_spec__9_spec__11_spec__12___redArg___closed__11);
v___x_2486_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2486_, 0, v___x_2485_);
lean_ctor_set(v___x_2486_, 1, v_c_2470_);
v___x_2487_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_mkCasesOnCoinductive_spec__2_spec__2_spec__5_spec__9_spec__11_spec__12___redArg___closed__13, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_mkCasesOnCoinductive_spec__2_spec__2_spec__5_spec__9_spec__11_spec__12___redArg___closed__13_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_mkCasesOnCoinductive_spec__2_spec__2_spec__5_spec__9_spec__11_spec__12___redArg___closed__13);
v___x_2488_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2488_, 0, v___x_2486_);
lean_ctor_set(v___x_2488_, 1, v___x_2487_);
v___x_2489_ = l_Lean_MessageData_ofName(v_mod_2483_);
v___x_2490_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2490_, 0, v___x_2488_);
lean_ctor_set(v___x_2490_, 1, v___x_2489_);
v___x_2491_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_mkCasesOnCoinductive_spec__2_spec__2_spec__5_spec__9_spec__11_spec__12___redArg___closed__15, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_mkCasesOnCoinductive_spec__2_spec__2_spec__5_spec__9_spec__11_spec__12___redArg___closed__15_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_mkCasesOnCoinductive_spec__2_spec__2_spec__5_spec__9_spec__11_spec__12___redArg___closed__15);
v___x_2492_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2492_, 0, v___x_2490_);
lean_ctor_set(v___x_2492_, 1, v___x_2491_);
v___x_2493_ = l_Lean_MessageData_note(v___x_2492_);
v___x_2494_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2494_, 0, v_msg_2452_);
lean_ctor_set(v___x_2494_, 1, v___x_2493_);
v_tag_2495_ = 0;
struct lean_results_1 _res = {v___x_2494_, v_tag_2495_};
return _res;
}
}
else
{
lean_object* v___x_2472_; lean_object* v___x_2473_; lean_object* v___x_2474_; lean_object* v___x_2475_; lean_object* v___x_2476_; lean_object* v___x_2477_; uint8_t v_tag_2478_; 
lean_dec_ref(v_env_2458_);
lean_dec(v_declHint_2453_);
v___x_2472_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_mkCasesOnCoinductive_spec__2_spec__2_spec__5_spec__9_spec__11_spec__12___redArg___closed__7, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_mkCasesOnCoinductive_spec__2_spec__2_spec__5_spec__9_spec__11_spec__12___redArg___closed__7_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_mkCasesOnCoinductive_spec__2_spec__2_spec__5_spec__9_spec__11_spec__12___redArg___closed__7);
v___x_2473_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2473_, 0, v___x_2472_);
lean_ctor_set(v___x_2473_, 1, v_c_2470_);
v___x_2474_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_mkCasesOnCoinductive_spec__2_spec__2_spec__5_spec__9_spec__11_spec__12___redArg___closed__9, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_mkCasesOnCoinductive_spec__2_spec__2_spec__5_spec__9_spec__11_spec__12___redArg___closed__9_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_mkCasesOnCoinductive_spec__2_spec__2_spec__5_spec__9_spec__11_spec__12___redArg___closed__9);
v___x_2475_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2475_, 0, v___x_2473_);
lean_ctor_set(v___x_2475_, 1, v___x_2474_);
v___x_2476_ = l_Lean_MessageData_note(v___x_2475_);
v___x_2477_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2477_, 0, v_msg_2452_);
lean_ctor_set(v___x_2477_, 1, v___x_2476_);
v_tag_2478_ = 0;
struct lean_results_1 _res = {v___x_2477_, v_tag_2478_};
return _res;
}
}
}
}
else
{
uint8_t v_tag_2527_; 
lean_dec_ref(v_env_2458_);
lean_dec(v_declHint_2453_);
v_tag_2527_ = 0;
struct lean_results_1 _res = {v_msg_2452_, v_tag_2527_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_mkCasesOnCoinductive_spec__2_spec__2_spec__5_spec__9_spec__11_spec__12___redArg___boxed(lean_object* v_msg_2528_, lean_object* v_declHint_2529_, lean_object* v___y_2530_, lean_object* v___y_2531_){
_start:
{
lean_object* v_res_2532_; 
{
struct lean_results_1 _res = l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_mkCasesOnCoinductive_spec__2_spec__2_spec__5_spec__9_spec__11_spec__12___redArg(v_msg_2528_, v_declHint_2529_, v___y_2530_);
v_res_2532_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2532_, 0, _res.v0);
}
lean_dec(v___y_2530_);
return v_res_2532_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_mkCasesOnCoinductive_spec__2_spec__2_spec__5_spec__9_spec__11(lean_object* v_msg_2533_, lean_object* v_declHint_2534_, lean_object* v___y_2535_, lean_object* v___y_2536_, lean_object* v___y_2537_, lean_object* v___y_2538_){
_start:
{
lean_object* v___y_2540_; uint8_t v___y_2541_; lean_object* v___x_2542_; lean_object* v___x_2543_; uint8_t v_tag_2544_; 
{
struct lean_results_1 _res = l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_mkCasesOnCoinductive_spec__2_spec__2_spec__5_spec__9_spec__11_spec__12___redArg(v_msg_2533_, v_declHint_2534_, v___y_2538_);
v___y_2540_ = _res.v0;
v___y_2541_ = _res.v1;
}
v___x_2542_ = l_Lean_unknownIdentifierMessageTag;
v___x_2543_ = lean_alloc_ctor(9, 2, 0);
lean_ctor_set(v___x_2543_, 0, v___x_2542_);
lean_ctor_set(v___x_2543_, 1, v___y_2540_);
v_tag_2544_ = 0;
struct lean_results_1 _res = {v___x_2543_, v_tag_2544_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_mkCasesOnCoinductive_spec__2_spec__2_spec__5_spec__9_spec__11___boxed(lean_object* v_msg_2545_, lean_object* v_declHint_2546_, lean_object* v___y_2547_, lean_object* v___y_2548_, lean_object* v___y_2549_, lean_object* v___y_2550_, lean_object* v___y_2551_){
_start:
{
lean_object* v_res_2552_; 
{
struct lean_results_1 _res = l_Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_mkCasesOnCoinductive_spec__2_spec__2_spec__5_spec__9_spec__11(v_msg_2545_, v_declHint_2546_, v___y_2547_, v___y_2548_, v___y_2549_, v___y_2550_);
v_res_2552_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2552_, 0, _res.v0);
}
lean_dec(v___y_2550_);
lean_dec_ref(v___y_2549_);
lean_dec(v___y_2548_);
lean_dec_ref(v___y_2547_);
return v_res_2552_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_mkCasesOnCoinductive_spec__2_spec__2_spec__5_spec__9___redArg(lean_object* v_ref_2553_, lean_object* v_msg_2554_, lean_object* v_declHint_2555_, lean_object* v___y_2556_, lean_object* v___y_2557_, lean_object* v___y_2558_, lean_object* v___y_2559_){
_start:
{
lean_object* v___y_2561_; uint8_t v___y_2562_; 
{
struct lean_results_1 _res = l_Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_mkCasesOnCoinductive_spec__2_spec__2_spec__5_spec__9_spec__11(v_msg_2554_, v_declHint_2555_, v___y_2556_, v___y_2557_, v___y_2558_, v___y_2559_);
v___y_2561_ = _res.v0;
v___y_2562_ = _res.v1;
}
return l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_mkCasesOnCoinductive_spec__2_spec__2_spec__5_spec__9_spec__12___redArg(v_ref_2553_, v___y_2561_, v___y_2556_, v___y_2557_, v___y_2558_, v___y_2559_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_mkCasesOnCoinductive_spec__2_spec__2_spec__5_spec__9___redArg___boxed(lean_object* v_ref_2565_, lean_object* v_msg_2566_, lean_object* v_declHint_2567_, lean_object* v___y_2568_, lean_object* v___y_2569_, lean_object* v___y_2570_, lean_object* v___y_2571_, lean_object* v___y_2572_){
_start:
{
lean_object* v_res_2573_; 
{
struct lean_results_1 _res = l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_mkCasesOnCoinductive_spec__2_spec__2_spec__5_spec__9___redArg(v_ref_2565_, v_msg_2566_, v_declHint_2567_, v___y_2568_, v___y_2569_, v___y_2570_, v___y_2571_);
v_res_2573_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2573_, 0, _res.v0);
}
lean_dec(v___y_2571_);
lean_dec_ref(v___y_2570_);
lean_dec(v___y_2569_);
lean_dec_ref(v___y_2568_);
lean_dec(v_ref_2565_);
return v_res_2573_;
}
}
static lean_object* _init_l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_mkCasesOnCoinductive_spec__2_spec__2_spec__5___redArg___closed__1(void){
_start:
{
lean_object* v___x_2575_; lean_object* v___x_2576_; 
v___x_2575_ = ((lean_object*)(l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_mkCasesOnCoinductive_spec__2_spec__2_spec__5___redArg___closed__0));
v___x_2576_ = l_Lean_stringToMessageData(v___x_2575_);
return v___x_2576_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_mkCasesOnCoinductive_spec__2_spec__2_spec__5___redArg(lean_object* v_ref_2577_, lean_object* v_constName_2578_, lean_object* v___y_2579_, lean_object* v___y_2580_, lean_object* v___y_2581_, lean_object* v___y_2582_){
_start:
{
lean_object* v___x_2584_; uint8_t v___x_2585_; lean_object* v___x_2586_; lean_object* v___x_2587_; lean_object* v___x_2588_; lean_object* v___x_2589_; 
v___x_2584_ = lean_obj_once(&l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_mkCasesOnCoinductive_spec__2_spec__2_spec__5___redArg___closed__1, &l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_mkCasesOnCoinductive_spec__2_spec__2_spec__5___redArg___closed__1_once, _init_l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_mkCasesOnCoinductive_spec__2_spec__2_spec__5___redArg___closed__1);
v___x_2585_ = 0;
lean_inc(v_constName_2578_);
v___x_2586_ = l_Lean_MessageData_ofConstName(v_constName_2578_, v___x_2585_);
v___x_2587_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2587_, 0, v___x_2584_);
lean_ctor_set(v___x_2587_, 1, v___x_2586_);
v___x_2588_ = lean_obj_once(&l_Lean_getConstInfoCtor___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_generateCoinductiveConstructors_spec__0___closed__1, &l_Lean_getConstInfoCtor___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_generateCoinductiveConstructors_spec__0___closed__1_once, _init_l_Lean_getConstInfoCtor___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_generateCoinductiveConstructors_spec__0___closed__1);
v___x_2589_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2589_, 0, v___x_2587_);
lean_ctor_set(v___x_2589_, 1, v___x_2588_);
return l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_mkCasesOnCoinductive_spec__2_spec__2_spec__5_spec__9___redArg(v_ref_2577_, v___x_2589_, v_constName_2578_, v___y_2579_, v___y_2580_, v___y_2581_, v___y_2582_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_mkCasesOnCoinductive_spec__2_spec__2_spec__5___redArg___boxed(lean_object* v_ref_2592_, lean_object* v_constName_2593_, lean_object* v___y_2594_, lean_object* v___y_2595_, lean_object* v___y_2596_, lean_object* v___y_2597_, lean_object* v___y_2598_){
_start:
{
lean_object* v_res_2599_; 
{
struct lean_results_1 _res = l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_mkCasesOnCoinductive_spec__2_spec__2_spec__5___redArg(v_ref_2592_, v_constName_2593_, v___y_2594_, v___y_2595_, v___y_2596_, v___y_2597_);
v_res_2599_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2599_, 0, _res.v0);
}
lean_dec(v___y_2597_);
lean_dec_ref(v___y_2596_);
lean_dec(v___y_2595_);
lean_dec_ref(v___y_2594_);
lean_dec(v_ref_2592_);
return v_res_2599_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_mkCasesOnCoinductive_spec__2_spec__2___redArg(lean_object* v_constName_2600_, lean_object* v___y_2601_, lean_object* v___y_2602_, lean_object* v___y_2603_, lean_object* v___y_2604_){
_start:
{
lean_object* v_ref_2606_; 
v_ref_2606_ = lean_ctor_get(v___y_2603_, 2);
return l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_mkCasesOnCoinductive_spec__2_spec__2_spec__5___redArg(v_ref_2606_, v_constName_2600_, v___y_2601_, v___y_2602_, v___y_2603_, v___y_2604_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_mkCasesOnCoinductive_spec__2_spec__2___redArg___boxed(lean_object* v_constName_2609_, lean_object* v___y_2610_, lean_object* v___y_2611_, lean_object* v___y_2612_, lean_object* v___y_2613_, lean_object* v___y_2614_){
_start:
{
lean_object* v_res_2615_; 
{
struct lean_results_1 _res = l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_mkCasesOnCoinductive_spec__2_spec__2___redArg(v_constName_2609_, v___y_2610_, v___y_2611_, v___y_2612_, v___y_2613_);
v_res_2615_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2615_, 0, _res.v0);
}
lean_dec(v___y_2613_);
lean_dec_ref(v___y_2612_);
lean_dec(v___y_2611_);
lean_dec_ref(v___y_2610_);
return v_res_2615_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_getConstInfo___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_mkCasesOnCoinductive_spec__2(lean_object* v_constName_2616_, lean_object* v___y_2617_, lean_object* v___y_2618_, lean_object* v___y_2619_, lean_object* v___y_2620_){
_start:
{
lean_object* v___x_2622_; lean_object* v_env_2623_; uint8_t v___x_2624_; lean_object* v___x_2625_; 
v___x_2622_ = lean_st_ref_get(v___y_2620_);
v_env_2623_ = lean_ctor_get(v___x_2622_, 0);
lean_inc_ref(v_env_2623_);
lean_dec(v___x_2622_);
v___x_2624_ = 0;
v___x_2625_ = l_Lean_Environment_find_x3f(v_env_2623_, v_constName_2616_, v___x_2624_);
lean_dec_ref(v_env_2623_);
if (!lean_is_scalar(v___x_2625_))
{
lean_object* v_val_2628_; uint8_t v_tag_2629_; 
lean_dec(v_constName_2616_);
v_val_2628_ = lean_ctor_get(v___x_2625_, 0);
lean_inc(v_val_2628_);
lean_dec_ref_known(v___x_2625_, 1);
v_tag_2629_ = 0;
struct lean_results_1 _res = {v_val_2628_, v_tag_2629_};
return _res;
}
else
{
return l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_mkCasesOnCoinductive_spec__2_spec__2___redArg(v_constName_2616_, v___y_2617_, v___y_2618_, v___y_2619_, v___y_2620_);
}
}
}
LEAN_EXPORT lean_object* l_Lean_getConstInfo___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_mkCasesOnCoinductive_spec__2___boxed(lean_object* v_constName_2630_, lean_object* v___y_2631_, lean_object* v___y_2632_, lean_object* v___y_2633_, lean_object* v___y_2634_, lean_object* v___y_2635_){
_start:
{
lean_object* v_res_2636_; 
{
struct lean_results_1 _res = l_Lean_getConstInfo___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_mkCasesOnCoinductive_spec__2(v_constName_2630_, v___y_2631_, v___y_2632_, v___y_2633_, v___y_2634_);
v_res_2636_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2636_, 0, _res.v0);
}
lean_dec(v___y_2634_);
lean_dec_ref(v___y_2633_);
lean_dec(v___y_2632_);
lean_dec_ref(v___y_2631_);
return v_res_2636_;
}
}
LEAN_EXPORT uint8_t l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_mkCasesOnCoinductive_spec__1(lean_object* v_e_2637_, lean_object* v_as_2638_, size_t v_i_2639_, size_t v_stop_2640_){
_start:
{
uint8_t v___x_2641_; 
v___x_2641_ = lean_usize_dec_eq(v_i_2639_, v_stop_2640_);
if (v___x_2641_ == 0)
{
lean_object* v___x_2642_; uint8_t v___x_2643_; 
v___x_2642_ = lean_array_uget_borrowed(v_as_2638_, v_i_2639_);
v___x_2643_ = l_Lean_Expr_isAppOf(v_e_2637_, v___x_2642_);
if (v___x_2643_ == 0)
{
size_t v___x_2644_; size_t v___x_2645_; 
v___x_2644_ = ((size_t)1ULL);
v___x_2645_ = lean_usize_add(v_i_2639_, v___x_2644_);
v_i_2639_ = v___x_2645_;
goto _start;
}
else
{
return v___x_2643_;
}
}
else
{
uint8_t v___x_2647_; 
v___x_2647_ = 0;
return v___x_2647_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_mkCasesOnCoinductive_spec__1___boxed(lean_object* v_e_2648_, lean_object* v_as_2649_, lean_object* v_i_2650_, lean_object* v_stop_2651_){
_start:
{
size_t v_i_boxed_2652_; size_t v_stop_boxed_2653_; uint8_t v_res_2654_; lean_object* v_r_2655_; 
v_i_boxed_2652_ = lean_unbox_usize(v_i_2650_);
lean_dec(v_i_2650_);
v_stop_boxed_2653_ = lean_unbox_usize(v_stop_2651_);
lean_dec(v_stop_2651_);
v_res_2654_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_mkCasesOnCoinductive_spec__1(v_e_2648_, v_as_2649_, v_i_boxed_2652_, v_stop_boxed_2653_);
lean_dec_ref(v_as_2649_);
lean_dec_ref(v_e_2648_);
v_r_2655_ = lean_box(v_res_2654_);
return v_r_2655_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_mkCasesOnCoinductive_spec__6___lam__0(lean_object* v_numParams_2656_, lean_object* v_name_2657_, lean_object* v___y_2658_, lean_object* v___x_2659_, lean_object* v_levels_2660_, lean_object* v_params_2661_, lean_object* v_e_2662_){
_start:
{
uint8_t v___x_2663_; 
v___x_2663_ = l_Lean_Expr_isApp(v_e_2662_);
if (v___x_2663_ == 0)
{
lean_object* v___x_2664_; 
lean_dec_ref(v_params_2661_);
lean_dec(v_levels_2660_);
lean_dec(v_name_2657_);
lean_dec(v_numParams_2656_);
v___x_2664_ = lean_box(0);
return v___x_2664_;
}
else
{
lean_object* v___x_2665_; lean_object* v___x_2666_; lean_object* v___x_2667_; lean_object* v___x_2668_; uint8_t v___x_2669_; 
v___x_2665_ = l_Lean_Expr_getAppNumArgs(v_e_2662_);
v___x_2666_ = l___private_Lean_Expr_0__Lean_Expr_getAppArgsAux(v___x_2665_, v_e_2662_);
lean_dec(v___x_2665_);
v___x_2667_ = lean_array_get_size(v___x_2666_);
v___x_2668_ = l_Array_toSubarray___redArg(v___x_2666_, v_numParams_2656_, v___x_2667_);
v___x_2669_ = l_Lean_Expr_isAppOf(v_e_2662_, v_name_2657_);
if (v___x_2669_ == 0)
{
lean_object* v___x_2670_; uint8_t v___x_2671_; 
lean_dec(v_name_2657_);
v___x_2670_ = lean_array_get_size(v___y_2658_);
v___x_2671_ = lean_nat_dec_lt(v___x_2659_, v___x_2670_);
if (v___x_2671_ == 0)
{
lean_object* v___x_2672_; 
lean_dec_ref(v___x_2668_);
lean_dec_ref(v_params_2661_);
lean_dec(v_levels_2660_);
v___x_2672_ = lean_box(0);
return v___x_2672_;
}
else
{
if (v___x_2671_ == 0)
{
lean_object* v___x_2673_; 
lean_dec_ref(v___x_2668_);
lean_dec_ref(v_params_2661_);
lean_dec(v_levels_2660_);
v___x_2673_ = lean_box(0);
return v___x_2673_;
}
else
{
size_t v___x_2674_; size_t v___x_2675_; uint8_t v___x_2676_; 
v___x_2674_ = ((size_t)0ULL);
v___x_2675_ = lean_usize_of_nat(v___x_2670_);
v___x_2676_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_mkCasesOnCoinductive_spec__1(v_e_2662_, v___y_2658_, v___x_2674_, v___x_2675_);
if (v___x_2676_ == 0)
{
lean_object* v___x_2677_; 
lean_dec_ref(v___x_2668_);
lean_dec_ref(v_params_2661_);
lean_dec(v_levels_2660_);
v___x_2677_ = lean_box(0);
return v___x_2677_;
}
else
{
lean_object* v___x_2678_; lean_object* v___x_2679_; lean_object* v___x_2680_; lean_object* v___x_2681_; lean_object* v___x_2682_; lean_object* v___x_2683_; lean_object* v___x_2684_; lean_object* v___x_2685_; 
v___x_2678_ = l_Lean_Expr_getAppFn(v_e_2662_);
v___x_2679_ = l_Lean_Expr_constName(v___x_2678_);
lean_dec_ref(v___x_2678_);
v___x_2680_ = l_Lean_Elab_Command_removeFunctorPostfixInCtor(v___x_2679_);
v___x_2681_ = l_Lean_mkConst(v___x_2680_, v_levels_2660_);
v___x_2682_ = l_Subarray_copy___redArg(v___x_2668_);
v___x_2683_ = l_Array_append___redArg(v_params_2661_, v___x_2682_);
lean_dec_ref(v___x_2682_);
v___x_2684_ = l_Lean_mkAppN(v___x_2681_, v___x_2683_);
lean_dec_ref(v___x_2683_);
v___x_2685_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2685_, 0, v___x_2684_);
return v___x_2685_;
}
}
}
}
else
{
lean_object* v___x_2686_; lean_object* v___x_2687_; lean_object* v___x_2688_; lean_object* v___x_2689_; lean_object* v___x_2690_; lean_object* v___x_2691_; 
v___x_2686_ = l_Lean_Elab_Command_removeFunctorPostfix(v_name_2657_);
v___x_2687_ = l_Lean_mkConst(v___x_2686_, v_levels_2660_);
v___x_2688_ = l_Subarray_copy___redArg(v___x_2668_);
v___x_2689_ = l_Array_append___redArg(v_params_2661_, v___x_2688_);
lean_dec_ref(v___x_2688_);
v___x_2690_ = l_Lean_mkAppN(v___x_2687_, v___x_2689_);
lean_dec_ref(v___x_2689_);
v___x_2691_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2691_, 0, v___x_2690_);
return v___x_2691_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_mkCasesOnCoinductive_spec__6___lam__0___boxed(lean_object* v_numParams_2692_, lean_object* v_name_2693_, lean_object* v___y_2694_, lean_object* v___x_2695_, lean_object* v_levels_2696_, lean_object* v_params_2697_, lean_object* v_e_2698_){
_start:
{
lean_object* v_res_2699_; 
v_res_2699_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_mkCasesOnCoinductive_spec__6___lam__0(v_numParams_2692_, v_name_2693_, v___y_2694_, v___x_2695_, v_levels_2696_, v_params_2697_, v_e_2698_);
lean_dec_ref(v_e_2698_);
lean_dec(v___x_2695_);
lean_dec_ref(v___y_2694_);
return v_res_2699_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_mkCasesOnCoinductive_spec__6___lam__2(lean_object* v_eqProof_2700_, lean_object* v___x_2701_, lean_object* v_eNew_2702_, lean_object* v_snd_2703_, lean_object* v___x_2704_, lean_object* v___y_2705_, lean_object* v___y_2706_, lean_object* v___y_2707_, lean_object* v___y_2708_){
_start:
{
lean_object* v___y_2710_; uint8_t v___y_2711_; 
{
struct lean_results_1 _res = l_Lean_Meta_mkEqMP(v_eqProof_2700_, v___x_2701_, v___y_2705_, v___y_2706_, v___y_2707_, v___y_2708_);
v___y_2710_ = _res.v0;
v___y_2711_ = _res.v1;
}
if (v___y_2711_ == 0)
{
lean_object* v___x_2712_; lean_object* v___x_2713_; 
v___x_2712_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2712_, 0, v_eNew_2702_);
v___x_2713_ = lean_box(0);
return l_Lean_MVarId_replace(v_snd_2703_, v___x_2704_, v___y_2710_, v___x_2712_, v___x_2713_, v___y_2705_, v___y_2706_, v___y_2707_, v___y_2708_);
}
else
{
uint8_t v_tag_2716_; 
lean_dec(v___x_2704_);
lean_dec(v_snd_2703_);
lean_dec_ref(v_eNew_2702_);
v_tag_2716_ = 1;
struct lean_results_1 _res = {v___y_2710_, v_tag_2716_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_mkCasesOnCoinductive_spec__6___lam__2___boxed(lean_object* v_eqProof_2717_, lean_object* v___x_2718_, lean_object* v_eNew_2719_, lean_object* v_snd_2720_, lean_object* v___x_2721_, lean_object* v___y_2722_, lean_object* v___y_2723_, lean_object* v___y_2724_, lean_object* v___y_2725_, lean_object* v___y_2726_){
_start:
{
lean_object* v_res_2727_; 
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_mkCasesOnCoinductive_spec__6___lam__2(v_eqProof_2717_, v___x_2718_, v_eNew_2719_, v_snd_2720_, v___x_2721_, v___y_2722_, v___y_2723_, v___y_2724_, v___y_2725_);
v_res_2727_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2727_, 0, _res.v0);
}
lean_dec(v___y_2725_);
lean_dec_ref(v___y_2724_);
lean_dec(v___y_2723_);
lean_dec_ref(v___y_2722_);
return v_res_2727_;
}
}
static lean_object* _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_mkCasesOnCoinductive_spec__6___lam__3___closed__1(void){
_start:
{
lean_object* v___x_2729_; lean_object* v___x_2730_; 
v___x_2729_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_mkCasesOnCoinductive_spec__6___lam__3___closed__0));
v___x_2730_ = l_Lean_stringToMessageData(v___x_2729_);
return v___x_2730_;
}
}
static lean_object* _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_mkCasesOnCoinductive_spec__6___lam__3___closed__7(void){
_start:
{
lean_object* v___x_2738_; lean_object* v___x_2739_; 
v___x_2738_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_mkCasesOnCoinductive_spec__6___lam__3___closed__6));
v___x_2739_ = l_Lean_stringToMessageData(v___x_2738_);
return v___x_2739_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_mkCasesOnCoinductive_spec__6___lam__3(lean_object* v___x_2740_, lean_object* v___x_2741_, lean_object* v___x_2742_, uint8_t v___x_2743_, lean_object* v___x_2744_, lean_object* v___x_2745_, uint8_t v___x_2746_, lean_object* v_params_2747_, lean_object* v_args_2748_, lean_object* v_indices_2749_, uint8_t v___x_2750_, lean_object* v_a_2751_, lean_object* v___x_2752_, lean_object* v___x_2753_, lean_object* v___f_2754_, lean_object* v___x_2755_, lean_object* v_targetArgs_2756_, lean_object* v_x_2757_, lean_object* v___y_2758_, lean_object* v___y_2759_, lean_object* v___y_2760_, lean_object* v___y_2761_){
_start:
{
lean_object* v___x_2763_; uint8_t v___x_2764_; 
v___x_2763_ = lean_array_get_size(v_targetArgs_2756_);
v___x_2764_ = lean_nat_dec_eq(v___x_2763_, v___x_2740_);
if (v___x_2764_ == 0)
{
lean_object* v___x_2765_; 
lean_dec(v___x_2755_);
lean_dec_ref(v___f_2754_);
lean_dec_ref(v___x_2753_);
lean_dec(v___x_2752_);
lean_dec_ref(v_params_2747_);
lean_dec_ref(v___x_2745_);
lean_dec(v___x_2744_);
lean_dec_ref(v___x_2742_);
v___x_2765_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_mkCasesOnCoinductive_spec__6___lam__3___closed__1, &l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_mkCasesOnCoinductive_spec__6___lam__3___closed__1_once, _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_mkCasesOnCoinductive_spec__6___lam__3___closed__1);
return l_Lean_throwError___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_generateEqLemmas_spec__1___redArg(v___x_2765_, v___y_2758_, v___y_2759_, v___y_2760_, v___y_2761_);
}
else
{
lean_object* v___x_2768_; lean_object* v___x_2769_; 
v___x_2768_ = lean_array_fget_borrowed(v_targetArgs_2756_, v___x_2741_);
lean_inc_ref(v___x_2742_);
v___x_2769_ = lean_infer_type(v___x_2742_, v___y_2758_, v___y_2759_, v___y_2760_, v___y_2761_);
if (lean_ptr_tag(v___x_2769_) == 0)
{
lean_object* v_a_2770_; lean_object* v___x_2772_; uint8_t v_isShared_2773_; uint8_t v_isSharedCheck_2836_; 
v_a_2770_ = lean_ctor_get(v___x_2769_, 0);
v_isSharedCheck_2836_ = !lean_is_exclusive(v___x_2769_);
if (v_isSharedCheck_2836_ == 0)
{
v___x_2772_ = v___x_2769_;
v_isShared_2773_ = v_isSharedCheck_2836_;
goto v_resetjp_2771_;
}
else
{
lean_inc(v_a_2770_);
lean_dec(v___x_2769_);
v___x_2772_ = lean_box(0);
v_isShared_2773_ = v_isSharedCheck_2836_;
goto v_resetjp_2771_;
}
v_resetjp_2771_:
{
if (lean_obj_tag(v_a_2770_) == 7)
{
lean_object* v_binderType_2774_; lean_object* v___x_2776_; 
v_binderType_2774_ = lean_ctor_get(v_a_2770_, 1);
lean_inc_ref(v_binderType_2774_);
lean_dec_ref_known(v_a_2770_, 3);
if (v_isShared_2773_ == 0)
{
lean_ctor_set_tag(v___x_2772_, 1);
lean_ctor_set(v___x_2772_, 0, v_binderType_2774_);
v___x_2776_ = v___x_2772_;
goto v_reusejp_2775_;
}
else
{
lean_object* v_reuseFailAlloc_2832_; 
v_reuseFailAlloc_2832_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2832_, 0, v_binderType_2774_);
v___x_2776_ = v_reuseFailAlloc_2832_;
goto v_reusejp_2775_;
}
v_reusejp_2775_:
{
lean_object* v___y_2777_; uint8_t v___y_2778_; 
{
struct lean_results_1 _res = l_Lean_Meta_mkFreshExprMVar(v___x_2776_, v___x_2743_, v___x_2744_, v___y_2758_, v___y_2759_, v___y_2760_, v___y_2761_);
v___y_2777_ = _res.v0;
v___y_2778_ = _res.v1;
}
if (v___y_2778_ == 0)
{
lean_object* v___x_2779_; lean_object* v___y_2780_; uint8_t v___y_2781_; 
v___x_2779_ = l_Lean_Expr_mvarId_x21(v___y_2777_);
{
struct lean_results_1 _res = l___private_Lean_Elab_Coinductive_0__Lean_Elab_Command_rewriteGoalUsingEq(v___x_2779_, v___x_2745_, v___x_2746_, v___y_2758_, v___y_2759_, v___y_2760_, v___y_2761_);
v___y_2780_ = _res.v0;
v___y_2781_ = _res.v1;
}
if (v___y_2781_ == 0)
{
lean_object* v___y_2782_; uint8_t v___y_2783_; 
lean_inc(v___x_2768_);
{
struct lean_results_1 _res = l_Lean_MVarId_assign___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_generateEqLemmas_spec__4___redArg(v___y_2780_, v___x_2768_, v___y_2759_);
v___y_2782_ = _res.v0;
v___y_2783_ = _res.v1;
}
if (v___y_2783_ == 0)
{
lean_object* v___x_2784_; lean_object* v___x_2785_; lean_object* v___x_2786_; lean_object* v___x_2787_; uint8_t v___x_2788_; lean_object* v___y_2789_; uint8_t v___y_2790_; 
lean_dec(v___y_2782_);
v___x_2784_ = l_Lean_Expr_app___override(v___x_2742_, v___y_2777_);
lean_inc_ref(v_params_2747_);
v___x_2785_ = l_Array_append___redArg(v_params_2747_, v_args_2748_);
v___x_2786_ = l_Array_append___redArg(v___x_2785_, v_indices_2749_);
v___x_2787_ = l_Array_append___redArg(v___x_2786_, v_targetArgs_2756_);
v___x_2788_ = 1;
{
struct lean_results_1 _res = l_Lean_Meta_mkLambdaFVars(v___x_2787_, v___x_2784_, v___x_2750_, v___x_2746_, v___x_2750_, v___x_2746_, v___x_2788_, v___y_2758_, v___y_2759_, v___y_2760_, v___y_2761_);
v___y_2789_ = _res.v0;
v___y_2790_ = _res.v1;
}
lean_dec_ref(v___x_2787_);
if (v___y_2790_ == 0)
{
lean_object* v___y_2791_; uint8_t v___y_2792_; 
{
struct lean_results_1 _res = l_Lean_instantiateMVars___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_generateEqLemmas_spec__5___redArg(v___y_2789_, v___y_2759_);
v___y_2791_ = _res.v0;
v___y_2792_ = _res.v1;
}
if (v___y_2792_ == 0)
{
lean_object* v___x_2793_; lean_object* v___x_2794_; lean_object* v___y_2795_; uint8_t v___y_2796_; 
v___x_2793_ = l_Lean_ConstantInfo_levelParams(v_a_2751_);
v___x_2794_ = l_Lean_mkCasesOnName(v___x_2752_);
{
struct lean_results_1 _res = l_Lean_Meta_mkForallFVars(v_params_2747_, v___x_2753_, v___x_2750_, v___x_2746_, v___x_2746_, v___x_2788_, v___y_2758_, v___y_2759_, v___y_2760_, v___y_2761_);
v___y_2795_ = _res.v0;
v___y_2796_ = _res.v1;
}
lean_dec_ref(v_params_2747_);
if (v___y_2796_ == 0)
{
lean_object* v___x_2797_; lean_object* v___y_2798_; uint8_t v___y_2799_; 
v___x_2797_ = lean_box(0);
lean_inc(v___x_2794_);
{
struct lean_results_1 _res = l_Lean_mkDefinitionValInferringUnsafe___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_generateEqLemmas_spec__7___redArg(v___x_2794_, v___x_2793_, v___y_2795_, v___y_2791_, v___x_2797_, v___y_2761_);
v___y_2798_ = _res.v0;
v___y_2799_ = _res.v1;
}
if (v___y_2799_ == 0)
{
lean_object* v___x_2800_; lean_object* v___y_2801_; uint8_t v___y_2802_; 
v___x_2800_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2800_, 0, v___y_2798_);
{
struct lean_results_1 _res = l_Lean_addDecl(v___x_2800_, v___x_2750_, v___y_2760_, v___y_2761_);
v___y_2801_ = _res.v0;
v___y_2802_ = _res.v1;
}
if (v___y_2802_ == 0)
{
uint8_t v___x_2803_; lean_object* v___x_2804_; lean_object* v___x_2805_; lean_object* v___x_2806_; lean_object* v___x_2807_; lean_object* v___x_2808_; lean_object* v___x_2809_; lean_object* v___x_2810_; lean_object* v___x_2811_; lean_object* v___x_2812_; lean_object* v___x_2813_; lean_object* v___x_2814_; lean_object* v___x_2815_; lean_object* v___x_2816_; lean_object* v___x_2817_; lean_object* v___x_2818_; lean_object* v___x_2819_; lean_object* v___x_2820_; lean_object* v___y_2821_; uint8_t v___y_2822_; 
lean_dec(v___y_2801_);
v___x_2803_ = 0;
v___x_2804_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_mkCasesOnCoinductive_spec__6___lam__3___closed__3));
v___x_2805_ = lean_box(0);
v___x_2806_ = lean_box(0);
v___x_2807_ = lean_mk_empty_array_with_capacity(v___x_2741_);
lean_inc_ref_n(v___x_2807_, 2);
v___x_2808_ = lean_alloc_ctor(0, 4, 1);
lean_ctor_set(v___x_2808_, 0, v___x_2804_);
lean_ctor_set(v___x_2808_, 1, v___x_2805_);
lean_ctor_set(v___x_2808_, 2, v___x_2806_);
lean_ctor_set(v___x_2808_, 3, v___x_2807_);
lean_ctor_set_uint8(v___x_2808_, sizeof(void*)*4, v___x_2803_);
v___x_2809_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_mkCasesOnCoinductive_spec__6___lam__3___closed__5));
v___x_2810_ = lean_alloc_ctor(0, 4, 1);
lean_ctor_set(v___x_2810_, 0, v___x_2809_);
lean_ctor_set(v___x_2810_, 1, v___x_2805_);
lean_ctor_set(v___x_2810_, 2, v___x_2806_);
lean_ctor_set(v___x_2810_, 3, v___x_2807_);
lean_ctor_set_uint8(v___x_2810_, sizeof(void*)*4, v___x_2803_);
v___x_2811_ = lean_unsigned_to_nat(2u);
v___x_2812_ = lean_mk_empty_array_with_capacity(v___x_2811_);
v___x_2813_ = lean_array_push(v___x_2812_, v___x_2808_);
v___x_2814_ = lean_array_push(v___x_2813_, v___x_2810_);
v___x_2815_ = lean_alloc_closure((void*)(l_Lean_Elab_Term_applyAttributes___boxed), 9, 2);
lean_closure_set(v___x_2815_, 0, v___x_2794_);
lean_closure_set(v___x_2815_, 1, v___x_2814_);
v___x_2816_ = lean_box(0);
v___x_2817_ = lean_box(1);
v___x_2818_ = lean_alloc_ctor(0, 8, 10);
lean_ctor_set(v___x_2818_, 0, v___x_2806_);
lean_ctor_set(v___x_2818_, 1, v___x_2816_);
lean_ctor_set(v___x_2818_, 2, v___x_2806_);
lean_ctor_set(v___x_2818_, 3, v___f_2754_);
lean_ctor_set(v___x_2818_, 4, v___x_2817_);
lean_ctor_set(v___x_2818_, 5, v___x_2817_);
lean_ctor_set(v___x_2818_, 6, v___x_2806_);
lean_ctor_set(v___x_2818_, 7, v___x_2807_);
lean_ctor_set_uint8(v___x_2818_, sizeof(void*)*8, v___x_2746_);
lean_ctor_set_uint8(v___x_2818_, sizeof(void*)*8 + 1, v___x_2746_);
lean_ctor_set_uint8(v___x_2818_, sizeof(void*)*8 + 2, v___x_2746_);
lean_ctor_set_uint8(v___x_2818_, sizeof(void*)*8 + 3, v___x_2746_);
lean_ctor_set_uint8(v___x_2818_, sizeof(void*)*8 + 4, v___x_2750_);
lean_ctor_set_uint8(v___x_2818_, sizeof(void*)*8 + 5, v___x_2750_);
lean_ctor_set_uint8(v___x_2818_, sizeof(void*)*8 + 6, v___x_2750_);
lean_ctor_set_uint8(v___x_2818_, sizeof(void*)*8 + 7, v___x_2750_);
lean_ctor_set_uint8(v___x_2818_, sizeof(void*)*8 + 8, v___x_2746_);
lean_ctor_set_uint8(v___x_2818_, sizeof(void*)*8 + 9, v___x_2750_);
v___x_2819_ = l_Lean_Elab_Term_LocalNameIndex_empty;
v___x_2820_ = lean_alloc_ctor(0, 9, 0);
lean_ctor_set(v___x_2820_, 0, v___x_2755_);
lean_ctor_set(v___x_2820_, 1, v___x_2817_);
lean_ctor_set(v___x_2820_, 2, v___x_2816_);
lean_ctor_set(v___x_2820_, 3, v___x_2816_);
lean_ctor_set(v___x_2820_, 4, v___x_2816_);
lean_ctor_set(v___x_2820_, 5, v___x_2817_);
lean_ctor_set(v___x_2820_, 6, v___x_2816_);
lean_ctor_set(v___x_2820_, 7, v___x_2817_);
lean_ctor_set(v___x_2820_, 8, v___x_2819_);
{
struct lean_results_1 _res = l_Lean_Elab_Term_TermElabM_run___redArg(v___x_2815_, v___x_2818_, v___x_2820_, v___y_2758_, v___y_2759_, v___y_2760_, v___y_2761_);
v___y_2821_ = _res.v0;
v___y_2822_ = _res.v1;
}
if (v___y_2822_ == 0)
{
lean_object* v_fst_2823_; uint8_t v_tag_2824_; 
v_fst_2823_ = lean_ctor_get(v___y_2821_, 0);
lean_inc(v_fst_2823_);
lean_dec(v___y_2821_);
v_tag_2824_ = 0;
struct lean_results_1 _res = {v_fst_2823_, v_tag_2824_};
return _res;
}
else
{
uint8_t v_tag_2825_; 
v_tag_2825_ = 1;
struct lean_results_1 _res = {v___y_2821_, v_tag_2825_};
return _res;
}
}
else
{
lean_dec(v___x_2794_);
lean_dec(v___x_2755_);
lean_dec_ref(v___f_2754_);
struct lean_results_1 _res = {v___y_2801_, v___y_2802_};
return _res;
}
}
else
{
uint8_t v_tag_2826_; 
lean_dec(v___x_2794_);
lean_dec(v___x_2755_);
lean_dec_ref(v___f_2754_);
v_tag_2826_ = 1;
struct lean_results_1 _res = {v___y_2798_, v_tag_2826_};
return _res;
}
}
else
{
uint8_t v_tag_2827_; 
lean_dec(v___x_2794_);
lean_dec(v___x_2793_);
lean_dec(v___y_2791_);
lean_dec(v___x_2755_);
lean_dec_ref(v___f_2754_);
v_tag_2827_ = 1;
struct lean_results_1 _res = {v___y_2795_, v_tag_2827_};
return _res;
}
}
else
{
uint8_t v_tag_2828_; 
lean_dec(v___x_2755_);
lean_dec_ref(v___f_2754_);
lean_dec_ref(v___x_2753_);
lean_dec(v___x_2752_);
lean_dec_ref(v_params_2747_);
v_tag_2828_ = 1;
struct lean_results_1 _res = {v___y_2791_, v_tag_2828_};
return _res;
}
}
else
{
uint8_t v_tag_2829_; 
lean_dec(v___x_2755_);
lean_dec_ref(v___f_2754_);
lean_dec_ref(v___x_2753_);
lean_dec(v___x_2752_);
lean_dec_ref(v_params_2747_);
v_tag_2829_ = 1;
struct lean_results_1 _res = {v___y_2789_, v_tag_2829_};
return _res;
}
}
else
{
lean_dec(v___y_2777_);
lean_dec(v___x_2755_);
lean_dec_ref(v___f_2754_);
lean_dec_ref(v___x_2753_);
lean_dec(v___x_2752_);
lean_dec_ref(v_params_2747_);
lean_dec_ref(v___x_2742_);
struct lean_results_1 _res = {v___y_2782_, v___y_2783_};
return _res;
}
}
else
{
uint8_t v_tag_2830_; 
lean_dec(v___y_2777_);
lean_dec(v___x_2755_);
lean_dec_ref(v___f_2754_);
lean_dec_ref(v___x_2753_);
lean_dec(v___x_2752_);
lean_dec_ref(v_params_2747_);
lean_dec_ref(v___x_2742_);
v_tag_2830_ = 1;
struct lean_results_1 _res = {v___y_2780_, v_tag_2830_};
return _res;
}
}
else
{
uint8_t v_tag_2831_; 
lean_dec(v___x_2755_);
lean_dec_ref(v___f_2754_);
lean_dec_ref(v___x_2753_);
lean_dec(v___x_2752_);
lean_dec_ref(v_params_2747_);
lean_dec_ref(v___x_2745_);
lean_dec_ref(v___x_2742_);
v_tag_2831_ = 1;
struct lean_results_1 _res = {v___y_2777_, v_tag_2831_};
return _res;
}
}
}
else
{
lean_object* v___x_2833_; 
lean_del_object(v___x_2772_);
lean_dec(v_a_2770_);
lean_dec(v___x_2755_);
lean_dec_ref(v___f_2754_);
lean_dec_ref(v___x_2753_);
lean_dec(v___x_2752_);
lean_dec_ref(v_params_2747_);
lean_dec_ref(v___x_2745_);
lean_dec(v___x_2744_);
lean_dec_ref(v___x_2742_);
v___x_2833_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_mkCasesOnCoinductive_spec__6___lam__3___closed__7, &l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_mkCasesOnCoinductive_spec__6___lam__3___closed__7_once, _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_mkCasesOnCoinductive_spec__6___lam__3___closed__7);
return l_Lean_throwError___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_generateEqLemmas_spec__1___redArg(v___x_2833_, v___y_2758_, v___y_2759_, v___y_2760_, v___y_2761_);
}
}
}
else
{
lean_object* v_a_2837_; uint8_t v_tag_2838_; 
lean_dec(v___x_2755_);
lean_dec_ref(v___f_2754_);
lean_dec_ref(v___x_2753_);
lean_dec(v___x_2752_);
lean_dec_ref(v_params_2747_);
lean_dec_ref(v___x_2745_);
lean_dec(v___x_2744_);
lean_dec_ref(v___x_2742_);
v_a_2837_ = lean_ctor_get(v___x_2769_, 0);
lean_inc(v_a_2837_);
lean_dec_ref_known(v___x_2769_, 1);
v_tag_2838_ = 1;
struct lean_results_1 _res = {v_a_2837_, v_tag_2838_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_mkCasesOnCoinductive_spec__6___lam__3___boxed(lean_object** _args){
lean_object* v___x_2839_ = _args[0];
lean_object* v___x_2840_ = _args[1];
lean_object* v___x_2841_ = _args[2];
lean_object* v___x_2842_ = _args[3];
lean_object* v___x_2843_ = _args[4];
lean_object* v___x_2844_ = _args[5];
lean_object* v___x_2845_ = _args[6];
lean_object* v_params_2846_ = _args[7];
lean_object* v_args_2847_ = _args[8];
lean_object* v_indices_2848_ = _args[9];
lean_object* v___x_2849_ = _args[10];
lean_object* v_a_2850_ = _args[11];
lean_object* v___x_2851_ = _args[12];
lean_object* v___x_2852_ = _args[13];
lean_object* v___f_2853_ = _args[14];
lean_object* v___x_2854_ = _args[15];
lean_object* v_targetArgs_2855_ = _args[16];
lean_object* v_x_2856_ = _args[17];
lean_object* v___y_2857_ = _args[18];
lean_object* v___y_2858_ = _args[19];
lean_object* v___y_2859_ = _args[20];
lean_object* v___y_2860_ = _args[21];
lean_object* v___y_2861_ = _args[22];
_start:
{
uint8_t v___x_15808__boxed_2862_; uint8_t v___x_15811__boxed_2863_; uint8_t v___x_15812__boxed_2864_; lean_object* v_res_2865_; 
v___x_15808__boxed_2862_ = lean_unbox(v___x_2842_);
v___x_15811__boxed_2863_ = lean_unbox(v___x_2845_);
v___x_15812__boxed_2864_ = lean_unbox(v___x_2849_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_mkCasesOnCoinductive_spec__6___lam__3(v___x_2839_, v___x_2840_, v___x_2841_, v___x_15808__boxed_2862_, v___x_2843_, v___x_2844_, v___x_15811__boxed_2863_, v_params_2846_, v_args_2847_, v_indices_2848_, v___x_15812__boxed_2864_, v_a_2850_, v___x_2851_, v___x_2852_, v___f_2853_, v___x_2854_, v_targetArgs_2855_, v_x_2856_, v___y_2857_, v___y_2858_, v___y_2859_, v___y_2860_);
v_res_2865_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2865_, 0, _res.v0);
}
lean_dec(v___y_2860_);
lean_dec_ref(v___y_2859_);
lean_dec(v___y_2858_);
lean_dec_ref(v___y_2857_);
lean_dec_ref(v_x_2856_);
lean_dec_ref(v_targetArgs_2855_);
lean_dec_ref(v_a_2850_);
lean_dec_ref(v_indices_2848_);
lean_dec_ref(v_args_2847_);
lean_dec(v___x_2840_);
lean_dec(v___x_2839_);
return v_res_2865_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_mkCasesOnCoinductive_spec__6___lam__4(lean_object* v___x_2866_, lean_object* v___x_2867_, lean_object* v___x_2868_, uint8_t v___x_2869_, lean_object* v___x_2870_, lean_object* v___x_2871_, uint8_t v___x_2872_, lean_object* v_params_2873_, lean_object* v_args_2874_, uint8_t v___x_2875_, lean_object* v_a_2876_, lean_object* v___x_2877_, lean_object* v___x_2878_, lean_object* v___f_2879_, lean_object* v___x_2880_, lean_object* v___x_2881_, lean_object* v_indices_2882_, lean_object* v_goalType_2883_, lean_object* v___y_2884_, lean_object* v___y_2885_, lean_object* v___y_2886_, lean_object* v___y_2887_){
_start:
{
lean_object* v___x_2889_; lean_object* v___x_2890_; lean_object* v___x_2891_; lean_object* v___x_2892_; lean_object* v___f_2893_; 
v___x_2889_ = l_Lean_mkAppN(v___x_2866_, v_indices_2882_);
v___x_2890_ = lean_box(v___x_2869_);
v___x_2891_ = lean_box(v___x_2872_);
v___x_2892_ = lean_box(v___x_2875_);
v___f_2893_ = lean_alloc_closure((void*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_mkCasesOnCoinductive_spec__6___lam__3___boxed), 23, 16);
lean_closure_set(v___f_2893_, 0, v___x_2867_);
lean_closure_set(v___f_2893_, 1, v___x_2868_);
lean_closure_set(v___f_2893_, 2, v___x_2889_);
lean_closure_set(v___f_2893_, 3, v___x_2890_);
lean_closure_set(v___f_2893_, 4, v___x_2870_);
lean_closure_set(v___f_2893_, 5, v___x_2871_);
lean_closure_set(v___f_2893_, 6, v___x_2891_);
lean_closure_set(v___f_2893_, 7, v_params_2873_);
lean_closure_set(v___f_2893_, 8, v_args_2874_);
lean_closure_set(v___f_2893_, 9, v_indices_2882_);
lean_closure_set(v___f_2893_, 10, v___x_2892_);
lean_closure_set(v___f_2893_, 11, v_a_2876_);
lean_closure_set(v___f_2893_, 12, v___x_2877_);
lean_closure_set(v___f_2893_, 13, v___x_2878_);
lean_closure_set(v___f_2893_, 14, v___f_2879_);
lean_closure_set(v___f_2893_, 15, v___x_2880_);
return l_Lean_Meta_forallBoundedTelescope___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_mkCasesOnCoinductive_spec__5___redArg(v_goalType_2883_, v___x_2881_, v___f_2893_, v___x_2875_, v___x_2875_, v___y_2884_, v___y_2885_, v___y_2886_, v___y_2887_);
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_mkCasesOnCoinductive_spec__6___lam__4___boxed(lean_object** _args){
lean_object* v___x_2896_ = _args[0];
lean_object* v___x_2897_ = _args[1];
lean_object* v___x_2898_ = _args[2];
lean_object* v___x_2899_ = _args[3];
lean_object* v___x_2900_ = _args[4];
lean_object* v___x_2901_ = _args[5];
lean_object* v___x_2902_ = _args[6];
lean_object* v_params_2903_ = _args[7];
lean_object* v_args_2904_ = _args[8];
lean_object* v___x_2905_ = _args[9];
lean_object* v_a_2906_ = _args[10];
lean_object* v___x_2907_ = _args[11];
lean_object* v___x_2908_ = _args[12];
lean_object* v___f_2909_ = _args[13];
lean_object* v___x_2910_ = _args[14];
lean_object* v___x_2911_ = _args[15];
lean_object* v_indices_2912_ = _args[16];
lean_object* v_goalType_2913_ = _args[17];
lean_object* v___y_2914_ = _args[18];
lean_object* v___y_2915_ = _args[19];
lean_object* v___y_2916_ = _args[20];
lean_object* v___y_2917_ = _args[21];
lean_object* v___y_2918_ = _args[22];
_start:
{
uint8_t v___x_16032__boxed_2919_; uint8_t v___x_16035__boxed_2920_; uint8_t v___x_16036__boxed_2921_; lean_object* v_res_2922_; 
v___x_16032__boxed_2919_ = lean_unbox(v___x_2899_);
v___x_16035__boxed_2920_ = lean_unbox(v___x_2902_);
v___x_16036__boxed_2921_ = lean_unbox(v___x_2905_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_mkCasesOnCoinductive_spec__6___lam__4(v___x_2896_, v___x_2897_, v___x_2898_, v___x_16032__boxed_2919_, v___x_2900_, v___x_2901_, v___x_16035__boxed_2920_, v_params_2903_, v_args_2904_, v___x_16036__boxed_2921_, v_a_2906_, v___x_2907_, v___x_2908_, v___f_2909_, v___x_2910_, v___x_2911_, v_indices_2912_, v_goalType_2913_, v___y_2914_, v___y_2915_, v___y_2916_, v___y_2917_);
v_res_2922_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2922_, 0, _res.v0);
}
lean_dec(v___y_2917_);
lean_dec_ref(v___y_2916_);
lean_dec(v___y_2915_);
lean_dec_ref(v___y_2914_);
return v_res_2922_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_mkCasesOnCoinductive_spec__6___lam__5(lean_object* v___x_2923_, uint8_t v___x_2924_, lean_object* v_snd_2925_, lean_object* v___x_2926_, uint8_t v___x_2927_, lean_object* v___x_2928_, lean_object* v___x_2929_, lean_object* v_a_2930_, lean_object* v___x_2931_, lean_object* v___x_2932_, uint8_t v___x_2933_, lean_object* v___x_2934_, lean_object* v_params_2935_, lean_object* v_args_2936_, lean_object* v_a_2937_, lean_object* v___x_2938_, lean_object* v___x_2939_, lean_object* v___f_2940_, lean_object* v___x_2941_, lean_object* v___x_2942_, lean_object* v_numIndices_2943_, lean_object* v_goalType_2944_, lean_object* v___x_2945_, lean_object* v___x_2946_, lean_object* v_fst_2947_, lean_object* v___x_2948_, lean_object* v___y_2949_, lean_object* v___y_2950_, lean_object* v___y_2951_, lean_object* v___y_2952_){
_start:
{
lean_object* v_lctx_2954_; lean_object* v___x_2955_; lean_object* v___x_2956_; uint8_t v___x_2957_; lean_object* v___x_2958_; uint8_t v___x_2959_; lean_object* v___x_2960_; lean_object* v___y_2961_; uint8_t v___y_2962_; 
v_lctx_2954_ = lean_ctor_get(v___y_2949_, 2);
v___x_2955_ = l_Lean_LocalContext_get_x21(v_lctx_2954_, v___x_2923_);
v___x_2956_ = l_Lean_LocalDecl_type(v___x_2955_);
lean_dec_ref(v___x_2955_);
v___x_2957_ = 2;
v___x_2958_ = lean_box(0);
v___x_2959_ = 0;
v___x_2960_ = lean_alloc_ctor(0, 1, 3);
lean_ctor_set(v___x_2960_, 0, v___x_2958_);
lean_ctor_set_uint8(v___x_2960_, sizeof(void*)*1, v___x_2957_);
lean_ctor_set_uint8(v___x_2960_, sizeof(void*)*1 + 1, v___x_2924_);
lean_ctor_set_uint8(v___x_2960_, sizeof(void*)*1 + 2, v___x_2959_);
lean_inc_ref(v___x_2926_);
lean_inc(v_snd_2925_);
{
struct lean_results_1 _res = l_Lean_MVarId_rewrite(v_snd_2925_, v___x_2956_, v___x_2926_, v___x_2924_, v___x_2960_, v___y_2949_, v___y_2950_, v___y_2951_, v___y_2952_);
v___y_2961_ = _res.v0;
v___y_2962_ = _res.v1;
}
if (v___y_2962_ == 0)
{
lean_object* v_eNew_2963_; lean_object* v_eqProof_2964_; lean_object* v___x_2965_; lean_object* v___f_2966_; lean_object* v___y_2967_; uint8_t v___y_2968_; 
v_eNew_2963_ = lean_ctor_get(v___y_2961_, 0);
lean_inc_ref(v_eNew_2963_);
v_eqProof_2964_ = lean_ctor_get(v___y_2961_, 1);
lean_inc_ref(v_eqProof_2964_);
lean_dec(v___y_2961_);
lean_inc(v___x_2923_);
v___x_2965_ = l_Lean_mkFVar(v___x_2923_);
lean_inc(v_snd_2925_);
v___f_2966_ = lean_alloc_closure((void*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_mkCasesOnCoinductive_spec__6___lam__2___boxed), 10, 5);
lean_closure_set(v___f_2966_, 0, v_eqProof_2964_);
lean_closure_set(v___f_2966_, 1, v___x_2965_);
lean_closure_set(v___f_2966_, 2, v_eNew_2963_);
lean_closure_set(v___f_2966_, 3, v_snd_2925_);
lean_closure_set(v___f_2966_, 4, v___x_2923_);
{
struct lean_results_1 _res = l_Lean_MVarId_withContext___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_mkCasesOnCoinductive_spec__4___redArg(v_snd_2925_, v___f_2966_, v___y_2949_, v___y_2950_, v___y_2951_, v___y_2952_);
v___y_2967_ = _res.v0;
v___y_2968_ = _res.v1;
}
if (v___y_2968_ == 0)
{
lean_object* v___y_2970_; uint8_t v___x_2986_; 
v___x_2986_ = lean_nat_dec_lt(v___x_2945_, v___x_2946_);
if (v___x_2986_ == 0)
{
v___y_2970_ = v_fst_2947_;
goto v___jp_2969_;
}
else
{
lean_object* v_fvarId_2987_; lean_object* v_xs_x27_2988_; lean_object* v___x_2989_; 
v_fvarId_2987_ = lean_ctor_get(v___y_2967_, 0);
v_xs_x27_2988_ = lean_array_fset(v_fst_2947_, v___x_2945_, v___x_2948_);
lean_inc(v_fvarId_2987_);
v___x_2989_ = lean_array_fset(v_xs_x27_2988_, v___x_2945_, v_fvarId_2987_);
v___y_2970_ = v___x_2989_;
goto v___jp_2969_;
}
v___jp_2969_:
{
lean_object* v_mvarId_2971_; lean_object* v___y_2972_; uint8_t v___y_2973_; 
v_mvarId_2971_ = lean_ctor_get(v___y_2967_, 1);
lean_inc(v_mvarId_2971_);
lean_dec(v___y_2967_);
{
struct lean_results_1 _res = l_Lean_MVarId_revert(v_mvarId_2971_, v___y_2970_, v___x_2927_, v___x_2927_, v___y_2949_, v___y_2950_, v___y_2951_, v___y_2952_);
v___y_2972_ = _res.v0;
v___y_2973_ = _res.v1;
}
if (v___y_2973_ == 0)
{
lean_object* v_snd_2974_; lean_object* v___y_2975_; uint8_t v___y_2976_; 
v_snd_2974_ = lean_ctor_get(v___y_2972_, 1);
lean_inc(v_snd_2974_);
lean_dec(v___y_2972_);
{
struct lean_results_1 _res = l_Lean_MVarId_assign___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_generateEqLemmas_spec__4___redArg(v_snd_2974_, v___x_2928_, v___y_2950_);
v___y_2975_ = _res.v0;
v___y_2976_ = _res.v1;
}
if (v___y_2976_ == 0)
{
lean_object* v___x_2977_; lean_object* v___x_2978_; lean_object* v___x_2979_; lean_object* v___x_2980_; lean_object* v___f_2981_; lean_object* v___x_2982_; 
lean_dec(v___y_2975_);
v___x_2977_ = l_Lean_Expr_app___override(v___x_2929_, v_a_2930_);
v___x_2978_ = lean_box(v___x_2933_);
v___x_2979_ = lean_box(v___x_2924_);
v___x_2980_ = lean_box(v___x_2927_);
v___f_2981_ = lean_alloc_closure((void*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_mkCasesOnCoinductive_spec__6___lam__4___boxed), 23, 16);
lean_closure_set(v___f_2981_, 0, v___x_2977_);
lean_closure_set(v___f_2981_, 1, v___x_2931_);
lean_closure_set(v___f_2981_, 2, v___x_2932_);
lean_closure_set(v___f_2981_, 3, v___x_2978_);
lean_closure_set(v___f_2981_, 4, v___x_2934_);
lean_closure_set(v___f_2981_, 5, v___x_2926_);
lean_closure_set(v___f_2981_, 6, v___x_2979_);
lean_closure_set(v___f_2981_, 7, v_params_2935_);
lean_closure_set(v___f_2981_, 8, v_args_2936_);
lean_closure_set(v___f_2981_, 9, v___x_2980_);
lean_closure_set(v___f_2981_, 10, v_a_2937_);
lean_closure_set(v___f_2981_, 11, v___x_2938_);
lean_closure_set(v___f_2981_, 12, v___x_2939_);
lean_closure_set(v___f_2981_, 13, v___f_2940_);
lean_closure_set(v___f_2981_, 14, v___x_2941_);
lean_closure_set(v___f_2981_, 15, v___x_2942_);
v___x_2982_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2982_, 0, v_numIndices_2943_);
return l_Lean_Meta_forallBoundedTelescope___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_mkCasesOnCoinductive_spec__5___redArg(v_goalType_2944_, v___x_2982_, v___f_2981_, v___x_2927_, v___x_2927_, v___y_2949_, v___y_2950_, v___y_2951_, v___y_2952_);
}
else
{
lean_dec_ref(v_goalType_2944_);
lean_dec(v_numIndices_2943_);
lean_dec(v___x_2942_);
lean_dec(v___x_2941_);
lean_dec_ref(v___f_2940_);
lean_dec_ref(v___x_2939_);
lean_dec(v___x_2938_);
lean_dec_ref(v_a_2937_);
lean_dec_ref(v_args_2936_);
lean_dec_ref(v_params_2935_);
lean_dec(v___x_2934_);
lean_dec(v___x_2932_);
lean_dec(v___x_2931_);
lean_dec_ref(v_a_2930_);
lean_dec_ref(v___x_2929_);
lean_dec_ref(v___x_2926_);
struct lean_results_1 _res = {v___y_2975_, v___y_2976_};
return _res;
}
}
else
{
uint8_t v_tag_2985_; 
lean_dec_ref(v_goalType_2944_);
lean_dec(v_numIndices_2943_);
lean_dec(v___x_2942_);
lean_dec(v___x_2941_);
lean_dec_ref(v___f_2940_);
lean_dec_ref(v___x_2939_);
lean_dec(v___x_2938_);
lean_dec_ref(v_a_2937_);
lean_dec_ref(v_args_2936_);
lean_dec_ref(v_params_2935_);
lean_dec(v___x_2934_);
lean_dec(v___x_2932_);
lean_dec(v___x_2931_);
lean_dec_ref(v_a_2930_);
lean_dec_ref(v___x_2929_);
lean_dec_ref(v___x_2928_);
lean_dec_ref(v___x_2926_);
v_tag_2985_ = 1;
struct lean_results_1 _res = {v___y_2972_, v_tag_2985_};
return _res;
}
}
}
else
{
uint8_t v_tag_2990_; 
lean_dec_ref(v_fst_2947_);
lean_dec_ref(v_goalType_2944_);
lean_dec(v_numIndices_2943_);
lean_dec(v___x_2942_);
lean_dec(v___x_2941_);
lean_dec_ref(v___f_2940_);
lean_dec_ref(v___x_2939_);
lean_dec(v___x_2938_);
lean_dec_ref(v_a_2937_);
lean_dec_ref(v_args_2936_);
lean_dec_ref(v_params_2935_);
lean_dec(v___x_2934_);
lean_dec(v___x_2932_);
lean_dec(v___x_2931_);
lean_dec_ref(v_a_2930_);
lean_dec_ref(v___x_2929_);
lean_dec_ref(v___x_2928_);
lean_dec_ref(v___x_2926_);
v_tag_2990_ = 1;
struct lean_results_1 _res = {v___y_2967_, v_tag_2990_};
return _res;
}
}
else
{
uint8_t v_tag_2991_; 
lean_dec_ref(v_fst_2947_);
lean_dec_ref(v_goalType_2944_);
lean_dec(v_numIndices_2943_);
lean_dec(v___x_2942_);
lean_dec(v___x_2941_);
lean_dec_ref(v___f_2940_);
lean_dec_ref(v___x_2939_);
lean_dec(v___x_2938_);
lean_dec_ref(v_a_2937_);
lean_dec_ref(v_args_2936_);
lean_dec_ref(v_params_2935_);
lean_dec(v___x_2934_);
lean_dec(v___x_2932_);
lean_dec(v___x_2931_);
lean_dec_ref(v_a_2930_);
lean_dec_ref(v___x_2929_);
lean_dec_ref(v___x_2928_);
lean_dec_ref(v___x_2926_);
lean_dec(v_snd_2925_);
lean_dec(v___x_2923_);
v_tag_2991_ = 1;
struct lean_results_1 _res = {v___y_2961_, v_tag_2991_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_mkCasesOnCoinductive_spec__6___lam__5___boxed(lean_object** _args){
lean_object* v___x_2992_ = _args[0];
lean_object* v___x_2993_ = _args[1];
lean_object* v_snd_2994_ = _args[2];
lean_object* v___x_2995_ = _args[3];
lean_object* v___x_2996_ = _args[4];
lean_object* v___x_2997_ = _args[5];
lean_object* v___x_2998_ = _args[6];
lean_object* v_a_2999_ = _args[7];
lean_object* v___x_3000_ = _args[8];
lean_object* v___x_3001_ = _args[9];
lean_object* v___x_3002_ = _args[10];
lean_object* v___x_3003_ = _args[11];
lean_object* v_params_3004_ = _args[12];
lean_object* v_args_3005_ = _args[13];
lean_object* v_a_3006_ = _args[14];
lean_object* v___x_3007_ = _args[15];
lean_object* v___x_3008_ = _args[16];
lean_object* v___f_3009_ = _args[17];
lean_object* v___x_3010_ = _args[18];
lean_object* v___x_3011_ = _args[19];
lean_object* v_numIndices_3012_ = _args[20];
lean_object* v_goalType_3013_ = _args[21];
lean_object* v___x_3014_ = _args[22];
lean_object* v___x_3015_ = _args[23];
lean_object* v_fst_3016_ = _args[24];
lean_object* v___x_3017_ = _args[25];
lean_object* v___y_3018_ = _args[26];
lean_object* v___y_3019_ = _args[27];
lean_object* v___y_3020_ = _args[28];
lean_object* v___y_3021_ = _args[29];
lean_object* v___y_3022_ = _args[30];
_start:
{
uint8_t v___x_16114__boxed_3023_; uint8_t v___x_16117__boxed_3024_; uint8_t v___x_16123__boxed_3025_; lean_object* v_res_3026_; 
v___x_16114__boxed_3023_ = lean_unbox(v___x_2993_);
v___x_16117__boxed_3024_ = lean_unbox(v___x_2996_);
v___x_16123__boxed_3025_ = lean_unbox(v___x_3002_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_mkCasesOnCoinductive_spec__6___lam__5(v___x_2992_, v___x_16114__boxed_3023_, v_snd_2994_, v___x_2995_, v___x_16117__boxed_3024_, v___x_2997_, v___x_2998_, v_a_2999_, v___x_3000_, v___x_3001_, v___x_16123__boxed_3025_, v___x_3003_, v_params_3004_, v_args_3005_, v_a_3006_, v___x_3007_, v___x_3008_, v___f_3009_, v___x_3010_, v___x_3011_, v_numIndices_3012_, v_goalType_3013_, v___x_3014_, v___x_3015_, v_fst_3016_, v___x_3017_, v___y_3018_, v___y_3019_, v___y_3020_, v___y_3021_);
v_res_3026_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3026_, 0, _res.v0);
}
lean_dec(v___y_3021_);
lean_dec_ref(v___y_3020_);
lean_dec(v___y_3019_);
lean_dec_ref(v___y_3018_);
lean_dec(v___x_3015_);
lean_dec(v___x_3014_);
return v_res_3026_;
}
}
LEAN_EXPORT uint8_t l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_mkCasesOnCoinductive_spec__6___lam__1(uint8_t v___x_3027_, lean_object* v_x_3028_){
_start:
{
return v___x_3027_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_mkCasesOnCoinductive_spec__6___lam__1___boxed(lean_object* v___x_3029_, lean_object* v_x_3030_){
_start:
{
uint8_t v___x_16259__boxed_3031_; uint8_t v_res_3032_; lean_object* v_r_3033_; 
v___x_16259__boxed_3031_ = lean_unbox(v___x_3029_);
v_res_3032_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_mkCasesOnCoinductive_spec__6___lam__1(v___x_16259__boxed_3031_, v_x_3030_);
lean_dec(v_x_3030_);
v_r_3033_ = lean_box(v_res_3032_);
return v_r_3033_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_mkCasesOnCoinductive_spec__6___lam__6(lean_object* v___x_3037_, lean_object* v_a_3038_, lean_object* v___x_3039_, lean_object* v_numIndices_3040_, lean_object* v___x_3041_, lean_object* v___x_3042_, lean_object* v___x_3043_, lean_object* v_params_3044_, lean_object* v_a_3045_, lean_object* v___x_3046_, lean_object* v___x_3047_, lean_object* v___x_3048_, lean_object* v___x_3049_, lean_object* v_args_3050_, lean_object* v_goalType_3051_, lean_object* v___y_3052_, lean_object* v___y_3053_, lean_object* v___y_3054_, lean_object* v___y_3055_){
_start:
{
lean_object* v___x_3057_; uint8_t v___x_3058_; 
v___x_3057_ = lean_array_get_size(v_args_3050_);
v___x_3058_ = lean_nat_dec_eq(v___x_3057_, v___x_3037_);
if (v___x_3058_ == 0)
{
lean_object* v___x_3059_; 
lean_dec_ref(v_goalType_3051_);
lean_dec_ref(v_args_3050_);
lean_dec(v___x_3048_);
lean_dec_ref(v___x_3047_);
lean_dec(v___x_3046_);
lean_dec_ref(v_a_3045_);
lean_dec_ref(v_params_3044_);
lean_dec_ref(v___x_3043_);
lean_dec_ref(v___x_3042_);
lean_dec(v_numIndices_3040_);
lean_dec(v___x_3039_);
lean_dec(v___x_3037_);
v___x_3059_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_mkCasesOnCoinductive_spec__6___lam__3___closed__1, &l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_mkCasesOnCoinductive_spec__6___lam__3___closed__1_once, _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_mkCasesOnCoinductive_spec__6___lam__3___closed__1);
return l_Lean_throwError___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_generateEqLemmas_spec__1___redArg(v___x_3059_, v___y_3052_, v___y_3053_, v___y_3054_, v___y_3055_);
}
else
{
if (lean_ptr_tag(v_a_3038_) == 7)
{
lean_object* v_binderType_3062_; lean_object* v___x_3063_; lean_object* v___x_3064_; uint8_t v___x_3065_; lean_object* v___x_3066_; lean_object* v___y_3067_; uint8_t v___y_3068_; 
v_binderType_3062_ = lean_ctor_get(v_a_3038_, 1);
v___x_3063_ = lean_array_fget(v_args_3050_, v___x_3039_);
lean_inc_ref(v_binderType_3062_);
v___x_3064_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3064_, 0, v_binderType_3062_);
v___x_3065_ = 0;
v___x_3066_ = lean_box(0);
{
struct lean_results_1 _res = l_Lean_Meta_mkFreshExprMVar(v___x_3064_, v___x_3065_, v___x_3066_, v___y_3052_, v___y_3053_, v___y_3054_, v___y_3055_);
v___y_3067_ = _res.v0;
v___y_3068_ = _res.v1;
}
if (v___y_3068_ == 0)
{
lean_object* v___x_3069_; lean_object* v___x_3070_; lean_object* v___x_3071_; uint8_t v___x_3072_; lean_object* v___f_3073_; lean_object* v___y_3074_; uint8_t v___y_3075_; 
v___x_3069_ = l_Lean_Expr_mvarId_x21(v___y_3067_);
v___x_3070_ = lean_nat_add(v_numIndices_3040_, v___x_3037_);
v___x_3071_ = lean_box(0);
v___x_3072_ = 0;
v___f_3073_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_mkCasesOnCoinductive_spec__6___lam__6___closed__0));
{
struct lean_results_1 _res = l_Lean_Meta_introNCore(v___x_3069_, v___x_3070_, v___x_3071_, v___x_3072_, v___x_3072_, v___y_3052_, v___y_3053_, v___y_3054_, v___y_3055_);
v___y_3074_ = _res.v0;
v___y_3075_ = _res.v1;
}
if (v___y_3075_ == 0)
{
lean_object* v_fst_3076_; lean_object* v_snd_3077_; lean_object* v___x_3078_; lean_object* v___x_3079_; lean_object* v___x_3080_; lean_object* v___x_3081_; lean_object* v___x_3082_; lean_object* v___x_3083_; lean_object* v___f_3084_; 
v_fst_3076_ = lean_ctor_get(v___y_3074_, 0);
lean_inc(v_fst_3076_);
v_snd_3077_ = lean_ctor_get(v___y_3074_, 1);
lean_inc_n(v_snd_3077_, 2);
lean_dec(v___y_3074_);
v___x_3078_ = lean_array_get_size(v_fst_3076_);
v___x_3079_ = lean_nat_sub(v___x_3078_, v___x_3037_);
v___x_3080_ = lean_array_get(v___x_3041_, v_fst_3076_, v___x_3079_);
v___x_3081_ = lean_box(v___x_3058_);
v___x_3082_ = lean_box(v___x_3072_);
v___x_3083_ = lean_box(v___x_3065_);
v___f_3084_ = lean_alloc_closure((void*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_mkCasesOnCoinductive_spec__6___lam__5___boxed), 31, 26);
lean_closure_set(v___f_3084_, 0, v___x_3080_);
lean_closure_set(v___f_3084_, 1, v___x_3081_);
lean_closure_set(v___f_3084_, 2, v_snd_3077_);
lean_closure_set(v___f_3084_, 3, v___x_3042_);
lean_closure_set(v___f_3084_, 4, v___x_3082_);
lean_closure_set(v___f_3084_, 5, v___x_3063_);
lean_closure_set(v___f_3084_, 6, v___x_3043_);
lean_closure_set(v___f_3084_, 7, v___y_3067_);
lean_closure_set(v___f_3084_, 8, v___x_3037_);
lean_closure_set(v___f_3084_, 9, v___x_3039_);
lean_closure_set(v___f_3084_, 10, v___x_3083_);
lean_closure_set(v___f_3084_, 11, v___x_3066_);
lean_closure_set(v___f_3084_, 12, v_params_3044_);
lean_closure_set(v___f_3084_, 13, v_args_3050_);
lean_closure_set(v___f_3084_, 14, v_a_3045_);
lean_closure_set(v___f_3084_, 15, v___x_3046_);
lean_closure_set(v___f_3084_, 16, v___x_3047_);
lean_closure_set(v___f_3084_, 17, v___f_3073_);
lean_closure_set(v___f_3084_, 18, v___x_3071_);
lean_closure_set(v___f_3084_, 19, v___x_3048_);
lean_closure_set(v___f_3084_, 20, v_numIndices_3040_);
lean_closure_set(v___f_3084_, 21, v_goalType_3051_);
lean_closure_set(v___f_3084_, 22, v___x_3079_);
lean_closure_set(v___f_3084_, 23, v___x_3078_);
lean_closure_set(v___f_3084_, 24, v_fst_3076_);
lean_closure_set(v___f_3084_, 25, v___x_3049_);
return l_Lean_MVarId_withContext___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_mkCasesOnCoinductive_spec__4___redArg(v_snd_3077_, v___f_3084_, v___y_3052_, v___y_3053_, v___y_3054_, v___y_3055_);
}
else
{
uint8_t v_tag_3087_; 
lean_dec(v___y_3067_);
lean_dec(v___x_3063_);
lean_dec_ref(v_goalType_3051_);
lean_dec_ref(v_args_3050_);
lean_dec(v___x_3048_);
lean_dec_ref(v___x_3047_);
lean_dec(v___x_3046_);
lean_dec_ref(v_a_3045_);
lean_dec_ref(v_params_3044_);
lean_dec_ref(v___x_3043_);
lean_dec_ref(v___x_3042_);
lean_dec(v_numIndices_3040_);
lean_dec(v___x_3039_);
lean_dec(v___x_3037_);
v_tag_3087_ = 1;
struct lean_results_1 _res = {v___y_3074_, v_tag_3087_};
return _res;
}
}
else
{
uint8_t v_tag_3088_; 
lean_dec(v___x_3063_);
lean_dec_ref(v_goalType_3051_);
lean_dec_ref(v_args_3050_);
lean_dec(v___x_3048_);
lean_dec_ref(v___x_3047_);
lean_dec(v___x_3046_);
lean_dec_ref(v_a_3045_);
lean_dec_ref(v_params_3044_);
lean_dec_ref(v___x_3043_);
lean_dec_ref(v___x_3042_);
lean_dec(v_numIndices_3040_);
lean_dec(v___x_3039_);
lean_dec(v___x_3037_);
v_tag_3088_ = 1;
struct lean_results_1 _res = {v___y_3067_, v_tag_3088_};
return _res;
}
}
else
{
lean_object* v___x_3089_; 
lean_dec_ref(v_goalType_3051_);
lean_dec_ref(v_args_3050_);
lean_dec(v___x_3048_);
lean_dec_ref(v___x_3047_);
lean_dec(v___x_3046_);
lean_dec_ref(v_a_3045_);
lean_dec_ref(v_params_3044_);
lean_dec_ref(v___x_3043_);
lean_dec_ref(v___x_3042_);
lean_dec(v_numIndices_3040_);
lean_dec(v___x_3039_);
lean_dec(v___x_3037_);
v___x_3089_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_mkCasesOnCoinductive_spec__6___lam__3___closed__7, &l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_mkCasesOnCoinductive_spec__6___lam__3___closed__7_once, _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_mkCasesOnCoinductive_spec__6___lam__3___closed__7);
return l_Lean_throwError___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_generateEqLemmas_spec__1___redArg(v___x_3089_, v___y_3052_, v___y_3053_, v___y_3054_, v___y_3055_);
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_mkCasesOnCoinductive_spec__6___lam__6___boxed(lean_object** _args){
lean_object* v___x_3092_ = _args[0];
lean_object* v_a_3093_ = _args[1];
lean_object* v___x_3094_ = _args[2];
lean_object* v_numIndices_3095_ = _args[3];
lean_object* v___x_3096_ = _args[4];
lean_object* v___x_3097_ = _args[5];
lean_object* v___x_3098_ = _args[6];
lean_object* v_params_3099_ = _args[7];
lean_object* v_a_3100_ = _args[8];
lean_object* v___x_3101_ = _args[9];
lean_object* v___x_3102_ = _args[10];
lean_object* v___x_3103_ = _args[11];
lean_object* v___x_3104_ = _args[12];
lean_object* v_args_3105_ = _args[13];
lean_object* v_goalType_3106_ = _args[14];
lean_object* v___y_3107_ = _args[15];
lean_object* v___y_3108_ = _args[16];
lean_object* v___y_3109_ = _args[17];
lean_object* v___y_3110_ = _args[18];
lean_object* v___y_3111_ = _args[19];
_start:
{
lean_object* v_res_3112_; 
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_mkCasesOnCoinductive_spec__6___lam__6(v___x_3092_, v_a_3093_, v___x_3094_, v_numIndices_3095_, v___x_3096_, v___x_3097_, v___x_3098_, v_params_3099_, v_a_3100_, v___x_3101_, v___x_3102_, v___x_3103_, v___x_3104_, v_args_3105_, v_goalType_3106_, v___y_3107_, v___y_3108_, v___y_3109_, v___y_3110_);
v_res_3112_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3112_, 0, _res.v0);
}
lean_dec(v___y_3110_);
lean_dec_ref(v___y_3109_);
lean_dec(v___y_3108_);
lean_dec_ref(v___y_3107_);
lean_dec(v___x_3096_);
lean_dec_ref(v_a_3093_);
return v_res_3112_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_mkCasesOnCoinductive_spec__3_spec__4(lean_object* v_constName_3113_, lean_object* v___y_3114_, lean_object* v___y_3115_, lean_object* v___y_3116_, lean_object* v___y_3117_){
_start:
{
lean_object* v___x_3119_; lean_object* v_env_3120_; uint8_t v___x_3121_; lean_object* v___x_3122_; 
v___x_3119_ = lean_st_ref_get(v___y_3117_);
v_env_3120_ = lean_ctor_get(v___x_3119_, 0);
lean_inc_ref(v_env_3120_);
lean_dec(v___x_3119_);
v___x_3121_ = 0;
v___x_3122_ = l_Lean_Environment_findConstVal_x3f(v_env_3120_, v_constName_3113_, v___x_3121_);
lean_dec_ref(v_env_3120_);
if (!lean_is_scalar(v___x_3122_))
{
lean_object* v_val_3125_; uint8_t v_tag_3126_; 
lean_dec(v_constName_3113_);
v_val_3125_ = lean_ctor_get(v___x_3122_, 0);
lean_inc(v_val_3125_);
lean_dec_ref_known(v___x_3122_, 1);
v_tag_3126_ = 0;
struct lean_results_1 _res = {v_val_3125_, v_tag_3126_};
return _res;
}
else
{
return l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_mkCasesOnCoinductive_spec__2_spec__2___redArg(v_constName_3113_, v___y_3114_, v___y_3115_, v___y_3116_, v___y_3117_);
}
}
}
LEAN_EXPORT lean_object* l_Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_mkCasesOnCoinductive_spec__3_spec__4___boxed(lean_object* v_constName_3127_, lean_object* v___y_3128_, lean_object* v___y_3129_, lean_object* v___y_3130_, lean_object* v___y_3131_, lean_object* v___y_3132_){
_start:
{
lean_object* v_res_3133_; 
{
struct lean_results_1 _res = l_Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_mkCasesOnCoinductive_spec__3_spec__4(v_constName_3127_, v___y_3128_, v___y_3129_, v___y_3130_, v___y_3131_);
v_res_3133_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3133_, 0, _res.v0);
}
lean_dec(v___y_3131_);
lean_dec_ref(v___y_3130_);
lean_dec(v___y_3129_);
lean_dec_ref(v___y_3128_);
return v_res_3133_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_mkConstWithLevelParams___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_mkCasesOnCoinductive_spec__3(lean_object* v_constName_3134_, lean_object* v___y_3135_, lean_object* v___y_3136_, lean_object* v___y_3137_, lean_object* v___y_3138_){
_start:
{
lean_object* v___y_3140_; uint8_t v___y_3141_; 
lean_inc(v_constName_3134_);
{
struct lean_results_1 _res = l_Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_mkCasesOnCoinductive_spec__3_spec__4(v_constName_3134_, v___y_3135_, v___y_3136_, v___y_3137_, v___y_3138_);
v___y_3140_ = _res.v0;
v___y_3141_ = _res.v1;
}
if (v___y_3141_ == 0)
{
lean_object* v_levelParams_3142_; lean_object* v___x_3143_; lean_object* v___x_3144_; lean_object* v___x_3145_; uint8_t v_tag_3146_; 
v_levelParams_3142_ = lean_ctor_get(v___y_3140_, 1);
lean_inc(v_levelParams_3142_);
lean_dec(v___y_3140_);
v___x_3143_ = lean_box(0);
v___x_3144_ = l_List_mapTR_loop___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_generateEqLemmas_spec__0(v_levelParams_3142_, v___x_3143_);
v___x_3145_ = l_Lean_mkConst(v_constName_3134_, v___x_3144_);
v_tag_3146_ = 0;
struct lean_results_1 _res = {v___x_3145_, v_tag_3146_};
return _res;
}
else
{
uint8_t v_tag_3147_; 
lean_dec(v_constName_3134_);
v_tag_3147_ = 1;
struct lean_results_1 _res = {v___y_3140_, v_tag_3147_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_mkConstWithLevelParams___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_mkCasesOnCoinductive_spec__3___boxed(lean_object* v_constName_3148_, lean_object* v___y_3149_, lean_object* v___y_3150_, lean_object* v___y_3151_, lean_object* v___y_3152_, lean_object* v___y_3153_){
_start:
{
lean_object* v_res_3154_; 
{
struct lean_results_1 _res = l_Lean_mkConstWithLevelParams___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_mkCasesOnCoinductive_spec__3(v_constName_3148_, v___y_3149_, v___y_3150_, v___y_3151_, v___y_3152_);
v_res_3154_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3154_, 0, _res.v0);
}
lean_dec(v___y_3152_);
lean_dec_ref(v___y_3151_);
lean_dec(v___y_3150_);
lean_dec_ref(v___y_3149_);
return v_res_3154_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_mkCasesOnCoinductive_spec__6(lean_object* v___y_3157_, lean_object* v_levels_3158_, lean_object* v_params_3159_, lean_object* v_predicates_3160_, lean_object* v_as_3161_, size_t v_sz_3162_, size_t v_i_3163_, lean_object* v_b_3164_, lean_object* v___y_3165_, lean_object* v___y_3166_, lean_object* v___y_3167_, lean_object* v___y_3168_){
_start:
{
uint8_t v___x_3170_; 
v___x_3170_ = lean_usize_dec_lt(v_i_3163_, v_sz_3162_);
if (v___x_3170_ == 0)
{
uint8_t v_tag_3171_; 
lean_dec_ref(v_params_3159_);
lean_dec(v_levels_3158_);
lean_dec_ref(v___y_3157_);
v_tag_3171_ = 0;
struct lean_results_1 _res = {v_b_3164_, v_tag_3171_};
return _res;
}
else
{
lean_object* v_a_3172_; lean_object* v_toConstantVal_3173_; lean_object* v_numParams_3174_; lean_object* v_numIndices_3175_; lean_object* v_name_3176_; lean_object* v___x_3177_; lean_object* v___x_3178_; lean_object* v___x_3179_; lean_object* v___f_3180_; lean_object* v___x_3181_; lean_object* v___y_3182_; uint8_t v___y_3183_; 
v_a_3172_ = lean_array_uget_borrowed(v_as_3161_, v_i_3163_);
v_toConstantVal_3173_ = lean_ctor_get(v_a_3172_, 0);
v_numParams_3174_ = lean_ctor_get(v_a_3172_, 1);
v_numIndices_3175_ = lean_ctor_get(v_a_3172_, 2);
v_name_3176_ = lean_ctor_get(v_toConstantVal_3173_, 0);
v___x_3177_ = lean_unsigned_to_nat(0u);
v___x_3178_ = lean_box(0);
v___x_3179_ = lean_box(0);
lean_inc_ref(v_params_3159_);
lean_inc(v_levels_3158_);
lean_inc_ref(v___y_3157_);
lean_inc_n(v_name_3176_, 2);
lean_inc(v_numParams_3174_);
v___f_3180_ = lean_alloc_closure((void*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_mkCasesOnCoinductive_spec__6___lam__0___boxed), 7, 6);
lean_closure_set(v___f_3180_, 0, v_numParams_3174_);
lean_closure_set(v___f_3180_, 1, v_name_3176_);
lean_closure_set(v___f_3180_, 2, v___y_3157_);
lean_closure_set(v___f_3180_, 3, v___x_3177_);
lean_closure_set(v___f_3180_, 4, v_levels_3158_);
lean_closure_set(v___f_3180_, 5, v_params_3159_);
v___x_3181_ = l_Lean_mkCasesOnName(v_name_3176_);
lean_inc(v___x_3181_);
{
struct lean_results_1 _res = l_Lean_getConstInfo___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_mkCasesOnCoinductive_spec__2(v___x_3181_, v___y_3165_, v___y_3166_, v___y_3167_, v___y_3168_);
v___y_3182_ = _res.v0;
v___y_3183_ = _res.v1;
}
if (v___y_3183_ == 0)
{
lean_object* v___y_3184_; uint8_t v___y_3185_; 
{
struct lean_results_1 _res = l_Lean_mkConstWithLevelParams___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_mkCasesOnCoinductive_spec__3(v___x_3181_, v___y_3165_, v___y_3166_, v___y_3167_, v___y_3168_);
v___y_3184_ = _res.v0;
v___y_3185_ = _res.v1;
}
if (v___y_3185_ == 0)
{
lean_object* v___x_3186_; lean_object* v___x_3187_; lean_object* v___x_3188_; 
lean_inc_ref(v_params_3159_);
v___x_3186_ = l_Array_append___redArg(v_params_3159_, v_predicates_3160_);
v___x_3187_ = l_Lean_mkAppN(v___y_3184_, v___x_3186_);
lean_dec_ref(v___x_3186_);
lean_inc_ref(v___x_3187_);
v___x_3188_ = lean_infer_type(v___x_3187_, v___y_3165_, v___y_3166_, v___y_3167_, v___y_3168_);
if (lean_ptr_tag(v___x_3188_) == 0)
{
lean_object* v_a_3189_; lean_object* v___x_3190_; lean_object* v___x_3191_; 
v_a_3189_ = lean_ctor_get(v___x_3188_, 0);
lean_inc(v_a_3189_);
lean_dec_ref_known(v___x_3188_, 1);
v___x_3190_ = lean_replace_expr(v___f_3180_, v_a_3189_);
lean_dec(v_a_3189_);
lean_dec_ref(v___f_3180_);
lean_inc_ref(v___x_3187_);
v___x_3191_ = lean_infer_type(v___x_3187_, v___y_3165_, v___y_3166_, v___y_3167_, v___y_3168_);
if (lean_ptr_tag(v___x_3191_) == 0)
{
lean_object* v_a_3192_; lean_object* v___x_3193_; lean_object* v___x_3194_; lean_object* v___x_3195_; lean_object* v___x_3196_; lean_object* v___x_3197_; lean_object* v___x_3198_; lean_object* v___f_3199_; uint8_t v___x_3200_; lean_object* v___y_3201_; uint8_t v___y_3202_; 
v_a_3192_ = lean_ctor_get(v___x_3191_, 0);
lean_inc(v_a_3192_);
lean_dec_ref_known(v___x_3191_, 1);
lean_inc(v_name_3176_);
v___x_3193_ = l_Lean_Elab_Command_removeFunctorPostfix(v_name_3176_);
v___x_3194_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_generateEqLemmas_spec__9___closed__1));
lean_inc(v___x_3193_);
v___x_3195_ = l_Lean_Name_append(v___x_3193_, v___x_3194_);
lean_inc(v_levels_3158_);
v___x_3196_ = l_Lean_mkConst(v___x_3195_, v_levels_3158_);
v___x_3197_ = lean_unsigned_to_nat(1u);
v___x_3198_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_mkCasesOnCoinductive_spec__6___closed__0));
lean_inc_ref(v___x_3190_);
lean_inc_ref(v_params_3159_);
lean_inc(v_numIndices_3175_);
v___f_3199_ = lean_alloc_closure((void*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_mkCasesOnCoinductive_spec__6___lam__6___boxed), 20, 13);
lean_closure_set(v___f_3199_, 0, v___x_3197_);
lean_closure_set(v___f_3199_, 1, v_a_3192_);
lean_closure_set(v___f_3199_, 2, v___x_3177_);
lean_closure_set(v___f_3199_, 3, v_numIndices_3175_);
lean_closure_set(v___f_3199_, 4, v___x_3178_);
lean_closure_set(v___f_3199_, 5, v___x_3196_);
lean_closure_set(v___f_3199_, 6, v___x_3187_);
lean_closure_set(v___f_3199_, 7, v_params_3159_);
lean_closure_set(v___f_3199_, 8, v___y_3182_);
lean_closure_set(v___f_3199_, 9, v___x_3193_);
lean_closure_set(v___f_3199_, 10, v___x_3190_);
lean_closure_set(v___f_3199_, 11, v___x_3198_);
lean_closure_set(v___f_3199_, 12, v___x_3179_);
v___x_3200_ = 0;
{
struct lean_results_1 _res = l_Lean_Meta_forallBoundedTelescope___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_mkCasesOnCoinductive_spec__5___redArg(v___x_3190_, v___x_3198_, v___f_3199_, v___x_3200_, v___x_3200_, v___y_3165_, v___y_3166_, v___y_3167_, v___y_3168_);
v___y_3201_ = _res.v0;
v___y_3202_ = _res.v1;
}
if (v___y_3202_ == 0)
{
size_t v___x_3203_; size_t v___x_3204_; 
lean_dec(v___y_3201_);
v___x_3203_ = ((size_t)1ULL);
v___x_3204_ = lean_usize_add(v_i_3163_, v___x_3203_);
v_i_3163_ = v___x_3204_;
v_b_3164_ = v___x_3179_;
goto _start;
}
else
{
lean_dec_ref(v_params_3159_);
lean_dec(v_levels_3158_);
lean_dec_ref(v___y_3157_);
struct lean_results_1 _res = {v___y_3201_, v___y_3202_};
return _res;
}
}
else
{
lean_object* v_a_3207_; uint8_t v_tag_3208_; 
lean_dec_ref(v___x_3190_);
lean_dec_ref(v___x_3187_);
lean_dec(v___y_3182_);
lean_dec_ref(v_params_3159_);
lean_dec(v_levels_3158_);
lean_dec_ref(v___y_3157_);
v_a_3207_ = lean_ctor_get(v___x_3191_, 0);
lean_inc(v_a_3207_);
lean_dec_ref_known(v___x_3191_, 1);
v_tag_3208_ = 1;
struct lean_results_1 _res = {v_a_3207_, v_tag_3208_};
return _res;
}
}
else
{
lean_object* v_a_3209_; uint8_t v_tag_3210_; 
lean_dec_ref(v___x_3187_);
lean_dec(v___y_3182_);
lean_dec_ref(v___f_3180_);
lean_dec_ref(v_params_3159_);
lean_dec(v_levels_3158_);
lean_dec_ref(v___y_3157_);
v_a_3209_ = lean_ctor_get(v___x_3188_, 0);
lean_inc(v_a_3209_);
lean_dec_ref_known(v___x_3188_, 1);
v_tag_3210_ = 1;
struct lean_results_1 _res = {v_a_3209_, v_tag_3210_};
return _res;
}
}
else
{
uint8_t v_tag_3211_; 
lean_dec(v___y_3182_);
lean_dec_ref(v___f_3180_);
lean_dec_ref(v_params_3159_);
lean_dec(v_levels_3158_);
lean_dec_ref(v___y_3157_);
v_tag_3211_ = 1;
struct lean_results_1 _res = {v___y_3184_, v_tag_3211_};
return _res;
}
}
else
{
uint8_t v_tag_3212_; 
lean_dec(v___x_3181_);
lean_dec_ref(v___f_3180_);
lean_dec_ref(v_params_3159_);
lean_dec(v_levels_3158_);
lean_dec_ref(v___y_3157_);
v_tag_3212_ = 1;
struct lean_results_1 _res = {v___y_3182_, v_tag_3212_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_mkCasesOnCoinductive_spec__6___boxed(lean_object* v___y_3213_, lean_object* v_levels_3214_, lean_object* v_params_3215_, lean_object* v_predicates_3216_, lean_object* v_as_3217_, lean_object* v_sz_3218_, lean_object* v_i_3219_, lean_object* v_b_3220_, lean_object* v___y_3221_, lean_object* v___y_3222_, lean_object* v___y_3223_, lean_object* v___y_3224_, lean_object* v___y_3225_){
_start:
{
size_t v_sz_boxed_3226_; size_t v_i_boxed_3227_; lean_object* v_res_3228_; 
v_sz_boxed_3226_ = lean_unbox_usize(v_sz_3218_);
lean_dec(v_sz_3218_);
v_i_boxed_3227_ = lean_unbox_usize(v_i_3219_);
lean_dec(v_i_3219_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_mkCasesOnCoinductive_spec__6(v___y_3213_, v_levels_3214_, v_params_3215_, v_predicates_3216_, v_as_3217_, v_sz_boxed_3226_, v_i_boxed_3227_, v_b_3220_, v___y_3221_, v___y_3222_, v___y_3223_, v___y_3224_);
v_res_3228_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3228_, 0, _res.v0);
}
lean_dec(v___y_3224_);
lean_dec_ref(v___y_3223_);
lean_dec(v___y_3222_);
lean_dec_ref(v___y_3221_);
lean_dec_ref(v_as_3217_);
lean_dec_ref(v_predicates_3216_);
return v_res_3228_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_mkCasesOnCoinductive_spec__0(lean_object* v_levels_3229_, size_t v_sz_3230_, size_t v_i_3231_, lean_object* v_bs_3232_){
_start:
{
uint8_t v___x_3233_; 
v___x_3233_ = lean_usize_dec_lt(v_i_3231_, v_sz_3230_);
if (v___x_3233_ == 0)
{
lean_dec(v_levels_3229_);
return v_bs_3232_;
}
else
{
lean_object* v_v_3234_; lean_object* v_toConstantVal_3235_; lean_object* v_name_3236_; lean_object* v___x_3237_; lean_object* v_bs_x27_3238_; lean_object* v___x_3239_; lean_object* v___x_3240_; size_t v___x_3241_; size_t v___x_3242_; lean_object* v___x_3243_; 
v_v_3234_ = lean_array_uget_borrowed(v_bs_3232_, v_i_3231_);
v_toConstantVal_3235_ = lean_ctor_get(v_v_3234_, 0);
v_name_3236_ = lean_ctor_get(v_toConstantVal_3235_, 0);
lean_inc(v_name_3236_);
v___x_3237_ = lean_unsigned_to_nat(0u);
v_bs_x27_3238_ = lean_array_uset(v_bs_3232_, v_i_3231_, v___x_3237_);
v___x_3239_ = l_Lean_Elab_Command_removeFunctorPostfix(v_name_3236_);
lean_inc(v_levels_3229_);
v___x_3240_ = l_Lean_mkConst(v___x_3239_, v_levels_3229_);
v___x_3241_ = ((size_t)1ULL);
v___x_3242_ = lean_usize_add(v_i_3231_, v___x_3241_);
v___x_3243_ = lean_array_uset(v_bs_x27_3238_, v_i_3231_, v___x_3240_);
v_i_3231_ = v___x_3242_;
v_bs_3232_ = v___x_3243_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_mkCasesOnCoinductive_spec__0___boxed(lean_object* v_levels_3245_, lean_object* v_sz_3246_, lean_object* v_i_3247_, lean_object* v_bs_3248_){
_start:
{
size_t v_sz_boxed_3249_; size_t v_i_boxed_3250_; lean_object* v_res_3251_; 
v_sz_boxed_3249_ = lean_unbox_usize(v_sz_3246_);
lean_dec(v_sz_3246_);
v_i_boxed_3250_ = lean_unbox_usize(v_i_3247_);
lean_dec(v_i_3247_);
v_res_3251_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_mkCasesOnCoinductive_spec__0(v_levels_3245_, v_sz_boxed_3249_, v_i_boxed_3250_, v_bs_3248_);
return v_res_3251_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Coinductive_0__Lean_Elab_Command_mkCasesOnCoinductive___lam__0(lean_object* v_infos_3252_, lean_object* v_levels_3253_, lean_object* v___y_3254_, lean_object* v_params_3255_, lean_object* v_x_3256_, lean_object* v___y_3257_, lean_object* v___y_3258_, lean_object* v___y_3259_, lean_object* v___y_3260_){
_start:
{
size_t v_sz_3262_; size_t v___x_3263_; lean_object* v_predicates_3264_; size_t v_sz_3265_; lean_object* v_predicates_3266_; lean_object* v___x_3267_; lean_object* v___y_3268_; uint8_t v___y_3269_; 
v_sz_3262_ = lean_array_size(v_infos_3252_);
v___x_3263_ = ((size_t)0ULL);
lean_inc_ref(v_infos_3252_);
lean_inc(v_levels_3253_);
v_predicates_3264_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_mkCasesOnCoinductive_spec__0(v_levels_3253_, v_sz_3262_, v___x_3263_, v_infos_3252_);
v_sz_3265_ = lean_array_size(v_predicates_3264_);
v_predicates_3266_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_generateCoinductiveConstructor_spec__2(v_params_3255_, v_sz_3265_, v___x_3263_, v_predicates_3264_);
v___x_3267_ = lean_box(0);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_mkCasesOnCoinductive_spec__6(v___y_3254_, v_levels_3253_, v_params_3255_, v_predicates_3266_, v_infos_3252_, v_sz_3262_, v___x_3263_, v___x_3267_, v___y_3257_, v___y_3258_, v___y_3259_, v___y_3260_);
v___y_3268_ = _res.v0;
v___y_3269_ = _res.v1;
}
lean_dec_ref(v_infos_3252_);
lean_dec_ref(v_predicates_3266_);
if (v___y_3269_ == 0)
{
uint8_t v_tag_3270_; 
lean_dec(v___y_3268_);
v_tag_3270_ = 0;
struct lean_results_1 _res = {v___x_3267_, v_tag_3270_};
return _res;
}
else
{
struct lean_results_1 _res = {v___y_3268_, v___y_3269_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_Coinductive_0__Lean_Elab_Command_mkCasesOnCoinductive___lam__0___boxed(lean_object* v_infos_3271_, lean_object* v_levels_3272_, lean_object* v___y_3273_, lean_object* v_params_3274_, lean_object* v_x_3275_, lean_object* v___y_3276_, lean_object* v___y_3277_, lean_object* v___y_3278_, lean_object* v___y_3279_, lean_object* v___y_3280_){
_start:
{
lean_object* v_res_3281_; 
{
struct lean_results_1 _res = l___private_Lean_Elab_Coinductive_0__Lean_Elab_Command_mkCasesOnCoinductive___lam__0(v_infos_3271_, v_levels_3272_, v___y_3273_, v_params_3274_, v_x_3275_, v___y_3276_, v___y_3277_, v___y_3278_, v___y_3279_);
v_res_3281_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3281_, 0, _res.v0);
}
lean_dec(v___y_3279_);
lean_dec_ref(v___y_3278_);
lean_dec(v___y_3277_);
lean_dec_ref(v___y_3276_);
lean_dec_ref(v_x_3275_);
return v_res_3281_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_mkCasesOnCoinductive_spec__7(lean_object* v_as_3282_, size_t v_i_3283_, size_t v_stop_3284_, lean_object* v_b_3285_){
_start:
{
uint8_t v___x_3286_; 
v___x_3286_ = lean_usize_dec_eq(v_i_3283_, v_stop_3284_);
if (v___x_3286_ == 0)
{
lean_object* v___x_3287_; lean_object* v_ctors_3288_; lean_object* v___x_3289_; lean_object* v___x_3290_; size_t v___x_3291_; size_t v___x_3292_; 
v___x_3287_ = lean_array_uget_borrowed(v_as_3282_, v_i_3283_);
v_ctors_3288_ = lean_ctor_get(v___x_3287_, 4);
lean_inc(v_ctors_3288_);
v___x_3289_ = lean_array_mk(v_ctors_3288_);
v___x_3290_ = l_Array_append___redArg(v_b_3285_, v___x_3289_);
lean_dec_ref(v___x_3289_);
v___x_3291_ = ((size_t)1ULL);
v___x_3292_ = lean_usize_add(v_i_3283_, v___x_3291_);
v_i_3283_ = v___x_3292_;
v_b_3285_ = v___x_3290_;
goto _start;
}
else
{
return v_b_3285_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_mkCasesOnCoinductive_spec__7___boxed(lean_object* v_as_3294_, lean_object* v_i_3295_, lean_object* v_stop_3296_, lean_object* v_b_3297_){
_start:
{
size_t v_i_boxed_3298_; size_t v_stop_boxed_3299_; lean_object* v_res_3300_; 
v_i_boxed_3298_ = lean_unbox_usize(v_i_3295_);
lean_dec(v_i_3295_);
v_stop_boxed_3299_ = lean_unbox_usize(v_stop_3296_);
lean_dec(v_stop_3296_);
v_res_3300_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_mkCasesOnCoinductive_spec__7(v_as_3294_, v_i_boxed_3298_, v_stop_boxed_3299_, v_b_3297_);
lean_dec_ref(v_as_3294_);
return v_res_3300_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Coinductive_0__Lean_Elab_Command_mkCasesOnCoinductive(lean_object* v_infos_3303_, lean_object* v_a_3304_, lean_object* v_a_3305_, lean_object* v_a_3306_, lean_object* v_a_3307_){
_start:
{
lean_object* v___x_3309_; lean_object* v___x_3310_; lean_object* v___x_3311_; lean_object* v_toConstantVal_3312_; lean_object* v_numParams_3313_; lean_object* v_levelParams_3314_; lean_object* v_type_3315_; lean_object* v___x_3316_; lean_object* v_levels_3317_; lean_object* v___y_3319_; lean_object* v___x_3327_; lean_object* v___x_3328_; uint8_t v___x_3329_; 
v___x_3309_ = l_Lean_instInhabitedInductiveVal_default;
v___x_3310_ = lean_unsigned_to_nat(0u);
v___x_3311_ = lean_array_get_borrowed(v___x_3309_, v_infos_3303_, v___x_3310_);
v_toConstantVal_3312_ = lean_ctor_get(v___x_3311_, 0);
v_numParams_3313_ = lean_ctor_get(v___x_3311_, 1);
lean_inc(v_numParams_3313_);
v_levelParams_3314_ = lean_ctor_get(v_toConstantVal_3312_, 1);
v_type_3315_ = lean_ctor_get(v_toConstantVal_3312_, 2);
lean_inc_ref(v_type_3315_);
v___x_3316_ = lean_box(0);
lean_inc(v_levelParams_3314_);
v_levels_3317_ = l_List_mapTR_loop___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_generateEqLemmas_spec__0(v_levelParams_3314_, v___x_3316_);
v___x_3327_ = ((lean_object*)(l___private_Lean_Elab_Coinductive_0__Lean_Elab_Command_mkCasesOnCoinductive___closed__0));
v___x_3328_ = lean_array_get_size(v_infos_3303_);
v___x_3329_ = lean_nat_dec_lt(v___x_3310_, v___x_3328_);
if (v___x_3329_ == 0)
{
v___y_3319_ = v___x_3327_;
goto v___jp_3318_;
}
else
{
size_t v___x_3330_; size_t v___x_3331_; lean_object* v___x_3332_; 
v___x_3330_ = ((size_t)0ULL);
v___x_3331_ = lean_usize_of_nat(v___x_3328_);
v___x_3332_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_mkCasesOnCoinductive_spec__7(v_infos_3303_, v___x_3330_, v___x_3331_, v___x_3327_);
v___y_3319_ = v___x_3332_;
goto v___jp_3318_;
}
v___jp_3318_:
{
lean_object* v___f_3320_; lean_object* v___x_3321_; lean_object* v___x_3322_; lean_object* v___x_3323_; uint8_t v___x_3324_; 
lean_inc_ref(v_infos_3303_);
v___f_3320_ = lean_alloc_closure((void*)(l___private_Lean_Elab_Coinductive_0__Lean_Elab_Command_mkCasesOnCoinductive___lam__0___boxed), 10, 3);
lean_closure_set(v___f_3320_, 0, v_infos_3303_);
lean_closure_set(v___f_3320_, 1, v_levels_3317_);
lean_closure_set(v___f_3320_, 2, v___y_3319_);
v___x_3321_ = lean_array_get_size(v_infos_3303_);
lean_dec_ref(v_infos_3303_);
v___x_3322_ = lean_nat_sub(v_numParams_3313_, v___x_3321_);
lean_dec(v_numParams_3313_);
v___x_3323_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3323_, 0, v___x_3322_);
v___x_3324_ = 0;
return l_Lean_Meta_forallBoundedTelescope___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_mkCasesOnCoinductive_spec__5___redArg(v_type_3315_, v___x_3323_, v___f_3320_, v___x_3324_, v___x_3324_, v_a_3304_, v_a_3305_, v_a_3306_, v_a_3307_);
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_Coinductive_0__Lean_Elab_Command_mkCasesOnCoinductive___boxed(lean_object* v_infos_3333_, lean_object* v_a_3334_, lean_object* v_a_3335_, lean_object* v_a_3336_, lean_object* v_a_3337_, lean_object* v_a_3338_){
_start:
{
lean_object* v_res_3339_; 
{
struct lean_results_1 _res = l___private_Lean_Elab_Coinductive_0__Lean_Elab_Command_mkCasesOnCoinductive(v_infos_3333_, v_a_3334_, v_a_3335_, v_a_3336_, v_a_3337_);
v_res_3339_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3339_, 0, _res.v0);
}
lean_dec(v_a_3337_);
lean_dec_ref(v_a_3336_);
lean_dec(v_a_3335_);
lean_dec_ref(v_a_3334_);
return v_res_3339_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_mkCasesOnCoinductive_spec__2_spec__2(lean_object* v_00_u03b1_3340_, lean_object* v_constName_3341_, lean_object* v___y_3342_, lean_object* v___y_3343_, lean_object* v___y_3344_, lean_object* v___y_3345_){
_start:
{
return l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_mkCasesOnCoinductive_spec__2_spec__2___redArg(v_constName_3341_, v___y_3342_, v___y_3343_, v___y_3344_, v___y_3345_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_mkCasesOnCoinductive_spec__2_spec__2___boxed(lean_object* v_00_u03b1_3349_, lean_object* v_constName_3350_, lean_object* v___y_3351_, lean_object* v___y_3352_, lean_object* v___y_3353_, lean_object* v___y_3354_, lean_object* v___y_3355_){
_start:
{
lean_object* v_res_3356_; 
{
struct lean_results_1 _res = l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_mkCasesOnCoinductive_spec__2_spec__2(v_00_u03b1_3349_, v_constName_3350_, v___y_3351_, v___y_3352_, v___y_3353_, v___y_3354_);
v_res_3356_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3356_, 0, _res.v0);
}
lean_dec(v___y_3354_);
lean_dec_ref(v___y_3353_);
lean_dec(v___y_3352_);
lean_dec_ref(v___y_3351_);
return v_res_3356_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_mkCasesOnCoinductive_spec__2_spec__2_spec__5(lean_object* v_00_u03b1_3357_, lean_object* v_ref_3358_, lean_object* v_constName_3359_, lean_object* v___y_3360_, lean_object* v___y_3361_, lean_object* v___y_3362_, lean_object* v___y_3363_){
_start:
{
return l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_mkCasesOnCoinductive_spec__2_spec__2_spec__5___redArg(v_ref_3358_, v_constName_3359_, v___y_3360_, v___y_3361_, v___y_3362_, v___y_3363_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_mkCasesOnCoinductive_spec__2_spec__2_spec__5___boxed(lean_object* v_00_u03b1_3367_, lean_object* v_ref_3368_, lean_object* v_constName_3369_, lean_object* v___y_3370_, lean_object* v___y_3371_, lean_object* v___y_3372_, lean_object* v___y_3373_, lean_object* v___y_3374_){
_start:
{
lean_object* v_res_3375_; 
{
struct lean_results_1 _res = l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_mkCasesOnCoinductive_spec__2_spec__2_spec__5(v_00_u03b1_3367_, v_ref_3368_, v_constName_3369_, v___y_3370_, v___y_3371_, v___y_3372_, v___y_3373_);
v_res_3375_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3375_, 0, _res.v0);
}
lean_dec(v___y_3373_);
lean_dec_ref(v___y_3372_);
lean_dec(v___y_3371_);
lean_dec_ref(v___y_3370_);
lean_dec(v_ref_3368_);
return v_res_3375_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_mkCasesOnCoinductive_spec__2_spec__2_spec__5_spec__9(lean_object* v_00_u03b1_3376_, lean_object* v_ref_3377_, lean_object* v_msg_3378_, lean_object* v_declHint_3379_, lean_object* v___y_3380_, lean_object* v___y_3381_, lean_object* v___y_3382_, lean_object* v___y_3383_){
_start:
{
return l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_mkCasesOnCoinductive_spec__2_spec__2_spec__5_spec__9___redArg(v_ref_3377_, v_msg_3378_, v_declHint_3379_, v___y_3380_, v___y_3381_, v___y_3382_, v___y_3383_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_mkCasesOnCoinductive_spec__2_spec__2_spec__5_spec__9___boxed(lean_object* v_00_u03b1_3387_, lean_object* v_ref_3388_, lean_object* v_msg_3389_, lean_object* v_declHint_3390_, lean_object* v___y_3391_, lean_object* v___y_3392_, lean_object* v___y_3393_, lean_object* v___y_3394_, lean_object* v___y_3395_){
_start:
{
lean_object* v_res_3396_; 
{
struct lean_results_1 _res = l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_mkCasesOnCoinductive_spec__2_spec__2_spec__5_spec__9(v_00_u03b1_3387_, v_ref_3388_, v_msg_3389_, v_declHint_3390_, v___y_3391_, v___y_3392_, v___y_3393_, v___y_3394_);
v_res_3396_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3396_, 0, _res.v0);
}
lean_dec(v___y_3394_);
lean_dec_ref(v___y_3393_);
lean_dec(v___y_3392_);
lean_dec_ref(v___y_3391_);
lean_dec(v_ref_3388_);
return v_res_3396_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_mkCasesOnCoinductive_spec__2_spec__2_spec__5_spec__9_spec__11_spec__12(lean_object* v_msg_3397_, lean_object* v_declHint_3398_, lean_object* v___y_3399_, lean_object* v___y_3400_, lean_object* v___y_3401_, lean_object* v___y_3402_){
_start:
{
return l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_mkCasesOnCoinductive_spec__2_spec__2_spec__5_spec__9_spec__11_spec__12___redArg(v_msg_3397_, v_declHint_3398_, v___y_3402_);
}
}
LEAN_EXPORT lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_mkCasesOnCoinductive_spec__2_spec__2_spec__5_spec__9_spec__11_spec__12___boxed(lean_object* v_msg_3406_, lean_object* v_declHint_3407_, lean_object* v___y_3408_, lean_object* v___y_3409_, lean_object* v___y_3410_, lean_object* v___y_3411_, lean_object* v___y_3412_){
_start:
{
lean_object* v_res_3413_; 
{
struct lean_results_1 _res = l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_mkCasesOnCoinductive_spec__2_spec__2_spec__5_spec__9_spec__11_spec__12(v_msg_3406_, v_declHint_3407_, v___y_3408_, v___y_3409_, v___y_3410_, v___y_3411_);
v_res_3413_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3413_, 0, _res.v0);
}
lean_dec(v___y_3411_);
lean_dec_ref(v___y_3410_);
lean_dec(v___y_3409_);
lean_dec_ref(v___y_3408_);
return v_res_3413_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_mkCasesOnCoinductive_spec__2_spec__2_spec__5_spec__9_spec__12(lean_object* v_00_u03b1_3414_, lean_object* v_ref_3415_, lean_object* v_msg_3416_, lean_object* v___y_3417_, lean_object* v___y_3418_, lean_object* v___y_3419_, lean_object* v___y_3420_){
_start:
{
return l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_mkCasesOnCoinductive_spec__2_spec__2_spec__5_spec__9_spec__12___redArg(v_ref_3415_, v_msg_3416_, v___y_3417_, v___y_3418_, v___y_3419_, v___y_3420_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_mkCasesOnCoinductive_spec__2_spec__2_spec__5_spec__9_spec__12___boxed(lean_object* v_00_u03b1_3424_, lean_object* v_ref_3425_, lean_object* v_msg_3426_, lean_object* v___y_3427_, lean_object* v___y_3428_, lean_object* v___y_3429_, lean_object* v___y_3430_, lean_object* v___y_3431_){
_start:
{
lean_object* v_res_3432_; 
{
struct lean_results_1 _res = l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_mkCasesOnCoinductive_spec__2_spec__2_spec__5_spec__9_spec__12(v_00_u03b1_3424_, v_ref_3425_, v_msg_3426_, v___y_3427_, v___y_3428_, v___y_3429_, v___y_3430_);
v_res_3432_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3432_, 0, _res.v0);
}
lean_dec(v___y_3430_);
lean_dec_ref(v___y_3429_);
lean_dec(v___y_3428_);
lean_dec_ref(v___y_3427_);
lean_dec(v_ref_3425_);
return v_res_3432_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Command_elabCoinductive_spec__4___redArg(lean_object* v___x_3436_, lean_object* v___x_3437_, lean_object* v_params_3438_, size_t v_sz_3439_, size_t v_i_3440_, lean_object* v_bs_3441_, lean_object* v___y_3442_, lean_object* v___y_3443_, lean_object* v___y_3444_, lean_object* v___y_3445_){
_start:
{
uint8_t v___x_3447_; 
v___x_3447_ = lean_usize_dec_lt(v_i_3440_, v_sz_3439_);
if (v___x_3447_ == 0)
{
uint8_t v_tag_3448_; 
lean_dec_ref(v_params_3438_);
lean_dec_ref(v___x_3437_);
lean_dec(v___x_3436_);
v_tag_3448_ = 0;
struct lean_results_1 _res = {v_bs_3441_, v_tag_3448_};
return _res;
}
else
{
lean_object* v_v_3449_; lean_object* v_toConstantVal_3450_; lean_object* v_name_3451_; lean_object* v___x_3452_; lean_object* v_bs_x27_3453_; lean_object* v___x_3454_; lean_object* v___x_3455_; lean_object* v___x_3456_; lean_object* v___y_3457_; uint8_t v___y_3458_; 
v_v_3449_ = lean_array_uget_borrowed(v_bs_3441_, v_i_3440_);
v_toConstantVal_3450_ = lean_ctor_get(v_v_3449_, 0);
v_name_3451_ = lean_ctor_get(v_toConstantVal_3450_, 0);
lean_inc(v_name_3451_);
v___x_3452_ = lean_unsigned_to_nat(0u);
v_bs_x27_3453_ = lean_array_uset(v_bs_3441_, v_i_3440_, v___x_3452_);
v___x_3454_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Command_elabCoinductive_spec__4___redArg___closed__1));
v___x_3455_ = l_Lean_Name_append(v_name_3451_, v___x_3454_);
lean_inc(v___x_3436_);
v___x_3456_ = l_Lean_mkConst(v___x_3455_, v___x_3436_);
{
struct lean_results_1 _res = l_Lean_Meta_unfoldDefinition(v___x_3456_, v___y_3442_, v___y_3443_, v___y_3444_, v___y_3445_);
v___y_3457_ = _res.v0;
v___y_3458_ = _res.v1;
}
if (v___y_3458_ == 0)
{
size_t v_sz_3459_; size_t v___x_3460_; lean_object* v___x_3461_; lean_object* v___x_3462_; lean_object* v___x_3463_; uint8_t v___x_3464_; uint8_t v___x_3465_; lean_object* v___y_3466_; uint8_t v___y_3467_; 
v_sz_3459_ = lean_array_size(v___x_3437_);
v___x_3460_ = ((size_t)0ULL);
lean_inc_ref(v___x_3437_);
v___x_3461_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_generateCoinductiveConstructor_spec__2(v_params_3438_, v_sz_3459_, v___x_3460_, v___x_3437_);
lean_inc_ref(v_params_3438_);
v___x_3462_ = l_Array_append___redArg(v_params_3438_, v___x_3461_);
lean_dec_ref(v___x_3461_);
v___x_3463_ = l_Lean_mkAppN(v___y_3457_, v___x_3462_);
lean_dec_ref(v___x_3462_);
v___x_3464_ = 0;
v___x_3465_ = 1;
{
struct lean_results_1 _res = l_Lean_Meta_mkLambdaFVars(v_params_3438_, v___x_3463_, v___x_3464_, v___x_3447_, v___x_3464_, v___x_3447_, v___x_3465_, v___y_3442_, v___y_3443_, v___y_3444_, v___y_3445_);
v___y_3466_ = _res.v0;
v___y_3467_ = _res.v1;
}
if (v___y_3467_ == 0)
{
size_t v___x_3468_; size_t v___x_3469_; lean_object* v___x_3470_; 
v___x_3468_ = ((size_t)1ULL);
v___x_3469_ = lean_usize_add(v_i_3440_, v___x_3468_);
v___x_3470_ = lean_array_uset(v_bs_x27_3453_, v_i_3440_, v___y_3466_);
v_i_3440_ = v___x_3469_;
v_bs_3441_ = v___x_3470_;
goto _start;
}
else
{
uint8_t v_tag_3473_; 
lean_dec_ref(v_bs_x27_3453_);
lean_dec_ref(v_params_3438_);
lean_dec_ref(v___x_3437_);
lean_dec(v___x_3436_);
v_tag_3473_ = 1;
struct lean_results_1 _res = {v___y_3466_, v_tag_3473_};
return _res;
}
}
else
{
uint8_t v_tag_3474_; 
lean_dec_ref(v_bs_x27_3453_);
lean_dec_ref(v_params_3438_);
lean_dec_ref(v___x_3437_);
lean_dec(v___x_3436_);
v_tag_3474_ = 1;
struct lean_results_1 _res = {v___y_3457_, v_tag_3474_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Command_elabCoinductive_spec__4___redArg___boxed(lean_object* v___x_3475_, lean_object* v___x_3476_, lean_object* v_params_3477_, lean_object* v_sz_3478_, lean_object* v_i_3479_, lean_object* v_bs_3480_, lean_object* v___y_3481_, lean_object* v___y_3482_, lean_object* v___y_3483_, lean_object* v___y_3484_, lean_object* v___y_3485_){
_start:
{
size_t v_sz_boxed_3486_; size_t v_i_boxed_3487_; lean_object* v_res_3488_; 
v_sz_boxed_3486_ = lean_unbox_usize(v_sz_3478_);
lean_dec(v_sz_3478_);
v_i_boxed_3487_ = lean_unbox_usize(v_i_3479_);
lean_dec(v_i_3479_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Command_elabCoinductive_spec__4___redArg(v___x_3475_, v___x_3476_, v_params_3477_, v_sz_boxed_3486_, v_i_boxed_3487_, v_bs_3480_, v___y_3481_, v___y_3482_, v___y_3483_, v___y_3484_);
v_res_3488_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3488_, 0, _res.v0);
}
lean_dec(v___y_3484_);
lean_dec_ref(v___y_3483_);
lean_dec(v___y_3482_);
lean_dec_ref(v___y_3481_);
return v_res_3488_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Command_elabCoinductive___lam__0(lean_object* v___x_3489_, lean_object* v___x_3490_, size_t v_sz_3491_, size_t v___x_3492_, lean_object* v_a_3493_, lean_object* v_params_3494_, lean_object* v_x_3495_, lean_object* v___y_3496_, lean_object* v___y_3497_, lean_object* v___y_3498_, lean_object* v___y_3499_, lean_object* v___y_3500_, lean_object* v___y_3501_){
_start:
{
return l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Command_elabCoinductive_spec__4___redArg(v___x_3489_, v___x_3490_, v_params_3494_, v_sz_3491_, v___x_3492_, v_a_3493_, v___y_3498_, v___y_3499_, v___y_3500_, v___y_3501_);
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Command_elabCoinductive___lam__0___boxed(lean_object* v___x_3505_, lean_object* v___x_3506_, lean_object* v_sz_3507_, lean_object* v___x_3508_, lean_object* v_a_3509_, lean_object* v_params_3510_, lean_object* v_x_3511_, lean_object* v___y_3512_, lean_object* v___y_3513_, lean_object* v___y_3514_, lean_object* v___y_3515_, lean_object* v___y_3516_, lean_object* v___y_3517_, lean_object* v___y_3518_){
_start:
{
size_t v_sz_boxed_3519_; size_t v___x_4967__boxed_3520_; lean_object* v_res_3521_; 
v_sz_boxed_3519_ = lean_unbox_usize(v_sz_3507_);
lean_dec(v_sz_3507_);
v___x_4967__boxed_3520_ = lean_unbox_usize(v___x_3508_);
lean_dec(v___x_3508_);
{
struct lean_results_1 _res = l_Lean_Elab_Command_elabCoinductive___lam__0(v___x_3505_, v___x_3506_, v_sz_boxed_3519_, v___x_4967__boxed_3520_, v_a_3509_, v_params_3510_, v_x_3511_, v___y_3512_, v___y_3513_, v___y_3514_, v___y_3515_, v___y_3516_, v___y_3517_);
v_res_3521_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3521_, 0, _res.v0);
}
lean_dec(v___y_3517_);
lean_dec_ref(v___y_3516_);
lean_dec(v___y_3515_);
lean_dec_ref(v___y_3514_);
lean_dec(v___y_3513_);
lean_dec_ref(v___y_3512_);
lean_dec_ref(v_x_3511_);
return v_res_3521_;
}
}
LEAN_EXPORT uint8_t l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_Elab_Command_elabCoinductive_spec__5___redArg___lam__0(lean_object* v___x_3522_, uint8_t v___x_3523_, lean_object* v_attr_3524_){
_start:
{
lean_object* v_name_3525_; lean_object* v___y_3526_; uint8_t v___y_3527_; 
v_name_3525_ = lean_ctor_get(v_attr_3524_, 0);
lean_inc(v_name_3525_);
lean_dec_ref(v_attr_3524_);
{
struct lean_results_1 _res = l_Lean_getAttributeImpl(v___x_3522_, v_name_3525_);
v___y_3526_ = _res.v0;
v___y_3527_ = _res.v1;
}
if (v___y_3527_ == 0)
{
lean_dec(v___y_3526_);
return v___x_3523_;
}
else
{
lean_object* v_toAttributeImplCore_3528_; uint8_t v_applicationTime_3529_; uint8_t v___x_3530_; uint8_t v___x_3531_; 
v_toAttributeImplCore_3528_ = lean_ctor_get(v___y_3526_, 0);
lean_inc_ref(v_toAttributeImplCore_3528_);
lean_dec(v___y_3526_);
v_applicationTime_3529_ = lean_ctor_get_uint8(v_toAttributeImplCore_3528_, sizeof(void*)*3);
lean_dec_ref(v_toAttributeImplCore_3528_);
v___x_3530_ = 1;
v___x_3531_ = l_Lean_instBEqAttributeApplicationTime_beq(v_applicationTime_3529_, v___x_3530_);
if (v___x_3531_ == 0)
{
return v___x_3523_;
}
else
{
uint8_t v___x_3532_; 
v___x_3532_ = 0;
return v___x_3532_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_Elab_Command_elabCoinductive_spec__5___redArg___lam__0___boxed(lean_object* v___x_3533_, lean_object* v___x_3534_, lean_object* v_attr_3535_){
_start:
{
uint8_t v___x_5008__boxed_3536_; uint8_t v_res_3537_; lean_object* v_r_3538_; 
v___x_5008__boxed_3536_ = lean_unbox(v___x_3534_);
v_res_3537_ = l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_Elab_Command_elabCoinductive_spec__5___redArg___lam__0(v___x_3533_, v___x_5008__boxed_3536_, v_attr_3535_);
lean_dec_ref(v___x_3533_);
v_r_3538_ = lean_box(v_res_3537_);
return v_r_3538_;
}
}
static lean_object* _init_l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_Elab_Command_elabCoinductive_spec__5___redArg___closed__0(void){
_start:
{
lean_object* v___x_3539_; lean_object* v___x_3540_; lean_object* v___x_3541_; 
v___x_3539_ = l_Lean_instInhabitedExpr;
v___x_3540_ = lean_box(0);
v___x_3541_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3541_, 0, v___x_3540_);
lean_ctor_set(v___x_3541_, 1, v___x_3539_);
return v___x_3541_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_Elab_Command_elabCoinductive_spec__5___redArg(lean_object* v_coinductiveElabData_3542_, lean_object* v___x_3543_, lean_object* v_a_3544_, lean_object* v___x_3545_, size_t v_sz_3546_, size_t v_i_3547_, lean_object* v_bs_3548_){
_start:
{
uint8_t v___x_3549_; 
v___x_3549_ = lean_usize_dec_lt(v_i_3547_, v_sz_3546_);
if (v___x_3549_ == 0)
{
lean_dec(v___x_3545_);
lean_dec_ref(v___x_3543_);
return v_bs_3548_;
}
else
{
lean_object* v___x_3550_; lean_object* v_v_3551_; lean_object* v___x_3552_; lean_object* v_bs_x27_3553_; lean_object* v___x_3554_; lean_object* v___x_3555_; lean_object* v_modifiers_3556_; lean_object* v_ref_3557_; uint8_t v_isGreatest_3558_; lean_object* v_monotonicity_x3f_3559_; lean_object* v___x_3561_; uint8_t v_isShared_3562_; uint8_t v_isSharedCheck_3601_; 
v___x_3550_ = l_Lean_Elab_Command_instInhabitedCoinductiveElabData_default;
v_v_3551_ = lean_array_uget(v_bs_3548_, v_i_3547_);
v___x_3552_ = lean_unsigned_to_nat(0u);
v_bs_x27_3553_ = lean_array_uset(v_bs_3548_, v_i_3547_, v___x_3552_);
v___x_3554_ = lean_usize_to_nat(v_i_3547_);
v___x_3555_ = lean_array_get(v___x_3550_, v_coinductiveElabData_3542_, v___x_3554_);
v_modifiers_3556_ = lean_ctor_get(v___x_3555_, 3);
v_ref_3557_ = lean_ctor_get(v___x_3555_, 2);
v_isGreatest_3558_ = lean_ctor_get_uint8(v___x_3555_, sizeof(void*)*6);
v_monotonicity_x3f_3559_ = lean_ctor_get(v___x_3555_, 5);
v_isSharedCheck_3601_ = !lean_is_exclusive(v___x_3555_);
if (v_isSharedCheck_3601_ == 0)
{
lean_object* v_unused_3602_; lean_object* v_unused_3603_; lean_object* v_unused_3604_; 
v_unused_3602_ = lean_ctor_get(v___x_3555_, 4);
lean_dec(v_unused_3602_);
v_unused_3603_ = lean_ctor_get(v___x_3555_, 1);
lean_dec(v_unused_3603_);
v_unused_3604_ = lean_ctor_get(v___x_3555_, 0);
lean_dec(v_unused_3604_);
v___x_3561_ = v___x_3555_;
v_isShared_3562_ = v_isSharedCheck_3601_;
goto v_resetjp_3560_;
}
else
{
lean_inc(v_monotonicity_x3f_3559_);
lean_inc(v_modifiers_3556_);
lean_inc(v_ref_3557_);
lean_dec(v___x_3555_);
v___x_3561_ = lean_box(0);
v_isShared_3562_ = v_isSharedCheck_3601_;
goto v_resetjp_3560_;
}
v_resetjp_3560_:
{
lean_object* v_stx_3563_; uint8_t v_visibility_3564_; uint8_t v_isProtected_3565_; uint8_t v_computeKind_3566_; uint8_t v_recKind_3567_; uint8_t v_isUnsafe_3568_; lean_object* v_attrs_3569_; lean_object* v___x_3571_; uint8_t v_isShared_3572_; uint8_t v_isSharedCheck_3599_; 
v_stx_3563_ = lean_ctor_get(v_modifiers_3556_, 0);
v_visibility_3564_ = lean_ctor_get_uint8(v_modifiers_3556_, sizeof(void*)*3);
v_isProtected_3565_ = lean_ctor_get_uint8(v_modifiers_3556_, sizeof(void*)*3 + 1);
v_computeKind_3566_ = lean_ctor_get_uint8(v_modifiers_3556_, sizeof(void*)*3 + 2);
v_recKind_3567_ = lean_ctor_get_uint8(v_modifiers_3556_, sizeof(void*)*3 + 3);
v_isUnsafe_3568_ = lean_ctor_get_uint8(v_modifiers_3556_, sizeof(void*)*3 + 4);
v_attrs_3569_ = lean_ctor_get(v_modifiers_3556_, 2);
v_isSharedCheck_3599_ = !lean_is_exclusive(v_modifiers_3556_);
if (v_isSharedCheck_3599_ == 0)
{
lean_object* v_unused_3600_; 
v_unused_3600_ = lean_ctor_get(v_modifiers_3556_, 1);
lean_dec(v_unused_3600_);
v___x_3571_ = v_modifiers_3556_;
v_isShared_3572_ = v_isSharedCheck_3599_;
goto v_resetjp_3570_;
}
else
{
lean_inc(v_attrs_3569_);
lean_inc(v_stx_3563_);
lean_dec(v_modifiers_3556_);
v___x_3571_ = lean_box(0);
v_isShared_3572_ = v_isSharedCheck_3599_;
goto v_resetjp_3570_;
}
v_resetjp_3570_:
{
lean_object* v___x_3573_; lean_object* v___x_3574_; lean_object* v_fst_3575_; lean_object* v_snd_3576_; lean_object* v___x_3577_; lean_object* v___f_3578_; lean_object* v___x_3579_; lean_object* v___x_3581_; 
v___x_3573_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_Elab_Command_elabCoinductive_spec__5___redArg___closed__0, &l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_Elab_Command_elabCoinductive_spec__5___redArg___closed__0_once, _init_l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_Elab_Command_elabCoinductive_spec__5___redArg___closed__0);
v___x_3574_ = lean_array_get_borrowed(v___x_3573_, v_a_3544_, v___x_3554_);
lean_dec(v___x_3554_);
v_fst_3575_ = lean_ctor_get(v___x_3574_, 0);
v_snd_3576_ = lean_ctor_get(v___x_3574_, 1);
v___x_3577_ = lean_box(v___x_3549_);
lean_inc_ref(v___x_3543_);
v___f_3578_ = lean_alloc_closure((void*)(l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_Elab_Command_elabCoinductive_spec__5___redArg___lam__0___boxed), 3, 2);
lean_closure_set(v___f_3578_, 0, v___x_3543_);
lean_closure_set(v___f_3578_, 1, v___x_3577_);
v___x_3579_ = lean_box(0);
if (v_isShared_3572_ == 0)
{
lean_ctor_set(v___x_3571_, 1, v___x_3579_);
v___x_3581_ = v___x_3571_;
goto v_reusejp_3580_;
}
else
{
lean_object* v_reuseFailAlloc_3598_; 
v_reuseFailAlloc_3598_ = lean_alloc_ctor(0, 3, 5);
lean_ctor_set(v_reuseFailAlloc_3598_, 0, v_stx_3563_);
lean_ctor_set(v_reuseFailAlloc_3598_, 1, v___x_3579_);
lean_ctor_set(v_reuseFailAlloc_3598_, 2, v_attrs_3569_);
lean_ctor_set_uint8(v_reuseFailAlloc_3598_, sizeof(void*)*3, v_visibility_3564_);
lean_ctor_set_uint8(v_reuseFailAlloc_3598_, sizeof(void*)*3 + 1, v_isProtected_3565_);
lean_ctor_set_uint8(v_reuseFailAlloc_3598_, sizeof(void*)*3 + 2, v_computeKind_3566_);
lean_ctor_set_uint8(v_reuseFailAlloc_3598_, sizeof(void*)*3 + 3, v_recKind_3567_);
lean_ctor_set_uint8(v_reuseFailAlloc_3598_, sizeof(void*)*3 + 4, v_isUnsafe_3568_);
v___x_3581_ = v_reuseFailAlloc_3598_;
goto v_reusejp_3580_;
}
v_reusejp_3580_:
{
lean_object* v___x_3582_; uint8_t v___x_3583_; uint8_t v___y_3585_; 
v___x_3582_ = l_Lean_Elab_Modifiers_filterAttrs(v___x_3581_, v___f_3578_);
v___x_3583_ = 0;
if (v_isGreatest_3558_ == 0)
{
uint8_t v___x_3596_; 
v___x_3596_ = 2;
v___y_3585_ = v___x_3596_;
goto v___jp_3584_;
}
else
{
uint8_t v___x_3597_; 
v___x_3597_ = 1;
v___y_3585_ = v___x_3597_;
goto v___jp_3584_;
}
v___jp_3584_:
{
lean_object* v___x_3586_; lean_object* v___x_3587_; lean_object* v___x_3589_; 
lean_inc_n(v_ref_3557_, 2);
v___x_3586_ = lean_alloc_ctor(0, 2, 1);
lean_ctor_set(v___x_3586_, 0, v_ref_3557_);
lean_ctor_set(v___x_3586_, 1, v_monotonicity_x3f_3559_);
lean_ctor_set_uint8(v___x_3586_, sizeof(void*)*2, v___y_3585_);
v___x_3587_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3587_, 0, v___x_3586_);
if (v_isShared_3562_ == 0)
{
lean_ctor_set(v___x_3561_, 5, v___x_3552_);
lean_ctor_set(v___x_3561_, 4, v___x_3579_);
lean_ctor_set(v___x_3561_, 3, v___x_3587_);
lean_ctor_set(v___x_3561_, 2, v___x_3579_);
lean_ctor_set(v___x_3561_, 1, v___x_3579_);
lean_ctor_set(v___x_3561_, 0, v_ref_3557_);
v___x_3589_ = v___x_3561_;
goto v_reusejp_3588_;
}
else
{
lean_object* v_reuseFailAlloc_3595_; 
v_reuseFailAlloc_3595_ = lean_alloc_ctor(0, 6, 1);
lean_ctor_set(v_reuseFailAlloc_3595_, 0, v_ref_3557_);
lean_ctor_set(v_reuseFailAlloc_3595_, 1, v___x_3579_);
lean_ctor_set(v_reuseFailAlloc_3595_, 2, v___x_3579_);
lean_ctor_set(v_reuseFailAlloc_3595_, 3, v___x_3587_);
lean_ctor_set(v_reuseFailAlloc_3595_, 4, v___x_3579_);
lean_ctor_set(v_reuseFailAlloc_3595_, 5, v___x_3552_);
v___x_3589_ = v_reuseFailAlloc_3595_;
goto v_reusejp_3588_;
}
v_reusejp_3588_:
{
lean_object* v___x_3590_; size_t v___x_3591_; size_t v___x_3592_; lean_object* v___x_3593_; 
lean_ctor_set_uint8(v___x_3589_, sizeof(void*)*6, v___x_3549_);
lean_inc(v_snd_3576_);
lean_inc(v_fst_3575_);
lean_inc(v___x_3545_);
lean_inc(v_ref_3557_);
v___x_3590_ = lean_alloc_ctor(0, 9, 1);
lean_ctor_set(v___x_3590_, 0, v_ref_3557_);
lean_ctor_set(v___x_3590_, 1, v___x_3545_);
lean_ctor_set(v___x_3590_, 2, v___x_3582_);
lean_ctor_set(v___x_3590_, 3, v_fst_3575_);
lean_ctor_set(v___x_3590_, 4, v_ref_3557_);
lean_ctor_set(v___x_3590_, 5, v___x_3552_);
lean_ctor_set(v___x_3590_, 6, v_snd_3576_);
lean_ctor_set(v___x_3590_, 7, v_v_3551_);
lean_ctor_set(v___x_3590_, 8, v___x_3589_);
lean_ctor_set_uint8(v___x_3590_, sizeof(void*)*9, v___x_3583_);
v___x_3591_ = ((size_t)1ULL);
v___x_3592_ = lean_usize_add(v_i_3547_, v___x_3591_);
v___x_3593_ = lean_array_uset(v_bs_x27_3553_, v_i_3547_, v___x_3590_);
v_i_3547_ = v___x_3592_;
v_bs_3548_ = v___x_3593_;
goto _start;
}
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_Elab_Command_elabCoinductive_spec__5___redArg___boxed(lean_object* v_coinductiveElabData_3605_, lean_object* v___x_3606_, lean_object* v_a_3607_, lean_object* v___x_3608_, lean_object* v_sz_3609_, lean_object* v_i_3610_, lean_object* v_bs_3611_){
_start:
{
size_t v_sz_boxed_3612_; size_t v_i_boxed_3613_; lean_object* v_res_3614_; 
v_sz_boxed_3612_ = lean_unbox_usize(v_sz_3609_);
lean_dec(v_sz_3609_);
v_i_boxed_3613_ = lean_unbox_usize(v_i_3610_);
lean_dec(v_i_3610_);
v_res_3614_ = l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_Elab_Command_elabCoinductive_spec__5___redArg(v_coinductiveElabData_3605_, v___x_3606_, v_a_3607_, v___x_3608_, v_sz_boxed_3612_, v_i_boxed_3613_, v_bs_3611_);
lean_dec_ref(v_a_3607_);
lean_dec_ref(v_coinductiveElabData_3605_);
return v_res_3614_;
}
}
static lean_object* _init_l_Lean_getConstInfoInduct___at___00Lean_Elab_Command_elabCoinductive_spec__0___closed__1(void){
_start:
{
lean_object* v___x_3616_; lean_object* v___x_3617_; 
v___x_3616_ = ((lean_object*)(l_Lean_getConstInfoInduct___at___00Lean_Elab_Command_elabCoinductive_spec__0___closed__0));
v___x_3617_ = l_Lean_stringToMessageData(v___x_3616_);
return v___x_3617_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_getConstInfoInduct___at___00Lean_Elab_Command_elabCoinductive_spec__0(lean_object* v_constName_3618_, lean_object* v___y_3619_, lean_object* v___y_3620_, lean_object* v___y_3621_, lean_object* v___y_3622_, lean_object* v___y_3623_, lean_object* v___y_3624_){
_start:
{
lean_object* v___x_3626_; lean_object* v_env_3627_; lean_object* v___x_3628_; 
v___x_3626_ = lean_st_ref_get(v___y_3624_);
v_env_3627_ = lean_ctor_get(v___x_3626_, 0);
lean_inc_ref(v_env_3627_);
lean_dec(v___x_3626_);
v___x_3628_ = l_Lean_isInductiveCore_x3f(v_env_3627_, v_constName_3618_);
lean_dec_ref(v_env_3627_);
if (!lean_is_scalar(v___x_3628_))
{
lean_object* v_val_3637_; uint8_t v_tag_3638_; 
lean_dec(v_constName_3618_);
v_val_3637_ = lean_ctor_get(v___x_3628_, 0);
lean_inc(v_val_3637_);
lean_dec_ref_known(v___x_3628_, 1);
v_tag_3638_ = 0;
struct lean_results_1 _res = {v_val_3637_, v_tag_3638_};
return _res;
}
else
{
lean_object* v___x_3629_; uint8_t v___x_3630_; lean_object* v___x_3631_; lean_object* v___x_3632_; lean_object* v___x_3633_; lean_object* v___x_3634_; 
v___x_3629_ = lean_obj_once(&l_Lean_getConstInfoCtor___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_generateCoinductiveConstructors_spec__0___closed__1, &l_Lean_getConstInfoCtor___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_generateCoinductiveConstructors_spec__0___closed__1_once, _init_l_Lean_getConstInfoCtor___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_generateCoinductiveConstructors_spec__0___closed__1);
v___x_3630_ = 0;
v___x_3631_ = l_Lean_MessageData_ofConstName(v_constName_3618_, v___x_3630_);
v___x_3632_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3632_, 0, v___x_3629_);
lean_ctor_set(v___x_3632_, 1, v___x_3631_);
v___x_3633_ = lean_obj_once(&l_Lean_getConstInfoInduct___at___00Lean_Elab_Command_elabCoinductive_spec__0___closed__1, &l_Lean_getConstInfoInduct___at___00Lean_Elab_Command_elabCoinductive_spec__0___closed__1_once, _init_l_Lean_getConstInfoInduct___at___00Lean_Elab_Command_elabCoinductive_spec__0___closed__1);
v___x_3634_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3634_, 0, v___x_3632_);
lean_ctor_set(v___x_3634_, 1, v___x_3633_);
return l_Lean_throwError___at___00Lean_getConstInfoCtor___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_generateCoinductiveConstructors_spec__0_spec__0___redArg(v___x_3634_, v___y_3619_, v___y_3620_, v___y_3621_, v___y_3622_, v___y_3623_, v___y_3624_);
}
}
}
LEAN_EXPORT lean_object* l_Lean_getConstInfoInduct___at___00Lean_Elab_Command_elabCoinductive_spec__0___boxed(lean_object* v_constName_3639_, lean_object* v___y_3640_, lean_object* v___y_3641_, lean_object* v___y_3642_, lean_object* v___y_3643_, lean_object* v___y_3644_, lean_object* v___y_3645_, lean_object* v___y_3646_){
_start:
{
lean_object* v_res_3647_; 
{
struct lean_results_1 _res = l_Lean_getConstInfoInduct___at___00Lean_Elab_Command_elabCoinductive_spec__0(v_constName_3639_, v___y_3640_, v___y_3641_, v___y_3642_, v___y_3643_, v___y_3644_, v___y_3645_);
v_res_3647_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3647_, 0, _res.v0);
}
lean_dec(v___y_3645_);
lean_dec_ref(v___y_3644_);
lean_dec(v___y_3643_);
lean_dec_ref(v___y_3642_);
lean_dec(v___y_3641_);
lean_dec_ref(v___y_3640_);
return v_res_3647_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Command_elabCoinductive_spec__1(size_t v_sz_3648_, size_t v_i_3649_, lean_object* v_bs_3650_, lean_object* v___y_3651_, lean_object* v___y_3652_, lean_object* v___y_3653_, lean_object* v___y_3654_, lean_object* v___y_3655_, lean_object* v___y_3656_){
_start:
{
uint8_t v___x_3658_; 
v___x_3658_ = lean_usize_dec_lt(v_i_3649_, v_sz_3648_);
if (v___x_3658_ == 0)
{
uint8_t v_tag_3659_; 
v_tag_3659_ = 0;
struct lean_results_1 _res = {v_bs_3650_, v_tag_3659_};
return _res;
}
else
{
lean_object* v_v_3660_; lean_object* v_declName_3661_; lean_object* v___x_3662_; lean_object* v_bs_x27_3663_; lean_object* v___y_3664_; uint8_t v___y_3665_; 
v_v_3660_ = lean_array_uget_borrowed(v_bs_3650_, v_i_3649_);
v_declName_3661_ = lean_ctor_get(v_v_3660_, 1);
lean_inc(v_declName_3661_);
v___x_3662_ = lean_unsigned_to_nat(0u);
v_bs_x27_3663_ = lean_array_uset(v_bs_3650_, v_i_3649_, v___x_3662_);
{
struct lean_results_1 _res = l_Lean_getConstInfoInduct___at___00Lean_Elab_Command_elabCoinductive_spec__0(v_declName_3661_, v___y_3651_, v___y_3652_, v___y_3653_, v___y_3654_, v___y_3655_, v___y_3656_);
v___y_3664_ = _res.v0;
v___y_3665_ = _res.v1;
}
if (v___y_3665_ == 0)
{
size_t v___x_3666_; size_t v___x_3667_; lean_object* v___x_3668_; 
v___x_3666_ = ((size_t)1ULL);
v___x_3667_ = lean_usize_add(v_i_3649_, v___x_3666_);
v___x_3668_ = lean_array_uset(v_bs_x27_3663_, v_i_3649_, v___y_3664_);
v_i_3649_ = v___x_3667_;
v_bs_3650_ = v___x_3668_;
goto _start;
}
else
{
uint8_t v_tag_3671_; 
lean_dec_ref(v_bs_x27_3663_);
v_tag_3671_ = 1;
struct lean_results_1 _res = {v___y_3664_, v_tag_3671_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Command_elabCoinductive_spec__1___boxed(lean_object* v_sz_3672_, lean_object* v_i_3673_, lean_object* v_bs_3674_, lean_object* v___y_3675_, lean_object* v___y_3676_, lean_object* v___y_3677_, lean_object* v___y_3678_, lean_object* v___y_3679_, lean_object* v___y_3680_, lean_object* v___y_3681_){
_start:
{
size_t v_sz_boxed_3682_; size_t v_i_boxed_3683_; lean_object* v_res_3684_; 
v_sz_boxed_3682_ = lean_unbox_usize(v_sz_3672_);
lean_dec(v_sz_3672_);
v_i_boxed_3683_ = lean_unbox_usize(v_i_3673_);
lean_dec(v_i_3673_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Command_elabCoinductive_spec__1(v_sz_boxed_3682_, v_i_boxed_3683_, v_bs_3674_, v___y_3675_, v___y_3676_, v___y_3677_, v___y_3678_, v___y_3679_, v___y_3680_);
v_res_3684_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3684_, 0, _res.v0);
}
lean_dec(v___y_3680_);
lean_dec_ref(v___y_3679_);
lean_dec(v___y_3678_);
lean_dec_ref(v___y_3677_);
lean_dec(v___y_3676_);
lean_dec_ref(v___y_3675_);
return v_res_3684_;
}
}
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00Lean_Elab_Command_elabCoinductive_spec__7(lean_object* v_a_3685_, lean_object* v_a_3686_){
_start:
{
if (!lean_is_scalar(v_a_3685_))
{
lean_object* v_head_3688_; lean_object* v_tail_3689_; lean_object* v___x_3691_; uint8_t v_isShared_3692_; uint8_t v_isSharedCheck_3698_; 
v_head_3688_ = lean_ctor_get(v_a_3685_, 0);
v_tail_3689_ = lean_ctor_get(v_a_3685_, 1);
v_isSharedCheck_3698_ = !lean_is_exclusive(v_a_3685_);
if (v_isSharedCheck_3698_ == 0)
{
v___x_3691_ = v_a_3685_;
v_isShared_3692_ = v_isSharedCheck_3698_;
goto v_resetjp_3690_;
}
else
{
lean_inc(v_tail_3689_);
lean_inc(v_head_3688_);
lean_dec(v_a_3685_);
v___x_3691_ = lean_box(0);
v_isShared_3692_ = v_isSharedCheck_3698_;
goto v_resetjp_3690_;
}
v_resetjp_3690_:
{
lean_object* v___x_3693_; lean_object* v___x_3695_; 
v___x_3693_ = l_Lean_MessageData_ofName(v_head_3688_);
if (v_isShared_3692_ == 0)
{
lean_ctor_set(v___x_3691_, 1, v_a_3686_);
lean_ctor_set(v___x_3691_, 0, v___x_3693_);
v___x_3695_ = v___x_3691_;
goto v_reusejp_3694_;
}
else
{
lean_object* v_reuseFailAlloc_3697_; 
v_reuseFailAlloc_3697_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3697_, 0, v___x_3693_);
lean_ctor_set(v_reuseFailAlloc_3697_, 1, v_a_3686_);
v___x_3695_ = v_reuseFailAlloc_3697_;
goto v_reusejp_3694_;
}
v_reusejp_3694_:
{
v_a_3685_ = v_tail_3689_;
v_a_3686_ = v___x_3695_;
goto _start;
}
}
}
else
{
lean_object* v___x_3687_; 
v___x_3687_ = l_List_reverse___redArg(v_a_3686_);
return v___x_3687_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Command_elabCoinductive_spec__6(size_t v_sz_3699_, size_t v_i_3700_, lean_object* v_bs_3701_){
_start:
{
uint8_t v___x_3702_; 
v___x_3702_ = lean_usize_dec_lt(v_i_3700_, v_sz_3699_);
if (v___x_3702_ == 0)
{
return v_bs_3701_;
}
else
{
lean_object* v_v_3703_; lean_object* v_declName_3704_; lean_object* v___x_3705_; lean_object* v_bs_x27_3706_; size_t v___x_3707_; size_t v___x_3708_; lean_object* v___x_3709_; 
v_v_3703_ = lean_array_uget_borrowed(v_bs_3701_, v_i_3700_);
v_declName_3704_ = lean_ctor_get(v_v_3703_, 1);
lean_inc(v_declName_3704_);
v___x_3705_ = lean_unsigned_to_nat(0u);
v_bs_x27_3706_ = lean_array_uset(v_bs_3701_, v_i_3700_, v___x_3705_);
v___x_3707_ = ((size_t)1ULL);
v___x_3708_ = lean_usize_add(v_i_3700_, v___x_3707_);
v___x_3709_ = lean_array_uset(v_bs_x27_3706_, v_i_3700_, v_declName_3704_);
v_i_3700_ = v___x_3708_;
v_bs_3701_ = v___x_3709_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Command_elabCoinductive_spec__6___boxed(lean_object* v_sz_3711_, lean_object* v_i_3712_, lean_object* v_bs_3713_){
_start:
{
size_t v_sz_boxed_3714_; size_t v_i_boxed_3715_; lean_object* v_res_3716_; 
v_sz_boxed_3714_ = lean_unbox_usize(v_sz_3711_);
lean_dec(v_sz_3711_);
v_i_boxed_3715_ = lean_unbox_usize(v_i_3712_);
lean_dec(v_i_3712_);
v_res_3716_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Command_elabCoinductive_spec__6(v_sz_boxed_3714_, v_i_boxed_3715_, v_bs_3713_);
return v_res_3716_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Command_elabCoinductive_spec__2___lam__0(lean_object* v___x_3717_, lean_object* v___x_3718_, lean_object* v_numParams_3719_, uint8_t v___x_3720_, lean_object* v_args_3721_, lean_object* v_body_3722_, lean_object* v___y_3723_, lean_object* v___y_3724_, lean_object* v___y_3725_, lean_object* v___y_3726_, lean_object* v___y_3727_, lean_object* v___y_3728_){
_start:
{
lean_object* v___x_3730_; lean_object* v___x_3731_; lean_object* v___x_3732_; lean_object* v___x_3733_; lean_object* v___x_3734_; lean_object* v___x_3735_; uint8_t v___x_3736_; uint8_t v___x_3737_; lean_object* v___y_3738_; uint8_t v___y_3739_; 
lean_inc_ref(v_args_3721_);
v___x_3730_ = l_Array_toSubarray___redArg(v_args_3721_, v___x_3717_, v___x_3718_);
v___x_3731_ = l_Subarray_copy___redArg(v___x_3730_);
v___x_3732_ = lean_array_get_size(v_args_3721_);
v___x_3733_ = l_Array_toSubarray___redArg(v_args_3721_, v_numParams_3719_, v___x_3732_);
v___x_3734_ = l_Subarray_copy___redArg(v___x_3733_);
v___x_3735_ = l_Array_append___redArg(v___x_3731_, v___x_3734_);
lean_dec_ref(v___x_3734_);
v___x_3736_ = 0;
v___x_3737_ = 1;
{
struct lean_results_1 _res = l_Lean_Meta_mkForallFVars(v___x_3735_, v_body_3722_, v___x_3736_, v___x_3720_, v___x_3720_, v___x_3737_, v___y_3725_, v___y_3726_, v___y_3727_, v___y_3728_);
v___y_3738_ = _res.v0;
v___y_3739_ = _res.v1;
}
lean_dec_ref(v___x_3735_);
struct lean_results_1 _res = {v___y_3738_, v___y_3739_};
return _res;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Command_elabCoinductive_spec__2___lam__0___boxed(lean_object* v___x_3740_, lean_object* v___x_3741_, lean_object* v_numParams_3742_, lean_object* v___x_3743_, lean_object* v_args_3744_, lean_object* v_body_3745_, lean_object* v___y_3746_, lean_object* v___y_3747_, lean_object* v___y_3748_, lean_object* v___y_3749_, lean_object* v___y_3750_, lean_object* v___y_3751_, lean_object* v___y_3752_){
_start:
{
uint8_t v___x_5276__boxed_3753_; lean_object* v_res_3754_; 
v___x_5276__boxed_3753_ = lean_unbox(v___x_3743_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Command_elabCoinductive_spec__2___lam__0(v___x_3740_, v___x_3741_, v_numParams_3742_, v___x_5276__boxed_3753_, v_args_3744_, v_body_3745_, v___y_3746_, v___y_3747_, v___y_3748_, v___y_3749_, v___y_3750_, v___y_3751_);
v_res_3754_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3754_, 0, _res.v0);
}
lean_dec(v___y_3751_);
lean_dec_ref(v___y_3750_);
lean_dec(v___y_3749_);
lean_dec_ref(v___y_3748_);
lean_dec(v___y_3747_);
lean_dec_ref(v___y_3746_);
return v_res_3754_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Command_elabCoinductive_spec__2(lean_object* v___x_3755_, size_t v_sz_3756_, size_t v_i_3757_, lean_object* v_bs_3758_, lean_object* v___y_3759_, lean_object* v___y_3760_, lean_object* v___y_3761_, lean_object* v___y_3762_, lean_object* v___y_3763_, lean_object* v___y_3764_){
_start:
{
uint8_t v___x_3766_; 
v___x_3766_ = lean_usize_dec_lt(v_i_3757_, v_sz_3756_);
if (v___x_3766_ == 0)
{
uint8_t v_tag_3767_; 
lean_dec(v___x_3755_);
v_tag_3767_ = 0;
struct lean_results_1 _res = {v_bs_3758_, v_tag_3767_};
return _res;
}
else
{
lean_object* v_v_3768_; lean_object* v_toConstantVal_3769_; lean_object* v_numParams_3770_; lean_object* v_name_3771_; lean_object* v_type_3772_; lean_object* v___x_3773_; lean_object* v___x_3774_; lean_object* v___f_3775_; lean_object* v_bs_x27_3776_; uint8_t v___x_3777_; lean_object* v___y_3778_; uint8_t v___y_3779_; 
v_v_3768_ = lean_array_uget_borrowed(v_bs_3758_, v_i_3757_);
v_toConstantVal_3769_ = lean_ctor_get(v_v_3768_, 0);
v_numParams_3770_ = lean_ctor_get(v_v_3768_, 1);
v_name_3771_ = lean_ctor_get(v_toConstantVal_3769_, 0);
lean_inc(v_name_3771_);
v_type_3772_ = lean_ctor_get(v_toConstantVal_3769_, 2);
lean_inc_ref(v_type_3772_);
v___x_3773_ = lean_unsigned_to_nat(0u);
v___x_3774_ = lean_box(v___x_3766_);
lean_inc(v_numParams_3770_);
lean_inc(v___x_3755_);
v___f_3775_ = lean_alloc_closure((void*)(l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Command_elabCoinductive_spec__2___lam__0___boxed), 13, 4);
lean_closure_set(v___f_3775_, 0, v___x_3773_);
lean_closure_set(v___f_3775_, 1, v___x_3755_);
lean_closure_set(v___f_3775_, 2, v_numParams_3770_);
lean_closure_set(v___f_3775_, 3, v___x_3774_);
v_bs_x27_3776_ = lean_array_uset(v_bs_3758_, v_i_3757_, v___x_3773_);
v___x_3777_ = 0;
{
struct lean_results_1 _res = l_Lean_Meta_forallTelescope___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_generateCoinductiveConstructor_spec__6___redArg(v_type_3772_, v___f_3775_, v___x_3777_, v___y_3759_, v___y_3760_, v___y_3761_, v___y_3762_, v___y_3763_, v___y_3764_);
v___y_3778_ = _res.v0;
v___y_3779_ = _res.v1;
}
if (v___y_3779_ == 0)
{
lean_object* v___x_3780_; lean_object* v___x_3781_; size_t v___x_3782_; size_t v___x_3783_; lean_object* v___x_3784_; 
v___x_3780_ = l_Lean_Elab_Command_removeFunctorPostfix(v_name_3771_);
v___x_3781_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3781_, 0, v___x_3780_);
lean_ctor_set(v___x_3781_, 1, v___y_3778_);
v___x_3782_ = ((size_t)1ULL);
v___x_3783_ = lean_usize_add(v_i_3757_, v___x_3782_);
v___x_3784_ = lean_array_uset(v_bs_x27_3776_, v_i_3757_, v___x_3781_);
v_i_3757_ = v___x_3783_;
v_bs_3758_ = v___x_3784_;
goto _start;
}
else
{
uint8_t v_tag_3787_; 
lean_dec_ref(v_bs_x27_3776_);
lean_dec(v_name_3771_);
lean_dec(v___x_3755_);
v_tag_3787_ = 1;
struct lean_results_1 _res = {v___y_3778_, v_tag_3787_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Command_elabCoinductive_spec__2___boxed(lean_object* v___x_3788_, lean_object* v_sz_3789_, lean_object* v_i_3790_, lean_object* v_bs_3791_, lean_object* v___y_3792_, lean_object* v___y_3793_, lean_object* v___y_3794_, lean_object* v___y_3795_, lean_object* v___y_3796_, lean_object* v___y_3797_, lean_object* v___y_3798_){
_start:
{
size_t v_sz_boxed_3799_; size_t v_i_boxed_3800_; lean_object* v_res_3801_; 
v_sz_boxed_3799_ = lean_unbox_usize(v_sz_3789_);
lean_dec(v_sz_3789_);
v_i_boxed_3800_ = lean_unbox_usize(v_i_3790_);
lean_dec(v_i_3790_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Command_elabCoinductive_spec__2(v___x_3788_, v_sz_boxed_3799_, v_i_boxed_3800_, v_bs_3791_, v___y_3792_, v___y_3793_, v___y_3794_, v___y_3795_, v___y_3796_, v___y_3797_);
v_res_3801_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3801_, 0, _res.v0);
}
lean_dec(v___y_3797_);
lean_dec_ref(v___y_3796_);
lean_dec(v___y_3795_);
lean_dec_ref(v___y_3794_);
lean_dec(v___y_3793_);
lean_dec_ref(v___y_3792_);
return v_res_3801_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Command_elabCoinductive_spec__3(lean_object* v___x_3802_, size_t v_sz_3803_, size_t v_i_3804_, lean_object* v_bs_3805_){
_start:
{
uint8_t v___x_3806_; 
v___x_3806_ = lean_usize_dec_lt(v_i_3804_, v_sz_3803_);
if (v___x_3806_ == 0)
{
lean_dec(v___x_3802_);
return v_bs_3805_;
}
else
{
lean_object* v_v_3807_; lean_object* v_fst_3808_; lean_object* v___x_3809_; lean_object* v_bs_x27_3810_; lean_object* v___x_3811_; size_t v___x_3812_; size_t v___x_3813_; lean_object* v___x_3814_; 
v_v_3807_ = lean_array_uget_borrowed(v_bs_3805_, v_i_3804_);
v_fst_3808_ = lean_ctor_get(v_v_3807_, 0);
lean_inc(v_fst_3808_);
v___x_3809_ = lean_unsigned_to_nat(0u);
v_bs_x27_3810_ = lean_array_uset(v_bs_3805_, v_i_3804_, v___x_3809_);
lean_inc(v___x_3802_);
v___x_3811_ = l_Lean_mkConst(v_fst_3808_, v___x_3802_);
v___x_3812_ = ((size_t)1ULL);
v___x_3813_ = lean_usize_add(v_i_3804_, v___x_3812_);
v___x_3814_ = lean_array_uset(v_bs_x27_3810_, v_i_3804_, v___x_3811_);
v_i_3804_ = v___x_3813_;
v_bs_3805_ = v___x_3814_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Command_elabCoinductive_spec__3___boxed(lean_object* v___x_3816_, lean_object* v_sz_3817_, lean_object* v_i_3818_, lean_object* v_bs_3819_){
_start:
{
size_t v_sz_boxed_3820_; size_t v_i_boxed_3821_; lean_object* v_res_3822_; 
v_sz_boxed_3820_ = lean_unbox_usize(v_sz_3817_);
lean_dec(v_sz_3817_);
v_i_boxed_3821_ = lean_unbox_usize(v_i_3818_);
lean_dec(v_i_3818_);
v_res_3822_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Command_elabCoinductive_spec__3(v___x_3816_, v_sz_boxed_3820_, v_i_boxed_3821_, v_bs_3819_);
return v_res_3822_;
}
}
static lean_object* _init_l_Lean_Elab_Command_elabCoinductive___closed__1(void){
_start:
{
lean_object* v___x_3824_; lean_object* v___x_3825_; 
v___x_3824_ = ((lean_object*)(l_Lean_Elab_Command_elabCoinductive___closed__0));
v___x_3825_ = l_Lean_stringToMessageData(v___x_3824_);
return v___x_3825_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Command_elabCoinductive(lean_object* v_coinductiveElabData_3826_, lean_object* v_a_3827_, lean_object* v_a_3828_, lean_object* v_a_3829_, lean_object* v_a_3830_, lean_object* v_a_3831_, lean_object* v_a_3832_){
_start:
{
lean_object* v_toCold_3834_; lean_object* v_options_3835_; lean_object* v_inheritedTraceOptions_3836_; uint8_t v_hasTrace_3837_; lean_object* v___x_3838_; lean_object* v___y_3840_; lean_object* v___y_3841_; lean_object* v___y_3842_; lean_object* v___y_3843_; lean_object* v___y_3844_; lean_object* v___y_3845_; 
v_toCold_3834_ = lean_ctor_get(v_a_3831_, 0);
v_options_3835_ = lean_ctor_get(v_toCold_3834_, 2);
v_inheritedTraceOptions_3836_ = lean_ctor_get(v_toCold_3834_, 11);
v_hasTrace_3837_ = lean_ctor_get_uint8(v_options_3835_, sizeof(void*)*1);
v___x_3838_ = l_Lean_instInhabitedInductiveVal_default;
if (v_hasTrace_3837_ == 0)
{
v___y_3840_ = v_a_3827_;
v___y_3841_ = v_a_3828_;
v___y_3842_ = v_a_3829_;
v___y_3843_ = v_a_3830_;
v___y_3844_ = v_a_3831_;
v___y_3845_ = v_a_3832_;
goto v___jp_3839_;
}
else
{
lean_object* v_cls_3890_; lean_object* v___x_3891_; uint8_t v___x_3892_; 
v_cls_3890_ = ((lean_object*)(l___private_Lean_Elab_Coinductive_0__Lean_Elab_Command_initFn___closed__2_00___x40_Lean_Elab_Coinductive_793488904____hygCtx___hyg_2_));
v___x_3891_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_generateEqLemmas_spec__9___closed__4, &l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_generateEqLemmas_spec__9___closed__4_once, _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_generateEqLemmas_spec__9___closed__4);
v___x_3892_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_3836_, v_options_3835_, v___x_3891_);
if (v___x_3892_ == 0)
{
v___y_3840_ = v_a_3827_;
v___y_3841_ = v_a_3828_;
v___y_3842_ = v_a_3829_;
v___y_3843_ = v_a_3830_;
v___y_3844_ = v_a_3831_;
v___y_3845_ = v_a_3832_;
goto v___jp_3839_;
}
else
{
lean_object* v___x_3893_; size_t v_sz_3894_; size_t v___x_3895_; lean_object* v___x_3896_; lean_object* v___x_3897_; lean_object* v___x_3898_; lean_object* v___x_3899_; lean_object* v___x_3900_; lean_object* v___x_3901_; lean_object* v___y_3902_; uint8_t v___y_3903_; 
v___x_3893_ = lean_obj_once(&l_Lean_Elab_Command_elabCoinductive___closed__1, &l_Lean_Elab_Command_elabCoinductive___closed__1_once, _init_l_Lean_Elab_Command_elabCoinductive___closed__1);
v_sz_3894_ = lean_array_size(v_coinductiveElabData_3826_);
v___x_3895_ = ((size_t)0ULL);
lean_inc_ref(v_coinductiveElabData_3826_);
v___x_3896_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Command_elabCoinductive_spec__6(v_sz_3894_, v___x_3895_, v_coinductiveElabData_3826_);
v___x_3897_ = lean_array_to_list(v___x_3896_);
v___x_3898_ = lean_box(0);
v___x_3899_ = l_List_mapTR_loop___at___00Lean_Elab_Command_elabCoinductive_spec__7(v___x_3897_, v___x_3898_);
v___x_3900_ = l_Lean_MessageData_ofList(v___x_3899_);
v___x_3901_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3901_, 0, v___x_3893_);
lean_ctor_set(v___x_3901_, 1, v___x_3900_);
{
struct lean_results_1 _res = l_Lean_addTrace___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_generateCoinductiveConstructor_spec__5___redArg(v_cls_3890_, v___x_3901_, v_a_3829_, v_a_3830_, v_a_3831_, v_a_3832_);
v___y_3902_ = _res.v0;
v___y_3903_ = _res.v1;
}
if (v___y_3903_ == 0)
{
lean_dec(v___y_3902_);
v___y_3840_ = v_a_3827_;
v___y_3841_ = v_a_3828_;
v___y_3842_ = v_a_3829_;
v___y_3843_ = v_a_3830_;
v___y_3844_ = v_a_3831_;
v___y_3845_ = v_a_3832_;
goto v___jp_3839_;
}
else
{
lean_dec_ref(v_coinductiveElabData_3826_);
struct lean_results_1 _res = {v___y_3902_, v___y_3903_};
return _res;
}
}
}
v___jp_3839_:
{
size_t v_sz_3846_; size_t v___x_3847_; lean_object* v___y_3848_; uint8_t v___y_3849_; 
v_sz_3846_ = lean_array_size(v_coinductiveElabData_3826_);
v___x_3847_ = ((size_t)0ULL);
lean_inc_ref(v_coinductiveElabData_3826_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Command_elabCoinductive_spec__1(v_sz_3846_, v___x_3847_, v_coinductiveElabData_3826_, v___y_3840_, v___y_3841_, v___y_3842_, v___y_3843_, v___y_3844_, v___y_3845_);
v___y_3848_ = _res.v0;
v___y_3849_ = _res.v1;
}
if (v___y_3849_ == 0)
{
lean_object* v___x_3850_; lean_object* v___x_3851_; lean_object* v_toConstantVal_3852_; lean_object* v_numParams_3853_; lean_object* v_levelParams_3854_; lean_object* v_type_3855_; lean_object* v___x_3856_; lean_object* v___x_3857_; lean_object* v___x_3858_; lean_object* v___x_3859_; size_t v_sz_3860_; lean_object* v___y_3861_; uint8_t v___y_3862_; 
v___x_3850_ = lean_unsigned_to_nat(0u);
v___x_3851_ = lean_array_get_borrowed(v___x_3838_, v___y_3848_, v___x_3850_);
v_toConstantVal_3852_ = lean_ctor_get(v___x_3851_, 0);
v_numParams_3853_ = lean_ctor_get(v___x_3851_, 1);
v_levelParams_3854_ = lean_ctor_get(v_toConstantVal_3852_, 1);
v_type_3855_ = lean_ctor_get(v_toConstantVal_3852_, 2);
v___x_3856_ = lean_box(0);
lean_inc(v_levelParams_3854_);
v___x_3857_ = l_List_mapTR_loop___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_generateEqLemmas_spec__0(v_levelParams_3854_, v___x_3856_);
v___x_3858_ = lean_array_get_size(v___y_3848_);
v___x_3859_ = lean_nat_sub(v_numParams_3853_, v___x_3858_);
v_sz_3860_ = lean_array_size(v___y_3848_);
lean_inc(v___y_3848_);
lean_inc(v___x_3859_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Command_elabCoinductive_spec__2(v___x_3859_, v_sz_3860_, v___x_3847_, v___y_3848_, v___y_3840_, v___y_3841_, v___y_3842_, v___y_3843_, v___y_3844_, v___y_3845_);
v___y_3861_ = _res.v0;
v___y_3862_ = _res.v1;
}
if (v___y_3862_ == 0)
{
size_t v_sz_3863_; lean_object* v___x_3864_; lean_object* v___x_3865_; lean_object* v___x_3866_; lean_object* v___f_3867_; lean_object* v___x_3868_; uint8_t v___x_3869_; lean_object* v___y_3870_; uint8_t v___y_3871_; 
v_sz_3863_ = lean_array_size(v___y_3861_);
lean_inc(v___y_3861_);
lean_inc(v___x_3857_);
v___x_3864_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Command_elabCoinductive_spec__3(v___x_3857_, v_sz_3863_, v___x_3847_, v___y_3861_);
v___x_3865_ = lean_box_usize(v_sz_3860_);
v___x_3866_ = ((lean_object*)(l___private_Lean_Elab_Coinductive_0__Lean_Elab_Command_generateCoinductiveConstructor___boxed__const__1));
lean_inc(v___y_3848_);
v___f_3867_ = lean_alloc_closure((void*)(l_Lean_Elab_Command_elabCoinductive___lam__0___boxed), 14, 5);
lean_closure_set(v___f_3867_, 0, v___x_3857_);
lean_closure_set(v___f_3867_, 1, v___x_3864_);
lean_closure_set(v___f_3867_, 2, v___x_3865_);
lean_closure_set(v___f_3867_, 3, v___x_3866_);
lean_closure_set(v___f_3867_, 4, v___y_3848_);
lean_inc(v___x_3859_);
v___x_3868_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3868_, 0, v___x_3859_);
v___x_3869_ = 0;
lean_inc_ref(v_type_3855_);
{
struct lean_results_1 _res = l_Lean_Meta_forallBoundedTelescope___at___00__private_Lean_Elab_Coinductive_0__Lean_Elab_Command_generateCoinductiveConstructor_spec__8___redArg(v_type_3855_, v___x_3868_, v___f_3867_, v___x_3869_, v___x_3869_, v___y_3840_, v___y_3841_, v___y_3842_, v___y_3843_, v___y_3844_, v___y_3845_);
v___y_3870_ = _res.v0;
v___y_3871_ = _res.v1;
}
if (v___y_3871_ == 0)
{
lean_object* v___x_3872_; lean_object* v_env_3873_; size_t v_sz_3874_; lean_object* v_lctx_3875_; lean_object* v_localInstances_3876_; lean_object* v___x_3877_; lean_object* v___x_3878_; lean_object* v___y_3879_; uint8_t v___y_3880_; 
v___x_3872_ = lean_st_ref_get(v___y_3845_);
v_env_3873_ = lean_ctor_get(v___x_3872_, 0);
lean_inc_ref(v_env_3873_);
lean_dec(v___x_3872_);
v_sz_3874_ = lean_array_size(v___y_3870_);
v_lctx_3875_ = lean_ctor_get(v___y_3842_, 2);
v_localInstances_3876_ = lean_ctor_get(v___y_3842_, 3);
lean_inc(v_levelParams_3854_);
v___x_3877_ = l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_Elab_Command_elabCoinductive_spec__5___redArg(v_coinductiveElabData_3826_, v_env_3873_, v___y_3861_, v_levelParams_3854_, v_sz_3874_, v___x_3847_, v___y_3870_);
lean_dec(v___y_3861_);
lean_inc_ref(v_localInstances_3876_);
lean_inc_ref(v_lctx_3875_);
v___x_3878_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3878_, 0, v_lctx_3875_);
lean_ctor_set(v___x_3878_, 1, v_localInstances_3876_);
{
struct lean_results_1 _res = l_Lean_Elab_partialFixpoint(v___x_3878_, v___x_3877_, v___y_3840_, v___y_3841_, v___y_3842_, v___y_3843_, v___y_3844_, v___y_3845_);
v___y_3879_ = _res.v0;
v___y_3880_ = _res.v1;
}
if (v___y_3880_ == 0)
{
lean_object* v___y_3881_; uint8_t v___y_3882_; 
lean_dec(v___y_3879_);
lean_inc(v___y_3848_);
{
struct lean_results_1 _res = l___private_Lean_Elab_Coinductive_0__Lean_Elab_Command_generateEqLemmas(v___y_3848_, v___y_3842_, v___y_3843_, v___y_3844_, v___y_3845_);
v___y_3881_ = _res.v0;
v___y_3882_ = _res.v1;
}
if (v___y_3882_ == 0)
{
lean_object* v___y_3883_; uint8_t v___y_3884_; 
lean_dec(v___y_3881_);
lean_inc(v___y_3848_);
{
struct lean_results_1 _res = l___private_Lean_Elab_Coinductive_0__Lean_Elab_Command_generateCoinductiveConstructors(v___x_3859_, v___y_3848_, v_coinductiveElabData_3826_, v___y_3840_, v___y_3841_, v___y_3842_, v___y_3843_, v___y_3844_, v___y_3845_);
v___y_3883_ = _res.v0;
v___y_3884_ = _res.v1;
}
if (v___y_3884_ == 0)
{
lean_dec(v___y_3883_);
return l___private_Lean_Elab_Coinductive_0__Lean_Elab_Command_mkCasesOnCoinductive(v___y_3848_, v___y_3842_, v___y_3843_, v___y_3844_, v___y_3845_);
}
else
{
lean_dec(v___y_3848_);
struct lean_results_1 _res = {v___y_3883_, v___y_3884_};
return _res;
}
}
else
{
lean_dec(v___x_3859_);
lean_dec(v___y_3848_);
lean_dec_ref(v_coinductiveElabData_3826_);
struct lean_results_1 _res = {v___y_3881_, v___y_3882_};
return _res;
}
}
else
{
lean_dec(v___x_3859_);
lean_dec(v___y_3848_);
lean_dec_ref(v_coinductiveElabData_3826_);
struct lean_results_1 _res = {v___y_3879_, v___y_3880_};
return _res;
}
}
else
{
uint8_t v_tag_3887_; 
lean_dec(v___y_3861_);
lean_dec(v___x_3859_);
lean_dec(v___y_3848_);
lean_dec_ref(v_coinductiveElabData_3826_);
v_tag_3887_ = 1;
struct lean_results_1 _res = {v___y_3870_, v_tag_3887_};
return _res;
}
}
else
{
uint8_t v_tag_3888_; 
lean_dec(v___x_3859_);
lean_dec(v___x_3857_);
lean_dec(v___y_3848_);
lean_dec_ref(v_coinductiveElabData_3826_);
v_tag_3888_ = 1;
struct lean_results_1 _res = {v___y_3861_, v_tag_3888_};
return _res;
}
}
else
{
uint8_t v_tag_3889_; 
lean_dec_ref(v_coinductiveElabData_3826_);
v_tag_3889_ = 1;
struct lean_results_1 _res = {v___y_3848_, v_tag_3889_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Command_elabCoinductive___boxed(lean_object* v_coinductiveElabData_3904_, lean_object* v_a_3905_, lean_object* v_a_3906_, lean_object* v_a_3907_, lean_object* v_a_3908_, lean_object* v_a_3909_, lean_object* v_a_3910_, lean_object* v_a_3911_){
_start:
{
lean_object* v_res_3912_; 
{
struct lean_results_1 _res = l_Lean_Elab_Command_elabCoinductive(v_coinductiveElabData_3904_, v_a_3905_, v_a_3906_, v_a_3907_, v_a_3908_, v_a_3909_, v_a_3910_);
v_res_3912_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3912_, 0, _res.v0);
}
lean_dec(v_a_3910_);
lean_dec_ref(v_a_3909_);
lean_dec(v_a_3908_);
lean_dec_ref(v_a_3907_);
lean_dec(v_a_3906_);
lean_dec_ref(v_a_3905_);
return v_res_3912_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Command_elabCoinductive_spec__4(lean_object* v___x_3913_, lean_object* v___x_3914_, lean_object* v_params_3915_, size_t v_sz_3916_, size_t v_i_3917_, lean_object* v_bs_3918_, lean_object* v___y_3919_, lean_object* v___y_3920_, lean_object* v___y_3921_, lean_object* v___y_3922_, lean_object* v___y_3923_, lean_object* v___y_3924_){
_start:
{
return l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Command_elabCoinductive_spec__4___redArg(v___x_3913_, v___x_3914_, v_params_3915_, v_sz_3916_, v_i_3917_, v_bs_3918_, v___y_3921_, v___y_3922_, v___y_3923_, v___y_3924_);
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Command_elabCoinductive_spec__4___boxed(lean_object* v___x_3928_, lean_object* v___x_3929_, lean_object* v_params_3930_, lean_object* v_sz_3931_, lean_object* v_i_3932_, lean_object* v_bs_3933_, lean_object* v___y_3934_, lean_object* v___y_3935_, lean_object* v___y_3936_, lean_object* v___y_3937_, lean_object* v___y_3938_, lean_object* v___y_3939_, lean_object* v___y_3940_){
_start:
{
size_t v_sz_boxed_3941_; size_t v_i_boxed_3942_; lean_object* v_res_3943_; 
v_sz_boxed_3941_ = lean_unbox_usize(v_sz_3931_);
lean_dec(v_sz_3931_);
v_i_boxed_3942_ = lean_unbox_usize(v_i_3932_);
lean_dec(v_i_3932_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Command_elabCoinductive_spec__4(v___x_3928_, v___x_3929_, v_params_3930_, v_sz_boxed_3941_, v_i_boxed_3942_, v_bs_3933_, v___y_3934_, v___y_3935_, v___y_3936_, v___y_3937_, v___y_3938_, v___y_3939_);
v_res_3943_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3943_, 0, _res.v0);
}
lean_dec(v___y_3939_);
lean_dec_ref(v___y_3938_);
lean_dec(v___y_3937_);
lean_dec_ref(v___y_3936_);
lean_dec(v___y_3935_);
lean_dec_ref(v___y_3934_);
return v_res_3943_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_Elab_Command_elabCoinductive_spec__5(lean_object* v_coinductiveElabData_3944_, lean_object* v___x_3945_, lean_object* v_a_3946_, lean_object* v___x_3947_, lean_object* v_as_3948_, size_t v_sz_3949_, size_t v_i_3950_, lean_object* v_bs_3951_){
_start:
{
lean_object* v___x_3952_; 
v___x_3952_ = l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_Elab_Command_elabCoinductive_spec__5___redArg(v_coinductiveElabData_3944_, v___x_3945_, v_a_3946_, v___x_3947_, v_sz_3949_, v_i_3950_, v_bs_3951_);
return v___x_3952_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_Elab_Command_elabCoinductive_spec__5___boxed(lean_object* v_coinductiveElabData_3953_, lean_object* v___x_3954_, lean_object* v_a_3955_, lean_object* v___x_3956_, lean_object* v_as_3957_, lean_object* v_sz_3958_, lean_object* v_i_3959_, lean_object* v_bs_3960_){
_start:
{
size_t v_sz_boxed_3961_; size_t v_i_boxed_3962_; lean_object* v_res_3963_; 
v_sz_boxed_3961_ = lean_unbox_usize(v_sz_3958_);
lean_dec(v_sz_3958_);
v_i_boxed_3962_ = lean_unbox_usize(v_i_3959_);
lean_dec(v_i_3959_);
v_res_3963_ = l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_Elab_Command_elabCoinductive_spec__5(v_coinductiveElabData_3953_, v___x_3954_, v_a_3955_, v___x_3956_, v_as_3957_, v_sz_boxed_3961_, v_i_boxed_3962_, v_bs_3960_);
lean_dec_ref(v_as_3957_);
lean_dec_ref(v_a_3955_);
lean_dec_ref(v_coinductiveElabData_3953_);
return v_res_3963_;
}
}
lean_object* runtime_initialize_Lean_Elab_PreDefinition_PartialFixpoint(uint8_t builtin);
lean_object* runtime_initialize_Lean_Elab_Tactic_Rewrite(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_Tactic_Simp(uint8_t builtin);
lean_object* runtime_initialize_Lean_Linter_UnusedVariables(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lean_Elab_Coinductive(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Lean_Elab_PreDefinition_PartialFixpoint(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Elab_Tactic_Rewrite(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Tactic_Simp(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Linter_UnusedVariables(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Elab_Coinductive_0__Lean_Elab_Command_initFn_00___x40_Lean_Elab_Coinductive_793488904____hygCtx___hyg_2____boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
l_Lean_Elab_Command_instInhabitedCoinductiveElabData_default = _init_l_Lean_Elab_Command_instInhabitedCoinductiveElabData_default();
lean_mark_persistent(l_Lean_Elab_Command_instInhabitedCoinductiveElabData_default);
l_Lean_Elab_Command_instInhabitedCoinductiveElabData = _init_l_Lean_Elab_Command_instInhabitedCoinductiveElabData();
lean_mark_persistent(l_Lean_Elab_Command_instInhabitedCoinductiveElabData);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lean_Elab_Coinductive(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Lean_Elab_PreDefinition_PartialFixpoint(uint8_t builtin);
lean_object* initialize_Lean_Elab_Tactic_Rewrite(uint8_t builtin);
lean_object* initialize_Lean_Meta_Tactic_Simp(uint8_t builtin);
lean_object* initialize_Lean_Linter_UnusedVariables(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lean_Elab_Coinductive(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Lean_Elab_PreDefinition_PartialFixpoint(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Elab_Tactic_Rewrite(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_Tactic_Simp(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Linter_UnusedVariables(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Elab_Coinductive(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lean_Elab_Coinductive(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lean_Elab_Coinductive(builtin);
}
#ifdef __cplusplus
}
#endif
