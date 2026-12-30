// Lean compiler output
// Module: Lean.Elab.PreDefinition.WF.Preprocess
// Imports: public import Lean.Elab.Tactic.Simp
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
lean_object* lean_array_push(lean_object*, lean_object*);
lean_object* lean_expr_instantiate_rev(lean_object*, lean_object*);
lean_object* l_ST_Prim_Ref_get___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_array_get_size(lean_object*);
uint64_t l_Lean_ExprStructEq_hash(lean_object*);
uint64_t lean_uint64_shift_right(uint64_t, uint64_t);
uint64_t lean_uint64_xor(uint64_t, uint64_t);
size_t lean_uint64_to_usize(uint64_t);
size_t lean_usize_of_nat(lean_object*);
size_t lean_usize_sub(size_t, size_t);
size_t lean_usize_land(size_t, size_t);
lean_object* lean_array_uget_borrowed(lean_object*, size_t);
uint8_t l_Lean_ExprStructEq_beq(lean_object*, lean_object*);
size_t lean_array_size(lean_object*);
uint8_t lean_usize_dec_lt(size_t, size_t);
lean_object* lean_array_uget(lean_object*, size_t);
lean_object* lean_array_uset(lean_object*, size_t, lean_object*);
size_t lean_usize_add(size_t, size_t);
lean_object* l_Lean_mkAppN(lean_object*, lean_object*);
struct lean_results_1 {
lean_object* v0;
uint8_t v1;
};
struct lean_results_1 l_Lean_Meta_getFunInfoNArgs(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_nat_add(lean_object*, lean_object*);
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
lean_object* lean_array_fget_borrowed(lean_object*, lean_object*);
lean_object* lean_array_fset(lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Core_checkSystem(lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_Expr_isConst(lean_object*);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
struct lean_results_1 l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalDeclImp(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_mkLambdaFVars(lean_object*, lean_object*, uint8_t, uint8_t, uint8_t, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l___private_Lean_Meta_Basic_0__Lean_Meta_withLetDeclImp(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_mkLetFVars(lean_object*, lean_object*, uint8_t, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Expr_getAppFn(lean_object*);
uint8_t l_Lean_Expr_isApp(lean_object*);
lean_object* l_Lean_Expr_getAppNumArgs(lean_object*);
lean_object* l___private_Lean_Expr_0__Lean_Expr_getAppArgsAux(lean_object*, lean_object*);
size_t lean_ptr_addr(lean_object*);
uint8_t lean_usize_dec_eq(size_t, size_t);
lean_object* l_Lean_Expr_mdata___override(lean_object*, lean_object*);
lean_object* l_Lean_Expr_proj___override(lean_object*, lean_object*, lean_object*);
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
extern lean_object* l_Lean_maxRecDepthErrorMessage;
lean_object* l_Lean_Name_mkStr2(lean_object*, lean_object*);
lean_object* lean_st_ref_take(lean_object*);
lean_object* lean_nat_mul(lean_object*, lean_object*);
lean_object* lean_nat_div(lean_object*, lean_object*);
uint8_t lean_nat_dec_le(lean_object*, lean_object*);
lean_object* lean_mk_array(lean_object*, lean_object*);
lean_object* lean_array_propagate_mark(lean_object*, lean_object*);
lean_object* lean_ensure_exclusive_array(lean_object*);
lean_object* lean_array_fset_exclusive_no_dec(lean_object*, lean_object*, lean_object*);
lean_object* lean_st_ref_put(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_mkForallFVars(lean_object*, lean_object*, uint8_t, uint8_t, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr1(lean_object*);
uint8_t l_Lean_Expr_isAppOfArity(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Expr_appArg_x21(lean_object*);
extern lean_object* l_Lean_interruptExceptionId;
lean_object* lean_st_ref_get(lean_object*);
lean_object* l_Lean_Meta_Match_Extension_getMatcherInfo_x3f(lean_object*, lean_object*);
lean_object* l_Lean_stringToMessageData(lean_object*);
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
lean_object* l_Lean_MessageData_ofName(lean_object*);
uint8_t l_Lean_isPrivateName(lean_object*);
lean_object* lean_array_fget(lean_object*, lean_object*);
extern lean_object* l_Lean_unknownIdentifierMessageTag;
lean_object* l_Lean_replaceRef(lean_object*, lean_object*);
lean_object* l_Lean_Environment_setRecordingDeps(lean_object*, uint8_t);
lean_object* l_ST_Prim_mkRef___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l___private_Lean_Meta_Basic_0__Lean_Meta_lambdaTelescopeImp(lean_object*, lean_object*, uint8_t, uint8_t, uint8_t, uint8_t, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_mkAppM(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Expr_replaceFVars(lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_isProp(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_getLevel(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Expr_const___override(lean_object*, lean_object*);
lean_object* l_Lean_Expr_bvar___override(lean_object*);
lean_object* l_Lean_mkAppB(lean_object*, lean_object*, lean_object*);
lean_object* lean_expr_instantiate1(lean_object*, lean_object*);
lean_object* l_Lean_Expr_letE___override(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t);
lean_object* l_mkPanicMessageWithDecl(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_instInhabitedMetaM___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_panic_fn_borrowed(lean_object*, lean_object*);
uint8_t l_IO_CancelToken_isSet(lean_object*);
lean_object* l_Lean_Expr_updateAppN(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Expr_forallE___override(lean_object*, lean_object*, lean_object*, uint8_t);
uint8_t l_Lean_instBEqBinderInfo_beq(uint8_t, uint8_t);
lean_object* l_Lean_Expr_lam___override(lean_object*, lean_object*, lean_object*, uint8_t);
uint8_t l_Lean_Environment_isProjectionFn(lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr4(lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_registerSimpAttr(lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_SimpExtension_getTheorems___redArg(lean_object*, lean_object*);
extern lean_object* l_Lean_Meta_Simp_neutralConfig;
struct lean_results_1 l_Lean_Meta_Simp_mkContext___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
lean_object* l_ReaderT_instMonad___redArg(lean_object*);
extern lean_object* l_Lean_Meta_Match_instInhabitedAltParamInfo_default;
lean_object* l_instInhabitedOfMonad___redArg(lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr3(lean_object*, lean_object*, lean_object*);
lean_object* lean_register_option(lean_object*, lean_object*);
lean_object* l_Lean_Core_instMonadOptionsCoreM_checkedOptions(lean_object*);
lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(lean_object*, lean_object*);
uint8_t l_Lean_Expr_isConstOf(lean_object*, lean_object*);
lean_object* l_Array_toSubarray___redArg(lean_object*, lean_object*, lean_object*);
lean_object* l_Subarray_copy___redArg(lean_object*);
struct lean_results_1 l_Lean_Meta_letToHave(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Expr_beta(lean_object*, lean_object*);
lean_object* l_Lean_Meta_DiscrTree_empty___redArg();
struct lean_results_1 l_Lean_Meta_Simp_Simprocs_add(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_simp(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_isProof(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_Expr_isLet(lean_object*);
lean_object* l_Lean_Meta_mkLetFVars___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Expr_fvarId_x21(lean_object*);
struct lean_results_1 l_Lean_FVarId_getDecl___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_LocalDecl_setNondep(lean_object*, uint8_t);
lean_object* l_Lean_LocalContext_addDecl(lean_object*, lean_object*);
uint8_t l_Lean_LocalDecl_isNondep(lean_object*);
lean_object* l_Lean_LocalDecl_type(lean_object*);
struct lean_results_1 l_Lean_Meta_Simp_Result_addLambdas(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Name_append(lean_object*, lean_object*);
uint8_t l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_indentExpr(lean_object*);
lean_object* l_Lean_PersistentArray_push___redArg(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Simp_registerBuiltinDSimproc(lean_object*, lean_object*, lean_object*);
extern lean_object* l_Lean_instInhabitedExpr;
lean_object* l_Lean_Meta_Match_MatcherInfo_arity(lean_object*);
lean_object* lean_array_mk(lean_object*);
lean_object* l_Array_extract___redArg(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_Match_MatcherInfo_getMotivePos(lean_object*);
lean_object* l_Lean_Meta_Match_MatcherInfo_numAlts(lean_object*);
uint8_t l_Lean_isCasesOnRecursor(lean_object*, lean_object*);
lean_object* l_Lean_Name_getPrefix(lean_object*);
lean_object* l_Lean_Environment_find_x3f(lean_object*, lean_object*, uint8_t);
lean_object* l_Lean_InductiveVal_numCtors(lean_object*);
lean_object* lean_nat_sub(lean_object*, lean_object*);
lean_object* l_List_lengthTR___redArg(lean_object*);
lean_object* l_Lean_Meta_MatcherApp_toExpr(lean_object*);
lean_object* l_Lean_Expr_constName_x21(lean_object*);
lean_object* l_Lean_Expr_app___override(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Option_register___at___00__private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_initFn_00___x40_Lean_Elab_PreDefinition_WF_Preprocess_4121217895____hygCtx___hyg_4__spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Option_register___at___00__private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_initFn_00___x40_Lean_Elab_PreDefinition_WF_Preprocess_4121217895____hygCtx___hyg_4__spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_initFn___closed__0_00___x40_Lean_Elab_PreDefinition_WF_Preprocess_4121217895____hygCtx___hyg_4__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "wf"};
static const lean_object* l___private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_initFn___closed__0_00___x40_Lean_Elab_PreDefinition_WF_Preprocess_4121217895____hygCtx___hyg_4_ = (const lean_object*)&l___private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_initFn___closed__0_00___x40_Lean_Elab_PreDefinition_WF_Preprocess_4121217895____hygCtx___hyg_4__value;
static const lean_string_object l___private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_initFn___closed__1_00___x40_Lean_Elab_PreDefinition_WF_Preprocess_4121217895____hygCtx___hyg_4__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "preprocess"};
static const lean_object* l___private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_initFn___closed__1_00___x40_Lean_Elab_PreDefinition_WF_Preprocess_4121217895____hygCtx___hyg_4_ = (const lean_object*)&l___private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_initFn___closed__1_00___x40_Lean_Elab_PreDefinition_WF_Preprocess_4121217895____hygCtx___hyg_4__value;
static const lean_ctor_object l___private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_initFn___closed__2_00___x40_Lean_Elab_PreDefinition_WF_Preprocess_4121217895____hygCtx___hyg_4__value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_initFn___closed__0_00___x40_Lean_Elab_PreDefinition_WF_Preprocess_4121217895____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(215, 131, 155, 94, 122, 149, 97, 118)}};
static const lean_ctor_object l___private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_initFn___closed__2_00___x40_Lean_Elab_PreDefinition_WF_Preprocess_4121217895____hygCtx___hyg_4__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_initFn___closed__2_00___x40_Lean_Elab_PreDefinition_WF_Preprocess_4121217895____hygCtx___hyg_4__value_aux_0),((lean_object*)&l___private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_initFn___closed__1_00___x40_Lean_Elab_PreDefinition_WF_Preprocess_4121217895____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(33, 185, 233, 182, 178, 136, 28, 192)}};
static const lean_object* l___private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_initFn___closed__2_00___x40_Lean_Elab_PreDefinition_WF_Preprocess_4121217895____hygCtx___hyg_4_ = (const lean_object*)&l___private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_initFn___closed__2_00___x40_Lean_Elab_PreDefinition_WF_Preprocess_4121217895____hygCtx___hyg_4__value;
static const lean_string_object l___private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_initFn___closed__3_00___x40_Lean_Elab_PreDefinition_WF_Preprocess_4121217895____hygCtx___hyg_4__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 92, .m_capacity = 92, .m_length = 91, .m_data = "pre-process definitions defined by well-founded recursion with the `wf_preprocess` simp set"};
static const lean_object* l___private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_initFn___closed__3_00___x40_Lean_Elab_PreDefinition_WF_Preprocess_4121217895____hygCtx___hyg_4_ = (const lean_object*)&l___private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_initFn___closed__3_00___x40_Lean_Elab_PreDefinition_WF_Preprocess_4121217895____hygCtx___hyg_4__value;
static const lean_ctor_object l___private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_initFn___closed__4_00___x40_Lean_Elab_PreDefinition_WF_Preprocess_4121217895____hygCtx___hyg_4__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*3 + 0, .m_other = 3, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(1) << 1) | 1)),((lean_object*)&l___private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_initFn___closed__3_00___x40_Lean_Elab_PreDefinition_WF_Preprocess_4121217895____hygCtx___hyg_4__value),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l___private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_initFn___closed__4_00___x40_Lean_Elab_PreDefinition_WF_Preprocess_4121217895____hygCtx___hyg_4_ = (const lean_object*)&l___private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_initFn___closed__4_00___x40_Lean_Elab_PreDefinition_WF_Preprocess_4121217895____hygCtx___hyg_4__value;
static const lean_string_object l___private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_initFn___closed__5_00___x40_Lean_Elab_PreDefinition_WF_Preprocess_4121217895____hygCtx___hyg_4__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Lean"};
static const lean_object* l___private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_initFn___closed__5_00___x40_Lean_Elab_PreDefinition_WF_Preprocess_4121217895____hygCtx___hyg_4_ = (const lean_object*)&l___private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_initFn___closed__5_00___x40_Lean_Elab_PreDefinition_WF_Preprocess_4121217895____hygCtx___hyg_4__value;
static const lean_ctor_object l___private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_initFn___closed__6_00___x40_Lean_Elab_PreDefinition_WF_Preprocess_4121217895____hygCtx___hyg_4__value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_initFn___closed__5_00___x40_Lean_Elab_PreDefinition_WF_Preprocess_4121217895____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_initFn___closed__6_00___x40_Lean_Elab_PreDefinition_WF_Preprocess_4121217895____hygCtx___hyg_4__value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_initFn___closed__6_00___x40_Lean_Elab_PreDefinition_WF_Preprocess_4121217895____hygCtx___hyg_4__value_aux_0),((lean_object*)&l___private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_initFn___closed__0_00___x40_Lean_Elab_PreDefinition_WF_Preprocess_4121217895____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(190, 109, 44, 197, 133, 51, 78, 82)}};
static const lean_ctor_object l___private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_initFn___closed__6_00___x40_Lean_Elab_PreDefinition_WF_Preprocess_4121217895____hygCtx___hyg_4__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_initFn___closed__6_00___x40_Lean_Elab_PreDefinition_WF_Preprocess_4121217895____hygCtx___hyg_4__value_aux_1),((lean_object*)&l___private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_initFn___closed__1_00___x40_Lean_Elab_PreDefinition_WF_Preprocess_4121217895____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(68, 26, 247, 251, 85, 18, 167, 105)}};
static const lean_object* l___private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_initFn___closed__6_00___x40_Lean_Elab_PreDefinition_WF_Preprocess_4121217895____hygCtx___hyg_4_ = (const lean_object*)&l___private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_initFn___closed__6_00___x40_Lean_Elab_PreDefinition_WF_Preprocess_4121217895____hygCtx___hyg_4__value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_initFn_00___x40_Lean_Elab_PreDefinition_WF_Preprocess_4121217895____hygCtx___hyg_4_();
LEAN_EXPORT lean_object* l___private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_initFn_00___x40_Lean_Elab_PreDefinition_WF_Preprocess_4121217895____hygCtx___hyg_4____boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_wf_preprocess;
static const lean_string_object l___private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_Elab_WF_initFn___closed__0_00___x40_Lean_Elab_PreDefinition_WF_Preprocess_1389474921____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 13, .m_data = "wf_preprocess"};
static const lean_object* l___private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_Elab_WF_initFn___closed__0_00___x40_Lean_Elab_PreDefinition_WF_Preprocess_1389474921____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_Elab_WF_initFn___closed__0_00___x40_Lean_Elab_PreDefinition_WF_Preprocess_1389474921____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_Elab_WF_initFn___closed__1_00___x40_Lean_Elab_PreDefinition_WF_Preprocess_1389474921____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_Elab_WF_initFn___closed__0_00___x40_Lean_Elab_PreDefinition_WF_Preprocess_1389474921____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(39, 210, 123, 148, 208, 214, 165, 77)}};
static const lean_object* l___private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_Elab_WF_initFn___closed__1_00___x40_Lean_Elab_PreDefinition_WF_Preprocess_1389474921____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_Elab_WF_initFn___closed__1_00___x40_Lean_Elab_PreDefinition_WF_Preprocess_1389474921____hygCtx___hyg_2__value;
static const lean_string_object l___private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_Elab_WF_initFn___closed__2_00___x40_Lean_Elab_PreDefinition_WF_Preprocess_1389474921____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 164, .m_capacity = 164, .m_length = 163, .m_data = "simp lemma used in the preprocessing of well-founded recursive function definitions, in particular to add additional hypotheses to the context. Also see `wfParam`."};
static const lean_object* l___private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_Elab_WF_initFn___closed__2_00___x40_Lean_Elab_PreDefinition_WF_Preprocess_1389474921____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_Elab_WF_initFn___closed__2_00___x40_Lean_Elab_PreDefinition_WF_Preprocess_1389474921____hygCtx___hyg_2__value;
static const lean_string_object l___private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_Elab_WF_initFn___closed__3_00___x40_Lean_Elab_PreDefinition_WF_Preprocess_1389474921____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Elab"};
static const lean_object* l___private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_Elab_WF_initFn___closed__3_00___x40_Lean_Elab_PreDefinition_WF_Preprocess_1389474921____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_Elab_WF_initFn___closed__3_00___x40_Lean_Elab_PreDefinition_WF_Preprocess_1389474921____hygCtx___hyg_2__value;
static const lean_string_object l___private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_Elab_WF_initFn___closed__4_00___x40_Lean_Elab_PreDefinition_WF_Preprocess_1389474921____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "WF"};
static const lean_object* l___private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_Elab_WF_initFn___closed__4_00___x40_Lean_Elab_PreDefinition_WF_Preprocess_1389474921____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_Elab_WF_initFn___closed__4_00___x40_Lean_Elab_PreDefinition_WF_Preprocess_1389474921____hygCtx___hyg_2__value;
static const lean_string_object l___private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_Elab_WF_initFn___closed__5_00___x40_Lean_Elab_PreDefinition_WF_Preprocess_1389474921____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 26, .m_capacity = 26, .m_length = 25, .m_data = "wfPreprocessSimpExtension"};
static const lean_object* l___private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_Elab_WF_initFn___closed__5_00___x40_Lean_Elab_PreDefinition_WF_Preprocess_1389474921____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_Elab_WF_initFn___closed__5_00___x40_Lean_Elab_PreDefinition_WF_Preprocess_1389474921____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_Elab_WF_initFn___closed__6_00___x40_Lean_Elab_PreDefinition_WF_Preprocess_1389474921____hygCtx___hyg_2__value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_initFn___closed__5_00___x40_Lean_Elab_PreDefinition_WF_Preprocess_4121217895____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_Elab_WF_initFn___closed__6_00___x40_Lean_Elab_PreDefinition_WF_Preprocess_1389474921____hygCtx___hyg_2__value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_Elab_WF_initFn___closed__6_00___x40_Lean_Elab_PreDefinition_WF_Preprocess_1389474921____hygCtx___hyg_2__value_aux_0),((lean_object*)&l___private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_Elab_WF_initFn___closed__3_00___x40_Lean_Elab_PreDefinition_WF_Preprocess_1389474921____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(52, 247, 248, 201, 92, 23, 188, 159)}};
static const lean_ctor_object l___private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_Elab_WF_initFn___closed__6_00___x40_Lean_Elab_PreDefinition_WF_Preprocess_1389474921____hygCtx___hyg_2__value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_Elab_WF_initFn___closed__6_00___x40_Lean_Elab_PreDefinition_WF_Preprocess_1389474921____hygCtx___hyg_2__value_aux_1),((lean_object*)&l___private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_Elab_WF_initFn___closed__4_00___x40_Lean_Elab_PreDefinition_WF_Preprocess_1389474921____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(24, 25, 43, 203, 194, 237, 195, 214)}};
static const lean_ctor_object l___private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_Elab_WF_initFn___closed__6_00___x40_Lean_Elab_PreDefinition_WF_Preprocess_1389474921____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_Elab_WF_initFn___closed__6_00___x40_Lean_Elab_PreDefinition_WF_Preprocess_1389474921____hygCtx___hyg_2__value_aux_2),((lean_object*)&l___private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_Elab_WF_initFn___closed__5_00___x40_Lean_Elab_PreDefinition_WF_Preprocess_1389474921____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(239, 145, 22, 80, 3, 32, 9, 26)}};
static const lean_object* l___private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_Elab_WF_initFn___closed__6_00___x40_Lean_Elab_PreDefinition_WF_Preprocess_1389474921____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_Elab_WF_initFn___closed__6_00___x40_Lean_Elab_PreDefinition_WF_Preprocess_1389474921____hygCtx___hyg_2__value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_Elab_WF_initFn_00___x40_Lean_Elab_PreDefinition_WF_Preprocess_1389474921____hygCtx___hyg_2_();
LEAN_EXPORT lean_object* l___private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_Elab_WF_initFn_00___x40_Lean_Elab_PreDefinition_WF_Preprocess_1389474921____hygCtx___hyg_2____boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_WF_wfPreprocessSimpExtension;
static lean_once_cell_t l___private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_Elab_WF_getSimpContext___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_Elab_WF_getSimpContext___redArg___closed__0;
static lean_once_cell_t l___private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_Elab_WF_getSimpContext___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_Elab_WF_getSimpContext___redArg___closed__1;
static lean_once_cell_t l___private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_Elab_WF_getSimpContext___redArg___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_Elab_WF_getSimpContext___redArg___closed__2;
static lean_once_cell_t l___private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_Elab_WF_getSimpContext___redArg___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_Elab_WF_getSimpContext___redArg___closed__3;
static lean_once_cell_t l___private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_Elab_WF_getSimpContext___redArg___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_Elab_WF_getSimpContext___redArg___closed__4;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_Elab_WF_getSimpContext___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_Elab_WF_getSimpContext___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_Elab_WF_getSimpContext(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_Elab_WF_getSimpContext___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Elab_WF_isWfParam_x3f___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "wfParam"};
static const lean_object* l_Lean_Elab_WF_isWfParam_x3f___closed__0 = (const lean_object*)&l_Lean_Elab_WF_isWfParam_x3f___closed__0_value;
static const lean_ctor_object l_Lean_Elab_WF_isWfParam_x3f___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Elab_WF_isWfParam_x3f___closed__0_value),LEAN_SCALAR_PTR_LITERAL(164, 61, 210, 169, 58, 176, 246, 156)}};
static const lean_object* l_Lean_Elab_WF_isWfParam_x3f___closed__1 = (const lean_object*)&l_Lean_Elab_WF_isWfParam_x3f___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Elab_WF_isWfParam_x3f(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_WF_isWfParam_x3f___boxed(lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_WF_mkWfParam(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_WF_mkWfParam___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_isProjectionFn___at___00Lean_Elab_WF_paramProj_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_isProjectionFn___at___00Lean_Elab_WF_paramProj_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_isProjectionFn___at___00Lean_Elab_WF_paramProj_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_isProjectionFn___at___00Lean_Elab_WF_paramProj_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_ctor_object l_Lean_Elab_WF_paramProj___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 2}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l_Lean_Elab_WF_paramProj___closed__0 = (const lean_object*)&l_Lean_Elab_WF_paramProj___closed__0_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_WF_paramProj(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_WF_paramProj___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Elab_PreDefinition_WF_Preprocess_0____regBuiltin_Lean_Elab_WF_paramProj_declare__28___closed__0_00___x40_Lean_Elab_PreDefinition_WF_Preprocess_3392239133____hygCtx___hyg_10__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "paramProj"};
static const lean_object* l___private_Lean_Elab_PreDefinition_WF_Preprocess_0____regBuiltin_Lean_Elab_WF_paramProj_declare__28___closed__0_00___x40_Lean_Elab_PreDefinition_WF_Preprocess_3392239133____hygCtx___hyg_10_ = (const lean_object*)&l___private_Lean_Elab_PreDefinition_WF_Preprocess_0____regBuiltin_Lean_Elab_WF_paramProj_declare__28___closed__0_00___x40_Lean_Elab_PreDefinition_WF_Preprocess_3392239133____hygCtx___hyg_10__value;
static const lean_ctor_object l___private_Lean_Elab_PreDefinition_WF_Preprocess_0____regBuiltin_Lean_Elab_WF_paramProj_declare__28___closed__1_00___x40_Lean_Elab_PreDefinition_WF_Preprocess_3392239133____hygCtx___hyg_10__value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_initFn___closed__5_00___x40_Lean_Elab_PreDefinition_WF_Preprocess_4121217895____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Elab_PreDefinition_WF_Preprocess_0____regBuiltin_Lean_Elab_WF_paramProj_declare__28___closed__1_00___x40_Lean_Elab_PreDefinition_WF_Preprocess_3392239133____hygCtx___hyg_10__value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_PreDefinition_WF_Preprocess_0____regBuiltin_Lean_Elab_WF_paramProj_declare__28___closed__1_00___x40_Lean_Elab_PreDefinition_WF_Preprocess_3392239133____hygCtx___hyg_10__value_aux_0),((lean_object*)&l___private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_Elab_WF_initFn___closed__3_00___x40_Lean_Elab_PreDefinition_WF_Preprocess_1389474921____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(52, 247, 248, 201, 92, 23, 188, 159)}};
static const lean_ctor_object l___private_Lean_Elab_PreDefinition_WF_Preprocess_0____regBuiltin_Lean_Elab_WF_paramProj_declare__28___closed__1_00___x40_Lean_Elab_PreDefinition_WF_Preprocess_3392239133____hygCtx___hyg_10__value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_PreDefinition_WF_Preprocess_0____regBuiltin_Lean_Elab_WF_paramProj_declare__28___closed__1_00___x40_Lean_Elab_PreDefinition_WF_Preprocess_3392239133____hygCtx___hyg_10__value_aux_1),((lean_object*)&l___private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_Elab_WF_initFn___closed__4_00___x40_Lean_Elab_PreDefinition_WF_Preprocess_1389474921____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(24, 25, 43, 203, 194, 237, 195, 214)}};
static const lean_ctor_object l___private_Lean_Elab_PreDefinition_WF_Preprocess_0____regBuiltin_Lean_Elab_WF_paramProj_declare__28___closed__1_00___x40_Lean_Elab_PreDefinition_WF_Preprocess_3392239133____hygCtx___hyg_10__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_PreDefinition_WF_Preprocess_0____regBuiltin_Lean_Elab_WF_paramProj_declare__28___closed__1_00___x40_Lean_Elab_PreDefinition_WF_Preprocess_3392239133____hygCtx___hyg_10__value_aux_2),((lean_object*)&l___private_Lean_Elab_PreDefinition_WF_Preprocess_0____regBuiltin_Lean_Elab_WF_paramProj_declare__28___closed__0_00___x40_Lean_Elab_PreDefinition_WF_Preprocess_3392239133____hygCtx___hyg_10__value),LEAN_SCALAR_PTR_LITERAL(185, 166, 16, 253, 90, 4, 64, 220)}};
static const lean_object* l___private_Lean_Elab_PreDefinition_WF_Preprocess_0____regBuiltin_Lean_Elab_WF_paramProj_declare__28___closed__1_00___x40_Lean_Elab_PreDefinition_WF_Preprocess_3392239133____hygCtx___hyg_10_ = (const lean_object*)&l___private_Lean_Elab_PreDefinition_WF_Preprocess_0____regBuiltin_Lean_Elab_WF_paramProj_declare__28___closed__1_00___x40_Lean_Elab_PreDefinition_WF_Preprocess_3392239133____hygCtx___hyg_10__value;
static const lean_array_object l___private_Lean_Elab_PreDefinition_WF_Preprocess_0____regBuiltin_Lean_Elab_WF_paramProj_declare__28___closed__2_00___x40_Lean_Elab_PreDefinition_WF_Preprocess_3392239133____hygCtx___hyg_10__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*1, .m_other = 0, .m_tag = 246}, .m_size = 1, .m_capacity = 1, .m_data = {((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l___private_Lean_Elab_PreDefinition_WF_Preprocess_0____regBuiltin_Lean_Elab_WF_paramProj_declare__28___closed__2_00___x40_Lean_Elab_PreDefinition_WF_Preprocess_3392239133____hygCtx___hyg_10_ = (const lean_object*)&l___private_Lean_Elab_PreDefinition_WF_Preprocess_0____regBuiltin_Lean_Elab_WF_paramProj_declare__28___closed__2_00___x40_Lean_Elab_PreDefinition_WF_Preprocess_3392239133____hygCtx___hyg_10__value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_PreDefinition_WF_Preprocess_0____regBuiltin_Lean_Elab_WF_paramProj_declare__28_00___x40_Lean_Elab_PreDefinition_WF_Preprocess_3392239133____hygCtx___hyg_10_();
LEAN_EXPORT lean_object* l___private_Lean_Elab_PreDefinition_WF_Preprocess_0____regBuiltin_Lean_Elab_WF_paramProj_declare__28_00___x40_Lean_Elab_PreDefinition_WF_Preprocess_3392239133____hygCtx___hyg_10____boxed(lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_lambdaTelescope___at___00Lean_Elab_WF_paramMatcher_spec__1___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_lambdaTelescope___at___00Lean_Elab_WF_paramMatcher_spec__1___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_lambdaTelescope___at___00Lean_Elab_WF_paramMatcher_spec__1___redArg(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_lambdaTelescope___at___00Lean_Elab_WF_paramMatcher_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_lambdaTelescope___at___00Lean_Elab_WF_paramMatcher_spec__1(lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_lambdaTelescope___at___00Lean_Elab_WF_paramMatcher_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_WF_paramMatcher_spec__4(size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_WF_paramMatcher_spec__4___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_WF_paramMatcher_spec__2_spec__2_spec__3_spec__9_spec__11_spec__13_spec__15_spec__16(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_WF_paramMatcher_spec__2_spec__2_spec__3_spec__9_spec__11_spec__13_spec__15_spec__16___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_WF_paramMatcher_spec__2_spec__2_spec__3_spec__9_spec__11_spec__13_spec__15___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_WF_paramMatcher_spec__2_spec__2_spec__3_spec__9_spec__11_spec__13_spec__15___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_WF_paramMatcher_spec__2_spec__2_spec__3_spec__9_spec__11_spec__13___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_WF_paramMatcher_spec__2_spec__2_spec__3_spec__9_spec__11_spec__13___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_WF_paramMatcher_spec__2_spec__2_spec__3_spec__9_spec__11_spec__12_spec__13___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_WF_paramMatcher_spec__2_spec__2_spec__3_spec__9_spec__11_spec__12_spec__13___redArg___closed__0;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_WF_paramMatcher_spec__2_spec__2_spec__3_spec__9_spec__11_spec__12_spec__13___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_WF_paramMatcher_spec__2_spec__2_spec__3_spec__9_spec__11_spec__12_spec__13___redArg___closed__1;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_WF_paramMatcher_spec__2_spec__2_spec__3_spec__9_spec__11_spec__12_spec__13___redArg___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_WF_paramMatcher_spec__2_spec__2_spec__3_spec__9_spec__11_spec__12_spec__13___redArg___closed__2;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_WF_paramMatcher_spec__2_spec__2_spec__3_spec__9_spec__11_spec__12_spec__13___redArg___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_WF_paramMatcher_spec__2_spec__2_spec__3_spec__9_spec__11_spec__12_spec__13___redArg___closed__3;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_WF_paramMatcher_spec__2_spec__2_spec__3_spec__9_spec__11_spec__12_spec__13___redArg___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_WF_paramMatcher_spec__2_spec__2_spec__3_spec__9_spec__11_spec__12_spec__13___redArg___closed__4;
static const lean_string_object l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_WF_paramMatcher_spec__2_spec__2_spec__3_spec__9_spec__11_spec__12_spec__13___redArg___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 24, .m_capacity = 24, .m_length = 23, .m_data = "A private declaration `"};
static const lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_WF_paramMatcher_spec__2_spec__2_spec__3_spec__9_spec__11_spec__12_spec__13___redArg___closed__5 = (const lean_object*)&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_WF_paramMatcher_spec__2_spec__2_spec__3_spec__9_spec__11_spec__12_spec__13___redArg___closed__5_value;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_WF_paramMatcher_spec__2_spec__2_spec__3_spec__9_spec__11_spec__12_spec__13___redArg___closed__6_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_WF_paramMatcher_spec__2_spec__2_spec__3_spec__9_spec__11_spec__12_spec__13___redArg___closed__6;
static const lean_string_object l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_WF_paramMatcher_spec__2_spec__2_spec__3_spec__9_spec__11_spec__12_spec__13___redArg___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 79, .m_capacity = 79, .m_length = 78, .m_data = "` (from the current module) exists but would need to be public to access here."};
static const lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_WF_paramMatcher_spec__2_spec__2_spec__3_spec__9_spec__11_spec__12_spec__13___redArg___closed__7 = (const lean_object*)&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_WF_paramMatcher_spec__2_spec__2_spec__3_spec__9_spec__11_spec__12_spec__13___redArg___closed__7_value;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_WF_paramMatcher_spec__2_spec__2_spec__3_spec__9_spec__11_spec__12_spec__13___redArg___closed__8_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_WF_paramMatcher_spec__2_spec__2_spec__3_spec__9_spec__11_spec__12_spec__13___redArg___closed__8;
static const lean_string_object l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_WF_paramMatcher_spec__2_spec__2_spec__3_spec__9_spec__11_spec__12_spec__13___redArg___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 23, .m_capacity = 23, .m_length = 22, .m_data = "A public declaration `"};
static const lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_WF_paramMatcher_spec__2_spec__2_spec__3_spec__9_spec__11_spec__12_spec__13___redArg___closed__9 = (const lean_object*)&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_WF_paramMatcher_spec__2_spec__2_spec__3_spec__9_spec__11_spec__12_spec__13___redArg___closed__9_value;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_WF_paramMatcher_spec__2_spec__2_spec__3_spec__9_spec__11_spec__12_spec__13___redArg___closed__10_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_WF_paramMatcher_spec__2_spec__2_spec__3_spec__9_spec__11_spec__12_spec__13___redArg___closed__10;
static const lean_string_object l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_WF_paramMatcher_spec__2_spec__2_spec__3_spec__9_spec__11_spec__12_spec__13___redArg___closed__11_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 68, .m_capacity = 68, .m_length = 67, .m_data = "` exists but is imported privately; consider adding `public import "};
static const lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_WF_paramMatcher_spec__2_spec__2_spec__3_spec__9_spec__11_spec__12_spec__13___redArg___closed__11 = (const lean_object*)&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_WF_paramMatcher_spec__2_spec__2_spec__3_spec__9_spec__11_spec__12_spec__13___redArg___closed__11_value;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_WF_paramMatcher_spec__2_spec__2_spec__3_spec__9_spec__11_spec__12_spec__13___redArg___closed__12_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_WF_paramMatcher_spec__2_spec__2_spec__3_spec__9_spec__11_spec__12_spec__13___redArg___closed__12;
static const lean_string_object l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_WF_paramMatcher_spec__2_spec__2_spec__3_spec__9_spec__11_spec__12_spec__13___redArg___closed__13_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "`."};
static const lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_WF_paramMatcher_spec__2_spec__2_spec__3_spec__9_spec__11_spec__12_spec__13___redArg___closed__13 = (const lean_object*)&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_WF_paramMatcher_spec__2_spec__2_spec__3_spec__9_spec__11_spec__12_spec__13___redArg___closed__13_value;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_WF_paramMatcher_spec__2_spec__2_spec__3_spec__9_spec__11_spec__12_spec__13___redArg___closed__14_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_WF_paramMatcher_spec__2_spec__2_spec__3_spec__9_spec__11_spec__12_spec__13___redArg___closed__14;
static const lean_string_object l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_WF_paramMatcher_spec__2_spec__2_spec__3_spec__9_spec__11_spec__12_spec__13___redArg___closed__15_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 16, .m_capacity = 16, .m_length = 15, .m_data = "A declaration `"};
static const lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_WF_paramMatcher_spec__2_spec__2_spec__3_spec__9_spec__11_spec__12_spec__13___redArg___closed__15 = (const lean_object*)&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_WF_paramMatcher_spec__2_spec__2_spec__3_spec__9_spec__11_spec__12_spec__13___redArg___closed__15_value;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_WF_paramMatcher_spec__2_spec__2_spec__3_spec__9_spec__11_spec__12_spec__13___redArg___closed__16_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_WF_paramMatcher_spec__2_spec__2_spec__3_spec__9_spec__11_spec__12_spec__13___redArg___closed__16;
static const lean_string_object l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_WF_paramMatcher_spec__2_spec__2_spec__3_spec__9_spec__11_spec__12_spec__13___redArg___closed__17_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 35, .m_capacity = 35, .m_length = 34, .m_data = "` exists in the private scope of `"};
static const lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_WF_paramMatcher_spec__2_spec__2_spec__3_spec__9_spec__11_spec__12_spec__13___redArg___closed__17 = (const lean_object*)&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_WF_paramMatcher_spec__2_spec__2_spec__3_spec__9_spec__11_spec__12_spec__13___redArg___closed__17_value;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_WF_paramMatcher_spec__2_spec__2_spec__3_spec__9_spec__11_spec__12_spec__13___redArg___closed__18_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_WF_paramMatcher_spec__2_spec__2_spec__3_spec__9_spec__11_spec__12_spec__13___redArg___closed__18;
static const lean_string_object l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_WF_paramMatcher_spec__2_spec__2_spec__3_spec__9_spec__11_spec__12_spec__13___redArg___closed__19_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 56, .m_capacity = 56, .m_length = 55, .m_data = "`, which is accessible here through `import all`, but `"};
static const lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_WF_paramMatcher_spec__2_spec__2_spec__3_spec__9_spec__11_spec__12_spec__13___redArg___closed__19 = (const lean_object*)&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_WF_paramMatcher_spec__2_spec__2_spec__3_spec__9_spec__11_spec__12_spec__13___redArg___closed__19_value;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_WF_paramMatcher_spec__2_spec__2_spec__3_spec__9_spec__11_spec__12_spec__13___redArg___closed__20_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_WF_paramMatcher_spec__2_spec__2_spec__3_spec__9_spec__11_spec__12_spec__13___redArg___closed__20;
static const lean_string_object l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_WF_paramMatcher_spec__2_spec__2_spec__3_spec__9_spec__11_spec__12_spec__13___redArg___closed__21_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 66, .m_capacity = 66, .m_length = 65, .m_data = "` does not export it, so it cannot be accessed in a public scope."};
static const lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_WF_paramMatcher_spec__2_spec__2_spec__3_spec__9_spec__11_spec__12_spec__13___redArg___closed__21 = (const lean_object*)&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_WF_paramMatcher_spec__2_spec__2_spec__3_spec__9_spec__11_spec__12_spec__13___redArg___closed__21_value;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_WF_paramMatcher_spec__2_spec__2_spec__3_spec__9_spec__11_spec__12_spec__13___redArg___closed__22_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_WF_paramMatcher_spec__2_spec__2_spec__3_spec__9_spec__11_spec__12_spec__13___redArg___closed__22;
static const lean_string_object l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_WF_paramMatcher_spec__2_spec__2_spec__3_spec__9_spec__11_spec__12_spec__13___redArg___closed__23_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "` (from `"};
static const lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_WF_paramMatcher_spec__2_spec__2_spec__3_spec__9_spec__11_spec__12_spec__13___redArg___closed__23 = (const lean_object*)&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_WF_paramMatcher_spec__2_spec__2_spec__3_spec__9_spec__11_spec__12_spec__13___redArg___closed__23_value;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_WF_paramMatcher_spec__2_spec__2_spec__3_spec__9_spec__11_spec__12_spec__13___redArg___closed__24_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_WF_paramMatcher_spec__2_spec__2_spec__3_spec__9_spec__11_spec__12_spec__13___redArg___closed__24;
static const lean_string_object l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_WF_paramMatcher_spec__2_spec__2_spec__3_spec__9_spec__11_spec__12_spec__13___redArg___closed__25_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 54, .m_capacity = 54, .m_length = 53, .m_data = "`) exists but would need to be public to access here."};
static const lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_WF_paramMatcher_spec__2_spec__2_spec__3_spec__9_spec__11_spec__12_spec__13___redArg___closed__25 = (const lean_object*)&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_WF_paramMatcher_spec__2_spec__2_spec__3_spec__9_spec__11_spec__12_spec__13___redArg___closed__25_value;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_WF_paramMatcher_spec__2_spec__2_spec__3_spec__9_spec__11_spec__12_spec__13___redArg___closed__26_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_WF_paramMatcher_spec__2_spec__2_spec__3_spec__9_spec__11_spec__12_spec__13___redArg___closed__26;
LEAN_EXPORT struct lean_results_1 l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_WF_paramMatcher_spec__2_spec__2_spec__3_spec__9_spec__11_spec__12_spec__13___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_WF_paramMatcher_spec__2_spec__2_spec__3_spec__9_spec__11_spec__12_spec__13___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_WF_paramMatcher_spec__2_spec__2_spec__3_spec__9_spec__11_spec__12(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_WF_paramMatcher_spec__2_spec__2_spec__3_spec__9_spec__11_spec__12___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_WF_paramMatcher_spec__2_spec__2_spec__3_spec__9_spec__11___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_WF_paramMatcher_spec__2_spec__2_spec__3_spec__9_spec__11___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_WF_paramMatcher_spec__2_spec__2_spec__3_spec__9___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 19, .m_capacity = 19, .m_length = 18, .m_data = "Unknown constant `"};
static const lean_object* l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_WF_paramMatcher_spec__2_spec__2_spec__3_spec__9___redArg___closed__0 = (const lean_object*)&l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_WF_paramMatcher_spec__2_spec__2_spec__3_spec__9___redArg___closed__0_value;
static lean_once_cell_t l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_WF_paramMatcher_spec__2_spec__2_spec__3_spec__9___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_WF_paramMatcher_spec__2_spec__2_spec__3_spec__9___redArg___closed__1;
static const lean_string_object l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_WF_paramMatcher_spec__2_spec__2_spec__3_spec__9___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "`"};
static const lean_object* l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_WF_paramMatcher_spec__2_spec__2_spec__3_spec__9___redArg___closed__2 = (const lean_object*)&l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_WF_paramMatcher_spec__2_spec__2_spec__3_spec__9___redArg___closed__2_value;
static lean_once_cell_t l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_WF_paramMatcher_spec__2_spec__2_spec__3_spec__9___redArg___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_WF_paramMatcher_spec__2_spec__2_spec__3_spec__9___redArg___closed__3;
LEAN_EXPORT struct lean_results_1 l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_WF_paramMatcher_spec__2_spec__2_spec__3_spec__9___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_WF_paramMatcher_spec__2_spec__2_spec__3_spec__9___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_WF_paramMatcher_spec__2_spec__2_spec__3___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_WF_paramMatcher_spec__2_spec__2_spec__3___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_WF_paramMatcher_spec__2_spec__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_WF_paramMatcher_spec__2_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_panic___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_WF_paramMatcher_spec__2_spec__3___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_panic___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_WF_paramMatcher_spec__2_spec__3___closed__0;
static const lean_closure_object l_panic___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_WF_paramMatcher_spec__2_spec__3___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Core_instMonadCoreM___lam__0___boxed, .m_arity = 5, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_panic___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_WF_paramMatcher_spec__2_spec__3___closed__1 = (const lean_object*)&l_panic___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_WF_paramMatcher_spec__2_spec__3___closed__1_value;
static const lean_closure_object l_panic___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_WF_paramMatcher_spec__2_spec__3___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Core_instMonadCoreM___lam__1___boxed, .m_arity = 7, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_panic___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_WF_paramMatcher_spec__2_spec__3___closed__2 = (const lean_object*)&l_panic___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_WF_paramMatcher_spec__2_spec__3___closed__2_value;
static const lean_closure_object l_panic___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_WF_paramMatcher_spec__2_spec__3___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Meta_instMonadMetaM___lam__0___boxed, .m_arity = 7, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_panic___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_WF_paramMatcher_spec__2_spec__3___closed__3 = (const lean_object*)&l_panic___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_WF_paramMatcher_spec__2_spec__3___closed__3_value;
static const lean_closure_object l_panic___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_WF_paramMatcher_spec__2_spec__3___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Meta_instMonadMetaM___lam__1___boxed, .m_arity = 9, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_panic___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_WF_paramMatcher_spec__2_spec__3___closed__4 = (const lean_object*)&l_panic___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_WF_paramMatcher_spec__2_spec__3___closed__4_value;
LEAN_EXPORT struct lean_results_1 l_panic___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_WF_paramMatcher_spec__2_spec__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_panic___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_WF_paramMatcher_spec__2_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_WF_paramMatcher_spec__2_spec__5___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 33, .m_capacity = 33, .m_length = 32, .m_data = "Lean.Meta.Match.MatcherApp.Basic"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_WF_paramMatcher_spec__2_spec__5___closed__0 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_WF_paramMatcher_spec__2_spec__5___closed__0_value;
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_WF_paramMatcher_spec__2_spec__5___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 27, .m_capacity = 27, .m_length = 26, .m_data = "Lean.Meta.matchMatcherApp\?"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_WF_paramMatcher_spec__2_spec__5___closed__1 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_WF_paramMatcher_spec__2_spec__5___closed__1_value;
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_WF_paramMatcher_spec__2_spec__5___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 21, .m_capacity = 21, .m_length = 20, .m_data = "expected constructor"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_WF_paramMatcher_spec__2_spec__5___closed__2 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_WF_paramMatcher_spec__2_spec__5___closed__2_value;
static lean_once_cell_t l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_WF_paramMatcher_spec__2_spec__5___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_WF_paramMatcher_spec__2_spec__5___closed__3;
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_WF_paramMatcher_spec__2_spec__5(size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_WF_paramMatcher_spec__2_spec__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_getMatcherInfo_x3f___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_WF_paramMatcher_spec__2_spec__4___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_getMatcherInfo_x3f___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_WF_paramMatcher_spec__2_spec__4___redArg___boxed(lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_WF_paramMatcher_spec__2___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_WF_paramMatcher_spec__2___closed__0;
static lean_once_cell_t l_Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_WF_paramMatcher_spec__2___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_WF_paramMatcher_spec__2___closed__1;
static const lean_ctor_object l_Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_WF_paramMatcher_spec__2___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l_Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_WF_paramMatcher_spec__2___closed__2 = (const lean_object*)&l_Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_WF_paramMatcher_spec__2___closed__2_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_WF_paramMatcher_spec__2(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_WF_paramMatcher_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_WF_paramMatcher_spec__0___redArg(size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_WF_paramMatcher_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_WF_paramMatcher_spec__5___lam__0(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_WF_paramMatcher_spec__5___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_WF_paramMatcher_spec__5(size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_WF_paramMatcher_spec__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_Elab_WF_paramMatcher_spec__3(lean_object*, size_t, size_t);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_Elab_WF_paramMatcher_spec__3___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_WF_paramMatcher(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_WF_paramMatcher___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_WF_paramMatcher_spec__0(size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_WF_paramMatcher_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_getMatcherInfo_x3f___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_WF_paramMatcher_spec__2_spec__4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_getMatcherInfo_x3f___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_WF_paramMatcher_spec__2_spec__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_WF_paramMatcher_spec__2_spec__2_spec__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_WF_paramMatcher_spec__2_spec__2_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_WF_paramMatcher_spec__2_spec__2_spec__3_spec__9(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_WF_paramMatcher_spec__2_spec__2_spec__3_spec__9___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_WF_paramMatcher_spec__2_spec__2_spec__3_spec__9_spec__11(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_WF_paramMatcher_spec__2_spec__2_spec__3_spec__9_spec__11___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_WF_paramMatcher_spec__2_spec__2_spec__3_spec__9_spec__11_spec__12_spec__13(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_WF_paramMatcher_spec__2_spec__2_spec__3_spec__9_spec__11_spec__12_spec__13___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_WF_paramMatcher_spec__2_spec__2_spec__3_spec__9_spec__11_spec__13(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_WF_paramMatcher_spec__2_spec__2_spec__3_spec__9_spec__11_spec__13___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_WF_paramMatcher_spec__2_spec__2_spec__3_spec__9_spec__11_spec__13_spec__15(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_WF_paramMatcher_spec__2_spec__2_spec__3_spec__9_spec__11_spec__13_spec__15___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Elab_PreDefinition_WF_Preprocess_0____regBuiltin_Lean_Elab_WF_paramMatcher_declare__33___closed__0_00___x40_Lean_Elab_PreDefinition_WF_Preprocess_2646010003____hygCtx___hyg_10__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 13, .m_capacity = 13, .m_length = 12, .m_data = "paramMatcher"};
static const lean_object* l___private_Lean_Elab_PreDefinition_WF_Preprocess_0____regBuiltin_Lean_Elab_WF_paramMatcher_declare__33___closed__0_00___x40_Lean_Elab_PreDefinition_WF_Preprocess_2646010003____hygCtx___hyg_10_ = (const lean_object*)&l___private_Lean_Elab_PreDefinition_WF_Preprocess_0____regBuiltin_Lean_Elab_WF_paramMatcher_declare__33___closed__0_00___x40_Lean_Elab_PreDefinition_WF_Preprocess_2646010003____hygCtx___hyg_10__value;
static const lean_ctor_object l___private_Lean_Elab_PreDefinition_WF_Preprocess_0____regBuiltin_Lean_Elab_WF_paramMatcher_declare__33___closed__1_00___x40_Lean_Elab_PreDefinition_WF_Preprocess_2646010003____hygCtx___hyg_10__value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_initFn___closed__5_00___x40_Lean_Elab_PreDefinition_WF_Preprocess_4121217895____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Elab_PreDefinition_WF_Preprocess_0____regBuiltin_Lean_Elab_WF_paramMatcher_declare__33___closed__1_00___x40_Lean_Elab_PreDefinition_WF_Preprocess_2646010003____hygCtx___hyg_10__value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_PreDefinition_WF_Preprocess_0____regBuiltin_Lean_Elab_WF_paramMatcher_declare__33___closed__1_00___x40_Lean_Elab_PreDefinition_WF_Preprocess_2646010003____hygCtx___hyg_10__value_aux_0),((lean_object*)&l___private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_Elab_WF_initFn___closed__3_00___x40_Lean_Elab_PreDefinition_WF_Preprocess_1389474921____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(52, 247, 248, 201, 92, 23, 188, 159)}};
static const lean_ctor_object l___private_Lean_Elab_PreDefinition_WF_Preprocess_0____regBuiltin_Lean_Elab_WF_paramMatcher_declare__33___closed__1_00___x40_Lean_Elab_PreDefinition_WF_Preprocess_2646010003____hygCtx___hyg_10__value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_PreDefinition_WF_Preprocess_0____regBuiltin_Lean_Elab_WF_paramMatcher_declare__33___closed__1_00___x40_Lean_Elab_PreDefinition_WF_Preprocess_2646010003____hygCtx___hyg_10__value_aux_1),((lean_object*)&l___private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_Elab_WF_initFn___closed__4_00___x40_Lean_Elab_PreDefinition_WF_Preprocess_1389474921____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(24, 25, 43, 203, 194, 237, 195, 214)}};
static const lean_ctor_object l___private_Lean_Elab_PreDefinition_WF_Preprocess_0____regBuiltin_Lean_Elab_WF_paramMatcher_declare__33___closed__1_00___x40_Lean_Elab_PreDefinition_WF_Preprocess_2646010003____hygCtx___hyg_10__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_PreDefinition_WF_Preprocess_0____regBuiltin_Lean_Elab_WF_paramMatcher_declare__33___closed__1_00___x40_Lean_Elab_PreDefinition_WF_Preprocess_2646010003____hygCtx___hyg_10__value_aux_2),((lean_object*)&l___private_Lean_Elab_PreDefinition_WF_Preprocess_0____regBuiltin_Lean_Elab_WF_paramMatcher_declare__33___closed__0_00___x40_Lean_Elab_PreDefinition_WF_Preprocess_2646010003____hygCtx___hyg_10__value),LEAN_SCALAR_PTR_LITERAL(136, 249, 169, 242, 162, 242, 251, 234)}};
static const lean_object* l___private_Lean_Elab_PreDefinition_WF_Preprocess_0____regBuiltin_Lean_Elab_WF_paramMatcher_declare__33___closed__1_00___x40_Lean_Elab_PreDefinition_WF_Preprocess_2646010003____hygCtx___hyg_10_ = (const lean_object*)&l___private_Lean_Elab_PreDefinition_WF_Preprocess_0____regBuiltin_Lean_Elab_WF_paramMatcher_declare__33___closed__1_00___x40_Lean_Elab_PreDefinition_WF_Preprocess_2646010003____hygCtx___hyg_10__value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_PreDefinition_WF_Preprocess_0____regBuiltin_Lean_Elab_WF_paramMatcher_declare__33_00___x40_Lean_Elab_PreDefinition_WF_Preprocess_2646010003____hygCtx___hyg_10_();
LEAN_EXPORT lean_object* l___private_Lean_Elab_PreDefinition_WF_Preprocess_0____regBuiltin_Lean_Elab_WF_paramMatcher_declare__33_00___x40_Lean_Elab_PreDefinition_WF_Preprocess_2646010003____hygCtx___hyg_10____boxed(lean_object*);
LEAN_EXPORT uint8_t l___private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_Elab_WF_anyLetValueIsWfParam(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_Elab_WF_anyLetValueIsWfParam___boxed(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_Elab_WF_numLetsWithValueNotIsWfParam(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_Elab_WF_numLetsWithValueNotIsWfParam___boxed(lean_object*, lean_object*);
static const lean_closure_object l_panic___at___00__private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_Elab_WF_processParamLet_spec__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Meta_instInhabitedMetaM___redArg___lam__0___boxed, .m_arity = 5, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_panic___at___00__private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_Elab_WF_processParamLet_spec__0___closed__0 = (const lean_object*)&l_panic___at___00__private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_Elab_WF_processParamLet_spec__0___closed__0_value;
LEAN_EXPORT struct lean_results_1 l_panic___at___00__private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_Elab_WF_processParamLet_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_panic___at___00__private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_Elab_WF_processParamLet_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_letBoundedTelescope___at___00__private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_Elab_WF_processParamLet_spec__1___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_letBoundedTelescope___at___00__private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_Elab_WF_processParamLet_spec__1___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_letBoundedTelescope___at___00__private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_Elab_WF_processParamLet_spec__1___redArg(lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_letBoundedTelescope___at___00__private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_Elab_WF_processParamLet_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_letBoundedTelescope___at___00__private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_Elab_WF_processParamLet_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_letBoundedTelescope___at___00__private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_Elab_WF_processParamLet_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l___private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_Elab_WF_processParamLet___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_Elab_WF_processParamLet___closed__0;
static const lean_string_object l___private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_Elab_WF_processParamLet___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 36, .m_capacity = 36, .m_length = 35, .m_data = "assertion violation: num > 0\n      "};
static const lean_object* l___private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_Elab_WF_processParamLet___closed__3 = (const lean_object*)&l___private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_Elab_WF_processParamLet___closed__3_value;
static const lean_string_object l___private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_Elab_WF_processParamLet___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 78, .m_capacity = 78, .m_length = 77, .m_data = "_private.Lean.Elab.PreDefinition.WF.Preprocess.0.Lean.Elab.WF.processParamLet"};
static const lean_object* l___private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_Elab_WF_processParamLet___closed__2 = (const lean_object*)&l___private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_Elab_WF_processParamLet___closed__2_value;
static const lean_string_object l___private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_Elab_WF_processParamLet___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 38, .m_capacity = 38, .m_length = 37, .m_data = "Lean.Elab.PreDefinition.WF.Preprocess"};
static const lean_object* l___private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_Elab_WF_processParamLet___closed__1 = (const lean_object*)&l___private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_Elab_WF_processParamLet___closed__1_value;
static lean_once_cell_t l___private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_Elab_WF_processParamLet___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_Elab_WF_processParamLet___closed__4;
LEAN_EXPORT lean_object* l___private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_Elab_WF_processParamLet___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_Elab_WF_processParamLet(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_Elab_WF_processParamLet___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_Elab_WF_processParamLet___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_WF_paramLet___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_WF_paramLet___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_WF_paramLet(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_WF_paramLet___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Elab_PreDefinition_WF_Preprocess_0____regBuiltin_Lean_Elab_WF_paramLet_declare__62___closed__0_00___x40_Lean_Elab_PreDefinition_WF_Preprocess_2527999769____hygCtx___hyg_10__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "paramLet"};
static const lean_object* l___private_Lean_Elab_PreDefinition_WF_Preprocess_0____regBuiltin_Lean_Elab_WF_paramLet_declare__62___closed__0_00___x40_Lean_Elab_PreDefinition_WF_Preprocess_2527999769____hygCtx___hyg_10_ = (const lean_object*)&l___private_Lean_Elab_PreDefinition_WF_Preprocess_0____regBuiltin_Lean_Elab_WF_paramLet_declare__62___closed__0_00___x40_Lean_Elab_PreDefinition_WF_Preprocess_2527999769____hygCtx___hyg_10__value;
static const lean_ctor_object l___private_Lean_Elab_PreDefinition_WF_Preprocess_0____regBuiltin_Lean_Elab_WF_paramLet_declare__62___closed__1_00___x40_Lean_Elab_PreDefinition_WF_Preprocess_2527999769____hygCtx___hyg_10__value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_initFn___closed__5_00___x40_Lean_Elab_PreDefinition_WF_Preprocess_4121217895____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Elab_PreDefinition_WF_Preprocess_0____regBuiltin_Lean_Elab_WF_paramLet_declare__62___closed__1_00___x40_Lean_Elab_PreDefinition_WF_Preprocess_2527999769____hygCtx___hyg_10__value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_PreDefinition_WF_Preprocess_0____regBuiltin_Lean_Elab_WF_paramLet_declare__62___closed__1_00___x40_Lean_Elab_PreDefinition_WF_Preprocess_2527999769____hygCtx___hyg_10__value_aux_0),((lean_object*)&l___private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_Elab_WF_initFn___closed__3_00___x40_Lean_Elab_PreDefinition_WF_Preprocess_1389474921____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(52, 247, 248, 201, 92, 23, 188, 159)}};
static const lean_ctor_object l___private_Lean_Elab_PreDefinition_WF_Preprocess_0____regBuiltin_Lean_Elab_WF_paramLet_declare__62___closed__1_00___x40_Lean_Elab_PreDefinition_WF_Preprocess_2527999769____hygCtx___hyg_10__value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_PreDefinition_WF_Preprocess_0____regBuiltin_Lean_Elab_WF_paramLet_declare__62___closed__1_00___x40_Lean_Elab_PreDefinition_WF_Preprocess_2527999769____hygCtx___hyg_10__value_aux_1),((lean_object*)&l___private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_Elab_WF_initFn___closed__4_00___x40_Lean_Elab_PreDefinition_WF_Preprocess_1389474921____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(24, 25, 43, 203, 194, 237, 195, 214)}};
static const lean_ctor_object l___private_Lean_Elab_PreDefinition_WF_Preprocess_0____regBuiltin_Lean_Elab_WF_paramLet_declare__62___closed__1_00___x40_Lean_Elab_PreDefinition_WF_Preprocess_2527999769____hygCtx___hyg_10__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_PreDefinition_WF_Preprocess_0____regBuiltin_Lean_Elab_WF_paramLet_declare__62___closed__1_00___x40_Lean_Elab_PreDefinition_WF_Preprocess_2527999769____hygCtx___hyg_10__value_aux_2),((lean_object*)&l___private_Lean_Elab_PreDefinition_WF_Preprocess_0____regBuiltin_Lean_Elab_WF_paramLet_declare__62___closed__0_00___x40_Lean_Elab_PreDefinition_WF_Preprocess_2527999769____hygCtx___hyg_10__value),LEAN_SCALAR_PTR_LITERAL(158, 69, 53, 139, 5, 90, 17, 138)}};
static const lean_object* l___private_Lean_Elab_PreDefinition_WF_Preprocess_0____regBuiltin_Lean_Elab_WF_paramLet_declare__62___closed__1_00___x40_Lean_Elab_PreDefinition_WF_Preprocess_2527999769____hygCtx___hyg_10_ = (const lean_object*)&l___private_Lean_Elab_PreDefinition_WF_Preprocess_0____regBuiltin_Lean_Elab_WF_paramLet_declare__62___closed__1_00___x40_Lean_Elab_PreDefinition_WF_Preprocess_2527999769____hygCtx___hyg_10__value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_PreDefinition_WF_Preprocess_0____regBuiltin_Lean_Elab_WF_paramLet_declare__62_00___x40_Lean_Elab_PreDefinition_WF_Preprocess_2527999769____hygCtx___hyg_10_();
LEAN_EXPORT lean_object* l___private_Lean_Elab_PreDefinition_WF_Preprocess_0____regBuiltin_Lean_Elab_WF_paramLet_declare__62_00___x40_Lean_Elab_PreDefinition_WF_Preprocess_2527999769____hygCtx___hyg_10____boxed(lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLCtx_x27___at___00__private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_Elab_WF_nonPropHaveToLet_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLCtx_x27___at___00__private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_Elab_WF_nonPropHaveToLet_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLCtx_x27___at___00__private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_Elab_WF_nonPropHaveToLet_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLCtx_x27___at___00__private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_Elab_WF_nonPropHaveToLet_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_letTelescope___at___00__private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_Elab_WF_nonPropHaveToLet_spec__2___redArg(lean_object*, lean_object*, uint8_t, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_letTelescope___at___00__private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_Elab_WF_nonPropHaveToLet_spec__2___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_letTelescope___at___00__private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_Elab_WF_nonPropHaveToLet_spec__2(lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_letTelescope___at___00__private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_Elab_WF_nonPropHaveToLet_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_Elab_WF_nonPropHaveToLet___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_Elab_WF_nonPropHaveToLet___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_Elab_WF_nonPropHaveToLet_spec__1(lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_Elab_WF_nonPropHaveToLet_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_Elab_WF_nonPropHaveToLet___lam__1(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_Elab_WF_nonPropHaveToLet___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_Elab_WF_nonPropHaveToLet___lam__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_Elab_WF_nonPropHaveToLet___lam__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_transform___at___00__private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_Elab_WF_nonPropHaveToLet_spec__3___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_transform___at___00__private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_Elab_WF_nonPropHaveToLet_spec__3___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00__private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_Elab_WF_nonPropHaveToLet_spec__3_spec__3_spec__11_spec__15___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "runtime"};
static const lean_object* l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00__private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_Elab_WF_nonPropHaveToLet_spec__3_spec__3_spec__11_spec__15___redArg___closed__0 = (const lean_object*)&l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00__private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_Elab_WF_nonPropHaveToLet_spec__3_spec__3_spec__11_spec__15___redArg___closed__0_value;
static const lean_string_object l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00__private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_Elab_WF_nonPropHaveToLet_spec__3_spec__3_spec__11_spec__15___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "maxRecDepth"};
static const lean_object* l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00__private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_Elab_WF_nonPropHaveToLet_spec__3_spec__3_spec__11_spec__15___redArg___closed__1 = (const lean_object*)&l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00__private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_Elab_WF_nonPropHaveToLet_spec__3_spec__3_spec__11_spec__15___redArg___closed__1_value;
static const lean_ctor_object l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00__private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_Elab_WF_nonPropHaveToLet_spec__3_spec__3_spec__11_spec__15___redArg___closed__2_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00__private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_Elab_WF_nonPropHaveToLet_spec__3_spec__3_spec__11_spec__15___redArg___closed__0_value),LEAN_SCALAR_PTR_LITERAL(2, 128, 123, 132, 117, 90, 116, 101)}};
static const lean_ctor_object l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00__private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_Elab_WF_nonPropHaveToLet_spec__3_spec__3_spec__11_spec__15___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00__private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_Elab_WF_nonPropHaveToLet_spec__3_spec__3_spec__11_spec__15___redArg___closed__2_value_aux_0),((lean_object*)&l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00__private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_Elab_WF_nonPropHaveToLet_spec__3_spec__3_spec__11_spec__15___redArg___closed__1_value),LEAN_SCALAR_PTR_LITERAL(88, 230, 219, 180, 63, 89, 202, 3)}};
static const lean_object* l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00__private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_Elab_WF_nonPropHaveToLet_spec__3_spec__3_spec__11_spec__15___redArg___closed__2 = (const lean_object*)&l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00__private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_Elab_WF_nonPropHaveToLet_spec__3_spec__3_spec__11_spec__15___redArg___closed__2_value;
static lean_once_cell_t l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00__private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_Elab_WF_nonPropHaveToLet_spec__3_spec__3_spec__11_spec__15___redArg___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00__private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_Elab_WF_nonPropHaveToLet_spec__3_spec__3_spec__11_spec__15___redArg___closed__3;
static lean_once_cell_t l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00__private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_Elab_WF_nonPropHaveToLet_spec__3_spec__3_spec__11_spec__15___redArg___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00__private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_Elab_WF_nonPropHaveToLet_spec__3_spec__3_spec__11_spec__15___redArg___closed__4;
static lean_once_cell_t l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00__private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_Elab_WF_nonPropHaveToLet_spec__3_spec__3_spec__11_spec__15___redArg___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00__private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_Elab_WF_nonPropHaveToLet_spec__3_spec__3_spec__11_spec__15___redArg___closed__5;
LEAN_EXPORT struct lean_results_1 l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00__private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_Elab_WF_nonPropHaveToLet_spec__3_spec__3_spec__11_spec__15___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00__private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_Elab_WF_nonPropHaveToLet_spec__3_spec__3_spec__11_spec__15___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00__private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_Elab_WF_nonPropHaveToLet_spec__3_spec__3_spec__11___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00__private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_Elab_WF_nonPropHaveToLet_spec__3_spec__3_spec__11___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitForall___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00__private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_Elab_WF_nonPropHaveToLet_spec__3_spec__3_spec__8_spec__10___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitForall___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00__private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_Elab_WF_nonPropHaveToLet_spec__3_spec__3_spec__8_spec__10___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitForall___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00__private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_Elab_WF_nonPropHaveToLet_spec__3_spec__3_spec__8_spec__10___redArg(lean_object*, uint8_t, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitForall___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00__private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_Elab_WF_nonPropHaveToLet_spec__3_spec__3_spec__8_spec__10___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00__private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_Elab_WF_nonPropHaveToLet_spec__3_spec__3_spec__7___redArg___lam__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00__private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_Elab_WF_nonPropHaveToLet_spec__3_spec__3_spec__7___redArg___lam__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLetDecl___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLet___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00__private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_Elab_WF_nonPropHaveToLet_spec__3_spec__3_spec__10_spec__13___redArg(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLetDecl___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLet___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00__private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_Elab_WF_nonPropHaveToLet_spec__3_spec__3_spec__10_spec__13___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00__private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_Elab_WF_nonPropHaveToLet_spec__3_spec__3_spec__4_spec__5___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00__private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_Elab_WF_nonPropHaveToLet_spec__3_spec__3_spec__4_spec__5___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00__private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_Elab_WF_nonPropHaveToLet_spec__3_spec__3_spec__4___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00__private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_Elab_WF_nonPropHaveToLet_spec__3_spec__3_spec__4___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00__private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_Elab_WF_nonPropHaveToLet_spec__3_spec__3___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00__private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_Elab_WF_nonPropHaveToLet_spec__3_spec__3___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00__private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_Elab_WF_nonPropHaveToLet_spec__3_spec__3_spec__12_spec__18_spec__19_spec__20___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00__private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_Elab_WF_nonPropHaveToLet_spec__3_spec__3_spec__12_spec__18_spec__19___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00__private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_Elab_WF_nonPropHaveToLet_spec__3_spec__3_spec__12_spec__18___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00__private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_Elab_WF_nonPropHaveToLet_spec__3_spec__3_spec__12_spec__19___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00__private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_Elab_WF_nonPropHaveToLet_spec__3_spec__3_spec__12_spec__17___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00__private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_Elab_WF_nonPropHaveToLet_spec__3_spec__3_spec__12_spec__17___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00__private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_Elab_WF_nonPropHaveToLet_spec__3_spec__3_spec__12___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00__private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_Elab_WF_nonPropHaveToLet_spec__3_spec__3___lam__2(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00__private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_Elab_WF_nonPropHaveToLet_spec__3_spec__3___lam__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitForall___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00__private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_Elab_WF_nonPropHaveToLet_spec__3_spec__3_spec__8___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00__private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_Elab_WF_nonPropHaveToLet_spec__3_spec__3___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "transform"};
static const lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00__private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_Elab_WF_nonPropHaveToLet_spec__3_spec__3___closed__0 = (const lean_object*)&l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00__private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_Elab_WF_nonPropHaveToLet_spec__3_spec__3___closed__0_value;
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00__private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_Elab_WF_nonPropHaveToLet_spec__3_spec__3_spec__5(lean_object*, lean_object*, uint8_t, uint8_t, uint8_t, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitPost___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00__private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_Elab_WF_nonPropHaveToLet_spec__3_spec__3_spec__6(lean_object*, lean_object*, uint8_t, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00__private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_Elab_WF_nonPropHaveToLet_spec__3_spec__3_spec__7___redArg___lam__0(lean_object*, lean_object*, uint8_t, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00__private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_Elab_WF_nonPropHaveToLet_spec__3_spec__3_spec__7___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00__private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_Elab_WF_nonPropHaveToLet_spec__3_spec__3_spec__7___redArg(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_array_object l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00__private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_Elab_WF_nonPropHaveToLet_spec__3_spec__3___lam__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00__private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_Elab_WF_nonPropHaveToLet_spec__3_spec__3___lam__1___closed__0 = (const lean_object*)&l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00__private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_Elab_WF_nonPropHaveToLet_spec__3_spec__3___lam__1___closed__0_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLambda___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00__private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_Elab_WF_nonPropHaveToLet_spec__3_spec__3_spec__9___lam__0(lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLambda___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00__private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_Elab_WF_nonPropHaveToLet_spec__3_spec__3_spec__9___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLambda___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00__private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_Elab_WF_nonPropHaveToLet_spec__3_spec__3_spec__9(lean_object*, lean_object*, uint8_t, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLet___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00__private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_Elab_WF_nonPropHaveToLet_spec__3_spec__3_spec__10___lam__0(lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLet___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00__private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_Elab_WF_nonPropHaveToLet_spec__3_spec__3_spec__10___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLet___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00__private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_Elab_WF_nonPropHaveToLet_spec__3_spec__3_spec__10(lean_object*, lean_object*, uint8_t, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00__private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_Elab_WF_nonPropHaveToLet_spec__3_spec__3___lam__1(uint8_t, lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00__private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_Elab_WF_nonPropHaveToLet_spec__3_spec__3___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00__private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_Elab_WF_nonPropHaveToLet_spec__3_spec__3(lean_object*, lean_object*, uint8_t, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitForall___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00__private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_Elab_WF_nonPropHaveToLet_spec__3_spec__3_spec__8(lean_object*, lean_object*, uint8_t, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitForall___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00__private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_Elab_WF_nonPropHaveToLet_spec__3_spec__3_spec__8___lam__0(lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitPost___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00__private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_Elab_WF_nonPropHaveToLet_spec__3_spec__3_spec__6___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00__private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_Elab_WF_nonPropHaveToLet_spec__3_spec__3_spec__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00__private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_Elab_WF_nonPropHaveToLet_spec__3_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitForall___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00__private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_Elab_WF_nonPropHaveToLet_spec__3_spec__3_spec__8___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLambda___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00__private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_Elab_WF_nonPropHaveToLet_spec__3_spec__3_spec__9___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLet___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00__private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_Elab_WF_nonPropHaveToLet_spec__3_spec__3_spec__10___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00__private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_Elab_WF_nonPropHaveToLet_spec__3_spec__3_spec__7___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_Meta_transform___at___00__private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_Elab_WF_nonPropHaveToLet_spec__3___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_transform___at___00__private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_Elab_WF_nonPropHaveToLet_spec__3___closed__0;
static lean_once_cell_t l_Lean_Meta_transform___at___00__private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_Elab_WF_nonPropHaveToLet_spec__3___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_transform___at___00__private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_Elab_WF_nonPropHaveToLet_spec__3___closed__1;
static lean_once_cell_t l_Lean_Meta_transform___at___00__private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_Elab_WF_nonPropHaveToLet_spec__3___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_transform___at___00__private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_Elab_WF_nonPropHaveToLet_spec__3___closed__2;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_transform___at___00__private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_Elab_WF_nonPropHaveToLet_spec__3(lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_transform___at___00__private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_Elab_WF_nonPropHaveToLet_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l___private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_Elab_WF_nonPropHaveToLet___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_Elab_WF_nonPropHaveToLet___lam__0___boxed, .m_arity = 6, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_Elab_WF_nonPropHaveToLet___closed__0 = (const lean_object*)&l___private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_Elab_WF_nonPropHaveToLet___closed__0_value;
static const lean_closure_object l___private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_Elab_WF_nonPropHaveToLet___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_Elab_WF_nonPropHaveToLet___lam__2___boxed, .m_arity = 6, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_Elab_WF_nonPropHaveToLet___closed__1 = (const lean_object*)&l___private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_Elab_WF_nonPropHaveToLet___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_Elab_WF_nonPropHaveToLet(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_Elab_WF_nonPropHaveToLet___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00__private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_Elab_WF_nonPropHaveToLet_spec__3_spec__3_spec__4(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00__private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_Elab_WF_nonPropHaveToLet_spec__3_spec__3_spec__4___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00__private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_Elab_WF_nonPropHaveToLet_spec__3_spec__3_spec__7(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00__private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_Elab_WF_nonPropHaveToLet_spec__3_spec__3_spec__7___boxed(lean_object**);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitForall___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00__private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_Elab_WF_nonPropHaveToLet_spec__3_spec__3_spec__8_spec__10(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitForall___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00__private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_Elab_WF_nonPropHaveToLet_spec__3_spec__3_spec__8_spec__10___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLetDecl___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLet___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00__private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_Elab_WF_nonPropHaveToLet_spec__3_spec__3_spec__10_spec__13(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLetDecl___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLet___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00__private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_Elab_WF_nonPropHaveToLet_spec__3_spec__3_spec__10_spec__13___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00__private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_Elab_WF_nonPropHaveToLet_spec__3_spec__3_spec__11_spec__15(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00__private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_Elab_WF_nonPropHaveToLet_spec__3_spec__3_spec__11_spec__15___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00__private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_Elab_WF_nonPropHaveToLet_spec__3_spec__3_spec__11(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00__private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_Elab_WF_nonPropHaveToLet_spec__3_spec__3_spec__11___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00__private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_Elab_WF_nonPropHaveToLet_spec__3_spec__3_spec__12(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00__private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_Elab_WF_nonPropHaveToLet_spec__3_spec__3_spec__4_spec__5(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00__private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_Elab_WF_nonPropHaveToLet_spec__3_spec__3_spec__4_spec__5___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00__private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_Elab_WF_nonPropHaveToLet_spec__3_spec__3_spec__12_spec__17(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00__private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_Elab_WF_nonPropHaveToLet_spec__3_spec__3_spec__12_spec__17___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00__private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_Elab_WF_nonPropHaveToLet_spec__3_spec__3_spec__12_spec__18(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00__private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_Elab_WF_nonPropHaveToLet_spec__3_spec__3_spec__12_spec__19(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00__private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_Elab_WF_nonPropHaveToLet_spec__3_spec__3_spec__12_spec__18_spec__19(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00__private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_Elab_WF_nonPropHaveToLet_spec__3_spec__3_spec__12_spec__18_spec__19_spec__20(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_Option_get___at___00Lean_Elab_WF_preprocess_spec__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00Lean_Elab_WF_preprocess_spec__0___boxed(lean_object*, lean_object*);
static lean_once_cell_t l_Lean_PersistentHashMap_empty___at___00Lean_Elab_WF_preprocess_spec__2___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_Elab_WF_preprocess_spec__2___redArg___closed__0;
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_Elab_WF_preprocess_spec__2___redArg();
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_Elab_WF_preprocess_spec__2___redArg___boxed(lean_object*);
static lean_once_cell_t l_Lean_PersistentHashMap_empty___at___00Lean_Elab_WF_preprocess_spec__2___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_Elab_WF_preprocess_spec__2___closed__0;
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_Elab_WF_preprocess_spec__2(lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_lambdaTelescope___at___00Lean_Elab_WF_preprocess_spec__5___redArg(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_lambdaTelescope___at___00Lean_Elab_WF_preprocess_spec__5___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_lambdaTelescope___at___00Lean_Elab_WF_preprocess_spec__5(lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_lambdaTelescope___at___00Lean_Elab_WF_preprocess_spec__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_WF_preprocess___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_WF_preprocess___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_throwInterruptException___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Elab_WF_preprocess_spec__3_spec__3_spec__7_spec__10___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_throwInterruptException___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Elab_WF_preprocess_spec__3_spec__3_spec__7_spec__10___redArg___closed__0;
LEAN_EXPORT struct lean_results_1 l_Lean_throwInterruptException___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Elab_WF_preprocess_spec__3_spec__3_spec__7_spec__10___redArg();
LEAN_EXPORT lean_object* l_Lean_throwInterruptException___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Elab_WF_preprocess_spec__3_spec__3_spec__7_spec__10___redArg___boxed(lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwMaxRecDepthAt___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Elab_WF_preprocess_spec__3_spec__3_spec__7_spec__9___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwMaxRecDepthAt___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Elab_WF_preprocess_spec__3_spec__3_spec__7_spec__9___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Elab_WF_preprocess_spec__3_spec__3_spec__7___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Elab_WF_preprocess_spec__3_spec__3_spec__7___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Elab_WF_preprocess_spec__3_spec__3_spec__6(lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Elab_WF_preprocess_spec__3_spec__3___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Elab_WF_preprocess_spec__3_spec__3___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Elab_WF_preprocess_spec__3_spec__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit_visitPost___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Elab_WF_preprocess_spec__3_spec__3_spec__5(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit_visitPost___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Elab_WF_preprocess_spec__3_spec__3_spec__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Elab_WF_preprocess_spec__3_spec__3_spec__6___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Elab_WF_preprocess_spec__3_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Core_transform___at___00Lean_Elab_WF_preprocess_spec__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Core_transform___at___00Lean_Elab_WF_preprocess_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_WF_preprocess_spec__1(size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_WF_preprocess_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_addTrace___at___00Lean_Elab_WF_preprocess_spec__4___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 1, .m_capacity = 1, .m_length = 0, .m_data = ""};
static const lean_object* l_Lean_addTrace___at___00Lean_Elab_WF_preprocess_spec__4___closed__0 = (const lean_object*)&l_Lean_addTrace___at___00Lean_Elab_WF_preprocess_spec__4___closed__0_value;
static const lean_array_object l_Lean_addTrace___at___00Lean_Elab_WF_preprocess_spec__4___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_addTrace___at___00Lean_Elab_WF_preprocess_spec__4___closed__1 = (const lean_object*)&l_Lean_addTrace___at___00Lean_Elab_WF_preprocess_spec__4___closed__1_value;
LEAN_EXPORT struct lean_results_1 l_Lean_addTrace___at___00Lean_Elab_WF_preprocess_spec__4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00Lean_Elab_WF_preprocess_spec__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_Elab_WF_preprocess___lam__2___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_WF_preprocess___lam__2___closed__0;
static lean_once_cell_t l_Lean_Elab_WF_preprocess___lam__2___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_WF_preprocess___lam__2___closed__1;
static lean_once_cell_t l_Lean_Elab_WF_preprocess___lam__2___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_WF_preprocess___lam__2___closed__2;
static lean_once_cell_t l_Lean_Elab_WF_preprocess___lam__2___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_WF_preprocess___lam__2___closed__3;
static lean_once_cell_t l_Lean_Elab_WF_preprocess___lam__2___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_WF_preprocess___lam__2___closed__4;
static lean_once_cell_t l_Lean_Elab_WF_preprocess___lam__2___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_WF_preprocess___lam__2___closed__5;
static lean_once_cell_t l_Lean_Elab_WF_preprocess___lam__2___closed__6_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_WF_preprocess___lam__2___closed__6;
static lean_once_cell_t l_Lean_Elab_WF_preprocess___lam__2___closed__7_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_WF_preprocess___lam__2___closed__7;
static const lean_string_object l_Lean_Elab_WF_preprocess___lam__2___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "definition"};
static const lean_object* l_Lean_Elab_WF_preprocess___lam__2___closed__8 = (const lean_object*)&l_Lean_Elab_WF_preprocess___lam__2___closed__8_value;
static const lean_ctor_object l_Lean_Elab_WF_preprocess___lam__2___closed__9_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_Elab_WF_initFn___closed__3_00___x40_Lean_Elab_PreDefinition_WF_Preprocess_1389474921____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(13, 84, 199, 228, 250, 36, 60, 178)}};
static const lean_ctor_object l_Lean_Elab_WF_preprocess___lam__2___closed__9_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_WF_preprocess___lam__2___closed__9_value_aux_0),((lean_object*)&l_Lean_Elab_WF_preprocess___lam__2___closed__8_value),LEAN_SCALAR_PTR_LITERAL(127, 238, 145, 63, 173, 125, 183, 95)}};
static const lean_ctor_object l_Lean_Elab_WF_preprocess___lam__2___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_WF_preprocess___lam__2___closed__9_value_aux_1),((lean_object*)&l___private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_initFn___closed__0_00___x40_Lean_Elab_PreDefinition_WF_Preprocess_4121217895____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(235, 76, 232, 241, 91, 21, 77, 227)}};
static const lean_object* l_Lean_Elab_WF_preprocess___lam__2___closed__9 = (const lean_object*)&l_Lean_Elab_WF_preprocess___lam__2___closed__9_value;
static const lean_string_object l_Lean_Elab_WF_preprocess___lam__2___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "trace"};
static const lean_object* l_Lean_Elab_WF_preprocess___lam__2___closed__10 = (const lean_object*)&l_Lean_Elab_WF_preprocess___lam__2___closed__10_value;
static const lean_ctor_object l_Lean_Elab_WF_preprocess___lam__2___closed__11_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Elab_WF_preprocess___lam__2___closed__10_value),LEAN_SCALAR_PTR_LITERAL(212, 145, 141, 177, 67, 149, 127, 197)}};
static const lean_object* l_Lean_Elab_WF_preprocess___lam__2___closed__11 = (const lean_object*)&l_Lean_Elab_WF_preprocess___lam__2___closed__11_value;
static lean_once_cell_t l_Lean_Elab_WF_preprocess___lam__2___closed__12_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_WF_preprocess___lam__2___closed__12;
static const lean_string_object l_Lean_Elab_WF_preprocess___lam__2___closed__13_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 21, .m_capacity = 21, .m_length = 20, .m_data = "Attach-introduction:"};
static const lean_object* l_Lean_Elab_WF_preprocess___lam__2___closed__13 = (const lean_object*)&l_Lean_Elab_WF_preprocess___lam__2___closed__13_value;
static lean_once_cell_t l_Lean_Elab_WF_preprocess___lam__2___closed__14_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_WF_preprocess___lam__2___closed__14;
static const lean_string_object l_Lean_Elab_WF_preprocess___lam__2___closed__15_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "\nto"};
static const lean_object* l_Lean_Elab_WF_preprocess___lam__2___closed__15 = (const lean_object*)&l_Lean_Elab_WF_preprocess___lam__2___closed__15_value;
static lean_once_cell_t l_Lean_Elab_WF_preprocess___lam__2___closed__16_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_WF_preprocess___lam__2___closed__16;
static const lean_string_object l_Lean_Elab_WF_preprocess___lam__2___closed__17_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 15, .m_capacity = 15, .m_length = 14, .m_data = "\ncleand up to "};
static const lean_object* l_Lean_Elab_WF_preprocess___lam__2___closed__17 = (const lean_object*)&l_Lean_Elab_WF_preprocess___lam__2___closed__17_value;
static lean_once_cell_t l_Lean_Elab_WF_preprocess___lam__2___closed__18_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_WF_preprocess___lam__2___closed__18;
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_WF_preprocess___lam__2(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_WF_preprocess___lam__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Lean_Elab_WF_preprocess___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Elab_WF_preprocess___lam__0___boxed, .m_arity = 6, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Elab_WF_preprocess___closed__0 = (const lean_object*)&l_Lean_Elab_WF_preprocess___closed__0_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_WF_preprocess(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_WF_preprocess___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwMaxRecDepthAt___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Elab_WF_preprocess_spec__3_spec__3_spec__7_spec__9(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwMaxRecDepthAt___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Elab_WF_preprocess_spec__3_spec__3_spec__7_spec__9___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwInterruptException___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Elab_WF_preprocess_spec__3_spec__3_spec__7_spec__10(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwInterruptException___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Elab_WF_preprocess_spec__3_spec__3_spec__7_spec__10___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Elab_WF_preprocess_spec__3_spec__3_spec__7(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Elab_WF_preprocess_spec__3_spec__3_spec__7___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Option_register___at___00__private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_initFn_00___x40_Lean_Elab_PreDefinition_WF_Preprocess_4121217895____hygCtx___hyg_4__spec__0(lean_object* v_name_1_, lean_object* v_decl_2_, lean_object* v_ref_3_){
_start:
{
lean_object* v_defValue_5_; lean_object* v_descr_6_; lean_object* v_deprecation_x3f_7_; lean_object* v___x_8_; uint8_t v___x_9_; lean_object* v___x_10_; lean_object* v___x_11_; 
v_defValue_5_ = lean_ctor_get(v_decl_2_, 0);
v_descr_6_ = lean_ctor_get(v_decl_2_, 1);
v_deprecation_x3f_7_ = lean_ctor_get(v_decl_2_, 2);
v___x_8_ = lean_alloc_ctor(1, 0, 1);
v___x_9_ = lean_unbox(v_defValue_5_);
lean_ctor_set_uint8(v___x_8_, 0, v___x_9_);
lean_inc(v_deprecation_x3f_7_);
lean_inc_ref(v_descr_6_);
lean_inc_n(v_name_1_, 2);
v___x_10_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_10_, 0, v_name_1_);
lean_ctor_set(v___x_10_, 1, v_ref_3_);
lean_ctor_set(v___x_10_, 2, v___x_8_);
lean_ctor_set(v___x_10_, 3, v_descr_6_);
lean_ctor_set(v___x_10_, 4, v_deprecation_x3f_7_);
v___x_11_ = lean_register_option(v_name_1_, v___x_10_);
if (lean_ptr_tag(v___x_11_) == 0)
{
lean_object* v___x_12_; uint8_t v_tag_13_; 
lean_dec_ref_known(v___x_11_, 1);
lean_inc(v_defValue_5_);
v___x_12_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_12_, 0, v_name_1_);
lean_ctor_set(v___x_12_, 1, v_defValue_5_);
v_tag_13_ = 0;
struct lean_results_1 _res = {v___x_12_, v_tag_13_};
return _res;
}
else
{
lean_object* v_a_14_; uint8_t v_tag_15_; 
lean_dec(v_name_1_);
v_a_14_ = lean_ctor_get(v___x_11_, 0);
lean_inc(v_a_14_);
lean_dec_ref_known(v___x_11_, 1);
v_tag_15_ = 1;
struct lean_results_1 _res = {v_a_14_, v_tag_15_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Option_register___at___00__private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_initFn_00___x40_Lean_Elab_PreDefinition_WF_Preprocess_4121217895____hygCtx___hyg_4__spec__0___boxed(lean_object* v_name_16_, lean_object* v_decl_17_, lean_object* v_ref_18_, lean_object* v_a_19_){
_start:
{
lean_object* v_res_20_; 
{
struct lean_results_1 _res = l_Lean_Option_register___at___00__private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_initFn_00___x40_Lean_Elab_PreDefinition_WF_Preprocess_4121217895____hygCtx___hyg_4__spec__0(v_name_16_, v_decl_17_, v_ref_18_);
v_res_20_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_20_, 0, _res.v0);
}
lean_dec_ref(v_decl_17_);
return v_res_20_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_initFn_00___x40_Lean_Elab_PreDefinition_WF_Preprocess_4121217895____hygCtx___hyg_4_(){
_start:
{
lean_object* v___x_38_; lean_object* v___x_39_; lean_object* v___x_40_; 
v___x_38_ = ((lean_object*)(l___private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_initFn___closed__2_00___x40_Lean_Elab_PreDefinition_WF_Preprocess_4121217895____hygCtx___hyg_4_));
v___x_39_ = ((lean_object*)(l___private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_initFn___closed__4_00___x40_Lean_Elab_PreDefinition_WF_Preprocess_4121217895____hygCtx___hyg_4_));
v___x_40_ = ((lean_object*)(l___private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_initFn___closed__6_00___x40_Lean_Elab_PreDefinition_WF_Preprocess_4121217895____hygCtx___hyg_4_));
return l_Lean_Option_register___at___00__private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_initFn_00___x40_Lean_Elab_PreDefinition_WF_Preprocess_4121217895____hygCtx___hyg_4__spec__0(v___x_38_, v___x_39_, v___x_40_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_initFn_00___x40_Lean_Elab_PreDefinition_WF_Preprocess_4121217895____hygCtx___hyg_4____boxed(lean_object* v_a_43_){
_start:
{
lean_object* v_res_44_; 
{
struct lean_results_1 _res = l___private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_initFn_00___x40_Lean_Elab_PreDefinition_WF_Preprocess_4121217895____hygCtx___hyg_4_();
v_res_44_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_44_, 0, _res.v0);
}
return v_res_44_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_Elab_WF_initFn_00___x40_Lean_Elab_PreDefinition_WF_Preprocess_1389474921____hygCtx___hyg_2_(){
_start:
{
lean_object* v___x_58_; lean_object* v___x_59_; lean_object* v___x_60_; 
v___x_58_ = ((lean_object*)(l___private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_Elab_WF_initFn___closed__1_00___x40_Lean_Elab_PreDefinition_WF_Preprocess_1389474921____hygCtx___hyg_2_));
v___x_59_ = ((lean_object*)(l___private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_Elab_WF_initFn___closed__2_00___x40_Lean_Elab_PreDefinition_WF_Preprocess_1389474921____hygCtx___hyg_2_));
v___x_60_ = ((lean_object*)(l___private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_Elab_WF_initFn___closed__6_00___x40_Lean_Elab_PreDefinition_WF_Preprocess_1389474921____hygCtx___hyg_2_));
return l_Lean_Meta_registerSimpAttr(v___x_58_, v___x_59_, v___x_60_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_Elab_WF_initFn_00___x40_Lean_Elab_PreDefinition_WF_Preprocess_1389474921____hygCtx___hyg_2____boxed(lean_object* v_a_63_){
_start:
{
lean_object* v_res_64_; 
{
struct lean_results_1 _res = l___private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_Elab_WF_initFn_00___x40_Lean_Elab_PreDefinition_WF_Preprocess_1389474921____hygCtx___hyg_2_();
v_res_64_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_64_, 0, _res.v0);
}
return v_res_64_;
}
}
static lean_object* _init_l___private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_Elab_WF_getSimpContext___redArg___closed__0(void){
_start:
{
lean_object* v___x_65_; lean_object* v___x_66_; lean_object* v___x_67_; 
v___x_65_ = lean_box(0);
v___x_66_ = lean_unsigned_to_nat(16u);
v___x_67_ = lean_mk_array(v___x_66_, v___x_65_);
return v___x_67_;
}
}
static lean_object* _init_l___private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_Elab_WF_getSimpContext___redArg___closed__1(void){
_start:
{
lean_object* v___x_68_; lean_object* v___x_69_; lean_object* v___x_70_; 
v___x_68_ = lean_obj_once(&l___private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_Elab_WF_getSimpContext___redArg___closed__0, &l___private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_Elab_WF_getSimpContext___redArg___closed__0_once, _init_l___private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_Elab_WF_getSimpContext___redArg___closed__0);
v___x_69_ = lean_unsigned_to_nat(0u);
v___x_70_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_70_, 0, v___x_69_);
lean_ctor_set(v___x_70_, 1, v___x_68_);
return v___x_70_;
}
}
static lean_object* _init_l___private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_Elab_WF_getSimpContext___redArg___closed__2(void){
_start:
{
lean_object* v___x_71_; 
v___x_71_ = l_Lean_PersistentHashMap_mkEmptyEntriesArray___redArg();
return v___x_71_;
}
}
static lean_object* _init_l___private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_Elab_WF_getSimpContext___redArg___closed__3(void){
_start:
{
lean_object* v___x_72_; lean_object* v___x_73_; 
v___x_72_ = lean_obj_once(&l___private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_Elab_WF_getSimpContext___redArg___closed__2, &l___private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_Elab_WF_getSimpContext___redArg___closed__2_once, _init_l___private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_Elab_WF_getSimpContext___redArg___closed__2);
v___x_73_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_73_, 0, v___x_72_);
return v___x_73_;
}
}
static lean_object* _init_l___private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_Elab_WF_getSimpContext___redArg___closed__4(void){
_start:
{
lean_object* v___x_74_; lean_object* v___x_75_; uint8_t v___x_76_; lean_object* v___x_77_; 
v___x_74_ = lean_obj_once(&l___private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_Elab_WF_getSimpContext___redArg___closed__3, &l___private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_Elab_WF_getSimpContext___redArg___closed__3_once, _init_l___private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_Elab_WF_getSimpContext___redArg___closed__3);
v___x_75_ = lean_obj_once(&l___private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_Elab_WF_getSimpContext___redArg___closed__1, &l___private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_Elab_WF_getSimpContext___redArg___closed__1_once, _init_l___private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_Elab_WF_getSimpContext___redArg___closed__1);
v___x_76_ = 1;
v___x_77_ = lean_alloc_ctor(0, 2, 1);
lean_ctor_set(v___x_77_, 0, v___x_75_);
lean_ctor_set(v___x_77_, 1, v___x_74_);
lean_ctor_set_uint8(v___x_77_, sizeof(void*)*2, v___x_76_);
return v___x_77_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_Elab_WF_getSimpContext___redArg(lean_object* v_a_78_, lean_object* v_a_79_, lean_object* v_a_80_){
_start:
{
lean_object* v___x_82_; lean_object* v___y_83_; uint8_t v___y_84_; 
v___x_82_ = l_Lean_Elab_WF_wfPreprocessSimpExtension;
{
struct lean_results_1 _res = l_Lean_Meta_SimpExtension_getTheorems___redArg(v___x_82_, v_a_80_);
v___y_83_ = _res.v0;
v___y_84_ = _res.v1;
}
if (v___y_84_ == 0)
{
lean_object* v___x_85_; lean_object* v_maxSteps_86_; lean_object* v_maxDischargeDepth_87_; uint8_t v_contextual_88_; uint8_t v_memoize_89_; uint8_t v_singlePass_90_; uint8_t v_zeta_91_; uint8_t v_beta_92_; uint8_t v_eta_93_; uint8_t v_etaStruct_94_; uint8_t v_iota_95_; uint8_t v_proj_96_; uint8_t v_decide_97_; uint8_t v_arith_98_; uint8_t v_autoUnfold_99_; uint8_t v_failIfUnchanged_100_; uint8_t v_ground_101_; uint8_t v_unfoldPartialApp_102_; uint8_t v_zetaDelta_103_; uint8_t v_index_104_; uint8_t v_implicitDefEqProofs_105_; uint8_t v_zetaUnused_106_; uint8_t v_catchRuntime_107_; uint8_t v_zetaHave_108_; uint8_t v_letToHave_109_; uint8_t v_bitVecOfNat_110_; uint8_t v_warnExponents_111_; uint8_t v_suggestions_112_; lean_object* v_maxSuggestions_113_; uint8_t v_locals_114_; uint8_t v_instances_115_; uint8_t v___x_116_; uint8_t v___x_117_; lean_object* v___x_118_; lean_object* v___x_119_; lean_object* v___x_120_; lean_object* v___x_121_; lean_object* v___x_122_; lean_object* v___x_123_; 
v___x_85_ = l_Lean_Meta_Simp_neutralConfig;
v_maxSteps_86_ = lean_ctor_get(v___x_85_, 0);
v_maxDischargeDepth_87_ = lean_ctor_get(v___x_85_, 1);
v_contextual_88_ = lean_ctor_get_uint8(v___x_85_, sizeof(void*)*3);
v_memoize_89_ = lean_ctor_get_uint8(v___x_85_, sizeof(void*)*3 + 1);
v_singlePass_90_ = lean_ctor_get_uint8(v___x_85_, sizeof(void*)*3 + 2);
v_zeta_91_ = lean_ctor_get_uint8(v___x_85_, sizeof(void*)*3 + 3);
v_beta_92_ = lean_ctor_get_uint8(v___x_85_, sizeof(void*)*3 + 4);
v_eta_93_ = lean_ctor_get_uint8(v___x_85_, sizeof(void*)*3 + 5);
v_etaStruct_94_ = lean_ctor_get_uint8(v___x_85_, sizeof(void*)*3 + 6);
v_iota_95_ = lean_ctor_get_uint8(v___x_85_, sizeof(void*)*3 + 7);
v_proj_96_ = lean_ctor_get_uint8(v___x_85_, sizeof(void*)*3 + 8);
v_decide_97_ = lean_ctor_get_uint8(v___x_85_, sizeof(void*)*3 + 9);
v_arith_98_ = lean_ctor_get_uint8(v___x_85_, sizeof(void*)*3 + 10);
v_autoUnfold_99_ = lean_ctor_get_uint8(v___x_85_, sizeof(void*)*3 + 11);
v_failIfUnchanged_100_ = lean_ctor_get_uint8(v___x_85_, sizeof(void*)*3 + 13);
v_ground_101_ = lean_ctor_get_uint8(v___x_85_, sizeof(void*)*3 + 14);
v_unfoldPartialApp_102_ = lean_ctor_get_uint8(v___x_85_, sizeof(void*)*3 + 15);
v_zetaDelta_103_ = lean_ctor_get_uint8(v___x_85_, sizeof(void*)*3 + 16);
v_index_104_ = lean_ctor_get_uint8(v___x_85_, sizeof(void*)*3 + 17);
v_implicitDefEqProofs_105_ = lean_ctor_get_uint8(v___x_85_, sizeof(void*)*3 + 18);
v_zetaUnused_106_ = lean_ctor_get_uint8(v___x_85_, sizeof(void*)*3 + 19);
v_catchRuntime_107_ = lean_ctor_get_uint8(v___x_85_, sizeof(void*)*3 + 20);
v_zetaHave_108_ = lean_ctor_get_uint8(v___x_85_, sizeof(void*)*3 + 21);
v_letToHave_109_ = lean_ctor_get_uint8(v___x_85_, sizeof(void*)*3 + 22);
v_bitVecOfNat_110_ = lean_ctor_get_uint8(v___x_85_, sizeof(void*)*3 + 24);
v_warnExponents_111_ = lean_ctor_get_uint8(v___x_85_, sizeof(void*)*3 + 25);
v_suggestions_112_ = lean_ctor_get_uint8(v___x_85_, sizeof(void*)*3 + 26);
v_maxSuggestions_113_ = lean_ctor_get(v___x_85_, 2);
v_locals_114_ = lean_ctor_get_uint8(v___x_85_, sizeof(void*)*3 + 27);
v_instances_115_ = lean_ctor_get_uint8(v___x_85_, sizeof(void*)*3 + 28);
v___x_116_ = 1;
v___x_117_ = 0;
lean_inc(v_maxSuggestions_113_);
lean_inc(v_maxDischargeDepth_87_);
lean_inc(v_maxSteps_86_);
v___x_118_ = lean_alloc_ctor(0, 3, 29);
lean_ctor_set(v___x_118_, 0, v_maxSteps_86_);
lean_ctor_set(v___x_118_, 1, v_maxDischargeDepth_87_);
lean_ctor_set(v___x_118_, 2, v_maxSuggestions_113_);
lean_ctor_set_uint8(v___x_118_, sizeof(void*)*3, v_contextual_88_);
lean_ctor_set_uint8(v___x_118_, sizeof(void*)*3 + 1, v_memoize_89_);
lean_ctor_set_uint8(v___x_118_, sizeof(void*)*3 + 2, v_singlePass_90_);
lean_ctor_set_uint8(v___x_118_, sizeof(void*)*3 + 3, v_zeta_91_);
lean_ctor_set_uint8(v___x_118_, sizeof(void*)*3 + 4, v_beta_92_);
lean_ctor_set_uint8(v___x_118_, sizeof(void*)*3 + 5, v_eta_93_);
lean_ctor_set_uint8(v___x_118_, sizeof(void*)*3 + 6, v_etaStruct_94_);
lean_ctor_set_uint8(v___x_118_, sizeof(void*)*3 + 7, v_iota_95_);
lean_ctor_set_uint8(v___x_118_, sizeof(void*)*3 + 8, v_proj_96_);
lean_ctor_set_uint8(v___x_118_, sizeof(void*)*3 + 9, v_decide_97_);
lean_ctor_set_uint8(v___x_118_, sizeof(void*)*3 + 10, v_arith_98_);
lean_ctor_set_uint8(v___x_118_, sizeof(void*)*3 + 11, v_autoUnfold_99_);
lean_ctor_set_uint8(v___x_118_, sizeof(void*)*3 + 12, v___x_116_);
lean_ctor_set_uint8(v___x_118_, sizeof(void*)*3 + 13, v_failIfUnchanged_100_);
lean_ctor_set_uint8(v___x_118_, sizeof(void*)*3 + 14, v_ground_101_);
lean_ctor_set_uint8(v___x_118_, sizeof(void*)*3 + 15, v_unfoldPartialApp_102_);
lean_ctor_set_uint8(v___x_118_, sizeof(void*)*3 + 16, v_zetaDelta_103_);
lean_ctor_set_uint8(v___x_118_, sizeof(void*)*3 + 17, v_index_104_);
lean_ctor_set_uint8(v___x_118_, sizeof(void*)*3 + 18, v_implicitDefEqProofs_105_);
lean_ctor_set_uint8(v___x_118_, sizeof(void*)*3 + 19, v_zetaUnused_106_);
lean_ctor_set_uint8(v___x_118_, sizeof(void*)*3 + 20, v_catchRuntime_107_);
lean_ctor_set_uint8(v___x_118_, sizeof(void*)*3 + 21, v_zetaHave_108_);
lean_ctor_set_uint8(v___x_118_, sizeof(void*)*3 + 22, v_letToHave_109_);
lean_ctor_set_uint8(v___x_118_, sizeof(void*)*3 + 23, v___x_117_);
lean_ctor_set_uint8(v___x_118_, sizeof(void*)*3 + 24, v_bitVecOfNat_110_);
lean_ctor_set_uint8(v___x_118_, sizeof(void*)*3 + 25, v_warnExponents_111_);
lean_ctor_set_uint8(v___x_118_, sizeof(void*)*3 + 26, v_suggestions_112_);
lean_ctor_set_uint8(v___x_118_, sizeof(void*)*3 + 27, v_locals_114_);
lean_ctor_set_uint8(v___x_118_, sizeof(void*)*3 + 28, v_instances_115_);
v___x_119_ = lean_unsigned_to_nat(1u);
v___x_120_ = lean_mk_empty_array_with_capacity(v___x_119_);
v___x_121_ = lean_array_push(v___x_120_, v___y_83_);
v___x_122_ = lean_obj_once(&l___private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_Elab_WF_getSimpContext___redArg___closed__4, &l___private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_Elab_WF_getSimpContext___redArg___closed__4_once, _init_l___private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_Elab_WF_getSimpContext___redArg___closed__4);
v___x_123_ = l_Lean_Options_empty;
return l_Lean_Meta_Simp_mkContext___redArg(v___x_118_, v___x_121_, v___x_122_, v___x_123_, v_a_78_, v_a_79_, v_a_80_);
}
else
{
uint8_t v_tag_126_; 
v_tag_126_ = 1;
struct lean_results_1 _res = {v___y_83_, v_tag_126_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_Elab_WF_getSimpContext___redArg___boxed(lean_object* v_a_127_, lean_object* v_a_128_, lean_object* v_a_129_, lean_object* v_a_130_){
_start:
{
lean_object* v_res_131_; 
{
struct lean_results_1 _res = l___private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_Elab_WF_getSimpContext___redArg(v_a_127_, v_a_128_, v_a_129_);
v_res_131_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_131_, 0, _res.v0);
}
lean_dec(v_a_129_);
lean_dec_ref(v_a_128_);
lean_dec_ref(v_a_127_);
return v_res_131_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_Elab_WF_getSimpContext(lean_object* v_a_132_, lean_object* v_a_133_, lean_object* v_a_134_, lean_object* v_a_135_){
_start:
{
return l___private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_Elab_WF_getSimpContext___redArg(v_a_132_, v_a_134_, v_a_135_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_Elab_WF_getSimpContext___boxed(lean_object* v_a_139_, lean_object* v_a_140_, lean_object* v_a_141_, lean_object* v_a_142_, lean_object* v_a_143_){
_start:
{
lean_object* v_res_144_; 
{
struct lean_results_1 _res = l___private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_Elab_WF_getSimpContext(v_a_139_, v_a_140_, v_a_141_, v_a_142_);
v_res_144_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_144_, 0, _res.v0);
}
lean_dec(v_a_142_);
lean_dec_ref(v_a_141_);
lean_dec(v_a_140_);
lean_dec_ref(v_a_139_);
return v_res_144_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_WF_isWfParam_x3f(lean_object* v_e_148_){
_start:
{
lean_object* v___x_149_; lean_object* v___x_150_; uint8_t v___x_151_; 
v___x_149_ = ((lean_object*)(l_Lean_Elab_WF_isWfParam_x3f___closed__1));
v___x_150_ = lean_unsigned_to_nat(2u);
v___x_151_ = l_Lean_Expr_isAppOfArity(v_e_148_, v___x_149_, v___x_150_);
if (v___x_151_ == 0)
{
lean_object* v___x_152_; 
v___x_152_ = lean_box(0);
return v___x_152_;
}
else
{
lean_object* v___x_153_; lean_object* v___x_154_; 
v___x_153_ = l_Lean_Expr_appArg_x21(v_e_148_);
v___x_154_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_154_, 0, v___x_153_);
return v___x_154_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_WF_isWfParam_x3f___boxed(lean_object* v_e_155_){
_start:
{
lean_object* v_res_156_; 
v_res_156_ = l_Lean_Elab_WF_isWfParam_x3f(v_e_155_);
lean_dec_ref(v_e_155_);
return v_res_156_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_WF_mkWfParam(lean_object* v_e_157_, lean_object* v_a_158_, lean_object* v_a_159_, lean_object* v_a_160_, lean_object* v_a_161_){
_start:
{
lean_object* v___x_163_; lean_object* v___x_164_; lean_object* v___x_165_; lean_object* v___x_166_; 
v___x_163_ = ((lean_object*)(l_Lean_Elab_WF_isWfParam_x3f___closed__1));
v___x_164_ = lean_unsigned_to_nat(1u);
v___x_165_ = lean_mk_empty_array_with_capacity(v___x_164_);
v___x_166_ = lean_array_push(v___x_165_, v_e_157_);
return l_Lean_Meta_mkAppM(v___x_163_, v___x_166_, v_a_158_, v_a_159_, v_a_160_, v_a_161_);
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_WF_mkWfParam___boxed(lean_object* v_e_169_, lean_object* v_a_170_, lean_object* v_a_171_, lean_object* v_a_172_, lean_object* v_a_173_, lean_object* v_a_174_){
_start:
{
lean_object* v_res_175_; 
{
struct lean_results_1 _res = l_Lean_Elab_WF_mkWfParam(v_e_169_, v_a_170_, v_a_171_, v_a_172_, v_a_173_);
v_res_175_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_175_, 0, _res.v0);
}
lean_dec(v_a_173_);
lean_dec_ref(v_a_172_);
lean_dec(v_a_171_);
lean_dec_ref(v_a_170_);
return v_res_175_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_isProjectionFn___at___00Lean_Elab_WF_paramProj_spec__0___redArg(lean_object* v_declName_176_, lean_object* v___y_177_){
_start:
{
lean_object* v___x_179_; lean_object* v_env_180_; uint8_t v___x_181_; uint8_t v_tag_182_; lean_object* v___x_183_; 
v___x_179_ = lean_st_ref_get(v___y_177_);
v_env_180_ = lean_ctor_get(v___x_179_, 0);
lean_inc_ref(v_env_180_);
lean_dec(v___x_179_);
v___x_181_ = l_Lean_Environment_isProjectionFn(v_env_180_, v_declName_176_);
lean_dec_ref(v_env_180_);
v_tag_182_ = 0;
v___x_183_ = lean_box(v___x_181_);
struct lean_results_1 _res = {v___x_183_, v_tag_182_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_isProjectionFn___at___00Lean_Elab_WF_paramProj_spec__0___redArg___boxed(lean_object* v_declName_184_, lean_object* v___y_185_, lean_object* v___y_186_){
_start:
{
lean_object* v_res_187_; 
{
struct lean_results_1 _res = l_Lean_isProjectionFn___at___00Lean_Elab_WF_paramProj_spec__0___redArg(v_declName_184_, v___y_185_);
v_res_187_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_187_, 0, _res.v0);
}
lean_dec(v___y_185_);
return v_res_187_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_isProjectionFn___at___00Lean_Elab_WF_paramProj_spec__0(lean_object* v_declName_188_, lean_object* v___y_189_, lean_object* v___y_190_, lean_object* v___y_191_, lean_object* v___y_192_, lean_object* v___y_193_, lean_object* v___y_194_, lean_object* v___y_195_){
_start:
{
return l_Lean_isProjectionFn___at___00Lean_Elab_WF_paramProj_spec__0___redArg(v_declName_188_, v___y_195_);
}
}
LEAN_EXPORT lean_object* l_Lean_isProjectionFn___at___00Lean_Elab_WF_paramProj_spec__0___boxed(lean_object* v_declName_199_, lean_object* v___y_200_, lean_object* v___y_201_, lean_object* v___y_202_, lean_object* v___y_203_, lean_object* v___y_204_, lean_object* v___y_205_, lean_object* v___y_206_, lean_object* v___y_207_){
_start:
{
lean_object* v_res_208_; 
{
struct lean_results_1 _res = l_Lean_isProjectionFn___at___00Lean_Elab_WF_paramProj_spec__0(v_declName_199_, v___y_200_, v___y_201_, v___y_202_, v___y_203_, v___y_204_, v___y_205_, v___y_206_);
v_res_208_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_208_, 0, _res.v0);
}
lean_dec(v___y_206_);
lean_dec_ref(v___y_205_);
lean_dec(v___y_204_);
lean_dec_ref(v___y_203_);
lean_dec(v___y_202_);
lean_dec_ref(v___y_201_);
lean_dec(v___y_200_);
return v_res_208_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_WF_paramProj(lean_object* v_e_211_, lean_object* v_a_212_, lean_object* v_a_213_, lean_object* v_a_214_, lean_object* v_a_215_, lean_object* v_a_216_, lean_object* v_a_217_, lean_object* v_a_218_){
_start:
{
uint8_t v___x_220_; 
v___x_220_ = l_Lean_Expr_isApp(v_e_211_);
if (v___x_220_ == 0)
{
lean_object* v___x_221_; uint8_t v_tag_222_; 
lean_dec_ref(v_e_211_);
v___x_221_ = ((lean_object*)(l_Lean_Elab_WF_paramProj___closed__0));
v_tag_222_ = 0;
struct lean_results_1 _res = {v___x_221_, v_tag_222_};
return _res;
}
else
{
lean_object* v_fn_223_; lean_object* v_arg_224_; lean_object* v___x_225_; 
v_fn_223_ = lean_ctor_get(v_e_211_, 0);
lean_inc_ref(v_fn_223_);
v_arg_224_ = lean_ctor_get(v_e_211_, 1);
v___x_225_ = l_Lean_Elab_WF_isWfParam_x3f(v_arg_224_);
if (lean_obj_tag(v___x_225_) == 1)
{
lean_object* v_val_226_; lean_object* v___x_228_; uint8_t v_isShared_229_; uint8_t v_isSharedCheck_248_; 
v_val_226_ = lean_ctor_get(v___x_225_, 0);
v_isSharedCheck_248_ = !lean_is_exclusive(v___x_225_);
if (v_isSharedCheck_248_ == 0)
{
v___x_228_ = v___x_225_;
v_isShared_229_ = v_isSharedCheck_248_;
goto v_resetjp_227_;
}
else
{
lean_inc(v_val_226_);
lean_dec(v___x_225_);
v___x_228_ = lean_box(0);
v_isShared_229_ = v_isSharedCheck_248_;
goto v_resetjp_227_;
}
v_resetjp_227_:
{
lean_object* v_f_230_; uint8_t v___x_231_; 
v_f_230_ = l_Lean_Expr_getAppFn(v_e_211_);
lean_dec_ref(v_e_211_);
v___x_231_ = l_Lean_Expr_isConst(v_f_230_);
if (v___x_231_ == 0)
{
lean_object* v___x_232_; uint8_t v_tag_233_; 
lean_dec_ref(v_f_230_);
lean_del_object(v___x_228_);
lean_dec(v_val_226_);
lean_dec_ref(v_fn_223_);
v___x_232_ = ((lean_object*)(l_Lean_Elab_WF_paramProj___closed__0));
v_tag_233_ = 0;
struct lean_results_1 _res = {v___x_232_, v_tag_233_};
return _res;
}
else
{
lean_object* v___x_234_; lean_object* v___y_235_; uint8_t v___y_236_; uint8_t v___x_237_; 
v___x_234_ = l_Lean_Expr_constName_x21(v_f_230_);
lean_dec_ref(v_f_230_);
{
struct lean_results_1 _res = l_Lean_isProjectionFn___at___00Lean_Elab_WF_paramProj_spec__0___redArg(v___x_234_, v_a_218_);
v___y_235_ = _res.v0;
v___y_236_ = _res.v1;
}
v___x_237_ = lean_unbox(v___y_235_);
lean_dec(v___y_235_);
if (v___x_237_ == 0)
{
lean_object* v___x_238_; uint8_t v_tag_239_; 
lean_del_object(v___x_228_);
lean_dec(v_val_226_);
lean_dec_ref(v_fn_223_);
v___x_238_ = ((lean_object*)(l_Lean_Elab_WF_paramProj___closed__0));
v_tag_239_ = 0;
struct lean_results_1 _res = {v___x_238_, v_tag_239_};
return _res;
}
else
{
lean_object* v___x_240_; lean_object* v___y_241_; uint8_t v___y_242_; 
v___x_240_ = l_Lean_Expr_app___override(v_fn_223_, v_val_226_);
{
struct lean_results_1 _res = l_Lean_Elab_WF_mkWfParam(v___x_240_, v_a_215_, v_a_216_, v_a_217_, v_a_218_);
v___y_241_ = _res.v0;
v___y_242_ = _res.v1;
}
if (v___y_242_ == 0)
{
lean_object* v___x_244_; 
if (v_isShared_229_ == 0)
{
lean_ctor_set_tag(v___x_228_, 0);
lean_ctor_set(v___x_228_, 0, v___y_241_);
v___x_244_ = v___x_228_;
goto v_reusejp_243_;
}
else
{
lean_object* v_reuseFailAlloc_246_; 
v_reuseFailAlloc_246_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_246_, 0, v___y_241_);
v___x_244_ = v_reuseFailAlloc_246_;
goto v_reusejp_243_;
}
v_reusejp_243_:
{
uint8_t v_tag_245_; 
v_tag_245_ = 0;
struct lean_results_1 _res = {v___x_244_, v_tag_245_};
return _res;
}
}
else
{
uint8_t v_tag_247_; 
lean_del_object(v___x_228_);
v_tag_247_ = 1;
struct lean_results_1 _res = {v___y_241_, v_tag_247_};
return _res;
}
}
}
}
}
else
{
lean_object* v___x_249_; uint8_t v_tag_250_; 
lean_dec(v___x_225_);
lean_dec_ref(v_fn_223_);
lean_dec_ref(v_e_211_);
v___x_249_ = ((lean_object*)(l_Lean_Elab_WF_paramProj___closed__0));
v_tag_250_ = 0;
struct lean_results_1 _res = {v___x_249_, v_tag_250_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_WF_paramProj___boxed(lean_object* v_e_251_, lean_object* v_a_252_, lean_object* v_a_253_, lean_object* v_a_254_, lean_object* v_a_255_, lean_object* v_a_256_, lean_object* v_a_257_, lean_object* v_a_258_, lean_object* v_a_259_){
_start:
{
lean_object* v_res_260_; 
{
struct lean_results_1 _res = l_Lean_Elab_WF_paramProj(v_e_251_, v_a_252_, v_a_253_, v_a_254_, v_a_255_, v_a_256_, v_a_257_, v_a_258_);
v_res_260_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_260_, 0, _res.v0);
}
lean_dec(v_a_258_);
lean_dec_ref(v_a_257_);
lean_dec(v_a_256_);
lean_dec_ref(v_a_255_);
lean_dec(v_a_254_);
lean_dec_ref(v_a_253_);
lean_dec(v_a_252_);
return v_res_260_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_PreDefinition_WF_Preprocess_0____regBuiltin_Lean_Elab_WF_paramProj_declare__28_00___x40_Lean_Elab_PreDefinition_WF_Preprocess_3392239133____hygCtx___hyg_10_(){
_start:
{
lean_object* v___x_272_; lean_object* v___x_273_; lean_object* v___x_274_; 
v___x_272_ = ((lean_object*)(l___private_Lean_Elab_PreDefinition_WF_Preprocess_0____regBuiltin_Lean_Elab_WF_paramProj_declare__28___closed__1_00___x40_Lean_Elab_PreDefinition_WF_Preprocess_3392239133____hygCtx___hyg_10_));
v___x_273_ = ((lean_object*)(l___private_Lean_Elab_PreDefinition_WF_Preprocess_0____regBuiltin_Lean_Elab_WF_paramProj_declare__28___closed__2_00___x40_Lean_Elab_PreDefinition_WF_Preprocess_3392239133____hygCtx___hyg_10_));
v___x_274_ = lean_alloc_closure((void*)(l_Lean_Elab_WF_paramProj___boxed), 9, 0);
return l_Lean_Meta_Simp_registerBuiltinDSimproc(v___x_272_, v___x_273_, v___x_274_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_PreDefinition_WF_Preprocess_0____regBuiltin_Lean_Elab_WF_paramProj_declare__28_00___x40_Lean_Elab_PreDefinition_WF_Preprocess_3392239133____hygCtx___hyg_10____boxed(lean_object* v_a_277_){
_start:
{
lean_object* v_res_278_; 
{
struct lean_results_1 _res = l___private_Lean_Elab_PreDefinition_WF_Preprocess_0____regBuiltin_Lean_Elab_WF_paramProj_declare__28_00___x40_Lean_Elab_PreDefinition_WF_Preprocess_3392239133____hygCtx___hyg_10_();
v_res_278_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_278_, 0, _res.v0);
}
return v_res_278_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_lambdaTelescope___at___00Lean_Elab_WF_paramMatcher_spec__1___redArg___lam__0(lean_object* v_k_279_, lean_object* v___y_280_, lean_object* v___y_281_, lean_object* v___y_282_, lean_object* v_b_283_, lean_object* v_c_284_, lean_object* v___y_285_, lean_object* v___y_286_, lean_object* v___y_287_, lean_object* v___y_288_){
_start:
{
lean_object* v___x_290_; 
lean_inc(v___y_288_);
lean_inc_ref(v___y_287_);
lean_inc(v___y_286_);
lean_inc_ref(v___y_285_);
lean_inc(v___y_282_);
lean_inc_ref(v___y_281_);
lean_inc(v___y_280_);
v___x_290_ = lean_apply_10(v_k_279_, v_b_283_, v_c_284_, v___y_280_, v___y_281_, v___y_282_, v___y_285_, v___y_286_, v___y_287_, v___y_288_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_290_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_290_);
lean_dec_ref(v___x_290_);
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_lambdaTelescope___at___00Lean_Elab_WF_paramMatcher_spec__1___redArg___lam__0___boxed(lean_object* v_k_291_, lean_object* v___y_292_, lean_object* v___y_293_, lean_object* v___y_294_, lean_object* v_b_295_, lean_object* v_c_296_, lean_object* v___y_297_, lean_object* v___y_298_, lean_object* v___y_299_, lean_object* v___y_300_, lean_object* v___y_301_){
_start:
{
lean_object* v_res_302_; 
{
struct lean_results_1 _res = l_Lean_Meta_lambdaTelescope___at___00Lean_Elab_WF_paramMatcher_spec__1___redArg___lam__0(v_k_291_, v___y_292_, v___y_293_, v___y_294_, v_b_295_, v_c_296_, v___y_297_, v___y_298_, v___y_299_, v___y_300_);
v_res_302_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_302_, 0, _res.v0);
}
lean_dec(v___y_300_);
lean_dec_ref(v___y_299_);
lean_dec(v___y_298_);
lean_dec_ref(v___y_297_);
lean_dec(v___y_294_);
lean_dec_ref(v___y_293_);
lean_dec(v___y_292_);
return v_res_302_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_lambdaTelescope___at___00Lean_Elab_WF_paramMatcher_spec__1___redArg(lean_object* v_e_303_, lean_object* v_k_304_, uint8_t v_cleanupAnnotations_305_, lean_object* v___y_306_, lean_object* v___y_307_, lean_object* v___y_308_, lean_object* v___y_309_, lean_object* v___y_310_, lean_object* v___y_311_, lean_object* v___y_312_){
_start:
{
lean_object* v___f_314_; uint8_t v___x_315_; uint8_t v___x_316_; lean_object* v___x_317_; lean_object* v___y_318_; uint8_t v___y_319_; 
lean_inc(v___y_308_);
lean_inc_ref(v___y_307_);
lean_inc(v___y_306_);
v___f_314_ = lean_alloc_closure((void*)(l_Lean_Meta_lambdaTelescope___at___00Lean_Elab_WF_paramMatcher_spec__1___redArg___lam__0___boxed), 11, 4);
lean_closure_set(v___f_314_, 0, v_k_304_);
lean_closure_set(v___f_314_, 1, v___y_306_);
lean_closure_set(v___f_314_, 2, v___y_307_);
lean_closure_set(v___f_314_, 3, v___y_308_);
v___x_315_ = 1;
v___x_316_ = 0;
v___x_317_ = lean_box(0);
{
struct lean_results_1 _res = l___private_Lean_Meta_Basic_0__Lean_Meta_lambdaTelescopeImp(lean_box(0), v_e_303_, v___x_315_, v___x_316_, v___x_315_, v___x_316_, v___x_317_, v___f_314_, v_cleanupAnnotations_305_, v___y_309_, v___y_310_, v___y_311_, v___y_312_);
v___y_318_ = _res.v0;
v___y_319_ = _res.v1;
}
if (v___y_319_ == 0)
{
struct lean_results_1 _res = {v___y_318_, v___y_319_};
return _res;
}
else
{
uint8_t v_tag_320_; 
v_tag_320_ = 1;
struct lean_results_1 _res = {v___y_318_, v_tag_320_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_lambdaTelescope___at___00Lean_Elab_WF_paramMatcher_spec__1___redArg___boxed(lean_object* v_e_321_, lean_object* v_k_322_, lean_object* v_cleanupAnnotations_323_, lean_object* v___y_324_, lean_object* v___y_325_, lean_object* v___y_326_, lean_object* v___y_327_, lean_object* v___y_328_, lean_object* v___y_329_, lean_object* v___y_330_, lean_object* v___y_331_){
_start:
{
uint8_t v_cleanupAnnotations_boxed_332_; lean_object* v_res_333_; 
v_cleanupAnnotations_boxed_332_ = lean_unbox(v_cleanupAnnotations_323_);
{
struct lean_results_1 _res = l_Lean_Meta_lambdaTelescope___at___00Lean_Elab_WF_paramMatcher_spec__1___redArg(v_e_321_, v_k_322_, v_cleanupAnnotations_boxed_332_, v___y_324_, v___y_325_, v___y_326_, v___y_327_, v___y_328_, v___y_329_, v___y_330_);
v_res_333_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_333_, 0, _res.v0);
}
lean_dec(v___y_330_);
lean_dec_ref(v___y_329_);
lean_dec(v___y_328_);
lean_dec_ref(v___y_327_);
lean_dec(v___y_326_);
lean_dec_ref(v___y_325_);
lean_dec(v___y_324_);
return v_res_333_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_lambdaTelescope___at___00Lean_Elab_WF_paramMatcher_spec__1(lean_object* v_00_u03b1_334_, lean_object* v_e_335_, lean_object* v_k_336_, uint8_t v_cleanupAnnotations_337_, lean_object* v___y_338_, lean_object* v___y_339_, lean_object* v___y_340_, lean_object* v___y_341_, lean_object* v___y_342_, lean_object* v___y_343_, lean_object* v___y_344_){
_start:
{
return l_Lean_Meta_lambdaTelescope___at___00Lean_Elab_WF_paramMatcher_spec__1___redArg(v_e_335_, v_k_336_, v_cleanupAnnotations_337_, v___y_338_, v___y_339_, v___y_340_, v___y_341_, v___y_342_, v___y_343_, v___y_344_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_lambdaTelescope___at___00Lean_Elab_WF_paramMatcher_spec__1___boxed(lean_object* v_00_u03b1_348_, lean_object* v_e_349_, lean_object* v_k_350_, lean_object* v_cleanupAnnotations_351_, lean_object* v___y_352_, lean_object* v___y_353_, lean_object* v___y_354_, lean_object* v___y_355_, lean_object* v___y_356_, lean_object* v___y_357_, lean_object* v___y_358_, lean_object* v___y_359_){
_start:
{
uint8_t v_cleanupAnnotations_boxed_360_; lean_object* v_res_361_; 
v_cleanupAnnotations_boxed_360_ = lean_unbox(v_cleanupAnnotations_351_);
{
struct lean_results_1 _res = l_Lean_Meta_lambdaTelescope___at___00Lean_Elab_WF_paramMatcher_spec__1(v_00_u03b1_348_, v_e_349_, v_k_350_, v_cleanupAnnotations_boxed_360_, v___y_352_, v___y_353_, v___y_354_, v___y_355_, v___y_356_, v___y_357_, v___y_358_);
v_res_361_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_361_, 0, _res.v0);
}
lean_dec(v___y_358_);
lean_dec_ref(v___y_357_);
lean_dec(v___y_356_);
lean_dec_ref(v___y_355_);
lean_dec(v___y_354_);
lean_dec_ref(v___y_353_);
lean_dec(v___y_352_);
return v_res_361_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_WF_paramMatcher_spec__4(size_t v_sz_362_, size_t v_i_363_, lean_object* v_bs_364_){
_start:
{
uint8_t v___x_365_; 
v___x_365_ = lean_usize_dec_lt(v_i_363_, v_sz_362_);
if (v___x_365_ == 0)
{
return v_bs_364_;
}
else
{
lean_object* v_v_366_; lean_object* v___x_367_; lean_object* v_bs_x27_368_; lean_object* v___y_370_; lean_object* v___x_375_; 
v_v_366_ = lean_array_uget(v_bs_364_, v_i_363_);
v___x_367_ = lean_unsigned_to_nat(0u);
v_bs_x27_368_ = lean_array_uset(v_bs_364_, v_i_363_, v___x_367_);
v___x_375_ = l_Lean_Elab_WF_isWfParam_x3f(v_v_366_);
if (!lean_is_scalar(v___x_375_))
{
lean_object* v_val_376_; 
lean_dec(v_v_366_);
v_val_376_ = lean_ctor_get(v___x_375_, 0);
lean_inc(v_val_376_);
lean_dec_ref_known(v___x_375_, 1);
v___y_370_ = v_val_376_;
goto v___jp_369_;
}
else
{
v___y_370_ = v_v_366_;
goto v___jp_369_;
}
v___jp_369_:
{
size_t v___x_371_; size_t v___x_372_; lean_object* v___x_373_; 
v___x_371_ = ((size_t)1ULL);
v___x_372_ = lean_usize_add(v_i_363_, v___x_371_);
v___x_373_ = lean_array_uset(v_bs_x27_368_, v_i_363_, v___y_370_);
v_i_363_ = v___x_372_;
v_bs_364_ = v___x_373_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_WF_paramMatcher_spec__4___boxed(lean_object* v_sz_377_, lean_object* v_i_378_, lean_object* v_bs_379_){
_start:
{
size_t v_sz_boxed_380_; size_t v_i_boxed_381_; lean_object* v_res_382_; 
v_sz_boxed_380_ = lean_unbox_usize(v_sz_377_);
lean_dec(v_sz_377_);
v_i_boxed_381_ = lean_unbox_usize(v_i_378_);
lean_dec(v_i_378_);
v_res_382_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_WF_paramMatcher_spec__4(v_sz_boxed_380_, v_i_boxed_381_, v_bs_379_);
return v_res_382_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_WF_paramMatcher_spec__2_spec__2_spec__3_spec__9_spec__11_spec__13_spec__15_spec__16(lean_object* v_msgData_383_, lean_object* v___y_384_, lean_object* v___y_385_, lean_object* v___y_386_, lean_object* v___y_387_){
_start:
{
lean_object* v___x_389_; lean_object* v_env_390_; uint8_t v___x_391_; lean_object* v_env_392_; lean_object* v___x_393_; lean_object* v_toCold_394_; lean_object* v_mctx_395_; lean_object* v_lctx_396_; lean_object* v_options_397_; lean_object* v___x_398_; lean_object* v___x_399_; uint8_t v_tag_400_; 
v___x_389_ = lean_st_ref_get(v___y_387_);
v_env_390_ = lean_ctor_get(v___x_389_, 0);
lean_inc_ref(v_env_390_);
lean_dec(v___x_389_);
v___x_391_ = 0;
v_env_392_ = l_Lean_Environment_setRecordingDeps(v_env_390_, v___x_391_);
v___x_393_ = lean_st_ref_get(v___y_385_);
v_toCold_394_ = lean_ctor_get(v___y_386_, 0);
v_mctx_395_ = lean_ctor_get(v___x_393_, 0);
lean_inc_ref(v_mctx_395_);
lean_dec(v___x_393_);
v_lctx_396_ = lean_ctor_get(v___y_384_, 2);
v_options_397_ = lean_ctor_get(v_toCold_394_, 2);
lean_inc_ref(v_options_397_);
lean_inc_ref(v_lctx_396_);
v___x_398_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_398_, 0, v_env_392_);
lean_ctor_set(v___x_398_, 1, v_mctx_395_);
lean_ctor_set(v___x_398_, 2, v_lctx_396_);
lean_ctor_set(v___x_398_, 3, v_options_397_);
v___x_399_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_399_, 0, v___x_398_);
lean_ctor_set(v___x_399_, 1, v_msgData_383_);
v_tag_400_ = 0;
struct lean_results_1 _res = {v___x_399_, v_tag_400_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_WF_paramMatcher_spec__2_spec__2_spec__3_spec__9_spec__11_spec__13_spec__15_spec__16___boxed(lean_object* v_msgData_401_, lean_object* v___y_402_, lean_object* v___y_403_, lean_object* v___y_404_, lean_object* v___y_405_, lean_object* v___y_406_){
_start:
{
lean_object* v_res_407_; 
{
struct lean_results_1 _res = l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_WF_paramMatcher_spec__2_spec__2_spec__3_spec__9_spec__11_spec__13_spec__15_spec__16(v_msgData_401_, v___y_402_, v___y_403_, v___y_404_, v___y_405_);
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
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_WF_paramMatcher_spec__2_spec__2_spec__3_spec__9_spec__11_spec__13_spec__15___redArg(lean_object* v_msg_408_, lean_object* v___y_409_, lean_object* v___y_410_, lean_object* v___y_411_, lean_object* v___y_412_){
_start:
{
lean_object* v_ref_414_; lean_object* v___y_415_; uint8_t v___y_416_; lean_object* v___x_417_; uint8_t v_tag_418_; 
v_ref_414_ = lean_ctor_get(v___y_411_, 2);
{
struct lean_results_1 _res = l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_WF_paramMatcher_spec__2_spec__2_spec__3_spec__9_spec__11_spec__13_spec__15_spec__16(v_msg_408_, v___y_409_, v___y_410_, v___y_411_, v___y_412_);
v___y_415_ = _res.v0;
v___y_416_ = _res.v1;
}
lean_inc(v_ref_414_);
v___x_417_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_417_, 0, v_ref_414_);
lean_ctor_set(v___x_417_, 1, v___y_415_);
v_tag_418_ = 1;
struct lean_results_1 _res = {v___x_417_, v_tag_418_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_WF_paramMatcher_spec__2_spec__2_spec__3_spec__9_spec__11_spec__13_spec__15___redArg___boxed(lean_object* v_msg_419_, lean_object* v___y_420_, lean_object* v___y_421_, lean_object* v___y_422_, lean_object* v___y_423_, lean_object* v___y_424_){
_start:
{
lean_object* v_res_425_; 
{
struct lean_results_1 _res = l_Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_WF_paramMatcher_spec__2_spec__2_spec__3_spec__9_spec__11_spec__13_spec__15___redArg(v_msg_419_, v___y_420_, v___y_421_, v___y_422_, v___y_423_);
v_res_425_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_425_, 0, _res.v0);
}
lean_dec(v___y_423_);
lean_dec_ref(v___y_422_);
lean_dec(v___y_421_);
lean_dec_ref(v___y_420_);
return v_res_425_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_WF_paramMatcher_spec__2_spec__2_spec__3_spec__9_spec__11_spec__13___redArg(lean_object* v_ref_426_, lean_object* v_msg_427_, lean_object* v___y_428_, lean_object* v___y_429_, lean_object* v___y_430_, lean_object* v___y_431_, lean_object* v___y_432_, lean_object* v___y_433_, lean_object* v___y_434_){
_start:
{
lean_object* v_toCold_436_; lean_object* v_currRecDepth_437_; lean_object* v_ref_438_; uint16_t v_optionFlags_439_; uint8_t v_suppressElabErrors_440_; uint8_t v_checkDeprecated_441_; uint8_t v_isRecordingDeps_442_; lean_object* v_ref_443_; lean_object* v___x_444_; lean_object* v___y_445_; uint8_t v___y_446_; 
v_toCold_436_ = lean_ctor_get(v___y_433_, 0);
v_currRecDepth_437_ = lean_ctor_get(v___y_433_, 1);
v_ref_438_ = lean_ctor_get(v___y_433_, 2);
v_optionFlags_439_ = lean_ctor_get_uint16(v___y_433_, sizeof(void*)*3);
v_suppressElabErrors_440_ = lean_ctor_get_uint8(v___y_433_, sizeof(void*)*3 + 2);
v_checkDeprecated_441_ = lean_ctor_get_uint8(v___y_433_, sizeof(void*)*3 + 3);
v_isRecordingDeps_442_ = lean_ctor_get_uint8(v___y_433_, sizeof(void*)*3 + 4);
v_ref_443_ = l_Lean_replaceRef(v_ref_426_, v_ref_438_);
lean_inc(v_currRecDepth_437_);
lean_inc_ref(v_toCold_436_);
v___x_444_ = lean_alloc_ctor(0, 3, 5);
lean_ctor_set(v___x_444_, 0, v_toCold_436_);
lean_ctor_set(v___x_444_, 1, v_currRecDepth_437_);
lean_ctor_set(v___x_444_, 2, v_ref_443_);
lean_ctor_set_uint16(v___x_444_, sizeof(void*)*3, v_optionFlags_439_);
lean_ctor_set_uint8(v___x_444_, sizeof(void*)*3 + 2, v_suppressElabErrors_440_);
lean_ctor_set_uint8(v___x_444_, sizeof(void*)*3 + 3, v_checkDeprecated_441_);
lean_ctor_set_uint8(v___x_444_, sizeof(void*)*3 + 4, v_isRecordingDeps_442_);
{
struct lean_results_1 _res = l_Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_WF_paramMatcher_spec__2_spec__2_spec__3_spec__9_spec__11_spec__13_spec__15___redArg(v_msg_427_, v___y_431_, v___y_432_, v___x_444_, v___y_434_);
v___y_445_ = _res.v0;
v___y_446_ = _res.v1;
}
lean_dec_ref_known(v___x_444_, 3);
struct lean_results_1 _res = {v___y_445_, v___y_446_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_WF_paramMatcher_spec__2_spec__2_spec__3_spec__9_spec__11_spec__13___redArg___boxed(lean_object* v_ref_447_, lean_object* v_msg_448_, lean_object* v___y_449_, lean_object* v___y_450_, lean_object* v___y_451_, lean_object* v___y_452_, lean_object* v___y_453_, lean_object* v___y_454_, lean_object* v___y_455_, lean_object* v___y_456_){
_start:
{
lean_object* v_res_457_; 
{
struct lean_results_1 _res = l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_WF_paramMatcher_spec__2_spec__2_spec__3_spec__9_spec__11_spec__13___redArg(v_ref_447_, v_msg_448_, v___y_449_, v___y_450_, v___y_451_, v___y_452_, v___y_453_, v___y_454_, v___y_455_);
v_res_457_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_457_, 0, _res.v0);
}
lean_dec(v___y_455_);
lean_dec_ref(v___y_454_);
lean_dec(v___y_453_);
lean_dec_ref(v___y_452_);
lean_dec(v___y_451_);
lean_dec_ref(v___y_450_);
lean_dec(v___y_449_);
lean_dec(v_ref_447_);
return v_res_457_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_WF_paramMatcher_spec__2_spec__2_spec__3_spec__9_spec__11_spec__12_spec__13___redArg___closed__0(void){
_start:
{
lean_object* v___x_458_; lean_object* v___x_459_; 
v___x_458_ = lean_obj_once(&l___private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_Elab_WF_getSimpContext___redArg___closed__2, &l___private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_Elab_WF_getSimpContext___redArg___closed__2_once, _init_l___private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_Elab_WF_getSimpContext___redArg___closed__2);
v___x_459_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_459_, 0, v___x_458_);
return v___x_459_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_WF_paramMatcher_spec__2_spec__2_spec__3_spec__9_spec__11_spec__12_spec__13___redArg___closed__1(void){
_start:
{
lean_object* v___x_460_; lean_object* v___x_461_; lean_object* v___x_462_; 
v___x_460_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_WF_paramMatcher_spec__2_spec__2_spec__3_spec__9_spec__11_spec__12_spec__13___redArg___closed__0, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_WF_paramMatcher_spec__2_spec__2_spec__3_spec__9_spec__11_spec__12_spec__13___redArg___closed__0_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_WF_paramMatcher_spec__2_spec__2_spec__3_spec__9_spec__11_spec__12_spec__13___redArg___closed__0);
v___x_461_ = lean_unsigned_to_nat(0u);
v___x_462_ = lean_alloc_ctor(0, 11, 0);
lean_ctor_set(v___x_462_, 0, v___x_461_);
lean_ctor_set(v___x_462_, 1, v___x_461_);
lean_ctor_set(v___x_462_, 2, v___x_461_);
lean_ctor_set(v___x_462_, 3, v___x_461_);
lean_ctor_set(v___x_462_, 4, v___x_460_);
lean_ctor_set(v___x_462_, 5, v___x_460_);
lean_ctor_set(v___x_462_, 6, v___x_460_);
lean_ctor_set(v___x_462_, 7, v___x_460_);
lean_ctor_set(v___x_462_, 8, v___x_460_);
lean_ctor_set(v___x_462_, 9, v___x_460_);
lean_ctor_set(v___x_462_, 10, v___x_460_);
return v___x_462_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_WF_paramMatcher_spec__2_spec__2_spec__3_spec__9_spec__11_spec__12_spec__13___redArg___closed__2(void){
_start:
{
lean_object* v___x_463_; lean_object* v___x_464_; lean_object* v___x_465_; 
v___x_463_ = lean_unsigned_to_nat(32u);
v___x_464_ = lean_mk_empty_array_with_capacity(v___x_463_);
v___x_465_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_465_, 0, v___x_464_);
return v___x_465_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_WF_paramMatcher_spec__2_spec__2_spec__3_spec__9_spec__11_spec__12_spec__13___redArg___closed__3(void){
_start:
{
size_t v___x_466_; lean_object* v___x_467_; lean_object* v___x_468_; lean_object* v___x_469_; lean_object* v___x_470_; lean_object* v___x_471_; 
v___x_466_ = ((size_t)5ULL);
v___x_467_ = lean_unsigned_to_nat(0u);
v___x_468_ = lean_unsigned_to_nat(32u);
v___x_469_ = lean_mk_empty_array_with_capacity(v___x_468_);
v___x_470_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_WF_paramMatcher_spec__2_spec__2_spec__3_spec__9_spec__11_spec__12_spec__13___redArg___closed__2, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_WF_paramMatcher_spec__2_spec__2_spec__3_spec__9_spec__11_spec__12_spec__13___redArg___closed__2_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_WF_paramMatcher_spec__2_spec__2_spec__3_spec__9_spec__11_spec__12_spec__13___redArg___closed__2);
v___x_471_ = lean_alloc_ctor(0, 4, sizeof(size_t)*1);
lean_ctor_set(v___x_471_, 0, v___x_470_);
lean_ctor_set(v___x_471_, 1, v___x_469_);
lean_ctor_set(v___x_471_, 2, v___x_467_);
lean_ctor_set(v___x_471_, 3, v___x_467_);
lean_ctor_set_usize(v___x_471_, 4, v___x_466_);
return v___x_471_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_WF_paramMatcher_spec__2_spec__2_spec__3_spec__9_spec__11_spec__12_spec__13___redArg___closed__4(void){
_start:
{
lean_object* v___x_472_; lean_object* v___x_473_; lean_object* v___x_474_; lean_object* v___x_475_; 
v___x_472_ = lean_box(1);
v___x_473_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_WF_paramMatcher_spec__2_spec__2_spec__3_spec__9_spec__11_spec__12_spec__13___redArg___closed__3, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_WF_paramMatcher_spec__2_spec__2_spec__3_spec__9_spec__11_spec__12_spec__13___redArg___closed__3_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_WF_paramMatcher_spec__2_spec__2_spec__3_spec__9_spec__11_spec__12_spec__13___redArg___closed__3);
v___x_474_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_WF_paramMatcher_spec__2_spec__2_spec__3_spec__9_spec__11_spec__12_spec__13___redArg___closed__0, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_WF_paramMatcher_spec__2_spec__2_spec__3_spec__9_spec__11_spec__12_spec__13___redArg___closed__0_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_WF_paramMatcher_spec__2_spec__2_spec__3_spec__9_spec__11_spec__12_spec__13___redArg___closed__0);
v___x_475_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_475_, 0, v___x_474_);
lean_ctor_set(v___x_475_, 1, v___x_473_);
lean_ctor_set(v___x_475_, 2, v___x_472_);
return v___x_475_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_WF_paramMatcher_spec__2_spec__2_spec__3_spec__9_spec__11_spec__12_spec__13___redArg___closed__6(void){
_start:
{
lean_object* v___x_477_; lean_object* v___x_478_; 
v___x_477_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_WF_paramMatcher_spec__2_spec__2_spec__3_spec__9_spec__11_spec__12_spec__13___redArg___closed__5));
v___x_478_ = l_Lean_stringToMessageData(v___x_477_);
return v___x_478_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_WF_paramMatcher_spec__2_spec__2_spec__3_spec__9_spec__11_spec__12_spec__13___redArg___closed__8(void){
_start:
{
lean_object* v___x_480_; lean_object* v___x_481_; 
v___x_480_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_WF_paramMatcher_spec__2_spec__2_spec__3_spec__9_spec__11_spec__12_spec__13___redArg___closed__7));
v___x_481_ = l_Lean_stringToMessageData(v___x_480_);
return v___x_481_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_WF_paramMatcher_spec__2_spec__2_spec__3_spec__9_spec__11_spec__12_spec__13___redArg___closed__10(void){
_start:
{
lean_object* v___x_483_; lean_object* v___x_484_; 
v___x_483_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_WF_paramMatcher_spec__2_spec__2_spec__3_spec__9_spec__11_spec__12_spec__13___redArg___closed__9));
v___x_484_ = l_Lean_stringToMessageData(v___x_483_);
return v___x_484_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_WF_paramMatcher_spec__2_spec__2_spec__3_spec__9_spec__11_spec__12_spec__13___redArg___closed__12(void){
_start:
{
lean_object* v___x_486_; lean_object* v___x_487_; 
v___x_486_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_WF_paramMatcher_spec__2_spec__2_spec__3_spec__9_spec__11_spec__12_spec__13___redArg___closed__11));
v___x_487_ = l_Lean_stringToMessageData(v___x_486_);
return v___x_487_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_WF_paramMatcher_spec__2_spec__2_spec__3_spec__9_spec__11_spec__12_spec__13___redArg___closed__14(void){
_start:
{
lean_object* v___x_489_; lean_object* v___x_490_; 
v___x_489_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_WF_paramMatcher_spec__2_spec__2_spec__3_spec__9_spec__11_spec__12_spec__13___redArg___closed__13));
v___x_490_ = l_Lean_stringToMessageData(v___x_489_);
return v___x_490_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_WF_paramMatcher_spec__2_spec__2_spec__3_spec__9_spec__11_spec__12_spec__13___redArg___closed__16(void){
_start:
{
lean_object* v___x_492_; lean_object* v___x_493_; 
v___x_492_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_WF_paramMatcher_spec__2_spec__2_spec__3_spec__9_spec__11_spec__12_spec__13___redArg___closed__15));
v___x_493_ = l_Lean_stringToMessageData(v___x_492_);
return v___x_493_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_WF_paramMatcher_spec__2_spec__2_spec__3_spec__9_spec__11_spec__12_spec__13___redArg___closed__18(void){
_start:
{
lean_object* v___x_495_; lean_object* v___x_496_; 
v___x_495_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_WF_paramMatcher_spec__2_spec__2_spec__3_spec__9_spec__11_spec__12_spec__13___redArg___closed__17));
v___x_496_ = l_Lean_stringToMessageData(v___x_495_);
return v___x_496_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_WF_paramMatcher_spec__2_spec__2_spec__3_spec__9_spec__11_spec__12_spec__13___redArg___closed__20(void){
_start:
{
lean_object* v___x_498_; lean_object* v___x_499_; 
v___x_498_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_WF_paramMatcher_spec__2_spec__2_spec__3_spec__9_spec__11_spec__12_spec__13___redArg___closed__19));
v___x_499_ = l_Lean_stringToMessageData(v___x_498_);
return v___x_499_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_WF_paramMatcher_spec__2_spec__2_spec__3_spec__9_spec__11_spec__12_spec__13___redArg___closed__22(void){
_start:
{
lean_object* v___x_501_; lean_object* v___x_502_; 
v___x_501_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_WF_paramMatcher_spec__2_spec__2_spec__3_spec__9_spec__11_spec__12_spec__13___redArg___closed__21));
v___x_502_ = l_Lean_stringToMessageData(v___x_501_);
return v___x_502_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_WF_paramMatcher_spec__2_spec__2_spec__3_spec__9_spec__11_spec__12_spec__13___redArg___closed__24(void){
_start:
{
lean_object* v___x_504_; lean_object* v___x_505_; 
v___x_504_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_WF_paramMatcher_spec__2_spec__2_spec__3_spec__9_spec__11_spec__12_spec__13___redArg___closed__23));
v___x_505_ = l_Lean_stringToMessageData(v___x_504_);
return v___x_505_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_WF_paramMatcher_spec__2_spec__2_spec__3_spec__9_spec__11_spec__12_spec__13___redArg___closed__26(void){
_start:
{
lean_object* v___x_507_; lean_object* v___x_508_; 
v___x_507_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_WF_paramMatcher_spec__2_spec__2_spec__3_spec__9_spec__11_spec__12_spec__13___redArg___closed__25));
v___x_508_ = l_Lean_stringToMessageData(v___x_507_);
return v___x_508_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_WF_paramMatcher_spec__2_spec__2_spec__3_spec__9_spec__11_spec__12_spec__13___redArg(lean_object* v_msg_509_, lean_object* v_declHint_510_, lean_object* v___y_511_){
_start:
{
lean_object* v___x_513_; lean_object* v___x_514_; lean_object* v_env_515_; uint8_t v___x_516_; 
v___x_513_ = lean_box(0);
v___x_514_ = lean_st_ref_get(v___y_511_);
v_env_515_ = lean_ctor_get(v___x_514_, 0);
lean_inc_ref(v_env_515_);
lean_dec(v___x_514_);
v___x_516_ = l_Lean_Name_isAnonymous(v_declHint_510_);
if (v___x_516_ == 0)
{
uint8_t v_isExporting_517_; 
v_isExporting_517_ = lean_ctor_get_uint8(v_env_515_, sizeof(void*)*13);
if (v_isExporting_517_ == 0)
{
uint8_t v_tag_518_; 
lean_dec_ref(v_env_515_);
lean_dec(v_declHint_510_);
v_tag_518_ = 0;
struct lean_results_1 _res = {v_msg_509_, v_tag_518_};
return _res;
}
else
{
lean_object* v___x_519_; uint8_t v___x_520_; 
lean_inc_ref(v_env_515_);
v___x_519_ = l_Lean_Environment_setExporting(v_env_515_, v___x_516_);
v___x_520_ = l_Lean_Environment_contains(v___x_519_, v_declHint_510_, v_isExporting_517_);
if (v___x_520_ == 0)
{
uint8_t v_tag_521_; 
lean_dec_ref(v___x_519_);
lean_dec_ref(v_env_515_);
lean_dec(v_declHint_510_);
v_tag_521_ = 0;
struct lean_results_1 _res = {v_msg_509_, v_tag_521_};
return _res;
}
else
{
lean_object* v___x_522_; lean_object* v___x_523_; lean_object* v___x_524_; lean_object* v___x_525_; lean_object* v___x_526_; lean_object* v_c_527_; lean_object* v___x_528_; 
v___x_522_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_WF_paramMatcher_spec__2_spec__2_spec__3_spec__9_spec__11_spec__12_spec__13___redArg___closed__1, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_WF_paramMatcher_spec__2_spec__2_spec__3_spec__9_spec__11_spec__12_spec__13___redArg___closed__1_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_WF_paramMatcher_spec__2_spec__2_spec__3_spec__9_spec__11_spec__12_spec__13___redArg___closed__1);
v___x_523_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_WF_paramMatcher_spec__2_spec__2_spec__3_spec__9_spec__11_spec__12_spec__13___redArg___closed__4, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_WF_paramMatcher_spec__2_spec__2_spec__3_spec__9_spec__11_spec__12_spec__13___redArg___closed__4_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_WF_paramMatcher_spec__2_spec__2_spec__3_spec__9_spec__11_spec__12_spec__13___redArg___closed__4);
v___x_524_ = l_Lean_Options_empty;
lean_inc_ref(v___x_519_);
v___x_525_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_525_, 0, v___x_519_);
lean_ctor_set(v___x_525_, 1, v___x_522_);
lean_ctor_set(v___x_525_, 2, v___x_523_);
lean_ctor_set(v___x_525_, 3, v___x_524_);
lean_inc(v_declHint_510_);
v___x_526_ = l_Lean_MessageData_ofConstName(v_declHint_510_, v___x_516_);
v_c_527_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v_c_527_, 0, v___x_525_);
lean_ctor_set(v_c_527_, 1, v___x_526_);
v___x_528_ = l_Lean_Environment_getModuleIdxFor_x3f(v___x_519_, v_declHint_510_);
lean_dec_ref(v___x_519_);
if (!lean_is_scalar(v___x_528_))
{
lean_object* v_val_536_; lean_object* v___x_537_; lean_object* v_modules_538_; lean_object* v_moduleNames_539_; lean_object* v_mod_540_; uint8_t v___x_553_; 
v_val_536_ = lean_ctor_get(v___x_528_, 0);
lean_inc(v_val_536_);
lean_dec_ref_known(v___x_528_, 1);
v___x_537_ = l_Lean_Environment_header(v_env_515_);
lean_dec_ref(v_env_515_);
v_modules_538_ = lean_ctor_get(v___x_537_, 3);
lean_inc_ref(v_modules_538_);
v_moduleNames_539_ = lean_ctor_get(v___x_537_, 4);
lean_inc_ref(v_moduleNames_539_);
lean_dec_ref(v___x_537_);
v_mod_540_ = lean_array_get(v___x_513_, v_moduleNames_539_, v_val_536_);
lean_dec_ref(v_moduleNames_539_);
v___x_553_ = l_Lean_isPrivateName(v_declHint_510_);
lean_dec(v_declHint_510_);
if (v___x_553_ == 0)
{
lean_object* v___x_554_; uint8_t v___x_555_; 
v___x_554_ = lean_array_get_size(v_modules_538_);
v___x_555_ = lean_nat_dec_lt(v_val_536_, v___x_554_);
if (v___x_555_ == 0)
{
lean_dec_ref(v_modules_538_);
lean_dec(v_val_536_);
goto v___jp_541_;
}
else
{
lean_object* v___x_556_; lean_object* v_toImport_557_; uint8_t v_isExported_558_; 
v___x_556_ = lean_array_fget(v_modules_538_, v_val_536_);
lean_dec(v_val_536_);
lean_dec_ref(v_modules_538_);
v_toImport_557_ = lean_ctor_get(v___x_556_, 0);
lean_inc_ref(v_toImport_557_);
lean_dec(v___x_556_);
v_isExported_558_ = lean_ctor_get_uint8(v_toImport_557_, sizeof(void*)*1 + 1);
lean_dec_ref(v_toImport_557_);
if (v_isExported_558_ == 0)
{
goto v___jp_541_;
}
else
{
lean_object* v___x_559_; lean_object* v___x_560_; lean_object* v___x_561_; lean_object* v___x_562_; lean_object* v___x_563_; lean_object* v___x_564_; lean_object* v___x_565_; lean_object* v___x_566_; lean_object* v___x_567_; lean_object* v___x_568_; lean_object* v___x_569_; lean_object* v___x_570_; lean_object* v___x_571_; uint8_t v_tag_572_; 
v___x_559_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_WF_paramMatcher_spec__2_spec__2_spec__3_spec__9_spec__11_spec__12_spec__13___redArg___closed__16, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_WF_paramMatcher_spec__2_spec__2_spec__3_spec__9_spec__11_spec__12_spec__13___redArg___closed__16_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_WF_paramMatcher_spec__2_spec__2_spec__3_spec__9_spec__11_spec__12_spec__13___redArg___closed__16);
v___x_560_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_560_, 0, v___x_559_);
lean_ctor_set(v___x_560_, 1, v_c_527_);
v___x_561_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_WF_paramMatcher_spec__2_spec__2_spec__3_spec__9_spec__11_spec__12_spec__13___redArg___closed__18, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_WF_paramMatcher_spec__2_spec__2_spec__3_spec__9_spec__11_spec__12_spec__13___redArg___closed__18_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_WF_paramMatcher_spec__2_spec__2_spec__3_spec__9_spec__11_spec__12_spec__13___redArg___closed__18);
v___x_562_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_562_, 0, v___x_560_);
lean_ctor_set(v___x_562_, 1, v___x_561_);
v___x_563_ = l_Lean_MessageData_ofName(v_mod_540_);
lean_inc_ref(v___x_563_);
v___x_564_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_564_, 0, v___x_562_);
lean_ctor_set(v___x_564_, 1, v___x_563_);
v___x_565_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_WF_paramMatcher_spec__2_spec__2_spec__3_spec__9_spec__11_spec__12_spec__13___redArg___closed__20, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_WF_paramMatcher_spec__2_spec__2_spec__3_spec__9_spec__11_spec__12_spec__13___redArg___closed__20_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_WF_paramMatcher_spec__2_spec__2_spec__3_spec__9_spec__11_spec__12_spec__13___redArg___closed__20);
v___x_566_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_566_, 0, v___x_564_);
lean_ctor_set(v___x_566_, 1, v___x_565_);
v___x_567_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_567_, 0, v___x_566_);
lean_ctor_set(v___x_567_, 1, v___x_563_);
v___x_568_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_WF_paramMatcher_spec__2_spec__2_spec__3_spec__9_spec__11_spec__12_spec__13___redArg___closed__22, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_WF_paramMatcher_spec__2_spec__2_spec__3_spec__9_spec__11_spec__12_spec__13___redArg___closed__22_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_WF_paramMatcher_spec__2_spec__2_spec__3_spec__9_spec__11_spec__12_spec__13___redArg___closed__22);
v___x_569_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_569_, 0, v___x_567_);
lean_ctor_set(v___x_569_, 1, v___x_568_);
v___x_570_ = l_Lean_MessageData_note(v___x_569_);
v___x_571_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_571_, 0, v_msg_509_);
lean_ctor_set(v___x_571_, 1, v___x_570_);
v_tag_572_ = 0;
struct lean_results_1 _res = {v___x_571_, v_tag_572_};
return _res;
}
}
}
else
{
lean_object* v___x_573_; lean_object* v___x_574_; lean_object* v___x_575_; lean_object* v___x_576_; lean_object* v___x_577_; lean_object* v___x_578_; lean_object* v___x_579_; lean_object* v___x_580_; lean_object* v___x_581_; lean_object* v___x_582_; uint8_t v_tag_583_; 
lean_dec_ref(v_modules_538_);
lean_dec(v_val_536_);
v___x_573_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_WF_paramMatcher_spec__2_spec__2_spec__3_spec__9_spec__11_spec__12_spec__13___redArg___closed__6, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_WF_paramMatcher_spec__2_spec__2_spec__3_spec__9_spec__11_spec__12_spec__13___redArg___closed__6_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_WF_paramMatcher_spec__2_spec__2_spec__3_spec__9_spec__11_spec__12_spec__13___redArg___closed__6);
v___x_574_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_574_, 0, v___x_573_);
lean_ctor_set(v___x_574_, 1, v_c_527_);
v___x_575_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_WF_paramMatcher_spec__2_spec__2_spec__3_spec__9_spec__11_spec__12_spec__13___redArg___closed__24, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_WF_paramMatcher_spec__2_spec__2_spec__3_spec__9_spec__11_spec__12_spec__13___redArg___closed__24_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_WF_paramMatcher_spec__2_spec__2_spec__3_spec__9_spec__11_spec__12_spec__13___redArg___closed__24);
v___x_576_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_576_, 0, v___x_574_);
lean_ctor_set(v___x_576_, 1, v___x_575_);
v___x_577_ = l_Lean_MessageData_ofName(v_mod_540_);
v___x_578_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_578_, 0, v___x_576_);
lean_ctor_set(v___x_578_, 1, v___x_577_);
v___x_579_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_WF_paramMatcher_spec__2_spec__2_spec__3_spec__9_spec__11_spec__12_spec__13___redArg___closed__26, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_WF_paramMatcher_spec__2_spec__2_spec__3_spec__9_spec__11_spec__12_spec__13___redArg___closed__26_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_WF_paramMatcher_spec__2_spec__2_spec__3_spec__9_spec__11_spec__12_spec__13___redArg___closed__26);
v___x_580_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_580_, 0, v___x_578_);
lean_ctor_set(v___x_580_, 1, v___x_579_);
v___x_581_ = l_Lean_MessageData_note(v___x_580_);
v___x_582_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_582_, 0, v_msg_509_);
lean_ctor_set(v___x_582_, 1, v___x_581_);
v_tag_583_ = 0;
struct lean_results_1 _res = {v___x_582_, v_tag_583_};
return _res;
}
v___jp_541_:
{
lean_object* v___x_542_; lean_object* v___x_543_; lean_object* v___x_544_; lean_object* v___x_545_; lean_object* v___x_546_; lean_object* v___x_547_; lean_object* v___x_548_; lean_object* v___x_549_; lean_object* v___x_550_; lean_object* v___x_551_; uint8_t v_tag_552_; 
v___x_542_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_WF_paramMatcher_spec__2_spec__2_spec__3_spec__9_spec__11_spec__12_spec__13___redArg___closed__10, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_WF_paramMatcher_spec__2_spec__2_spec__3_spec__9_spec__11_spec__12_spec__13___redArg___closed__10_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_WF_paramMatcher_spec__2_spec__2_spec__3_spec__9_spec__11_spec__12_spec__13___redArg___closed__10);
v___x_543_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_543_, 0, v___x_542_);
lean_ctor_set(v___x_543_, 1, v_c_527_);
v___x_544_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_WF_paramMatcher_spec__2_spec__2_spec__3_spec__9_spec__11_spec__12_spec__13___redArg___closed__12, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_WF_paramMatcher_spec__2_spec__2_spec__3_spec__9_spec__11_spec__12_spec__13___redArg___closed__12_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_WF_paramMatcher_spec__2_spec__2_spec__3_spec__9_spec__11_spec__12_spec__13___redArg___closed__12);
v___x_545_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_545_, 0, v___x_543_);
lean_ctor_set(v___x_545_, 1, v___x_544_);
v___x_546_ = l_Lean_MessageData_ofName(v_mod_540_);
v___x_547_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_547_, 0, v___x_545_);
lean_ctor_set(v___x_547_, 1, v___x_546_);
v___x_548_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_WF_paramMatcher_spec__2_spec__2_spec__3_spec__9_spec__11_spec__12_spec__13___redArg___closed__14, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_WF_paramMatcher_spec__2_spec__2_spec__3_spec__9_spec__11_spec__12_spec__13___redArg___closed__14_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_WF_paramMatcher_spec__2_spec__2_spec__3_spec__9_spec__11_spec__12_spec__13___redArg___closed__14);
v___x_549_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_549_, 0, v___x_547_);
lean_ctor_set(v___x_549_, 1, v___x_548_);
v___x_550_ = l_Lean_MessageData_note(v___x_549_);
v___x_551_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_551_, 0, v_msg_509_);
lean_ctor_set(v___x_551_, 1, v___x_550_);
v_tag_552_ = 0;
struct lean_results_1 _res = {v___x_551_, v_tag_552_};
return _res;
}
}
else
{
lean_object* v___x_529_; lean_object* v___x_530_; lean_object* v___x_531_; lean_object* v___x_532_; lean_object* v___x_533_; lean_object* v___x_534_; uint8_t v_tag_535_; 
lean_dec_ref(v_env_515_);
lean_dec(v_declHint_510_);
v___x_529_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_WF_paramMatcher_spec__2_spec__2_spec__3_spec__9_spec__11_spec__12_spec__13___redArg___closed__6, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_WF_paramMatcher_spec__2_spec__2_spec__3_spec__9_spec__11_spec__12_spec__13___redArg___closed__6_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_WF_paramMatcher_spec__2_spec__2_spec__3_spec__9_spec__11_spec__12_spec__13___redArg___closed__6);
v___x_530_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_530_, 0, v___x_529_);
lean_ctor_set(v___x_530_, 1, v_c_527_);
v___x_531_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_WF_paramMatcher_spec__2_spec__2_spec__3_spec__9_spec__11_spec__12_spec__13___redArg___closed__8, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_WF_paramMatcher_spec__2_spec__2_spec__3_spec__9_spec__11_spec__12_spec__13___redArg___closed__8_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_WF_paramMatcher_spec__2_spec__2_spec__3_spec__9_spec__11_spec__12_spec__13___redArg___closed__8);
v___x_532_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_532_, 0, v___x_530_);
lean_ctor_set(v___x_532_, 1, v___x_531_);
v___x_533_ = l_Lean_MessageData_note(v___x_532_);
v___x_534_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_534_, 0, v_msg_509_);
lean_ctor_set(v___x_534_, 1, v___x_533_);
v_tag_535_ = 0;
struct lean_results_1 _res = {v___x_534_, v_tag_535_};
return _res;
}
}
}
}
else
{
uint8_t v_tag_584_; 
lean_dec_ref(v_env_515_);
lean_dec(v_declHint_510_);
v_tag_584_ = 0;
struct lean_results_1 _res = {v_msg_509_, v_tag_584_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_WF_paramMatcher_spec__2_spec__2_spec__3_spec__9_spec__11_spec__12_spec__13___redArg___boxed(lean_object* v_msg_585_, lean_object* v_declHint_586_, lean_object* v___y_587_, lean_object* v___y_588_){
_start:
{
lean_object* v_res_589_; 
{
struct lean_results_1 _res = l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_WF_paramMatcher_spec__2_spec__2_spec__3_spec__9_spec__11_spec__12_spec__13___redArg(v_msg_585_, v_declHint_586_, v___y_587_);
v_res_589_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_589_, 0, _res.v0);
}
lean_dec(v___y_587_);
return v_res_589_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_WF_paramMatcher_spec__2_spec__2_spec__3_spec__9_spec__11_spec__12(lean_object* v_msg_590_, lean_object* v_declHint_591_, lean_object* v___y_592_, lean_object* v___y_593_, lean_object* v___y_594_, lean_object* v___y_595_, lean_object* v___y_596_, lean_object* v___y_597_, lean_object* v___y_598_){
_start:
{
lean_object* v___y_600_; uint8_t v___y_601_; lean_object* v___x_602_; lean_object* v___x_603_; uint8_t v_tag_604_; 
{
struct lean_results_1 _res = l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_WF_paramMatcher_spec__2_spec__2_spec__3_spec__9_spec__11_spec__12_spec__13___redArg(v_msg_590_, v_declHint_591_, v___y_598_);
v___y_600_ = _res.v0;
v___y_601_ = _res.v1;
}
v___x_602_ = l_Lean_unknownIdentifierMessageTag;
v___x_603_ = lean_alloc_ctor(9, 2, 0);
lean_ctor_set(v___x_603_, 0, v___x_602_);
lean_ctor_set(v___x_603_, 1, v___y_600_);
v_tag_604_ = 0;
struct lean_results_1 _res = {v___x_603_, v_tag_604_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_WF_paramMatcher_spec__2_spec__2_spec__3_spec__9_spec__11_spec__12___boxed(lean_object* v_msg_605_, lean_object* v_declHint_606_, lean_object* v___y_607_, lean_object* v___y_608_, lean_object* v___y_609_, lean_object* v___y_610_, lean_object* v___y_611_, lean_object* v___y_612_, lean_object* v___y_613_, lean_object* v___y_614_){
_start:
{
lean_object* v_res_615_; 
{
struct lean_results_1 _res = l_Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_WF_paramMatcher_spec__2_spec__2_spec__3_spec__9_spec__11_spec__12(v_msg_605_, v_declHint_606_, v___y_607_, v___y_608_, v___y_609_, v___y_610_, v___y_611_, v___y_612_, v___y_613_);
v_res_615_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_615_, 0, _res.v0);
}
lean_dec(v___y_613_);
lean_dec_ref(v___y_612_);
lean_dec(v___y_611_);
lean_dec_ref(v___y_610_);
lean_dec(v___y_609_);
lean_dec_ref(v___y_608_);
lean_dec(v___y_607_);
return v_res_615_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_WF_paramMatcher_spec__2_spec__2_spec__3_spec__9_spec__11___redArg(lean_object* v_ref_616_, lean_object* v_msg_617_, lean_object* v_declHint_618_, lean_object* v___y_619_, lean_object* v___y_620_, lean_object* v___y_621_, lean_object* v___y_622_, lean_object* v___y_623_, lean_object* v___y_624_, lean_object* v___y_625_){
_start:
{
lean_object* v___y_627_; uint8_t v___y_628_; 
{
struct lean_results_1 _res = l_Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_WF_paramMatcher_spec__2_spec__2_spec__3_spec__9_spec__11_spec__12(v_msg_617_, v_declHint_618_, v___y_619_, v___y_620_, v___y_621_, v___y_622_, v___y_623_, v___y_624_, v___y_625_);
v___y_627_ = _res.v0;
v___y_628_ = _res.v1;
}
return l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_WF_paramMatcher_spec__2_spec__2_spec__3_spec__9_spec__11_spec__13___redArg(v_ref_616_, v___y_627_, v___y_619_, v___y_620_, v___y_621_, v___y_622_, v___y_623_, v___y_624_, v___y_625_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_WF_paramMatcher_spec__2_spec__2_spec__3_spec__9_spec__11___redArg___boxed(lean_object* v_ref_631_, lean_object* v_msg_632_, lean_object* v_declHint_633_, lean_object* v___y_634_, lean_object* v___y_635_, lean_object* v___y_636_, lean_object* v___y_637_, lean_object* v___y_638_, lean_object* v___y_639_, lean_object* v___y_640_, lean_object* v___y_641_){
_start:
{
lean_object* v_res_642_; 
{
struct lean_results_1 _res = l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_WF_paramMatcher_spec__2_spec__2_spec__3_spec__9_spec__11___redArg(v_ref_631_, v_msg_632_, v_declHint_633_, v___y_634_, v___y_635_, v___y_636_, v___y_637_, v___y_638_, v___y_639_, v___y_640_);
v_res_642_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_642_, 0, _res.v0);
}
lean_dec(v___y_640_);
lean_dec_ref(v___y_639_);
lean_dec(v___y_638_);
lean_dec_ref(v___y_637_);
lean_dec(v___y_636_);
lean_dec_ref(v___y_635_);
lean_dec(v___y_634_);
lean_dec(v_ref_631_);
return v_res_642_;
}
}
static lean_object* _init_l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_WF_paramMatcher_spec__2_spec__2_spec__3_spec__9___redArg___closed__1(void){
_start:
{
lean_object* v___x_644_; lean_object* v___x_645_; 
v___x_644_ = ((lean_object*)(l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_WF_paramMatcher_spec__2_spec__2_spec__3_spec__9___redArg___closed__0));
v___x_645_ = l_Lean_stringToMessageData(v___x_644_);
return v___x_645_;
}
}
static lean_object* _init_l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_WF_paramMatcher_spec__2_spec__2_spec__3_spec__9___redArg___closed__3(void){
_start:
{
lean_object* v___x_647_; lean_object* v___x_648_; 
v___x_647_ = ((lean_object*)(l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_WF_paramMatcher_spec__2_spec__2_spec__3_spec__9___redArg___closed__2));
v___x_648_ = l_Lean_stringToMessageData(v___x_647_);
return v___x_648_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_WF_paramMatcher_spec__2_spec__2_spec__3_spec__9___redArg(lean_object* v_ref_649_, lean_object* v_constName_650_, lean_object* v___y_651_, lean_object* v___y_652_, lean_object* v___y_653_, lean_object* v___y_654_, lean_object* v___y_655_, lean_object* v___y_656_, lean_object* v___y_657_){
_start:
{
lean_object* v___x_659_; uint8_t v___x_660_; lean_object* v___x_661_; lean_object* v___x_662_; lean_object* v___x_663_; lean_object* v___x_664_; 
v___x_659_ = lean_obj_once(&l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_WF_paramMatcher_spec__2_spec__2_spec__3_spec__9___redArg___closed__1, &l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_WF_paramMatcher_spec__2_spec__2_spec__3_spec__9___redArg___closed__1_once, _init_l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_WF_paramMatcher_spec__2_spec__2_spec__3_spec__9___redArg___closed__1);
v___x_660_ = 0;
lean_inc(v_constName_650_);
v___x_661_ = l_Lean_MessageData_ofConstName(v_constName_650_, v___x_660_);
v___x_662_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_662_, 0, v___x_659_);
lean_ctor_set(v___x_662_, 1, v___x_661_);
v___x_663_ = lean_obj_once(&l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_WF_paramMatcher_spec__2_spec__2_spec__3_spec__9___redArg___closed__3, &l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_WF_paramMatcher_spec__2_spec__2_spec__3_spec__9___redArg___closed__3_once, _init_l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_WF_paramMatcher_spec__2_spec__2_spec__3_spec__9___redArg___closed__3);
v___x_664_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_664_, 0, v___x_662_);
lean_ctor_set(v___x_664_, 1, v___x_663_);
return l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_WF_paramMatcher_spec__2_spec__2_spec__3_spec__9_spec__11___redArg(v_ref_649_, v___x_664_, v_constName_650_, v___y_651_, v___y_652_, v___y_653_, v___y_654_, v___y_655_, v___y_656_, v___y_657_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_WF_paramMatcher_spec__2_spec__2_spec__3_spec__9___redArg___boxed(lean_object* v_ref_667_, lean_object* v_constName_668_, lean_object* v___y_669_, lean_object* v___y_670_, lean_object* v___y_671_, lean_object* v___y_672_, lean_object* v___y_673_, lean_object* v___y_674_, lean_object* v___y_675_, lean_object* v___y_676_){
_start:
{
lean_object* v_res_677_; 
{
struct lean_results_1 _res = l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_WF_paramMatcher_spec__2_spec__2_spec__3_spec__9___redArg(v_ref_667_, v_constName_668_, v___y_669_, v___y_670_, v___y_671_, v___y_672_, v___y_673_, v___y_674_, v___y_675_);
v_res_677_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_677_, 0, _res.v0);
}
lean_dec(v___y_675_);
lean_dec_ref(v___y_674_);
lean_dec(v___y_673_);
lean_dec_ref(v___y_672_);
lean_dec(v___y_671_);
lean_dec_ref(v___y_670_);
lean_dec(v___y_669_);
lean_dec(v_ref_667_);
return v_res_677_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_WF_paramMatcher_spec__2_spec__2_spec__3___redArg(lean_object* v_constName_678_, lean_object* v___y_679_, lean_object* v___y_680_, lean_object* v___y_681_, lean_object* v___y_682_, lean_object* v___y_683_, lean_object* v___y_684_, lean_object* v___y_685_){
_start:
{
lean_object* v_ref_687_; 
v_ref_687_ = lean_ctor_get(v___y_684_, 2);
return l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_WF_paramMatcher_spec__2_spec__2_spec__3_spec__9___redArg(v_ref_687_, v_constName_678_, v___y_679_, v___y_680_, v___y_681_, v___y_682_, v___y_683_, v___y_684_, v___y_685_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_WF_paramMatcher_spec__2_spec__2_spec__3___redArg___boxed(lean_object* v_constName_690_, lean_object* v___y_691_, lean_object* v___y_692_, lean_object* v___y_693_, lean_object* v___y_694_, lean_object* v___y_695_, lean_object* v___y_696_, lean_object* v___y_697_, lean_object* v___y_698_){
_start:
{
lean_object* v_res_699_; 
{
struct lean_results_1 _res = l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_WF_paramMatcher_spec__2_spec__2_spec__3___redArg(v_constName_690_, v___y_691_, v___y_692_, v___y_693_, v___y_694_, v___y_695_, v___y_696_, v___y_697_);
v_res_699_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_699_, 0, _res.v0);
}
lean_dec(v___y_697_);
lean_dec_ref(v___y_696_);
lean_dec(v___y_695_);
lean_dec_ref(v___y_694_);
lean_dec(v___y_693_);
lean_dec_ref(v___y_692_);
lean_dec(v___y_691_);
return v_res_699_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_WF_paramMatcher_spec__2_spec__2(lean_object* v_constName_700_, lean_object* v___y_701_, lean_object* v___y_702_, lean_object* v___y_703_, lean_object* v___y_704_, lean_object* v___y_705_, lean_object* v___y_706_, lean_object* v___y_707_){
_start:
{
lean_object* v___x_709_; lean_object* v_env_710_; uint8_t v___x_711_; lean_object* v___x_712_; 
v___x_709_ = lean_st_ref_get(v___y_707_);
v_env_710_ = lean_ctor_get(v___x_709_, 0);
lean_inc_ref(v_env_710_);
lean_dec(v___x_709_);
v___x_711_ = 0;
v___x_712_ = l_Lean_Environment_find_x3f(v_env_710_, v_constName_700_, v___x_711_);
lean_dec_ref(v_env_710_);
if (!lean_is_scalar(v___x_712_))
{
lean_object* v_val_715_; uint8_t v_tag_716_; 
lean_dec(v_constName_700_);
v_val_715_ = lean_ctor_get(v___x_712_, 0);
lean_inc(v_val_715_);
lean_dec_ref_known(v___x_712_, 1);
v_tag_716_ = 0;
struct lean_results_1 _res = {v_val_715_, v_tag_716_};
return _res;
}
else
{
return l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_WF_paramMatcher_spec__2_spec__2_spec__3___redArg(v_constName_700_, v___y_701_, v___y_702_, v___y_703_, v___y_704_, v___y_705_, v___y_706_, v___y_707_);
}
}
}
LEAN_EXPORT lean_object* l_Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_WF_paramMatcher_spec__2_spec__2___boxed(lean_object* v_constName_717_, lean_object* v___y_718_, lean_object* v___y_719_, lean_object* v___y_720_, lean_object* v___y_721_, lean_object* v___y_722_, lean_object* v___y_723_, lean_object* v___y_724_, lean_object* v___y_725_){
_start:
{
lean_object* v_res_726_; 
{
struct lean_results_1 _res = l_Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_WF_paramMatcher_spec__2_spec__2(v_constName_717_, v___y_718_, v___y_719_, v___y_720_, v___y_721_, v___y_722_, v___y_723_, v___y_724_);
v_res_726_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_726_, 0, _res.v0);
}
lean_dec(v___y_724_);
lean_dec_ref(v___y_723_);
lean_dec(v___y_722_);
lean_dec_ref(v___y_721_);
lean_dec(v___y_720_);
lean_dec_ref(v___y_719_);
lean_dec(v___y_718_);
return v_res_726_;
}
}
static lean_object* _init_l_panic___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_WF_paramMatcher_spec__2_spec__3___closed__0(void){
_start:
{
lean_object* v___x_727_; 
v___x_727_ = l_instMonadEIO___redArg();
return v___x_727_;
}
}
LEAN_EXPORT struct lean_results_1 l_panic___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_WF_paramMatcher_spec__2_spec__3(lean_object* v_msg_732_, lean_object* v___y_733_, lean_object* v___y_734_, lean_object* v___y_735_, lean_object* v___y_736_, lean_object* v___y_737_, lean_object* v___y_738_, lean_object* v___y_739_){
_start:
{
lean_object* v___x_741_; lean_object* v___x_742_; lean_object* v_toApplicative_743_; lean_object* v___x_745_; uint8_t v_isShared_746_; uint8_t v_isSharedCheck_807_; 
v___x_741_ = lean_obj_once(&l_panic___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_WF_paramMatcher_spec__2_spec__3___closed__0, &l_panic___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_WF_paramMatcher_spec__2_spec__3___closed__0_once, _init_l_panic___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_WF_paramMatcher_spec__2_spec__3___closed__0);
v___x_742_ = l_StateRefT_x27_instMonad___redArg(v___x_741_);
v_toApplicative_743_ = lean_ctor_get(v___x_742_, 0);
v_isSharedCheck_807_ = !lean_is_exclusive(v___x_742_);
if (v_isSharedCheck_807_ == 0)
{
lean_object* v_unused_808_; 
v_unused_808_ = lean_ctor_get(v___x_742_, 1);
lean_dec(v_unused_808_);
v___x_745_ = v___x_742_;
v_isShared_746_ = v_isSharedCheck_807_;
goto v_resetjp_744_;
}
else
{
lean_inc(v_toApplicative_743_);
lean_dec(v___x_742_);
v___x_745_ = lean_box(0);
v_isShared_746_ = v_isSharedCheck_807_;
goto v_resetjp_744_;
}
v_resetjp_744_:
{
lean_object* v_toFunctor_747_; lean_object* v_toSeq_748_; lean_object* v_toSeqLeft_749_; lean_object* v_toSeqRight_750_; lean_object* v___x_752_; uint8_t v_isShared_753_; uint8_t v_isSharedCheck_805_; 
v_toFunctor_747_ = lean_ctor_get(v_toApplicative_743_, 0);
v_toSeq_748_ = lean_ctor_get(v_toApplicative_743_, 2);
v_toSeqLeft_749_ = lean_ctor_get(v_toApplicative_743_, 3);
v_toSeqRight_750_ = lean_ctor_get(v_toApplicative_743_, 4);
v_isSharedCheck_805_ = !lean_is_exclusive(v_toApplicative_743_);
if (v_isSharedCheck_805_ == 0)
{
lean_object* v_unused_806_; 
v_unused_806_ = lean_ctor_get(v_toApplicative_743_, 1);
lean_dec(v_unused_806_);
v___x_752_ = v_toApplicative_743_;
v_isShared_753_ = v_isSharedCheck_805_;
goto v_resetjp_751_;
}
else
{
lean_inc(v_toSeqRight_750_);
lean_inc(v_toSeqLeft_749_);
lean_inc(v_toSeq_748_);
lean_inc(v_toFunctor_747_);
lean_dec(v_toApplicative_743_);
v___x_752_ = lean_box(0);
v_isShared_753_ = v_isSharedCheck_805_;
goto v_resetjp_751_;
}
v_resetjp_751_:
{
lean_object* v___f_754_; lean_object* v___f_755_; lean_object* v___f_756_; lean_object* v___f_757_; lean_object* v___x_758_; lean_object* v___f_759_; lean_object* v___f_760_; lean_object* v___f_761_; lean_object* v___x_763_; 
v___f_754_ = ((lean_object*)(l_panic___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_WF_paramMatcher_spec__2_spec__3___closed__1));
v___f_755_ = ((lean_object*)(l_panic___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_WF_paramMatcher_spec__2_spec__3___closed__2));
lean_inc_ref(v_toFunctor_747_);
v___f_756_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__0), 6, 1);
lean_closure_set(v___f_756_, 0, v_toFunctor_747_);
v___f_757_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_757_, 0, v_toFunctor_747_);
v___x_758_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_758_, 0, v___f_756_);
lean_ctor_set(v___x_758_, 1, v___f_757_);
v___f_759_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_759_, 0, v_toSeqRight_750_);
v___f_760_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__3), 6, 1);
lean_closure_set(v___f_760_, 0, v_toSeqLeft_749_);
v___f_761_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__4), 6, 1);
lean_closure_set(v___f_761_, 0, v_toSeq_748_);
if (v_isShared_753_ == 0)
{
lean_ctor_set(v___x_752_, 4, v___f_759_);
lean_ctor_set(v___x_752_, 3, v___f_760_);
lean_ctor_set(v___x_752_, 2, v___f_761_);
lean_ctor_set(v___x_752_, 1, v___f_754_);
lean_ctor_set(v___x_752_, 0, v___x_758_);
v___x_763_ = v___x_752_;
goto v_reusejp_762_;
}
else
{
lean_object* v_reuseFailAlloc_804_; 
v_reuseFailAlloc_804_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_804_, 0, v___x_758_);
lean_ctor_set(v_reuseFailAlloc_804_, 1, v___f_754_);
lean_ctor_set(v_reuseFailAlloc_804_, 2, v___f_761_);
lean_ctor_set(v_reuseFailAlloc_804_, 3, v___f_760_);
lean_ctor_set(v_reuseFailAlloc_804_, 4, v___f_759_);
v___x_763_ = v_reuseFailAlloc_804_;
goto v_reusejp_762_;
}
v_reusejp_762_:
{
lean_object* v___x_765_; 
if (v_isShared_746_ == 0)
{
lean_ctor_set(v___x_745_, 1, v___f_755_);
lean_ctor_set(v___x_745_, 0, v___x_763_);
v___x_765_ = v___x_745_;
goto v_reusejp_764_;
}
else
{
lean_object* v_reuseFailAlloc_803_; 
v_reuseFailAlloc_803_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_803_, 0, v___x_763_);
lean_ctor_set(v_reuseFailAlloc_803_, 1, v___f_755_);
v___x_765_ = v_reuseFailAlloc_803_;
goto v_reusejp_764_;
}
v_reusejp_764_:
{
lean_object* v___x_766_; lean_object* v_toApplicative_767_; lean_object* v___x_769_; uint8_t v_isShared_770_; uint8_t v_isSharedCheck_801_; 
v___x_766_ = l_StateRefT_x27_instMonad___redArg(v___x_765_);
v_toApplicative_767_ = lean_ctor_get(v___x_766_, 0);
v_isSharedCheck_801_ = !lean_is_exclusive(v___x_766_);
if (v_isSharedCheck_801_ == 0)
{
lean_object* v_unused_802_; 
v_unused_802_ = lean_ctor_get(v___x_766_, 1);
lean_dec(v_unused_802_);
v___x_769_ = v___x_766_;
v_isShared_770_ = v_isSharedCheck_801_;
goto v_resetjp_768_;
}
else
{
lean_inc(v_toApplicative_767_);
lean_dec(v___x_766_);
v___x_769_ = lean_box(0);
v_isShared_770_ = v_isSharedCheck_801_;
goto v_resetjp_768_;
}
v_resetjp_768_:
{
lean_object* v_toFunctor_771_; lean_object* v_toSeq_772_; lean_object* v_toSeqLeft_773_; lean_object* v_toSeqRight_774_; lean_object* v___x_776_; uint8_t v_isShared_777_; uint8_t v_isSharedCheck_799_; 
v_toFunctor_771_ = lean_ctor_get(v_toApplicative_767_, 0);
v_toSeq_772_ = lean_ctor_get(v_toApplicative_767_, 2);
v_toSeqLeft_773_ = lean_ctor_get(v_toApplicative_767_, 3);
v_toSeqRight_774_ = lean_ctor_get(v_toApplicative_767_, 4);
v_isSharedCheck_799_ = !lean_is_exclusive(v_toApplicative_767_);
if (v_isSharedCheck_799_ == 0)
{
lean_object* v_unused_800_; 
v_unused_800_ = lean_ctor_get(v_toApplicative_767_, 1);
lean_dec(v_unused_800_);
v___x_776_ = v_toApplicative_767_;
v_isShared_777_ = v_isSharedCheck_799_;
goto v_resetjp_775_;
}
else
{
lean_inc(v_toSeqRight_774_);
lean_inc(v_toSeqLeft_773_);
lean_inc(v_toSeq_772_);
lean_inc(v_toFunctor_771_);
lean_dec(v_toApplicative_767_);
v___x_776_ = lean_box(0);
v_isShared_777_ = v_isSharedCheck_799_;
goto v_resetjp_775_;
}
v_resetjp_775_:
{
lean_object* v___f_778_; lean_object* v___f_779_; lean_object* v___f_780_; lean_object* v___f_781_; lean_object* v___x_782_; lean_object* v___f_783_; lean_object* v___f_784_; lean_object* v___f_785_; lean_object* v___x_787_; 
v___f_778_ = ((lean_object*)(l_panic___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_WF_paramMatcher_spec__2_spec__3___closed__3));
v___f_779_ = ((lean_object*)(l_panic___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_WF_paramMatcher_spec__2_spec__3___closed__4));
lean_inc_ref(v_toFunctor_771_);
v___f_780_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__0), 6, 1);
lean_closure_set(v___f_780_, 0, v_toFunctor_771_);
v___f_781_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_781_, 0, v_toFunctor_771_);
v___x_782_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_782_, 0, v___f_780_);
lean_ctor_set(v___x_782_, 1, v___f_781_);
v___f_783_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_783_, 0, v_toSeqRight_774_);
v___f_784_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__3), 6, 1);
lean_closure_set(v___f_784_, 0, v_toSeqLeft_773_);
v___f_785_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__4), 6, 1);
lean_closure_set(v___f_785_, 0, v_toSeq_772_);
if (v_isShared_777_ == 0)
{
lean_ctor_set(v___x_776_, 4, v___f_783_);
lean_ctor_set(v___x_776_, 3, v___f_784_);
lean_ctor_set(v___x_776_, 2, v___f_785_);
lean_ctor_set(v___x_776_, 1, v___f_778_);
lean_ctor_set(v___x_776_, 0, v___x_782_);
v___x_787_ = v___x_776_;
goto v_reusejp_786_;
}
else
{
lean_object* v_reuseFailAlloc_798_; 
v_reuseFailAlloc_798_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_798_, 0, v___x_782_);
lean_ctor_set(v_reuseFailAlloc_798_, 1, v___f_778_);
lean_ctor_set(v_reuseFailAlloc_798_, 2, v___f_785_);
lean_ctor_set(v_reuseFailAlloc_798_, 3, v___f_784_);
lean_ctor_set(v_reuseFailAlloc_798_, 4, v___f_783_);
v___x_787_ = v_reuseFailAlloc_798_;
goto v_reusejp_786_;
}
v_reusejp_786_:
{
lean_object* v___x_789_; 
if (v_isShared_770_ == 0)
{
lean_ctor_set(v___x_769_, 1, v___f_779_);
lean_ctor_set(v___x_769_, 0, v___x_787_);
v___x_789_ = v___x_769_;
goto v_reusejp_788_;
}
else
{
lean_object* v_reuseFailAlloc_797_; 
v_reuseFailAlloc_797_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_797_, 0, v___x_787_);
lean_ctor_set(v_reuseFailAlloc_797_, 1, v___f_779_);
v___x_789_ = v_reuseFailAlloc_797_;
goto v_reusejp_788_;
}
v_reusejp_788_:
{
lean_object* v___x_790_; lean_object* v___x_791_; lean_object* v___x_792_; lean_object* v___x_793_; lean_object* v___x_794_; lean_object* v___x_10692__overap_795_; lean_object* v___x_796_; 
v___x_790_ = l_StateRefT_x27_instMonad___redArg(v___x_789_);
v___x_791_ = l_ReaderT_instMonad___redArg(v___x_790_);
v___x_792_ = l_ReaderT_instMonad___redArg(v___x_791_);
v___x_793_ = l_Lean_Meta_Match_instInhabitedAltParamInfo_default;
v___x_794_ = l_instInhabitedOfMonad___redArg(v___x_792_, v___x_793_);
v___x_10692__overap_795_ = lean_panic_fn_borrowed(v___x_794_, v_msg_732_);
lean_dec(v___x_794_);
lean_inc(v___y_739_);
lean_inc_ref(v___y_738_);
lean_inc(v___y_737_);
lean_inc_ref(v___y_736_);
lean_inc(v___y_735_);
lean_inc_ref(v___y_734_);
lean_inc(v___y_733_);
v___x_796_ = lean_apply_8(v___x_10692__overap_795_, v___y_733_, v___y_734_, v___y_735_, v___y_736_, v___y_737_, v___y_738_, v___y_739_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_796_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_796_);
lean_dec_ref(v___x_796_);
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
LEAN_EXPORT lean_object* l_panic___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_WF_paramMatcher_spec__2_spec__3___boxed(lean_object* v_msg_809_, lean_object* v___y_810_, lean_object* v___y_811_, lean_object* v___y_812_, lean_object* v___y_813_, lean_object* v___y_814_, lean_object* v___y_815_, lean_object* v___y_816_, lean_object* v___y_817_){
_start:
{
lean_object* v_res_818_; 
{
struct lean_results_1 _res = l_panic___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_WF_paramMatcher_spec__2_spec__3(v_msg_809_, v___y_810_, v___y_811_, v___y_812_, v___y_813_, v___y_814_, v___y_815_, v___y_816_);
v_res_818_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_818_, 0, _res.v0);
}
lean_dec(v___y_816_);
lean_dec_ref(v___y_815_);
lean_dec(v___y_814_);
lean_dec_ref(v___y_813_);
lean_dec(v___y_812_);
lean_dec_ref(v___y_811_);
lean_dec(v___y_810_);
return v_res_818_;
}
}
static lean_object* _init_l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_WF_paramMatcher_spec__2_spec__5___closed__3(void){
_start:
{
lean_object* v___x_822_; lean_object* v___x_823_; lean_object* v___x_824_; lean_object* v___x_825_; lean_object* v___x_826_; lean_object* v___x_827_; 
v___x_822_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_WF_paramMatcher_spec__2_spec__5___closed__2));
v___x_823_ = lean_unsigned_to_nat(53u);
v___x_824_ = lean_unsigned_to_nat(62u);
v___x_825_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_WF_paramMatcher_spec__2_spec__5___closed__1));
v___x_826_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_WF_paramMatcher_spec__2_spec__5___closed__0));
v___x_827_ = l_mkPanicMessageWithDecl(v___x_826_, v___x_825_, v___x_824_, v___x_823_, v___x_822_);
return v___x_827_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_WF_paramMatcher_spec__2_spec__5(size_t v_sz_828_, size_t v_i_829_, lean_object* v_bs_830_, lean_object* v___y_831_, lean_object* v___y_832_, lean_object* v___y_833_, lean_object* v___y_834_, lean_object* v___y_835_, lean_object* v___y_836_, lean_object* v___y_837_){
_start:
{
uint8_t v___x_839_; 
v___x_839_ = lean_usize_dec_lt(v_i_829_, v_sz_828_);
if (v___x_839_ == 0)
{
uint8_t v_tag_840_; 
v_tag_840_ = 0;
struct lean_results_1 _res = {v_bs_830_, v_tag_840_};
return _res;
}
else
{
lean_object* v_v_841_; lean_object* v___x_842_; lean_object* v_bs_x27_843_; lean_object* v_a_845_; lean_object* v___y_851_; uint8_t v___y_852_; 
v_v_841_ = lean_array_uget(v_bs_830_, v_i_829_);
v___x_842_ = lean_unsigned_to_nat(0u);
v_bs_x27_843_ = lean_array_uset(v_bs_830_, v_i_829_, v___x_842_);
{
struct lean_results_1 _res = l_Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_WF_paramMatcher_spec__2_spec__2(v_v_841_, v___y_831_, v___y_832_, v___y_833_, v___y_834_, v___y_835_, v___y_836_, v___y_837_);
v___y_851_ = _res.v0;
v___y_852_ = _res.v1;
}
if (v___y_852_ == 0)
{
if (lean_obj_tag(v___y_851_) == 6)
{
lean_object* v_val_853_; lean_object* v_numFields_854_; uint8_t v___x_855_; lean_object* v___x_856_; 
v_val_853_ = lean_ctor_get(v___y_851_, 0);
lean_inc_ref(v_val_853_);
lean_dec_ref_known(v___y_851_, 1);
v_numFields_854_ = lean_ctor_get(v_val_853_, 4);
lean_inc(v_numFields_854_);
lean_dec_ref(v_val_853_);
v___x_855_ = 0;
v___x_856_ = lean_alloc_ctor(0, 2, 1);
lean_ctor_set(v___x_856_, 0, v_numFields_854_);
lean_ctor_set(v___x_856_, 1, v___x_842_);
lean_ctor_set_uint8(v___x_856_, sizeof(void*)*2, v___x_855_);
v_a_845_ = v___x_856_;
goto v___jp_844_;
}
else
{
lean_object* v___x_857_; lean_object* v___y_858_; uint8_t v___y_859_; 
lean_dec(v___y_851_);
v___x_857_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_WF_paramMatcher_spec__2_spec__5___closed__3, &l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_WF_paramMatcher_spec__2_spec__5___closed__3_once, _init_l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_WF_paramMatcher_spec__2_spec__5___closed__3);
{
struct lean_results_1 _res = l_panic___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_WF_paramMatcher_spec__2_spec__3(v___x_857_, v___y_831_, v___y_832_, v___y_833_, v___y_834_, v___y_835_, v___y_836_, v___y_837_);
v___y_858_ = _res.v0;
v___y_859_ = _res.v1;
}
if (v___y_859_ == 0)
{
v_a_845_ = v___y_858_;
goto v___jp_844_;
}
else
{
uint8_t v_tag_860_; 
lean_dec_ref(v_bs_x27_843_);
v_tag_860_ = 1;
struct lean_results_1 _res = {v___y_858_, v_tag_860_};
return _res;
}
}
}
else
{
uint8_t v_tag_861_; 
lean_dec_ref(v_bs_x27_843_);
v_tag_861_ = 1;
struct lean_results_1 _res = {v___y_851_, v_tag_861_};
return _res;
}
v___jp_844_:
{
size_t v___x_846_; size_t v___x_847_; lean_object* v___x_848_; 
v___x_846_ = ((size_t)1ULL);
v___x_847_ = lean_usize_add(v_i_829_, v___x_846_);
v___x_848_ = lean_array_uset(v_bs_x27_843_, v_i_829_, v_a_845_);
v_i_829_ = v___x_847_;
v_bs_830_ = v___x_848_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_WF_paramMatcher_spec__2_spec__5___boxed(lean_object* v_sz_862_, lean_object* v_i_863_, lean_object* v_bs_864_, lean_object* v___y_865_, lean_object* v___y_866_, lean_object* v___y_867_, lean_object* v___y_868_, lean_object* v___y_869_, lean_object* v___y_870_, lean_object* v___y_871_, lean_object* v___y_872_){
_start:
{
size_t v_sz_boxed_873_; size_t v_i_boxed_874_; lean_object* v_res_875_; 
v_sz_boxed_873_ = lean_unbox_usize(v_sz_862_);
lean_dec(v_sz_862_);
v_i_boxed_874_ = lean_unbox_usize(v_i_863_);
lean_dec(v_i_863_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_WF_paramMatcher_spec__2_spec__5(v_sz_boxed_873_, v_i_boxed_874_, v_bs_864_, v___y_865_, v___y_866_, v___y_867_, v___y_868_, v___y_869_, v___y_870_, v___y_871_);
v_res_875_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_875_, 0, _res.v0);
}
lean_dec(v___y_871_);
lean_dec_ref(v___y_870_);
lean_dec(v___y_869_);
lean_dec_ref(v___y_868_);
lean_dec(v___y_867_);
lean_dec_ref(v___y_866_);
lean_dec(v___y_865_);
return v_res_875_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_getMatcherInfo_x3f___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_WF_paramMatcher_spec__2_spec__4___redArg(lean_object* v_declName_876_, lean_object* v___y_877_){
_start:
{
lean_object* v___x_879_; lean_object* v_env_880_; lean_object* v___x_881_; uint8_t v_tag_882_; 
v___x_879_ = lean_st_ref_get(v___y_877_);
v_env_880_ = lean_ctor_get(v___x_879_, 0);
lean_inc_ref(v_env_880_);
lean_dec(v___x_879_);
v___x_881_ = l_Lean_Meta_Match_Extension_getMatcherInfo_x3f(v_env_880_, v_declName_876_);
lean_dec_ref(v_env_880_);
v_tag_882_ = 0;
struct lean_results_1 _res = {v___x_881_, v_tag_882_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_getMatcherInfo_x3f___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_WF_paramMatcher_spec__2_spec__4___redArg___boxed(lean_object* v_declName_883_, lean_object* v___y_884_, lean_object* v___y_885_){
_start:
{
lean_object* v_res_886_; 
{
struct lean_results_1 _res = l_Lean_Meta_getMatcherInfo_x3f___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_WF_paramMatcher_spec__2_spec__4___redArg(v_declName_883_, v___y_884_);
v_res_886_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_886_, 0, _res.v0);
}
lean_dec(v___y_884_);
return v_res_886_;
}
}
static lean_object* _init_l_Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_WF_paramMatcher_spec__2___closed__0(void){
_start:
{
lean_object* v___x_887_; lean_object* v___x_888_; lean_object* v___x_889_; 
v___x_887_ = lean_box(0);
v___x_888_ = lean_unsigned_to_nat(16u);
v___x_889_ = lean_mk_array(v___x_888_, v___x_887_);
return v___x_889_;
}
}
static lean_object* _init_l_Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_WF_paramMatcher_spec__2___closed__1(void){
_start:
{
lean_object* v___x_890_; lean_object* v___x_891_; lean_object* v___x_892_; 
v___x_890_ = lean_obj_once(&l_Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_WF_paramMatcher_spec__2___closed__0, &l_Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_WF_paramMatcher_spec__2___closed__0_once, _init_l_Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_WF_paramMatcher_spec__2___closed__0);
v___x_891_ = lean_unsigned_to_nat(0u);
v___x_892_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_892_, 0, v___x_891_);
lean_ctor_set(v___x_892_, 1, v___x_890_);
return v___x_892_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_WF_paramMatcher_spec__2(lean_object* v_e_895_, uint8_t v_alsoCasesOn_896_, lean_object* v___y_897_, lean_object* v___y_898_, lean_object* v___y_899_, lean_object* v___y_900_, lean_object* v___y_901_, lean_object* v___y_902_, lean_object* v___y_903_){
_start:
{
uint8_t v___x_908_; 
v___x_908_ = l_Lean_Expr_isApp(v_e_895_);
if (v___x_908_ == 0)
{
lean_object* v___x_909_; uint8_t v_tag_910_; 
v___x_909_ = lean_box(0);
v_tag_910_ = 0;
struct lean_results_1 _res = {v___x_909_, v_tag_910_};
return _res;
}
else
{
lean_object* v___x_911_; 
v___x_911_ = l_Lean_Expr_getAppFn(v_e_895_);
if (lean_ptr_tag(v___x_911_) == 4)
{
lean_object* v_declName_912_; lean_object* v_us_913_; lean_object* v___x_914_; lean_object* v___y_915_; uint8_t v___y_916_; 
v_declName_912_ = lean_ctor_get(v___x_911_, 0);
lean_inc_n(v_declName_912_, 2);
v_us_913_ = lean_ctor_get(v___x_911_, 1);
lean_inc(v_us_913_);
lean_dec_ref_known(v___x_911_, 2);
v___x_914_ = l_Lean_instInhabitedExpr;
{
struct lean_results_1 _res = l_Lean_Meta_getMatcherInfo_x3f___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_WF_paramMatcher_spec__2_spec__4___redArg(v_declName_912_, v___y_903_);
v___y_915_ = _res.v0;
v___y_916_ = _res.v1;
}
if (lean_obj_tag(v___y_915_) == 1)
{
lean_object* v_val_917_; lean_object* v___x_919_; uint8_t v_isShared_920_; uint8_t v_isSharedCheck_951_; 
v_val_917_ = lean_ctor_get(v___y_915_, 0);
v_isSharedCheck_951_ = !lean_is_exclusive(v___y_915_);
if (v_isSharedCheck_951_ == 0)
{
v___x_919_ = v___y_915_;
v_isShared_920_ = v_isSharedCheck_951_;
goto v_resetjp_918_;
}
else
{
lean_inc(v_val_917_);
lean_dec(v___y_915_);
v___x_919_ = lean_box(0);
v_isShared_920_ = v_isSharedCheck_951_;
goto v_resetjp_918_;
}
v_resetjp_918_:
{
lean_object* v___x_921_; lean_object* v___x_922_; lean_object* v___x_923_; lean_object* v___x_924_; uint8_t v___x_925_; 
v___x_921_ = l_Lean_Expr_getAppNumArgs(v_e_895_);
v___x_922_ = l___private_Lean_Expr_0__Lean_Expr_getAppArgsAux(v___x_921_, v_e_895_);
lean_dec(v___x_921_);
v___x_923_ = lean_array_get_size(v___x_922_);
v___x_924_ = l_Lean_Meta_Match_MatcherInfo_arity(v_val_917_);
v___x_925_ = lean_nat_dec_lt(v___x_923_, v___x_924_);
lean_dec(v___x_924_);
if (v___x_925_ == 0)
{
lean_object* v_numParams_926_; lean_object* v_numDiscrs_927_; lean_object* v___x_928_; lean_object* v___x_929_; lean_object* v___x_930_; lean_object* v___x_931_; lean_object* v___x_932_; lean_object* v___x_933_; lean_object* v___x_934_; lean_object* v___x_935_; lean_object* v___x_936_; lean_object* v___x_937_; lean_object* v___x_938_; lean_object* v___x_939_; lean_object* v___x_940_; lean_object* v___x_941_; lean_object* v___x_942_; lean_object* v___x_943_; lean_object* v___x_944_; lean_object* v___x_946_; 
v_numParams_926_ = lean_ctor_get(v_val_917_, 0);
v_numDiscrs_927_ = lean_ctor_get(v_val_917_, 1);
v___x_928_ = lean_array_mk(v_us_913_);
v___x_929_ = lean_unsigned_to_nat(0u);
lean_inc(v_numParams_926_);
v___x_930_ = l_Array_extract___redArg(v___x_922_, v___x_929_, v_numParams_926_);
v___x_931_ = l_Lean_Meta_Match_MatcherInfo_getMotivePos(v_val_917_);
v___x_932_ = lean_array_get(v___x_914_, v___x_922_, v___x_931_);
lean_dec(v___x_931_);
v___x_933_ = lean_unsigned_to_nat(1u);
v___x_934_ = lean_nat_add(v_numParams_926_, v___x_933_);
v___x_935_ = lean_nat_add(v___x_934_, v_numDiscrs_927_);
lean_inc(v___x_935_);
lean_inc_ref_n(v___x_922_, 2);
v___x_936_ = l_Array_toSubarray___redArg(v___x_922_, v___x_934_, v___x_935_);
v___x_937_ = l_Subarray_copy___redArg(v___x_936_);
v___x_938_ = l_Lean_Meta_Match_MatcherInfo_numAlts(v_val_917_);
v___x_939_ = lean_nat_add(v___x_935_, v___x_938_);
lean_dec(v___x_938_);
lean_inc(v___x_939_);
v___x_940_ = l_Array_toSubarray___redArg(v___x_922_, v___x_935_, v___x_939_);
v___x_941_ = l_Subarray_copy___redArg(v___x_940_);
v___x_942_ = l_Array_toSubarray___redArg(v___x_922_, v___x_939_, v___x_923_);
v___x_943_ = l_Subarray_copy___redArg(v___x_942_);
v___x_944_ = lean_alloc_ctor(0, 8, 0);
lean_ctor_set(v___x_944_, 0, v_val_917_);
lean_ctor_set(v___x_944_, 1, v_declName_912_);
lean_ctor_set(v___x_944_, 2, v___x_928_);
lean_ctor_set(v___x_944_, 3, v___x_930_);
lean_ctor_set(v___x_944_, 4, v___x_932_);
lean_ctor_set(v___x_944_, 5, v___x_937_);
lean_ctor_set(v___x_944_, 6, v___x_941_);
lean_ctor_set(v___x_944_, 7, v___x_943_);
if (v_isShared_920_ == 0)
{
lean_ctor_set(v___x_919_, 0, v___x_944_);
v___x_946_ = v___x_919_;
goto v_reusejp_945_;
}
else
{
lean_object* v_reuseFailAlloc_948_; 
v_reuseFailAlloc_948_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_948_, 0, v___x_944_);
v___x_946_ = v_reuseFailAlloc_948_;
goto v_reusejp_945_;
}
v_reusejp_945_:
{
uint8_t v_tag_947_; 
v_tag_947_ = 0;
struct lean_results_1 _res = {v___x_946_, v_tag_947_};
return _res;
}
}
else
{
lean_object* v___x_949_; uint8_t v_tag_950_; 
lean_dec_ref(v___x_922_);
lean_del_object(v___x_919_);
lean_dec(v_val_917_);
lean_dec(v_us_913_);
lean_dec(v_declName_912_);
v___x_949_ = lean_box(0);
v_tag_950_ = 0;
struct lean_results_1 _res = {v___x_949_, v_tag_950_};
return _res;
}
}
}
else
{
lean_object* v___x_952_; 
lean_dec(v___y_915_);
v___x_952_ = lean_st_ref_get(v___y_903_);
if (v_alsoCasesOn_896_ == 0)
{
lean_dec(v___x_952_);
lean_dec(v_us_913_);
lean_dec(v_declName_912_);
goto v___jp_905_;
}
else
{
lean_object* v_env_953_; uint8_t v___x_954_; 
v_env_953_ = lean_ctor_get(v___x_952_, 0);
lean_inc_ref(v_env_953_);
lean_dec(v___x_952_);
lean_inc(v_declName_912_);
v___x_954_ = l_Lean_isCasesOnRecursor(v_env_953_, v_declName_912_);
lean_dec_ref(v_env_953_);
if (v___x_954_ == 0)
{
lean_dec(v_us_913_);
lean_dec(v_declName_912_);
goto v___jp_905_;
}
else
{
lean_object* v_indName_955_; lean_object* v___y_956_; uint8_t v___y_957_; 
v_indName_955_ = l_Lean_Name_getPrefix(v_declName_912_);
{
struct lean_results_1 _res = l_Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_WF_paramMatcher_spec__2_spec__2(v_indName_955_, v___y_897_, v___y_898_, v___y_899_, v___y_900_, v___y_901_, v___y_902_, v___y_903_);
v___y_956_ = _res.v0;
v___y_957_ = _res.v1;
}
if (v___y_957_ == 0)
{
if (lean_obj_tag(v___y_956_) == 5)
{
lean_object* v_val_958_; lean_object* v___x_960_; uint8_t v_isShared_961_; uint8_t v_isSharedCheck_1023_; 
v_val_958_ = lean_ctor_get(v___y_956_, 0);
v_isSharedCheck_1023_ = !lean_is_exclusive(v___y_956_);
if (v_isSharedCheck_1023_ == 0)
{
v___x_960_ = v___y_956_;
v_isShared_961_ = v_isSharedCheck_1023_;
goto v_resetjp_959_;
}
else
{
lean_inc(v_val_958_);
lean_dec(v___y_956_);
v___x_960_ = lean_box(0);
v_isShared_961_ = v_isSharedCheck_1023_;
goto v_resetjp_959_;
}
v_resetjp_959_:
{
lean_object* v_toConstantVal_962_; lean_object* v_numParams_963_; lean_object* v_numIndices_964_; lean_object* v_ctors_965_; lean_object* v___x_966_; lean_object* v___x_967_; lean_object* v___x_968_; lean_object* v___x_969_; lean_object* v___x_970_; lean_object* v___x_971_; lean_object* v___x_972_; lean_object* v___x_973_; lean_object* v___x_974_; uint8_t v___x_975_; 
v_toConstantVal_962_ = lean_ctor_get(v_val_958_, 0);
lean_inc_ref(v_toConstantVal_962_);
v_numParams_963_ = lean_ctor_get(v_val_958_, 1);
lean_inc(v_numParams_963_);
v_numIndices_964_ = lean_ctor_get(v_val_958_, 2);
lean_inc(v_numIndices_964_);
v_ctors_965_ = lean_ctor_get(v_val_958_, 4);
lean_inc(v_ctors_965_);
v___x_966_ = l_Lean_Expr_getAppNumArgs(v_e_895_);
v___x_967_ = l___private_Lean_Expr_0__Lean_Expr_getAppArgsAux(v___x_966_, v_e_895_);
lean_dec(v___x_966_);
v___x_968_ = lean_unsigned_to_nat(1u);
v___x_969_ = lean_nat_add(v_numParams_963_, v___x_968_);
v___x_970_ = lean_nat_add(v___x_969_, v_numIndices_964_);
v___x_971_ = lean_nat_add(v___x_970_, v___x_968_);
lean_dec(v___x_970_);
v___x_972_ = l_Lean_InductiveVal_numCtors(v_val_958_);
lean_dec_ref(v_val_958_);
v___x_973_ = lean_nat_add(v___x_971_, v___x_972_);
lean_dec(v___x_972_);
v___x_974_ = lean_array_get_size(v___x_967_);
v___x_975_ = lean_nat_dec_le(v___x_973_, v___x_974_);
if (v___x_975_ == 0)
{
lean_object* v___x_976_; uint8_t v_tag_977_; 
lean_dec(v___x_973_);
lean_dec(v___x_971_);
lean_dec(v___x_969_);
lean_dec_ref(v___x_967_);
lean_dec(v_ctors_965_);
lean_dec(v_numIndices_964_);
lean_dec(v_numParams_963_);
lean_dec_ref(v_toConstantVal_962_);
lean_del_object(v___x_960_);
lean_dec(v_us_913_);
lean_dec(v_declName_912_);
v___x_976_ = lean_box(0);
v_tag_977_ = 0;
struct lean_results_1 _res = {v___x_976_, v_tag_977_};
return _res;
}
else
{
lean_object* v___x_978_; lean_object* v_params_979_; lean_object* v_motive_980_; lean_object* v_discrs_981_; lean_object* v___x_982_; lean_object* v___x_983_; lean_object* v_discrInfos_984_; lean_object* v_alts_985_; lean_object* v___y_987_; lean_object* v___y_988_; lean_object* v_lower_1014_; lean_object* v_upper_1015_; uint8_t v___x_1022_; 
v___x_978_ = lean_unsigned_to_nat(0u);
lean_inc(v_numParams_963_);
lean_inc_ref_n(v___x_967_, 3);
v_params_979_ = l_Array_toSubarray___redArg(v___x_967_, v___x_978_, v_numParams_963_);
v_motive_980_ = lean_array_get(v___x_914_, v___x_967_, v_numParams_963_);
lean_dec(v_numParams_963_);
lean_inc(v___x_971_);
v_discrs_981_ = l_Array_toSubarray___redArg(v___x_967_, v___x_969_, v___x_971_);
v___x_982_ = lean_nat_add(v_numIndices_964_, v___x_968_);
lean_dec(v_numIndices_964_);
v___x_983_ = lean_box(0);
v_discrInfos_984_ = lean_mk_array(v___x_982_, v___x_983_);
lean_inc(v___x_973_);
v_alts_985_ = l_Array_toSubarray___redArg(v___x_967_, v___x_971_, v___x_973_);
v___x_1022_ = lean_nat_dec_le(v___x_973_, v___x_978_);
if (v___x_1022_ == 0)
{
v_lower_1014_ = v___x_973_;
v_upper_1015_ = v___x_974_;
goto v___jp_1013_;
}
else
{
lean_dec(v___x_973_);
v_lower_1014_ = v___x_978_;
v_upper_1015_ = v___x_974_;
goto v___jp_1013_;
}
v___jp_986_:
{
lean_object* v___x_989_; size_t v_sz_990_; size_t v___x_991_; lean_object* v___y_992_; uint8_t v___y_993_; 
v___x_989_ = lean_array_mk(v_ctors_965_);
v_sz_990_ = lean_array_size(v___x_989_);
v___x_991_ = ((size_t)0ULL);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_WF_paramMatcher_spec__2_spec__5(v_sz_990_, v___x_991_, v___x_989_, v___y_897_, v___y_898_, v___y_899_, v___y_900_, v___y_901_, v___y_902_, v___y_903_);
v___y_992_ = _res.v0;
v___y_993_ = _res.v1;
}
if (v___y_993_ == 0)
{
lean_object* v_start_994_; lean_object* v_stop_995_; lean_object* v_start_996_; lean_object* v_stop_997_; lean_object* v___x_998_; lean_object* v___x_999_; lean_object* v___x_1000_; lean_object* v___x_1001_; lean_object* v___x_1002_; lean_object* v___x_1003_; lean_object* v___x_1004_; lean_object* v___x_1005_; lean_object* v___x_1006_; lean_object* v___x_1007_; lean_object* v___x_1009_; 
v_start_994_ = lean_ctor_get(v_params_979_, 1);
v_stop_995_ = lean_ctor_get(v_params_979_, 2);
v_start_996_ = lean_ctor_get(v_discrs_981_, 1);
v_stop_997_ = lean_ctor_get(v_discrs_981_, 2);
v___x_998_ = lean_nat_sub(v_stop_995_, v_start_994_);
v___x_999_ = lean_nat_sub(v_stop_997_, v_start_996_);
v___x_1000_ = lean_obj_once(&l_Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_WF_paramMatcher_spec__2___closed__1, &l_Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_WF_paramMatcher_spec__2___closed__1_once, _init_l_Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_WF_paramMatcher_spec__2___closed__1);
v___x_1001_ = lean_alloc_ctor(0, 6, 0);
lean_ctor_set(v___x_1001_, 0, v___x_998_);
lean_ctor_set(v___x_1001_, 1, v___x_999_);
lean_ctor_set(v___x_1001_, 2, v___y_992_);
lean_ctor_set(v___x_1001_, 3, v___y_988_);
lean_ctor_set(v___x_1001_, 4, v_discrInfos_984_);
lean_ctor_set(v___x_1001_, 5, v___x_1000_);
v___x_1002_ = lean_array_mk(v_us_913_);
v___x_1003_ = l_Subarray_copy___redArg(v_params_979_);
v___x_1004_ = l_Subarray_copy___redArg(v_discrs_981_);
v___x_1005_ = l_Subarray_copy___redArg(v_alts_985_);
v___x_1006_ = l_Subarray_copy___redArg(v___y_987_);
v___x_1007_ = lean_alloc_ctor(0, 8, 0);
lean_ctor_set(v___x_1007_, 0, v___x_1001_);
lean_ctor_set(v___x_1007_, 1, v_declName_912_);
lean_ctor_set(v___x_1007_, 2, v___x_1002_);
lean_ctor_set(v___x_1007_, 3, v___x_1003_);
lean_ctor_set(v___x_1007_, 4, v_motive_980_);
lean_ctor_set(v___x_1007_, 5, v___x_1004_);
lean_ctor_set(v___x_1007_, 6, v___x_1005_);
lean_ctor_set(v___x_1007_, 7, v___x_1006_);
if (v_isShared_961_ == 0)
{
lean_ctor_set_tag(v___x_960_, 1);
lean_ctor_set(v___x_960_, 0, v___x_1007_);
v___x_1009_ = v___x_960_;
goto v_reusejp_1008_;
}
else
{
lean_object* v_reuseFailAlloc_1011_; 
v_reuseFailAlloc_1011_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1011_, 0, v___x_1007_);
v___x_1009_ = v_reuseFailAlloc_1011_;
goto v_reusejp_1008_;
}
v_reusejp_1008_:
{
uint8_t v_tag_1010_; 
v_tag_1010_ = 0;
struct lean_results_1 _res = {v___x_1009_, v_tag_1010_};
return _res;
}
}
else
{
uint8_t v_tag_1012_; 
lean_dec(v___y_988_);
lean_dec_ref(v___y_987_);
lean_dec_ref(v_alts_985_);
lean_dec_ref(v_discrInfos_984_);
lean_dec_ref(v_discrs_981_);
lean_dec(v_motive_980_);
lean_dec_ref(v_params_979_);
lean_del_object(v___x_960_);
lean_dec(v_us_913_);
lean_dec(v_declName_912_);
v_tag_1012_ = 1;
struct lean_results_1 _res = {v___y_992_, v_tag_1012_};
return _res;
}
}
v___jp_1013_:
{
lean_object* v_levelParams_1016_; lean_object* v___x_1017_; lean_object* v___x_1018_; lean_object* v___x_1019_; uint8_t v___x_1020_; 
v_levelParams_1016_ = lean_ctor_get(v_toConstantVal_962_, 1);
lean_inc(v_levelParams_1016_);
lean_dec_ref(v_toConstantVal_962_);
v___x_1017_ = l_Array_toSubarray___redArg(v___x_967_, v_lower_1014_, v_upper_1015_);
v___x_1018_ = l_List_lengthTR___redArg(v_levelParams_1016_);
lean_dec(v_levelParams_1016_);
v___x_1019_ = l_List_lengthTR___redArg(v_us_913_);
v___x_1020_ = lean_nat_dec_eq(v___x_1018_, v___x_1019_);
lean_dec(v___x_1019_);
lean_dec(v___x_1018_);
if (v___x_1020_ == 0)
{
lean_object* v___x_1021_; 
v___x_1021_ = ((lean_object*)(l_Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_WF_paramMatcher_spec__2___closed__2));
v___y_987_ = v___x_1017_;
v___y_988_ = v___x_1021_;
goto v___jp_986_;
}
else
{
v___y_987_ = v___x_1017_;
v___y_988_ = v___x_983_;
goto v___jp_986_;
}
}
}
}
}
else
{
lean_object* v___x_1024_; uint8_t v_tag_1025_; 
lean_dec(v___y_956_);
lean_dec(v_us_913_);
lean_dec(v_declName_912_);
v___x_1024_ = lean_box(0);
v_tag_1025_ = 0;
struct lean_results_1 _res = {v___x_1024_, v_tag_1025_};
return _res;
}
}
else
{
uint8_t v_tag_1026_; 
lean_dec(v_us_913_);
lean_dec(v_declName_912_);
v_tag_1026_ = 1;
struct lean_results_1 _res = {v___y_956_, v_tag_1026_};
return _res;
}
}
}
}
}
else
{
lean_dec_ref(v___x_911_);
goto v___jp_905_;
}
}
v___jp_905_:
{
lean_object* v___x_906_; uint8_t v_tag_907_; 
v___x_906_ = lean_box(0);
v_tag_907_ = 0;
struct lean_results_1 _res = {v___x_906_, v_tag_907_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_WF_paramMatcher_spec__2___boxed(lean_object* v_e_1027_, lean_object* v_alsoCasesOn_1028_, lean_object* v___y_1029_, lean_object* v___y_1030_, lean_object* v___y_1031_, lean_object* v___y_1032_, lean_object* v___y_1033_, lean_object* v___y_1034_, lean_object* v___y_1035_, lean_object* v___y_1036_){
_start:
{
uint8_t v_alsoCasesOn_boxed_1037_; lean_object* v_res_1038_; 
v_alsoCasesOn_boxed_1037_ = lean_unbox(v_alsoCasesOn_1028_);
{
struct lean_results_1 _res = l_Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_WF_paramMatcher_spec__2(v_e_1027_, v_alsoCasesOn_boxed_1037_, v___y_1029_, v___y_1030_, v___y_1031_, v___y_1032_, v___y_1033_, v___y_1034_, v___y_1035_);
v_res_1038_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1038_, 0, _res.v0);
}
lean_dec(v___y_1035_);
lean_dec_ref(v___y_1034_);
lean_dec(v___y_1033_);
lean_dec_ref(v___y_1032_);
lean_dec(v___y_1031_);
lean_dec_ref(v___y_1030_);
lean_dec(v___y_1029_);
lean_dec_ref(v_e_1027_);
return v_res_1038_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_WF_paramMatcher_spec__0___redArg(size_t v_sz_1039_, size_t v_i_1040_, lean_object* v_bs_1041_, lean_object* v___y_1042_, lean_object* v___y_1043_, lean_object* v___y_1044_, lean_object* v___y_1045_){
_start:
{
uint8_t v___x_1047_; 
v___x_1047_ = lean_usize_dec_lt(v_i_1040_, v_sz_1039_);
if (v___x_1047_ == 0)
{
uint8_t v_tag_1048_; 
v_tag_1048_ = 0;
struct lean_results_1 _res = {v_bs_1041_, v_tag_1048_};
return _res;
}
else
{
lean_object* v_v_1049_; lean_object* v___x_1050_; lean_object* v_bs_x27_1051_; lean_object* v___y_1052_; uint8_t v___y_1053_; 
v_v_1049_ = lean_array_uget(v_bs_1041_, v_i_1040_);
v___x_1050_ = lean_unsigned_to_nat(0u);
v_bs_x27_1051_ = lean_array_uset(v_bs_1041_, v_i_1040_, v___x_1050_);
{
struct lean_results_1 _res = l_Lean_Elab_WF_mkWfParam(v_v_1049_, v___y_1042_, v___y_1043_, v___y_1044_, v___y_1045_);
v___y_1052_ = _res.v0;
v___y_1053_ = _res.v1;
}
if (v___y_1053_ == 0)
{
size_t v___x_1054_; size_t v___x_1055_; lean_object* v___x_1056_; 
v___x_1054_ = ((size_t)1ULL);
v___x_1055_ = lean_usize_add(v_i_1040_, v___x_1054_);
v___x_1056_ = lean_array_uset(v_bs_x27_1051_, v_i_1040_, v___y_1052_);
v_i_1040_ = v___x_1055_;
v_bs_1041_ = v___x_1056_;
goto _start;
}
else
{
uint8_t v_tag_1059_; 
lean_dec_ref(v_bs_x27_1051_);
v_tag_1059_ = 1;
struct lean_results_1 _res = {v___y_1052_, v_tag_1059_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_WF_paramMatcher_spec__0___redArg___boxed(lean_object* v_sz_1060_, lean_object* v_i_1061_, lean_object* v_bs_1062_, lean_object* v___y_1063_, lean_object* v___y_1064_, lean_object* v___y_1065_, lean_object* v___y_1066_, lean_object* v___y_1067_){
_start:
{
size_t v_sz_boxed_1068_; size_t v_i_boxed_1069_; lean_object* v_res_1070_; 
v_sz_boxed_1068_ = lean_unbox_usize(v_sz_1060_);
lean_dec(v_sz_1060_);
v_i_boxed_1069_ = lean_unbox_usize(v_i_1061_);
lean_dec(v_i_1061_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_WF_paramMatcher_spec__0___redArg(v_sz_boxed_1068_, v_i_boxed_1069_, v_bs_1062_, v___y_1063_, v___y_1064_, v___y_1065_, v___y_1066_);
v_res_1070_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1070_, 0, _res.v0);
}
lean_dec(v___y_1066_);
lean_dec_ref(v___y_1065_);
lean_dec(v___y_1064_);
lean_dec_ref(v___y_1063_);
return v_res_1070_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_WF_paramMatcher_spec__5___lam__0(uint8_t v___x_1071_, lean_object* v_xs_1072_, lean_object* v_body_1073_, lean_object* v___y_1074_, lean_object* v___y_1075_, lean_object* v___y_1076_, lean_object* v___y_1077_, lean_object* v___y_1078_, lean_object* v___y_1079_, lean_object* v___y_1080_){
_start:
{
size_t v_sz_1082_; size_t v___x_1083_; lean_object* v___y_1084_; uint8_t v___y_1085_; 
v_sz_1082_ = lean_array_size(v_xs_1072_);
v___x_1083_ = ((size_t)0ULL);
lean_inc_ref(v_xs_1072_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_WF_paramMatcher_spec__0___redArg(v_sz_1082_, v___x_1083_, v_xs_1072_, v___y_1077_, v___y_1078_, v___y_1079_, v___y_1080_);
v___y_1084_ = _res.v0;
v___y_1085_ = _res.v1;
}
if (v___y_1085_ == 0)
{
lean_object* v___x_1086_; uint8_t v___x_1087_; uint8_t v___x_1088_; lean_object* v___y_1089_; uint8_t v___y_1090_; 
v___x_1086_ = l_Lean_Expr_replaceFVars(v_body_1073_, v_xs_1072_, v___y_1084_);
lean_dec(v___y_1084_);
v___x_1087_ = 0;
v___x_1088_ = 1;
{
struct lean_results_1 _res = l_Lean_Meta_mkLambdaFVars(v_xs_1072_, v___x_1086_, v___x_1087_, v___x_1071_, v___x_1087_, v___x_1071_, v___x_1088_, v___y_1077_, v___y_1078_, v___y_1079_, v___y_1080_);
v___y_1089_ = _res.v0;
v___y_1090_ = _res.v1;
}
lean_dec_ref(v_xs_1072_);
struct lean_results_1 _res = {v___y_1089_, v___y_1090_};
return _res;
}
else
{
uint8_t v_tag_1091_; 
lean_dec_ref(v_xs_1072_);
v_tag_1091_ = 1;
struct lean_results_1 _res = {v___y_1084_, v_tag_1091_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_WF_paramMatcher_spec__5___lam__0___boxed(lean_object* v___x_1092_, lean_object* v_xs_1093_, lean_object* v_body_1094_, lean_object* v___y_1095_, lean_object* v___y_1096_, lean_object* v___y_1097_, lean_object* v___y_1098_, lean_object* v___y_1099_, lean_object* v___y_1100_, lean_object* v___y_1101_, lean_object* v___y_1102_){
_start:
{
uint8_t v___x_18163__boxed_1103_; lean_object* v_res_1104_; 
v___x_18163__boxed_1103_ = lean_unbox(v___x_1092_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_WF_paramMatcher_spec__5___lam__0(v___x_18163__boxed_1103_, v_xs_1093_, v_body_1094_, v___y_1095_, v___y_1096_, v___y_1097_, v___y_1098_, v___y_1099_, v___y_1100_, v___y_1101_);
v_res_1104_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1104_, 0, _res.v0);
}
lean_dec(v___y_1101_);
lean_dec_ref(v___y_1100_);
lean_dec(v___y_1099_);
lean_dec_ref(v___y_1098_);
lean_dec(v___y_1097_);
lean_dec_ref(v___y_1096_);
lean_dec(v___y_1095_);
lean_dec_ref(v_body_1094_);
return v_res_1104_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_WF_paramMatcher_spec__5(size_t v_sz_1105_, size_t v_i_1106_, lean_object* v_bs_1107_, lean_object* v___y_1108_, lean_object* v___y_1109_, lean_object* v___y_1110_, lean_object* v___y_1111_, lean_object* v___y_1112_, lean_object* v___y_1113_, lean_object* v___y_1114_){
_start:
{
uint8_t v___x_1116_; 
v___x_1116_ = lean_usize_dec_lt(v_i_1106_, v_sz_1105_);
if (v___x_1116_ == 0)
{
uint8_t v_tag_1117_; 
v_tag_1117_ = 0;
struct lean_results_1 _res = {v_bs_1107_, v_tag_1117_};
return _res;
}
else
{
lean_object* v___x_1118_; lean_object* v___f_1119_; lean_object* v_v_1120_; lean_object* v___x_1121_; lean_object* v_bs_x27_1122_; uint8_t v___x_1123_; lean_object* v___y_1124_; uint8_t v___y_1125_; 
v___x_1118_ = lean_box(v___x_1116_);
v___f_1119_ = lean_alloc_closure((void*)(l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_WF_paramMatcher_spec__5___lam__0___boxed), 11, 1);
lean_closure_set(v___f_1119_, 0, v___x_1118_);
v_v_1120_ = lean_array_uget(v_bs_1107_, v_i_1106_);
v___x_1121_ = lean_unsigned_to_nat(0u);
v_bs_x27_1122_ = lean_array_uset(v_bs_1107_, v_i_1106_, v___x_1121_);
v___x_1123_ = 0;
{
struct lean_results_1 _res = l_Lean_Meta_lambdaTelescope___at___00Lean_Elab_WF_paramMatcher_spec__1___redArg(v_v_1120_, v___f_1119_, v___x_1123_, v___y_1108_, v___y_1109_, v___y_1110_, v___y_1111_, v___y_1112_, v___y_1113_, v___y_1114_);
v___y_1124_ = _res.v0;
v___y_1125_ = _res.v1;
}
if (v___y_1125_ == 0)
{
size_t v___x_1126_; size_t v___x_1127_; lean_object* v___x_1128_; 
v___x_1126_ = ((size_t)1ULL);
v___x_1127_ = lean_usize_add(v_i_1106_, v___x_1126_);
v___x_1128_ = lean_array_uset(v_bs_x27_1122_, v_i_1106_, v___y_1124_);
v_i_1106_ = v___x_1127_;
v_bs_1107_ = v___x_1128_;
goto _start;
}
else
{
uint8_t v_tag_1131_; 
lean_dec_ref(v_bs_x27_1122_);
v_tag_1131_ = 1;
struct lean_results_1 _res = {v___y_1124_, v_tag_1131_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_WF_paramMatcher_spec__5___boxed(lean_object* v_sz_1132_, lean_object* v_i_1133_, lean_object* v_bs_1134_, lean_object* v___y_1135_, lean_object* v___y_1136_, lean_object* v___y_1137_, lean_object* v___y_1138_, lean_object* v___y_1139_, lean_object* v___y_1140_, lean_object* v___y_1141_, lean_object* v___y_1142_){
_start:
{
size_t v_sz_boxed_1143_; size_t v_i_boxed_1144_; lean_object* v_res_1145_; 
v_sz_boxed_1143_ = lean_unbox_usize(v_sz_1132_);
lean_dec(v_sz_1132_);
v_i_boxed_1144_ = lean_unbox_usize(v_i_1133_);
lean_dec(v_i_1133_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_WF_paramMatcher_spec__5(v_sz_boxed_1143_, v_i_boxed_1144_, v_bs_1134_, v___y_1135_, v___y_1136_, v___y_1137_, v___y_1138_, v___y_1139_, v___y_1140_, v___y_1141_);
v_res_1145_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1145_, 0, _res.v0);
}
lean_dec(v___y_1141_);
lean_dec_ref(v___y_1140_);
lean_dec(v___y_1139_);
lean_dec_ref(v___y_1138_);
lean_dec(v___y_1137_);
lean_dec_ref(v___y_1136_);
lean_dec(v___y_1135_);
return v_res_1145_;
}
}
LEAN_EXPORT uint8_t l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_Elab_WF_paramMatcher_spec__3(lean_object* v_as_1146_, size_t v_i_1147_, size_t v_stop_1148_){
_start:
{
uint8_t v___x_1149_; 
v___x_1149_ = lean_usize_dec_eq(v_i_1147_, v_stop_1148_);
if (v___x_1149_ == 0)
{
lean_object* v___x_1150_; lean_object* v___x_1151_; 
v___x_1150_ = lean_array_uget_borrowed(v_as_1146_, v_i_1147_);
v___x_1151_ = l_Lean_Elab_WF_isWfParam_x3f(v___x_1150_);
if (!lean_is_scalar(v___x_1151_))
{
uint8_t v___x_1155_; 
lean_dec_ref_known(v___x_1151_, 1);
v___x_1155_ = 1;
return v___x_1155_;
}
else
{
size_t v___x_1152_; size_t v___x_1153_; 
v___x_1152_ = ((size_t)1ULL);
v___x_1153_ = lean_usize_add(v_i_1147_, v___x_1152_);
v_i_1147_ = v___x_1153_;
goto _start;
}
}
else
{
uint8_t v___x_1156_; 
v___x_1156_ = 0;
return v___x_1156_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_Elab_WF_paramMatcher_spec__3___boxed(lean_object* v_as_1157_, lean_object* v_i_1158_, lean_object* v_stop_1159_){
_start:
{
size_t v_i_boxed_1160_; size_t v_stop_boxed_1161_; uint8_t v_res_1162_; lean_object* v_r_1163_; 
v_i_boxed_1160_ = lean_unbox_usize(v_i_1158_);
lean_dec(v_i_1158_);
v_stop_boxed_1161_ = lean_unbox_usize(v_stop_1159_);
lean_dec(v_stop_1159_);
v_res_1162_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_Elab_WF_paramMatcher_spec__3(v_as_1157_, v_i_boxed_1160_, v_stop_boxed_1161_);
lean_dec_ref(v_as_1157_);
v_r_1163_ = lean_box(v_res_1162_);
return v_r_1163_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_WF_paramMatcher(lean_object* v_e_1164_, lean_object* v_a_1165_, lean_object* v_a_1166_, lean_object* v_a_1167_, lean_object* v_a_1168_, lean_object* v_a_1169_, lean_object* v_a_1170_, lean_object* v_a_1171_){
_start:
{
uint8_t v___x_1173_; lean_object* v___y_1174_; uint8_t v___y_1175_; 
v___x_1173_ = 1;
{
struct lean_results_1 _res = l_Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_WF_paramMatcher_spec__2(v_e_1164_, v___x_1173_, v_a_1165_, v_a_1166_, v_a_1167_, v_a_1168_, v_a_1169_, v_a_1170_, v_a_1171_);
v___y_1174_ = _res.v0;
v___y_1175_ = _res.v1;
}
if (v___y_1175_ == 0)
{
if (lean_obj_tag(v___y_1174_) == 1)
{
lean_object* v_val_1179_; lean_object* v___x_1181_; uint8_t v_isShared_1182_; uint8_t v_isSharedCheck_1216_; 
v_val_1179_ = lean_ctor_get(v___y_1174_, 0);
v_isSharedCheck_1216_ = !lean_is_exclusive(v___y_1174_);
if (v_isSharedCheck_1216_ == 0)
{
v___x_1181_ = v___y_1174_;
v_isShared_1182_ = v_isSharedCheck_1216_;
goto v_resetjp_1180_;
}
else
{
lean_inc(v_val_1179_);
lean_dec(v___y_1174_);
v___x_1181_ = lean_box(0);
v_isShared_1182_ = v_isSharedCheck_1216_;
goto v_resetjp_1180_;
}
v_resetjp_1180_:
{
lean_object* v_toMatcherInfo_1183_; lean_object* v_matcherName_1184_; lean_object* v_matcherLevels_1185_; lean_object* v_params_1186_; lean_object* v_motive_1187_; lean_object* v_discrs_1188_; lean_object* v_alts_1189_; lean_object* v_remaining_1190_; lean_object* v___x_1192_; uint8_t v_isShared_1193_; uint8_t v_isSharedCheck_1215_; 
v_toMatcherInfo_1183_ = lean_ctor_get(v_val_1179_, 0);
v_matcherName_1184_ = lean_ctor_get(v_val_1179_, 1);
v_matcherLevels_1185_ = lean_ctor_get(v_val_1179_, 2);
v_params_1186_ = lean_ctor_get(v_val_1179_, 3);
v_motive_1187_ = lean_ctor_get(v_val_1179_, 4);
v_discrs_1188_ = lean_ctor_get(v_val_1179_, 5);
v_alts_1189_ = lean_ctor_get(v_val_1179_, 6);
v_remaining_1190_ = lean_ctor_get(v_val_1179_, 7);
v_isSharedCheck_1215_ = !lean_is_exclusive(v_val_1179_);
if (v_isSharedCheck_1215_ == 0)
{
v___x_1192_ = v_val_1179_;
v_isShared_1193_ = v_isSharedCheck_1215_;
goto v_resetjp_1191_;
}
else
{
lean_inc(v_remaining_1190_);
lean_inc(v_alts_1189_);
lean_inc(v_discrs_1188_);
lean_inc(v_motive_1187_);
lean_inc(v_params_1186_);
lean_inc(v_matcherLevels_1185_);
lean_inc(v_matcherName_1184_);
lean_inc(v_toMatcherInfo_1183_);
lean_dec(v_val_1179_);
v___x_1192_ = lean_box(0);
v_isShared_1193_ = v_isSharedCheck_1215_;
goto v_resetjp_1191_;
}
v_resetjp_1191_:
{
lean_object* v___x_1194_; lean_object* v___x_1195_; uint8_t v___x_1196_; 
v___x_1194_ = lean_unsigned_to_nat(0u);
v___x_1195_ = lean_array_get_size(v_discrs_1188_);
v___x_1196_ = lean_nat_dec_lt(v___x_1194_, v___x_1195_);
if (v___x_1196_ == 0)
{
lean_del_object(v___x_1192_);
lean_dec_ref(v_remaining_1190_);
lean_dec_ref(v_alts_1189_);
lean_dec_ref(v_discrs_1188_);
lean_dec_ref(v_motive_1187_);
lean_dec_ref(v_params_1186_);
lean_dec_ref(v_matcherLevels_1185_);
lean_dec(v_matcherName_1184_);
lean_dec_ref(v_toMatcherInfo_1183_);
lean_del_object(v___x_1181_);
goto v___jp_1176_;
}
else
{
if (v___x_1196_ == 0)
{
lean_del_object(v___x_1192_);
lean_dec_ref(v_remaining_1190_);
lean_dec_ref(v_alts_1189_);
lean_dec_ref(v_discrs_1188_);
lean_dec_ref(v_motive_1187_);
lean_dec_ref(v_params_1186_);
lean_dec_ref(v_matcherLevels_1185_);
lean_dec(v_matcherName_1184_);
lean_dec_ref(v_toMatcherInfo_1183_);
lean_del_object(v___x_1181_);
goto v___jp_1176_;
}
else
{
size_t v___x_1197_; size_t v___x_1198_; uint8_t v___x_1199_; 
v___x_1197_ = ((size_t)0ULL);
v___x_1198_ = lean_usize_of_nat(v___x_1195_);
v___x_1199_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_Elab_WF_paramMatcher_spec__3(v_discrs_1188_, v___x_1197_, v___x_1198_);
if (v___x_1199_ == 0)
{
lean_del_object(v___x_1192_);
lean_dec_ref(v_remaining_1190_);
lean_dec_ref(v_alts_1189_);
lean_dec_ref(v_discrs_1188_);
lean_dec_ref(v_motive_1187_);
lean_dec_ref(v_params_1186_);
lean_dec_ref(v_matcherLevels_1185_);
lean_dec(v_matcherName_1184_);
lean_dec_ref(v_toMatcherInfo_1183_);
lean_del_object(v___x_1181_);
goto v___jp_1176_;
}
else
{
size_t v_sz_1200_; lean_object* v___x_1201_; size_t v_sz_1202_; lean_object* v___y_1203_; uint8_t v___y_1204_; 
v_sz_1200_ = lean_array_size(v_discrs_1188_);
v___x_1201_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_WF_paramMatcher_spec__4(v_sz_1200_, v___x_1197_, v_discrs_1188_);
v_sz_1202_ = lean_array_size(v_alts_1189_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_WF_paramMatcher_spec__5(v_sz_1202_, v___x_1197_, v_alts_1189_, v_a_1165_, v_a_1166_, v_a_1167_, v_a_1168_, v_a_1169_, v_a_1170_, v_a_1171_);
v___y_1203_ = _res.v0;
v___y_1204_ = _res.v1;
}
if (v___y_1204_ == 0)
{
lean_object* v___x_1206_; 
if (v_isShared_1193_ == 0)
{
lean_ctor_set(v___x_1192_, 6, v___y_1203_);
lean_ctor_set(v___x_1192_, 5, v___x_1201_);
v___x_1206_ = v___x_1192_;
goto v_reusejp_1205_;
}
else
{
lean_object* v_reuseFailAlloc_1213_; 
v_reuseFailAlloc_1213_ = lean_alloc_ctor(0, 8, 0);
lean_ctor_set(v_reuseFailAlloc_1213_, 0, v_toMatcherInfo_1183_);
lean_ctor_set(v_reuseFailAlloc_1213_, 1, v_matcherName_1184_);
lean_ctor_set(v_reuseFailAlloc_1213_, 2, v_matcherLevels_1185_);
lean_ctor_set(v_reuseFailAlloc_1213_, 3, v_params_1186_);
lean_ctor_set(v_reuseFailAlloc_1213_, 4, v_motive_1187_);
lean_ctor_set(v_reuseFailAlloc_1213_, 5, v___x_1201_);
lean_ctor_set(v_reuseFailAlloc_1213_, 6, v___y_1203_);
lean_ctor_set(v_reuseFailAlloc_1213_, 7, v_remaining_1190_);
v___x_1206_ = v_reuseFailAlloc_1213_;
goto v_reusejp_1205_;
}
v_reusejp_1205_:
{
lean_object* v___x_1207_; lean_object* v___x_1209_; 
v___x_1207_ = l_Lean_Meta_MatcherApp_toExpr(v___x_1206_);
if (v_isShared_1182_ == 0)
{
lean_ctor_set(v___x_1181_, 0, v___x_1207_);
v___x_1209_ = v___x_1181_;
goto v_reusejp_1208_;
}
else
{
lean_object* v_reuseFailAlloc_1212_; 
v_reuseFailAlloc_1212_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1212_, 0, v___x_1207_);
v___x_1209_ = v_reuseFailAlloc_1212_;
goto v_reusejp_1208_;
}
v_reusejp_1208_:
{
lean_object* v___x_1210_; uint8_t v_tag_1211_; 
v___x_1210_ = lean_alloc_ctor(2, 1, 0);
lean_ctor_set(v___x_1210_, 0, v___x_1209_);
v_tag_1211_ = 0;
struct lean_results_1 _res = {v___x_1210_, v_tag_1211_};
return _res;
}
}
}
else
{
uint8_t v_tag_1214_; 
lean_dec_ref(v___x_1201_);
lean_del_object(v___x_1192_);
lean_dec_ref(v_remaining_1190_);
lean_dec_ref(v_motive_1187_);
lean_dec_ref(v_params_1186_);
lean_dec_ref(v_matcherLevels_1185_);
lean_dec(v_matcherName_1184_);
lean_dec_ref(v_toMatcherInfo_1183_);
lean_del_object(v___x_1181_);
v_tag_1214_ = 1;
struct lean_results_1 _res = {v___y_1203_, v_tag_1214_};
return _res;
}
}
}
}
}
}
}
else
{
lean_object* v___x_1217_; uint8_t v_tag_1218_; 
lean_dec(v___y_1174_);
v___x_1217_ = ((lean_object*)(l_Lean_Elab_WF_paramProj___closed__0));
v_tag_1218_ = 0;
struct lean_results_1 _res = {v___x_1217_, v_tag_1218_};
return _res;
}
v___jp_1176_:
{
lean_object* v___x_1177_; uint8_t v_tag_1178_; 
v___x_1177_ = ((lean_object*)(l_Lean_Elab_WF_paramProj___closed__0));
v_tag_1178_ = 0;
struct lean_results_1 _res = {v___x_1177_, v_tag_1178_};
return _res;
}
}
else
{
uint8_t v_tag_1219_; 
v_tag_1219_ = 1;
struct lean_results_1 _res = {v___y_1174_, v_tag_1219_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_WF_paramMatcher___boxed(lean_object* v_e_1220_, lean_object* v_a_1221_, lean_object* v_a_1222_, lean_object* v_a_1223_, lean_object* v_a_1224_, lean_object* v_a_1225_, lean_object* v_a_1226_, lean_object* v_a_1227_, lean_object* v_a_1228_){
_start:
{
lean_object* v_res_1229_; 
{
struct lean_results_1 _res = l_Lean_Elab_WF_paramMatcher(v_e_1220_, v_a_1221_, v_a_1222_, v_a_1223_, v_a_1224_, v_a_1225_, v_a_1226_, v_a_1227_);
v_res_1229_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1229_, 0, _res.v0);
}
lean_dec(v_a_1227_);
lean_dec_ref(v_a_1226_);
lean_dec(v_a_1225_);
lean_dec_ref(v_a_1224_);
lean_dec(v_a_1223_);
lean_dec_ref(v_a_1222_);
lean_dec(v_a_1221_);
lean_dec_ref(v_e_1220_);
return v_res_1229_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_WF_paramMatcher_spec__0(size_t v_sz_1230_, size_t v_i_1231_, lean_object* v_bs_1232_, lean_object* v___y_1233_, lean_object* v___y_1234_, lean_object* v___y_1235_, lean_object* v___y_1236_, lean_object* v___y_1237_, lean_object* v___y_1238_, lean_object* v___y_1239_){
_start:
{
return l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_WF_paramMatcher_spec__0___redArg(v_sz_1230_, v_i_1231_, v_bs_1232_, v___y_1236_, v___y_1237_, v___y_1238_, v___y_1239_);
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_WF_paramMatcher_spec__0___boxed(lean_object* v_sz_1243_, lean_object* v_i_1244_, lean_object* v_bs_1245_, lean_object* v___y_1246_, lean_object* v___y_1247_, lean_object* v___y_1248_, lean_object* v___y_1249_, lean_object* v___y_1250_, lean_object* v___y_1251_, lean_object* v___y_1252_, lean_object* v___y_1253_){
_start:
{
size_t v_sz_boxed_1254_; size_t v_i_boxed_1255_; lean_object* v_res_1256_; 
v_sz_boxed_1254_ = lean_unbox_usize(v_sz_1243_);
lean_dec(v_sz_1243_);
v_i_boxed_1255_ = lean_unbox_usize(v_i_1244_);
lean_dec(v_i_1244_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_WF_paramMatcher_spec__0(v_sz_boxed_1254_, v_i_boxed_1255_, v_bs_1245_, v___y_1246_, v___y_1247_, v___y_1248_, v___y_1249_, v___y_1250_, v___y_1251_, v___y_1252_);
v_res_1256_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1256_, 0, _res.v0);
}
lean_dec(v___y_1252_);
lean_dec_ref(v___y_1251_);
lean_dec(v___y_1250_);
lean_dec_ref(v___y_1249_);
lean_dec(v___y_1248_);
lean_dec_ref(v___y_1247_);
lean_dec(v___y_1246_);
return v_res_1256_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_getMatcherInfo_x3f___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_WF_paramMatcher_spec__2_spec__4(lean_object* v_declName_1257_, lean_object* v___y_1258_, lean_object* v___y_1259_, lean_object* v___y_1260_, lean_object* v___y_1261_, lean_object* v___y_1262_, lean_object* v___y_1263_, lean_object* v___y_1264_){
_start:
{
return l_Lean_Meta_getMatcherInfo_x3f___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_WF_paramMatcher_spec__2_spec__4___redArg(v_declName_1257_, v___y_1264_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_getMatcherInfo_x3f___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_WF_paramMatcher_spec__2_spec__4___boxed(lean_object* v_declName_1268_, lean_object* v___y_1269_, lean_object* v___y_1270_, lean_object* v___y_1271_, lean_object* v___y_1272_, lean_object* v___y_1273_, lean_object* v___y_1274_, lean_object* v___y_1275_, lean_object* v___y_1276_){
_start:
{
lean_object* v_res_1277_; 
{
struct lean_results_1 _res = l_Lean_Meta_getMatcherInfo_x3f___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_WF_paramMatcher_spec__2_spec__4(v_declName_1268_, v___y_1269_, v___y_1270_, v___y_1271_, v___y_1272_, v___y_1273_, v___y_1274_, v___y_1275_);
v_res_1277_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1277_, 0, _res.v0);
}
lean_dec(v___y_1275_);
lean_dec_ref(v___y_1274_);
lean_dec(v___y_1273_);
lean_dec_ref(v___y_1272_);
lean_dec(v___y_1271_);
lean_dec_ref(v___y_1270_);
lean_dec(v___y_1269_);
return v_res_1277_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_WF_paramMatcher_spec__2_spec__2_spec__3(lean_object* v_00_u03b1_1278_, lean_object* v_constName_1279_, lean_object* v___y_1280_, lean_object* v___y_1281_, lean_object* v___y_1282_, lean_object* v___y_1283_, lean_object* v___y_1284_, lean_object* v___y_1285_, lean_object* v___y_1286_){
_start:
{
return l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_WF_paramMatcher_spec__2_spec__2_spec__3___redArg(v_constName_1279_, v___y_1280_, v___y_1281_, v___y_1282_, v___y_1283_, v___y_1284_, v___y_1285_, v___y_1286_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_WF_paramMatcher_spec__2_spec__2_spec__3___boxed(lean_object* v_00_u03b1_1290_, lean_object* v_constName_1291_, lean_object* v___y_1292_, lean_object* v___y_1293_, lean_object* v___y_1294_, lean_object* v___y_1295_, lean_object* v___y_1296_, lean_object* v___y_1297_, lean_object* v___y_1298_, lean_object* v___y_1299_){
_start:
{
lean_object* v_res_1300_; 
{
struct lean_results_1 _res = l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_WF_paramMatcher_spec__2_spec__2_spec__3(v_00_u03b1_1290_, v_constName_1291_, v___y_1292_, v___y_1293_, v___y_1294_, v___y_1295_, v___y_1296_, v___y_1297_, v___y_1298_);
v_res_1300_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1300_, 0, _res.v0);
}
lean_dec(v___y_1298_);
lean_dec_ref(v___y_1297_);
lean_dec(v___y_1296_);
lean_dec_ref(v___y_1295_);
lean_dec(v___y_1294_);
lean_dec_ref(v___y_1293_);
lean_dec(v___y_1292_);
return v_res_1300_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_WF_paramMatcher_spec__2_spec__2_spec__3_spec__9(lean_object* v_00_u03b1_1301_, lean_object* v_ref_1302_, lean_object* v_constName_1303_, lean_object* v___y_1304_, lean_object* v___y_1305_, lean_object* v___y_1306_, lean_object* v___y_1307_, lean_object* v___y_1308_, lean_object* v___y_1309_, lean_object* v___y_1310_){
_start:
{
return l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_WF_paramMatcher_spec__2_spec__2_spec__3_spec__9___redArg(v_ref_1302_, v_constName_1303_, v___y_1304_, v___y_1305_, v___y_1306_, v___y_1307_, v___y_1308_, v___y_1309_, v___y_1310_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_WF_paramMatcher_spec__2_spec__2_spec__3_spec__9___boxed(lean_object* v_00_u03b1_1314_, lean_object* v_ref_1315_, lean_object* v_constName_1316_, lean_object* v___y_1317_, lean_object* v___y_1318_, lean_object* v___y_1319_, lean_object* v___y_1320_, lean_object* v___y_1321_, lean_object* v___y_1322_, lean_object* v___y_1323_, lean_object* v___y_1324_){
_start:
{
lean_object* v_res_1325_; 
{
struct lean_results_1 _res = l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_WF_paramMatcher_spec__2_spec__2_spec__3_spec__9(v_00_u03b1_1314_, v_ref_1315_, v_constName_1316_, v___y_1317_, v___y_1318_, v___y_1319_, v___y_1320_, v___y_1321_, v___y_1322_, v___y_1323_);
v_res_1325_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1325_, 0, _res.v0);
}
lean_dec(v___y_1323_);
lean_dec_ref(v___y_1322_);
lean_dec(v___y_1321_);
lean_dec_ref(v___y_1320_);
lean_dec(v___y_1319_);
lean_dec_ref(v___y_1318_);
lean_dec(v___y_1317_);
lean_dec(v_ref_1315_);
return v_res_1325_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_WF_paramMatcher_spec__2_spec__2_spec__3_spec__9_spec__11(lean_object* v_00_u03b1_1326_, lean_object* v_ref_1327_, lean_object* v_msg_1328_, lean_object* v_declHint_1329_, lean_object* v___y_1330_, lean_object* v___y_1331_, lean_object* v___y_1332_, lean_object* v___y_1333_, lean_object* v___y_1334_, lean_object* v___y_1335_, lean_object* v___y_1336_){
_start:
{
return l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_WF_paramMatcher_spec__2_spec__2_spec__3_spec__9_spec__11___redArg(v_ref_1327_, v_msg_1328_, v_declHint_1329_, v___y_1330_, v___y_1331_, v___y_1332_, v___y_1333_, v___y_1334_, v___y_1335_, v___y_1336_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_WF_paramMatcher_spec__2_spec__2_spec__3_spec__9_spec__11___boxed(lean_object* v_00_u03b1_1340_, lean_object* v_ref_1341_, lean_object* v_msg_1342_, lean_object* v_declHint_1343_, lean_object* v___y_1344_, lean_object* v___y_1345_, lean_object* v___y_1346_, lean_object* v___y_1347_, lean_object* v___y_1348_, lean_object* v___y_1349_, lean_object* v___y_1350_, lean_object* v___y_1351_){
_start:
{
lean_object* v_res_1352_; 
{
struct lean_results_1 _res = l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_WF_paramMatcher_spec__2_spec__2_spec__3_spec__9_spec__11(v_00_u03b1_1340_, v_ref_1341_, v_msg_1342_, v_declHint_1343_, v___y_1344_, v___y_1345_, v___y_1346_, v___y_1347_, v___y_1348_, v___y_1349_, v___y_1350_);
v_res_1352_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1352_, 0, _res.v0);
}
lean_dec(v___y_1350_);
lean_dec_ref(v___y_1349_);
lean_dec(v___y_1348_);
lean_dec_ref(v___y_1347_);
lean_dec(v___y_1346_);
lean_dec_ref(v___y_1345_);
lean_dec(v___y_1344_);
lean_dec(v_ref_1341_);
return v_res_1352_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_WF_paramMatcher_spec__2_spec__2_spec__3_spec__9_spec__11_spec__12_spec__13(lean_object* v_msg_1353_, lean_object* v_declHint_1354_, lean_object* v___y_1355_, lean_object* v___y_1356_, lean_object* v___y_1357_, lean_object* v___y_1358_, lean_object* v___y_1359_, lean_object* v___y_1360_, lean_object* v___y_1361_){
_start:
{
return l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_WF_paramMatcher_spec__2_spec__2_spec__3_spec__9_spec__11_spec__12_spec__13___redArg(v_msg_1353_, v_declHint_1354_, v___y_1361_);
}
}
LEAN_EXPORT lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_WF_paramMatcher_spec__2_spec__2_spec__3_spec__9_spec__11_spec__12_spec__13___boxed(lean_object* v_msg_1365_, lean_object* v_declHint_1366_, lean_object* v___y_1367_, lean_object* v___y_1368_, lean_object* v___y_1369_, lean_object* v___y_1370_, lean_object* v___y_1371_, lean_object* v___y_1372_, lean_object* v___y_1373_, lean_object* v___y_1374_){
_start:
{
lean_object* v_res_1375_; 
{
struct lean_results_1 _res = l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_WF_paramMatcher_spec__2_spec__2_spec__3_spec__9_spec__11_spec__12_spec__13(v_msg_1365_, v_declHint_1366_, v___y_1367_, v___y_1368_, v___y_1369_, v___y_1370_, v___y_1371_, v___y_1372_, v___y_1373_);
v_res_1375_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1375_, 0, _res.v0);
}
lean_dec(v___y_1373_);
lean_dec_ref(v___y_1372_);
lean_dec(v___y_1371_);
lean_dec_ref(v___y_1370_);
lean_dec(v___y_1369_);
lean_dec_ref(v___y_1368_);
lean_dec(v___y_1367_);
return v_res_1375_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_WF_paramMatcher_spec__2_spec__2_spec__3_spec__9_spec__11_spec__13(lean_object* v_00_u03b1_1376_, lean_object* v_ref_1377_, lean_object* v_msg_1378_, lean_object* v___y_1379_, lean_object* v___y_1380_, lean_object* v___y_1381_, lean_object* v___y_1382_, lean_object* v___y_1383_, lean_object* v___y_1384_, lean_object* v___y_1385_){
_start:
{
return l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_WF_paramMatcher_spec__2_spec__2_spec__3_spec__9_spec__11_spec__13___redArg(v_ref_1377_, v_msg_1378_, v___y_1379_, v___y_1380_, v___y_1381_, v___y_1382_, v___y_1383_, v___y_1384_, v___y_1385_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_WF_paramMatcher_spec__2_spec__2_spec__3_spec__9_spec__11_spec__13___boxed(lean_object* v_00_u03b1_1389_, lean_object* v_ref_1390_, lean_object* v_msg_1391_, lean_object* v___y_1392_, lean_object* v___y_1393_, lean_object* v___y_1394_, lean_object* v___y_1395_, lean_object* v___y_1396_, lean_object* v___y_1397_, lean_object* v___y_1398_, lean_object* v___y_1399_){
_start:
{
lean_object* v_res_1400_; 
{
struct lean_results_1 _res = l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_WF_paramMatcher_spec__2_spec__2_spec__3_spec__9_spec__11_spec__13(v_00_u03b1_1389_, v_ref_1390_, v_msg_1391_, v___y_1392_, v___y_1393_, v___y_1394_, v___y_1395_, v___y_1396_, v___y_1397_, v___y_1398_);
v_res_1400_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1400_, 0, _res.v0);
}
lean_dec(v___y_1398_);
lean_dec_ref(v___y_1397_);
lean_dec(v___y_1396_);
lean_dec_ref(v___y_1395_);
lean_dec(v___y_1394_);
lean_dec_ref(v___y_1393_);
lean_dec(v___y_1392_);
lean_dec(v_ref_1390_);
return v_res_1400_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_WF_paramMatcher_spec__2_spec__2_spec__3_spec__9_spec__11_spec__13_spec__15(lean_object* v_00_u03b1_1401_, lean_object* v_msg_1402_, lean_object* v___y_1403_, lean_object* v___y_1404_, lean_object* v___y_1405_, lean_object* v___y_1406_, lean_object* v___y_1407_, lean_object* v___y_1408_, lean_object* v___y_1409_){
_start:
{
return l_Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_WF_paramMatcher_spec__2_spec__2_spec__3_spec__9_spec__11_spec__13_spec__15___redArg(v_msg_1402_, v___y_1406_, v___y_1407_, v___y_1408_, v___y_1409_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_WF_paramMatcher_spec__2_spec__2_spec__3_spec__9_spec__11_spec__13_spec__15___boxed(lean_object* v_00_u03b1_1413_, lean_object* v_msg_1414_, lean_object* v___y_1415_, lean_object* v___y_1416_, lean_object* v___y_1417_, lean_object* v___y_1418_, lean_object* v___y_1419_, lean_object* v___y_1420_, lean_object* v___y_1421_, lean_object* v___y_1422_){
_start:
{
lean_object* v_res_1423_; 
{
struct lean_results_1 _res = l_Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_WF_paramMatcher_spec__2_spec__2_spec__3_spec__9_spec__11_spec__13_spec__15(v_00_u03b1_1413_, v_msg_1414_, v___y_1415_, v___y_1416_, v___y_1417_, v___y_1418_, v___y_1419_, v___y_1420_, v___y_1421_);
v_res_1423_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1423_, 0, _res.v0);
}
lean_dec(v___y_1421_);
lean_dec_ref(v___y_1420_);
lean_dec(v___y_1419_);
lean_dec_ref(v___y_1418_);
lean_dec(v___y_1417_);
lean_dec_ref(v___y_1416_);
lean_dec(v___y_1415_);
return v_res_1423_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_PreDefinition_WF_Preprocess_0____regBuiltin_Lean_Elab_WF_paramMatcher_declare__33_00___x40_Lean_Elab_PreDefinition_WF_Preprocess_2646010003____hygCtx___hyg_10_(){
_start:
{
lean_object* v___x_1431_; lean_object* v___x_1432_; lean_object* v___x_1433_; 
v___x_1431_ = ((lean_object*)(l___private_Lean_Elab_PreDefinition_WF_Preprocess_0____regBuiltin_Lean_Elab_WF_paramMatcher_declare__33___closed__1_00___x40_Lean_Elab_PreDefinition_WF_Preprocess_2646010003____hygCtx___hyg_10_));
v___x_1432_ = ((lean_object*)(l___private_Lean_Elab_PreDefinition_WF_Preprocess_0____regBuiltin_Lean_Elab_WF_paramProj_declare__28___closed__2_00___x40_Lean_Elab_PreDefinition_WF_Preprocess_3392239133____hygCtx___hyg_10_));
v___x_1433_ = lean_alloc_closure((void*)(l_Lean_Elab_WF_paramMatcher___boxed), 9, 0);
return l_Lean_Meta_Simp_registerBuiltinDSimproc(v___x_1431_, v___x_1432_, v___x_1433_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_PreDefinition_WF_Preprocess_0____regBuiltin_Lean_Elab_WF_paramMatcher_declare__33_00___x40_Lean_Elab_PreDefinition_WF_Preprocess_2646010003____hygCtx___hyg_10____boxed(lean_object* v_a_1436_){
_start:
{
lean_object* v_res_1437_; 
{
struct lean_results_1 _res = l___private_Lean_Elab_PreDefinition_WF_Preprocess_0____regBuiltin_Lean_Elab_WF_paramMatcher_declare__33_00___x40_Lean_Elab_PreDefinition_WF_Preprocess_2646010003____hygCtx___hyg_10_();
v_res_1437_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1437_, 0, _res.v0);
}
return v_res_1437_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_Elab_WF_anyLetValueIsWfParam(lean_object* v_e_1438_){
_start:
{
if (lean_ptr_tag(v_e_1438_) == 8)
{
lean_object* v_value_1439_; lean_object* v_body_1440_; lean_object* v___x_1441_; 
v_value_1439_ = lean_ctor_get(v_e_1438_, 2);
v_body_1440_ = lean_ctor_get(v_e_1438_, 3);
v___x_1441_ = l_Lean_Elab_WF_isWfParam_x3f(v_value_1439_);
if (!lean_is_scalar(v___x_1441_))
{
uint8_t v___x_1443_; 
lean_dec_ref_known(v___x_1441_, 1);
v___x_1443_ = 1;
return v___x_1443_;
}
else
{
v_e_1438_ = v_body_1440_;
goto _start;
}
}
else
{
uint8_t v___x_1444_; 
v___x_1444_ = 0;
return v___x_1444_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_Elab_WF_anyLetValueIsWfParam___boxed(lean_object* v_e_1445_){
_start:
{
uint8_t v_res_1446_; lean_object* v_r_1447_; 
v_res_1446_ = l___private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_Elab_WF_anyLetValueIsWfParam(v_e_1445_);
lean_dec_ref(v_e_1445_);
v_r_1447_ = lean_box(v_res_1446_);
return v_r_1447_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_Elab_WF_numLetsWithValueNotIsWfParam(lean_object* v_e_1448_, lean_object* v_acc_1449_){
_start:
{
if (lean_ptr_tag(v_e_1448_) == 8)
{
lean_object* v_value_1450_; lean_object* v_body_1451_; lean_object* v___x_1452_; 
v_value_1450_ = lean_ctor_get(v_e_1448_, 2);
v_body_1451_ = lean_ctor_get(v_e_1448_, 3);
v___x_1452_ = l_Lean_Elab_WF_isWfParam_x3f(v_value_1450_);
if (!lean_is_scalar(v___x_1452_))
{
lean_dec_ref_known(v___x_1452_, 1);
return v_acc_1449_;
}
else
{
lean_object* v___x_1453_; lean_object* v___x_1454_; 
v___x_1453_ = lean_unsigned_to_nat(1u);
v___x_1454_ = lean_nat_add(v_acc_1449_, v___x_1453_);
lean_dec(v_acc_1449_);
v_e_1448_ = v_body_1451_;
v_acc_1449_ = v___x_1454_;
goto _start;
}
}
else
{
return v_acc_1449_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_Elab_WF_numLetsWithValueNotIsWfParam___boxed(lean_object* v_e_1456_, lean_object* v_acc_1457_){
_start:
{
lean_object* v_res_1458_; 
v_res_1458_ = l___private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_Elab_WF_numLetsWithValueNotIsWfParam(v_e_1456_, v_acc_1457_);
lean_dec_ref(v_e_1456_);
return v_res_1458_;
}
}
LEAN_EXPORT struct lean_results_1 l_panic___at___00__private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_Elab_WF_processParamLet_spec__0(lean_object* v_msg_1460_, lean_object* v___y_1461_, lean_object* v___y_1462_, lean_object* v___y_1463_, lean_object* v___y_1464_){
_start:
{
lean_object* v___f_1466_; lean_object* v___x_977__overap_1467_; lean_object* v___x_1468_; 
v___f_1466_ = ((lean_object*)(l_panic___at___00__private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_Elab_WF_processParamLet_spec__0___closed__0));
v___x_977__overap_1467_ = lean_panic_fn_borrowed(v___f_1466_, v_msg_1460_);
lean_inc(v___y_1464_);
lean_inc_ref(v___y_1463_);
lean_inc(v___y_1462_);
lean_inc_ref(v___y_1461_);
v___x_1468_ = lean_apply_5(v___x_977__overap_1467_, v___y_1461_, v___y_1462_, v___y_1463_, v___y_1464_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_1468_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_1468_);
lean_dec_ref(v___x_1468_);
return _res;
}
}
LEAN_EXPORT lean_object* l_panic___at___00__private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_Elab_WF_processParamLet_spec__0___boxed(lean_object* v_msg_1469_, lean_object* v___y_1470_, lean_object* v___y_1471_, lean_object* v___y_1472_, lean_object* v___y_1473_, lean_object* v___y_1474_){
_start:
{
lean_object* v_res_1475_; 
{
struct lean_results_1 _res = l_panic___at___00__private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_Elab_WF_processParamLet_spec__0(v_msg_1469_, v___y_1470_, v___y_1471_, v___y_1472_, v___y_1473_);
v_res_1475_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1475_, 0, _res.v0);
}
lean_dec(v___y_1473_);
lean_dec_ref(v___y_1472_);
lean_dec(v___y_1471_);
lean_dec_ref(v___y_1470_);
return v_res_1475_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_letBoundedTelescope___at___00__private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_Elab_WF_processParamLet_spec__1___redArg___lam__0(lean_object* v_k_1476_, lean_object* v_b_1477_, lean_object* v_c_1478_, lean_object* v___y_1479_, lean_object* v___y_1480_, lean_object* v___y_1481_, lean_object* v___y_1482_){
_start:
{
lean_object* v___x_1484_; 
lean_inc(v___y_1482_);
lean_inc_ref(v___y_1481_);
lean_inc(v___y_1480_);
lean_inc_ref(v___y_1479_);
v___x_1484_ = lean_apply_7(v_k_1476_, v_b_1477_, v_c_1478_, v___y_1479_, v___y_1480_, v___y_1481_, v___y_1482_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_1484_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_1484_);
lean_dec_ref(v___x_1484_);
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_letBoundedTelescope___at___00__private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_Elab_WF_processParamLet_spec__1___redArg___lam__0___boxed(lean_object* v_k_1485_, lean_object* v_b_1486_, lean_object* v_c_1487_, lean_object* v___y_1488_, lean_object* v___y_1489_, lean_object* v___y_1490_, lean_object* v___y_1491_, lean_object* v___y_1492_){
_start:
{
lean_object* v_res_1493_; 
{
struct lean_results_1 _res = l_Lean_Meta_letBoundedTelescope___at___00__private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_Elab_WF_processParamLet_spec__1___redArg___lam__0(v_k_1485_, v_b_1486_, v_c_1487_, v___y_1488_, v___y_1489_, v___y_1490_, v___y_1491_);
v_res_1493_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1493_, 0, _res.v0);
}
lean_dec(v___y_1491_);
lean_dec_ref(v___y_1490_);
lean_dec(v___y_1489_);
lean_dec_ref(v___y_1488_);
return v_res_1493_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_letBoundedTelescope___at___00__private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_Elab_WF_processParamLet_spec__1___redArg(lean_object* v_e_1494_, lean_object* v_maxFVars_x3f_1495_, lean_object* v_k_1496_, uint8_t v_cleanupAnnotations_1497_, uint8_t v_preserveNondepLet_1498_, uint8_t v_nondepLetOnly_1499_, lean_object* v___y_1500_, lean_object* v___y_1501_, lean_object* v___y_1502_, lean_object* v___y_1503_){
_start:
{
lean_object* v___f_1505_; uint8_t v___x_1506_; uint8_t v___x_1507_; lean_object* v___y_1508_; uint8_t v___y_1509_; 
v___f_1505_ = lean_alloc_closure((void*)(l_Lean_Meta_letBoundedTelescope___at___00__private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_Elab_WF_processParamLet_spec__1___redArg___lam__0___boxed), 8, 1);
lean_closure_set(v___f_1505_, 0, v_k_1496_);
v___x_1506_ = 0;
v___x_1507_ = 1;
{
struct lean_results_1 _res = l___private_Lean_Meta_Basic_0__Lean_Meta_lambdaTelescopeImp(lean_box(0), v_e_1494_, v___x_1506_, v___x_1507_, v_preserveNondepLet_1498_, v_nondepLetOnly_1499_, v_maxFVars_x3f_1495_, v___f_1505_, v_cleanupAnnotations_1497_, v___y_1500_, v___y_1501_, v___y_1502_, v___y_1503_);
v___y_1508_ = _res.v0;
v___y_1509_ = _res.v1;
}
if (v___y_1509_ == 0)
{
uint8_t v_tag_1510_; 
v_tag_1510_ = 0;
struct lean_results_1 _res = {v___y_1508_, v_tag_1510_};
return _res;
}
else
{
uint8_t v_tag_1511_; 
v_tag_1511_ = 1;
struct lean_results_1 _res = {v___y_1508_, v_tag_1511_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_letBoundedTelescope___at___00__private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_Elab_WF_processParamLet_spec__1___redArg___boxed(lean_object* v_e_1512_, lean_object* v_maxFVars_x3f_1513_, lean_object* v_k_1514_, lean_object* v_cleanupAnnotations_1515_, lean_object* v_preserveNondepLet_1516_, lean_object* v_nondepLetOnly_1517_, lean_object* v___y_1518_, lean_object* v___y_1519_, lean_object* v___y_1520_, lean_object* v___y_1521_, lean_object* v___y_1522_){
_start:
{
uint8_t v_cleanupAnnotations_boxed_1523_; uint8_t v_preserveNondepLet_boxed_1524_; uint8_t v_nondepLetOnly_boxed_1525_; lean_object* v_res_1526_; 
v_cleanupAnnotations_boxed_1523_ = lean_unbox(v_cleanupAnnotations_1515_);
v_preserveNondepLet_boxed_1524_ = lean_unbox(v_preserveNondepLet_1516_);
v_nondepLetOnly_boxed_1525_ = lean_unbox(v_nondepLetOnly_1517_);
{
struct lean_results_1 _res = l_Lean_Meta_letBoundedTelescope___at___00__private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_Elab_WF_processParamLet_spec__1___redArg(v_e_1512_, v_maxFVars_x3f_1513_, v_k_1514_, v_cleanupAnnotations_boxed_1523_, v_preserveNondepLet_boxed_1524_, v_nondepLetOnly_boxed_1525_, v___y_1518_, v___y_1519_, v___y_1520_, v___y_1521_);
v_res_1526_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1526_, 0, _res.v0);
}
lean_dec(v___y_1521_);
lean_dec_ref(v___y_1520_);
lean_dec(v___y_1519_);
lean_dec_ref(v___y_1518_);
lean_dec(v_maxFVars_x3f_1513_);
return v_res_1526_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_letBoundedTelescope___at___00__private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_Elab_WF_processParamLet_spec__1(lean_object* v_00_u03b1_1527_, lean_object* v_e_1528_, lean_object* v_maxFVars_x3f_1529_, lean_object* v_k_1530_, uint8_t v_cleanupAnnotations_1531_, uint8_t v_preserveNondepLet_1532_, uint8_t v_nondepLetOnly_1533_, lean_object* v___y_1534_, lean_object* v___y_1535_, lean_object* v___y_1536_, lean_object* v___y_1537_){
_start:
{
return l_Lean_Meta_letBoundedTelescope___at___00__private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_Elab_WF_processParamLet_spec__1___redArg(v_e_1528_, v_maxFVars_x3f_1529_, v_k_1530_, v_cleanupAnnotations_1531_, v_preserveNondepLet_1532_, v_nondepLetOnly_1533_, v___y_1534_, v___y_1535_, v___y_1536_, v___y_1537_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_letBoundedTelescope___at___00__private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_Elab_WF_processParamLet_spec__1___boxed(lean_object* v_00_u03b1_1541_, lean_object* v_e_1542_, lean_object* v_maxFVars_x3f_1543_, lean_object* v_k_1544_, lean_object* v_cleanupAnnotations_1545_, lean_object* v_preserveNondepLet_1546_, lean_object* v_nondepLetOnly_1547_, lean_object* v___y_1548_, lean_object* v___y_1549_, lean_object* v___y_1550_, lean_object* v___y_1551_, lean_object* v___y_1552_){
_start:
{
uint8_t v_cleanupAnnotations_boxed_1553_; uint8_t v_preserveNondepLet_boxed_1554_; uint8_t v_nondepLetOnly_boxed_1555_; lean_object* v_res_1556_; 
v_cleanupAnnotations_boxed_1553_ = lean_unbox(v_cleanupAnnotations_1545_);
v_preserveNondepLet_boxed_1554_ = lean_unbox(v_preserveNondepLet_1546_);
v_nondepLetOnly_boxed_1555_ = lean_unbox(v_nondepLetOnly_1547_);
{
struct lean_results_1 _res = l_Lean_Meta_letBoundedTelescope___at___00__private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_Elab_WF_processParamLet_spec__1(v_00_u03b1_1541_, v_e_1542_, v_maxFVars_x3f_1543_, v_k_1544_, v_cleanupAnnotations_boxed_1553_, v_preserveNondepLet_boxed_1554_, v_nondepLetOnly_boxed_1555_, v___y_1548_, v___y_1549_, v___y_1550_, v___y_1551_);
v_res_1556_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1556_, 0, _res.v0);
}
lean_dec(v___y_1551_);
lean_dec_ref(v___y_1550_);
lean_dec(v___y_1549_);
lean_dec_ref(v___y_1548_);
lean_dec(v_maxFVars_x3f_1543_);
return v_res_1556_;
}
}
static lean_object* _init_l___private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_Elab_WF_processParamLet___closed__0(void){
_start:
{
lean_object* v___x_1557_; lean_object* v___x_1558_; 
v___x_1557_ = lean_unsigned_to_nat(0u);
v___x_1558_ = l_Lean_Expr_bvar___override(v___x_1557_);
return v___x_1558_;
}
}
static lean_object* _init_l___private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_Elab_WF_processParamLet___closed__4(void){
_start:
{
lean_object* v___x_1562_; lean_object* v___x_1563_; lean_object* v___x_1564_; lean_object* v___x_1565_; lean_object* v___x_1566_; lean_object* v___x_1567_; 
v___x_1562_ = ((lean_object*)(l___private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_Elab_WF_processParamLet___closed__3));
v___x_1563_ = lean_unsigned_to_nat(6u);
v___x_1564_ = lean_unsigned_to_nat(142u);
v___x_1565_ = ((lean_object*)(l___private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_Elab_WF_processParamLet___closed__2));
v___x_1566_ = ((lean_object*)(l___private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_Elab_WF_processParamLet___closed__1));
v___x_1567_ = l_mkPanicMessageWithDecl(v___x_1566_, v___x_1565_, v___x_1564_, v___x_1563_, v___x_1562_);
return v___x_1567_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_Elab_WF_processParamLet___lam__0___boxed(lean_object* v_xs_1568_, lean_object* v_b_1569_, lean_object* v___y_1570_, lean_object* v___y_1571_, lean_object* v___y_1572_, lean_object* v___y_1573_, lean_object* v___y_1574_){
_start:
{
lean_object* v_res_1575_; 
{
struct lean_results_1 _res = l___private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_Elab_WF_processParamLet___lam__0(v_xs_1568_, v_b_1569_, v___y_1570_, v___y_1571_, v___y_1572_, v___y_1573_);
v_res_1575_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1575_, 0, _res.v0);
}
lean_dec(v___y_1573_);
lean_dec_ref(v___y_1572_);
lean_dec(v___y_1571_);
lean_dec_ref(v___y_1570_);
lean_dec_ref(v_xs_1568_);
return v_res_1575_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_Elab_WF_processParamLet(lean_object* v_e_1576_, lean_object* v_a_1577_, lean_object* v_a_1578_, lean_object* v_a_1579_, lean_object* v_a_1580_){
_start:
{
if (lean_ptr_tag(v_e_1576_) == 8)
{
lean_object* v_declName_1582_; lean_object* v_type_1583_; lean_object* v_value_1584_; lean_object* v_body_1585_; uint8_t v_nondep_1586_; lean_object* v___x_1587_; 
v_declName_1582_ = lean_ctor_get(v_e_1576_, 0);
v_type_1583_ = lean_ctor_get(v_e_1576_, 1);
v_value_1584_ = lean_ctor_get(v_e_1576_, 2);
v_body_1585_ = lean_ctor_get(v_e_1576_, 3);
v_nondep_1586_ = lean_ctor_get_uint8(v_e_1576_, sizeof(void*)*4 + 8);
v___x_1587_ = l_Lean_Elab_WF_isWfParam_x3f(v_value_1584_);
if (lean_obj_tag(v___x_1587_) == 1)
{
lean_object* v_val_1588_; lean_object* v___y_1589_; uint8_t v___y_1590_; 
v_val_1588_ = lean_ctor_get(v___x_1587_, 0);
lean_inc(v_val_1588_);
lean_dec_ref_known(v___x_1587_, 1);
lean_inc_ref(v_type_1583_);
{
struct lean_results_1 _res = l_Lean_Meta_isProp(v_type_1583_, v_a_1577_, v_a_1578_, v_a_1579_, v_a_1580_);
v___y_1589_ = _res.v0;
v___y_1590_ = _res.v1;
}
if (v___y_1590_ == 0)
{
uint8_t v___x_1591_; 
v___x_1591_ = lean_unbox(v___y_1589_);
lean_dec(v___y_1589_);
if (v___x_1591_ == 0)
{
lean_object* v___y_1592_; uint8_t v___y_1593_; 
lean_inc_ref(v_type_1583_);
{
struct lean_results_1 _res = l_Lean_Meta_getLevel(v_type_1583_, v_a_1577_, v_a_1578_, v_a_1579_, v_a_1580_);
v___y_1592_ = _res.v0;
v___y_1593_ = _res.v1;
}
if (v___y_1593_ == 0)
{
lean_object* v___x_1594_; lean_object* v___x_1595_; lean_object* v___x_1596_; lean_object* v___x_1597_; lean_object* v___x_1598_; lean_object* v___x_1599_; lean_object* v___x_1600_; size_t v___x_1601_; size_t v___x_1602_; uint8_t v___x_1603_; 
v___x_1594_ = ((lean_object*)(l_Lean_Elab_WF_isWfParam_x3f___closed__1));
v___x_1595_ = lean_box(0);
v___x_1596_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1596_, 0, v___y_1592_);
lean_ctor_set(v___x_1596_, 1, v___x_1595_);
v___x_1597_ = l_Lean_Expr_const___override(v___x_1594_, v___x_1596_);
v___x_1598_ = lean_obj_once(&l___private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_Elab_WF_processParamLet___closed__0, &l___private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_Elab_WF_processParamLet___closed__0_once, _init_l___private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_Elab_WF_processParamLet___closed__0);
lean_inc_ref(v_type_1583_);
v___x_1599_ = l_Lean_mkAppB(v___x_1597_, v_type_1583_, v___x_1598_);
v___x_1600_ = lean_expr_instantiate1(v_body_1585_, v___x_1599_);
lean_dec_ref(v___x_1599_);
v___x_1601_ = lean_ptr_addr(v_type_1583_);
v___x_1602_ = lean_ptr_addr(v_type_1583_);
v___x_1603_ = lean_usize_dec_eq(v___x_1601_, v___x_1602_);
if (v___x_1603_ == 0)
{
lean_object* v___x_1604_; 
lean_inc_ref(v_type_1583_);
lean_inc(v_declName_1582_);
lean_dec_ref_known(v_e_1576_, 4);
v___x_1604_ = l_Lean_Expr_letE___override(v_declName_1582_, v_type_1583_, v_val_1588_, v___x_1600_, v_nondep_1586_);
v_e_1576_ = v___x_1604_;
goto _start;
}
else
{
size_t v___x_1607_; size_t v___x_1608_; uint8_t v___x_1609_; 
v___x_1607_ = lean_ptr_addr(v_value_1584_);
v___x_1608_ = lean_ptr_addr(v_val_1588_);
v___x_1609_ = lean_usize_dec_eq(v___x_1607_, v___x_1608_);
if (v___x_1609_ == 0)
{
lean_object* v___x_1610_; 
lean_inc_ref(v_type_1583_);
lean_inc(v_declName_1582_);
lean_dec_ref_known(v_e_1576_, 4);
v___x_1610_ = l_Lean_Expr_letE___override(v_declName_1582_, v_type_1583_, v_val_1588_, v___x_1600_, v_nondep_1586_);
v_e_1576_ = v___x_1610_;
goto _start;
}
else
{
size_t v___x_1613_; size_t v___x_1614_; uint8_t v___x_1615_; 
v___x_1613_ = lean_ptr_addr(v_body_1585_);
v___x_1614_ = lean_ptr_addr(v___x_1600_);
v___x_1615_ = lean_usize_dec_eq(v___x_1613_, v___x_1614_);
if (v___x_1615_ == 0)
{
lean_object* v___x_1616_; 
lean_inc_ref(v_type_1583_);
lean_inc(v_declName_1582_);
lean_dec_ref_known(v_e_1576_, 4);
v___x_1616_ = l_Lean_Expr_letE___override(v_declName_1582_, v_type_1583_, v_val_1588_, v___x_1600_, v_nondep_1586_);
v_e_1576_ = v___x_1616_;
goto _start;
}
else
{
lean_dec_ref(v___x_1600_);
lean_dec(v_val_1588_);
goto _start;
}
}
}
}
else
{
uint8_t v_tag_1621_; 
lean_dec(v_val_1588_);
lean_dec_ref_known(v_e_1576_, 4);
v_tag_1621_ = 1;
struct lean_results_1 _res = {v___y_1592_, v_tag_1621_};
return _res;
}
}
else
{
size_t v___x_1622_; size_t v___x_1623_; uint8_t v___x_1624_; 
v___x_1622_ = lean_ptr_addr(v_type_1583_);
v___x_1623_ = lean_ptr_addr(v_type_1583_);
v___x_1624_ = lean_usize_dec_eq(v___x_1622_, v___x_1623_);
if (v___x_1624_ == 0)
{
lean_object* v___x_1625_; 
lean_inc_ref(v_body_1585_);
lean_inc_ref(v_type_1583_);
lean_inc(v_declName_1582_);
lean_dec_ref_known(v_e_1576_, 4);
v___x_1625_ = l_Lean_Expr_letE___override(v_declName_1582_, v_type_1583_, v_val_1588_, v_body_1585_, v_nondep_1586_);
v_e_1576_ = v___x_1625_;
goto _start;
}
else
{
size_t v___x_1628_; size_t v___x_1629_; uint8_t v___x_1630_; 
v___x_1628_ = lean_ptr_addr(v_value_1584_);
v___x_1629_ = lean_ptr_addr(v_val_1588_);
v___x_1630_ = lean_usize_dec_eq(v___x_1628_, v___x_1629_);
if (v___x_1630_ == 0)
{
lean_object* v___x_1631_; 
lean_inc_ref(v_body_1585_);
lean_inc_ref(v_type_1583_);
lean_inc(v_declName_1582_);
lean_dec_ref_known(v_e_1576_, 4);
v___x_1631_ = l_Lean_Expr_letE___override(v_declName_1582_, v_type_1583_, v_val_1588_, v_body_1585_, v_nondep_1586_);
v_e_1576_ = v___x_1631_;
goto _start;
}
else
{
size_t v___x_1634_; size_t v___x_1635_; uint8_t v___x_1636_; 
v___x_1634_ = lean_ptr_addr(v_body_1585_);
v___x_1635_ = lean_ptr_addr(v_body_1585_);
v___x_1636_ = lean_usize_dec_eq(v___x_1634_, v___x_1635_);
if (v___x_1636_ == 0)
{
lean_object* v___x_1637_; 
lean_inc_ref(v_body_1585_);
lean_inc_ref(v_type_1583_);
lean_inc(v_declName_1582_);
lean_dec_ref_known(v_e_1576_, 4);
v___x_1637_ = l_Lean_Expr_letE___override(v_declName_1582_, v_type_1583_, v_val_1588_, v_body_1585_, v_nondep_1586_);
v_e_1576_ = v___x_1637_;
goto _start;
}
else
{
lean_dec(v_val_1588_);
goto _start;
}
}
}
}
}
else
{
uint8_t v_tag_1642_; 
lean_dec(v_val_1588_);
lean_dec_ref_known(v_e_1576_, 4);
v_tag_1642_ = 1;
struct lean_results_1 _res = {v___y_1589_, v_tag_1642_};
return _res;
}
}
else
{
lean_object* v___x_1643_; lean_object* v_num_1644_; uint8_t v___x_1645_; 
lean_dec(v___x_1587_);
v___x_1643_ = lean_unsigned_to_nat(0u);
v_num_1644_ = l___private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_Elab_WF_numLetsWithValueNotIsWfParam(v_e_1576_, v___x_1643_);
v___x_1645_ = lean_nat_dec_lt(v___x_1643_, v_num_1644_);
if (v___x_1645_ == 0)
{
lean_object* v___x_1646_; 
lean_dec(v_num_1644_);
lean_dec_ref_known(v_e_1576_, 4);
v___x_1646_ = lean_obj_once(&l___private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_Elab_WF_processParamLet___closed__4, &l___private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_Elab_WF_processParamLet___closed__4_once, _init_l___private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_Elab_WF_processParamLet___closed__4);
return l_panic___at___00__private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_Elab_WF_processParamLet_spec__0(v___x_1646_, v_a_1577_, v_a_1578_, v_a_1579_, v_a_1580_);
}
else
{
lean_object* v___f_1649_; lean_object* v___x_1650_; uint8_t v___x_1651_; lean_object* v___y_1652_; uint8_t v___y_1653_; 
v___f_1649_ = lean_alloc_closure((void*)(l___private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_Elab_WF_processParamLet___lam__0___boxed), 7, 0);
v___x_1650_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1650_, 0, v_num_1644_);
v___x_1651_ = 0;
{
struct lean_results_1 _res = l_Lean_Meta_letBoundedTelescope___at___00__private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_Elab_WF_processParamLet_spec__1___redArg(v_e_1576_, v___x_1650_, v___f_1649_, v___x_1651_, v___x_1645_, v___x_1651_, v_a_1577_, v_a_1578_, v_a_1579_, v_a_1580_);
v___y_1652_ = _res.v0;
v___y_1653_ = _res.v1;
}
lean_dec_ref_known(v___x_1650_, 1);
struct lean_results_1 _res = {v___y_1652_, v___y_1653_};
return _res;
}
}
}
else
{
uint8_t v_tag_1654_; 
v_tag_1654_ = 0;
struct lean_results_1 _res = {v_e_1576_, v_tag_1654_};
return _res;
}
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_Elab_WF_processParamLet___lam__0(lean_object* v_xs_1655_, lean_object* v_b_1656_, lean_object* v___y_1657_, lean_object* v___y_1658_, lean_object* v___y_1659_, lean_object* v___y_1660_){
_start:
{
lean_object* v___y_1662_; uint8_t v___y_1663_; 
{
struct lean_results_1 _res = l___private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_Elab_WF_processParamLet(v_b_1656_, v___y_1657_, v___y_1658_, v___y_1659_, v___y_1660_);
v___y_1662_ = _res.v0;
v___y_1663_ = _res.v1;
}
if (v___y_1663_ == 0)
{
uint8_t v___x_1664_; uint8_t v___x_1665_; 
v___x_1664_ = 0;
v___x_1665_ = 1;
return l_Lean_Meta_mkLetFVars(v_xs_1655_, v___y_1662_, v___x_1664_, v___x_1664_, v___x_1665_, v___y_1657_, v___y_1658_, v___y_1659_, v___y_1660_);
}
else
{
struct lean_results_1 _res = {v___y_1662_, v___y_1663_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_Elab_WF_processParamLet___boxed(lean_object* v_e_1668_, lean_object* v_a_1669_, lean_object* v_a_1670_, lean_object* v_a_1671_, lean_object* v_a_1672_, lean_object* v_a_1673_){
_start:
{
lean_object* v_res_1674_; 
{
struct lean_results_1 _res = l___private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_Elab_WF_processParamLet(v_e_1668_, v_a_1669_, v_a_1670_, v_a_1671_, v_a_1672_);
v_res_1674_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1674_, 0, _res.v0);
}
lean_dec(v_a_1672_);
lean_dec_ref(v_a_1671_);
lean_dec(v_a_1670_);
lean_dec_ref(v_a_1669_);
return v_res_1674_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_WF_paramLet___redArg(lean_object* v_e_1675_, lean_object* v_a_1676_, lean_object* v_a_1677_, lean_object* v_a_1678_, lean_object* v_a_1679_){
_start:
{
uint8_t v___x_1688_; 
v___x_1688_ = l_Lean_Expr_isLet(v_e_1675_);
if (v___x_1688_ == 0)
{
uint8_t v___x_1689_; 
v___x_1689_ = l___private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_Elab_WF_anyLetValueIsWfParam(v_e_1675_);
if (v___x_1689_ == 0)
{
lean_object* v___x_1690_; uint8_t v_tag_1691_; 
lean_dec_ref(v_e_1675_);
v___x_1690_ = ((lean_object*)(l_Lean_Elab_WF_paramProj___closed__0));
v_tag_1691_ = 0;
struct lean_results_1 _res = {v___x_1690_, v_tag_1691_};
return _res;
}
else
{
goto v___jp_1681_;
}
}
else
{
goto v___jp_1681_;
}
v___jp_1681_:
{
lean_object* v___y_1682_; uint8_t v___y_1683_; 
{
struct lean_results_1 _res = l___private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_Elab_WF_processParamLet(v_e_1675_, v_a_1676_, v_a_1677_, v_a_1678_, v_a_1679_);
v___y_1682_ = _res.v0;
v___y_1683_ = _res.v1;
}
if (v___y_1683_ == 0)
{
lean_object* v___x_1684_; lean_object* v___x_1685_; uint8_t v_tag_1686_; 
v___x_1684_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1684_, 0, v___y_1682_);
v___x_1685_ = lean_alloc_ctor(2, 1, 0);
lean_ctor_set(v___x_1685_, 0, v___x_1684_);
v_tag_1686_ = 0;
struct lean_results_1 _res = {v___x_1685_, v_tag_1686_};
return _res;
}
else
{
uint8_t v_tag_1687_; 
v_tag_1687_ = 1;
struct lean_results_1 _res = {v___y_1682_, v_tag_1687_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_WF_paramLet___redArg___boxed(lean_object* v_e_1692_, lean_object* v_a_1693_, lean_object* v_a_1694_, lean_object* v_a_1695_, lean_object* v_a_1696_, lean_object* v_a_1697_){
_start:
{
lean_object* v_res_1698_; 
{
struct lean_results_1 _res = l_Lean_Elab_WF_paramLet___redArg(v_e_1692_, v_a_1693_, v_a_1694_, v_a_1695_, v_a_1696_);
v_res_1698_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1698_, 0, _res.v0);
}
lean_dec(v_a_1696_);
lean_dec_ref(v_a_1695_);
lean_dec(v_a_1694_);
lean_dec_ref(v_a_1693_);
return v_res_1698_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_WF_paramLet(lean_object* v_e_1699_, lean_object* v_a_1700_, lean_object* v_a_1701_, lean_object* v_a_1702_, lean_object* v_a_1703_, lean_object* v_a_1704_, lean_object* v_a_1705_, lean_object* v_a_1706_){
_start:
{
return l_Lean_Elab_WF_paramLet___redArg(v_e_1699_, v_a_1703_, v_a_1704_, v_a_1705_, v_a_1706_);
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_WF_paramLet___boxed(lean_object* v_e_1710_, lean_object* v_a_1711_, lean_object* v_a_1712_, lean_object* v_a_1713_, lean_object* v_a_1714_, lean_object* v_a_1715_, lean_object* v_a_1716_, lean_object* v_a_1717_, lean_object* v_a_1718_){
_start:
{
lean_object* v_res_1719_; 
{
struct lean_results_1 _res = l_Lean_Elab_WF_paramLet(v_e_1710_, v_a_1711_, v_a_1712_, v_a_1713_, v_a_1714_, v_a_1715_, v_a_1716_, v_a_1717_);
v_res_1719_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1719_, 0, _res.v0);
}
lean_dec(v_a_1717_);
lean_dec_ref(v_a_1716_);
lean_dec(v_a_1715_);
lean_dec_ref(v_a_1714_);
lean_dec(v_a_1713_);
lean_dec_ref(v_a_1712_);
lean_dec(v_a_1711_);
return v_res_1719_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_PreDefinition_WF_Preprocess_0____regBuiltin_Lean_Elab_WF_paramLet_declare__62_00___x40_Lean_Elab_PreDefinition_WF_Preprocess_2527999769____hygCtx___hyg_10_(){
_start:
{
lean_object* v___x_1727_; lean_object* v___x_1728_; lean_object* v___x_1729_; 
v___x_1727_ = ((lean_object*)(l___private_Lean_Elab_PreDefinition_WF_Preprocess_0____regBuiltin_Lean_Elab_WF_paramLet_declare__62___closed__1_00___x40_Lean_Elab_PreDefinition_WF_Preprocess_2527999769____hygCtx___hyg_10_));
v___x_1728_ = ((lean_object*)(l___private_Lean_Elab_PreDefinition_WF_Preprocess_0____regBuiltin_Lean_Elab_WF_paramProj_declare__28___closed__2_00___x40_Lean_Elab_PreDefinition_WF_Preprocess_3392239133____hygCtx___hyg_10_));
v___x_1729_ = lean_alloc_closure((void*)(l_Lean_Elab_WF_paramLet___boxed), 9, 0);
return l_Lean_Meta_Simp_registerBuiltinDSimproc(v___x_1727_, v___x_1728_, v___x_1729_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_PreDefinition_WF_Preprocess_0____regBuiltin_Lean_Elab_WF_paramLet_declare__62_00___x40_Lean_Elab_PreDefinition_WF_Preprocess_2527999769____hygCtx___hyg_10____boxed(lean_object* v_a_1732_){
_start:
{
lean_object* v_res_1733_; 
{
struct lean_results_1 _res = l___private_Lean_Elab_PreDefinition_WF_Preprocess_0____regBuiltin_Lean_Elab_WF_paramLet_declare__62_00___x40_Lean_Elab_PreDefinition_WF_Preprocess_2527999769____hygCtx___hyg_10_();
v_res_1733_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1733_, 0, _res.v0);
}
return v_res_1733_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLCtx_x27___at___00__private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_Elab_WF_nonPropHaveToLet_spec__0___redArg(lean_object* v_lctx_1734_, lean_object* v_x_1735_, lean_object* v___y_1736_, lean_object* v___y_1737_, lean_object* v___y_1738_, lean_object* v___y_1739_){
_start:
{
lean_object* v_keyedConfig_1741_; uint8_t v_trackZetaDelta_1742_; lean_object* v_zetaDeltaSet_1743_; lean_object* v_localInstances_1744_; lean_object* v_defEqCtx_x3f_1745_; lean_object* v_synthPendingDepth_1746_; lean_object* v_customCanUnfoldPredicate_x3f_1747_; uint8_t v_univApprox_1748_; uint8_t v_inTypeClassResolution_1749_; uint8_t v_cacheInferType_1750_; lean_object* v___x_1751_; lean_object* v___x_1752_; 
v_keyedConfig_1741_ = lean_ctor_get(v___y_1736_, 0);
v_trackZetaDelta_1742_ = lean_ctor_get_uint8(v___y_1736_, sizeof(void*)*7);
v_zetaDeltaSet_1743_ = lean_ctor_get(v___y_1736_, 1);
v_localInstances_1744_ = lean_ctor_get(v___y_1736_, 3);
v_defEqCtx_x3f_1745_ = lean_ctor_get(v___y_1736_, 4);
v_synthPendingDepth_1746_ = lean_ctor_get(v___y_1736_, 5);
v_customCanUnfoldPredicate_x3f_1747_ = lean_ctor_get(v___y_1736_, 6);
v_univApprox_1748_ = lean_ctor_get_uint8(v___y_1736_, sizeof(void*)*7 + 1);
v_inTypeClassResolution_1749_ = lean_ctor_get_uint8(v___y_1736_, sizeof(void*)*7 + 2);
v_cacheInferType_1750_ = lean_ctor_get_uint8(v___y_1736_, sizeof(void*)*7 + 3);
lean_inc(v_customCanUnfoldPredicate_x3f_1747_);
lean_inc(v_synthPendingDepth_1746_);
lean_inc(v_defEqCtx_x3f_1745_);
lean_inc_ref(v_localInstances_1744_);
lean_inc(v_zetaDeltaSet_1743_);
lean_inc_ref(v_keyedConfig_1741_);
v___x_1751_ = lean_alloc_ctor(0, 7, 4);
lean_ctor_set(v___x_1751_, 0, v_keyedConfig_1741_);
lean_ctor_set(v___x_1751_, 1, v_zetaDeltaSet_1743_);
lean_ctor_set(v___x_1751_, 2, v_lctx_1734_);
lean_ctor_set(v___x_1751_, 3, v_localInstances_1744_);
lean_ctor_set(v___x_1751_, 4, v_defEqCtx_x3f_1745_);
lean_ctor_set(v___x_1751_, 5, v_synthPendingDepth_1746_);
lean_ctor_set(v___x_1751_, 6, v_customCanUnfoldPredicate_x3f_1747_);
lean_ctor_set_uint8(v___x_1751_, sizeof(void*)*7, v_trackZetaDelta_1742_);
lean_ctor_set_uint8(v___x_1751_, sizeof(void*)*7 + 1, v_univApprox_1748_);
lean_ctor_set_uint8(v___x_1751_, sizeof(void*)*7 + 2, v_inTypeClassResolution_1749_);
lean_ctor_set_uint8(v___x_1751_, sizeof(void*)*7 + 3, v_cacheInferType_1750_);
lean_inc(v___y_1739_);
lean_inc_ref(v___y_1738_);
lean_inc(v___y_1737_);
v___x_1752_ = lean_apply_5(v_x_1735_, v___x_1751_, v___y_1737_, v___y_1738_, v___y_1739_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_1752_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_1752_);
lean_dec_ref(v___x_1752_);
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLCtx_x27___at___00__private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_Elab_WF_nonPropHaveToLet_spec__0___redArg___boxed(lean_object* v_lctx_1753_, lean_object* v_x_1754_, lean_object* v___y_1755_, lean_object* v___y_1756_, lean_object* v___y_1757_, lean_object* v___y_1758_, lean_object* v___y_1759_){
_start:
{
lean_object* v_res_1760_; 
{
struct lean_results_1 _res = l_Lean_Meta_withLCtx_x27___at___00__private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_Elab_WF_nonPropHaveToLet_spec__0___redArg(v_lctx_1753_, v_x_1754_, v___y_1755_, v___y_1756_, v___y_1757_, v___y_1758_);
v_res_1760_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1760_, 0, _res.v0);
}
lean_dec(v___y_1758_);
lean_dec_ref(v___y_1757_);
lean_dec(v___y_1756_);
lean_dec_ref(v___y_1755_);
return v_res_1760_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLCtx_x27___at___00__private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_Elab_WF_nonPropHaveToLet_spec__0(lean_object* v_00_u03b1_1761_, lean_object* v_lctx_1762_, lean_object* v_x_1763_, lean_object* v___y_1764_, lean_object* v___y_1765_, lean_object* v___y_1766_, lean_object* v___y_1767_){
_start:
{
return l_Lean_Meta_withLCtx_x27___at___00__private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_Elab_WF_nonPropHaveToLet_spec__0___redArg(v_lctx_1762_, v_x_1763_, v___y_1764_, v___y_1765_, v___y_1766_, v___y_1767_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLCtx_x27___at___00__private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_Elab_WF_nonPropHaveToLet_spec__0___boxed(lean_object* v_00_u03b1_1771_, lean_object* v_lctx_1772_, lean_object* v_x_1773_, lean_object* v___y_1774_, lean_object* v___y_1775_, lean_object* v___y_1776_, lean_object* v___y_1777_, lean_object* v___y_1778_){
_start:
{
lean_object* v_res_1779_; 
{
struct lean_results_1 _res = l_Lean_Meta_withLCtx_x27___at___00__private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_Elab_WF_nonPropHaveToLet_spec__0(v_00_u03b1_1771_, v_lctx_1772_, v_x_1773_, v___y_1774_, v___y_1775_, v___y_1776_, v___y_1777_);
v_res_1779_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1779_, 0, _res.v0);
}
lean_dec(v___y_1777_);
lean_dec_ref(v___y_1776_);
lean_dec(v___y_1775_);
lean_dec_ref(v___y_1774_);
return v_res_1779_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_letTelescope___at___00__private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_Elab_WF_nonPropHaveToLet_spec__2___redArg(lean_object* v_e_1780_, lean_object* v_k_1781_, uint8_t v_cleanupAnnotations_1782_, uint8_t v_preserveNondepLet_1783_, uint8_t v_nondepLetOnly_1784_, lean_object* v___y_1785_, lean_object* v___y_1786_, lean_object* v___y_1787_, lean_object* v___y_1788_){
_start:
{
lean_object* v___f_1790_; uint8_t v___x_1791_; uint8_t v___x_1792_; lean_object* v___x_1793_; lean_object* v___y_1794_; uint8_t v___y_1795_; 
v___f_1790_ = lean_alloc_closure((void*)(l_Lean_Meta_letBoundedTelescope___at___00__private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_Elab_WF_processParamLet_spec__1___redArg___lam__0___boxed), 8, 1);
lean_closure_set(v___f_1790_, 0, v_k_1781_);
v___x_1791_ = 0;
v___x_1792_ = 1;
v___x_1793_ = lean_box(0);
{
struct lean_results_1 _res = l___private_Lean_Meta_Basic_0__Lean_Meta_lambdaTelescopeImp(lean_box(0), v_e_1780_, v___x_1791_, v___x_1792_, v_preserveNondepLet_1783_, v_nondepLetOnly_1784_, v___x_1793_, v___f_1790_, v_cleanupAnnotations_1782_, v___y_1785_, v___y_1786_, v___y_1787_, v___y_1788_);
v___y_1794_ = _res.v0;
v___y_1795_ = _res.v1;
}
if (v___y_1795_ == 0)
{
uint8_t v_tag_1796_; 
v_tag_1796_ = 0;
struct lean_results_1 _res = {v___y_1794_, v_tag_1796_};
return _res;
}
else
{
uint8_t v_tag_1797_; 
v_tag_1797_ = 1;
struct lean_results_1 _res = {v___y_1794_, v_tag_1797_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_letTelescope___at___00__private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_Elab_WF_nonPropHaveToLet_spec__2___redArg___boxed(lean_object* v_e_1798_, lean_object* v_k_1799_, lean_object* v_cleanupAnnotations_1800_, lean_object* v_preserveNondepLet_1801_, lean_object* v_nondepLetOnly_1802_, lean_object* v___y_1803_, lean_object* v___y_1804_, lean_object* v___y_1805_, lean_object* v___y_1806_, lean_object* v___y_1807_){
_start:
{
uint8_t v_cleanupAnnotations_boxed_1808_; uint8_t v_preserveNondepLet_boxed_1809_; uint8_t v_nondepLetOnly_boxed_1810_; lean_object* v_res_1811_; 
v_cleanupAnnotations_boxed_1808_ = lean_unbox(v_cleanupAnnotations_1800_);
v_preserveNondepLet_boxed_1809_ = lean_unbox(v_preserveNondepLet_1801_);
v_nondepLetOnly_boxed_1810_ = lean_unbox(v_nondepLetOnly_1802_);
{
struct lean_results_1 _res = l_Lean_Meta_letTelescope___at___00__private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_Elab_WF_nonPropHaveToLet_spec__2___redArg(v_e_1798_, v_k_1799_, v_cleanupAnnotations_boxed_1808_, v_preserveNondepLet_boxed_1809_, v_nondepLetOnly_boxed_1810_, v___y_1803_, v___y_1804_, v___y_1805_, v___y_1806_);
v_res_1811_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1811_, 0, _res.v0);
}
lean_dec(v___y_1806_);
lean_dec_ref(v___y_1805_);
lean_dec(v___y_1804_);
lean_dec_ref(v___y_1803_);
return v_res_1811_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_letTelescope___at___00__private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_Elab_WF_nonPropHaveToLet_spec__2(lean_object* v_00_u03b1_1812_, lean_object* v_e_1813_, lean_object* v_k_1814_, uint8_t v_cleanupAnnotations_1815_, uint8_t v_preserveNondepLet_1816_, uint8_t v_nondepLetOnly_1817_, lean_object* v___y_1818_, lean_object* v___y_1819_, lean_object* v___y_1820_, lean_object* v___y_1821_){
_start:
{
return l_Lean_Meta_letTelescope___at___00__private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_Elab_WF_nonPropHaveToLet_spec__2___redArg(v_e_1813_, v_k_1814_, v_cleanupAnnotations_1815_, v_preserveNondepLet_1816_, v_nondepLetOnly_1817_, v___y_1818_, v___y_1819_, v___y_1820_, v___y_1821_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_letTelescope___at___00__private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_Elab_WF_nonPropHaveToLet_spec__2___boxed(lean_object* v_00_u03b1_1825_, lean_object* v_e_1826_, lean_object* v_k_1827_, lean_object* v_cleanupAnnotations_1828_, lean_object* v_preserveNondepLet_1829_, lean_object* v_nondepLetOnly_1830_, lean_object* v___y_1831_, lean_object* v___y_1832_, lean_object* v___y_1833_, lean_object* v___y_1834_, lean_object* v___y_1835_){
_start:
{
uint8_t v_cleanupAnnotations_boxed_1836_; uint8_t v_preserveNondepLet_boxed_1837_; uint8_t v_nondepLetOnly_boxed_1838_; lean_object* v_res_1839_; 
v_cleanupAnnotations_boxed_1836_ = lean_unbox(v_cleanupAnnotations_1828_);
v_preserveNondepLet_boxed_1837_ = lean_unbox(v_preserveNondepLet_1829_);
v_nondepLetOnly_boxed_1838_ = lean_unbox(v_nondepLetOnly_1830_);
{
struct lean_results_1 _res = l_Lean_Meta_letTelescope___at___00__private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_Elab_WF_nonPropHaveToLet_spec__2(v_00_u03b1_1825_, v_e_1826_, v_k_1827_, v_cleanupAnnotations_boxed_1836_, v_preserveNondepLet_boxed_1837_, v_nondepLetOnly_boxed_1838_, v___y_1831_, v___y_1832_, v___y_1833_, v___y_1834_);
v_res_1839_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1839_, 0, _res.v0);
}
lean_dec(v___y_1834_);
lean_dec_ref(v___y_1833_);
lean_dec(v___y_1832_);
lean_dec_ref(v___y_1831_);
return v_res_1839_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_Elab_WF_nonPropHaveToLet___lam__0(lean_object* v_e_1840_, lean_object* v___y_1841_, lean_object* v___y_1842_, lean_object* v___y_1843_, lean_object* v___y_1844_){
_start:
{
lean_object* v___x_1846_; uint8_t v_tag_1847_; 
v___x_1846_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1846_, 0, v_e_1840_);
v_tag_1847_ = 0;
struct lean_results_1 _res = {v___x_1846_, v_tag_1847_};
return _res;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_Elab_WF_nonPropHaveToLet___lam__0___boxed(lean_object* v_e_1848_, lean_object* v___y_1849_, lean_object* v___y_1850_, lean_object* v___y_1851_, lean_object* v___y_1852_, lean_object* v___y_1853_){
_start:
{
lean_object* v_res_1854_; 
{
struct lean_results_1 _res = l___private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_Elab_WF_nonPropHaveToLet___lam__0(v_e_1848_, v___y_1849_, v___y_1850_, v___y_1851_, v___y_1852_);
v_res_1854_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1854_, 0, _res.v0);
}
lean_dec(v___y_1852_);
lean_dec_ref(v___y_1851_);
lean_dec(v___y_1850_);
lean_dec_ref(v___y_1849_);
return v_res_1854_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_Elab_WF_nonPropHaveToLet_spec__1(lean_object* v_as_1855_, size_t v_i_1856_, size_t v_stop_1857_, lean_object* v_b_1858_, lean_object* v___y_1859_, lean_object* v___y_1860_, lean_object* v___y_1861_, lean_object* v___y_1862_){
_start:
{
uint8_t v___x_1864_; 
v___x_1864_ = lean_usize_dec_eq(v_i_1856_, v_stop_1857_);
if (v___x_1864_ == 0)
{
lean_object* v___x_1865_; lean_object* v___x_1866_; lean_object* v___y_1867_; uint8_t v___y_1868_; 
v___x_1865_ = lean_array_uget_borrowed(v_as_1855_, v_i_1856_);
v___x_1866_ = l_Lean_Expr_fvarId_x21(v___x_1865_);
{
struct lean_results_1 _res = l_Lean_FVarId_getDecl___redArg(v___x_1866_, v___y_1859_, v___y_1861_, v___y_1862_);
v___y_1867_ = _res.v0;
v___y_1868_ = _res.v1;
}
if (v___y_1868_ == 0)
{
uint8_t v_a_1870_; uint8_t v___x_1877_; 
v___x_1877_ = l_Lean_LocalDecl_isNondep(v___y_1867_);
if (v___x_1877_ == 0)
{
v_a_1870_ = v___x_1877_;
goto v___jp_1869_;
}
else
{
lean_object* v___x_1878_; lean_object* v___y_1879_; uint8_t v___y_1880_; 
v___x_1878_ = l_Lean_LocalDecl_type(v___y_1867_);
{
struct lean_results_1 _res = l_Lean_Meta_isProp(v___x_1878_, v___y_1859_, v___y_1860_, v___y_1861_, v___y_1862_);
v___y_1879_ = _res.v0;
v___y_1880_ = _res.v1;
}
if (v___y_1880_ == 0)
{
uint8_t v___x_1881_; 
v___x_1881_ = lean_unbox(v___y_1879_);
lean_dec(v___y_1879_);
v_a_1870_ = v___x_1881_;
goto v___jp_1869_;
}
else
{
uint8_t v_tag_1882_; 
lean_dec(v___y_1867_);
lean_dec_ref(v_b_1858_);
v_tag_1882_ = 1;
struct lean_results_1 _res = {v___y_1879_, v_tag_1882_};
return _res;
}
}
v___jp_1869_:
{
lean_object* v___x_1871_; lean_object* v___x_1872_; size_t v___x_1873_; size_t v___x_1874_; 
v___x_1871_ = l_Lean_LocalDecl_setNondep(v___y_1867_, v_a_1870_);
v___x_1872_ = l_Lean_LocalContext_addDecl(v_b_1858_, v___x_1871_);
v___x_1873_ = ((size_t)1ULL);
v___x_1874_ = lean_usize_add(v_i_1856_, v___x_1873_);
v_i_1856_ = v___x_1874_;
v_b_1858_ = v___x_1872_;
goto _start;
}
}
else
{
uint8_t v_tag_1883_; 
lean_dec_ref(v_b_1858_);
v_tag_1883_ = 1;
struct lean_results_1 _res = {v___y_1867_, v_tag_1883_};
return _res;
}
}
else
{
uint8_t v_tag_1884_; 
v_tag_1884_ = 0;
struct lean_results_1 _res = {v_b_1858_, v_tag_1884_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_Elab_WF_nonPropHaveToLet_spec__1___boxed(lean_object* v_as_1885_, lean_object* v_i_1886_, lean_object* v_stop_1887_, lean_object* v_b_1888_, lean_object* v___y_1889_, lean_object* v___y_1890_, lean_object* v___y_1891_, lean_object* v___y_1892_, lean_object* v___y_1893_){
_start:
{
size_t v_i_boxed_1894_; size_t v_stop_boxed_1895_; lean_object* v_res_1896_; 
v_i_boxed_1894_ = lean_unbox_usize(v_i_1886_);
lean_dec(v_i_1886_);
v_stop_boxed_1895_ = lean_unbox_usize(v_stop_1887_);
lean_dec(v_stop_1887_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_Elab_WF_nonPropHaveToLet_spec__1(v_as_1885_, v_i_boxed_1894_, v_stop_boxed_1895_, v_b_1888_, v___y_1889_, v___y_1890_, v___y_1891_, v___y_1892_);
v_res_1896_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1896_, 0, _res.v0);
}
lean_dec(v___y_1892_);
lean_dec_ref(v___y_1891_);
lean_dec(v___y_1890_);
lean_dec_ref(v___y_1889_);
lean_dec_ref(v_as_1885_);
return v_res_1896_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_Elab_WF_nonPropHaveToLet___lam__1(uint8_t v_a_1897_, lean_object* v_lctx_1898_, lean_object* v_xs_1899_, lean_object* v_b_1900_, lean_object* v___y_1901_, lean_object* v___y_1902_, lean_object* v___y_1903_, lean_object* v___y_1904_){
_start:
{
lean_object* v_a_1907_; lean_object* v___x_1915_; lean_object* v___x_1916_; uint8_t v___x_1917_; 
v___x_1915_ = lean_unsigned_to_nat(0u);
v___x_1916_ = lean_array_get_size(v_xs_1899_);
v___x_1917_ = lean_nat_dec_lt(v___x_1915_, v___x_1916_);
if (v___x_1917_ == 0)
{
v_a_1907_ = v_lctx_1898_;
goto v___jp_1906_;
}
else
{
size_t v___x_1918_; size_t v___x_1919_; lean_object* v___y_1920_; uint8_t v___y_1921_; 
v___x_1918_ = ((size_t)0ULL);
v___x_1919_ = lean_usize_of_nat(v___x_1916_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_Elab_WF_nonPropHaveToLet_spec__1(v_xs_1899_, v___x_1918_, v___x_1919_, v_lctx_1898_, v___y_1901_, v___y_1902_, v___y_1903_, v___y_1904_);
v___y_1920_ = _res.v0;
v___y_1921_ = _res.v1;
}
if (v___y_1921_ == 0)
{
v_a_1907_ = v___y_1920_;
goto v___jp_1906_;
}
else
{
uint8_t v_tag_1922_; 
lean_dec_ref(v_b_1900_);
lean_dec_ref(v_xs_1899_);
v_tag_1922_ = 1;
struct lean_results_1 _res = {v___y_1920_, v_tag_1922_};
return _res;
}
}
v___jp_1906_:
{
uint8_t v___x_1908_; lean_object* v___x_1909_; lean_object* v___x_1910_; lean_object* v___x_1911_; lean_object* v___x_1912_; 
v___x_1908_ = 1;
v___x_1909_ = lean_box(v_a_1897_);
v___x_1910_ = lean_box(v_a_1897_);
v___x_1911_ = lean_box(v___x_1908_);
v___x_1912_ = lean_alloc_closure((void*)(l_Lean_Meta_mkLetFVars___boxed), 10, 5);
lean_closure_set(v___x_1912_, 0, v_xs_1899_);
lean_closure_set(v___x_1912_, 1, v_b_1900_);
lean_closure_set(v___x_1912_, 2, v___x_1909_);
lean_closure_set(v___x_1912_, 3, v___x_1910_);
lean_closure_set(v___x_1912_, 4, v___x_1911_);
return l_Lean_Meta_withLCtx_x27___at___00__private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_Elab_WF_nonPropHaveToLet_spec__0___redArg(v_a_1907_, v___x_1912_, v___y_1901_, v___y_1902_, v___y_1903_, v___y_1904_);
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_Elab_WF_nonPropHaveToLet___lam__1___boxed(lean_object* v_a_1923_, lean_object* v_lctx_1924_, lean_object* v_xs_1925_, lean_object* v_b_1926_, lean_object* v___y_1927_, lean_object* v___y_1928_, lean_object* v___y_1929_, lean_object* v___y_1930_, lean_object* v___y_1931_){
_start:
{
uint8_t v_a_8892__boxed_1932_; lean_object* v_res_1933_; 
v_a_8892__boxed_1932_ = lean_unbox(v_a_1923_);
{
struct lean_results_1 _res = l___private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_Elab_WF_nonPropHaveToLet___lam__1(v_a_8892__boxed_1932_, v_lctx_1924_, v_xs_1925_, v_b_1926_, v___y_1927_, v___y_1928_, v___y_1929_, v___y_1930_);
v_res_1933_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1933_, 0, _res.v0);
}
lean_dec(v___y_1930_);
lean_dec_ref(v___y_1929_);
lean_dec(v___y_1928_);
lean_dec_ref(v___y_1927_);
return v_res_1933_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_Elab_WF_nonPropHaveToLet___lam__2(lean_object* v_e_1934_, lean_object* v___y_1935_, lean_object* v___y_1936_, lean_object* v___y_1937_, lean_object* v___y_1938_){
_start:
{
lean_object* v___y_1940_; uint8_t v___y_1941_; 
lean_inc_ref(v_e_1934_);
{
struct lean_results_1 _res = l_Lean_Meta_isProof(v_e_1934_, v___y_1935_, v___y_1936_, v___y_1937_, v___y_1938_);
v___y_1940_ = _res.v0;
v___y_1941_ = _res.v1;
}
if (v___y_1941_ == 0)
{
uint8_t v___x_1942_; 
v___x_1942_ = lean_unbox(v___y_1940_);
if (v___x_1942_ == 0)
{
uint8_t v___x_1943_; 
v___x_1943_ = l_Lean_Expr_isLet(v_e_1934_);
if (v___x_1943_ == 0)
{
lean_object* v___x_1944_; uint8_t v_tag_1945_; 
lean_dec(v___y_1940_);
lean_dec_ref(v_e_1934_);
v___x_1944_ = ((lean_object*)(l_Lean_Elab_WF_paramProj___closed__0));
v_tag_1945_ = 0;
struct lean_results_1 _res = {v___x_1944_, v_tag_1945_};
return _res;
}
else
{
lean_object* v_lctx_1946_; lean_object* v___f_1947_; uint8_t v___x_1948_; uint8_t v___x_1949_; lean_object* v___y_1950_; uint8_t v___y_1951_; 
v_lctx_1946_ = lean_ctor_get(v___y_1935_, 2);
lean_inc_ref(v_lctx_1946_);
lean_inc(v___y_1940_);
v___f_1947_ = lean_alloc_closure((void*)(l___private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_Elab_WF_nonPropHaveToLet___lam__1___boxed), 9, 2);
lean_closure_set(v___f_1947_, 0, v___y_1940_);
lean_closure_set(v___f_1947_, 1, v_lctx_1946_);
v___x_1948_ = lean_unbox(v___y_1940_);
v___x_1949_ = lean_unbox(v___y_1940_);
lean_dec(v___y_1940_);
{
struct lean_results_1 _res = l_Lean_Meta_letTelescope___at___00__private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_Elab_WF_nonPropHaveToLet_spec__2___redArg(v_e_1934_, v___f_1947_, v___x_1948_, v___x_1943_, v___x_1949_, v___y_1935_, v___y_1936_, v___y_1937_, v___y_1938_);
v___y_1950_ = _res.v0;
v___y_1951_ = _res.v1;
}
if (v___y_1951_ == 0)
{
lean_object* v___x_1952_; lean_object* v___x_1953_; uint8_t v_tag_1954_; 
v___x_1952_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1952_, 0, v___y_1950_);
v___x_1953_ = lean_alloc_ctor(2, 1, 0);
lean_ctor_set(v___x_1953_, 0, v___x_1952_);
v_tag_1954_ = 0;
struct lean_results_1 _res = {v___x_1953_, v_tag_1954_};
return _res;
}
else
{
uint8_t v_tag_1955_; 
v_tag_1955_ = 1;
struct lean_results_1 _res = {v___y_1950_, v_tag_1955_};
return _res;
}
}
}
else
{
lean_object* v___x_1956_; uint8_t v_tag_1957_; 
lean_dec(v___y_1940_);
v___x_1956_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1956_, 0, v_e_1934_);
v_tag_1957_ = 0;
struct lean_results_1 _res = {v___x_1956_, v_tag_1957_};
return _res;
}
}
else
{
uint8_t v_tag_1958_; 
lean_dec_ref(v_e_1934_);
v_tag_1958_ = 1;
struct lean_results_1 _res = {v___y_1940_, v_tag_1958_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_Elab_WF_nonPropHaveToLet___lam__2___boxed(lean_object* v_e_1959_, lean_object* v___y_1960_, lean_object* v___y_1961_, lean_object* v___y_1962_, lean_object* v___y_1963_, lean_object* v___y_1964_){
_start:
{
lean_object* v_res_1965_; 
{
struct lean_results_1 _res = l___private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_Elab_WF_nonPropHaveToLet___lam__2(v_e_1959_, v___y_1960_, v___y_1961_, v___y_1962_, v___y_1963_);
v_res_1965_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1965_, 0, _res.v0);
}
lean_dec(v___y_1963_);
lean_dec_ref(v___y_1962_);
lean_dec(v___y_1961_);
lean_dec_ref(v___y_1960_);
return v_res_1965_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_transform___at___00__private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_Elab_WF_nonPropHaveToLet_spec__3___lam__0(lean_object* v_00_u03b1_1966_, lean_object* v_x_1967_, lean_object* v___y_1968_, lean_object* v___y_1969_, lean_object* v___y_1970_, lean_object* v___y_1971_){
_start:
{
lean_object* v___x_1973_; uint8_t v_tag_1974_; 
v___x_1973_ = lean_apply_1(v_x_1967_, lean_box(0));
v_tag_1974_ = 0;
struct lean_results_1 _res = {v___x_1973_, v_tag_1974_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_transform___at___00__private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_Elab_WF_nonPropHaveToLet_spec__3___lam__0___boxed(lean_object* v_00_u03b1_1975_, lean_object* v_x_1976_, lean_object* v___y_1977_, lean_object* v___y_1978_, lean_object* v___y_1979_, lean_object* v___y_1980_, lean_object* v___y_1981_){
_start:
{
lean_object* v_res_1982_; 
{
struct lean_results_1 _res = l_Lean_Meta_transform___at___00__private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_Elab_WF_nonPropHaveToLet_spec__3___lam__0(v_00_u03b1_1975_, v_x_1976_, v___y_1977_, v___y_1978_, v___y_1979_, v___y_1980_);
v_res_1982_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1982_, 0, _res.v0);
}
lean_dec(v___y_1980_);
lean_dec_ref(v___y_1979_);
lean_dec(v___y_1978_);
lean_dec_ref(v___y_1977_);
return v_res_1982_;
}
}
static lean_object* _init_l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00__private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_Elab_WF_nonPropHaveToLet_spec__3_spec__3_spec__11_spec__15___redArg___closed__3(void){
_start:
{
lean_object* v___x_1988_; lean_object* v___x_1989_; 
v___x_1988_ = l_Lean_maxRecDepthErrorMessage;
v___x_1989_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_1989_, 0, v___x_1988_);
return v___x_1989_;
}
}
static lean_object* _init_l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00__private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_Elab_WF_nonPropHaveToLet_spec__3_spec__3_spec__11_spec__15___redArg___closed__4(void){
_start:
{
lean_object* v___x_1990_; lean_object* v___x_1991_; 
v___x_1990_ = lean_obj_once(&l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00__private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_Elab_WF_nonPropHaveToLet_spec__3_spec__3_spec__11_spec__15___redArg___closed__3, &l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00__private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_Elab_WF_nonPropHaveToLet_spec__3_spec__3_spec__11_spec__15___redArg___closed__3_once, _init_l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00__private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_Elab_WF_nonPropHaveToLet_spec__3_spec__3_spec__11_spec__15___redArg___closed__3);
v___x_1991_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1991_, 0, v___x_1990_);
return v___x_1991_;
}
}
static lean_object* _init_l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00__private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_Elab_WF_nonPropHaveToLet_spec__3_spec__3_spec__11_spec__15___redArg___closed__5(void){
_start:
{
lean_object* v___x_1992_; lean_object* v___x_1993_; lean_object* v___x_1994_; 
v___x_1992_ = lean_obj_once(&l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00__private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_Elab_WF_nonPropHaveToLet_spec__3_spec__3_spec__11_spec__15___redArg___closed__4, &l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00__private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_Elab_WF_nonPropHaveToLet_spec__3_spec__3_spec__11_spec__15___redArg___closed__4_once, _init_l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00__private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_Elab_WF_nonPropHaveToLet_spec__3_spec__3_spec__11_spec__15___redArg___closed__4);
v___x_1993_ = ((lean_object*)(l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00__private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_Elab_WF_nonPropHaveToLet_spec__3_spec__3_spec__11_spec__15___redArg___closed__2));
v___x_1994_ = lean_alloc_ctor(9, 2, 0);
lean_ctor_set(v___x_1994_, 0, v___x_1993_);
lean_ctor_set(v___x_1994_, 1, v___x_1992_);
return v___x_1994_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00__private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_Elab_WF_nonPropHaveToLet_spec__3_spec__3_spec__11_spec__15___redArg(lean_object* v_ref_1995_){
_start:
{
lean_object* v___x_1997_; lean_object* v___x_1998_; uint8_t v_tag_1999_; 
v___x_1997_ = lean_obj_once(&l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00__private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_Elab_WF_nonPropHaveToLet_spec__3_spec__3_spec__11_spec__15___redArg___closed__5, &l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00__private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_Elab_WF_nonPropHaveToLet_spec__3_spec__3_spec__11_spec__15___redArg___closed__5_once, _init_l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00__private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_Elab_WF_nonPropHaveToLet_spec__3_spec__3_spec__11_spec__15___redArg___closed__5);
v___x_1998_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1998_, 0, v_ref_1995_);
lean_ctor_set(v___x_1998_, 1, v___x_1997_);
v_tag_1999_ = 1;
struct lean_results_1 _res = {v___x_1998_, v_tag_1999_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00__private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_Elab_WF_nonPropHaveToLet_spec__3_spec__3_spec__11_spec__15___redArg___boxed(lean_object* v_ref_2000_, lean_object* v___y_2001_){
_start:
{
lean_object* v_res_2002_; 
{
struct lean_results_1 _res = l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00__private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_Elab_WF_nonPropHaveToLet_spec__3_spec__3_spec__11_spec__15___redArg(v_ref_2000_);
v_res_2002_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2002_, 0, _res.v0);
}
return v_res_2002_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00__private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_Elab_WF_nonPropHaveToLet_spec__3_spec__3_spec__11___redArg(lean_object* v_x_2003_, lean_object* v___y_2004_, lean_object* v___y_2005_, lean_object* v___y_2006_, lean_object* v___y_2007_, lean_object* v___y_2008_){
_start:
{
lean_object* v___y_2011_; lean_object* v_toCold_2014_; lean_object* v_currRecDepth_2015_; lean_object* v_ref_2016_; uint16_t v_optionFlags_2017_; uint8_t v_suppressElabErrors_2018_; uint8_t v_checkDeprecated_2019_; uint8_t v_isRecordingDeps_2020_; lean_object* v_maxRecDepth_2026_; lean_object* v___x_2027_; uint8_t v___x_2028_; 
v_toCold_2014_ = lean_ctor_get(v___y_2007_, 0);
v_currRecDepth_2015_ = lean_ctor_get(v___y_2007_, 1);
v_ref_2016_ = lean_ctor_get(v___y_2007_, 2);
v_optionFlags_2017_ = lean_ctor_get_uint16(v___y_2007_, sizeof(void*)*3);
v_suppressElabErrors_2018_ = lean_ctor_get_uint8(v___y_2007_, sizeof(void*)*3 + 2);
v_checkDeprecated_2019_ = lean_ctor_get_uint8(v___y_2007_, sizeof(void*)*3 + 3);
v_isRecordingDeps_2020_ = lean_ctor_get_uint8(v___y_2007_, sizeof(void*)*3 + 4);
v_maxRecDepth_2026_ = lean_ctor_get(v_toCold_2014_, 3);
v___x_2027_ = lean_unsigned_to_nat(0u);
v___x_2028_ = lean_nat_dec_eq(v_maxRecDepth_2026_, v___x_2027_);
if (v___x_2028_ == 0)
{
uint8_t v___x_2029_; 
v___x_2029_ = lean_nat_dec_eq(v_currRecDepth_2015_, v_maxRecDepth_2026_);
if (v___x_2029_ == 0)
{
goto v___jp_2021_;
}
else
{
lean_object* v___x_2030_; 
lean_dec_ref(v_x_2003_);
lean_inc(v_ref_2016_);
{
struct lean_results_1 _res = l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00__private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_Elab_WF_nonPropHaveToLet_spec__3_spec__3_spec__11_spec__15___redArg(v_ref_2016_);
v___x_2030_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_2030_, 0, _res.v0);
}
v___y_2011_ = v___x_2030_;
goto v___jp_2010_;
}
}
else
{
goto v___jp_2021_;
}
v___jp_2010_:
{
if (lean_ptr_tag(v___y_2011_) == 0)
{
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___y_2011_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___y_2011_);
lean_dec_ref(v___y_2011_);
return _res;
}
else
{
lean_object* v_a_2012_; uint8_t v_tag_2013_; 
v_a_2012_ = lean_ctor_get(v___y_2011_, 0);
lean_inc(v_a_2012_);
lean_dec_ref_known(v___y_2011_, 1);
v_tag_2013_ = 1;
struct lean_results_1 _res = {v_a_2012_, v_tag_2013_};
return _res;
}
}
v___jp_2021_:
{
lean_object* v___x_2022_; lean_object* v___x_2023_; lean_object* v___x_2024_; lean_object* v___x_2025_; 
v___x_2022_ = lean_unsigned_to_nat(1u);
v___x_2023_ = lean_nat_add(v_currRecDepth_2015_, v___x_2022_);
lean_inc(v_ref_2016_);
lean_inc_ref(v_toCold_2014_);
v___x_2024_ = lean_alloc_ctor(0, 3, 5);
lean_ctor_set(v___x_2024_, 0, v_toCold_2014_);
lean_ctor_set(v___x_2024_, 1, v___x_2023_);
lean_ctor_set(v___x_2024_, 2, v_ref_2016_);
lean_ctor_set_uint16(v___x_2024_, sizeof(void*)*3, v_optionFlags_2017_);
lean_ctor_set_uint8(v___x_2024_, sizeof(void*)*3 + 2, v_suppressElabErrors_2018_);
lean_ctor_set_uint8(v___x_2024_, sizeof(void*)*3 + 3, v_checkDeprecated_2019_);
lean_ctor_set_uint8(v___x_2024_, sizeof(void*)*3 + 4, v_isRecordingDeps_2020_);
lean_inc(v___y_2008_);
lean_inc(v___y_2006_);
lean_inc_ref(v___y_2005_);
lean_inc(v___y_2004_);
v___x_2025_ = lean_apply_6(v_x_2003_, v___y_2004_, v___y_2005_, v___y_2006_, v___x_2024_, v___y_2008_, lean_box(0));
v___y_2011_ = v___x_2025_;
goto v___jp_2010_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00__private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_Elab_WF_nonPropHaveToLet_spec__3_spec__3_spec__11___redArg___boxed(lean_object* v_x_2031_, lean_object* v___y_2032_, lean_object* v___y_2033_, lean_object* v___y_2034_, lean_object* v___y_2035_, lean_object* v___y_2036_, lean_object* v___y_2037_){
_start:
{
lean_object* v_res_2038_; 
{
struct lean_results_1 _res = l_Lean_Meta_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00__private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_Elab_WF_nonPropHaveToLet_spec__3_spec__3_spec__11___redArg(v_x_2031_, v___y_2032_, v___y_2033_, v___y_2034_, v___y_2035_, v___y_2036_);
v_res_2038_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2038_, 0, _res.v0);
}
lean_dec(v___y_2036_);
lean_dec_ref(v___y_2035_);
lean_dec(v___y_2034_);
lean_dec_ref(v___y_2033_);
lean_dec(v___y_2032_);
return v_res_2038_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitForall___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00__private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_Elab_WF_nonPropHaveToLet_spec__3_spec__3_spec__8_spec__10___redArg___lam__0(lean_object* v_k_2039_, lean_object* v___y_2040_, lean_object* v_b_2041_, lean_object* v___y_2042_, lean_object* v___y_2043_, lean_object* v___y_2044_, lean_object* v___y_2045_){
_start:
{
lean_object* v___x_2047_; 
lean_inc(v___y_2045_);
lean_inc_ref(v___y_2044_);
lean_inc(v___y_2043_);
lean_inc_ref(v___y_2042_);
lean_inc(v___y_2040_);
v___x_2047_ = lean_apply_7(v_k_2039_, v_b_2041_, v___y_2040_, v___y_2042_, v___y_2043_, v___y_2044_, v___y_2045_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_2047_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_2047_);
lean_dec_ref(v___x_2047_);
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitForall___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00__private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_Elab_WF_nonPropHaveToLet_spec__3_spec__3_spec__8_spec__10___redArg___lam__0___boxed(lean_object* v_k_2048_, lean_object* v___y_2049_, lean_object* v_b_2050_, lean_object* v___y_2051_, lean_object* v___y_2052_, lean_object* v___y_2053_, lean_object* v___y_2054_, lean_object* v___y_2055_){
_start:
{
lean_object* v_res_2056_; 
{
struct lean_results_1 _res = l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitForall___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00__private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_Elab_WF_nonPropHaveToLet_spec__3_spec__3_spec__8_spec__10___redArg___lam__0(v_k_2048_, v___y_2049_, v_b_2050_, v___y_2051_, v___y_2052_, v___y_2053_, v___y_2054_);
v_res_2056_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2056_, 0, _res.v0);
}
lean_dec(v___y_2054_);
lean_dec_ref(v___y_2053_);
lean_dec(v___y_2052_);
lean_dec_ref(v___y_2051_);
lean_dec(v___y_2049_);
return v_res_2056_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitForall___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00__private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_Elab_WF_nonPropHaveToLet_spec__3_spec__3_spec__8_spec__10___redArg(lean_object* v_name_2057_, uint8_t v_bi_2058_, lean_object* v_type_2059_, lean_object* v_k_2060_, uint8_t v_kind_2061_, lean_object* v___y_2062_, lean_object* v___y_2063_, lean_object* v___y_2064_, lean_object* v___y_2065_, lean_object* v___y_2066_){
_start:
{
lean_object* v___f_2068_; lean_object* v___y_2069_; uint8_t v___y_2070_; 
lean_inc(v___y_2062_);
v___f_2068_ = lean_alloc_closure((void*)(l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitForall___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00__private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_Elab_WF_nonPropHaveToLet_spec__3_spec__3_spec__8_spec__10___redArg___lam__0___boxed), 8, 2);
lean_closure_set(v___f_2068_, 0, v_k_2060_);
lean_closure_set(v___f_2068_, 1, v___y_2062_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalDeclImp(lean_box(0), v_name_2057_, v_bi_2058_, v_type_2059_, v___f_2068_, v_kind_2061_, v___y_2063_, v___y_2064_, v___y_2065_, v___y_2066_);
v___y_2069_ = _res.v0;
v___y_2070_ = _res.v1;
}
if (v___y_2070_ == 0)
{
struct lean_results_1 _res = {v___y_2069_, v___y_2070_};
return _res;
}
else
{
uint8_t v_tag_2071_; 
v_tag_2071_ = 1;
struct lean_results_1 _res = {v___y_2069_, v_tag_2071_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitForall___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00__private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_Elab_WF_nonPropHaveToLet_spec__3_spec__3_spec__8_spec__10___redArg___boxed(lean_object* v_name_2072_, lean_object* v_bi_2073_, lean_object* v_type_2074_, lean_object* v_k_2075_, lean_object* v_kind_2076_, lean_object* v___y_2077_, lean_object* v___y_2078_, lean_object* v___y_2079_, lean_object* v___y_2080_, lean_object* v___y_2081_, lean_object* v___y_2082_){
_start:
{
uint8_t v_bi_boxed_2083_; uint8_t v_kind_boxed_2084_; lean_object* v_res_2085_; 
v_bi_boxed_2083_ = lean_unbox(v_bi_2073_);
v_kind_boxed_2084_ = lean_unbox(v_kind_2076_);
{
struct lean_results_1 _res = l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitForall___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00__private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_Elab_WF_nonPropHaveToLet_spec__3_spec__3_spec__8_spec__10___redArg(v_name_2072_, v_bi_boxed_2083_, v_type_2074_, v_k_2075_, v_kind_boxed_2084_, v___y_2077_, v___y_2078_, v___y_2079_, v___y_2080_, v___y_2081_);
v_res_2085_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2085_, 0, _res.v0);
}
lean_dec(v___y_2081_);
lean_dec_ref(v___y_2080_);
lean_dec(v___y_2079_);
lean_dec_ref(v___y_2078_);
lean_dec(v___y_2077_);
return v_res_2085_;
}
}
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00__private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_Elab_WF_nonPropHaveToLet_spec__3_spec__3_spec__7___redArg___lam__2(lean_object* v___x_2086_, lean_object* v___y_2087_, lean_object* v___y_2088_, lean_object* v___y_2089_, lean_object* v___y_2090_){
_start:
{
uint8_t v_tag_2092_; 
v_tag_2092_ = 0;
struct lean_results_1 _res = {v___x_2086_, v_tag_2092_};
return _res;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00__private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_Elab_WF_nonPropHaveToLet_spec__3_spec__3_spec__7___redArg___lam__2___boxed(lean_object* v___x_2093_, lean_object* v___y_2094_, lean_object* v___y_2095_, lean_object* v___y_2096_, lean_object* v___y_2097_, lean_object* v___y_2098_){
_start:
{
lean_object* v_res_2099_; 
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00__private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_Elab_WF_nonPropHaveToLet_spec__3_spec__3_spec__7___redArg___lam__2(v___x_2093_, v___y_2094_, v___y_2095_, v___y_2096_, v___y_2097_);
v_res_2099_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2099_, 0, _res.v0);
}
lean_dec(v___y_2097_);
lean_dec_ref(v___y_2096_);
lean_dec(v___y_2095_);
lean_dec_ref(v___y_2094_);
return v_res_2099_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLetDecl___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLet___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00__private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_Elab_WF_nonPropHaveToLet_spec__3_spec__3_spec__10_spec__13___redArg(lean_object* v_name_2100_, lean_object* v_type_2101_, lean_object* v_val_2102_, lean_object* v_k_2103_, uint8_t v_nondep_2104_, uint8_t v_kind_2105_, lean_object* v___y_2106_, lean_object* v___y_2107_, lean_object* v___y_2108_, lean_object* v___y_2109_, lean_object* v___y_2110_){
_start:
{
lean_object* v___f_2112_; lean_object* v___y_2113_; uint8_t v___y_2114_; 
lean_inc(v___y_2106_);
v___f_2112_ = lean_alloc_closure((void*)(l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitForall___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00__private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_Elab_WF_nonPropHaveToLet_spec__3_spec__3_spec__8_spec__10___redArg___lam__0___boxed), 8, 2);
lean_closure_set(v___f_2112_, 0, v_k_2103_);
lean_closure_set(v___f_2112_, 1, v___y_2106_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Basic_0__Lean_Meta_withLetDeclImp(lean_box(0), v_name_2100_, v_type_2101_, v_val_2102_, v___f_2112_, v_nondep_2104_, v_kind_2105_, v___y_2107_, v___y_2108_, v___y_2109_, v___y_2110_);
v___y_2113_ = _res.v0;
v___y_2114_ = _res.v1;
}
if (v___y_2114_ == 0)
{
struct lean_results_1 _res = {v___y_2113_, v___y_2114_};
return _res;
}
else
{
uint8_t v_tag_2115_; 
v_tag_2115_ = 1;
struct lean_results_1 _res = {v___y_2113_, v_tag_2115_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLetDecl___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLet___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00__private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_Elab_WF_nonPropHaveToLet_spec__3_spec__3_spec__10_spec__13___redArg___boxed(lean_object* v_name_2116_, lean_object* v_type_2117_, lean_object* v_val_2118_, lean_object* v_k_2119_, lean_object* v_nondep_2120_, lean_object* v_kind_2121_, lean_object* v___y_2122_, lean_object* v___y_2123_, lean_object* v___y_2124_, lean_object* v___y_2125_, lean_object* v___y_2126_, lean_object* v___y_2127_){
_start:
{
uint8_t v_nondep_boxed_2128_; uint8_t v_kind_boxed_2129_; lean_object* v_res_2130_; 
v_nondep_boxed_2128_ = lean_unbox(v_nondep_2120_);
v_kind_boxed_2129_ = lean_unbox(v_kind_2121_);
{
struct lean_results_1 _res = l_Lean_Meta_withLetDecl___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLet___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00__private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_Elab_WF_nonPropHaveToLet_spec__3_spec__3_spec__10_spec__13___redArg(v_name_2116_, v_type_2117_, v_val_2118_, v_k_2119_, v_nondep_boxed_2128_, v_kind_boxed_2129_, v___y_2122_, v___y_2123_, v___y_2124_, v___y_2125_, v___y_2126_);
v_res_2130_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2130_, 0, _res.v0);
}
lean_dec(v___y_2126_);
lean_dec_ref(v___y_2125_);
lean_dec(v___y_2124_);
lean_dec_ref(v___y_2123_);
lean_dec(v___y_2122_);
return v_res_2130_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00__private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_Elab_WF_nonPropHaveToLet_spec__3_spec__3_spec__4_spec__5___redArg(lean_object* v_a_2131_, lean_object* v_x_2132_){
_start:
{
if (!lean_is_scalar(v_x_2132_))
{
lean_object* v_key_2134_; lean_object* v_value_2135_; lean_object* v_tail_2136_; uint8_t v___x_2137_; 
v_key_2134_ = lean_ctor_get(v_x_2132_, 0);
v_value_2135_ = lean_ctor_get(v_x_2132_, 1);
v_tail_2136_ = lean_ctor_get(v_x_2132_, 2);
v___x_2137_ = l_Lean_ExprStructEq_beq(v_key_2134_, v_a_2131_);
if (v___x_2137_ == 0)
{
v_x_2132_ = v_tail_2136_;
goto _start;
}
else
{
lean_object* v___x_2139_; 
lean_inc(v_value_2135_);
v___x_2139_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2139_, 0, v_value_2135_);
return v___x_2139_;
}
}
else
{
lean_object* v___x_2133_; 
v___x_2133_ = lean_box(0);
return v___x_2133_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00__private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_Elab_WF_nonPropHaveToLet_spec__3_spec__3_spec__4_spec__5___redArg___boxed(lean_object* v_a_2140_, lean_object* v_x_2141_){
_start:
{
lean_object* v_res_2142_; 
v_res_2142_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00__private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_Elab_WF_nonPropHaveToLet_spec__3_spec__3_spec__4_spec__5___redArg(v_a_2140_, v_x_2141_);
lean_dec(v_x_2141_);
lean_dec_ref(v_a_2140_);
return v_res_2142_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00__private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_Elab_WF_nonPropHaveToLet_spec__3_spec__3_spec__4___redArg(lean_object* v_m_2143_, lean_object* v_a_2144_){
_start:
{
lean_object* v_buckets_2145_; lean_object* v___x_2146_; uint64_t v___x_2147_; uint64_t v___x_2148_; uint64_t v___x_2149_; uint64_t v_fold_2150_; uint64_t v___x_2151_; uint64_t v___x_2152_; uint64_t v___x_2153_; size_t v___x_2154_; size_t v___x_2155_; size_t v___x_2156_; size_t v___x_2157_; size_t v___x_2158_; lean_object* v___x_2159_; lean_object* v___x_2160_; 
v_buckets_2145_ = lean_ctor_get(v_m_2143_, 1);
v___x_2146_ = lean_array_get_size(v_buckets_2145_);
v___x_2147_ = l_Lean_ExprStructEq_hash(v_a_2144_);
v___x_2148_ = 32ULL;
v___x_2149_ = lean_uint64_shift_right(v___x_2147_, v___x_2148_);
v_fold_2150_ = lean_uint64_xor(v___x_2147_, v___x_2149_);
v___x_2151_ = 16ULL;
v___x_2152_ = lean_uint64_shift_right(v_fold_2150_, v___x_2151_);
v___x_2153_ = lean_uint64_xor(v_fold_2150_, v___x_2152_);
v___x_2154_ = lean_uint64_to_usize(v___x_2153_);
v___x_2155_ = lean_usize_of_nat(v___x_2146_);
v___x_2156_ = ((size_t)1ULL);
v___x_2157_ = lean_usize_sub(v___x_2155_, v___x_2156_);
v___x_2158_ = lean_usize_land(v___x_2154_, v___x_2157_);
v___x_2159_ = lean_array_uget_borrowed(v_buckets_2145_, v___x_2158_);
v___x_2160_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00__private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_Elab_WF_nonPropHaveToLet_spec__3_spec__3_spec__4_spec__5___redArg(v_a_2144_, v___x_2159_);
return v___x_2160_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00__private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_Elab_WF_nonPropHaveToLet_spec__3_spec__3_spec__4___redArg___boxed(lean_object* v_m_2161_, lean_object* v_a_2162_){
_start:
{
lean_object* v_res_2163_; 
v_res_2163_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00__private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_Elab_WF_nonPropHaveToLet_spec__3_spec__3_spec__4___redArg(v_m_2161_, v_a_2162_);
lean_dec_ref(v_a_2162_);
lean_dec_ref(v_m_2161_);
return v_res_2163_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00__private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_Elab_WF_nonPropHaveToLet_spec__3_spec__3___lam__0(lean_object* v_00_u03b1_2164_, lean_object* v_x_2165_, lean_object* v___y_2166_, lean_object* v___y_2167_, lean_object* v___y_2168_, lean_object* v___y_2169_){
_start:
{
lean_object* v___x_2171_; uint8_t v_tag_2172_; 
v___x_2171_ = lean_apply_1(v_x_2165_, lean_box(0));
v_tag_2172_ = 0;
struct lean_results_1 _res = {v___x_2171_, v_tag_2172_};
return _res;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00__private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_Elab_WF_nonPropHaveToLet_spec__3_spec__3___lam__0___boxed(lean_object* v_00_u03b1_2173_, lean_object* v_x_2174_, lean_object* v___y_2175_, lean_object* v___y_2176_, lean_object* v___y_2177_, lean_object* v___y_2178_, lean_object* v___y_2179_){
_start:
{
lean_object* v_res_2180_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00__private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_Elab_WF_nonPropHaveToLet_spec__3_spec__3___lam__0(v_00_u03b1_2173_, v_x_2174_, v___y_2175_, v___y_2176_, v___y_2177_, v___y_2178_);
v_res_2180_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2180_, 0, _res.v0);
}
lean_dec(v___y_2178_);
lean_dec_ref(v___y_2177_);
lean_dec(v___y_2176_);
lean_dec_ref(v___y_2175_);
return v_res_2180_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00__private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_Elab_WF_nonPropHaveToLet_spec__3_spec__3_spec__12_spec__18_spec__19_spec__20___redArg(lean_object* v_x_2181_, lean_object* v_x_2182_){
_start:
{
if (!lean_is_scalar(v_x_2182_))
{
lean_object* v_key_2183_; lean_object* v_value_2184_; lean_object* v_tail_2185_; lean_object* v___x_2187_; uint8_t v_isShared_2188_; uint8_t v_isSharedCheck_2208_; 
v_key_2183_ = lean_ctor_get(v_x_2182_, 0);
v_value_2184_ = lean_ctor_get(v_x_2182_, 1);
v_tail_2185_ = lean_ctor_get(v_x_2182_, 2);
v_isSharedCheck_2208_ = !lean_is_exclusive(v_x_2182_);
if (v_isSharedCheck_2208_ == 0)
{
v___x_2187_ = v_x_2182_;
v_isShared_2188_ = v_isSharedCheck_2208_;
goto v_resetjp_2186_;
}
else
{
lean_inc(v_tail_2185_);
lean_inc(v_value_2184_);
lean_inc(v_key_2183_);
lean_dec(v_x_2182_);
v___x_2187_ = lean_box(0);
v_isShared_2188_ = v_isSharedCheck_2208_;
goto v_resetjp_2186_;
}
v_resetjp_2186_:
{
lean_object* v___x_2189_; uint64_t v___x_2190_; uint64_t v___x_2191_; uint64_t v___x_2192_; uint64_t v_fold_2193_; uint64_t v___x_2194_; uint64_t v___x_2195_; uint64_t v___x_2196_; size_t v___x_2197_; size_t v___x_2198_; size_t v___x_2199_; size_t v___x_2200_; size_t v___x_2201_; lean_object* v___x_2202_; lean_object* v___x_2204_; 
v___x_2189_ = lean_array_get_size(v_x_2181_);
v___x_2190_ = l_Lean_ExprStructEq_hash(v_key_2183_);
v___x_2191_ = 32ULL;
v___x_2192_ = lean_uint64_shift_right(v___x_2190_, v___x_2191_);
v_fold_2193_ = lean_uint64_xor(v___x_2190_, v___x_2192_);
v___x_2194_ = 16ULL;
v___x_2195_ = lean_uint64_shift_right(v_fold_2193_, v___x_2194_);
v___x_2196_ = lean_uint64_xor(v_fold_2193_, v___x_2195_);
v___x_2197_ = lean_uint64_to_usize(v___x_2196_);
v___x_2198_ = lean_usize_of_nat(v___x_2189_);
v___x_2199_ = ((size_t)1ULL);
v___x_2200_ = lean_usize_sub(v___x_2198_, v___x_2199_);
v___x_2201_ = lean_usize_land(v___x_2197_, v___x_2200_);
v___x_2202_ = lean_array_uget_borrowed(v_x_2181_, v___x_2201_);
lean_inc(v___x_2202_);
if (v_isShared_2188_ == 0)
{
lean_ctor_set(v___x_2187_, 2, v___x_2202_);
v___x_2204_ = v___x_2187_;
goto v_reusejp_2203_;
}
else
{
lean_object* v_reuseFailAlloc_2207_; 
v_reuseFailAlloc_2207_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_2207_, 0, v_key_2183_);
lean_ctor_set(v_reuseFailAlloc_2207_, 1, v_value_2184_);
lean_ctor_set(v_reuseFailAlloc_2207_, 2, v___x_2202_);
v___x_2204_ = v_reuseFailAlloc_2207_;
goto v_reusejp_2203_;
}
v_reusejp_2203_:
{
lean_object* v___x_2205_; 
v___x_2205_ = lean_array_uset(v_x_2181_, v___x_2201_, v___x_2204_);
v_x_2181_ = v___x_2205_;
v_x_2182_ = v_tail_2185_;
goto _start;
}
}
}
else
{
return v_x_2181_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00__private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_Elab_WF_nonPropHaveToLet_spec__3_spec__3_spec__12_spec__18_spec__19___redArg(lean_object* v_i_2209_, lean_object* v_source_2210_, lean_object* v_target_2211_){
_start:
{
lean_object* v___x_2212_; uint8_t v___x_2213_; 
v___x_2212_ = lean_array_get_size(v_source_2210_);
v___x_2213_ = lean_nat_dec_lt(v_i_2209_, v___x_2212_);
if (v___x_2213_ == 0)
{
lean_dec_ref(v_source_2210_);
lean_dec(v_i_2209_);
return v_target_2211_;
}
else
{
lean_object* v_xs_2214_; lean_object* v_es_2215_; lean_object* v___x_2216_; lean_object* v_source_2217_; lean_object* v_target_2218_; lean_object* v___x_2219_; lean_object* v___x_2220_; 
v_xs_2214_ = lean_ensure_exclusive_array(v_source_2210_);
v_es_2215_ = lean_array_fget_borrowed(v_xs_2214_, v_i_2209_);
v___x_2216_ = lean_box(0);
v_source_2217_ = lean_array_fset_exclusive_no_dec(v_xs_2214_, v_i_2209_, v___x_2216_);
v_target_2218_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00__private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_Elab_WF_nonPropHaveToLet_spec__3_spec__3_spec__12_spec__18_spec__19_spec__20___redArg(v_target_2211_, v_es_2215_);
v___x_2219_ = lean_unsigned_to_nat(1u);
v___x_2220_ = lean_nat_add(v_i_2209_, v___x_2219_);
lean_dec(v_i_2209_);
v_i_2209_ = v___x_2220_;
v_source_2210_ = v_source_2217_;
v_target_2211_ = v_target_2218_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00__private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_Elab_WF_nonPropHaveToLet_spec__3_spec__3_spec__12_spec__18___redArg(lean_object* v_data_2222_){
_start:
{
lean_object* v___x_2223_; lean_object* v___x_2224_; lean_object* v_nbuckets_2225_; lean_object* v___x_2226_; lean_object* v___x_2227_; lean_object* v___x_2228_; lean_object* v___x_2229_; lean_object* v___x_2230_; 
v___x_2223_ = lean_array_get_size(v_data_2222_);
v___x_2224_ = lean_unsigned_to_nat(2u);
v_nbuckets_2225_ = lean_nat_mul(v___x_2223_, v___x_2224_);
v___x_2226_ = lean_unsigned_to_nat(0u);
v___x_2227_ = lean_box(0);
v___x_2228_ = lean_mk_array(v_nbuckets_2225_, v___x_2227_);
v___x_2229_ = lean_array_propagate_mark(v_data_2222_, v___x_2228_);
v___x_2230_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00__private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_Elab_WF_nonPropHaveToLet_spec__3_spec__3_spec__12_spec__18_spec__19___redArg(v___x_2226_, v_data_2222_, v___x_2229_);
return v___x_2230_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00__private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_Elab_WF_nonPropHaveToLet_spec__3_spec__3_spec__12_spec__19___redArg(lean_object* v_a_2231_, lean_object* v_b_2232_, lean_object* v_x_2233_){
_start:
{
if (!lean_is_scalar(v_x_2233_))
{
lean_object* v_key_2234_; lean_object* v_value_2235_; lean_object* v_tail_2236_; lean_object* v___x_2238_; uint8_t v_isShared_2239_; uint8_t v_isSharedCheck_2248_; 
v_key_2234_ = lean_ctor_get(v_x_2233_, 0);
v_value_2235_ = lean_ctor_get(v_x_2233_, 1);
v_tail_2236_ = lean_ctor_get(v_x_2233_, 2);
v_isSharedCheck_2248_ = !lean_is_exclusive(v_x_2233_);
if (v_isSharedCheck_2248_ == 0)
{
v___x_2238_ = v_x_2233_;
v_isShared_2239_ = v_isSharedCheck_2248_;
goto v_resetjp_2237_;
}
else
{
lean_inc(v_tail_2236_);
lean_inc(v_value_2235_);
lean_inc(v_key_2234_);
lean_dec(v_x_2233_);
v___x_2238_ = lean_box(0);
v_isShared_2239_ = v_isSharedCheck_2248_;
goto v_resetjp_2237_;
}
v_resetjp_2237_:
{
uint8_t v___x_2240_; 
v___x_2240_ = l_Lean_ExprStructEq_beq(v_key_2234_, v_a_2231_);
if (v___x_2240_ == 0)
{
lean_object* v___x_2241_; lean_object* v___x_2243_; 
v___x_2241_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00__private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_Elab_WF_nonPropHaveToLet_spec__3_spec__3_spec__12_spec__19___redArg(v_a_2231_, v_b_2232_, v_tail_2236_);
if (v_isShared_2239_ == 0)
{
lean_ctor_set(v___x_2238_, 2, v___x_2241_);
v___x_2243_ = v___x_2238_;
goto v_reusejp_2242_;
}
else
{
lean_object* v_reuseFailAlloc_2244_; 
v_reuseFailAlloc_2244_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_2244_, 0, v_key_2234_);
lean_ctor_set(v_reuseFailAlloc_2244_, 1, v_value_2235_);
lean_ctor_set(v_reuseFailAlloc_2244_, 2, v___x_2241_);
v___x_2243_ = v_reuseFailAlloc_2244_;
goto v_reusejp_2242_;
}
v_reusejp_2242_:
{
return v___x_2243_;
}
}
else
{
lean_object* v___x_2246_; 
lean_dec(v_value_2235_);
lean_dec(v_key_2234_);
if (v_isShared_2239_ == 0)
{
lean_ctor_set(v___x_2238_, 1, v_b_2232_);
lean_ctor_set(v___x_2238_, 0, v_a_2231_);
v___x_2246_ = v___x_2238_;
goto v_reusejp_2245_;
}
else
{
lean_object* v_reuseFailAlloc_2247_; 
v_reuseFailAlloc_2247_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_2247_, 0, v_a_2231_);
lean_ctor_set(v_reuseFailAlloc_2247_, 1, v_b_2232_);
lean_ctor_set(v_reuseFailAlloc_2247_, 2, v_tail_2236_);
v___x_2246_ = v_reuseFailAlloc_2247_;
goto v_reusejp_2245_;
}
v_reusejp_2245_:
{
return v___x_2246_;
}
}
}
}
else
{
lean_dec(v_b_2232_);
lean_dec_ref(v_a_2231_);
return v_x_2233_;
}
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00__private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_Elab_WF_nonPropHaveToLet_spec__3_spec__3_spec__12_spec__17___redArg(lean_object* v_a_2249_, lean_object* v_x_2250_){
_start:
{
if (!lean_is_scalar(v_x_2250_))
{
lean_object* v_key_2252_; lean_object* v_tail_2253_; uint8_t v___x_2254_; 
v_key_2252_ = lean_ctor_get(v_x_2250_, 0);
v_tail_2253_ = lean_ctor_get(v_x_2250_, 2);
v___x_2254_ = l_Lean_ExprStructEq_beq(v_key_2252_, v_a_2249_);
if (v___x_2254_ == 0)
{
v_x_2250_ = v_tail_2253_;
goto _start;
}
else
{
return v___x_2254_;
}
}
else
{
uint8_t v___x_2251_; 
v___x_2251_ = 0;
return v___x_2251_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00__private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_Elab_WF_nonPropHaveToLet_spec__3_spec__3_spec__12_spec__17___redArg___boxed(lean_object* v_a_2256_, lean_object* v_x_2257_){
_start:
{
uint8_t v_res_2258_; lean_object* v_r_2259_; 
v_res_2258_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00__private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_Elab_WF_nonPropHaveToLet_spec__3_spec__3_spec__12_spec__17___redArg(v_a_2256_, v_x_2257_);
lean_dec(v_x_2257_);
lean_dec_ref(v_a_2256_);
v_r_2259_ = lean_box(v_res_2258_);
return v_r_2259_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00__private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_Elab_WF_nonPropHaveToLet_spec__3_spec__3_spec__12___redArg(lean_object* v_m_2260_, lean_object* v_a_2261_, lean_object* v_b_2262_){
_start:
{
lean_object* v_size_2263_; lean_object* v_buckets_2264_; lean_object* v___x_2266_; uint8_t v_isShared_2267_; uint8_t v_isSharedCheck_2307_; 
v_size_2263_ = lean_ctor_get(v_m_2260_, 0);
v_buckets_2264_ = lean_ctor_get(v_m_2260_, 1);
v_isSharedCheck_2307_ = !lean_is_exclusive(v_m_2260_);
if (v_isSharedCheck_2307_ == 0)
{
v___x_2266_ = v_m_2260_;
v_isShared_2267_ = v_isSharedCheck_2307_;
goto v_resetjp_2265_;
}
else
{
lean_inc(v_buckets_2264_);
lean_inc(v_size_2263_);
lean_dec(v_m_2260_);
v___x_2266_ = lean_box(0);
v_isShared_2267_ = v_isSharedCheck_2307_;
goto v_resetjp_2265_;
}
v_resetjp_2265_:
{
lean_object* v___x_2268_; uint64_t v___x_2269_; uint64_t v___x_2270_; uint64_t v___x_2271_; uint64_t v_fold_2272_; uint64_t v___x_2273_; uint64_t v___x_2274_; uint64_t v___x_2275_; size_t v___x_2276_; size_t v___x_2277_; size_t v___x_2278_; size_t v___x_2279_; size_t v___x_2280_; lean_object* v_bkt_2281_; uint8_t v___x_2282_; 
v___x_2268_ = lean_array_get_size(v_buckets_2264_);
v___x_2269_ = l_Lean_ExprStructEq_hash(v_a_2261_);
v___x_2270_ = 32ULL;
v___x_2271_ = lean_uint64_shift_right(v___x_2269_, v___x_2270_);
v_fold_2272_ = lean_uint64_xor(v___x_2269_, v___x_2271_);
v___x_2273_ = 16ULL;
v___x_2274_ = lean_uint64_shift_right(v_fold_2272_, v___x_2273_);
v___x_2275_ = lean_uint64_xor(v_fold_2272_, v___x_2274_);
v___x_2276_ = lean_uint64_to_usize(v___x_2275_);
v___x_2277_ = lean_usize_of_nat(v___x_2268_);
v___x_2278_ = ((size_t)1ULL);
v___x_2279_ = lean_usize_sub(v___x_2277_, v___x_2278_);
v___x_2280_ = lean_usize_land(v___x_2276_, v___x_2279_);
v_bkt_2281_ = lean_array_uget_borrowed(v_buckets_2264_, v___x_2280_);
v___x_2282_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00__private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_Elab_WF_nonPropHaveToLet_spec__3_spec__3_spec__12_spec__17___redArg(v_a_2261_, v_bkt_2281_);
if (v___x_2282_ == 0)
{
lean_object* v___x_2283_; lean_object* v_size_x27_2284_; lean_object* v___x_2285_; lean_object* v_buckets_x27_2286_; lean_object* v___x_2287_; lean_object* v___x_2288_; lean_object* v___x_2289_; lean_object* v___x_2290_; lean_object* v___x_2291_; uint8_t v___x_2292_; 
v___x_2283_ = lean_unsigned_to_nat(1u);
v_size_x27_2284_ = lean_nat_add(v_size_2263_, v___x_2283_);
lean_dec(v_size_2263_);
lean_inc(v_bkt_2281_);
v___x_2285_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_2285_, 0, v_a_2261_);
lean_ctor_set(v___x_2285_, 1, v_b_2262_);
lean_ctor_set(v___x_2285_, 2, v_bkt_2281_);
v_buckets_x27_2286_ = lean_array_uset(v_buckets_2264_, v___x_2280_, v___x_2285_);
v___x_2287_ = lean_unsigned_to_nat(4u);
v___x_2288_ = lean_nat_mul(v_size_x27_2284_, v___x_2287_);
v___x_2289_ = lean_unsigned_to_nat(3u);
v___x_2290_ = lean_nat_div(v___x_2288_, v___x_2289_);
lean_dec(v___x_2288_);
v___x_2291_ = lean_array_get_size(v_buckets_x27_2286_);
v___x_2292_ = lean_nat_dec_le(v___x_2290_, v___x_2291_);
lean_dec(v___x_2290_);
if (v___x_2292_ == 0)
{
lean_object* v_val_2293_; lean_object* v___x_2295_; 
v_val_2293_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00__private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_Elab_WF_nonPropHaveToLet_spec__3_spec__3_spec__12_spec__18___redArg(v_buckets_x27_2286_);
if (v_isShared_2267_ == 0)
{
lean_ctor_set(v___x_2266_, 1, v_val_2293_);
lean_ctor_set(v___x_2266_, 0, v_size_x27_2284_);
v___x_2295_ = v___x_2266_;
goto v_reusejp_2294_;
}
else
{
lean_object* v_reuseFailAlloc_2296_; 
v_reuseFailAlloc_2296_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2296_, 0, v_size_x27_2284_);
lean_ctor_set(v_reuseFailAlloc_2296_, 1, v_val_2293_);
v___x_2295_ = v_reuseFailAlloc_2296_;
goto v_reusejp_2294_;
}
v_reusejp_2294_:
{
return v___x_2295_;
}
}
else
{
lean_object* v___x_2298_; 
if (v_isShared_2267_ == 0)
{
lean_ctor_set(v___x_2266_, 1, v_buckets_x27_2286_);
lean_ctor_set(v___x_2266_, 0, v_size_x27_2284_);
v___x_2298_ = v___x_2266_;
goto v_reusejp_2297_;
}
else
{
lean_object* v_reuseFailAlloc_2299_; 
v_reuseFailAlloc_2299_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2299_, 0, v_size_x27_2284_);
lean_ctor_set(v_reuseFailAlloc_2299_, 1, v_buckets_x27_2286_);
v___x_2298_ = v_reuseFailAlloc_2299_;
goto v_reusejp_2297_;
}
v_reusejp_2297_:
{
return v___x_2298_;
}
}
}
else
{
lean_object* v___x_2300_; lean_object* v_buckets_x27_2301_; lean_object* v___x_2302_; lean_object* v___x_2303_; lean_object* v___x_2305_; 
lean_inc(v_bkt_2281_);
v___x_2300_ = lean_box(0);
v_buckets_x27_2301_ = lean_array_uset(v_buckets_2264_, v___x_2280_, v___x_2300_);
v___x_2302_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00__private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_Elab_WF_nonPropHaveToLet_spec__3_spec__3_spec__12_spec__19___redArg(v_a_2261_, v_b_2262_, v_bkt_2281_);
v___x_2303_ = lean_array_uset(v_buckets_x27_2301_, v___x_2280_, v___x_2302_);
if (v_isShared_2267_ == 0)
{
lean_ctor_set(v___x_2266_, 1, v___x_2303_);
v___x_2305_ = v___x_2266_;
goto v_reusejp_2304_;
}
else
{
lean_object* v_reuseFailAlloc_2306_; 
v_reuseFailAlloc_2306_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2306_, 0, v_size_2263_);
lean_ctor_set(v_reuseFailAlloc_2306_, 1, v___x_2303_);
v___x_2305_ = v_reuseFailAlloc_2306_;
goto v_reusejp_2304_;
}
v_reusejp_2304_:
{
return v___x_2305_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00__private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_Elab_WF_nonPropHaveToLet_spec__3_spec__3___lam__2(lean_object* v_a_2308_, lean_object* v_e_2309_, lean_object* v_a_2310_){
_start:
{
lean_object* v___x_2312_; lean_object* v___x_2313_; lean_object* v___x_2314_; lean_object* v___x_2315_; 
v___x_2312_ = lean_st_ref_take(v_a_2308_);
v___x_2313_ = lean_box(0);
v___x_2314_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00__private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_Elab_WF_nonPropHaveToLet_spec__3_spec__3_spec__12___redArg(v___x_2312_, v_e_2309_, v_a_2310_);
v___x_2315_ = lean_st_ref_put(v_a_2308_, v___x_2314_);
return v___x_2313_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00__private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_Elab_WF_nonPropHaveToLet_spec__3_spec__3___lam__2___boxed(lean_object* v_a_2316_, lean_object* v_e_2317_, lean_object* v_a_2318_, lean_object* v___y_2319_){
_start:
{
lean_object* v_res_2320_; 
v_res_2320_ = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00__private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_Elab_WF_nonPropHaveToLet_spec__3_spec__3___lam__2(v_a_2316_, v_e_2317_, v_a_2318_);
lean_dec(v_a_2316_);
return v_res_2320_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitForall___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00__private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_Elab_WF_nonPropHaveToLet_spec__3_spec__3_spec__8___lam__0___boxed(lean_object* v_fvars_2321_, lean_object* v_pre_2322_, lean_object* v_post_2323_, lean_object* v_usedLetOnly_2324_, lean_object* v_skipConstInApp_2325_, lean_object* v_skipInstances_2326_, lean_object* v_body_2327_, lean_object* v_x_2328_, lean_object* v___y_2329_, lean_object* v___y_2330_, lean_object* v___y_2331_, lean_object* v___y_2332_, lean_object* v___y_2333_, lean_object* v___y_2334_){
_start:
{
uint8_t v_usedLetOnly_boxed_2335_; uint8_t v_skipConstInApp_boxed_2336_; uint8_t v_skipInstances_boxed_2337_; lean_object* v_res_2338_; 
v_usedLetOnly_boxed_2335_ = lean_unbox(v_usedLetOnly_2324_);
v_skipConstInApp_boxed_2336_ = lean_unbox(v_skipConstInApp_2325_);
v_skipInstances_boxed_2337_ = lean_unbox(v_skipInstances_2326_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitForall___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00__private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_Elab_WF_nonPropHaveToLet_spec__3_spec__3_spec__8___lam__0(v_fvars_2321_, v_pre_2322_, v_post_2323_, v_usedLetOnly_boxed_2335_, v_skipConstInApp_boxed_2336_, v_skipInstances_boxed_2337_, v_body_2327_, v_x_2328_, v___y_2329_, v___y_2330_, v___y_2331_, v___y_2332_, v___y_2333_);
v_res_2338_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2338_, 0, _res.v0);
}
lean_dec(v___y_2333_);
lean_dec_ref(v___y_2332_);
lean_dec(v___y_2331_);
lean_dec_ref(v___y_2330_);
lean_dec(v___y_2329_);
return v_res_2338_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00__private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_Elab_WF_nonPropHaveToLet_spec__3_spec__3_spec__5(lean_object* v_pre_2340_, lean_object* v_post_2341_, uint8_t v_usedLetOnly_2342_, uint8_t v_skipConstInApp_2343_, uint8_t v_skipInstances_2344_, size_t v_sz_2345_, size_t v_i_2346_, lean_object* v_bs_2347_, lean_object* v___y_2348_, lean_object* v___y_2349_, lean_object* v___y_2350_, lean_object* v___y_2351_, lean_object* v___y_2352_){
_start:
{
uint8_t v___x_2354_; 
v___x_2354_ = lean_usize_dec_lt(v_i_2346_, v_sz_2345_);
if (v___x_2354_ == 0)
{
uint8_t v_tag_2355_; 
lean_dec_ref(v_post_2341_);
lean_dec_ref(v_pre_2340_);
v_tag_2355_ = 0;
struct lean_results_1 _res = {v_bs_2347_, v_tag_2355_};
return _res;
}
else
{
lean_object* v_v_2356_; lean_object* v___x_2357_; lean_object* v_bs_x27_2358_; lean_object* v___y_2359_; uint8_t v___y_2360_; 
v_v_2356_ = lean_array_uget(v_bs_2347_, v_i_2346_);
v___x_2357_ = lean_unsigned_to_nat(0u);
v_bs_x27_2358_ = lean_array_uset(v_bs_2347_, v_i_2346_, v___x_2357_);
lean_inc_ref(v_post_2341_);
lean_inc_ref(v_pre_2340_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00__private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_Elab_WF_nonPropHaveToLet_spec__3_spec__3(v_pre_2340_, v_post_2341_, v_usedLetOnly_2342_, v_skipConstInApp_2343_, v_skipInstances_2344_, v_v_2356_, v___y_2348_, v___y_2349_, v___y_2350_, v___y_2351_, v___y_2352_);
v___y_2359_ = _res.v0;
v___y_2360_ = _res.v1;
}
if (v___y_2360_ == 0)
{
size_t v___x_2361_; size_t v___x_2362_; lean_object* v___x_2363_; 
v___x_2361_ = ((size_t)1ULL);
v___x_2362_ = lean_usize_add(v_i_2346_, v___x_2361_);
v___x_2363_ = lean_array_uset(v_bs_x27_2358_, v_i_2346_, v___y_2359_);
v_i_2346_ = v___x_2362_;
v_bs_2347_ = v___x_2363_;
goto _start;
}
else
{
uint8_t v_tag_2366_; 
lean_dec_ref(v_bs_x27_2358_);
lean_dec_ref(v_post_2341_);
lean_dec_ref(v_pre_2340_);
v_tag_2366_ = 1;
struct lean_results_1 _res = {v___y_2359_, v_tag_2366_};
return _res;
}
}
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitPost___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00__private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_Elab_WF_nonPropHaveToLet_spec__3_spec__3_spec__6(lean_object* v_pre_2367_, lean_object* v_post_2368_, uint8_t v_usedLetOnly_2369_, uint8_t v_skipConstInApp_2370_, uint8_t v_skipInstances_2371_, lean_object* v_e_2372_, lean_object* v_a_2373_, lean_object* v___y_2374_, lean_object* v___y_2375_, lean_object* v___y_2376_, lean_object* v___y_2377_){
_start:
{
lean_object* v___x_2379_; 
lean_inc_ref(v_post_2368_);
lean_inc(v___y_2377_);
lean_inc_ref(v___y_2376_);
lean_inc(v___y_2375_);
lean_inc_ref(v___y_2374_);
lean_inc_ref(v_e_2372_);
v___x_2379_ = lean_apply_6(v_post_2368_, v_e_2372_, v___y_2374_, v___y_2375_, v___y_2376_, v___y_2377_, lean_box(0));
if (lean_ptr_tag(v___x_2379_) == 0)
{
lean_object* v_a_2380_; 
v_a_2380_ = lean_ctor_get(v___x_2379_, 0);
lean_inc(v_a_2380_);
lean_dec_ref_known(v___x_2379_, 1);
switch(lean_obj_tag(v_a_2380_))
{
case 0:
{
lean_object* v_e_2381_; uint8_t v_tag_2382_; 
lean_dec_ref(v_e_2372_);
lean_dec_ref(v_post_2368_);
lean_dec_ref(v_pre_2367_);
v_e_2381_ = lean_ctor_get(v_a_2380_, 0);
lean_inc_ref(v_e_2381_);
lean_dec_ref_known(v_a_2380_, 1);
v_tag_2382_ = 0;
struct lean_results_1 _res = {v_e_2381_, v_tag_2382_};
return _res;
}
case 1:
{
lean_object* v_e_2383_; 
lean_dec_ref(v_e_2372_);
v_e_2383_ = lean_ctor_get(v_a_2380_, 0);
lean_inc_ref(v_e_2383_);
lean_dec_ref_known(v_a_2380_, 1);
return l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00__private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_Elab_WF_nonPropHaveToLet_spec__3_spec__3(v_pre_2367_, v_post_2368_, v_usedLetOnly_2369_, v_skipConstInApp_2370_, v_skipInstances_2371_, v_e_2383_, v_a_2373_, v___y_2374_, v___y_2375_, v___y_2376_, v___y_2377_);
}
case 2:
{
lean_object* v_e_x3f_2386_; 
lean_dec_ref(v_post_2368_);
lean_dec_ref(v_pre_2367_);
v_e_x3f_2386_ = lean_ctor_get(v_a_2380_, 0);
lean_inc(v_e_x3f_2386_);
lean_dec_ref_known(v_a_2380_, 1);
if (!lean_is_scalar(v_e_x3f_2386_))
{
lean_object* v_val_2388_; uint8_t v_tag_2389_; 
lean_dec_ref(v_e_2372_);
v_val_2388_ = lean_ctor_get(v_e_x3f_2386_, 0);
lean_inc(v_val_2388_);
lean_dec_ref_known(v_e_x3f_2386_, 1);
v_tag_2389_ = 0;
struct lean_results_1 _res = {v_val_2388_, v_tag_2389_};
return _res;
}
else
{
uint8_t v_tag_2387_; 
v_tag_2387_ = 0;
struct lean_results_1 _res = {v_e_2372_, v_tag_2387_};
return _res;
}
}
default: LEAN_UNREACHABLE();
}
}
else
{
lean_object* v_a_2390_; uint8_t v_tag_2391_; 
lean_dec_ref(v_e_2372_);
lean_dec_ref(v_post_2368_);
lean_dec_ref(v_pre_2367_);
v_a_2390_ = lean_ctor_get(v___x_2379_, 0);
lean_inc(v_a_2390_);
lean_dec_ref_known(v___x_2379_, 1);
v_tag_2391_ = 1;
struct lean_results_1 _res = {v_a_2390_, v_tag_2391_};
return _res;
}
}
}
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00__private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_Elab_WF_nonPropHaveToLet_spec__3_spec__3_spec__7___redArg___lam__0(lean_object* v_pre_2392_, lean_object* v_post_2393_, uint8_t v_usedLetOnly_2394_, uint8_t v_skipConstInApp_2395_, uint8_t v_skipInstances_2396_, lean_object* v___x_2397_, lean_object* v___y_2398_, lean_object* v_b_2399_, lean_object* v_a_2400_, lean_object* v___y_2401_, lean_object* v___y_2402_, lean_object* v___y_2403_, lean_object* v___y_2404_){
_start:
{
lean_object* v___y_2406_; uint8_t v___y_2407_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00__private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_Elab_WF_nonPropHaveToLet_spec__3_spec__3(v_pre_2392_, v_post_2393_, v_usedLetOnly_2394_, v_skipConstInApp_2395_, v_skipInstances_2396_, v___x_2397_, v___y_2398_, v___y_2401_, v___y_2402_, v___y_2403_, v___y_2404_);
v___y_2406_ = _res.v0;
v___y_2407_ = _res.v1;
}
if (v___y_2407_ == 0)
{
lean_object* v___x_2408_; lean_object* v___x_2409_; uint8_t v_tag_2410_; 
v___x_2408_ = lean_array_fset(v_b_2399_, v_a_2400_, v___y_2406_);
v___x_2409_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2409_, 0, v___x_2408_);
v_tag_2410_ = 0;
struct lean_results_1 _res = {v___x_2409_, v_tag_2410_};
return _res;
}
else
{
uint8_t v_tag_2411_; 
lean_dec_ref(v_b_2399_);
v_tag_2411_ = 1;
struct lean_results_1 _res = {v___y_2406_, v_tag_2411_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00__private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_Elab_WF_nonPropHaveToLet_spec__3_spec__3_spec__7___redArg___lam__0___boxed(lean_object* v_pre_2412_, lean_object* v_post_2413_, lean_object* v_usedLetOnly_2414_, lean_object* v_skipConstInApp_2415_, lean_object* v_skipInstances_2416_, lean_object* v___x_2417_, lean_object* v___y_2418_, lean_object* v_b_2419_, lean_object* v_a_2420_, lean_object* v___y_2421_, lean_object* v___y_2422_, lean_object* v___y_2423_, lean_object* v___y_2424_, lean_object* v___y_2425_){
_start:
{
uint8_t v_usedLetOnly_boxed_2426_; uint8_t v_skipConstInApp_boxed_2427_; uint8_t v_skipInstances_boxed_2428_; lean_object* v_res_2429_; 
v_usedLetOnly_boxed_2426_ = lean_unbox(v_usedLetOnly_2414_);
v_skipConstInApp_boxed_2427_ = lean_unbox(v_skipConstInApp_2415_);
v_skipInstances_boxed_2428_ = lean_unbox(v_skipInstances_2416_);
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00__private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_Elab_WF_nonPropHaveToLet_spec__3_spec__3_spec__7___redArg___lam__0(v_pre_2412_, v_post_2413_, v_usedLetOnly_boxed_2426_, v_skipConstInApp_boxed_2427_, v_skipInstances_boxed_2428_, v___x_2417_, v___y_2418_, v_b_2419_, v_a_2420_, v___y_2421_, v___y_2422_, v___y_2423_, v___y_2424_);
v_res_2429_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2429_, 0, _res.v0);
}
lean_dec(v___y_2424_);
lean_dec_ref(v___y_2423_);
lean_dec(v___y_2422_);
lean_dec_ref(v___y_2421_);
lean_dec(v_a_2420_);
lean_dec(v___y_2418_);
return v_res_2429_;
}
}
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00__private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_Elab_WF_nonPropHaveToLet_spec__3_spec__3_spec__7___redArg(lean_object* v_upperBound_2430_, lean_object* v___x_2431_, lean_object* v_pre_2432_, lean_object* v_post_2433_, uint8_t v_usedLetOnly_2434_, uint8_t v_skipConstInApp_2435_, uint8_t v_skipInstances_2436_, lean_object* v_a_2437_, lean_object* v_b_2438_, lean_object* v___y_2439_, lean_object* v___y_2440_, lean_object* v___y_2441_, lean_object* v___y_2442_, lean_object* v___y_2443_){
_start:
{
lean_object* v___y_2446_; uint8_t v___x_2458_; 
v___x_2458_ = lean_nat_dec_lt(v_a_2437_, v_upperBound_2430_);
if (v___x_2458_ == 0)
{
uint8_t v_tag_2459_; 
lean_dec(v_a_2437_);
lean_dec_ref(v_post_2433_);
lean_dec_ref(v_pre_2432_);
v_tag_2459_ = 0;
struct lean_results_1 _res = {v_b_2438_, v_tag_2459_};
return _res;
}
else
{
lean_object* v___x_2460_; lean_object* v___x_2461_; uint8_t v___x_2462_; 
v___x_2460_ = lean_array_fget_borrowed(v_b_2438_, v_a_2437_);
v___x_2461_ = lean_array_get_size(v___x_2431_);
v___x_2462_ = lean_nat_dec_lt(v_a_2437_, v___x_2461_);
if (v___x_2462_ == 0)
{
lean_object* v___x_2463_; lean_object* v___x_2464_; lean_object* v___x_2465_; lean_object* v___f_2466_; 
lean_inc(v___x_2460_);
v___x_2463_ = lean_box(v_usedLetOnly_2434_);
v___x_2464_ = lean_box(v_skipConstInApp_2435_);
v___x_2465_ = lean_box(v_skipInstances_2436_);
lean_inc(v_a_2437_);
lean_inc(v___y_2439_);
lean_inc_ref(v_post_2433_);
lean_inc_ref(v_pre_2432_);
v___f_2466_ = lean_alloc_closure((void*)(l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00__private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_Elab_WF_nonPropHaveToLet_spec__3_spec__3_spec__7___redArg___lam__0___boxed), 14, 9);
lean_closure_set(v___f_2466_, 0, v_pre_2432_);
lean_closure_set(v___f_2466_, 1, v_post_2433_);
lean_closure_set(v___f_2466_, 2, v___x_2463_);
lean_closure_set(v___f_2466_, 3, v___x_2464_);
lean_closure_set(v___f_2466_, 4, v___x_2465_);
lean_closure_set(v___f_2466_, 5, v___x_2460_);
lean_closure_set(v___f_2466_, 6, v___y_2439_);
lean_closure_set(v___f_2466_, 7, v_b_2438_);
lean_closure_set(v___f_2466_, 8, v_a_2437_);
v___y_2446_ = v___f_2466_;
goto v___jp_2445_;
}
else
{
lean_object* v___x_2467_; uint8_t v_isInstance_2468_; 
v___x_2467_ = lean_array_fget_borrowed(v___x_2431_, v_a_2437_);
v_isInstance_2468_ = lean_ctor_get_uint8(v___x_2467_, sizeof(void*)*1 + 4);
if (v_isInstance_2468_ == 0)
{
lean_object* v___x_2469_; lean_object* v___x_2470_; lean_object* v___x_2471_; lean_object* v___f_2472_; 
lean_inc(v___x_2460_);
v___x_2469_ = lean_box(v_usedLetOnly_2434_);
v___x_2470_ = lean_box(v_skipConstInApp_2435_);
v___x_2471_ = lean_box(v_skipInstances_2436_);
lean_inc(v_a_2437_);
lean_inc(v___y_2439_);
lean_inc_ref(v_post_2433_);
lean_inc_ref(v_pre_2432_);
v___f_2472_ = lean_alloc_closure((void*)(l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00__private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_Elab_WF_nonPropHaveToLet_spec__3_spec__3_spec__7___redArg___lam__0___boxed), 14, 9);
lean_closure_set(v___f_2472_, 0, v_pre_2432_);
lean_closure_set(v___f_2472_, 1, v_post_2433_);
lean_closure_set(v___f_2472_, 2, v___x_2469_);
lean_closure_set(v___f_2472_, 3, v___x_2470_);
lean_closure_set(v___f_2472_, 4, v___x_2471_);
lean_closure_set(v___f_2472_, 5, v___x_2460_);
lean_closure_set(v___f_2472_, 6, v___y_2439_);
lean_closure_set(v___f_2472_, 7, v_b_2438_);
lean_closure_set(v___f_2472_, 8, v_a_2437_);
v___y_2446_ = v___f_2472_;
goto v___jp_2445_;
}
else
{
lean_object* v___x_2473_; lean_object* v___f_2474_; 
v___x_2473_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2473_, 0, v_b_2438_);
v___f_2474_ = lean_alloc_closure((void*)(l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00__private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_Elab_WF_nonPropHaveToLet_spec__3_spec__3_spec__7___redArg___lam__2___boxed), 6, 1);
lean_closure_set(v___f_2474_, 0, v___x_2473_);
v___y_2446_ = v___f_2474_;
goto v___jp_2445_;
}
}
}
v___jp_2445_:
{
lean_object* v___x_2447_; 
lean_inc(v___y_2443_);
lean_inc_ref(v___y_2442_);
lean_inc(v___y_2441_);
lean_inc_ref(v___y_2440_);
v___x_2447_ = lean_apply_5(v___y_2446_, v___y_2440_, v___y_2441_, v___y_2442_, v___y_2443_, lean_box(0));
if (lean_ptr_tag(v___x_2447_) == 0)
{
lean_object* v_a_2448_; 
v_a_2448_ = lean_ctor_get(v___x_2447_, 0);
lean_inc(v_a_2448_);
lean_dec_ref_known(v___x_2447_, 1);
if (lean_obj_tag(v_a_2448_) == 0)
{
lean_object* v_a_2449_; uint8_t v_tag_2450_; 
lean_dec(v_a_2437_);
lean_dec_ref(v_post_2433_);
lean_dec_ref(v_pre_2432_);
v_a_2449_ = lean_ctor_get(v_a_2448_, 0);
lean_inc(v_a_2449_);
lean_dec_ref_known(v_a_2448_, 1);
v_tag_2450_ = 0;
struct lean_results_1 _res = {v_a_2449_, v_tag_2450_};
return _res;
}
else
{
lean_object* v_a_2451_; lean_object* v___x_2452_; lean_object* v___x_2453_; 
v_a_2451_ = lean_ctor_get(v_a_2448_, 0);
lean_inc(v_a_2451_);
lean_dec_ref_known(v_a_2448_, 1);
v___x_2452_ = lean_unsigned_to_nat(1u);
v___x_2453_ = lean_nat_add(v_a_2437_, v___x_2452_);
lean_dec(v_a_2437_);
v_a_2437_ = v___x_2453_;
v_b_2438_ = v_a_2451_;
goto _start;
}
}
else
{
lean_object* v_a_2456_; uint8_t v_tag_2457_; 
lean_dec(v_a_2437_);
lean_dec_ref(v_post_2433_);
lean_dec_ref(v_pre_2432_);
v_a_2456_ = lean_ctor_get(v___x_2447_, 0);
lean_inc(v_a_2456_);
lean_dec_ref_known(v___x_2447_, 1);
v_tag_2457_ = 1;
struct lean_results_1 _res = {v_a_2456_, v_tag_2457_};
return _res;
}
}
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLambda___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00__private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_Elab_WF_nonPropHaveToLet_spec__3_spec__3_spec__9___lam__0(lean_object* v_fvars_2477_, lean_object* v_pre_2478_, lean_object* v_post_2479_, uint8_t v_usedLetOnly_2480_, uint8_t v_skipConstInApp_2481_, uint8_t v_skipInstances_2482_, lean_object* v_body_2483_, lean_object* v_x_2484_, lean_object* v___y_2485_, lean_object* v___y_2486_, lean_object* v___y_2487_, lean_object* v___y_2488_, lean_object* v___y_2489_){
_start:
{
lean_object* v___x_2491_; 
v___x_2491_ = lean_array_push(v_fvars_2477_, v_x_2484_);
return l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLambda___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00__private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_Elab_WF_nonPropHaveToLet_spec__3_spec__3_spec__9(v_pre_2478_, v_post_2479_, v_usedLetOnly_2480_, v_skipConstInApp_2481_, v_skipInstances_2482_, v___x_2491_, v_body_2483_, v___y_2485_, v___y_2486_, v___y_2487_, v___y_2488_, v___y_2489_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLambda___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00__private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_Elab_WF_nonPropHaveToLet_spec__3_spec__3_spec__9___lam__0___boxed(lean_object* v_fvars_2494_, lean_object* v_pre_2495_, lean_object* v_post_2496_, lean_object* v_usedLetOnly_2497_, lean_object* v_skipConstInApp_2498_, lean_object* v_skipInstances_2499_, lean_object* v_body_2500_, lean_object* v_x_2501_, lean_object* v___y_2502_, lean_object* v___y_2503_, lean_object* v___y_2504_, lean_object* v___y_2505_, lean_object* v___y_2506_, lean_object* v___y_2507_){
_start:
{
uint8_t v_usedLetOnly_boxed_2508_; uint8_t v_skipConstInApp_boxed_2509_; uint8_t v_skipInstances_boxed_2510_; lean_object* v_res_2511_; 
v_usedLetOnly_boxed_2508_ = lean_unbox(v_usedLetOnly_2497_);
v_skipConstInApp_boxed_2509_ = lean_unbox(v_skipConstInApp_2498_);
v_skipInstances_boxed_2510_ = lean_unbox(v_skipInstances_2499_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLambda___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00__private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_Elab_WF_nonPropHaveToLet_spec__3_spec__3_spec__9___lam__0(v_fvars_2494_, v_pre_2495_, v_post_2496_, v_usedLetOnly_boxed_2508_, v_skipConstInApp_boxed_2509_, v_skipInstances_boxed_2510_, v_body_2500_, v_x_2501_, v___y_2502_, v___y_2503_, v___y_2504_, v___y_2505_, v___y_2506_);
v_res_2511_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2511_, 0, _res.v0);
}
lean_dec(v___y_2506_);
lean_dec_ref(v___y_2505_);
lean_dec(v___y_2504_);
lean_dec_ref(v___y_2503_);
lean_dec(v___y_2502_);
return v_res_2511_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLambda___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00__private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_Elab_WF_nonPropHaveToLet_spec__3_spec__3_spec__9(lean_object* v_pre_2512_, lean_object* v_post_2513_, uint8_t v_usedLetOnly_2514_, uint8_t v_skipConstInApp_2515_, uint8_t v_skipInstances_2516_, lean_object* v_fvars_2517_, lean_object* v_e_2518_, lean_object* v_a_2519_, lean_object* v___y_2520_, lean_object* v___y_2521_, lean_object* v___y_2522_, lean_object* v___y_2523_){
_start:
{
if (lean_ptr_tag(v_e_2518_) == 6)
{
lean_object* v_binderName_2525_; lean_object* v_binderType_2526_; lean_object* v_body_2527_; uint8_t v_binderInfo_2528_; lean_object* v___x_2529_; lean_object* v___x_2530_; lean_object* v___x_2531_; lean_object* v___f_2532_; lean_object* v___x_2533_; lean_object* v___y_2534_; uint8_t v___y_2535_; 
v_binderName_2525_ = lean_ctor_get(v_e_2518_, 0);
lean_inc(v_binderName_2525_);
v_binderType_2526_ = lean_ctor_get(v_e_2518_, 1);
lean_inc_ref(v_binderType_2526_);
v_body_2527_ = lean_ctor_get(v_e_2518_, 2);
lean_inc_ref(v_body_2527_);
v_binderInfo_2528_ = lean_ctor_get_uint8(v_e_2518_, sizeof(void*)*3 + 8);
lean_dec_ref_known(v_e_2518_, 3);
v___x_2529_ = lean_box(v_usedLetOnly_2514_);
v___x_2530_ = lean_box(v_skipConstInApp_2515_);
v___x_2531_ = lean_box(v_skipInstances_2516_);
lean_inc_ref(v_post_2513_);
lean_inc_ref(v_pre_2512_);
lean_inc_ref(v_fvars_2517_);
v___f_2532_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLambda___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00__private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_Elab_WF_nonPropHaveToLet_spec__3_spec__3_spec__9___lam__0___boxed), 14, 7);
lean_closure_set(v___f_2532_, 0, v_fvars_2517_);
lean_closure_set(v___f_2532_, 1, v_pre_2512_);
lean_closure_set(v___f_2532_, 2, v_post_2513_);
lean_closure_set(v___f_2532_, 3, v___x_2529_);
lean_closure_set(v___f_2532_, 4, v___x_2530_);
lean_closure_set(v___f_2532_, 5, v___x_2531_);
lean_closure_set(v___f_2532_, 6, v_body_2527_);
v___x_2533_ = lean_expr_instantiate_rev(v_binderType_2526_, v_fvars_2517_);
lean_dec_ref(v_fvars_2517_);
lean_dec_ref(v_binderType_2526_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00__private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_Elab_WF_nonPropHaveToLet_spec__3_spec__3(v_pre_2512_, v_post_2513_, v_usedLetOnly_2514_, v_skipConstInApp_2515_, v_skipInstances_2516_, v___x_2533_, v_a_2519_, v___y_2520_, v___y_2521_, v___y_2522_, v___y_2523_);
v___y_2534_ = _res.v0;
v___y_2535_ = _res.v1;
}
if (v___y_2535_ == 0)
{
uint8_t v___x_2536_; 
v___x_2536_ = 0;
return l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitForall___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00__private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_Elab_WF_nonPropHaveToLet_spec__3_spec__3_spec__8_spec__10___redArg(v_binderName_2525_, v_binderInfo_2528_, v___y_2534_, v___f_2532_, v___x_2536_, v_a_2519_, v___y_2520_, v___y_2521_, v___y_2522_, v___y_2523_);
}
else
{
lean_dec_ref(v___f_2532_);
lean_dec(v_binderName_2525_);
struct lean_results_1 _res = {v___y_2534_, v___y_2535_};
return _res;
}
}
else
{
lean_object* v___x_2539_; lean_object* v___y_2540_; uint8_t v___y_2541_; 
v___x_2539_ = lean_expr_instantiate_rev(v_e_2518_, v_fvars_2517_);
lean_dec_ref(v_e_2518_);
lean_inc_ref(v_post_2513_);
lean_inc_ref(v_pre_2512_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00__private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_Elab_WF_nonPropHaveToLet_spec__3_spec__3(v_pre_2512_, v_post_2513_, v_usedLetOnly_2514_, v_skipConstInApp_2515_, v_skipInstances_2516_, v___x_2539_, v_a_2519_, v___y_2520_, v___y_2521_, v___y_2522_, v___y_2523_);
v___y_2540_ = _res.v0;
v___y_2541_ = _res.v1;
}
if (v___y_2541_ == 0)
{
uint8_t v___x_2542_; uint8_t v___x_2543_; uint8_t v___x_2544_; lean_object* v___y_2545_; uint8_t v___y_2546_; 
v___x_2542_ = 0;
v___x_2543_ = 1;
v___x_2544_ = 1;
{
struct lean_results_1 _res = l_Lean_Meta_mkLambdaFVars(v_fvars_2517_, v___y_2540_, v___x_2542_, v_usedLetOnly_2514_, v___x_2542_, v___x_2543_, v___x_2544_, v___y_2520_, v___y_2521_, v___y_2522_, v___y_2523_);
v___y_2545_ = _res.v0;
v___y_2546_ = _res.v1;
}
lean_dec_ref(v_fvars_2517_);
if (v___y_2546_ == 0)
{
return l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitPost___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00__private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_Elab_WF_nonPropHaveToLet_spec__3_spec__3_spec__6(v_pre_2512_, v_post_2513_, v_usedLetOnly_2514_, v_skipConstInApp_2515_, v_skipInstances_2516_, v___y_2545_, v_a_2519_, v___y_2520_, v___y_2521_, v___y_2522_, v___y_2523_);
}
else
{
lean_dec_ref(v_post_2513_);
lean_dec_ref(v_pre_2512_);
struct lean_results_1 _res = {v___y_2545_, v___y_2546_};
return _res;
}
}
else
{
lean_dec_ref(v_fvars_2517_);
lean_dec_ref(v_post_2513_);
lean_dec_ref(v_pre_2512_);
struct lean_results_1 _res = {v___y_2540_, v___y_2541_};
return _res;
}
}
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLet___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00__private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_Elab_WF_nonPropHaveToLet_spec__3_spec__3_spec__10___lam__0(lean_object* v_fvars_2549_, lean_object* v_pre_2550_, lean_object* v_post_2551_, uint8_t v_usedLetOnly_2552_, uint8_t v_skipConstInApp_2553_, uint8_t v_skipInstances_2554_, lean_object* v_body_2555_, lean_object* v_x_2556_, lean_object* v___y_2557_, lean_object* v___y_2558_, lean_object* v___y_2559_, lean_object* v___y_2560_, lean_object* v___y_2561_){
_start:
{
lean_object* v___x_2563_; 
v___x_2563_ = lean_array_push(v_fvars_2549_, v_x_2556_);
return l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLet___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00__private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_Elab_WF_nonPropHaveToLet_spec__3_spec__3_spec__10(v_pre_2550_, v_post_2551_, v_usedLetOnly_2552_, v_skipConstInApp_2553_, v_skipInstances_2554_, v___x_2563_, v_body_2555_, v___y_2557_, v___y_2558_, v___y_2559_, v___y_2560_, v___y_2561_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLet___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00__private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_Elab_WF_nonPropHaveToLet_spec__3_spec__3_spec__10___lam__0___boxed(lean_object* v_fvars_2566_, lean_object* v_pre_2567_, lean_object* v_post_2568_, lean_object* v_usedLetOnly_2569_, lean_object* v_skipConstInApp_2570_, lean_object* v_skipInstances_2571_, lean_object* v_body_2572_, lean_object* v_x_2573_, lean_object* v___y_2574_, lean_object* v___y_2575_, lean_object* v___y_2576_, lean_object* v___y_2577_, lean_object* v___y_2578_, lean_object* v___y_2579_){
_start:
{
uint8_t v_usedLetOnly_boxed_2580_; uint8_t v_skipConstInApp_boxed_2581_; uint8_t v_skipInstances_boxed_2582_; lean_object* v_res_2583_; 
v_usedLetOnly_boxed_2580_ = lean_unbox(v_usedLetOnly_2569_);
v_skipConstInApp_boxed_2581_ = lean_unbox(v_skipConstInApp_2570_);
v_skipInstances_boxed_2582_ = lean_unbox(v_skipInstances_2571_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLet___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00__private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_Elab_WF_nonPropHaveToLet_spec__3_spec__3_spec__10___lam__0(v_fvars_2566_, v_pre_2567_, v_post_2568_, v_usedLetOnly_boxed_2580_, v_skipConstInApp_boxed_2581_, v_skipInstances_boxed_2582_, v_body_2572_, v_x_2573_, v___y_2574_, v___y_2575_, v___y_2576_, v___y_2577_, v___y_2578_);
v_res_2583_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2583_, 0, _res.v0);
}
lean_dec(v___y_2578_);
lean_dec_ref(v___y_2577_);
lean_dec(v___y_2576_);
lean_dec_ref(v___y_2575_);
lean_dec(v___y_2574_);
return v_res_2583_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLet___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00__private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_Elab_WF_nonPropHaveToLet_spec__3_spec__3_spec__10(lean_object* v_pre_2584_, lean_object* v_post_2585_, uint8_t v_usedLetOnly_2586_, uint8_t v_skipConstInApp_2587_, uint8_t v_skipInstances_2588_, lean_object* v_fvars_2589_, lean_object* v_e_2590_, lean_object* v_a_2591_, lean_object* v___y_2592_, lean_object* v___y_2593_, lean_object* v___y_2594_, lean_object* v___y_2595_){
_start:
{
if (lean_ptr_tag(v_e_2590_) == 8)
{
lean_object* v_declName_2597_; lean_object* v_type_2598_; lean_object* v_value_2599_; lean_object* v_body_2600_; uint8_t v_nondep_2601_; lean_object* v___x_2602_; lean_object* v___x_2603_; lean_object* v___x_2604_; lean_object* v___f_2605_; lean_object* v___x_2606_; lean_object* v___y_2607_; uint8_t v___y_2608_; 
v_declName_2597_ = lean_ctor_get(v_e_2590_, 0);
lean_inc(v_declName_2597_);
v_type_2598_ = lean_ctor_get(v_e_2590_, 1);
lean_inc_ref(v_type_2598_);
v_value_2599_ = lean_ctor_get(v_e_2590_, 2);
lean_inc_ref(v_value_2599_);
v_body_2600_ = lean_ctor_get(v_e_2590_, 3);
lean_inc_ref(v_body_2600_);
v_nondep_2601_ = lean_ctor_get_uint8(v_e_2590_, sizeof(void*)*4 + 8);
lean_dec_ref_known(v_e_2590_, 4);
v___x_2602_ = lean_box(v_usedLetOnly_2586_);
v___x_2603_ = lean_box(v_skipConstInApp_2587_);
v___x_2604_ = lean_box(v_skipInstances_2588_);
lean_inc_ref_n(v_post_2585_, 2);
lean_inc_ref_n(v_pre_2584_, 2);
lean_inc_ref(v_fvars_2589_);
v___f_2605_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLet___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00__private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_Elab_WF_nonPropHaveToLet_spec__3_spec__3_spec__10___lam__0___boxed), 14, 7);
lean_closure_set(v___f_2605_, 0, v_fvars_2589_);
lean_closure_set(v___f_2605_, 1, v_pre_2584_);
lean_closure_set(v___f_2605_, 2, v_post_2585_);
lean_closure_set(v___f_2605_, 3, v___x_2602_);
lean_closure_set(v___f_2605_, 4, v___x_2603_);
lean_closure_set(v___f_2605_, 5, v___x_2604_);
lean_closure_set(v___f_2605_, 6, v_body_2600_);
v___x_2606_ = lean_expr_instantiate_rev(v_type_2598_, v_fvars_2589_);
lean_dec_ref(v_type_2598_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00__private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_Elab_WF_nonPropHaveToLet_spec__3_spec__3(v_pre_2584_, v_post_2585_, v_usedLetOnly_2586_, v_skipConstInApp_2587_, v_skipInstances_2588_, v___x_2606_, v_a_2591_, v___y_2592_, v___y_2593_, v___y_2594_, v___y_2595_);
v___y_2607_ = _res.v0;
v___y_2608_ = _res.v1;
}
if (v___y_2608_ == 0)
{
lean_object* v___x_2609_; lean_object* v___y_2610_; uint8_t v___y_2611_; 
v___x_2609_ = lean_expr_instantiate_rev(v_value_2599_, v_fvars_2589_);
lean_dec_ref(v_fvars_2589_);
lean_dec_ref(v_value_2599_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00__private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_Elab_WF_nonPropHaveToLet_spec__3_spec__3(v_pre_2584_, v_post_2585_, v_usedLetOnly_2586_, v_skipConstInApp_2587_, v_skipInstances_2588_, v___x_2609_, v_a_2591_, v___y_2592_, v___y_2593_, v___y_2594_, v___y_2595_);
v___y_2610_ = _res.v0;
v___y_2611_ = _res.v1;
}
if (v___y_2611_ == 0)
{
uint8_t v___x_2612_; 
v___x_2612_ = 0;
return l_Lean_Meta_withLetDecl___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLet___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00__private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_Elab_WF_nonPropHaveToLet_spec__3_spec__3_spec__10_spec__13___redArg(v_declName_2597_, v___y_2607_, v___y_2610_, v___f_2605_, v_nondep_2601_, v___x_2612_, v_a_2591_, v___y_2592_, v___y_2593_, v___y_2594_, v___y_2595_);
}
else
{
lean_dec(v___y_2607_);
lean_dec_ref(v___f_2605_);
lean_dec(v_declName_2597_);
struct lean_results_1 _res = {v___y_2610_, v___y_2611_};
return _res;
}
}
else
{
lean_dec_ref(v___f_2605_);
lean_dec_ref(v_value_2599_);
lean_dec(v_declName_2597_);
lean_dec_ref(v_fvars_2589_);
lean_dec_ref(v_post_2585_);
lean_dec_ref(v_pre_2584_);
struct lean_results_1 _res = {v___y_2607_, v___y_2608_};
return _res;
}
}
else
{
lean_object* v___x_2615_; lean_object* v___y_2616_; uint8_t v___y_2617_; 
v___x_2615_ = lean_expr_instantiate_rev(v_e_2590_, v_fvars_2589_);
lean_dec_ref(v_e_2590_);
lean_inc_ref(v_post_2585_);
lean_inc_ref(v_pre_2584_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00__private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_Elab_WF_nonPropHaveToLet_spec__3_spec__3(v_pre_2584_, v_post_2585_, v_usedLetOnly_2586_, v_skipConstInApp_2587_, v_skipInstances_2588_, v___x_2615_, v_a_2591_, v___y_2592_, v___y_2593_, v___y_2594_, v___y_2595_);
v___y_2616_ = _res.v0;
v___y_2617_ = _res.v1;
}
if (v___y_2617_ == 0)
{
uint8_t v___x_2618_; uint8_t v___x_2619_; lean_object* v___y_2620_; uint8_t v___y_2621_; 
v___x_2618_ = 0;
v___x_2619_ = 1;
{
struct lean_results_1 _res = l_Lean_Meta_mkLetFVars(v_fvars_2589_, v___y_2616_, v_usedLetOnly_2586_, v___x_2618_, v___x_2619_, v___y_2592_, v___y_2593_, v___y_2594_, v___y_2595_);
v___y_2620_ = _res.v0;
v___y_2621_ = _res.v1;
}
lean_dec_ref(v_fvars_2589_);
if (v___y_2621_ == 0)
{
return l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitPost___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00__private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_Elab_WF_nonPropHaveToLet_spec__3_spec__3_spec__6(v_pre_2584_, v_post_2585_, v_usedLetOnly_2586_, v_skipConstInApp_2587_, v_skipInstances_2588_, v___y_2620_, v_a_2591_, v___y_2592_, v___y_2593_, v___y_2594_, v___y_2595_);
}
else
{
lean_dec_ref(v_post_2585_);
lean_dec_ref(v_pre_2584_);
struct lean_results_1 _res = {v___y_2620_, v___y_2621_};
return _res;
}
}
else
{
lean_dec_ref(v_fvars_2589_);
lean_dec_ref(v_post_2585_);
lean_dec_ref(v_pre_2584_);
struct lean_results_1 _res = {v___y_2616_, v___y_2617_};
return _res;
}
}
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00__private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_Elab_WF_nonPropHaveToLet_spec__3_spec__3___lam__1(uint8_t v_skipInstances_2624_, lean_object* v_pre_2625_, lean_object* v_post_2626_, uint8_t v_usedLetOnly_2627_, uint8_t v_skipConstInApp_2628_, lean_object* v___x_2629_, lean_object* v_e_2630_, lean_object* v___y_2631_, lean_object* v___y_2632_, lean_object* v___y_2633_, lean_object* v___y_2634_, lean_object* v___y_2635_){
_start:
{
lean_object* v___y_2638_; lean_object* v_f_2639_; lean_object* v___y_2640_; lean_object* v___y_2661_; uint8_t v___y_2662_; 
{
struct lean_results_1 _res = l_Lean_Core_checkSystem(v___x_2629_, v___y_2634_, v___y_2635_);
v___y_2661_ = _res.v0;
v___y_2662_ = _res.v1;
}
if (v___y_2662_ == 0)
{
lean_object* v___x_2663_; 
lean_dec(v___y_2661_);
lean_inc_ref(v_pre_2625_);
lean_inc(v___y_2635_);
lean_inc_ref(v___y_2634_);
lean_inc(v___y_2633_);
lean_inc_ref(v___y_2632_);
lean_inc_ref(v_e_2630_);
v___x_2663_ = lean_apply_6(v_pre_2625_, v_e_2630_, v___y_2632_, v___y_2633_, v___y_2634_, v___y_2635_, lean_box(0));
if (lean_ptr_tag(v___x_2663_) == 0)
{
lean_object* v_a_2664_; lean_object* v___y_2666_; lean_object* v___y_2667_; lean_object* v___y_2668_; lean_object* v_f_2672_; lean_object* v_args_2673_; lean_object* v___y_2674_; lean_object* v___y_2677_; 
v_a_2664_ = lean_ctor_get(v___x_2663_, 0);
lean_inc(v_a_2664_);
lean_dec_ref_known(v___x_2663_, 1);
switch(lean_obj_tag(v_a_2664_))
{
case 0:
{
lean_object* v_e_2719_; uint8_t v_tag_2720_; 
lean_dec_ref(v_e_2630_);
lean_dec_ref(v_post_2626_);
lean_dec_ref(v_pre_2625_);
v_e_2719_ = lean_ctor_get(v_a_2664_, 0);
lean_inc_ref(v_e_2719_);
lean_dec_ref_known(v_a_2664_, 1);
v_tag_2720_ = 0;
struct lean_results_1 _res = {v_e_2719_, v_tag_2720_};
return _res;
}
case 1:
{
lean_object* v_e_2721_; 
lean_dec_ref(v_e_2630_);
v_e_2721_ = lean_ctor_get(v_a_2664_, 0);
lean_inc_ref(v_e_2721_);
lean_dec_ref_known(v_a_2664_, 1);
return l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00__private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_Elab_WF_nonPropHaveToLet_spec__3_spec__3(v_pre_2625_, v_post_2626_, v_usedLetOnly_2627_, v_skipConstInApp_2628_, v_skipInstances_2624_, v_e_2721_, v___y_2631_, v___y_2632_, v___y_2633_, v___y_2634_, v___y_2635_);
}
case 2:
{
lean_object* v_e_x3f_2724_; 
v_e_x3f_2724_ = lean_ctor_get(v_a_2664_, 0);
lean_inc(v_e_x3f_2724_);
lean_dec_ref_known(v_a_2664_, 1);
if (!lean_is_scalar(v_e_x3f_2724_))
{
lean_object* v_val_2725_; 
lean_dec_ref(v_e_2630_);
v_val_2725_ = lean_ctor_get(v_e_x3f_2724_, 0);
lean_inc(v_val_2725_);
lean_dec_ref_known(v_e_x3f_2724_, 1);
v___y_2677_ = v_val_2725_;
goto v___jp_2676_;
}
else
{
v___y_2677_ = v_e_2630_;
goto v___jp_2676_;
}
}
default: LEAN_UNREACHABLE();
}
v___jp_2665_:
{
lean_object* v___y_2669_; uint8_t v___y_2670_; 
lean_inc_ref(v_post_2626_);
lean_inc_ref(v_pre_2625_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00__private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_Elab_WF_nonPropHaveToLet_spec__3_spec__3(v_pre_2625_, v_post_2626_, v_usedLetOnly_2627_, v_skipConstInApp_2628_, v_skipInstances_2624_, v___y_2667_, v___y_2666_, v___y_2632_, v___y_2633_, v___y_2634_, v___y_2635_);
v___y_2669_ = _res.v0;
v___y_2670_ = _res.v1;
}
if (v___y_2670_ == 0)
{
v___y_2638_ = v___y_2668_;
v_f_2639_ = v___y_2669_;
v___y_2640_ = v___y_2666_;
goto v___jp_2637_;
}
else
{
lean_dec_ref(v___y_2668_);
lean_dec_ref(v_post_2626_);
lean_dec_ref(v_pre_2625_);
struct lean_results_1 _res = {v___y_2669_, v___y_2670_};
return _res;
}
}
v___jp_2671_:
{
if (v_skipConstInApp_2628_ == 0)
{
v___y_2666_ = v___y_2674_;
v___y_2667_ = v_f_2672_;
v___y_2668_ = v_args_2673_;
goto v___jp_2665_;
}
else
{
uint8_t v___x_2675_; 
v___x_2675_ = l_Lean_Expr_isConst(v_f_2672_);
if (v___x_2675_ == 0)
{
v___y_2666_ = v___y_2674_;
v___y_2667_ = v_f_2672_;
v___y_2668_ = v_args_2673_;
goto v___jp_2665_;
}
else
{
v___y_2638_ = v_args_2673_;
v_f_2639_ = v_f_2672_;
v___y_2640_ = v___y_2674_;
goto v___jp_2637_;
}
}
}
v___jp_2676_:
{
switch(lean_ptr_tag(v___y_2677_))
{
case 7:
{
lean_object* v___x_2678_; 
v___x_2678_ = ((lean_object*)(l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00__private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_Elab_WF_nonPropHaveToLet_spec__3_spec__3___lam__1___closed__0));
return l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitForall___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00__private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_Elab_WF_nonPropHaveToLet_spec__3_spec__3_spec__8(v_pre_2625_, v_post_2626_, v_usedLetOnly_2627_, v_skipConstInApp_2628_, v_skipInstances_2624_, v___x_2678_, v___y_2677_, v___y_2631_, v___y_2632_, v___y_2633_, v___y_2634_, v___y_2635_);
}
case 6:
{
lean_object* v___x_2681_; 
v___x_2681_ = ((lean_object*)(l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00__private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_Elab_WF_nonPropHaveToLet_spec__3_spec__3___lam__1___closed__0));
return l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLambda___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00__private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_Elab_WF_nonPropHaveToLet_spec__3_spec__3_spec__9(v_pre_2625_, v_post_2626_, v_usedLetOnly_2627_, v_skipConstInApp_2628_, v_skipInstances_2624_, v___x_2681_, v___y_2677_, v___y_2631_, v___y_2632_, v___y_2633_, v___y_2634_, v___y_2635_);
}
case 8:
{
lean_object* v___x_2684_; 
v___x_2684_ = ((lean_object*)(l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00__private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_Elab_WF_nonPropHaveToLet_spec__3_spec__3___lam__1___closed__0));
return l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLet___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00__private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_Elab_WF_nonPropHaveToLet_spec__3_spec__3_spec__10(v_pre_2625_, v_post_2626_, v_usedLetOnly_2627_, v_skipConstInApp_2628_, v_skipInstances_2624_, v___x_2684_, v___y_2677_, v___y_2631_, v___y_2632_, v___y_2633_, v___y_2634_, v___y_2635_);
}
case 5:
{
lean_object* v___x_2687_; uint8_t v___x_2688_; 
v___x_2687_ = l_Lean_Expr_getAppFn(v___y_2677_);
v___x_2688_ = l_Lean_Expr_isApp(v___y_2677_);
if (v___x_2688_ == 0)
{
lean_object* v___x_2689_; 
lean_dec_ref_known(v___y_2677_, 2);
v___x_2689_ = ((lean_object*)(l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00__private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_Elab_WF_nonPropHaveToLet_spec__3_spec__3___lam__1___closed__0));
v_f_2672_ = v___x_2687_;
v_args_2673_ = v___x_2689_;
v___y_2674_ = v___y_2631_;
goto v___jp_2671_;
}
else
{
lean_object* v___x_2690_; lean_object* v___x_2691_; 
v___x_2690_ = l_Lean_Expr_getAppNumArgs(v___y_2677_);
v___x_2691_ = l___private_Lean_Expr_0__Lean_Expr_getAppArgsAux(v___x_2690_, v___y_2677_);
lean_dec_ref_known(v___y_2677_, 2);
lean_dec(v___x_2690_);
v_f_2672_ = v___x_2687_;
v_args_2673_ = v___x_2691_;
v___y_2674_ = v___y_2631_;
goto v___jp_2671_;
}
}
case 10:
{
lean_object* v_data_2692_; lean_object* v_expr_2693_; lean_object* v___y_2694_; uint8_t v___y_2695_; 
v_data_2692_ = lean_ctor_get(v___y_2677_, 0);
v_expr_2693_ = lean_ctor_get(v___y_2677_, 1);
lean_inc_ref(v_expr_2693_);
lean_inc_ref(v_post_2626_);
lean_inc_ref(v_pre_2625_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00__private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_Elab_WF_nonPropHaveToLet_spec__3_spec__3(v_pre_2625_, v_post_2626_, v_usedLetOnly_2627_, v_skipConstInApp_2628_, v_skipInstances_2624_, v_expr_2693_, v___y_2631_, v___y_2632_, v___y_2633_, v___y_2634_, v___y_2635_);
v___y_2694_ = _res.v0;
v___y_2695_ = _res.v1;
}
if (v___y_2695_ == 0)
{
size_t v___x_2696_; size_t v___x_2697_; uint8_t v___x_2698_; 
v___x_2696_ = lean_ptr_addr(v_expr_2693_);
v___x_2697_ = lean_ptr_addr(v___y_2694_);
v___x_2698_ = lean_usize_dec_eq(v___x_2696_, v___x_2697_);
if (v___x_2698_ == 0)
{
lean_object* v___x_2699_; 
lean_inc(v_data_2692_);
lean_dec_ref_known(v___y_2677_, 2);
v___x_2699_ = l_Lean_Expr_mdata___override(v_data_2692_, v___y_2694_);
return l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitPost___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00__private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_Elab_WF_nonPropHaveToLet_spec__3_spec__3_spec__6(v_pre_2625_, v_post_2626_, v_usedLetOnly_2627_, v_skipConstInApp_2628_, v_skipInstances_2624_, v___x_2699_, v___y_2631_, v___y_2632_, v___y_2633_, v___y_2634_, v___y_2635_);
}
else
{
lean_dec(v___y_2694_);
return l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitPost___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00__private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_Elab_WF_nonPropHaveToLet_spec__3_spec__3_spec__6(v_pre_2625_, v_post_2626_, v_usedLetOnly_2627_, v_skipConstInApp_2628_, v_skipInstances_2624_, v___y_2677_, v___y_2631_, v___y_2632_, v___y_2633_, v___y_2634_, v___y_2635_);
}
}
else
{
lean_dec_ref_known(v___y_2677_, 2);
lean_dec_ref(v_post_2626_);
lean_dec_ref(v_pre_2625_);
struct lean_results_1 _res = {v___y_2694_, v___y_2695_};
return _res;
}
}
case 11:
{
lean_object* v_typeName_2704_; lean_object* v_idx_2705_; lean_object* v_struct_2706_; lean_object* v___y_2707_; uint8_t v___y_2708_; 
v_typeName_2704_ = lean_ctor_get(v___y_2677_, 0);
v_idx_2705_ = lean_ctor_get(v___y_2677_, 1);
v_struct_2706_ = lean_ctor_get(v___y_2677_, 2);
lean_inc_ref(v_struct_2706_);
lean_inc_ref(v_post_2626_);
lean_inc_ref(v_pre_2625_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00__private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_Elab_WF_nonPropHaveToLet_spec__3_spec__3(v_pre_2625_, v_post_2626_, v_usedLetOnly_2627_, v_skipConstInApp_2628_, v_skipInstances_2624_, v_struct_2706_, v___y_2631_, v___y_2632_, v___y_2633_, v___y_2634_, v___y_2635_);
v___y_2707_ = _res.v0;
v___y_2708_ = _res.v1;
}
if (v___y_2708_ == 0)
{
size_t v___x_2709_; size_t v___x_2710_; uint8_t v___x_2711_; 
v___x_2709_ = lean_ptr_addr(v_struct_2706_);
v___x_2710_ = lean_ptr_addr(v___y_2707_);
v___x_2711_ = lean_usize_dec_eq(v___x_2709_, v___x_2710_);
if (v___x_2711_ == 0)
{
lean_object* v___x_2712_; 
lean_inc(v_idx_2705_);
lean_inc(v_typeName_2704_);
lean_dec_ref_known(v___y_2677_, 3);
v___x_2712_ = l_Lean_Expr_proj___override(v_typeName_2704_, v_idx_2705_, v___y_2707_);
return l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitPost___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00__private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_Elab_WF_nonPropHaveToLet_spec__3_spec__3_spec__6(v_pre_2625_, v_post_2626_, v_usedLetOnly_2627_, v_skipConstInApp_2628_, v_skipInstances_2624_, v___x_2712_, v___y_2631_, v___y_2632_, v___y_2633_, v___y_2634_, v___y_2635_);
}
else
{
lean_dec(v___y_2707_);
return l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitPost___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00__private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_Elab_WF_nonPropHaveToLet_spec__3_spec__3_spec__6(v_pre_2625_, v_post_2626_, v_usedLetOnly_2627_, v_skipConstInApp_2628_, v_skipInstances_2624_, v___y_2677_, v___y_2631_, v___y_2632_, v___y_2633_, v___y_2634_, v___y_2635_);
}
}
else
{
lean_dec_ref_known(v___y_2677_, 3);
lean_dec_ref(v_post_2626_);
lean_dec_ref(v_pre_2625_);
struct lean_results_1 _res = {v___y_2707_, v___y_2708_};
return _res;
}
}
default: 
{
return l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitPost___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00__private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_Elab_WF_nonPropHaveToLet_spec__3_spec__3_spec__6(v_pre_2625_, v_post_2626_, v_usedLetOnly_2627_, v_skipConstInApp_2628_, v_skipInstances_2624_, v___y_2677_, v___y_2631_, v___y_2632_, v___y_2633_, v___y_2634_, v___y_2635_);
}
}
}
}
else
{
lean_object* v_a_2726_; uint8_t v_tag_2727_; 
lean_dec_ref(v_e_2630_);
lean_dec_ref(v_post_2626_);
lean_dec_ref(v_pre_2625_);
v_a_2726_ = lean_ctor_get(v___x_2663_, 0);
lean_inc(v_a_2726_);
lean_dec_ref_known(v___x_2663_, 1);
v_tag_2727_ = 1;
struct lean_results_1 _res = {v_a_2726_, v_tag_2727_};
return _res;
}
}
else
{
uint8_t v_tag_2728_; 
lean_dec_ref(v_e_2630_);
lean_dec_ref(v_post_2626_);
lean_dec_ref(v_pre_2625_);
v_tag_2728_ = 1;
struct lean_results_1 _res = {v___y_2661_, v_tag_2728_};
return _res;
}
v___jp_2637_:
{
if (v_skipInstances_2624_ == 0)
{
size_t v_sz_2641_; size_t v___x_2642_; lean_object* v___y_2643_; uint8_t v___y_2644_; 
v_sz_2641_ = lean_array_size(v___y_2638_);
v___x_2642_ = ((size_t)0ULL);
lean_inc_ref(v_post_2626_);
lean_inc_ref(v_pre_2625_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00__private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_Elab_WF_nonPropHaveToLet_spec__3_spec__3_spec__5(v_pre_2625_, v_post_2626_, v_usedLetOnly_2627_, v_skipConstInApp_2628_, v_skipInstances_2624_, v_sz_2641_, v___x_2642_, v___y_2638_, v___y_2640_, v___y_2632_, v___y_2633_, v___y_2634_, v___y_2635_);
v___y_2643_ = _res.v0;
v___y_2644_ = _res.v1;
}
if (v___y_2644_ == 0)
{
lean_object* v___x_2645_; 
v___x_2645_ = l_Lean_mkAppN(v_f_2639_, v___y_2643_);
lean_dec(v___y_2643_);
return l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitPost___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00__private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_Elab_WF_nonPropHaveToLet_spec__3_spec__3_spec__6(v_pre_2625_, v_post_2626_, v_usedLetOnly_2627_, v_skipConstInApp_2628_, v_skipInstances_2624_, v___x_2645_, v___y_2640_, v___y_2632_, v___y_2633_, v___y_2634_, v___y_2635_);
}
else
{
uint8_t v_tag_2648_; 
lean_dec_ref(v_f_2639_);
lean_dec_ref(v_post_2626_);
lean_dec_ref(v_pre_2625_);
v_tag_2648_ = 1;
struct lean_results_1 _res = {v___y_2643_, v_tag_2648_};
return _res;
}
}
else
{
lean_object* v___x_2649_; lean_object* v___y_2650_; uint8_t v___y_2651_; 
v___x_2649_ = lean_array_get_size(v___y_2638_);
lean_inc_ref(v_f_2639_);
{
struct lean_results_1 _res = l_Lean_Meta_getFunInfoNArgs(v_f_2639_, v___x_2649_, v___y_2632_, v___y_2633_, v___y_2634_, v___y_2635_);
v___y_2650_ = _res.v0;
v___y_2651_ = _res.v1;
}
if (v___y_2651_ == 0)
{
lean_object* v_paramInfo_2652_; lean_object* v___x_2653_; lean_object* v___y_2654_; uint8_t v___y_2655_; 
v_paramInfo_2652_ = lean_ctor_get(v___y_2650_, 0);
lean_inc_ref(v_paramInfo_2652_);
lean_dec(v___y_2650_);
v___x_2653_ = lean_unsigned_to_nat(0u);
lean_inc_ref(v_post_2626_);
lean_inc_ref(v_pre_2625_);
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00__private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_Elab_WF_nonPropHaveToLet_spec__3_spec__3_spec__7___redArg(v___x_2649_, v_paramInfo_2652_, v_pre_2625_, v_post_2626_, v_usedLetOnly_2627_, v_skipConstInApp_2628_, v_skipInstances_2624_, v___x_2653_, v___y_2638_, v___y_2640_, v___y_2632_, v___y_2633_, v___y_2634_, v___y_2635_);
v___y_2654_ = _res.v0;
v___y_2655_ = _res.v1;
}
lean_dec_ref(v_paramInfo_2652_);
if (v___y_2655_ == 0)
{
lean_object* v___x_2656_; 
v___x_2656_ = l_Lean_mkAppN(v_f_2639_, v___y_2654_);
lean_dec(v___y_2654_);
return l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitPost___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00__private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_Elab_WF_nonPropHaveToLet_spec__3_spec__3_spec__6(v_pre_2625_, v_post_2626_, v_usedLetOnly_2627_, v_skipConstInApp_2628_, v_skipInstances_2624_, v___x_2656_, v___y_2640_, v___y_2632_, v___y_2633_, v___y_2634_, v___y_2635_);
}
else
{
uint8_t v_tag_2659_; 
lean_dec_ref(v_f_2639_);
lean_dec_ref(v_post_2626_);
lean_dec_ref(v_pre_2625_);
v_tag_2659_ = 1;
struct lean_results_1 _res = {v___y_2654_, v_tag_2659_};
return _res;
}
}
else
{
uint8_t v_tag_2660_; 
lean_dec_ref(v_f_2639_);
lean_dec_ref(v___y_2638_);
lean_dec_ref(v_post_2626_);
lean_dec_ref(v_pre_2625_);
v_tag_2660_ = 1;
struct lean_results_1 _res = {v___y_2650_, v_tag_2660_};
return _res;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00__private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_Elab_WF_nonPropHaveToLet_spec__3_spec__3___lam__1___boxed(lean_object* v_skipInstances_2729_, lean_object* v_pre_2730_, lean_object* v_post_2731_, lean_object* v_usedLetOnly_2732_, lean_object* v_skipConstInApp_2733_, lean_object* v___x_2734_, lean_object* v_e_2735_, lean_object* v___y_2736_, lean_object* v___y_2737_, lean_object* v___y_2738_, lean_object* v___y_2739_, lean_object* v___y_2740_, lean_object* v___y_2741_){
_start:
{
uint8_t v_skipInstances_boxed_2742_; uint8_t v_usedLetOnly_boxed_2743_; uint8_t v_skipConstInApp_boxed_2744_; lean_object* v_res_2745_; 
v_skipInstances_boxed_2742_ = lean_unbox(v_skipInstances_2729_);
v_usedLetOnly_boxed_2743_ = lean_unbox(v_usedLetOnly_2732_);
v_skipConstInApp_boxed_2744_ = lean_unbox(v_skipConstInApp_2733_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00__private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_Elab_WF_nonPropHaveToLet_spec__3_spec__3___lam__1(v_skipInstances_boxed_2742_, v_pre_2730_, v_post_2731_, v_usedLetOnly_boxed_2743_, v_skipConstInApp_boxed_2744_, v___x_2734_, v_e_2735_, v___y_2736_, v___y_2737_, v___y_2738_, v___y_2739_, v___y_2740_);
v_res_2745_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2745_, 0, _res.v0);
}
lean_dec(v___y_2740_);
lean_dec_ref(v___y_2739_);
lean_dec(v___y_2738_);
lean_dec_ref(v___y_2737_);
lean_dec(v___y_2736_);
return v_res_2745_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00__private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_Elab_WF_nonPropHaveToLet_spec__3_spec__3(lean_object* v_pre_2746_, lean_object* v_post_2747_, uint8_t v_usedLetOnly_2748_, uint8_t v_skipConstInApp_2749_, uint8_t v_skipInstances_2750_, lean_object* v_e_2751_, lean_object* v_a_2752_, lean_object* v___y_2753_, lean_object* v___y_2754_, lean_object* v___y_2755_, lean_object* v___y_2756_){
_start:
{
lean_object* v___x_2758_; lean_object* v___y_2759_; uint8_t v___y_2760_; 
lean_inc(v_a_2752_);
v___x_2758_ = lean_alloc_closure((void*)(l_ST_Prim_Ref_get___boxed), 4, 3);
lean_closure_set(v___x_2758_, 0, lean_box(0));
lean_closure_set(v___x_2758_, 1, lean_box(0));
lean_closure_set(v___x_2758_, 2, v_a_2752_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00__private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_Elab_WF_nonPropHaveToLet_spec__3_spec__3___lam__0(lean_box(0), v___x_2758_, v___y_2753_, v___y_2754_, v___y_2755_, v___y_2756_);
v___y_2759_ = _res.v0;
v___y_2760_ = _res.v1;
}
if (v___y_2760_ == 0)
{
lean_object* v___x_2761_; 
v___x_2761_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00__private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_Elab_WF_nonPropHaveToLet_spec__3_spec__3_spec__4___redArg(v___y_2759_, v_e_2751_);
lean_dec(v___y_2759_);
if (!lean_is_scalar(v___x_2761_))
{
lean_object* v_val_2774_; uint8_t v_tag_2775_; 
lean_dec_ref(v_e_2751_);
lean_dec_ref(v_post_2747_);
lean_dec_ref(v_pre_2746_);
v_val_2774_ = lean_ctor_get(v___x_2761_, 0);
lean_inc(v_val_2774_);
lean_dec_ref_known(v___x_2761_, 1);
v_tag_2775_ = 0;
struct lean_results_1 _res = {v_val_2774_, v_tag_2775_};
return _res;
}
else
{
lean_object* v___x_2762_; lean_object* v___x_2763_; lean_object* v___x_2764_; lean_object* v___x_2765_; lean_object* v___f_2766_; lean_object* v___y_2767_; uint8_t v___y_2768_; 
v___x_2762_ = ((lean_object*)(l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00__private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_Elab_WF_nonPropHaveToLet_spec__3_spec__3___closed__0));
v___x_2763_ = lean_box(v_skipInstances_2750_);
v___x_2764_ = lean_box(v_usedLetOnly_2748_);
v___x_2765_ = lean_box(v_skipConstInApp_2749_);
lean_inc_ref(v_e_2751_);
v___f_2766_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00__private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_Elab_WF_nonPropHaveToLet_spec__3_spec__3___lam__1___boxed), 13, 7);
lean_closure_set(v___f_2766_, 0, v___x_2763_);
lean_closure_set(v___f_2766_, 1, v_pre_2746_);
lean_closure_set(v___f_2766_, 2, v_post_2747_);
lean_closure_set(v___f_2766_, 3, v___x_2764_);
lean_closure_set(v___f_2766_, 4, v___x_2765_);
lean_closure_set(v___f_2766_, 5, v___x_2762_);
lean_closure_set(v___f_2766_, 6, v_e_2751_);
{
struct lean_results_1 _res = l_Lean_Meta_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00__private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_Elab_WF_nonPropHaveToLet_spec__3_spec__3_spec__11___redArg(v___f_2766_, v_a_2752_, v___y_2753_, v___y_2754_, v___y_2755_, v___y_2756_);
v___y_2767_ = _res.v0;
v___y_2768_ = _res.v1;
}
if (v___y_2768_ == 0)
{
lean_object* v___f_2769_; lean_object* v___y_2770_; uint8_t v___y_2771_; 
lean_inc(v___y_2767_);
lean_inc(v_a_2752_);
v___f_2769_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00__private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_Elab_WF_nonPropHaveToLet_spec__3_spec__3___lam__2___boxed), 4, 3);
lean_closure_set(v___f_2769_, 0, v_a_2752_);
lean_closure_set(v___f_2769_, 1, v_e_2751_);
lean_closure_set(v___f_2769_, 2, v___y_2767_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00__private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_Elab_WF_nonPropHaveToLet_spec__3_spec__3___lam__0(lean_box(0), v___f_2769_, v___y_2753_, v___y_2754_, v___y_2755_, v___y_2756_);
v___y_2770_ = _res.v0;
v___y_2771_ = _res.v1;
}
if (v___y_2771_ == 0)
{
uint8_t v_tag_2772_; 
lean_dec(v___y_2770_);
v_tag_2772_ = 0;
struct lean_results_1 _res = {v___y_2767_, v_tag_2772_};
return _res;
}
else
{
uint8_t v_tag_2773_; 
lean_dec(v___y_2767_);
v_tag_2773_ = 1;
struct lean_results_1 _res = {v___y_2770_, v_tag_2773_};
return _res;
}
}
else
{
lean_dec_ref(v_e_2751_);
struct lean_results_1 _res = {v___y_2767_, v___y_2768_};
return _res;
}
}
}
else
{
uint8_t v_tag_2776_; 
lean_dec_ref(v_e_2751_);
lean_dec_ref(v_post_2747_);
lean_dec_ref(v_pre_2746_);
v_tag_2776_ = 1;
struct lean_results_1 _res = {v___y_2759_, v_tag_2776_};
return _res;
}
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitForall___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00__private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_Elab_WF_nonPropHaveToLet_spec__3_spec__3_spec__8(lean_object* v_pre_2777_, lean_object* v_post_2778_, uint8_t v_usedLetOnly_2779_, uint8_t v_skipConstInApp_2780_, uint8_t v_skipInstances_2781_, lean_object* v_fvars_2782_, lean_object* v_e_2783_, lean_object* v_a_2784_, lean_object* v___y_2785_, lean_object* v___y_2786_, lean_object* v___y_2787_, lean_object* v___y_2788_){
_start:
{
if (lean_ptr_tag(v_e_2783_) == 7)
{
lean_object* v_binderName_2790_; lean_object* v_binderType_2791_; lean_object* v_body_2792_; uint8_t v_binderInfo_2793_; lean_object* v___x_2794_; lean_object* v___x_2795_; lean_object* v___x_2796_; lean_object* v___f_2797_; lean_object* v___x_2798_; lean_object* v___y_2799_; uint8_t v___y_2800_; 
v_binderName_2790_ = lean_ctor_get(v_e_2783_, 0);
lean_inc(v_binderName_2790_);
v_binderType_2791_ = lean_ctor_get(v_e_2783_, 1);
lean_inc_ref(v_binderType_2791_);
v_body_2792_ = lean_ctor_get(v_e_2783_, 2);
lean_inc_ref(v_body_2792_);
v_binderInfo_2793_ = lean_ctor_get_uint8(v_e_2783_, sizeof(void*)*3 + 8);
lean_dec_ref_known(v_e_2783_, 3);
v___x_2794_ = lean_box(v_usedLetOnly_2779_);
v___x_2795_ = lean_box(v_skipConstInApp_2780_);
v___x_2796_ = lean_box(v_skipInstances_2781_);
lean_inc_ref(v_post_2778_);
lean_inc_ref(v_pre_2777_);
lean_inc_ref(v_fvars_2782_);
v___f_2797_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitForall___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00__private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_Elab_WF_nonPropHaveToLet_spec__3_spec__3_spec__8___lam__0___boxed), 14, 7);
lean_closure_set(v___f_2797_, 0, v_fvars_2782_);
lean_closure_set(v___f_2797_, 1, v_pre_2777_);
lean_closure_set(v___f_2797_, 2, v_post_2778_);
lean_closure_set(v___f_2797_, 3, v___x_2794_);
lean_closure_set(v___f_2797_, 4, v___x_2795_);
lean_closure_set(v___f_2797_, 5, v___x_2796_);
lean_closure_set(v___f_2797_, 6, v_body_2792_);
v___x_2798_ = lean_expr_instantiate_rev(v_binderType_2791_, v_fvars_2782_);
lean_dec_ref(v_fvars_2782_);
lean_dec_ref(v_binderType_2791_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00__private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_Elab_WF_nonPropHaveToLet_spec__3_spec__3(v_pre_2777_, v_post_2778_, v_usedLetOnly_2779_, v_skipConstInApp_2780_, v_skipInstances_2781_, v___x_2798_, v_a_2784_, v___y_2785_, v___y_2786_, v___y_2787_, v___y_2788_);
v___y_2799_ = _res.v0;
v___y_2800_ = _res.v1;
}
if (v___y_2800_ == 0)
{
uint8_t v___x_2801_; 
v___x_2801_ = 0;
return l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitForall___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00__private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_Elab_WF_nonPropHaveToLet_spec__3_spec__3_spec__8_spec__10___redArg(v_binderName_2790_, v_binderInfo_2793_, v___y_2799_, v___f_2797_, v___x_2801_, v_a_2784_, v___y_2785_, v___y_2786_, v___y_2787_, v___y_2788_);
}
else
{
lean_dec_ref(v___f_2797_);
lean_dec(v_binderName_2790_);
struct lean_results_1 _res = {v___y_2799_, v___y_2800_};
return _res;
}
}
else
{
lean_object* v___x_2804_; lean_object* v___y_2805_; uint8_t v___y_2806_; 
v___x_2804_ = lean_expr_instantiate_rev(v_e_2783_, v_fvars_2782_);
lean_dec_ref(v_e_2783_);
lean_inc_ref(v_post_2778_);
lean_inc_ref(v_pre_2777_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00__private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_Elab_WF_nonPropHaveToLet_spec__3_spec__3(v_pre_2777_, v_post_2778_, v_usedLetOnly_2779_, v_skipConstInApp_2780_, v_skipInstances_2781_, v___x_2804_, v_a_2784_, v___y_2785_, v___y_2786_, v___y_2787_, v___y_2788_);
v___y_2805_ = _res.v0;
v___y_2806_ = _res.v1;
}
if (v___y_2806_ == 0)
{
uint8_t v___x_2807_; uint8_t v___x_2808_; uint8_t v___x_2809_; lean_object* v___y_2810_; uint8_t v___y_2811_; 
v___x_2807_ = 0;
v___x_2808_ = 1;
v___x_2809_ = 1;
{
struct lean_results_1 _res = l_Lean_Meta_mkForallFVars(v_fvars_2782_, v___y_2805_, v___x_2807_, v_usedLetOnly_2779_, v___x_2808_, v___x_2809_, v___y_2785_, v___y_2786_, v___y_2787_, v___y_2788_);
v___y_2810_ = _res.v0;
v___y_2811_ = _res.v1;
}
lean_dec_ref(v_fvars_2782_);
if (v___y_2811_ == 0)
{
return l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitPost___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00__private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_Elab_WF_nonPropHaveToLet_spec__3_spec__3_spec__6(v_pre_2777_, v_post_2778_, v_usedLetOnly_2779_, v_skipConstInApp_2780_, v_skipInstances_2781_, v___y_2810_, v_a_2784_, v___y_2785_, v___y_2786_, v___y_2787_, v___y_2788_);
}
else
{
lean_dec_ref(v_post_2778_);
lean_dec_ref(v_pre_2777_);
struct lean_results_1 _res = {v___y_2810_, v___y_2811_};
return _res;
}
}
else
{
lean_dec_ref(v_fvars_2782_);
lean_dec_ref(v_post_2778_);
lean_dec_ref(v_pre_2777_);
struct lean_results_1 _res = {v___y_2805_, v___y_2806_};
return _res;
}
}
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitForall___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00__private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_Elab_WF_nonPropHaveToLet_spec__3_spec__3_spec__8___lam__0(lean_object* v_fvars_2814_, lean_object* v_pre_2815_, lean_object* v_post_2816_, uint8_t v_usedLetOnly_2817_, uint8_t v_skipConstInApp_2818_, uint8_t v_skipInstances_2819_, lean_object* v_body_2820_, lean_object* v_x_2821_, lean_object* v___y_2822_, lean_object* v___y_2823_, lean_object* v___y_2824_, lean_object* v___y_2825_, lean_object* v___y_2826_){
_start:
{
lean_object* v___x_2828_; 
v___x_2828_ = lean_array_push(v_fvars_2814_, v_x_2821_);
return l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitForall___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00__private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_Elab_WF_nonPropHaveToLet_spec__3_spec__3_spec__8(v_pre_2815_, v_post_2816_, v_usedLetOnly_2817_, v_skipConstInApp_2818_, v_skipInstances_2819_, v___x_2828_, v_body_2820_, v___y_2822_, v___y_2823_, v___y_2824_, v___y_2825_, v___y_2826_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitPost___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00__private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_Elab_WF_nonPropHaveToLet_spec__3_spec__3_spec__6___boxed(lean_object* v_pre_2831_, lean_object* v_post_2832_, lean_object* v_usedLetOnly_2833_, lean_object* v_skipConstInApp_2834_, lean_object* v_skipInstances_2835_, lean_object* v_e_2836_, lean_object* v_a_2837_, lean_object* v___y_2838_, lean_object* v___y_2839_, lean_object* v___y_2840_, lean_object* v___y_2841_, lean_object* v___y_2842_){
_start:
{
uint8_t v_usedLetOnly_boxed_2843_; uint8_t v_skipConstInApp_boxed_2844_; uint8_t v_skipInstances_boxed_2845_; lean_object* v_res_2846_; 
v_usedLetOnly_boxed_2843_ = lean_unbox(v_usedLetOnly_2833_);
v_skipConstInApp_boxed_2844_ = lean_unbox(v_skipConstInApp_2834_);
v_skipInstances_boxed_2845_ = lean_unbox(v_skipInstances_2835_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitPost___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00__private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_Elab_WF_nonPropHaveToLet_spec__3_spec__3_spec__6(v_pre_2831_, v_post_2832_, v_usedLetOnly_boxed_2843_, v_skipConstInApp_boxed_2844_, v_skipInstances_boxed_2845_, v_e_2836_, v_a_2837_, v___y_2838_, v___y_2839_, v___y_2840_, v___y_2841_);
v_res_2846_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2846_, 0, _res.v0);
}
lean_dec(v___y_2841_);
lean_dec_ref(v___y_2840_);
lean_dec(v___y_2839_);
lean_dec_ref(v___y_2838_);
lean_dec(v_a_2837_);
return v_res_2846_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00__private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_Elab_WF_nonPropHaveToLet_spec__3_spec__3_spec__5___boxed(lean_object* v_pre_2847_, lean_object* v_post_2848_, lean_object* v_usedLetOnly_2849_, lean_object* v_skipConstInApp_2850_, lean_object* v_skipInstances_2851_, lean_object* v_sz_2852_, lean_object* v_i_2853_, lean_object* v_bs_2854_, lean_object* v___y_2855_, lean_object* v___y_2856_, lean_object* v___y_2857_, lean_object* v___y_2858_, lean_object* v___y_2859_, lean_object* v___y_2860_){
_start:
{
uint8_t v_usedLetOnly_boxed_2861_; uint8_t v_skipConstInApp_boxed_2862_; uint8_t v_skipInstances_boxed_2863_; size_t v_sz_boxed_2864_; size_t v_i_boxed_2865_; lean_object* v_res_2866_; 
v_usedLetOnly_boxed_2861_ = lean_unbox(v_usedLetOnly_2849_);
v_skipConstInApp_boxed_2862_ = lean_unbox(v_skipConstInApp_2850_);
v_skipInstances_boxed_2863_ = lean_unbox(v_skipInstances_2851_);
v_sz_boxed_2864_ = lean_unbox_usize(v_sz_2852_);
lean_dec(v_sz_2852_);
v_i_boxed_2865_ = lean_unbox_usize(v_i_2853_);
lean_dec(v_i_2853_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00__private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_Elab_WF_nonPropHaveToLet_spec__3_spec__3_spec__5(v_pre_2847_, v_post_2848_, v_usedLetOnly_boxed_2861_, v_skipConstInApp_boxed_2862_, v_skipInstances_boxed_2863_, v_sz_boxed_2864_, v_i_boxed_2865_, v_bs_2854_, v___y_2855_, v___y_2856_, v___y_2857_, v___y_2858_, v___y_2859_);
v_res_2866_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2866_, 0, _res.v0);
}
lean_dec(v___y_2859_);
lean_dec_ref(v___y_2858_);
lean_dec(v___y_2857_);
lean_dec_ref(v___y_2856_);
lean_dec(v___y_2855_);
return v_res_2866_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00__private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_Elab_WF_nonPropHaveToLet_spec__3_spec__3___boxed(lean_object* v_pre_2867_, lean_object* v_post_2868_, lean_object* v_usedLetOnly_2869_, lean_object* v_skipConstInApp_2870_, lean_object* v_skipInstances_2871_, lean_object* v_e_2872_, lean_object* v_a_2873_, lean_object* v___y_2874_, lean_object* v___y_2875_, lean_object* v___y_2876_, lean_object* v___y_2877_, lean_object* v___y_2878_){
_start:
{
uint8_t v_usedLetOnly_boxed_2879_; uint8_t v_skipConstInApp_boxed_2880_; uint8_t v_skipInstances_boxed_2881_; lean_object* v_res_2882_; 
v_usedLetOnly_boxed_2879_ = lean_unbox(v_usedLetOnly_2869_);
v_skipConstInApp_boxed_2880_ = lean_unbox(v_skipConstInApp_2870_);
v_skipInstances_boxed_2881_ = lean_unbox(v_skipInstances_2871_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00__private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_Elab_WF_nonPropHaveToLet_spec__3_spec__3(v_pre_2867_, v_post_2868_, v_usedLetOnly_boxed_2879_, v_skipConstInApp_boxed_2880_, v_skipInstances_boxed_2881_, v_e_2872_, v_a_2873_, v___y_2874_, v___y_2875_, v___y_2876_, v___y_2877_);
v_res_2882_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2882_, 0, _res.v0);
}
lean_dec(v___y_2877_);
lean_dec_ref(v___y_2876_);
lean_dec(v___y_2875_);
lean_dec_ref(v___y_2874_);
lean_dec(v_a_2873_);
return v_res_2882_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitForall___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00__private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_Elab_WF_nonPropHaveToLet_spec__3_spec__3_spec__8___boxed(lean_object* v_pre_2883_, lean_object* v_post_2884_, lean_object* v_usedLetOnly_2885_, lean_object* v_skipConstInApp_2886_, lean_object* v_skipInstances_2887_, lean_object* v_fvars_2888_, lean_object* v_e_2889_, lean_object* v_a_2890_, lean_object* v___y_2891_, lean_object* v___y_2892_, lean_object* v___y_2893_, lean_object* v___y_2894_, lean_object* v___y_2895_){
_start:
{
uint8_t v_usedLetOnly_boxed_2896_; uint8_t v_skipConstInApp_boxed_2897_; uint8_t v_skipInstances_boxed_2898_; lean_object* v_res_2899_; 
v_usedLetOnly_boxed_2896_ = lean_unbox(v_usedLetOnly_2885_);
v_skipConstInApp_boxed_2897_ = lean_unbox(v_skipConstInApp_2886_);
v_skipInstances_boxed_2898_ = lean_unbox(v_skipInstances_2887_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitForall___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00__private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_Elab_WF_nonPropHaveToLet_spec__3_spec__3_spec__8(v_pre_2883_, v_post_2884_, v_usedLetOnly_boxed_2896_, v_skipConstInApp_boxed_2897_, v_skipInstances_boxed_2898_, v_fvars_2888_, v_e_2889_, v_a_2890_, v___y_2891_, v___y_2892_, v___y_2893_, v___y_2894_);
v_res_2899_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2899_, 0, _res.v0);
}
lean_dec(v___y_2894_);
lean_dec_ref(v___y_2893_);
lean_dec(v___y_2892_);
lean_dec_ref(v___y_2891_);
lean_dec(v_a_2890_);
return v_res_2899_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLambda___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00__private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_Elab_WF_nonPropHaveToLet_spec__3_spec__3_spec__9___boxed(lean_object* v_pre_2900_, lean_object* v_post_2901_, lean_object* v_usedLetOnly_2902_, lean_object* v_skipConstInApp_2903_, lean_object* v_skipInstances_2904_, lean_object* v_fvars_2905_, lean_object* v_e_2906_, lean_object* v_a_2907_, lean_object* v___y_2908_, lean_object* v___y_2909_, lean_object* v___y_2910_, lean_object* v___y_2911_, lean_object* v___y_2912_){
_start:
{
uint8_t v_usedLetOnly_boxed_2913_; uint8_t v_skipConstInApp_boxed_2914_; uint8_t v_skipInstances_boxed_2915_; lean_object* v_res_2916_; 
v_usedLetOnly_boxed_2913_ = lean_unbox(v_usedLetOnly_2902_);
v_skipConstInApp_boxed_2914_ = lean_unbox(v_skipConstInApp_2903_);
v_skipInstances_boxed_2915_ = lean_unbox(v_skipInstances_2904_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLambda___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00__private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_Elab_WF_nonPropHaveToLet_spec__3_spec__3_spec__9(v_pre_2900_, v_post_2901_, v_usedLetOnly_boxed_2913_, v_skipConstInApp_boxed_2914_, v_skipInstances_boxed_2915_, v_fvars_2905_, v_e_2906_, v_a_2907_, v___y_2908_, v___y_2909_, v___y_2910_, v___y_2911_);
v_res_2916_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2916_, 0, _res.v0);
}
lean_dec(v___y_2911_);
lean_dec_ref(v___y_2910_);
lean_dec(v___y_2909_);
lean_dec_ref(v___y_2908_);
lean_dec(v_a_2907_);
return v_res_2916_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLet___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00__private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_Elab_WF_nonPropHaveToLet_spec__3_spec__3_spec__10___boxed(lean_object* v_pre_2917_, lean_object* v_post_2918_, lean_object* v_usedLetOnly_2919_, lean_object* v_skipConstInApp_2920_, lean_object* v_skipInstances_2921_, lean_object* v_fvars_2922_, lean_object* v_e_2923_, lean_object* v_a_2924_, lean_object* v___y_2925_, lean_object* v___y_2926_, lean_object* v___y_2927_, lean_object* v___y_2928_, lean_object* v___y_2929_){
_start:
{
uint8_t v_usedLetOnly_boxed_2930_; uint8_t v_skipConstInApp_boxed_2931_; uint8_t v_skipInstances_boxed_2932_; lean_object* v_res_2933_; 
v_usedLetOnly_boxed_2930_ = lean_unbox(v_usedLetOnly_2919_);
v_skipConstInApp_boxed_2931_ = lean_unbox(v_skipConstInApp_2920_);
v_skipInstances_boxed_2932_ = lean_unbox(v_skipInstances_2921_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLet___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00__private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_Elab_WF_nonPropHaveToLet_spec__3_spec__3_spec__10(v_pre_2917_, v_post_2918_, v_usedLetOnly_boxed_2930_, v_skipConstInApp_boxed_2931_, v_skipInstances_boxed_2932_, v_fvars_2922_, v_e_2923_, v_a_2924_, v___y_2925_, v___y_2926_, v___y_2927_, v___y_2928_);
v_res_2933_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2933_, 0, _res.v0);
}
lean_dec(v___y_2928_);
lean_dec_ref(v___y_2927_);
lean_dec(v___y_2926_);
lean_dec_ref(v___y_2925_);
lean_dec(v_a_2924_);
return v_res_2933_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00__private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_Elab_WF_nonPropHaveToLet_spec__3_spec__3_spec__7___redArg___boxed(lean_object* v_upperBound_2934_, lean_object* v___x_2935_, lean_object* v_pre_2936_, lean_object* v_post_2937_, lean_object* v_usedLetOnly_2938_, lean_object* v_skipConstInApp_2939_, lean_object* v_skipInstances_2940_, lean_object* v_a_2941_, lean_object* v_b_2942_, lean_object* v___y_2943_, lean_object* v___y_2944_, lean_object* v___y_2945_, lean_object* v___y_2946_, lean_object* v___y_2947_, lean_object* v___y_2948_){
_start:
{
uint8_t v_usedLetOnly_boxed_2949_; uint8_t v_skipConstInApp_boxed_2950_; uint8_t v_skipInstances_boxed_2951_; lean_object* v_res_2952_; 
v_usedLetOnly_boxed_2949_ = lean_unbox(v_usedLetOnly_2938_);
v_skipConstInApp_boxed_2950_ = lean_unbox(v_skipConstInApp_2939_);
v_skipInstances_boxed_2951_ = lean_unbox(v_skipInstances_2940_);
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00__private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_Elab_WF_nonPropHaveToLet_spec__3_spec__3_spec__7___redArg(v_upperBound_2934_, v___x_2935_, v_pre_2936_, v_post_2937_, v_usedLetOnly_boxed_2949_, v_skipConstInApp_boxed_2950_, v_skipInstances_boxed_2951_, v_a_2941_, v_b_2942_, v___y_2943_, v___y_2944_, v___y_2945_, v___y_2946_, v___y_2947_);
v_res_2952_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2952_, 0, _res.v0);
}
lean_dec(v___y_2947_);
lean_dec_ref(v___y_2946_);
lean_dec(v___y_2945_);
lean_dec_ref(v___y_2944_);
lean_dec(v___y_2943_);
lean_dec_ref(v___x_2935_);
lean_dec(v_upperBound_2934_);
return v_res_2952_;
}
}
static lean_object* _init_l_Lean_Meta_transform___at___00__private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_Elab_WF_nonPropHaveToLet_spec__3___closed__0(void){
_start:
{
lean_object* v___x_2953_; lean_object* v___x_2954_; lean_object* v___x_2955_; 
v___x_2953_ = lean_box(0);
v___x_2954_ = lean_unsigned_to_nat(16u);
v___x_2955_ = lean_mk_array(v___x_2954_, v___x_2953_);
return v___x_2955_;
}
}
static lean_object* _init_l_Lean_Meta_transform___at___00__private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_Elab_WF_nonPropHaveToLet_spec__3___closed__1(void){
_start:
{
lean_object* v___x_2956_; lean_object* v___x_2957_; lean_object* v___x_2958_; 
v___x_2956_ = lean_obj_once(&l_Lean_Meta_transform___at___00__private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_Elab_WF_nonPropHaveToLet_spec__3___closed__0, &l_Lean_Meta_transform___at___00__private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_Elab_WF_nonPropHaveToLet_spec__3___closed__0_once, _init_l_Lean_Meta_transform___at___00__private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_Elab_WF_nonPropHaveToLet_spec__3___closed__0);
v___x_2957_ = lean_unsigned_to_nat(0u);
v___x_2958_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2958_, 0, v___x_2957_);
lean_ctor_set(v___x_2958_, 1, v___x_2956_);
return v___x_2958_;
}
}
static lean_object* _init_l_Lean_Meta_transform___at___00__private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_Elab_WF_nonPropHaveToLet_spec__3___closed__2(void){
_start:
{
lean_object* v___x_2959_; lean_object* v___x_2960_; 
v___x_2959_ = lean_obj_once(&l_Lean_Meta_transform___at___00__private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_Elab_WF_nonPropHaveToLet_spec__3___closed__1, &l_Lean_Meta_transform___at___00__private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_Elab_WF_nonPropHaveToLet_spec__3___closed__1_once, _init_l_Lean_Meta_transform___at___00__private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_Elab_WF_nonPropHaveToLet_spec__3___closed__1);
v___x_2960_ = lean_alloc_closure((void*)(l_ST_Prim_mkRef___boxed), 4, 3);
lean_closure_set(v___x_2960_, 0, lean_box(0));
lean_closure_set(v___x_2960_, 1, lean_box(0));
lean_closure_set(v___x_2960_, 2, v___x_2959_);
return v___x_2960_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_transform___at___00__private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_Elab_WF_nonPropHaveToLet_spec__3(lean_object* v_input_2961_, lean_object* v_pre_2962_, lean_object* v_post_2963_, uint8_t v_usedLetOnly_2964_, uint8_t v_skipConstInApp_2965_, lean_object* v___y_2966_, lean_object* v___y_2967_, lean_object* v___y_2968_, lean_object* v___y_2969_){
_start:
{
uint8_t v___x_2971_; lean_object* v___x_2972_; lean_object* v___y_2973_; uint8_t v___y_2974_; lean_object* v___y_2975_; uint8_t v___y_2976_; 
v___x_2971_ = 0;
v___x_2972_ = lean_obj_once(&l_Lean_Meta_transform___at___00__private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_Elab_WF_nonPropHaveToLet_spec__3___closed__2, &l_Lean_Meta_transform___at___00__private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_Elab_WF_nonPropHaveToLet_spec__3___closed__2_once, _init_l_Lean_Meta_transform___at___00__private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_Elab_WF_nonPropHaveToLet_spec__3___closed__2);
{
struct lean_results_1 _res = l_Lean_Meta_transform___at___00__private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_Elab_WF_nonPropHaveToLet_spec__3___lam__0(lean_box(0), v___x_2972_, v___y_2966_, v___y_2967_, v___y_2968_, v___y_2969_);
v___y_2973_ = _res.v0;
v___y_2974_ = _res.v1;
}
{
struct lean_results_1 _res = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00__private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_Elab_WF_nonPropHaveToLet_spec__3_spec__3(v_pre_2962_, v_post_2963_, v_usedLetOnly_2964_, v_skipConstInApp_2965_, v___x_2971_, v_input_2961_, v___y_2973_, v___y_2966_, v___y_2967_, v___y_2968_, v___y_2969_);
v___y_2975_ = _res.v0;
v___y_2976_ = _res.v1;
}
if (v___y_2976_ == 0)
{
lean_object* v___x_2977_; lean_object* v___y_2978_; uint8_t v___y_2979_; uint8_t v_tag_2980_; 
v___x_2977_ = lean_alloc_closure((void*)(l_ST_Prim_Ref_get___boxed), 4, 3);
lean_closure_set(v___x_2977_, 0, lean_box(0));
lean_closure_set(v___x_2977_, 1, lean_box(0));
lean_closure_set(v___x_2977_, 2, v___y_2973_);
{
struct lean_results_1 _res = l_Lean_Meta_transform___at___00__private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_Elab_WF_nonPropHaveToLet_spec__3___lam__0(lean_box(0), v___x_2977_, v___y_2966_, v___y_2967_, v___y_2968_, v___y_2969_);
v___y_2978_ = _res.v0;
v___y_2979_ = _res.v1;
}
lean_dec(v___y_2978_);
v_tag_2980_ = 0;
struct lean_results_1 _res = {v___y_2975_, v_tag_2980_};
return _res;
}
else
{
lean_dec(v___y_2973_);
struct lean_results_1 _res = {v___y_2975_, v___y_2976_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_transform___at___00__private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_Elab_WF_nonPropHaveToLet_spec__3___boxed(lean_object* v_input_2981_, lean_object* v_pre_2982_, lean_object* v_post_2983_, lean_object* v_usedLetOnly_2984_, lean_object* v_skipConstInApp_2985_, lean_object* v___y_2986_, lean_object* v___y_2987_, lean_object* v___y_2988_, lean_object* v___y_2989_, lean_object* v___y_2990_){
_start:
{
uint8_t v_usedLetOnly_boxed_2991_; uint8_t v_skipConstInApp_boxed_2992_; lean_object* v_res_2993_; 
v_usedLetOnly_boxed_2991_ = lean_unbox(v_usedLetOnly_2984_);
v_skipConstInApp_boxed_2992_ = lean_unbox(v_skipConstInApp_2985_);
{
struct lean_results_1 _res = l_Lean_Meta_transform___at___00__private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_Elab_WF_nonPropHaveToLet_spec__3(v_input_2981_, v_pre_2982_, v_post_2983_, v_usedLetOnly_boxed_2991_, v_skipConstInApp_boxed_2992_, v___y_2986_, v___y_2987_, v___y_2988_, v___y_2989_);
v_res_2993_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2993_, 0, _res.v0);
}
lean_dec(v___y_2989_);
lean_dec_ref(v___y_2988_);
lean_dec(v___y_2987_);
lean_dec_ref(v___y_2986_);
return v_res_2993_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_Elab_WF_nonPropHaveToLet(lean_object* v_e_2996_, lean_object* v_a_2997_, lean_object* v_a_2998_, lean_object* v_a_2999_, lean_object* v_a_3000_){
_start:
{
lean_object* v___f_3002_; lean_object* v___f_3003_; uint8_t v___x_3004_; 
v___f_3002_ = ((lean_object*)(l___private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_Elab_WF_nonPropHaveToLet___closed__0));
v___f_3003_ = ((lean_object*)(l___private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_Elab_WF_nonPropHaveToLet___closed__1));
v___x_3004_ = 0;
return l_Lean_Meta_transform___at___00__private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_Elab_WF_nonPropHaveToLet_spec__3(v_e_2996_, v___f_3003_, v___f_3002_, v___x_3004_, v___x_3004_, v_a_2997_, v_a_2998_, v_a_2999_, v_a_3000_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_Elab_WF_nonPropHaveToLet___boxed(lean_object* v_e_3007_, lean_object* v_a_3008_, lean_object* v_a_3009_, lean_object* v_a_3010_, lean_object* v_a_3011_, lean_object* v_a_3012_){
_start:
{
lean_object* v_res_3013_; 
{
struct lean_results_1 _res = l___private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_Elab_WF_nonPropHaveToLet(v_e_3007_, v_a_3008_, v_a_3009_, v_a_3010_, v_a_3011_);
v_res_3013_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3013_, 0, _res.v0);
}
lean_dec(v_a_3011_);
lean_dec_ref(v_a_3010_);
lean_dec(v_a_3009_);
lean_dec_ref(v_a_3008_);
return v_res_3013_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00__private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_Elab_WF_nonPropHaveToLet_spec__3_spec__3_spec__4(lean_object* v_00_u03b2_3014_, lean_object* v_m_3015_, lean_object* v_a_3016_){
_start:
{
lean_object* v___x_3017_; 
v___x_3017_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00__private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_Elab_WF_nonPropHaveToLet_spec__3_spec__3_spec__4___redArg(v_m_3015_, v_a_3016_);
return v___x_3017_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00__private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_Elab_WF_nonPropHaveToLet_spec__3_spec__3_spec__4___boxed(lean_object* v_00_u03b2_3018_, lean_object* v_m_3019_, lean_object* v_a_3020_){
_start:
{
lean_object* v_res_3021_; 
v_res_3021_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00__private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_Elab_WF_nonPropHaveToLet_spec__3_spec__3_spec__4(v_00_u03b2_3018_, v_m_3019_, v_a_3020_);
lean_dec_ref(v_a_3020_);
lean_dec_ref(v_m_3019_);
return v_res_3021_;
}
}
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00__private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_Elab_WF_nonPropHaveToLet_spec__3_spec__3_spec__7(lean_object* v_upperBound_3022_, lean_object* v___x_3023_, lean_object* v_pre_3024_, lean_object* v_post_3025_, uint8_t v_usedLetOnly_3026_, uint8_t v_skipConstInApp_3027_, uint8_t v_skipInstances_3028_, lean_object* v___x_3029_, lean_object* v_inst_3030_, lean_object* v_R_3031_, lean_object* v_a_3032_, lean_object* v_b_3033_, lean_object* v_c_3034_, lean_object* v___y_3035_, lean_object* v___y_3036_, lean_object* v___y_3037_, lean_object* v___y_3038_, lean_object* v___y_3039_){
_start:
{
return l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00__private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_Elab_WF_nonPropHaveToLet_spec__3_spec__3_spec__7___redArg(v_upperBound_3022_, v___x_3023_, v_pre_3024_, v_post_3025_, v_usedLetOnly_3026_, v_skipConstInApp_3027_, v_skipInstances_3028_, v_a_3032_, v_b_3033_, v___y_3035_, v___y_3036_, v___y_3037_, v___y_3038_, v___y_3039_);
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00__private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_Elab_WF_nonPropHaveToLet_spec__3_spec__3_spec__7___boxed(lean_object** _args){
lean_object* v_upperBound_3043_ = _args[0];
lean_object* v___x_3044_ = _args[1];
lean_object* v_pre_3045_ = _args[2];
lean_object* v_post_3046_ = _args[3];
lean_object* v_usedLetOnly_3047_ = _args[4];
lean_object* v_skipConstInApp_3048_ = _args[5];
lean_object* v_skipInstances_3049_ = _args[6];
lean_object* v___x_3050_ = _args[7];
lean_object* v_inst_3051_ = _args[8];
lean_object* v_R_3052_ = _args[9];
lean_object* v_a_3053_ = _args[10];
lean_object* v_b_3054_ = _args[11];
lean_object* v_c_3055_ = _args[12];
lean_object* v___y_3056_ = _args[13];
lean_object* v___y_3057_ = _args[14];
lean_object* v___y_3058_ = _args[15];
lean_object* v___y_3059_ = _args[16];
lean_object* v___y_3060_ = _args[17];
lean_object* v___y_3061_ = _args[18];
_start:
{
uint8_t v_usedLetOnly_boxed_3062_; uint8_t v_skipConstInApp_boxed_3063_; uint8_t v_skipInstances_boxed_3064_; lean_object* v_res_3065_; 
v_usedLetOnly_boxed_3062_ = lean_unbox(v_usedLetOnly_3047_);
v_skipConstInApp_boxed_3063_ = lean_unbox(v_skipConstInApp_3048_);
v_skipInstances_boxed_3064_ = lean_unbox(v_skipInstances_3049_);
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00__private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_Elab_WF_nonPropHaveToLet_spec__3_spec__3_spec__7(v_upperBound_3043_, v___x_3044_, v_pre_3045_, v_post_3046_, v_usedLetOnly_boxed_3062_, v_skipConstInApp_boxed_3063_, v_skipInstances_boxed_3064_, v___x_3050_, v_inst_3051_, v_R_3052_, v_a_3053_, v_b_3054_, v_c_3055_, v___y_3056_, v___y_3057_, v___y_3058_, v___y_3059_, v___y_3060_);
v_res_3065_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3065_, 0, _res.v0);
}
lean_dec(v___y_3060_);
lean_dec_ref(v___y_3059_);
lean_dec(v___y_3058_);
lean_dec_ref(v___y_3057_);
lean_dec(v___y_3056_);
lean_dec(v___x_3050_);
lean_dec_ref(v___x_3044_);
lean_dec(v_upperBound_3043_);
return v_res_3065_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitForall___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00__private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_Elab_WF_nonPropHaveToLet_spec__3_spec__3_spec__8_spec__10(lean_object* v_00_u03b1_3066_, lean_object* v_name_3067_, uint8_t v_bi_3068_, lean_object* v_type_3069_, lean_object* v_k_3070_, uint8_t v_kind_3071_, lean_object* v___y_3072_, lean_object* v___y_3073_, lean_object* v___y_3074_, lean_object* v___y_3075_, lean_object* v___y_3076_){
_start:
{
return l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitForall___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00__private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_Elab_WF_nonPropHaveToLet_spec__3_spec__3_spec__8_spec__10___redArg(v_name_3067_, v_bi_3068_, v_type_3069_, v_k_3070_, v_kind_3071_, v___y_3072_, v___y_3073_, v___y_3074_, v___y_3075_, v___y_3076_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitForall___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00__private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_Elab_WF_nonPropHaveToLet_spec__3_spec__3_spec__8_spec__10___boxed(lean_object* v_00_u03b1_3080_, lean_object* v_name_3081_, lean_object* v_bi_3082_, lean_object* v_type_3083_, lean_object* v_k_3084_, lean_object* v_kind_3085_, lean_object* v___y_3086_, lean_object* v___y_3087_, lean_object* v___y_3088_, lean_object* v___y_3089_, lean_object* v___y_3090_, lean_object* v___y_3091_){
_start:
{
uint8_t v_bi_boxed_3092_; uint8_t v_kind_boxed_3093_; lean_object* v_res_3094_; 
v_bi_boxed_3092_ = lean_unbox(v_bi_3082_);
v_kind_boxed_3093_ = lean_unbox(v_kind_3085_);
{
struct lean_results_1 _res = l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitForall___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00__private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_Elab_WF_nonPropHaveToLet_spec__3_spec__3_spec__8_spec__10(v_00_u03b1_3080_, v_name_3081_, v_bi_boxed_3092_, v_type_3083_, v_k_3084_, v_kind_boxed_3093_, v___y_3086_, v___y_3087_, v___y_3088_, v___y_3089_, v___y_3090_);
v_res_3094_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3094_, 0, _res.v0);
}
lean_dec(v___y_3090_);
lean_dec_ref(v___y_3089_);
lean_dec(v___y_3088_);
lean_dec_ref(v___y_3087_);
lean_dec(v___y_3086_);
return v_res_3094_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLetDecl___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLet___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00__private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_Elab_WF_nonPropHaveToLet_spec__3_spec__3_spec__10_spec__13(lean_object* v_00_u03b1_3095_, lean_object* v_name_3096_, lean_object* v_type_3097_, lean_object* v_val_3098_, lean_object* v_k_3099_, uint8_t v_nondep_3100_, uint8_t v_kind_3101_, lean_object* v___y_3102_, lean_object* v___y_3103_, lean_object* v___y_3104_, lean_object* v___y_3105_, lean_object* v___y_3106_){
_start:
{
return l_Lean_Meta_withLetDecl___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLet___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00__private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_Elab_WF_nonPropHaveToLet_spec__3_spec__3_spec__10_spec__13___redArg(v_name_3096_, v_type_3097_, v_val_3098_, v_k_3099_, v_nondep_3100_, v_kind_3101_, v___y_3102_, v___y_3103_, v___y_3104_, v___y_3105_, v___y_3106_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLetDecl___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLet___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00__private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_Elab_WF_nonPropHaveToLet_spec__3_spec__3_spec__10_spec__13___boxed(lean_object* v_00_u03b1_3110_, lean_object* v_name_3111_, lean_object* v_type_3112_, lean_object* v_val_3113_, lean_object* v_k_3114_, lean_object* v_nondep_3115_, lean_object* v_kind_3116_, lean_object* v___y_3117_, lean_object* v___y_3118_, lean_object* v___y_3119_, lean_object* v___y_3120_, lean_object* v___y_3121_, lean_object* v___y_3122_){
_start:
{
uint8_t v_nondep_boxed_3123_; uint8_t v_kind_boxed_3124_; lean_object* v_res_3125_; 
v_nondep_boxed_3123_ = lean_unbox(v_nondep_3115_);
v_kind_boxed_3124_ = lean_unbox(v_kind_3116_);
{
struct lean_results_1 _res = l_Lean_Meta_withLetDecl___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLet___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00__private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_Elab_WF_nonPropHaveToLet_spec__3_spec__3_spec__10_spec__13(v_00_u03b1_3110_, v_name_3111_, v_type_3112_, v_val_3113_, v_k_3114_, v_nondep_boxed_3123_, v_kind_boxed_3124_, v___y_3117_, v___y_3118_, v___y_3119_, v___y_3120_, v___y_3121_);
v_res_3125_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3125_, 0, _res.v0);
}
lean_dec(v___y_3121_);
lean_dec_ref(v___y_3120_);
lean_dec(v___y_3119_);
lean_dec_ref(v___y_3118_);
lean_dec(v___y_3117_);
return v_res_3125_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00__private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_Elab_WF_nonPropHaveToLet_spec__3_spec__3_spec__11_spec__15(lean_object* v_00_u03b1_3126_, lean_object* v_ref_3127_, lean_object* v___y_3128_, lean_object* v___y_3129_, lean_object* v___y_3130_, lean_object* v___y_3131_){
_start:
{
return l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00__private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_Elab_WF_nonPropHaveToLet_spec__3_spec__3_spec__11_spec__15___redArg(v_ref_3127_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00__private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_Elab_WF_nonPropHaveToLet_spec__3_spec__3_spec__11_spec__15___boxed(lean_object* v_00_u03b1_3135_, lean_object* v_ref_3136_, lean_object* v___y_3137_, lean_object* v___y_3138_, lean_object* v___y_3139_, lean_object* v___y_3140_, lean_object* v___y_3141_){
_start:
{
lean_object* v_res_3142_; 
{
struct lean_results_1 _res = l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00__private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_Elab_WF_nonPropHaveToLet_spec__3_spec__3_spec__11_spec__15(v_00_u03b1_3135_, v_ref_3136_, v___y_3137_, v___y_3138_, v___y_3139_, v___y_3140_);
v_res_3142_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3142_, 0, _res.v0);
}
lean_dec(v___y_3140_);
lean_dec_ref(v___y_3139_);
lean_dec(v___y_3138_);
lean_dec_ref(v___y_3137_);
return v_res_3142_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00__private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_Elab_WF_nonPropHaveToLet_spec__3_spec__3_spec__11(lean_object* v_00_u03b1_3143_, lean_object* v_x_3144_, lean_object* v___y_3145_, lean_object* v___y_3146_, lean_object* v___y_3147_, lean_object* v___y_3148_, lean_object* v___y_3149_){
_start:
{
return l_Lean_Meta_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00__private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_Elab_WF_nonPropHaveToLet_spec__3_spec__3_spec__11___redArg(v_x_3144_, v___y_3145_, v___y_3146_, v___y_3147_, v___y_3148_, v___y_3149_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00__private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_Elab_WF_nonPropHaveToLet_spec__3_spec__3_spec__11___boxed(lean_object* v_00_u03b1_3153_, lean_object* v_x_3154_, lean_object* v___y_3155_, lean_object* v___y_3156_, lean_object* v___y_3157_, lean_object* v___y_3158_, lean_object* v___y_3159_, lean_object* v___y_3160_){
_start:
{
lean_object* v_res_3161_; 
{
struct lean_results_1 _res = l_Lean_Meta_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00__private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_Elab_WF_nonPropHaveToLet_spec__3_spec__3_spec__11(v_00_u03b1_3153_, v_x_3154_, v___y_3155_, v___y_3156_, v___y_3157_, v___y_3158_, v___y_3159_);
v_res_3161_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3161_, 0, _res.v0);
}
lean_dec(v___y_3159_);
lean_dec_ref(v___y_3158_);
lean_dec(v___y_3157_);
lean_dec_ref(v___y_3156_);
lean_dec(v___y_3155_);
return v_res_3161_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00__private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_Elab_WF_nonPropHaveToLet_spec__3_spec__3_spec__12(lean_object* v_00_u03b2_3162_, lean_object* v_m_3163_, lean_object* v_a_3164_, lean_object* v_b_3165_){
_start:
{
lean_object* v___x_3166_; 
v___x_3166_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00__private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_Elab_WF_nonPropHaveToLet_spec__3_spec__3_spec__12___redArg(v_m_3163_, v_a_3164_, v_b_3165_);
return v___x_3166_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00__private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_Elab_WF_nonPropHaveToLet_spec__3_spec__3_spec__4_spec__5(lean_object* v_00_u03b2_3167_, lean_object* v_a_3168_, lean_object* v_x_3169_){
_start:
{
lean_object* v___x_3170_; 
v___x_3170_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00__private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_Elab_WF_nonPropHaveToLet_spec__3_spec__3_spec__4_spec__5___redArg(v_a_3168_, v_x_3169_);
return v___x_3170_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00__private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_Elab_WF_nonPropHaveToLet_spec__3_spec__3_spec__4_spec__5___boxed(lean_object* v_00_u03b2_3171_, lean_object* v_a_3172_, lean_object* v_x_3173_){
_start:
{
lean_object* v_res_3174_; 
v_res_3174_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00__private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_Elab_WF_nonPropHaveToLet_spec__3_spec__3_spec__4_spec__5(v_00_u03b2_3171_, v_a_3172_, v_x_3173_);
lean_dec(v_x_3173_);
lean_dec_ref(v_a_3172_);
return v_res_3174_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00__private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_Elab_WF_nonPropHaveToLet_spec__3_spec__3_spec__12_spec__17(lean_object* v_00_u03b2_3175_, lean_object* v_a_3176_, lean_object* v_x_3177_){
_start:
{
uint8_t v___x_3178_; 
v___x_3178_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00__private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_Elab_WF_nonPropHaveToLet_spec__3_spec__3_spec__12_spec__17___redArg(v_a_3176_, v_x_3177_);
return v___x_3178_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00__private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_Elab_WF_nonPropHaveToLet_spec__3_spec__3_spec__12_spec__17___boxed(lean_object* v_00_u03b2_3179_, lean_object* v_a_3180_, lean_object* v_x_3181_){
_start:
{
uint8_t v_res_3182_; lean_object* v_r_3183_; 
v_res_3182_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00__private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_Elab_WF_nonPropHaveToLet_spec__3_spec__3_spec__12_spec__17(v_00_u03b2_3179_, v_a_3180_, v_x_3181_);
lean_dec(v_x_3181_);
lean_dec_ref(v_a_3180_);
v_r_3183_ = lean_box(v_res_3182_);
return v_r_3183_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00__private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_Elab_WF_nonPropHaveToLet_spec__3_spec__3_spec__12_spec__18(lean_object* v_00_u03b2_3184_, lean_object* v_data_3185_){
_start:
{
lean_object* v___x_3186_; 
v___x_3186_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00__private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_Elab_WF_nonPropHaveToLet_spec__3_spec__3_spec__12_spec__18___redArg(v_data_3185_);
return v___x_3186_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00__private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_Elab_WF_nonPropHaveToLet_spec__3_spec__3_spec__12_spec__19(lean_object* v_00_u03b2_3187_, lean_object* v_a_3188_, lean_object* v_b_3189_, lean_object* v_x_3190_){
_start:
{
lean_object* v___x_3191_; 
v___x_3191_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00__private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_Elab_WF_nonPropHaveToLet_spec__3_spec__3_spec__12_spec__19___redArg(v_a_3188_, v_b_3189_, v_x_3190_);
return v___x_3191_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00__private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_Elab_WF_nonPropHaveToLet_spec__3_spec__3_spec__12_spec__18_spec__19(lean_object* v_00_u03b2_3192_, lean_object* v_i_3193_, lean_object* v_source_3194_, lean_object* v_target_3195_){
_start:
{
lean_object* v___x_3196_; 
v___x_3196_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00__private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_Elab_WF_nonPropHaveToLet_spec__3_spec__3_spec__12_spec__18_spec__19___redArg(v_i_3193_, v_source_3194_, v_target_3195_);
return v___x_3196_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00__private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_Elab_WF_nonPropHaveToLet_spec__3_spec__3_spec__12_spec__18_spec__19_spec__20(lean_object* v_00_u03b2_3197_, lean_object* v_x_3198_, lean_object* v_x_3199_){
_start:
{
lean_object* v___x_3200_; 
v___x_3200_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00__private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_Elab_WF_nonPropHaveToLet_spec__3_spec__3_spec__12_spec__18_spec__19_spec__20___redArg(v_x_3198_, v_x_3199_);
return v___x_3200_;
}
}
LEAN_EXPORT uint8_t l_Lean_Option_get___at___00Lean_Elab_WF_preprocess_spec__0(lean_object* v_opts_3201_, lean_object* v_opt_3202_){
_start:
{
lean_object* v_name_3203_; lean_object* v_defValue_3204_; lean_object* v_map_3205_; lean_object* v___x_3206_; 
v_name_3203_ = lean_ctor_get(v_opt_3202_, 0);
v_defValue_3204_ = lean_ctor_get(v_opt_3202_, 1);
v_map_3205_ = lean_ctor_get(v_opts_3201_, 0);
v___x_3206_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(v_map_3205_, v_name_3203_);
if (!lean_is_scalar(v___x_3206_))
{
lean_object* v_val_3208_; 
v_val_3208_ = lean_ctor_get(v___x_3206_, 0);
lean_inc(v_val_3208_);
lean_dec_ref_known(v___x_3206_, 1);
if (lean_obj_tag(v_val_3208_) == 1)
{
uint8_t v_v_3209_; 
v_v_3209_ = lean_ctor_get_uint8(v_val_3208_, 0);
lean_dec_ref_known(v_val_3208_, 0);
return v_v_3209_;
}
else
{
uint8_t v___x_3210_; 
lean_dec(v_val_3208_);
v___x_3210_ = lean_unbox(v_defValue_3204_);
return v___x_3210_;
}
}
else
{
uint8_t v___x_3207_; 
v___x_3207_ = lean_unbox(v_defValue_3204_);
return v___x_3207_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00Lean_Elab_WF_preprocess_spec__0___boxed(lean_object* v_opts_3211_, lean_object* v_opt_3212_){
_start:
{
uint8_t v_res_3213_; lean_object* v_r_3214_; 
v_res_3213_ = l_Lean_Option_get___at___00Lean_Elab_WF_preprocess_spec__0(v_opts_3211_, v_opt_3212_);
lean_dec_ref(v_opt_3212_);
lean_dec_ref(v_opts_3211_);
v_r_3214_ = lean_box(v_res_3213_);
return v_r_3214_;
}
}
static lean_object* _init_l_Lean_PersistentHashMap_empty___at___00Lean_Elab_WF_preprocess_spec__2___redArg___closed__0(void){
_start:
{
lean_object* v___x_3215_; lean_object* v___x_3216_; 
v___x_3215_ = lean_obj_once(&l___private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_Elab_WF_getSimpContext___redArg___closed__2, &l___private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_Elab_WF_getSimpContext___redArg___closed__2_once, _init_l___private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_Elab_WF_getSimpContext___redArg___closed__2);
v___x_3216_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3216_, 0, v___x_3215_);
return v___x_3216_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_Elab_WF_preprocess_spec__2___redArg(){
_start:
{
lean_object* v___x_3218_; 
v___x_3218_ = lean_obj_once(&l_Lean_PersistentHashMap_empty___at___00Lean_Elab_WF_preprocess_spec__2___redArg___closed__0, &l_Lean_PersistentHashMap_empty___at___00Lean_Elab_WF_preprocess_spec__2___redArg___closed__0_once, _init_l_Lean_PersistentHashMap_empty___at___00Lean_Elab_WF_preprocess_spec__2___redArg___closed__0);
return v___x_3218_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_Elab_WF_preprocess_spec__2___redArg___boxed(lean_object* v___dummy_3219_){
_start:
{
lean_object* v_res_3220_; 
v_res_3220_ = l_Lean_PersistentHashMap_empty___at___00Lean_Elab_WF_preprocess_spec__2___redArg();
return v_res_3220_;
}
}
static lean_object* _init_l_Lean_PersistentHashMap_empty___at___00Lean_Elab_WF_preprocess_spec__2___closed__0(void){
_start:
{
lean_object* v___x_3221_; 
v___x_3221_ = l_Lean_PersistentHashMap_empty___at___00Lean_Elab_WF_preprocess_spec__2___redArg();
return v___x_3221_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_Elab_WF_preprocess_spec__2(lean_object* v_00_u03b2_3222_){
_start:
{
lean_object* v___x_3223_; 
v___x_3223_ = lean_obj_once(&l_Lean_PersistentHashMap_empty___at___00Lean_Elab_WF_preprocess_spec__2___closed__0, &l_Lean_PersistentHashMap_empty___at___00Lean_Elab_WF_preprocess_spec__2___closed__0_once, _init_l_Lean_PersistentHashMap_empty___at___00Lean_Elab_WF_preprocess_spec__2___closed__0);
return v___x_3223_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_lambdaTelescope___at___00Lean_Elab_WF_preprocess_spec__5___redArg(lean_object* v_e_3224_, lean_object* v_k_3225_, uint8_t v_cleanupAnnotations_3226_, lean_object* v___y_3227_, lean_object* v___y_3228_, lean_object* v___y_3229_, lean_object* v___y_3230_){
_start:
{
lean_object* v___f_3232_; uint8_t v___x_3233_; uint8_t v___x_3234_; lean_object* v___x_3235_; lean_object* v___y_3236_; uint8_t v___y_3237_; 
v___f_3232_ = lean_alloc_closure((void*)(l_Lean_Meta_letBoundedTelescope___at___00__private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_Elab_WF_processParamLet_spec__1___redArg___lam__0___boxed), 8, 1);
lean_closure_set(v___f_3232_, 0, v_k_3225_);
v___x_3233_ = 1;
v___x_3234_ = 0;
v___x_3235_ = lean_box(0);
{
struct lean_results_1 _res = l___private_Lean_Meta_Basic_0__Lean_Meta_lambdaTelescopeImp(lean_box(0), v_e_3224_, v___x_3233_, v___x_3234_, v___x_3233_, v___x_3234_, v___x_3235_, v___f_3232_, v_cleanupAnnotations_3226_, v___y_3227_, v___y_3228_, v___y_3229_, v___y_3230_);
v___y_3236_ = _res.v0;
v___y_3237_ = _res.v1;
}
if (v___y_3237_ == 0)
{
uint8_t v_tag_3238_; 
v_tag_3238_ = 0;
struct lean_results_1 _res = {v___y_3236_, v_tag_3238_};
return _res;
}
else
{
uint8_t v_tag_3239_; 
v_tag_3239_ = 1;
struct lean_results_1 _res = {v___y_3236_, v_tag_3239_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_lambdaTelescope___at___00Lean_Elab_WF_preprocess_spec__5___redArg___boxed(lean_object* v_e_3240_, lean_object* v_k_3241_, lean_object* v_cleanupAnnotations_3242_, lean_object* v___y_3243_, lean_object* v___y_3244_, lean_object* v___y_3245_, lean_object* v___y_3246_, lean_object* v___y_3247_){
_start:
{
uint8_t v_cleanupAnnotations_boxed_3248_; lean_object* v_res_3249_; 
v_cleanupAnnotations_boxed_3248_ = lean_unbox(v_cleanupAnnotations_3242_);
{
struct lean_results_1 _res = l_Lean_Meta_lambdaTelescope___at___00Lean_Elab_WF_preprocess_spec__5___redArg(v_e_3240_, v_k_3241_, v_cleanupAnnotations_boxed_3248_, v___y_3243_, v___y_3244_, v___y_3245_, v___y_3246_);
v_res_3249_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3249_, 0, _res.v0);
}
lean_dec(v___y_3246_);
lean_dec_ref(v___y_3245_);
lean_dec(v___y_3244_);
lean_dec_ref(v___y_3243_);
return v_res_3249_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_lambdaTelescope___at___00Lean_Elab_WF_preprocess_spec__5(lean_object* v_00_u03b1_3250_, lean_object* v_e_3251_, lean_object* v_k_3252_, uint8_t v_cleanupAnnotations_3253_, lean_object* v___y_3254_, lean_object* v___y_3255_, lean_object* v___y_3256_, lean_object* v___y_3257_){
_start:
{
return l_Lean_Meta_lambdaTelescope___at___00Lean_Elab_WF_preprocess_spec__5___redArg(v_e_3251_, v_k_3252_, v_cleanupAnnotations_3253_, v___y_3254_, v___y_3255_, v___y_3256_, v___y_3257_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_lambdaTelescope___at___00Lean_Elab_WF_preprocess_spec__5___boxed(lean_object* v_00_u03b1_3261_, lean_object* v_e_3262_, lean_object* v_k_3263_, lean_object* v_cleanupAnnotations_3264_, lean_object* v___y_3265_, lean_object* v___y_3266_, lean_object* v___y_3267_, lean_object* v___y_3268_, lean_object* v___y_3269_){
_start:
{
uint8_t v_cleanupAnnotations_boxed_3270_; lean_object* v_res_3271_; 
v_cleanupAnnotations_boxed_3270_ = lean_unbox(v_cleanupAnnotations_3264_);
{
struct lean_results_1 _res = l_Lean_Meta_lambdaTelescope___at___00Lean_Elab_WF_preprocess_spec__5(v_00_u03b1_3261_, v_e_3262_, v_k_3263_, v_cleanupAnnotations_boxed_3270_, v___y_3265_, v___y_3266_, v___y_3267_, v___y_3268_);
v_res_3271_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3271_, 0, _res.v0);
}
lean_dec(v___y_3268_);
lean_dec_ref(v___y_3267_);
lean_dec(v___y_3266_);
lean_dec_ref(v___y_3265_);
return v_res_3271_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_WF_preprocess___lam__0(lean_object* v_e_3272_, lean_object* v___y_3273_, lean_object* v___y_3274_, lean_object* v___y_3275_, lean_object* v___y_3276_){
_start:
{
lean_object* v_f_3282_; lean_object* v_as_3283_; lean_object* v___x_3297_; uint8_t v___x_3298_; 
v___x_3297_ = l_Lean_Expr_getAppFn(v_e_3272_);
v___x_3298_ = l_Lean_Expr_isApp(v_e_3272_);
if (v___x_3298_ == 0)
{
lean_object* v___x_3299_; 
v___x_3299_ = ((lean_object*)(l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00__private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_Elab_WF_nonPropHaveToLet_spec__3_spec__3___lam__1___closed__0));
v_f_3282_ = v___x_3297_;
v_as_3283_ = v___x_3299_;
goto v___jp_3281_;
}
else
{
lean_object* v___x_3300_; lean_object* v___x_3301_; 
v___x_3300_ = l_Lean_Expr_getAppNumArgs(v_e_3272_);
v___x_3301_ = l___private_Lean_Expr_0__Lean_Expr_getAppArgsAux(v___x_3300_, v_e_3272_);
lean_dec(v___x_3300_);
v_f_3282_ = v___x_3297_;
v_as_3283_ = v___x_3301_;
goto v___jp_3281_;
}
v___jp_3278_:
{
lean_object* v___x_3279_; uint8_t v_tag_3280_; 
v___x_3279_ = ((lean_object*)(l_Lean_Elab_WF_paramProj___closed__0));
v_tag_3280_ = 0;
struct lean_results_1 _res = {v___x_3279_, v_tag_3280_};
return _res;
}
v___jp_3281_:
{
lean_object* v___x_3284_; uint8_t v___x_3285_; 
v___x_3284_ = ((lean_object*)(l_Lean_Elab_WF_isWfParam_x3f___closed__1));
v___x_3285_ = l_Lean_Expr_isConstOf(v_f_3282_, v___x_3284_);
lean_dec_ref(v_f_3282_);
if (v___x_3285_ == 0)
{
lean_dec_ref(v_as_3283_);
goto v___jp_3278_;
}
else
{
lean_object* v___x_3286_; lean_object* v___x_3287_; uint8_t v___x_3288_; 
v___x_3286_ = lean_unsigned_to_nat(2u);
v___x_3287_ = lean_array_get_size(v_as_3283_);
v___x_3288_ = lean_nat_dec_le(v___x_3286_, v___x_3287_);
if (v___x_3288_ == 0)
{
lean_dec_ref(v_as_3283_);
goto v___jp_3278_;
}
else
{
lean_object* v___x_3289_; lean_object* v___x_3290_; lean_object* v___x_3291_; lean_object* v___x_3292_; lean_object* v___x_3293_; lean_object* v___x_3294_; lean_object* v___x_3295_; uint8_t v_tag_3296_; 
v___x_3289_ = lean_unsigned_to_nat(1u);
v___x_3290_ = lean_array_fget(v_as_3283_, v___x_3289_);
v___x_3291_ = l_Array_toSubarray___redArg(v_as_3283_, v___x_3286_, v___x_3287_);
v___x_3292_ = l_Subarray_copy___redArg(v___x_3291_);
v___x_3293_ = l_Lean_mkAppN(v___x_3290_, v___x_3292_);
lean_dec_ref(v___x_3292_);
v___x_3294_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3294_, 0, v___x_3293_);
v___x_3295_ = lean_alloc_ctor(2, 1, 0);
lean_ctor_set(v___x_3295_, 0, v___x_3294_);
v_tag_3296_ = 0;
struct lean_results_1 _res = {v___x_3295_, v_tag_3296_};
return _res;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_WF_preprocess___lam__0___boxed(lean_object* v_e_3302_, lean_object* v___y_3303_, lean_object* v___y_3304_, lean_object* v___y_3305_, lean_object* v___y_3306_, lean_object* v___y_3307_){
_start:
{
lean_object* v_res_3308_; 
{
struct lean_results_1 _res = l_Lean_Elab_WF_preprocess___lam__0(v_e_3302_, v___y_3303_, v___y_3304_, v___y_3305_, v___y_3306_);
v_res_3308_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3308_, 0, _res.v0);
}
lean_dec(v___y_3306_);
lean_dec_ref(v___y_3305_);
lean_dec(v___y_3304_);
lean_dec_ref(v___y_3303_);
lean_dec_ref(v_e_3302_);
return v_res_3308_;
}
}
static lean_object* _init_l_Lean_throwInterruptException___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Elab_WF_preprocess_spec__3_spec__3_spec__7_spec__10___redArg___closed__0(void){
_start:
{
lean_object* v___x_3309_; lean_object* v___x_3310_; lean_object* v___x_3311_; 
v___x_3309_ = lean_box(0);
v___x_3310_ = l_Lean_interruptExceptionId;
v___x_3311_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3311_, 0, v___x_3310_);
lean_ctor_set(v___x_3311_, 1, v___x_3309_);
return v___x_3311_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwInterruptException___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Elab_WF_preprocess_spec__3_spec__3_spec__7_spec__10___redArg(){
_start:
{
lean_object* v___x_3313_; uint8_t v_tag_3314_; 
v___x_3313_ = lean_obj_once(&l_Lean_throwInterruptException___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Elab_WF_preprocess_spec__3_spec__3_spec__7_spec__10___redArg___closed__0, &l_Lean_throwInterruptException___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Elab_WF_preprocess_spec__3_spec__3_spec__7_spec__10___redArg___closed__0_once, _init_l_Lean_throwInterruptException___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Elab_WF_preprocess_spec__3_spec__3_spec__7_spec__10___redArg___closed__0);
v_tag_3314_ = 1;
struct lean_results_1 _res = {v___x_3313_, v_tag_3314_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_throwInterruptException___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Elab_WF_preprocess_spec__3_spec__3_spec__7_spec__10___redArg___boxed(lean_object* v___y_3315_){
_start:
{
lean_object* v_res_3316_; 
{
struct lean_results_1 _res = l_Lean_throwInterruptException___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Elab_WF_preprocess_spec__3_spec__3_spec__7_spec__10___redArg();
v_res_3316_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3316_, 0, _res.v0);
}
return v_res_3316_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwMaxRecDepthAt___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Elab_WF_preprocess_spec__3_spec__3_spec__7_spec__9___redArg(lean_object* v_ref_3317_){
_start:
{
lean_object* v___x_3319_; lean_object* v___x_3320_; uint8_t v_tag_3321_; 
v___x_3319_ = lean_obj_once(&l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00__private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_Elab_WF_nonPropHaveToLet_spec__3_spec__3_spec__11_spec__15___redArg___closed__5, &l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00__private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_Elab_WF_nonPropHaveToLet_spec__3_spec__3_spec__11_spec__15___redArg___closed__5_once, _init_l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00__private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_Elab_WF_nonPropHaveToLet_spec__3_spec__3_spec__11_spec__15___redArg___closed__5);
v___x_3320_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3320_, 0, v_ref_3317_);
lean_ctor_set(v___x_3320_, 1, v___x_3319_);
v_tag_3321_ = 1;
struct lean_results_1 _res = {v___x_3320_, v_tag_3321_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_throwMaxRecDepthAt___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Elab_WF_preprocess_spec__3_spec__3_spec__7_spec__9___redArg___boxed(lean_object* v_ref_3322_, lean_object* v___y_3323_){
_start:
{
lean_object* v_res_3324_; 
{
struct lean_results_1 _res = l_Lean_throwMaxRecDepthAt___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Elab_WF_preprocess_spec__3_spec__3_spec__7_spec__9___redArg(v_ref_3322_);
v_res_3324_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3324_, 0, _res.v0);
}
return v_res_3324_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Elab_WF_preprocess_spec__3_spec__3_spec__7___redArg(lean_object* v_x_3325_, lean_object* v___y_3326_, lean_object* v___y_3327_, lean_object* v___y_3328_, lean_object* v___y_3329_, lean_object* v___y_3330_){
_start:
{
lean_object* v___y_3333_; uint16_t v___y_3337_; lean_object* v___y_3338_; uint8_t v___y_3339_; uint8_t v___y_3340_; uint8_t v___y_3341_; lean_object* v___y_3342_; lean_object* v___y_3343_; lean_object* v_toCold_3348_; lean_object* v_currRecDepth_3349_; lean_object* v_ref_3350_; uint16_t v_optionFlags_3351_; uint8_t v_suppressElabErrors_3352_; uint8_t v_checkDeprecated_3353_; uint8_t v_isRecordingDeps_3354_; lean_object* v_maxRecDepth_3355_; lean_object* v_cancelTk_x3f_3356_; 
v_toCold_3348_ = lean_ctor_get(v___y_3329_, 0);
v_currRecDepth_3349_ = lean_ctor_get(v___y_3329_, 1);
v_ref_3350_ = lean_ctor_get(v___y_3329_, 2);
v_optionFlags_3351_ = lean_ctor_get_uint16(v___y_3329_, sizeof(void*)*3);
v_suppressElabErrors_3352_ = lean_ctor_get_uint8(v___y_3329_, sizeof(void*)*3 + 2);
v_checkDeprecated_3353_ = lean_ctor_get_uint8(v___y_3329_, sizeof(void*)*3 + 3);
v_isRecordingDeps_3354_ = lean_ctor_get_uint8(v___y_3329_, sizeof(void*)*3 + 4);
v_maxRecDepth_3355_ = lean_ctor_get(v_toCold_3348_, 3);
v_cancelTk_x3f_3356_ = lean_ctor_get(v_toCold_3348_, 10);
if (lean_obj_tag(v_cancelTk_x3f_3356_) == 1)
{
lean_object* v_val_3362_; uint8_t v___x_3363_; 
v_val_3362_ = lean_ctor_get(v_cancelTk_x3f_3356_, 0);
v___x_3363_ = l_IO_CancelToken_isSet(v_val_3362_);
if (v___x_3363_ == 0)
{
goto v___jp_3357_;
}
else
{
lean_object* v___y_3364_; uint8_t v___y_3365_; uint8_t v_tag_3366_; 
lean_dec_ref(v_x_3325_);
{
struct lean_results_1 _res = l_Lean_throwInterruptException___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Elab_WF_preprocess_spec__3_spec__3_spec__7_spec__10___redArg();
v___y_3364_ = _res.v0;
v___y_3365_ = _res.v1;
}
v_tag_3366_ = 1;
struct lean_results_1 _res = {v___y_3364_, v_tag_3366_};
return _res;
}
}
else
{
goto v___jp_3357_;
}
v___jp_3332_:
{
if (lean_ptr_tag(v___y_3333_) == 0)
{
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___y_3333_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___y_3333_);
lean_dec_ref(v___y_3333_);
return _res;
}
else
{
lean_object* v_a_3334_; uint8_t v_tag_3335_; 
v_a_3334_ = lean_ctor_get(v___y_3333_, 0);
lean_inc(v_a_3334_);
lean_dec_ref_known(v___y_3333_, 1);
v_tag_3335_ = 1;
struct lean_results_1 _res = {v_a_3334_, v_tag_3335_};
return _res;
}
}
v___jp_3336_:
{
lean_object* v___x_3344_; lean_object* v___x_3345_; lean_object* v___x_3346_; lean_object* v___x_3347_; 
v___x_3344_ = lean_unsigned_to_nat(1u);
v___x_3345_ = lean_nat_add(v___y_3343_, v___x_3344_);
lean_inc_ref(v___y_3338_);
v___x_3346_ = lean_alloc_ctor(0, 3, 5);
lean_ctor_set(v___x_3346_, 0, v___y_3338_);
lean_ctor_set(v___x_3346_, 1, v___x_3345_);
lean_ctor_set(v___x_3346_, 2, v___y_3342_);
lean_ctor_set_uint16(v___x_3346_, sizeof(void*)*3, v___y_3337_);
lean_ctor_set_uint8(v___x_3346_, sizeof(void*)*3 + 2, v___y_3340_);
lean_ctor_set_uint8(v___x_3346_, sizeof(void*)*3 + 3, v___y_3339_);
lean_ctor_set_uint8(v___x_3346_, sizeof(void*)*3 + 4, v___y_3341_);
lean_inc(v___y_3330_);
lean_inc(v___y_3328_);
lean_inc_ref(v___y_3327_);
lean_inc(v___y_3326_);
v___x_3347_ = lean_apply_6(v_x_3325_, v___y_3326_, v___y_3327_, v___y_3328_, v___x_3346_, v___y_3330_, lean_box(0));
v___y_3333_ = v___x_3347_;
goto v___jp_3332_;
}
v___jp_3357_:
{
lean_object* v___x_3358_; uint8_t v___x_3359_; 
v___x_3358_ = lean_unsigned_to_nat(0u);
v___x_3359_ = lean_nat_dec_eq(v_maxRecDepth_3355_, v___x_3358_);
if (v___x_3359_ == 0)
{
uint8_t v___x_3360_; 
v___x_3360_ = lean_nat_dec_eq(v_currRecDepth_3349_, v_maxRecDepth_3355_);
if (v___x_3360_ == 0)
{
lean_inc(v_ref_3350_);
v___y_3337_ = v_optionFlags_3351_;
v___y_3338_ = v_toCold_3348_;
v___y_3339_ = v_checkDeprecated_3353_;
v___y_3340_ = v_suppressElabErrors_3352_;
v___y_3341_ = v_isRecordingDeps_3354_;
v___y_3342_ = v_ref_3350_;
v___y_3343_ = v_currRecDepth_3349_;
goto v___jp_3336_;
}
else
{
lean_object* v___x_3361_; 
lean_dec_ref(v_x_3325_);
lean_inc(v_ref_3350_);
{
struct lean_results_1 _res = l_Lean_throwMaxRecDepthAt___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Elab_WF_preprocess_spec__3_spec__3_spec__7_spec__9___redArg(v_ref_3350_);
v___x_3361_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_3361_, 0, _res.v0);
}
v___y_3333_ = v___x_3361_;
goto v___jp_3332_;
}
}
else
{
lean_inc(v_ref_3350_);
v___y_3337_ = v_optionFlags_3351_;
v___y_3338_ = v_toCold_3348_;
v___y_3339_ = v_checkDeprecated_3353_;
v___y_3340_ = v_suppressElabErrors_3352_;
v___y_3341_ = v_isRecordingDeps_3354_;
v___y_3342_ = v_ref_3350_;
v___y_3343_ = v_currRecDepth_3349_;
goto v___jp_3336_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Elab_WF_preprocess_spec__3_spec__3_spec__7___redArg___boxed(lean_object* v_x_3367_, lean_object* v___y_3368_, lean_object* v___y_3369_, lean_object* v___y_3370_, lean_object* v___y_3371_, lean_object* v___y_3372_, lean_object* v___y_3373_){
_start:
{
lean_object* v_res_3374_; 
{
struct lean_results_1 _res = l_Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Elab_WF_preprocess_spec__3_spec__3_spec__7___redArg(v_x_3367_, v___y_3368_, v___y_3369_, v___y_3370_, v___y_3371_, v___y_3372_);
v_res_3374_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3374_, 0, _res.v0);
}
lean_dec(v___y_3372_);
lean_dec_ref(v___y_3371_);
lean_dec(v___y_3370_);
lean_dec_ref(v___y_3369_);
lean_dec(v___y_3368_);
return v_res_3374_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Elab_WF_preprocess_spec__3_spec__3_spec__6(lean_object* v_pre_3375_, lean_object* v_post_3376_, size_t v_sz_3377_, size_t v_i_3378_, lean_object* v_bs_3379_, lean_object* v___y_3380_, lean_object* v___y_3381_, lean_object* v___y_3382_, lean_object* v___y_3383_, lean_object* v___y_3384_){
_start:
{
uint8_t v___x_3386_; 
v___x_3386_ = lean_usize_dec_lt(v_i_3378_, v_sz_3377_);
if (v___x_3386_ == 0)
{
uint8_t v_tag_3387_; 
lean_dec_ref(v_post_3376_);
lean_dec_ref(v_pre_3375_);
v_tag_3387_ = 0;
struct lean_results_1 _res = {v_bs_3379_, v_tag_3387_};
return _res;
}
else
{
lean_object* v_v_3388_; lean_object* v___x_3389_; lean_object* v_bs_x27_3390_; lean_object* v___y_3391_; uint8_t v___y_3392_; 
v_v_3388_ = lean_array_uget(v_bs_3379_, v_i_3378_);
v___x_3389_ = lean_unsigned_to_nat(0u);
v_bs_x27_3390_ = lean_array_uset(v_bs_3379_, v_i_3378_, v___x_3389_);
lean_inc_ref(v_post_3376_);
lean_inc_ref(v_pre_3375_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Elab_WF_preprocess_spec__3_spec__3(v_pre_3375_, v_post_3376_, v_v_3388_, v___y_3380_, v___y_3381_, v___y_3382_, v___y_3383_, v___y_3384_);
v___y_3391_ = _res.v0;
v___y_3392_ = _res.v1;
}
if (v___y_3392_ == 0)
{
size_t v___x_3393_; size_t v___x_3394_; lean_object* v___x_3395_; 
v___x_3393_ = ((size_t)1ULL);
v___x_3394_ = lean_usize_add(v_i_3378_, v___x_3393_);
v___x_3395_ = lean_array_uset(v_bs_x27_3390_, v_i_3378_, v___y_3391_);
v_i_3378_ = v___x_3394_;
v_bs_3379_ = v___x_3395_;
goto _start;
}
else
{
uint8_t v_tag_3398_; 
lean_dec_ref(v_bs_x27_3390_);
lean_dec_ref(v_post_3376_);
lean_dec_ref(v_pre_3375_);
v_tag_3398_ = 1;
struct lean_results_1 _res = {v___y_3391_, v_tag_3398_};
return _res;
}
}
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Elab_WF_preprocess_spec__3_spec__3___lam__1(lean_object* v___x_3399_, lean_object* v_pre_3400_, lean_object* v_e_3401_, lean_object* v_post_3402_, lean_object* v___y_3403_, lean_object* v___y_3404_, lean_object* v___y_3405_, lean_object* v___y_3406_, lean_object* v___y_3407_){
_start:
{
lean_object* v___y_3409_; uint8_t v___y_3410_; 
{
struct lean_results_1 _res = l_Lean_Core_checkSystem(v___x_3399_, v___y_3406_, v___y_3407_);
v___y_3409_ = _res.v0;
v___y_3410_ = _res.v1;
}
if (v___y_3410_ == 0)
{
lean_object* v___x_3411_; 
lean_dec(v___y_3409_);
lean_inc_ref(v_pre_3400_);
lean_inc(v___y_3407_);
lean_inc_ref(v___y_3406_);
lean_inc(v___y_3405_);
lean_inc_ref(v___y_3404_);
lean_inc_ref(v_e_3401_);
v___x_3411_ = lean_apply_6(v_pre_3400_, v_e_3401_, v___y_3404_, v___y_3405_, v___y_3406_, v___y_3407_, lean_box(0));
if (lean_ptr_tag(v___x_3411_) == 0)
{
lean_object* v_a_3412_; lean_object* v___y_3414_; lean_object* v_f_3415_; lean_object* v_args_3416_; lean_object* v___y_3428_; 
v_a_3412_ = lean_ctor_get(v___x_3411_, 0);
lean_inc(v_a_3412_);
lean_dec_ref_known(v___x_3411_, 1);
switch(lean_obj_tag(v_a_3412_))
{
case 0:
{
lean_object* v_e_3544_; uint8_t v_tag_3545_; 
lean_dec_ref(v_post_3402_);
lean_dec_ref(v_e_3401_);
lean_dec_ref(v_pre_3400_);
v_e_3544_ = lean_ctor_get(v_a_3412_, 0);
lean_inc_ref(v_e_3544_);
lean_dec_ref_known(v_a_3412_, 1);
v_tag_3545_ = 0;
struct lean_results_1 _res = {v_e_3544_, v_tag_3545_};
return _res;
}
case 1:
{
lean_object* v_e_3546_; lean_object* v___y_3547_; uint8_t v___y_3548_; 
lean_dec_ref(v_e_3401_);
v_e_3546_ = lean_ctor_get(v_a_3412_, 0);
lean_inc_ref(v_e_3546_);
lean_dec_ref_known(v_a_3412_, 1);
lean_inc_ref(v_post_3402_);
lean_inc_ref(v_pre_3400_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Elab_WF_preprocess_spec__3_spec__3(v_pre_3400_, v_post_3402_, v_e_3546_, v___y_3403_, v___y_3404_, v___y_3405_, v___y_3406_, v___y_3407_);
v___y_3547_ = _res.v0;
v___y_3548_ = _res.v1;
}
if (v___y_3548_ == 0)
{
return l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit_visitPost___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Elab_WF_preprocess_spec__3_spec__3_spec__5(v_pre_3400_, v_post_3402_, v___y_3547_, v___y_3403_, v___y_3404_, v___y_3405_, v___y_3406_, v___y_3407_);
}
else
{
lean_dec_ref(v_post_3402_);
lean_dec_ref(v_pre_3400_);
struct lean_results_1 _res = {v___y_3547_, v___y_3548_};
return _res;
}
}
case 2:
{
lean_object* v_e_x3f_3551_; 
v_e_x3f_3551_ = lean_ctor_get(v_a_3412_, 0);
lean_inc(v_e_x3f_3551_);
lean_dec_ref_known(v_a_3412_, 1);
if (!lean_is_scalar(v_e_x3f_3551_))
{
lean_object* v_val_3552_; 
lean_dec_ref(v_e_3401_);
v_val_3552_ = lean_ctor_get(v_e_x3f_3551_, 0);
lean_inc(v_val_3552_);
lean_dec_ref_known(v_e_x3f_3551_, 1);
v___y_3428_ = v_val_3552_;
goto v___jp_3427_;
}
else
{
v___y_3428_ = v_e_3401_;
goto v___jp_3427_;
}
}
default: LEAN_UNREACHABLE();
}
v___jp_3413_:
{
lean_object* v___y_3417_; uint8_t v___y_3418_; 
lean_inc_ref(v_post_3402_);
lean_inc_ref(v_pre_3400_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Elab_WF_preprocess_spec__3_spec__3(v_pre_3400_, v_post_3402_, v_f_3415_, v___y_3403_, v___y_3404_, v___y_3405_, v___y_3406_, v___y_3407_);
v___y_3417_ = _res.v0;
v___y_3418_ = _res.v1;
}
if (v___y_3418_ == 0)
{
size_t v_sz_3419_; size_t v___x_3420_; lean_object* v___y_3421_; uint8_t v___y_3422_; 
v_sz_3419_ = lean_array_size(v_args_3416_);
v___x_3420_ = ((size_t)0ULL);
lean_inc_ref(v_post_3402_);
lean_inc_ref(v_pre_3400_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Elab_WF_preprocess_spec__3_spec__3_spec__6(v_pre_3400_, v_post_3402_, v_sz_3419_, v___x_3420_, v_args_3416_, v___y_3403_, v___y_3404_, v___y_3405_, v___y_3406_, v___y_3407_);
v___y_3421_ = _res.v0;
v___y_3422_ = _res.v1;
}
if (v___y_3422_ == 0)
{
lean_object* v___x_3423_; 
v___x_3423_ = l_Lean_Expr_updateAppN(v___y_3414_, v___y_3417_, v___y_3421_);
lean_dec(v___y_3421_);
lean_dec_ref(v___y_3414_);
return l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit_visitPost___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Elab_WF_preprocess_spec__3_spec__3_spec__5(v_pre_3400_, v_post_3402_, v___x_3423_, v___y_3403_, v___y_3404_, v___y_3405_, v___y_3406_, v___y_3407_);
}
else
{
uint8_t v_tag_3426_; 
lean_dec(v___y_3417_);
lean_dec_ref(v___y_3414_);
lean_dec_ref(v_post_3402_);
lean_dec_ref(v_pre_3400_);
v_tag_3426_ = 1;
struct lean_results_1 _res = {v___y_3421_, v_tag_3426_};
return _res;
}
}
else
{
lean_dec_ref(v_args_3416_);
lean_dec_ref(v___y_3414_);
lean_dec_ref(v_post_3402_);
lean_dec_ref(v_pre_3400_);
struct lean_results_1 _res = {v___y_3417_, v___y_3418_};
return _res;
}
}
v___jp_3427_:
{
switch(lean_ptr_tag(v___y_3428_))
{
case 7:
{
lean_object* v_binderName_3429_; lean_object* v_binderType_3430_; lean_object* v_body_3431_; uint8_t v_binderInfo_3432_; lean_object* v___y_3433_; uint8_t v___y_3434_; 
v_binderName_3429_ = lean_ctor_get(v___y_3428_, 0);
v_binderType_3430_ = lean_ctor_get(v___y_3428_, 1);
v_body_3431_ = lean_ctor_get(v___y_3428_, 2);
v_binderInfo_3432_ = lean_ctor_get_uint8(v___y_3428_, sizeof(void*)*3 + 8);
lean_inc_ref(v_binderType_3430_);
lean_inc_ref(v_post_3402_);
lean_inc_ref(v_pre_3400_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Elab_WF_preprocess_spec__3_spec__3(v_pre_3400_, v_post_3402_, v_binderType_3430_, v___y_3403_, v___y_3404_, v___y_3405_, v___y_3406_, v___y_3407_);
v___y_3433_ = _res.v0;
v___y_3434_ = _res.v1;
}
if (v___y_3434_ == 0)
{
lean_object* v___y_3435_; uint8_t v___y_3436_; 
lean_inc_ref(v_body_3431_);
lean_inc_ref(v_post_3402_);
lean_inc_ref(v_pre_3400_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Elab_WF_preprocess_spec__3_spec__3(v_pre_3400_, v_post_3402_, v_body_3431_, v___y_3403_, v___y_3404_, v___y_3405_, v___y_3406_, v___y_3407_);
v___y_3435_ = _res.v0;
v___y_3436_ = _res.v1;
}
if (v___y_3436_ == 0)
{
size_t v___x_3437_; size_t v___x_3438_; uint8_t v___x_3439_; 
v___x_3437_ = lean_ptr_addr(v_binderType_3430_);
v___x_3438_ = lean_ptr_addr(v___y_3433_);
v___x_3439_ = lean_usize_dec_eq(v___x_3437_, v___x_3438_);
if (v___x_3439_ == 0)
{
lean_object* v___x_3440_; 
lean_inc(v_binderName_3429_);
lean_dec_ref_known(v___y_3428_, 3);
v___x_3440_ = l_Lean_Expr_forallE___override(v_binderName_3429_, v___y_3433_, v___y_3435_, v_binderInfo_3432_);
return l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit_visitPost___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Elab_WF_preprocess_spec__3_spec__3_spec__5(v_pre_3400_, v_post_3402_, v___x_3440_, v___y_3403_, v___y_3404_, v___y_3405_, v___y_3406_, v___y_3407_);
}
else
{
size_t v___x_3443_; size_t v___x_3444_; uint8_t v___x_3445_; 
v___x_3443_ = lean_ptr_addr(v_body_3431_);
v___x_3444_ = lean_ptr_addr(v___y_3435_);
v___x_3445_ = lean_usize_dec_eq(v___x_3443_, v___x_3444_);
if (v___x_3445_ == 0)
{
lean_object* v___x_3446_; 
lean_inc(v_binderName_3429_);
lean_dec_ref_known(v___y_3428_, 3);
v___x_3446_ = l_Lean_Expr_forallE___override(v_binderName_3429_, v___y_3433_, v___y_3435_, v_binderInfo_3432_);
return l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit_visitPost___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Elab_WF_preprocess_spec__3_spec__3_spec__5(v_pre_3400_, v_post_3402_, v___x_3446_, v___y_3403_, v___y_3404_, v___y_3405_, v___y_3406_, v___y_3407_);
}
else
{
uint8_t v___x_3449_; 
v___x_3449_ = l_Lean_instBEqBinderInfo_beq(v_binderInfo_3432_, v_binderInfo_3432_);
if (v___x_3449_ == 0)
{
lean_object* v___x_3450_; 
lean_inc(v_binderName_3429_);
lean_dec_ref_known(v___y_3428_, 3);
v___x_3450_ = l_Lean_Expr_forallE___override(v_binderName_3429_, v___y_3433_, v___y_3435_, v_binderInfo_3432_);
return l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit_visitPost___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Elab_WF_preprocess_spec__3_spec__3_spec__5(v_pre_3400_, v_post_3402_, v___x_3450_, v___y_3403_, v___y_3404_, v___y_3405_, v___y_3406_, v___y_3407_);
}
else
{
lean_dec(v___y_3435_);
lean_dec(v___y_3433_);
return l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit_visitPost___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Elab_WF_preprocess_spec__3_spec__3_spec__5(v_pre_3400_, v_post_3402_, v___y_3428_, v___y_3403_, v___y_3404_, v___y_3405_, v___y_3406_, v___y_3407_);
}
}
}
}
else
{
lean_dec(v___y_3433_);
lean_dec_ref_known(v___y_3428_, 3);
lean_dec_ref(v_post_3402_);
lean_dec_ref(v_pre_3400_);
struct lean_results_1 _res = {v___y_3435_, v___y_3436_};
return _res;
}
}
else
{
lean_dec_ref_known(v___y_3428_, 3);
lean_dec_ref(v_post_3402_);
lean_dec_ref(v_pre_3400_);
struct lean_results_1 _res = {v___y_3433_, v___y_3434_};
return _res;
}
}
case 6:
{
lean_object* v_binderName_3455_; lean_object* v_binderType_3456_; lean_object* v_body_3457_; uint8_t v_binderInfo_3458_; lean_object* v___y_3459_; uint8_t v___y_3460_; 
v_binderName_3455_ = lean_ctor_get(v___y_3428_, 0);
v_binderType_3456_ = lean_ctor_get(v___y_3428_, 1);
v_body_3457_ = lean_ctor_get(v___y_3428_, 2);
v_binderInfo_3458_ = lean_ctor_get_uint8(v___y_3428_, sizeof(void*)*3 + 8);
lean_inc_ref(v_binderType_3456_);
lean_inc_ref(v_post_3402_);
lean_inc_ref(v_pre_3400_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Elab_WF_preprocess_spec__3_spec__3(v_pre_3400_, v_post_3402_, v_binderType_3456_, v___y_3403_, v___y_3404_, v___y_3405_, v___y_3406_, v___y_3407_);
v___y_3459_ = _res.v0;
v___y_3460_ = _res.v1;
}
if (v___y_3460_ == 0)
{
lean_object* v___y_3461_; uint8_t v___y_3462_; 
lean_inc_ref(v_body_3457_);
lean_inc_ref(v_post_3402_);
lean_inc_ref(v_pre_3400_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Elab_WF_preprocess_spec__3_spec__3(v_pre_3400_, v_post_3402_, v_body_3457_, v___y_3403_, v___y_3404_, v___y_3405_, v___y_3406_, v___y_3407_);
v___y_3461_ = _res.v0;
v___y_3462_ = _res.v1;
}
if (v___y_3462_ == 0)
{
size_t v___x_3463_; size_t v___x_3464_; uint8_t v___x_3465_; 
v___x_3463_ = lean_ptr_addr(v_binderType_3456_);
v___x_3464_ = lean_ptr_addr(v___y_3459_);
v___x_3465_ = lean_usize_dec_eq(v___x_3463_, v___x_3464_);
if (v___x_3465_ == 0)
{
lean_object* v___x_3466_; 
lean_inc(v_binderName_3455_);
lean_dec_ref_known(v___y_3428_, 3);
v___x_3466_ = l_Lean_Expr_lam___override(v_binderName_3455_, v___y_3459_, v___y_3461_, v_binderInfo_3458_);
return l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit_visitPost___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Elab_WF_preprocess_spec__3_spec__3_spec__5(v_pre_3400_, v_post_3402_, v___x_3466_, v___y_3403_, v___y_3404_, v___y_3405_, v___y_3406_, v___y_3407_);
}
else
{
size_t v___x_3469_; size_t v___x_3470_; uint8_t v___x_3471_; 
v___x_3469_ = lean_ptr_addr(v_body_3457_);
v___x_3470_ = lean_ptr_addr(v___y_3461_);
v___x_3471_ = lean_usize_dec_eq(v___x_3469_, v___x_3470_);
if (v___x_3471_ == 0)
{
lean_object* v___x_3472_; 
lean_inc(v_binderName_3455_);
lean_dec_ref_known(v___y_3428_, 3);
v___x_3472_ = l_Lean_Expr_lam___override(v_binderName_3455_, v___y_3459_, v___y_3461_, v_binderInfo_3458_);
return l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit_visitPost___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Elab_WF_preprocess_spec__3_spec__3_spec__5(v_pre_3400_, v_post_3402_, v___x_3472_, v___y_3403_, v___y_3404_, v___y_3405_, v___y_3406_, v___y_3407_);
}
else
{
uint8_t v___x_3475_; 
v___x_3475_ = l_Lean_instBEqBinderInfo_beq(v_binderInfo_3458_, v_binderInfo_3458_);
if (v___x_3475_ == 0)
{
lean_object* v___x_3476_; 
lean_inc(v_binderName_3455_);
lean_dec_ref_known(v___y_3428_, 3);
v___x_3476_ = l_Lean_Expr_lam___override(v_binderName_3455_, v___y_3459_, v___y_3461_, v_binderInfo_3458_);
return l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit_visitPost___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Elab_WF_preprocess_spec__3_spec__3_spec__5(v_pre_3400_, v_post_3402_, v___x_3476_, v___y_3403_, v___y_3404_, v___y_3405_, v___y_3406_, v___y_3407_);
}
else
{
lean_dec(v___y_3461_);
lean_dec(v___y_3459_);
return l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit_visitPost___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Elab_WF_preprocess_spec__3_spec__3_spec__5(v_pre_3400_, v_post_3402_, v___y_3428_, v___y_3403_, v___y_3404_, v___y_3405_, v___y_3406_, v___y_3407_);
}
}
}
}
else
{
lean_dec(v___y_3459_);
lean_dec_ref_known(v___y_3428_, 3);
lean_dec_ref(v_post_3402_);
lean_dec_ref(v_pre_3400_);
struct lean_results_1 _res = {v___y_3461_, v___y_3462_};
return _res;
}
}
else
{
lean_dec_ref_known(v___y_3428_, 3);
lean_dec_ref(v_post_3402_);
lean_dec_ref(v_pre_3400_);
struct lean_results_1 _res = {v___y_3459_, v___y_3460_};
return _res;
}
}
case 8:
{
lean_object* v_declName_3481_; lean_object* v_type_3482_; lean_object* v_value_3483_; lean_object* v_body_3484_; uint8_t v_nondep_3485_; lean_object* v___y_3486_; uint8_t v___y_3487_; 
v_declName_3481_ = lean_ctor_get(v___y_3428_, 0);
v_type_3482_ = lean_ctor_get(v___y_3428_, 1);
v_value_3483_ = lean_ctor_get(v___y_3428_, 2);
v_body_3484_ = lean_ctor_get(v___y_3428_, 3);
v_nondep_3485_ = lean_ctor_get_uint8(v___y_3428_, sizeof(void*)*4 + 8);
lean_inc_ref(v_type_3482_);
lean_inc_ref(v_post_3402_);
lean_inc_ref(v_pre_3400_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Elab_WF_preprocess_spec__3_spec__3(v_pre_3400_, v_post_3402_, v_type_3482_, v___y_3403_, v___y_3404_, v___y_3405_, v___y_3406_, v___y_3407_);
v___y_3486_ = _res.v0;
v___y_3487_ = _res.v1;
}
if (v___y_3487_ == 0)
{
lean_object* v___y_3488_; uint8_t v___y_3489_; 
lean_inc_ref(v_value_3483_);
lean_inc_ref(v_post_3402_);
lean_inc_ref(v_pre_3400_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Elab_WF_preprocess_spec__3_spec__3(v_pre_3400_, v_post_3402_, v_value_3483_, v___y_3403_, v___y_3404_, v___y_3405_, v___y_3406_, v___y_3407_);
v___y_3488_ = _res.v0;
v___y_3489_ = _res.v1;
}
if (v___y_3489_ == 0)
{
lean_object* v___y_3490_; uint8_t v___y_3491_; 
lean_inc_ref(v_body_3484_);
lean_inc_ref(v_post_3402_);
lean_inc_ref(v_pre_3400_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Elab_WF_preprocess_spec__3_spec__3(v_pre_3400_, v_post_3402_, v_body_3484_, v___y_3403_, v___y_3404_, v___y_3405_, v___y_3406_, v___y_3407_);
v___y_3490_ = _res.v0;
v___y_3491_ = _res.v1;
}
if (v___y_3491_ == 0)
{
size_t v___x_3492_; size_t v___x_3493_; uint8_t v___x_3494_; 
v___x_3492_ = lean_ptr_addr(v_type_3482_);
v___x_3493_ = lean_ptr_addr(v___y_3486_);
v___x_3494_ = lean_usize_dec_eq(v___x_3492_, v___x_3493_);
if (v___x_3494_ == 0)
{
lean_object* v___x_3495_; 
lean_inc(v_declName_3481_);
lean_dec_ref_known(v___y_3428_, 4);
v___x_3495_ = l_Lean_Expr_letE___override(v_declName_3481_, v___y_3486_, v___y_3488_, v___y_3490_, v_nondep_3485_);
return l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit_visitPost___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Elab_WF_preprocess_spec__3_spec__3_spec__5(v_pre_3400_, v_post_3402_, v___x_3495_, v___y_3403_, v___y_3404_, v___y_3405_, v___y_3406_, v___y_3407_);
}
else
{
size_t v___x_3498_; size_t v___x_3499_; uint8_t v___x_3500_; 
v___x_3498_ = lean_ptr_addr(v_value_3483_);
v___x_3499_ = lean_ptr_addr(v___y_3488_);
v___x_3500_ = lean_usize_dec_eq(v___x_3498_, v___x_3499_);
if (v___x_3500_ == 0)
{
lean_object* v___x_3501_; 
lean_inc(v_declName_3481_);
lean_dec_ref_known(v___y_3428_, 4);
v___x_3501_ = l_Lean_Expr_letE___override(v_declName_3481_, v___y_3486_, v___y_3488_, v___y_3490_, v_nondep_3485_);
return l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit_visitPost___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Elab_WF_preprocess_spec__3_spec__3_spec__5(v_pre_3400_, v_post_3402_, v___x_3501_, v___y_3403_, v___y_3404_, v___y_3405_, v___y_3406_, v___y_3407_);
}
else
{
size_t v___x_3504_; size_t v___x_3505_; uint8_t v___x_3506_; 
v___x_3504_ = lean_ptr_addr(v_body_3484_);
v___x_3505_ = lean_ptr_addr(v___y_3490_);
v___x_3506_ = lean_usize_dec_eq(v___x_3504_, v___x_3505_);
if (v___x_3506_ == 0)
{
lean_object* v___x_3507_; 
lean_inc(v_declName_3481_);
lean_dec_ref_known(v___y_3428_, 4);
v___x_3507_ = l_Lean_Expr_letE___override(v_declName_3481_, v___y_3486_, v___y_3488_, v___y_3490_, v_nondep_3485_);
return l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit_visitPost___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Elab_WF_preprocess_spec__3_spec__3_spec__5(v_pre_3400_, v_post_3402_, v___x_3507_, v___y_3403_, v___y_3404_, v___y_3405_, v___y_3406_, v___y_3407_);
}
else
{
lean_dec(v___y_3490_);
lean_dec(v___y_3488_);
lean_dec(v___y_3486_);
return l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit_visitPost___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Elab_WF_preprocess_spec__3_spec__3_spec__5(v_pre_3400_, v_post_3402_, v___y_3428_, v___y_3403_, v___y_3404_, v___y_3405_, v___y_3406_, v___y_3407_);
}
}
}
}
else
{
lean_dec(v___y_3488_);
lean_dec(v___y_3486_);
lean_dec_ref_known(v___y_3428_, 4);
lean_dec_ref(v_post_3402_);
lean_dec_ref(v_pre_3400_);
struct lean_results_1 _res = {v___y_3490_, v___y_3491_};
return _res;
}
}
else
{
lean_dec(v___y_3486_);
lean_dec_ref_known(v___y_3428_, 4);
lean_dec_ref(v_post_3402_);
lean_dec_ref(v_pre_3400_);
struct lean_results_1 _res = {v___y_3488_, v___y_3489_};
return _res;
}
}
else
{
lean_dec_ref_known(v___y_3428_, 4);
lean_dec_ref(v_post_3402_);
lean_dec_ref(v_pre_3400_);
struct lean_results_1 _res = {v___y_3486_, v___y_3487_};
return _res;
}
}
case 5:
{
lean_object* v___x_3512_; uint8_t v___x_3513_; 
v___x_3512_ = l_Lean_Expr_getAppFn(v___y_3428_);
v___x_3513_ = l_Lean_Expr_isApp(v___y_3428_);
if (v___x_3513_ == 0)
{
lean_object* v___x_3514_; 
v___x_3514_ = ((lean_object*)(l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00__private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_Elab_WF_nonPropHaveToLet_spec__3_spec__3___lam__1___closed__0));
v___y_3414_ = v___y_3428_;
v_f_3415_ = v___x_3512_;
v_args_3416_ = v___x_3514_;
goto v___jp_3413_;
}
else
{
lean_object* v___x_3515_; lean_object* v___x_3516_; 
v___x_3515_ = l_Lean_Expr_getAppNumArgs(v___y_3428_);
v___x_3516_ = l___private_Lean_Expr_0__Lean_Expr_getAppArgsAux(v___x_3515_, v___y_3428_);
lean_dec(v___x_3515_);
v___y_3414_ = v___y_3428_;
v_f_3415_ = v___x_3512_;
v_args_3416_ = v___x_3516_;
goto v___jp_3413_;
}
}
case 10:
{
lean_object* v_data_3517_; lean_object* v_expr_3518_; lean_object* v___y_3519_; uint8_t v___y_3520_; 
v_data_3517_ = lean_ctor_get(v___y_3428_, 0);
v_expr_3518_ = lean_ctor_get(v___y_3428_, 1);
lean_inc_ref(v_expr_3518_);
lean_inc_ref(v_post_3402_);
lean_inc_ref(v_pre_3400_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Elab_WF_preprocess_spec__3_spec__3(v_pre_3400_, v_post_3402_, v_expr_3518_, v___y_3403_, v___y_3404_, v___y_3405_, v___y_3406_, v___y_3407_);
v___y_3519_ = _res.v0;
v___y_3520_ = _res.v1;
}
if (v___y_3520_ == 0)
{
size_t v___x_3521_; size_t v___x_3522_; uint8_t v___x_3523_; 
v___x_3521_ = lean_ptr_addr(v_expr_3518_);
v___x_3522_ = lean_ptr_addr(v___y_3519_);
v___x_3523_ = lean_usize_dec_eq(v___x_3521_, v___x_3522_);
if (v___x_3523_ == 0)
{
lean_object* v___x_3524_; 
lean_inc(v_data_3517_);
lean_dec_ref_known(v___y_3428_, 2);
v___x_3524_ = l_Lean_Expr_mdata___override(v_data_3517_, v___y_3519_);
return l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit_visitPost___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Elab_WF_preprocess_spec__3_spec__3_spec__5(v_pre_3400_, v_post_3402_, v___x_3524_, v___y_3403_, v___y_3404_, v___y_3405_, v___y_3406_, v___y_3407_);
}
else
{
lean_dec(v___y_3519_);
return l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit_visitPost___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Elab_WF_preprocess_spec__3_spec__3_spec__5(v_pre_3400_, v_post_3402_, v___y_3428_, v___y_3403_, v___y_3404_, v___y_3405_, v___y_3406_, v___y_3407_);
}
}
else
{
lean_dec_ref_known(v___y_3428_, 2);
lean_dec_ref(v_post_3402_);
lean_dec_ref(v_pre_3400_);
struct lean_results_1 _res = {v___y_3519_, v___y_3520_};
return _res;
}
}
case 11:
{
lean_object* v_typeName_3529_; lean_object* v_idx_3530_; lean_object* v_struct_3531_; lean_object* v___y_3532_; uint8_t v___y_3533_; 
v_typeName_3529_ = lean_ctor_get(v___y_3428_, 0);
v_idx_3530_ = lean_ctor_get(v___y_3428_, 1);
v_struct_3531_ = lean_ctor_get(v___y_3428_, 2);
lean_inc_ref(v_struct_3531_);
lean_inc_ref(v_post_3402_);
lean_inc_ref(v_pre_3400_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Elab_WF_preprocess_spec__3_spec__3(v_pre_3400_, v_post_3402_, v_struct_3531_, v___y_3403_, v___y_3404_, v___y_3405_, v___y_3406_, v___y_3407_);
v___y_3532_ = _res.v0;
v___y_3533_ = _res.v1;
}
if (v___y_3533_ == 0)
{
size_t v___x_3534_; size_t v___x_3535_; uint8_t v___x_3536_; 
v___x_3534_ = lean_ptr_addr(v_struct_3531_);
v___x_3535_ = lean_ptr_addr(v___y_3532_);
v___x_3536_ = lean_usize_dec_eq(v___x_3534_, v___x_3535_);
if (v___x_3536_ == 0)
{
lean_object* v___x_3537_; 
lean_inc(v_idx_3530_);
lean_inc(v_typeName_3529_);
lean_dec_ref_known(v___y_3428_, 3);
v___x_3537_ = l_Lean_Expr_proj___override(v_typeName_3529_, v_idx_3530_, v___y_3532_);
return l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit_visitPost___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Elab_WF_preprocess_spec__3_spec__3_spec__5(v_pre_3400_, v_post_3402_, v___x_3537_, v___y_3403_, v___y_3404_, v___y_3405_, v___y_3406_, v___y_3407_);
}
else
{
lean_dec(v___y_3532_);
return l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit_visitPost___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Elab_WF_preprocess_spec__3_spec__3_spec__5(v_pre_3400_, v_post_3402_, v___y_3428_, v___y_3403_, v___y_3404_, v___y_3405_, v___y_3406_, v___y_3407_);
}
}
else
{
lean_dec_ref_known(v___y_3428_, 3);
lean_dec_ref(v_post_3402_);
lean_dec_ref(v_pre_3400_);
struct lean_results_1 _res = {v___y_3532_, v___y_3533_};
return _res;
}
}
default: 
{
return l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit_visitPost___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Elab_WF_preprocess_spec__3_spec__3_spec__5(v_pre_3400_, v_post_3402_, v___y_3428_, v___y_3403_, v___y_3404_, v___y_3405_, v___y_3406_, v___y_3407_);
}
}
}
}
else
{
lean_object* v_a_3553_; uint8_t v_tag_3554_; 
lean_dec_ref(v_post_3402_);
lean_dec_ref(v_e_3401_);
lean_dec_ref(v_pre_3400_);
v_a_3553_ = lean_ctor_get(v___x_3411_, 0);
lean_inc(v_a_3553_);
lean_dec_ref_known(v___x_3411_, 1);
v_tag_3554_ = 1;
struct lean_results_1 _res = {v_a_3553_, v_tag_3554_};
return _res;
}
}
else
{
uint8_t v_tag_3555_; 
lean_dec_ref(v_post_3402_);
lean_dec_ref(v_e_3401_);
lean_dec_ref(v_pre_3400_);
v_tag_3555_ = 1;
struct lean_results_1 _res = {v___y_3409_, v_tag_3555_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Elab_WF_preprocess_spec__3_spec__3___lam__1___boxed(lean_object* v___x_3556_, lean_object* v_pre_3557_, lean_object* v_e_3558_, lean_object* v_post_3559_, lean_object* v___y_3560_, lean_object* v___y_3561_, lean_object* v___y_3562_, lean_object* v___y_3563_, lean_object* v___y_3564_, lean_object* v___y_3565_){
_start:
{
lean_object* v_res_3566_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Elab_WF_preprocess_spec__3_spec__3___lam__1(v___x_3556_, v_pre_3557_, v_e_3558_, v_post_3559_, v___y_3560_, v___y_3561_, v___y_3562_, v___y_3563_, v___y_3564_);
v_res_3566_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3566_, 0, _res.v0);
}
lean_dec(v___y_3564_);
lean_dec_ref(v___y_3563_);
lean_dec(v___y_3562_);
lean_dec_ref(v___y_3561_);
lean_dec(v___y_3560_);
return v_res_3566_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Elab_WF_preprocess_spec__3_spec__3(lean_object* v_pre_3567_, lean_object* v_post_3568_, lean_object* v_e_3569_, lean_object* v_a_3570_, lean_object* v___y_3571_, lean_object* v___y_3572_, lean_object* v___y_3573_, lean_object* v___y_3574_){
_start:
{
lean_object* v___x_3576_; lean_object* v___y_3577_; uint8_t v___y_3578_; 
lean_inc(v_a_3570_);
v___x_3576_ = lean_alloc_closure((void*)(l_ST_Prim_Ref_get___boxed), 4, 3);
lean_closure_set(v___x_3576_, 0, lean_box(0));
lean_closure_set(v___x_3576_, 1, lean_box(0));
lean_closure_set(v___x_3576_, 2, v_a_3570_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00__private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_Elab_WF_nonPropHaveToLet_spec__3_spec__3___lam__0(lean_box(0), v___x_3576_, v___y_3571_, v___y_3572_, v___y_3573_, v___y_3574_);
v___y_3577_ = _res.v0;
v___y_3578_ = _res.v1;
}
if (v___y_3578_ == 0)
{
lean_object* v___x_3579_; 
v___x_3579_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00__private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_Elab_WF_nonPropHaveToLet_spec__3_spec__3_spec__4___redArg(v___y_3577_, v_e_3569_);
lean_dec(v___y_3577_);
if (!lean_is_scalar(v___x_3579_))
{
lean_object* v_val_3589_; uint8_t v_tag_3590_; 
lean_dec_ref(v_e_3569_);
lean_dec_ref(v_post_3568_);
lean_dec_ref(v_pre_3567_);
v_val_3589_ = lean_ctor_get(v___x_3579_, 0);
lean_inc(v_val_3589_);
lean_dec_ref_known(v___x_3579_, 1);
v_tag_3590_ = 0;
struct lean_results_1 _res = {v_val_3589_, v_tag_3590_};
return _res;
}
else
{
lean_object* v___x_3580_; lean_object* v___f_3581_; lean_object* v___y_3582_; uint8_t v___y_3583_; 
v___x_3580_ = ((lean_object*)(l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00__private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_Elab_WF_nonPropHaveToLet_spec__3_spec__3___closed__0));
lean_inc_ref(v_e_3569_);
v___f_3581_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Elab_WF_preprocess_spec__3_spec__3___lam__1___boxed), 10, 4);
lean_closure_set(v___f_3581_, 0, v___x_3580_);
lean_closure_set(v___f_3581_, 1, v_pre_3567_);
lean_closure_set(v___f_3581_, 2, v_e_3569_);
lean_closure_set(v___f_3581_, 3, v_post_3568_);
{
struct lean_results_1 _res = l_Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Elab_WF_preprocess_spec__3_spec__3_spec__7___redArg(v___f_3581_, v_a_3570_, v___y_3571_, v___y_3572_, v___y_3573_, v___y_3574_);
v___y_3582_ = _res.v0;
v___y_3583_ = _res.v1;
}
if (v___y_3583_ == 0)
{
lean_object* v___f_3584_; lean_object* v___y_3585_; uint8_t v___y_3586_; 
lean_inc(v___y_3582_);
lean_inc(v_a_3570_);
v___f_3584_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00__private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_Elab_WF_nonPropHaveToLet_spec__3_spec__3___lam__2___boxed), 4, 3);
lean_closure_set(v___f_3584_, 0, v_a_3570_);
lean_closure_set(v___f_3584_, 1, v_e_3569_);
lean_closure_set(v___f_3584_, 2, v___y_3582_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00__private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_Elab_WF_nonPropHaveToLet_spec__3_spec__3___lam__0(lean_box(0), v___f_3584_, v___y_3571_, v___y_3572_, v___y_3573_, v___y_3574_);
v___y_3585_ = _res.v0;
v___y_3586_ = _res.v1;
}
if (v___y_3586_ == 0)
{
uint8_t v_tag_3587_; 
lean_dec(v___y_3585_);
v_tag_3587_ = 0;
struct lean_results_1 _res = {v___y_3582_, v_tag_3587_};
return _res;
}
else
{
uint8_t v_tag_3588_; 
lean_dec(v___y_3582_);
v_tag_3588_ = 1;
struct lean_results_1 _res = {v___y_3585_, v_tag_3588_};
return _res;
}
}
else
{
lean_dec_ref(v_e_3569_);
struct lean_results_1 _res = {v___y_3582_, v___y_3583_};
return _res;
}
}
}
else
{
uint8_t v_tag_3591_; 
lean_dec_ref(v_e_3569_);
lean_dec_ref(v_post_3568_);
lean_dec_ref(v_pre_3567_);
v_tag_3591_ = 1;
struct lean_results_1 _res = {v___y_3577_, v_tag_3591_};
return _res;
}
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit_visitPost___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Elab_WF_preprocess_spec__3_spec__3_spec__5(lean_object* v_pre_3592_, lean_object* v_post_3593_, lean_object* v_e_3594_, lean_object* v_a_3595_, lean_object* v___y_3596_, lean_object* v___y_3597_, lean_object* v___y_3598_, lean_object* v___y_3599_){
_start:
{
lean_object* v___x_3601_; 
lean_inc_ref(v_post_3593_);
lean_inc(v___y_3599_);
lean_inc_ref(v___y_3598_);
lean_inc(v___y_3597_);
lean_inc_ref(v___y_3596_);
lean_inc_ref(v_e_3594_);
v___x_3601_ = lean_apply_6(v_post_3593_, v_e_3594_, v___y_3596_, v___y_3597_, v___y_3598_, v___y_3599_, lean_box(0));
if (lean_ptr_tag(v___x_3601_) == 0)
{
lean_object* v_a_3602_; 
v_a_3602_ = lean_ctor_get(v___x_3601_, 0);
lean_inc(v_a_3602_);
lean_dec_ref_known(v___x_3601_, 1);
switch(lean_obj_tag(v_a_3602_))
{
case 0:
{
lean_object* v_e_3603_; uint8_t v_tag_3604_; 
lean_dec_ref(v_e_3594_);
lean_dec_ref(v_post_3593_);
lean_dec_ref(v_pre_3592_);
v_e_3603_ = lean_ctor_get(v_a_3602_, 0);
lean_inc_ref(v_e_3603_);
lean_dec_ref_known(v_a_3602_, 1);
v_tag_3604_ = 0;
struct lean_results_1 _res = {v_e_3603_, v_tag_3604_};
return _res;
}
case 1:
{
lean_object* v_e_3605_; 
lean_dec_ref(v_e_3594_);
v_e_3605_ = lean_ctor_get(v_a_3602_, 0);
lean_inc_ref(v_e_3605_);
lean_dec_ref_known(v_a_3602_, 1);
return l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Elab_WF_preprocess_spec__3_spec__3(v_pre_3592_, v_post_3593_, v_e_3605_, v_a_3595_, v___y_3596_, v___y_3597_, v___y_3598_, v___y_3599_);
}
case 2:
{
lean_object* v_e_x3f_3608_; 
lean_dec_ref(v_post_3593_);
lean_dec_ref(v_pre_3592_);
v_e_x3f_3608_ = lean_ctor_get(v_a_3602_, 0);
lean_inc(v_e_x3f_3608_);
lean_dec_ref_known(v_a_3602_, 1);
if (!lean_is_scalar(v_e_x3f_3608_))
{
lean_object* v_val_3610_; uint8_t v_tag_3611_; 
lean_dec_ref(v_e_3594_);
v_val_3610_ = lean_ctor_get(v_e_x3f_3608_, 0);
lean_inc(v_val_3610_);
lean_dec_ref_known(v_e_x3f_3608_, 1);
v_tag_3611_ = 0;
struct lean_results_1 _res = {v_val_3610_, v_tag_3611_};
return _res;
}
else
{
uint8_t v_tag_3609_; 
v_tag_3609_ = 0;
struct lean_results_1 _res = {v_e_3594_, v_tag_3609_};
return _res;
}
}
default: LEAN_UNREACHABLE();
}
}
else
{
lean_object* v_a_3612_; uint8_t v_tag_3613_; 
lean_dec_ref(v_e_3594_);
lean_dec_ref(v_post_3593_);
lean_dec_ref(v_pre_3592_);
v_a_3612_ = lean_ctor_get(v___x_3601_, 0);
lean_inc(v_a_3612_);
lean_dec_ref_known(v___x_3601_, 1);
v_tag_3613_ = 1;
struct lean_results_1 _res = {v_a_3612_, v_tag_3613_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit_visitPost___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Elab_WF_preprocess_spec__3_spec__3_spec__5___boxed(lean_object* v_pre_3614_, lean_object* v_post_3615_, lean_object* v_e_3616_, lean_object* v_a_3617_, lean_object* v___y_3618_, lean_object* v___y_3619_, lean_object* v___y_3620_, lean_object* v___y_3621_, lean_object* v___y_3622_){
_start:
{
lean_object* v_res_3623_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit_visitPost___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Elab_WF_preprocess_spec__3_spec__3_spec__5(v_pre_3614_, v_post_3615_, v_e_3616_, v_a_3617_, v___y_3618_, v___y_3619_, v___y_3620_, v___y_3621_);
v_res_3623_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3623_, 0, _res.v0);
}
lean_dec(v___y_3621_);
lean_dec_ref(v___y_3620_);
lean_dec(v___y_3619_);
lean_dec_ref(v___y_3618_);
lean_dec(v_a_3617_);
return v_res_3623_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Elab_WF_preprocess_spec__3_spec__3_spec__6___boxed(lean_object* v_pre_3624_, lean_object* v_post_3625_, lean_object* v_sz_3626_, lean_object* v_i_3627_, lean_object* v_bs_3628_, lean_object* v___y_3629_, lean_object* v___y_3630_, lean_object* v___y_3631_, lean_object* v___y_3632_, lean_object* v___y_3633_, lean_object* v___y_3634_){
_start:
{
size_t v_sz_boxed_3635_; size_t v_i_boxed_3636_; lean_object* v_res_3637_; 
v_sz_boxed_3635_ = lean_unbox_usize(v_sz_3626_);
lean_dec(v_sz_3626_);
v_i_boxed_3636_ = lean_unbox_usize(v_i_3627_);
lean_dec(v_i_3627_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Elab_WF_preprocess_spec__3_spec__3_spec__6(v_pre_3624_, v_post_3625_, v_sz_boxed_3635_, v_i_boxed_3636_, v_bs_3628_, v___y_3629_, v___y_3630_, v___y_3631_, v___y_3632_, v___y_3633_);
v_res_3637_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3637_, 0, _res.v0);
}
lean_dec(v___y_3633_);
lean_dec_ref(v___y_3632_);
lean_dec(v___y_3631_);
lean_dec_ref(v___y_3630_);
lean_dec(v___y_3629_);
return v_res_3637_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Elab_WF_preprocess_spec__3_spec__3___boxed(lean_object* v_pre_3638_, lean_object* v_post_3639_, lean_object* v_e_3640_, lean_object* v_a_3641_, lean_object* v___y_3642_, lean_object* v___y_3643_, lean_object* v___y_3644_, lean_object* v___y_3645_, lean_object* v___y_3646_){
_start:
{
lean_object* v_res_3647_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Elab_WF_preprocess_spec__3_spec__3(v_pre_3638_, v_post_3639_, v_e_3640_, v_a_3641_, v___y_3642_, v___y_3643_, v___y_3644_, v___y_3645_);
v_res_3647_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3647_, 0, _res.v0);
}
lean_dec(v___y_3645_);
lean_dec_ref(v___y_3644_);
lean_dec(v___y_3643_);
lean_dec_ref(v___y_3642_);
lean_dec(v_a_3641_);
return v_res_3647_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Core_transform___at___00Lean_Elab_WF_preprocess_spec__3(lean_object* v_input_3648_, lean_object* v_pre_3649_, lean_object* v_post_3650_, lean_object* v___y_3651_, lean_object* v___y_3652_, lean_object* v___y_3653_, lean_object* v___y_3654_){
_start:
{
lean_object* v___x_3656_; lean_object* v___y_3657_; uint8_t v___y_3658_; lean_object* v___y_3659_; uint8_t v___y_3660_; 
v___x_3656_ = lean_obj_once(&l_Lean_Meta_transform___at___00__private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_Elab_WF_nonPropHaveToLet_spec__3___closed__2, &l_Lean_Meta_transform___at___00__private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_Elab_WF_nonPropHaveToLet_spec__3___closed__2_once, _init_l_Lean_Meta_transform___at___00__private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_Elab_WF_nonPropHaveToLet_spec__3___closed__2);
{
struct lean_results_1 _res = l_Lean_Meta_transform___at___00__private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_Elab_WF_nonPropHaveToLet_spec__3___lam__0(lean_box(0), v___x_3656_, v___y_3651_, v___y_3652_, v___y_3653_, v___y_3654_);
v___y_3657_ = _res.v0;
v___y_3658_ = _res.v1;
}
{
struct lean_results_1 _res = l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Elab_WF_preprocess_spec__3_spec__3(v_pre_3649_, v_post_3650_, v_input_3648_, v___y_3657_, v___y_3651_, v___y_3652_, v___y_3653_, v___y_3654_);
v___y_3659_ = _res.v0;
v___y_3660_ = _res.v1;
}
if (v___y_3660_ == 0)
{
lean_object* v___x_3661_; lean_object* v___y_3662_; uint8_t v___y_3663_; uint8_t v_tag_3664_; 
v___x_3661_ = lean_alloc_closure((void*)(l_ST_Prim_Ref_get___boxed), 4, 3);
lean_closure_set(v___x_3661_, 0, lean_box(0));
lean_closure_set(v___x_3661_, 1, lean_box(0));
lean_closure_set(v___x_3661_, 2, v___y_3657_);
{
struct lean_results_1 _res = l_Lean_Meta_transform___at___00__private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_Elab_WF_nonPropHaveToLet_spec__3___lam__0(lean_box(0), v___x_3661_, v___y_3651_, v___y_3652_, v___y_3653_, v___y_3654_);
v___y_3662_ = _res.v0;
v___y_3663_ = _res.v1;
}
lean_dec(v___y_3662_);
v_tag_3664_ = 0;
struct lean_results_1 _res = {v___y_3659_, v_tag_3664_};
return _res;
}
else
{
lean_dec(v___y_3657_);
struct lean_results_1 _res = {v___y_3659_, v___y_3660_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Core_transform___at___00Lean_Elab_WF_preprocess_spec__3___boxed(lean_object* v_input_3665_, lean_object* v_pre_3666_, lean_object* v_post_3667_, lean_object* v___y_3668_, lean_object* v___y_3669_, lean_object* v___y_3670_, lean_object* v___y_3671_, lean_object* v___y_3672_){
_start:
{
lean_object* v_res_3673_; 
{
struct lean_results_1 _res = l_Lean_Core_transform___at___00Lean_Elab_WF_preprocess_spec__3(v_input_3665_, v_pre_3666_, v_post_3667_, v___y_3668_, v___y_3669_, v___y_3670_, v___y_3671_);
v_res_3673_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3673_, 0, _res.v0);
}
lean_dec(v___y_3671_);
lean_dec_ref(v___y_3670_);
lean_dec(v___y_3669_);
lean_dec_ref(v___y_3668_);
return v_res_3673_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_WF_preprocess_spec__1(size_t v_sz_3674_, size_t v_i_3675_, lean_object* v_bs_3676_, lean_object* v___y_3677_, lean_object* v___y_3678_, lean_object* v___y_3679_, lean_object* v___y_3680_){
_start:
{
uint8_t v___x_3682_; 
v___x_3682_ = lean_usize_dec_lt(v_i_3675_, v_sz_3674_);
if (v___x_3682_ == 0)
{
uint8_t v_tag_3683_; 
v_tag_3683_ = 0;
struct lean_results_1 _res = {v_bs_3676_, v_tag_3683_};
return _res;
}
else
{
lean_object* v_v_3684_; lean_object* v___x_3685_; lean_object* v_bs_x27_3686_; lean_object* v___y_3687_; uint8_t v___y_3688_; 
v_v_3684_ = lean_array_uget(v_bs_3676_, v_i_3675_);
v___x_3685_ = lean_unsigned_to_nat(0u);
v_bs_x27_3686_ = lean_array_uset(v_bs_3676_, v_i_3675_, v___x_3685_);
{
struct lean_results_1 _res = l_Lean_Elab_WF_mkWfParam(v_v_3684_, v___y_3677_, v___y_3678_, v___y_3679_, v___y_3680_);
v___y_3687_ = _res.v0;
v___y_3688_ = _res.v1;
}
if (v___y_3688_ == 0)
{
size_t v___x_3689_; size_t v___x_3690_; lean_object* v___x_3691_; 
v___x_3689_ = ((size_t)1ULL);
v___x_3690_ = lean_usize_add(v_i_3675_, v___x_3689_);
v___x_3691_ = lean_array_uset(v_bs_x27_3686_, v_i_3675_, v___y_3687_);
v_i_3675_ = v___x_3690_;
v_bs_3676_ = v___x_3691_;
goto _start;
}
else
{
uint8_t v_tag_3694_; 
lean_dec_ref(v_bs_x27_3686_);
v_tag_3694_ = 1;
struct lean_results_1 _res = {v___y_3687_, v_tag_3694_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_WF_preprocess_spec__1___boxed(lean_object* v_sz_3695_, lean_object* v_i_3696_, lean_object* v_bs_3697_, lean_object* v___y_3698_, lean_object* v___y_3699_, lean_object* v___y_3700_, lean_object* v___y_3701_, lean_object* v___y_3702_){
_start:
{
size_t v_sz_boxed_3703_; size_t v_i_boxed_3704_; lean_object* v_res_3705_; 
v_sz_boxed_3703_ = lean_unbox_usize(v_sz_3695_);
lean_dec(v_sz_3695_);
v_i_boxed_3704_ = lean_unbox_usize(v_i_3696_);
lean_dec(v_i_3696_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_WF_preprocess_spec__1(v_sz_boxed_3703_, v_i_boxed_3704_, v_bs_3697_, v___y_3698_, v___y_3699_, v___y_3700_, v___y_3701_);
v_res_3705_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3705_, 0, _res.v0);
}
lean_dec(v___y_3701_);
lean_dec_ref(v___y_3700_);
lean_dec(v___y_3699_);
lean_dec_ref(v___y_3698_);
return v_res_3705_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_addTrace___at___00Lean_Elab_WF_preprocess_spec__4(lean_object* v_cls_3709_, lean_object* v_msg_3710_, lean_object* v___y_3711_, lean_object* v___y_3712_, lean_object* v___y_3713_, lean_object* v___y_3714_){
_start:
{
lean_object* v_ref_3716_; lean_object* v___y_3717_; uint8_t v___y_3718_; lean_object* v___x_3719_; lean_object* v_traceState_3720_; lean_object* v_env_3721_; lean_object* v_nextMacroScope_3722_; lean_object* v_ngen_3723_; lean_object* v_auxDeclNGen_3724_; lean_object* v_cache_3725_; lean_object* v_recordedDeps_3726_; lean_object* v_messages_3727_; lean_object* v_infoState_3728_; lean_object* v_snapshotTasks_3729_; lean_object* v___x_3731_; uint8_t v_isShared_3732_; uint8_t v_isSharedCheck_3757_; 
v_ref_3716_ = lean_ctor_get(v___y_3713_, 2);
{
struct lean_results_1 _res = l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00Lean_Elab_WF_paramMatcher_spec__2_spec__2_spec__3_spec__9_spec__11_spec__13_spec__15_spec__16(v_msg_3710_, v___y_3711_, v___y_3712_, v___y_3713_, v___y_3714_);
v___y_3717_ = _res.v0;
v___y_3718_ = _res.v1;
}
v___x_3719_ = lean_st_ref_take(v___y_3714_);
v_traceState_3720_ = lean_ctor_get(v___x_3719_, 4);
v_env_3721_ = lean_ctor_get(v___x_3719_, 0);
v_nextMacroScope_3722_ = lean_ctor_get(v___x_3719_, 1);
v_ngen_3723_ = lean_ctor_get(v___x_3719_, 2);
v_auxDeclNGen_3724_ = lean_ctor_get(v___x_3719_, 3);
v_cache_3725_ = lean_ctor_get(v___x_3719_, 5);
v_recordedDeps_3726_ = lean_ctor_get(v___x_3719_, 6);
v_messages_3727_ = lean_ctor_get(v___x_3719_, 7);
v_infoState_3728_ = lean_ctor_get(v___x_3719_, 8);
v_snapshotTasks_3729_ = lean_ctor_get(v___x_3719_, 9);
v_isSharedCheck_3757_ = !lean_is_exclusive(v___x_3719_);
if (v_isSharedCheck_3757_ == 0)
{
v___x_3731_ = v___x_3719_;
v_isShared_3732_ = v_isSharedCheck_3757_;
goto v_resetjp_3730_;
}
else
{
lean_inc(v_snapshotTasks_3729_);
lean_inc(v_infoState_3728_);
lean_inc(v_messages_3727_);
lean_inc(v_recordedDeps_3726_);
lean_inc(v_cache_3725_);
lean_inc(v_traceState_3720_);
lean_inc(v_auxDeclNGen_3724_);
lean_inc(v_ngen_3723_);
lean_inc(v_nextMacroScope_3722_);
lean_inc(v_env_3721_);
lean_dec(v___x_3719_);
v___x_3731_ = lean_box(0);
v_isShared_3732_ = v_isSharedCheck_3757_;
goto v_resetjp_3730_;
}
v_resetjp_3730_:
{
uint64_t v_tid_3733_; lean_object* v_traces_3734_; lean_object* v___x_3736_; uint8_t v_isShared_3737_; uint8_t v_isSharedCheck_3756_; 
v_tid_3733_ = lean_ctor_get_uint64(v_traceState_3720_, sizeof(void*)*1);
v_traces_3734_ = lean_ctor_get(v_traceState_3720_, 0);
v_isSharedCheck_3756_ = !lean_is_exclusive(v_traceState_3720_);
if (v_isSharedCheck_3756_ == 0)
{
v___x_3736_ = v_traceState_3720_;
v_isShared_3737_ = v_isSharedCheck_3756_;
goto v_resetjp_3735_;
}
else
{
lean_inc(v_traces_3734_);
lean_dec(v_traceState_3720_);
v___x_3736_ = lean_box(0);
v_isShared_3737_ = v_isSharedCheck_3756_;
goto v_resetjp_3735_;
}
v_resetjp_3735_:
{
lean_object* v___x_3738_; lean_object* v___x_3739_; double v___x_3740_; uint8_t v___x_3741_; lean_object* v___x_3742_; lean_object* v___x_3743_; lean_object* v___x_3744_; lean_object* v___x_3745_; lean_object* v___x_3746_; lean_object* v___x_3747_; lean_object* v___x_3749_; 
v___x_3738_ = lean_box(0);
v___x_3739_ = lean_box(0);
v___x_3740_ = lean_float_of_bits(0ULL);
v___x_3741_ = 0;
v___x_3742_ = ((lean_object*)(l_Lean_addTrace___at___00Lean_Elab_WF_preprocess_spec__4___closed__0));
v___x_3743_ = lean_alloc_ctor(0, 3, 17);
lean_ctor_set(v___x_3743_, 0, v_cls_3709_);
lean_ctor_set(v___x_3743_, 1, v___x_3739_);
lean_ctor_set(v___x_3743_, 2, v___x_3742_);
lean_ctor_set_float(v___x_3743_, sizeof(void*)*3, v___x_3740_);
lean_ctor_set_float(v___x_3743_, sizeof(void*)*3 + 8, v___x_3740_);
lean_ctor_set_uint8(v___x_3743_, sizeof(void*)*3 + 16, v___x_3741_);
v___x_3744_ = ((lean_object*)(l_Lean_addTrace___at___00Lean_Elab_WF_preprocess_spec__4___closed__1));
v___x_3745_ = lean_alloc_ctor(10, 3, 0);
lean_ctor_set(v___x_3745_, 0, v___x_3743_);
lean_ctor_set(v___x_3745_, 1, v___y_3717_);
lean_ctor_set(v___x_3745_, 2, v___x_3744_);
lean_inc(v_ref_3716_);
v___x_3746_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3746_, 0, v_ref_3716_);
lean_ctor_set(v___x_3746_, 1, v___x_3745_);
v___x_3747_ = l_Lean_PersistentArray_push___redArg(v_traces_3734_, v___x_3746_);
if (v_isShared_3737_ == 0)
{
lean_ctor_set(v___x_3736_, 0, v___x_3747_);
v___x_3749_ = v___x_3736_;
goto v_reusejp_3748_;
}
else
{
lean_object* v_reuseFailAlloc_3755_; 
v_reuseFailAlloc_3755_ = lean_alloc_ctor(0, 1, 8);
lean_ctor_set(v_reuseFailAlloc_3755_, 0, v___x_3747_);
lean_ctor_set_uint64(v_reuseFailAlloc_3755_, sizeof(void*)*1, v_tid_3733_);
v___x_3749_ = v_reuseFailAlloc_3755_;
goto v_reusejp_3748_;
}
v_reusejp_3748_:
{
lean_object* v___x_3751_; 
if (v_isShared_3732_ == 0)
{
lean_ctor_set(v___x_3731_, 4, v___x_3749_);
v___x_3751_ = v___x_3731_;
goto v_reusejp_3750_;
}
else
{
lean_object* v_reuseFailAlloc_3754_; 
v_reuseFailAlloc_3754_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_3754_, 0, v_env_3721_);
lean_ctor_set(v_reuseFailAlloc_3754_, 1, v_nextMacroScope_3722_);
lean_ctor_set(v_reuseFailAlloc_3754_, 2, v_ngen_3723_);
lean_ctor_set(v_reuseFailAlloc_3754_, 3, v_auxDeclNGen_3724_);
lean_ctor_set(v_reuseFailAlloc_3754_, 4, v___x_3749_);
lean_ctor_set(v_reuseFailAlloc_3754_, 5, v_cache_3725_);
lean_ctor_set(v_reuseFailAlloc_3754_, 6, v_recordedDeps_3726_);
lean_ctor_set(v_reuseFailAlloc_3754_, 7, v_messages_3727_);
lean_ctor_set(v_reuseFailAlloc_3754_, 8, v_infoState_3728_);
lean_ctor_set(v_reuseFailAlloc_3754_, 9, v_snapshotTasks_3729_);
v___x_3751_ = v_reuseFailAlloc_3754_;
goto v_reusejp_3750_;
}
v_reusejp_3750_:
{
lean_object* v___x_3752_; uint8_t v_tag_3753_; 
v___x_3752_ = lean_st_ref_put(v___y_3714_, v___x_3751_);
v_tag_3753_ = 0;
struct lean_results_1 _res = {v___x_3738_, v_tag_3753_};
return _res;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00Lean_Elab_WF_preprocess_spec__4___boxed(lean_object* v_cls_3758_, lean_object* v_msg_3759_, lean_object* v___y_3760_, lean_object* v___y_3761_, lean_object* v___y_3762_, lean_object* v___y_3763_, lean_object* v___y_3764_){
_start:
{
lean_object* v_res_3765_; 
{
struct lean_results_1 _res = l_Lean_addTrace___at___00Lean_Elab_WF_preprocess_spec__4(v_cls_3758_, v_msg_3759_, v___y_3760_, v___y_3761_, v___y_3762_, v___y_3763_);
v_res_3765_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3765_, 0, _res.v0);
}
lean_dec(v___y_3763_);
lean_dec_ref(v___y_3762_);
lean_dec(v___y_3761_);
lean_dec_ref(v___y_3760_);
return v_res_3765_;
}
}
static lean_object* _init_l_Lean_Elab_WF_preprocess___lam__2___closed__0(void){
_start:
{
lean_object* v___x_3766_; 
v___x_3766_ = l_Lean_Meta_DiscrTree_empty___redArg();
return v___x_3766_;
}
}
static lean_object* _init_l_Lean_Elab_WF_preprocess___lam__2___closed__1(void){
_start:
{
lean_object* v___x_3767_; lean_object* v___x_3768_; lean_object* v___x_3769_; 
v___x_3767_ = lean_obj_once(&l_Lean_PersistentHashMap_empty___at___00Lean_Elab_WF_preprocess_spec__2___closed__0, &l_Lean_PersistentHashMap_empty___at___00Lean_Elab_WF_preprocess_spec__2___closed__0_once, _init_l_Lean_PersistentHashMap_empty___at___00Lean_Elab_WF_preprocess_spec__2___closed__0);
v___x_3768_ = lean_obj_once(&l_Lean_Elab_WF_preprocess___lam__2___closed__0, &l_Lean_Elab_WF_preprocess___lam__2___closed__0_once, _init_l_Lean_Elab_WF_preprocess___lam__2___closed__0);
v___x_3769_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_3769_, 0, v___x_3768_);
lean_ctor_set(v___x_3769_, 1, v___x_3768_);
lean_ctor_set(v___x_3769_, 2, v___x_3767_);
lean_ctor_set(v___x_3769_, 3, v___x_3767_);
return v___x_3769_;
}
}
static lean_object* _init_l_Lean_Elab_WF_preprocess___lam__2___closed__2(void){
_start:
{
lean_object* v___x_3770_; lean_object* v___x_3771_; 
v___x_3770_ = lean_obj_once(&l___private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_Elab_WF_getSimpContext___redArg___closed__2, &l___private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_Elab_WF_getSimpContext___redArg___closed__2_once, _init_l___private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_Elab_WF_getSimpContext___redArg___closed__2);
v___x_3771_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3771_, 0, v___x_3770_);
return v___x_3771_;
}
}
static lean_object* _init_l_Lean_Elab_WF_preprocess___lam__2___closed__3(void){
_start:
{
lean_object* v___x_3772_; lean_object* v___x_3773_; lean_object* v___x_3774_; 
v___x_3772_ = lean_unsigned_to_nat(0u);
v___x_3773_ = lean_obj_once(&l_Lean_Elab_WF_preprocess___lam__2___closed__2, &l_Lean_Elab_WF_preprocess___lam__2___closed__2_once, _init_l_Lean_Elab_WF_preprocess___lam__2___closed__2);
v___x_3774_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3774_, 0, v___x_3773_);
lean_ctor_set(v___x_3774_, 1, v___x_3772_);
return v___x_3774_;
}
}
static lean_object* _init_l_Lean_Elab_WF_preprocess___lam__2___closed__4(void){
_start:
{
lean_object* v___x_3775_; lean_object* v___x_3776_; lean_object* v___x_3777_; 
v___x_3775_ = lean_unsigned_to_nat(32u);
v___x_3776_ = lean_mk_empty_array_with_capacity(v___x_3775_);
v___x_3777_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3777_, 0, v___x_3776_);
return v___x_3777_;
}
}
static lean_object* _init_l_Lean_Elab_WF_preprocess___lam__2___closed__5(void){
_start:
{
size_t v___x_3778_; lean_object* v___x_3779_; lean_object* v___x_3780_; lean_object* v___x_3781_; lean_object* v___x_3782_; lean_object* v___x_3783_; 
v___x_3778_ = ((size_t)5ULL);
v___x_3779_ = lean_unsigned_to_nat(0u);
v___x_3780_ = lean_unsigned_to_nat(32u);
v___x_3781_ = lean_mk_empty_array_with_capacity(v___x_3780_);
v___x_3782_ = lean_obj_once(&l_Lean_Elab_WF_preprocess___lam__2___closed__4, &l_Lean_Elab_WF_preprocess___lam__2___closed__4_once, _init_l_Lean_Elab_WF_preprocess___lam__2___closed__4);
v___x_3783_ = lean_alloc_ctor(0, 4, sizeof(size_t)*1);
lean_ctor_set(v___x_3783_, 0, v___x_3782_);
lean_ctor_set(v___x_3783_, 1, v___x_3781_);
lean_ctor_set(v___x_3783_, 2, v___x_3779_);
lean_ctor_set(v___x_3783_, 3, v___x_3779_);
lean_ctor_set_usize(v___x_3783_, 4, v___x_3778_);
return v___x_3783_;
}
}
static lean_object* _init_l_Lean_Elab_WF_preprocess___lam__2___closed__6(void){
_start:
{
lean_object* v___x_3784_; lean_object* v___x_3785_; lean_object* v___x_3786_; 
v___x_3784_ = lean_obj_once(&l_Lean_Elab_WF_preprocess___lam__2___closed__5, &l_Lean_Elab_WF_preprocess___lam__2___closed__5_once, _init_l_Lean_Elab_WF_preprocess___lam__2___closed__5);
v___x_3785_ = lean_obj_once(&l_Lean_Elab_WF_preprocess___lam__2___closed__2, &l_Lean_Elab_WF_preprocess___lam__2___closed__2_once, _init_l_Lean_Elab_WF_preprocess___lam__2___closed__2);
v___x_3786_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_3786_, 0, v___x_3785_);
lean_ctor_set(v___x_3786_, 1, v___x_3785_);
lean_ctor_set(v___x_3786_, 2, v___x_3785_);
lean_ctor_set(v___x_3786_, 3, v___x_3784_);
return v___x_3786_;
}
}
static lean_object* _init_l_Lean_Elab_WF_preprocess___lam__2___closed__7(void){
_start:
{
lean_object* v___x_3787_; lean_object* v___x_3788_; lean_object* v___x_3789_; 
v___x_3787_ = lean_obj_once(&l_Lean_Elab_WF_preprocess___lam__2___closed__6, &l_Lean_Elab_WF_preprocess___lam__2___closed__6_once, _init_l_Lean_Elab_WF_preprocess___lam__2___closed__6);
v___x_3788_ = lean_obj_once(&l_Lean_Elab_WF_preprocess___lam__2___closed__3, &l_Lean_Elab_WF_preprocess___lam__2___closed__3_once, _init_l_Lean_Elab_WF_preprocess___lam__2___closed__3);
v___x_3789_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3789_, 0, v___x_3788_);
lean_ctor_set(v___x_3789_, 1, v___x_3787_);
return v___x_3789_;
}
}
static lean_object* _init_l_Lean_Elab_WF_preprocess___lam__2___closed__12(void){
_start:
{
lean_object* v___x_3798_; lean_object* v___x_3799_; lean_object* v___x_3800_; 
v___x_3798_ = ((lean_object*)(l_Lean_Elab_WF_preprocess___lam__2___closed__9));
v___x_3799_ = ((lean_object*)(l_Lean_Elab_WF_preprocess___lam__2___closed__11));
v___x_3800_ = l_Lean_Name_append(v___x_3799_, v___x_3798_);
return v___x_3800_;
}
}
static lean_object* _init_l_Lean_Elab_WF_preprocess___lam__2___closed__14(void){
_start:
{
lean_object* v___x_3802_; lean_object* v___x_3803_; 
v___x_3802_ = ((lean_object*)(l_Lean_Elab_WF_preprocess___lam__2___closed__13));
v___x_3803_ = l_Lean_stringToMessageData(v___x_3802_);
return v___x_3803_;
}
}
static lean_object* _init_l_Lean_Elab_WF_preprocess___lam__2___closed__16(void){
_start:
{
lean_object* v___x_3805_; lean_object* v___x_3806_; 
v___x_3805_ = ((lean_object*)(l_Lean_Elab_WF_preprocess___lam__2___closed__15));
v___x_3806_ = l_Lean_stringToMessageData(v___x_3805_);
return v___x_3806_;
}
}
static lean_object* _init_l_Lean_Elab_WF_preprocess___lam__2___closed__18(void){
_start:
{
lean_object* v___x_3808_; lean_object* v___x_3809_; 
v___x_3808_ = ((lean_object*)(l_Lean_Elab_WF_preprocess___lam__2___closed__17));
v___x_3809_ = l_Lean_stringToMessageData(v___x_3808_);
return v___x_3809_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_WF_preprocess___lam__2(lean_object* v_a_3810_, uint8_t v___x_3811_, lean_object* v___f_3812_, lean_object* v___f_3813_, lean_object* v_xs_3814_, lean_object* v_x_3815_, lean_object* v___y_3816_, lean_object* v___y_3817_, lean_object* v___y_3818_, lean_object* v___y_3819_){
_start:
{
size_t v_sz_3821_; size_t v___x_3822_; lean_object* v___y_3823_; uint8_t v___y_3824_; 
v_sz_3821_ = lean_array_size(v_xs_3814_);
v___x_3822_ = ((size_t)0ULL);
lean_inc_ref(v_xs_3814_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_WF_preprocess_spec__1(v_sz_3821_, v___x_3822_, v_xs_3814_, v___y_3816_, v___y_3817_, v___y_3818_, v___y_3819_);
v___y_3823_ = _res.v0;
v___y_3824_ = _res.v1;
}
if (v___y_3824_ == 0)
{
lean_object* v___x_3825_; lean_object* v___x_3826_; lean_object* v___x_3827_; lean_object* v___y_3828_; uint8_t v___y_3829_; 
v___x_3825_ = l_Lean_Expr_beta(v_a_3810_, v___y_3823_);
v___x_3826_ = lean_obj_once(&l_Lean_Elab_WF_preprocess___lam__2___closed__1, &l_Lean_Elab_WF_preprocess___lam__2___closed__1_once, _init_l_Lean_Elab_WF_preprocess___lam__2___closed__1);
v___x_3827_ = ((lean_object*)(l___private_Lean_Elab_PreDefinition_WF_Preprocess_0____regBuiltin_Lean_Elab_WF_paramProj_declare__28___closed__1_00___x40_Lean_Elab_PreDefinition_WF_Preprocess_3392239133____hygCtx___hyg_10_));
{
struct lean_results_1 _res = l_Lean_Meta_Simp_Simprocs_add(v___x_3826_, v___x_3827_, v___x_3811_, v___y_3818_, v___y_3819_);
v___y_3828_ = _res.v0;
v___y_3829_ = _res.v1;
}
if (v___y_3829_ == 0)
{
lean_object* v___x_3830_; uint8_t v___x_3831_; lean_object* v___y_3832_; uint8_t v___y_3833_; 
v___x_3830_ = ((lean_object*)(l___private_Lean_Elab_PreDefinition_WF_Preprocess_0____regBuiltin_Lean_Elab_WF_paramMatcher_declare__33___closed__1_00___x40_Lean_Elab_PreDefinition_WF_Preprocess_2646010003____hygCtx___hyg_10_));
v___x_3831_ = 0;
{
struct lean_results_1 _res = l_Lean_Meta_Simp_Simprocs_add(v___y_3828_, v___x_3830_, v___x_3831_, v___y_3818_, v___y_3819_);
v___y_3832_ = _res.v0;
v___y_3833_ = _res.v1;
}
if (v___y_3833_ == 0)
{
lean_object* v___x_3834_; lean_object* v___y_3835_; uint8_t v___y_3836_; 
v___x_3834_ = ((lean_object*)(l___private_Lean_Elab_PreDefinition_WF_Preprocess_0____regBuiltin_Lean_Elab_WF_paramLet_declare__62___closed__1_00___x40_Lean_Elab_PreDefinition_WF_Preprocess_2527999769____hygCtx___hyg_10_));
{
struct lean_results_1 _res = l_Lean_Meta_Simp_Simprocs_add(v___y_3832_, v___x_3834_, v___x_3811_, v___y_3818_, v___y_3819_);
v___y_3835_ = _res.v0;
v___y_3836_ = _res.v1;
}
if (v___y_3836_ == 0)
{
lean_object* v___y_3837_; uint8_t v___y_3838_; 
{
struct lean_results_1 _res = l___private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_Elab_WF_getSimpContext___redArg(v___y_3816_, v___y_3818_, v___y_3819_);
v___y_3837_ = _res.v0;
v___y_3838_ = _res.v1;
}
if (v___y_3838_ == 0)
{
lean_object* v___x_3839_; lean_object* v___x_3840_; lean_object* v___x_3841_; lean_object* v___x_3842_; lean_object* v___x_3843_; lean_object* v___y_3844_; uint8_t v___y_3845_; 
v___x_3839_ = lean_unsigned_to_nat(1u);
v___x_3840_ = lean_mk_empty_array_with_capacity(v___x_3839_);
v___x_3841_ = lean_array_push(v___x_3840_, v___y_3835_);
v___x_3842_ = lean_box(0);
v___x_3843_ = lean_obj_once(&l_Lean_Elab_WF_preprocess___lam__2___closed__7, &l_Lean_Elab_WF_preprocess___lam__2___closed__7_once, _init_l_Lean_Elab_WF_preprocess___lam__2___closed__7);
lean_inc_ref(v___x_3825_);
{
struct lean_results_1 _res = l_Lean_Meta_simp(v___x_3825_, v___y_3837_, v___x_3841_, v___x_3842_, v___x_3843_, v___x_3831_, v___y_3816_, v___y_3817_, v___y_3818_, v___y_3819_);
v___y_3844_ = _res.v0;
v___y_3845_ = _res.v1;
}
if (v___y_3845_ == 0)
{
lean_object* v_fst_3846_; lean_object* v___x_3848_; uint8_t v_isShared_3849_; uint8_t v_isSharedCheck_3896_; 
v_fst_3846_ = lean_ctor_get(v___y_3844_, 0);
v_isSharedCheck_3896_ = !lean_is_exclusive(v___y_3844_);
if (v_isSharedCheck_3896_ == 0)
{
lean_object* v_unused_3897_; 
v_unused_3897_ = lean_ctor_get(v___y_3844_, 1);
lean_dec(v_unused_3897_);
v___x_3848_ = v___y_3844_;
v_isShared_3849_ = v_isSharedCheck_3896_;
goto v_resetjp_3847_;
}
else
{
lean_inc(v_fst_3846_);
lean_dec(v___y_3844_);
v___x_3848_ = lean_box(0);
v_isShared_3849_ = v_isSharedCheck_3896_;
goto v_resetjp_3847_;
}
v_resetjp_3847_:
{
lean_object* v_expr_3850_; lean_object* v_proof_x3f_3851_; uint8_t v_cache_3852_; lean_object* v___x_3854_; uint8_t v_isShared_3855_; uint8_t v_isSharedCheck_3895_; 
v_expr_3850_ = lean_ctor_get(v_fst_3846_, 0);
v_proof_x3f_3851_ = lean_ctor_get(v_fst_3846_, 1);
v_cache_3852_ = lean_ctor_get_uint8(v_fst_3846_, sizeof(void*)*2);
v_isSharedCheck_3895_ = !lean_is_exclusive(v_fst_3846_);
if (v_isSharedCheck_3895_ == 0)
{
v___x_3854_ = v_fst_3846_;
v_isShared_3855_ = v_isSharedCheck_3895_;
goto v_resetjp_3853_;
}
else
{
lean_inc(v_proof_x3f_3851_);
lean_inc(v_expr_3850_);
lean_dec(v_fst_3846_);
v___x_3854_ = lean_box(0);
v_isShared_3855_ = v_isSharedCheck_3895_;
goto v_resetjp_3853_;
}
v_resetjp_3853_:
{
lean_object* v___y_3856_; uint8_t v___y_3857_; 
lean_inc_ref(v_expr_3850_);
{
struct lean_results_1 _res = l_Lean_Core_transform___at___00Lean_Elab_WF_preprocess_spec__3(v_expr_3850_, v___f_3812_, v___f_3813_, v___y_3816_, v___y_3817_, v___y_3818_, v___y_3819_);
v___y_3856_ = _res.v0;
v___y_3857_ = _res.v1;
}
if (v___y_3857_ == 0)
{
lean_object* v___y_3858_; uint8_t v___y_3859_; 
{
struct lean_results_1 _res = l___private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_Elab_WF_nonPropHaveToLet(v___y_3856_, v___y_3816_, v___y_3817_, v___y_3818_, v___y_3819_);
v___y_3858_ = _res.v0;
v___y_3859_ = _res.v1;
}
if (v___y_3859_ == 0)
{
lean_object* v___y_3861_; lean_object* v___y_3862_; lean_object* v___y_3863_; lean_object* v___y_3864_; lean_object* v_toCold_3870_; lean_object* v_options_3871_; uint8_t v_hasTrace_3872_; 
v_toCold_3870_ = lean_ctor_get(v___y_3818_, 0);
v_options_3871_ = lean_ctor_get(v_toCold_3870_, 2);
v_hasTrace_3872_ = lean_ctor_get_uint8(v_options_3871_, sizeof(void*)*1);
if (v_hasTrace_3872_ == 0)
{
lean_dec_ref(v_expr_3850_);
lean_del_object(v___x_3848_);
lean_dec_ref(v___x_3825_);
v___y_3861_ = v___y_3816_;
v___y_3862_ = v___y_3817_;
v___y_3863_ = v___y_3818_;
v___y_3864_ = v___y_3819_;
goto v___jp_3860_;
}
else
{
lean_object* v_inheritedTraceOptions_3873_; lean_object* v___x_3874_; lean_object* v___x_3875_; uint8_t v___x_3876_; 
v_inheritedTraceOptions_3873_ = lean_ctor_get(v_toCold_3870_, 11);
v___x_3874_ = ((lean_object*)(l_Lean_Elab_WF_preprocess___lam__2___closed__9));
v___x_3875_ = lean_obj_once(&l_Lean_Elab_WF_preprocess___lam__2___closed__12, &l_Lean_Elab_WF_preprocess___lam__2___closed__12_once, _init_l_Lean_Elab_WF_preprocess___lam__2___closed__12);
v___x_3876_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_3873_, v_options_3871_, v___x_3875_);
if (v___x_3876_ == 0)
{
lean_dec_ref(v_expr_3850_);
lean_del_object(v___x_3848_);
lean_dec_ref(v___x_3825_);
v___y_3861_ = v___y_3816_;
v___y_3862_ = v___y_3817_;
v___y_3863_ = v___y_3818_;
v___y_3864_ = v___y_3819_;
goto v___jp_3860_;
}
else
{
lean_object* v___x_3877_; lean_object* v___x_3878_; lean_object* v___x_3880_; 
v___x_3877_ = lean_obj_once(&l_Lean_Elab_WF_preprocess___lam__2___closed__14, &l_Lean_Elab_WF_preprocess___lam__2___closed__14_once, _init_l_Lean_Elab_WF_preprocess___lam__2___closed__14);
v___x_3878_ = l_Lean_indentExpr(v___x_3825_);
if (v_isShared_3849_ == 0)
{
lean_ctor_set_tag(v___x_3848_, 8);
lean_ctor_set(v___x_3848_, 1, v___x_3878_);
lean_ctor_set(v___x_3848_, 0, v___x_3877_);
v___x_3880_ = v___x_3848_;
goto v_reusejp_3879_;
}
else
{
lean_object* v_reuseFailAlloc_3892_; 
v_reuseFailAlloc_3892_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3892_, 0, v___x_3877_);
lean_ctor_set(v_reuseFailAlloc_3892_, 1, v___x_3878_);
v___x_3880_ = v_reuseFailAlloc_3892_;
goto v_reusejp_3879_;
}
v_reusejp_3879_:
{
lean_object* v___x_3881_; lean_object* v___x_3882_; lean_object* v___x_3883_; lean_object* v___x_3884_; lean_object* v___x_3885_; lean_object* v___x_3886_; lean_object* v___x_3887_; lean_object* v___x_3888_; lean_object* v___y_3889_; uint8_t v___y_3890_; 
v___x_3881_ = lean_obj_once(&l_Lean_Elab_WF_preprocess___lam__2___closed__16, &l_Lean_Elab_WF_preprocess___lam__2___closed__16_once, _init_l_Lean_Elab_WF_preprocess___lam__2___closed__16);
v___x_3882_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3882_, 0, v___x_3880_);
lean_ctor_set(v___x_3882_, 1, v___x_3881_);
v___x_3883_ = l_Lean_indentExpr(v_expr_3850_);
v___x_3884_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3884_, 0, v___x_3882_);
lean_ctor_set(v___x_3884_, 1, v___x_3883_);
v___x_3885_ = lean_obj_once(&l_Lean_Elab_WF_preprocess___lam__2___closed__18, &l_Lean_Elab_WF_preprocess___lam__2___closed__18_once, _init_l_Lean_Elab_WF_preprocess___lam__2___closed__18);
v___x_3886_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3886_, 0, v___x_3884_);
lean_ctor_set(v___x_3886_, 1, v___x_3885_);
lean_inc(v___y_3858_);
v___x_3887_ = l_Lean_indentExpr(v___y_3858_);
v___x_3888_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3888_, 0, v___x_3886_);
lean_ctor_set(v___x_3888_, 1, v___x_3887_);
{
struct lean_results_1 _res = l_Lean_addTrace___at___00Lean_Elab_WF_preprocess_spec__4(v___x_3874_, v___x_3888_, v___y_3816_, v___y_3817_, v___y_3818_, v___y_3819_);
v___y_3889_ = _res.v0;
v___y_3890_ = _res.v1;
}
if (v___y_3890_ == 0)
{
lean_dec(v___y_3889_);
v___y_3861_ = v___y_3816_;
v___y_3862_ = v___y_3817_;
v___y_3863_ = v___y_3818_;
v___y_3864_ = v___y_3819_;
goto v___jp_3860_;
}
else
{
uint8_t v_tag_3891_; 
lean_dec(v___y_3858_);
lean_del_object(v___x_3854_);
lean_dec(v_proof_x3f_3851_);
lean_dec_ref(v_xs_3814_);
v_tag_3891_ = 1;
struct lean_results_1 _res = {v___y_3889_, v_tag_3891_};
return _res;
}
}
}
}
v___jp_3860_:
{
lean_object* v___x_3866_; 
if (v_isShared_3855_ == 0)
{
lean_ctor_set(v___x_3854_, 0, v___y_3858_);
v___x_3866_ = v___x_3854_;
goto v_reusejp_3865_;
}
else
{
lean_object* v_reuseFailAlloc_3869_; 
v_reuseFailAlloc_3869_ = lean_alloc_ctor(0, 2, 1);
lean_ctor_set(v_reuseFailAlloc_3869_, 0, v___y_3858_);
lean_ctor_set(v_reuseFailAlloc_3869_, 1, v_proof_x3f_3851_);
lean_ctor_set_uint8(v_reuseFailAlloc_3869_, sizeof(void*)*2, v_cache_3852_);
v___x_3866_ = v_reuseFailAlloc_3869_;
goto v_reusejp_3865_;
}
v_reusejp_3865_:
{
lean_object* v___y_3867_; uint8_t v___y_3868_; 
{
struct lean_results_1 _res = l_Lean_Meta_Simp_Result_addLambdas(v___x_3866_, v_xs_3814_, v___y_3861_, v___y_3862_, v___y_3863_, v___y_3864_);
v___y_3867_ = _res.v0;
v___y_3868_ = _res.v1;
}
lean_dec_ref(v_xs_3814_);
struct lean_results_1 _res = {v___y_3867_, v___y_3868_};
return _res;
}
}
}
else
{
uint8_t v_tag_3893_; 
lean_del_object(v___x_3854_);
lean_dec(v_proof_x3f_3851_);
lean_dec_ref(v_expr_3850_);
lean_del_object(v___x_3848_);
lean_dec_ref(v___x_3825_);
lean_dec_ref(v_xs_3814_);
v_tag_3893_ = 1;
struct lean_results_1 _res = {v___y_3858_, v_tag_3893_};
return _res;
}
}
else
{
uint8_t v_tag_3894_; 
lean_del_object(v___x_3854_);
lean_dec(v_proof_x3f_3851_);
lean_dec_ref(v_expr_3850_);
lean_del_object(v___x_3848_);
lean_dec_ref(v___x_3825_);
lean_dec_ref(v_xs_3814_);
v_tag_3894_ = 1;
struct lean_results_1 _res = {v___y_3856_, v_tag_3894_};
return _res;
}
}
}
}
else
{
uint8_t v_tag_3898_; 
lean_dec_ref(v___x_3825_);
lean_dec_ref(v_xs_3814_);
lean_dec_ref(v___f_3813_);
lean_dec_ref(v___f_3812_);
v_tag_3898_ = 1;
struct lean_results_1 _res = {v___y_3844_, v_tag_3898_};
return _res;
}
}
else
{
uint8_t v_tag_3899_; 
lean_dec(v___y_3835_);
lean_dec_ref(v___x_3825_);
lean_dec_ref(v_xs_3814_);
lean_dec_ref(v___f_3813_);
lean_dec_ref(v___f_3812_);
v_tag_3899_ = 1;
struct lean_results_1 _res = {v___y_3837_, v_tag_3899_};
return _res;
}
}
else
{
uint8_t v_tag_3900_; 
lean_dec_ref(v___x_3825_);
lean_dec_ref(v_xs_3814_);
lean_dec_ref(v___f_3813_);
lean_dec_ref(v___f_3812_);
v_tag_3900_ = 1;
struct lean_results_1 _res = {v___y_3835_, v_tag_3900_};
return _res;
}
}
else
{
uint8_t v_tag_3901_; 
lean_dec_ref(v___x_3825_);
lean_dec_ref(v_xs_3814_);
lean_dec_ref(v___f_3813_);
lean_dec_ref(v___f_3812_);
v_tag_3901_ = 1;
struct lean_results_1 _res = {v___y_3832_, v_tag_3901_};
return _res;
}
}
else
{
uint8_t v_tag_3902_; 
lean_dec_ref(v___x_3825_);
lean_dec_ref(v_xs_3814_);
lean_dec_ref(v___f_3813_);
lean_dec_ref(v___f_3812_);
v_tag_3902_ = 1;
struct lean_results_1 _res = {v___y_3828_, v_tag_3902_};
return _res;
}
}
else
{
uint8_t v_tag_3903_; 
lean_dec_ref(v_xs_3814_);
lean_dec_ref(v___f_3813_);
lean_dec_ref(v___f_3812_);
lean_dec_ref(v_a_3810_);
v_tag_3903_ = 1;
struct lean_results_1 _res = {v___y_3823_, v_tag_3903_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_WF_preprocess___lam__2___boxed(lean_object* v_a_3904_, lean_object* v___x_3905_, lean_object* v___f_3906_, lean_object* v___f_3907_, lean_object* v_xs_3908_, lean_object* v_x_3909_, lean_object* v___y_3910_, lean_object* v___y_3911_, lean_object* v___y_3912_, lean_object* v___y_3913_, lean_object* v___y_3914_){
_start:
{
uint8_t v___x_12704__boxed_3915_; lean_object* v_res_3916_; 
v___x_12704__boxed_3915_ = lean_unbox(v___x_3905_);
{
struct lean_results_1 _res = l_Lean_Elab_WF_preprocess___lam__2(v_a_3904_, v___x_12704__boxed_3915_, v___f_3906_, v___f_3907_, v_xs_3908_, v_x_3909_, v___y_3910_, v___y_3911_, v___y_3912_, v___y_3913_);
v_res_3916_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3916_, 0, _res.v0);
}
lean_dec(v___y_3913_);
lean_dec_ref(v___y_3912_);
lean_dec(v___y_3911_);
lean_dec_ref(v___y_3910_);
lean_dec_ref(v_x_3909_);
return v_res_3916_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_WF_preprocess(lean_object* v_e_3918_, lean_object* v_a_3919_, lean_object* v_a_3920_, lean_object* v_a_3921_, lean_object* v_a_3922_){
_start:
{
lean_object* v___x_3924_; lean_object* v___x_3925_; uint8_t v___x_3926_; uint8_t v___x_3927_; 
v___x_3924_ = l_Lean_Core_instMonadOptionsCoreM_checkedOptions(v_a_3921_);
v___x_3925_ = l_Lean_wf_preprocess;
v___x_3926_ = l_Lean_Option_get___at___00Lean_Elab_WF_preprocess_spec__0(v___x_3924_, v___x_3925_);
lean_dec_ref(v___x_3924_);
v___x_3927_ = 1;
if (v___x_3926_ == 0)
{
lean_object* v___x_3928_; lean_object* v___x_3929_; uint8_t v_tag_3930_; 
v___x_3928_ = lean_box(0);
v___x_3929_ = lean_alloc_ctor(0, 2, 1);
lean_ctor_set(v___x_3929_, 0, v_e_3918_);
lean_ctor_set(v___x_3929_, 1, v___x_3928_);
lean_ctor_set_uint8(v___x_3929_, sizeof(void*)*2, v___x_3927_);
v_tag_3930_ = 0;
struct lean_results_1 _res = {v___x_3929_, v_tag_3930_};
return _res;
}
else
{
lean_object* v___f_3931_; lean_object* v___f_3932_; lean_object* v___y_3933_; uint8_t v___y_3934_; 
v___f_3931_ = ((lean_object*)(l_Lean_Elab_WF_preprocess___closed__0));
v___f_3932_ = ((lean_object*)(l___private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_Elab_WF_nonPropHaveToLet___closed__0));
{
struct lean_results_1 _res = l_Lean_Meta_letToHave(v_e_3918_, v_a_3919_, v_a_3920_, v_a_3921_, v_a_3922_);
v___y_3933_ = _res.v0;
v___y_3934_ = _res.v1;
}
if (v___y_3934_ == 0)
{
lean_object* v___x_3935_; lean_object* v___f_3936_; uint8_t v___x_3937_; 
v___x_3935_ = lean_box(v___x_3927_);
lean_inc(v___y_3933_);
v___f_3936_ = lean_alloc_closure((void*)(l_Lean_Elab_WF_preprocess___lam__2___boxed), 11, 4);
lean_closure_set(v___f_3936_, 0, v___y_3933_);
lean_closure_set(v___f_3936_, 1, v___x_3935_);
lean_closure_set(v___f_3936_, 2, v___f_3931_);
lean_closure_set(v___f_3936_, 3, v___f_3932_);
v___x_3937_ = 0;
return l_Lean_Meta_lambdaTelescope___at___00Lean_Elab_WF_preprocess_spec__5___redArg(v___y_3933_, v___f_3936_, v___x_3937_, v_a_3919_, v_a_3920_, v_a_3921_, v_a_3922_);
}
else
{
uint8_t v_tag_3940_; 
v_tag_3940_ = 1;
struct lean_results_1 _res = {v___y_3933_, v_tag_3940_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_WF_preprocess___boxed(lean_object* v_e_3941_, lean_object* v_a_3942_, lean_object* v_a_3943_, lean_object* v_a_3944_, lean_object* v_a_3945_, lean_object* v_a_3946_){
_start:
{
lean_object* v_res_3947_; 
{
struct lean_results_1 _res = l_Lean_Elab_WF_preprocess(v_e_3941_, v_a_3942_, v_a_3943_, v_a_3944_, v_a_3945_);
v_res_3947_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3947_, 0, _res.v0);
}
lean_dec(v_a_3945_);
lean_dec_ref(v_a_3944_);
lean_dec(v_a_3943_);
lean_dec_ref(v_a_3942_);
return v_res_3947_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwMaxRecDepthAt___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Elab_WF_preprocess_spec__3_spec__3_spec__7_spec__9(lean_object* v_00_u03b1_3948_, lean_object* v_ref_3949_, lean_object* v___y_3950_, lean_object* v___y_3951_){
_start:
{
return l_Lean_throwMaxRecDepthAt___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Elab_WF_preprocess_spec__3_spec__3_spec__7_spec__9___redArg(v_ref_3949_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwMaxRecDepthAt___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Elab_WF_preprocess_spec__3_spec__3_spec__7_spec__9___boxed(lean_object* v_00_u03b1_3955_, lean_object* v_ref_3956_, lean_object* v___y_3957_, lean_object* v___y_3958_, lean_object* v___y_3959_){
_start:
{
lean_object* v_res_3960_; 
{
struct lean_results_1 _res = l_Lean_throwMaxRecDepthAt___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Elab_WF_preprocess_spec__3_spec__3_spec__7_spec__9(v_00_u03b1_3955_, v_ref_3956_, v___y_3957_, v___y_3958_);
v_res_3960_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3960_, 0, _res.v0);
}
lean_dec(v___y_3958_);
lean_dec_ref(v___y_3957_);
return v_res_3960_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwInterruptException___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Elab_WF_preprocess_spec__3_spec__3_spec__7_spec__10(lean_object* v_00_u03b1_3961_, lean_object* v___y_3962_, lean_object* v___y_3963_){
_start:
{
return l_Lean_throwInterruptException___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Elab_WF_preprocess_spec__3_spec__3_spec__7_spec__10___redArg();
}
}
LEAN_EXPORT lean_object* l_Lean_throwInterruptException___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Elab_WF_preprocess_spec__3_spec__3_spec__7_spec__10___boxed(lean_object* v_00_u03b1_3967_, lean_object* v___y_3968_, lean_object* v___y_3969_, lean_object* v___y_3970_){
_start:
{
lean_object* v_res_3971_; 
{
struct lean_results_1 _res = l_Lean_throwInterruptException___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Elab_WF_preprocess_spec__3_spec__3_spec__7_spec__10(v_00_u03b1_3967_, v___y_3968_, v___y_3969_);
v_res_3971_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3971_, 0, _res.v0);
}
lean_dec(v___y_3969_);
lean_dec_ref(v___y_3968_);
return v_res_3971_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Elab_WF_preprocess_spec__3_spec__3_spec__7(lean_object* v_00_u03b1_3972_, lean_object* v_x_3973_, lean_object* v___y_3974_, lean_object* v___y_3975_, lean_object* v___y_3976_, lean_object* v___y_3977_, lean_object* v___y_3978_){
_start:
{
return l_Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Elab_WF_preprocess_spec__3_spec__3_spec__7___redArg(v_x_3973_, v___y_3974_, v___y_3975_, v___y_3976_, v___y_3977_, v___y_3978_);
}
}
LEAN_EXPORT lean_object* l_Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Elab_WF_preprocess_spec__3_spec__3_spec__7___boxed(lean_object* v_00_u03b1_3982_, lean_object* v_x_3983_, lean_object* v___y_3984_, lean_object* v___y_3985_, lean_object* v___y_3986_, lean_object* v___y_3987_, lean_object* v___y_3988_, lean_object* v___y_3989_){
_start:
{
lean_object* v_res_3990_; 
{
struct lean_results_1 _res = l_Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Elab_WF_preprocess_spec__3_spec__3_spec__7(v_00_u03b1_3982_, v_x_3983_, v___y_3984_, v___y_3985_, v___y_3986_, v___y_3987_, v___y_3988_);
v_res_3990_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3990_, 0, _res.v0);
}
lean_dec(v___y_3988_);
lean_dec_ref(v___y_3987_);
lean_dec(v___y_3986_);
lean_dec_ref(v___y_3985_);
lean_dec(v___y_3984_);
return v_res_3990_;
}
}
lean_object* runtime_initialize_Lean_Elab_Tactic_Simp(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lean_Elab_PreDefinition_WF_Preprocess(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Lean_Elab_Tactic_Simp(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_initFn_00___x40_Lean_Elab_PreDefinition_WF_Preprocess_4121217895____hygCtx___hyg_4____boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
l_Lean_wf_preprocess = lean_io_result_get_value(res);
lean_mark_persistent(l_Lean_wf_preprocess);
lean_dec_ref(res);
res = l___private_Lean_Elab_PreDefinition_WF_Preprocess_0__Lean_Elab_WF_initFn_00___x40_Lean_Elab_PreDefinition_WF_Preprocess_1389474921____hygCtx___hyg_2____boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
l_Lean_Elab_WF_wfPreprocessSimpExtension = lean_io_result_get_value(res);
lean_mark_persistent(l_Lean_Elab_WF_wfPreprocessSimpExtension);
lean_dec_ref(res);
res = l___private_Lean_Elab_PreDefinition_WF_Preprocess_0____regBuiltin_Lean_Elab_WF_paramProj_declare__28_00___x40_Lean_Elab_PreDefinition_WF_Preprocess_3392239133____hygCtx___hyg_10____boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Elab_PreDefinition_WF_Preprocess_0____regBuiltin_Lean_Elab_WF_paramMatcher_declare__33_00___x40_Lean_Elab_PreDefinition_WF_Preprocess_2646010003____hygCtx___hyg_10____boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Elab_PreDefinition_WF_Preprocess_0____regBuiltin_Lean_Elab_WF_paramLet_declare__62_00___x40_Lean_Elab_PreDefinition_WF_Preprocess_2527999769____hygCtx___hyg_10____boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lean_Elab_PreDefinition_WF_Preprocess(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Lean_Elab_Tactic_Simp(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lean_Elab_PreDefinition_WF_Preprocess(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Lean_Elab_Tactic_Simp(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Elab_PreDefinition_WF_Preprocess(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lean_Elab_PreDefinition_WF_Preprocess(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lean_Elab_PreDefinition_WF_Preprocess(builtin);
}
#ifdef __cplusplus
}
#endif
