// Lean compiler output
// Module: Lean.Elab.ComputedFields
// Imports: public import Lean.Meta.Constructions.CasesOn public import Lean.Compiler.ImplementedByAttr import Lean.Compiler.Specialize import Lean.Compiler.LCNF.ToImpureType public import Lean.Elab.PreDefinition.WF.Eqns import Lean.Compiler.ExternAttr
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
lean_object* lean_array_get_size(lean_object*);
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
extern lean_object* l_Lean_instInhabitedExpr;
lean_object* l_instInhabitedOfMonad___redArg(lean_object*, lean_object*);
lean_object* l_Pi_instInhabited___redArg___lam__0(lean_object*, lean_object*);
lean_object* lean_array_get(lean_object*, lean_object*, lean_object*);
struct lean_results_1 {
lean_object* v0;
uint8_t v1;
};
struct lean_results_1 l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalDeclImp(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr1(lean_object*);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
struct lean_results_1 l_Lean_Meta_mkAppOptM(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_panic_fn_borrowed(lean_object*, lean_object*);
lean_object* lean_st_ref_get(lean_object*);
lean_object* l_Lean_Environment_setRecordingDeps(lean_object*, uint8_t);
lean_object* l_Lean_stringToMessageData(lean_object*);
struct lean_results_1 l___private_Lean_Meta_Basic_0__Lean_Meta_forallTelescopeReducingAuxAux(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Array_toSubarray___redArg(lean_object*, lean_object*, lean_object*);
size_t lean_array_size(lean_object*);
size_t lean_usize_add(size_t, size_t);
uint8_t lean_usize_dec_lt(size_t, size_t);
lean_object* lean_array_uget_borrowed(lean_object*, size_t);
lean_object* lean_array_fget(lean_object*, lean_object*);
lean_object* lean_nat_add(lean_object*, lean_object*);
uint8_t l_Lean_isExtern(lean_object*, lean_object*);
lean_object* lean_array_mk(lean_object*);
lean_object* lean_array_uget(lean_object*, size_t);
lean_object* lean_array_uset(lean_object*, size_t, lean_object*);
lean_object* l_Lean_mkConst(lean_object*, lean_object*);
lean_object* l_Lean_MessageData_ofConstName(lean_object*, uint8_t);
lean_object* l_Lean_PersistentHashMap_mkEmptyEntriesArray___redArg();
lean_object* l_Lean_Environment_findAsync_x3f(lean_object*, lean_object*, uint8_t);
lean_object* l_Lean_AsyncConstantInfo_toConstantInfo(lean_object*);
lean_object* l_mkPanicMessageWithDecl(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Compiler_LCNF_ctorHasRelevantField(lean_object*, lean_object*, lean_object*);
lean_object* l_Array_append___redArg(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_mkLambdaFVars(lean_object*, lean_object*, uint8_t, uint8_t, uint8_t, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_mkAppN(lean_object*, lean_object*);
lean_object* l_Lean_Expr_getAppFn(lean_object*);
lean_object* l_Lean_Expr_constName_x21(lean_object*);
lean_object* l_Lean_Meta_instInhabitedMetaM___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_FVarId_getDecl___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_addZetaDeltaFVarId___redArg(lean_object*, lean_object*);
uint8_t l_Lean_LocalDecl_isImplementationDetail(lean_object*);
lean_object* l_Lean_Meta_Context_config(lean_object*);
uint8_t l___private_Lean_Data_Name_0__Lean_Name_quickCmpImpl(lean_object*, lean_object*);
lean_object* l_Lean_MetavarContext_getExprAssignmentCore_x3f(lean_object*, lean_object*);
struct lean_results_1 l___private_Lean_Meta_WHNF_0__Lean_Meta_whnfCore_go(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_Expr_occurs(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_unfoldDefinition_x3f(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_MessageData_ofName(lean_object*);
lean_object* l_Lean_isInductiveCore_x3f(lean_object*, lean_object*);
lean_object* lean_mk_array(lean_object*, lean_object*);
extern lean_object* l_Lean_Elab_WF_eqnInfoExt;
lean_object* l_Lean_MapDeclarationExtension_find_x3f___redArg(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t);
lean_object* l_Lean_Expr_constLevels_x21(lean_object*);
lean_object* l_Lean_Expr_instantiateLevelParams(lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_Expr_isApp(lean_object*);
lean_object* l_Lean_Expr_getAppNumArgs(lean_object*);
lean_object* l___private_Lean_Expr_0__Lean_Expr_getAppArgsAux(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_unfoldDefinition(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_infer_type(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Environment_header(lean_object*);
lean_object* lean_st_ref_take(lean_object*);
lean_object* l_Lean_Environment_setExporting(lean_object*, uint8_t);
lean_object* lean_st_ref_put(lean_object*, lean_object*);
lean_object* l_Lean_Name_append(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Compiler_setImplementedBy(lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_mkForallFVars(lean_object*, lean_object*, uint8_t, uint8_t, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_mkCasesOnName(lean_object*);
struct lean_results_1 l_Lean_addDecl(lean_object*, uint8_t, lean_object*, lean_object*);
lean_object* l_Lean_Compiler_getInlineAttribute_x3f(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_setInlineAttribute(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_compileDecls(lean_object*, uint8_t, lean_object*, lean_object*);
lean_object* l_Lean_MessageLog_add(lean_object*, lean_object*);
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
lean_object* l_Lean_Name_mkStr4(lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_addBuiltinDocString(lean_object*, lean_object*);
struct lean_results_1 l___private_Lean_Meta_Basic_0__Lean_Meta_withLetDeclImp(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_array_get_borrowed(lean_object*, lean_object*, lean_object*);
lean_object* lean_array_fget_borrowed(lean_object*, lean_object*);
lean_object* l_List_reverse___redArg(lean_object*);
lean_object* l_Lean_mkLevelParam(lean_object*);
uint8_t lean_nat_dec_le(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_mkAppM(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Name_updatePrefix(lean_object*, lean_object*);
size_t lean_usize_of_nat(lean_object*);
uint8_t lean_usize_dec_eq(size_t, size_t);
lean_object* l_Lean_Expr_fvarId_x21(lean_object*);
uint8_t l_Lean_Expr_containsFVar(lean_object*, lean_object*);
lean_object* l_Lean_MessageData_ofExpr(lean_object*);
lean_object* l_Lean_indentExpr(lean_object*);
lean_object* l_ReaderT_instMonad___redArg(lean_object*);
struct lean_results_1 l_Lean_mkCasesOn(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_instantiateForall(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_Compiler_hasSpecializeAttribute(lean_object*, lean_object*);
uint8_t l_Lean_Compiler_hasMacroInlineAttribute(lean_object*, lean_object*);
lean_object* l___private_Lean_Environment_0__Lean_EnvExtension_modifyStateCore(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t);
lean_object* l___private_Lean_Environment_0__Lean_EnvExtension_panicUnloggedWrite(lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_EnvExtension_asyncMayModify___redArg(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Environment_asyncPrefix_x3f(lean_object*);
extern lean_object* l_Lean_MessageData_nil;
lean_object* l_Lean_Environment_getModuleIdxFor_x3f(lean_object*, lean_object*);
struct lean_results_1 l_Lean_addBuiltinDeclarationRanges(lean_object*, lean_object*);
extern lean_object* l_Lean_Compiler_nospecializeAttr;
struct lean_results_1 l_Lean_registerTagAttribute(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, uint8_t);
uint8_t l_Lean_TagAttribute_hasTag(lean_object*, lean_object*, lean_object*);
lean_object* l_List_lengthTR___redArg(lean_object*);
static lean_once_cell_t l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Elab_ComputedFields_0__Lean_Elab_ComputedFields_initFn_00___x40_Lean_Elab_ComputedFields_4242877025____hygCtx___hyg_2__spec__0_spec__0___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Elab_ComputedFields_0__Lean_Elab_ComputedFields_initFn_00___x40_Lean_Elab_ComputedFields_4242877025____hygCtx___hyg_2__spec__0_spec__0___closed__0;
static lean_once_cell_t l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Elab_ComputedFields_0__Lean_Elab_ComputedFields_initFn_00___x40_Lean_Elab_ComputedFields_4242877025____hygCtx___hyg_2__spec__0_spec__0___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Elab_ComputedFields_0__Lean_Elab_ComputedFields_initFn_00___x40_Lean_Elab_ComputedFields_4242877025____hygCtx___hyg_2__spec__0_spec__0___closed__1;
static lean_once_cell_t l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Elab_ComputedFields_0__Lean_Elab_ComputedFields_initFn_00___x40_Lean_Elab_ComputedFields_4242877025____hygCtx___hyg_2__spec__0_spec__0___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Elab_ComputedFields_0__Lean_Elab_ComputedFields_initFn_00___x40_Lean_Elab_ComputedFields_4242877025____hygCtx___hyg_2__spec__0_spec__0___closed__2;
static lean_once_cell_t l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Elab_ComputedFields_0__Lean_Elab_ComputedFields_initFn_00___x40_Lean_Elab_ComputedFields_4242877025____hygCtx___hyg_2__spec__0_spec__0___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Elab_ComputedFields_0__Lean_Elab_ComputedFields_initFn_00___x40_Lean_Elab_ComputedFields_4242877025____hygCtx___hyg_2__spec__0_spec__0___closed__3;
static lean_once_cell_t l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Elab_ComputedFields_0__Lean_Elab_ComputedFields_initFn_00___x40_Lean_Elab_ComputedFields_4242877025____hygCtx___hyg_2__spec__0_spec__0___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Elab_ComputedFields_0__Lean_Elab_ComputedFields_initFn_00___x40_Lean_Elab_ComputedFields_4242877025____hygCtx___hyg_2__spec__0_spec__0___closed__4;
static lean_once_cell_t l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Elab_ComputedFields_0__Lean_Elab_ComputedFields_initFn_00___x40_Lean_Elab_ComputedFields_4242877025____hygCtx___hyg_2__spec__0_spec__0___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Elab_ComputedFields_0__Lean_Elab_ComputedFields_initFn_00___x40_Lean_Elab_ComputedFields_4242877025____hygCtx___hyg_2__spec__0_spec__0___closed__5;
LEAN_EXPORT struct lean_results_1 l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Elab_ComputedFields_0__Lean_Elab_ComputedFields_initFn_00___x40_Lean_Elab_ComputedFields_4242877025____hygCtx___hyg_2__spec__0_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Elab_ComputedFields_0__Lean_Elab_ComputedFields_initFn_00___x40_Lean_Elab_ComputedFields_4242877025____hygCtx___hyg_2__spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00__private_Lean_Elab_ComputedFields_0__Lean_Elab_ComputedFields_initFn_00___x40_Lean_Elab_ComputedFields_4242877025____hygCtx___hyg_2__spec__0___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00__private_Lean_Elab_ComputedFields_0__Lean_Elab_ComputedFields_initFn_00___x40_Lean_Elab_ComputedFields_4242877025____hygCtx___hyg_2__spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Elab_ComputedFields_0__Lean_Elab_ComputedFields_initFn___lam__0___closed__0_00___x40_Lean_Elab_ComputedFields_4242877025____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 84, .m_capacity = 84, .m_length = 83, .m_data = "The `[computed_field]` attribute can only be used in the with-block of an inductive"};
static const lean_object* l___private_Lean_Elab_ComputedFields_0__Lean_Elab_ComputedFields_initFn___lam__0___closed__0_00___x40_Lean_Elab_ComputedFields_4242877025____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Elab_ComputedFields_0__Lean_Elab_ComputedFields_initFn___lam__0___closed__0_00___x40_Lean_Elab_ComputedFields_4242877025____hygCtx___hyg_2__value;
static lean_once_cell_t l___private_Lean_Elab_ComputedFields_0__Lean_Elab_ComputedFields_initFn___lam__0___closed__1_00___x40_Lean_Elab_ComputedFields_4242877025____hygCtx___hyg_2__once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Elab_ComputedFields_0__Lean_Elab_ComputedFields_initFn___lam__0___closed__1_00___x40_Lean_Elab_ComputedFields_4242877025____hygCtx___hyg_2_;
static const lean_string_object l___private_Lean_Elab_ComputedFields_0__Lean_Elab_ComputedFields_initFn___lam__0___closed__2_00___x40_Lean_Elab_ComputedFields_4242877025____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 26, .m_capacity = 26, .m_length = 25, .m_data = "elaboratingComputedFields"};
static const lean_object* l___private_Lean_Elab_ComputedFields_0__Lean_Elab_ComputedFields_initFn___lam__0___closed__2_00___x40_Lean_Elab_ComputedFields_4242877025____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Elab_ComputedFields_0__Lean_Elab_ComputedFields_initFn___lam__0___closed__2_00___x40_Lean_Elab_ComputedFields_4242877025____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Elab_ComputedFields_0__Lean_Elab_ComputedFields_initFn___lam__0___closed__3_00___x40_Lean_Elab_ComputedFields_4242877025____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Elab_ComputedFields_0__Lean_Elab_ComputedFields_initFn___lam__0___closed__2_00___x40_Lean_Elab_ComputedFields_4242877025____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(43, 7, 196, 5, 246, 241, 200, 84)}};
static const lean_object* l___private_Lean_Elab_ComputedFields_0__Lean_Elab_ComputedFields_initFn___lam__0___closed__3_00___x40_Lean_Elab_ComputedFields_4242877025____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Elab_ComputedFields_0__Lean_Elab_ComputedFields_initFn___lam__0___closed__3_00___x40_Lean_Elab_ComputedFields_4242877025____hygCtx___hyg_2__value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_ComputedFields_0__Lean_Elab_ComputedFields_initFn___lam__0_00___x40_Lean_Elab_ComputedFields_4242877025____hygCtx___hyg_2_(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_ComputedFields_0__Lean_Elab_ComputedFields_initFn___lam__0_00___x40_Lean_Elab_ComputedFields_4242877025____hygCtx___hyg_2____boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l___private_Lean_Elab_ComputedFields_0__Lean_Elab_ComputedFields_initFn___closed__0_00___x40_Lean_Elab_ComputedFields_4242877025____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Lean_Elab_ComputedFields_0__Lean_Elab_ComputedFields_initFn___lam__0_00___x40_Lean_Elab_ComputedFields_4242877025____hygCtx___hyg_2____boxed, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lean_Elab_ComputedFields_0__Lean_Elab_ComputedFields_initFn___closed__0_00___x40_Lean_Elab_ComputedFields_4242877025____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Elab_ComputedFields_0__Lean_Elab_ComputedFields_initFn___closed__0_00___x40_Lean_Elab_ComputedFields_4242877025____hygCtx___hyg_2__value;
static const lean_string_object l___private_Lean_Elab_ComputedFields_0__Lean_Elab_ComputedFields_initFn___closed__1_00___x40_Lean_Elab_ComputedFields_4242877025____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 15, .m_capacity = 15, .m_length = 14, .m_data = "computed_field"};
static const lean_object* l___private_Lean_Elab_ComputedFields_0__Lean_Elab_ComputedFields_initFn___closed__1_00___x40_Lean_Elab_ComputedFields_4242877025____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Elab_ComputedFields_0__Lean_Elab_ComputedFields_initFn___closed__1_00___x40_Lean_Elab_ComputedFields_4242877025____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Elab_ComputedFields_0__Lean_Elab_ComputedFields_initFn___closed__2_00___x40_Lean_Elab_ComputedFields_4242877025____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Elab_ComputedFields_0__Lean_Elab_ComputedFields_initFn___closed__1_00___x40_Lean_Elab_ComputedFields_4242877025____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(221, 37, 61, 12, 59, 99, 42, 244)}};
static const lean_object* l___private_Lean_Elab_ComputedFields_0__Lean_Elab_ComputedFields_initFn___closed__2_00___x40_Lean_Elab_ComputedFields_4242877025____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Elab_ComputedFields_0__Lean_Elab_ComputedFields_initFn___closed__2_00___x40_Lean_Elab_ComputedFields_4242877025____hygCtx___hyg_2__value;
static const lean_string_object l___private_Lean_Elab_ComputedFields_0__Lean_Elab_ComputedFields_initFn___closed__3_00___x40_Lean_Elab_ComputedFields_4242877025____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 53, .m_capacity = 53, .m_length = 52, .m_data = "Marks a function as a computed field of an inductive"};
static const lean_object* l___private_Lean_Elab_ComputedFields_0__Lean_Elab_ComputedFields_initFn___closed__3_00___x40_Lean_Elab_ComputedFields_4242877025____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Elab_ComputedFields_0__Lean_Elab_ComputedFields_initFn___closed__3_00___x40_Lean_Elab_ComputedFields_4242877025____hygCtx___hyg_2__value;
static const lean_string_object l___private_Lean_Elab_ComputedFields_0__Lean_Elab_ComputedFields_initFn___closed__4_00___x40_Lean_Elab_ComputedFields_4242877025____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Lean"};
static const lean_object* l___private_Lean_Elab_ComputedFields_0__Lean_Elab_ComputedFields_initFn___closed__4_00___x40_Lean_Elab_ComputedFields_4242877025____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Elab_ComputedFields_0__Lean_Elab_ComputedFields_initFn___closed__4_00___x40_Lean_Elab_ComputedFields_4242877025____hygCtx___hyg_2__value;
static const lean_string_object l___private_Lean_Elab_ComputedFields_0__Lean_Elab_ComputedFields_initFn___closed__5_00___x40_Lean_Elab_ComputedFields_4242877025____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Elab"};
static const lean_object* l___private_Lean_Elab_ComputedFields_0__Lean_Elab_ComputedFields_initFn___closed__5_00___x40_Lean_Elab_ComputedFields_4242877025____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Elab_ComputedFields_0__Lean_Elab_ComputedFields_initFn___closed__5_00___x40_Lean_Elab_ComputedFields_4242877025____hygCtx___hyg_2__value;
static const lean_string_object l___private_Lean_Elab_ComputedFields_0__Lean_Elab_ComputedFields_initFn___closed__6_00___x40_Lean_Elab_ComputedFields_4242877025____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 15, .m_capacity = 15, .m_length = 14, .m_data = "ComputedFields"};
static const lean_object* l___private_Lean_Elab_ComputedFields_0__Lean_Elab_ComputedFields_initFn___closed__6_00___x40_Lean_Elab_ComputedFields_4242877025____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Elab_ComputedFields_0__Lean_Elab_ComputedFields_initFn___closed__6_00___x40_Lean_Elab_ComputedFields_4242877025____hygCtx___hyg_2__value;
static const lean_string_object l___private_Lean_Elab_ComputedFields_0__Lean_Elab_ComputedFields_initFn___closed__7_00___x40_Lean_Elab_ComputedFields_4242877025____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 18, .m_capacity = 18, .m_length = 17, .m_data = "computedFieldAttr"};
static const lean_object* l___private_Lean_Elab_ComputedFields_0__Lean_Elab_ComputedFields_initFn___closed__7_00___x40_Lean_Elab_ComputedFields_4242877025____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Elab_ComputedFields_0__Lean_Elab_ComputedFields_initFn___closed__7_00___x40_Lean_Elab_ComputedFields_4242877025____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Elab_ComputedFields_0__Lean_Elab_ComputedFields_initFn___closed__8_00___x40_Lean_Elab_ComputedFields_4242877025____hygCtx___hyg_2__value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Elab_ComputedFields_0__Lean_Elab_ComputedFields_initFn___closed__4_00___x40_Lean_Elab_ComputedFields_4242877025____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Elab_ComputedFields_0__Lean_Elab_ComputedFields_initFn___closed__8_00___x40_Lean_Elab_ComputedFields_4242877025____hygCtx___hyg_2__value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_ComputedFields_0__Lean_Elab_ComputedFields_initFn___closed__8_00___x40_Lean_Elab_ComputedFields_4242877025____hygCtx___hyg_2__value_aux_0),((lean_object*)&l___private_Lean_Elab_ComputedFields_0__Lean_Elab_ComputedFields_initFn___closed__5_00___x40_Lean_Elab_ComputedFields_4242877025____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(52, 247, 248, 201, 92, 23, 188, 159)}};
static const lean_ctor_object l___private_Lean_Elab_ComputedFields_0__Lean_Elab_ComputedFields_initFn___closed__8_00___x40_Lean_Elab_ComputedFields_4242877025____hygCtx___hyg_2__value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_ComputedFields_0__Lean_Elab_ComputedFields_initFn___closed__8_00___x40_Lean_Elab_ComputedFields_4242877025____hygCtx___hyg_2__value_aux_1),((lean_object*)&l___private_Lean_Elab_ComputedFields_0__Lean_Elab_ComputedFields_initFn___closed__6_00___x40_Lean_Elab_ComputedFields_4242877025____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(61, 233, 103, 138, 4, 51, 157, 24)}};
static const lean_ctor_object l___private_Lean_Elab_ComputedFields_0__Lean_Elab_ComputedFields_initFn___closed__8_00___x40_Lean_Elab_ComputedFields_4242877025____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_ComputedFields_0__Lean_Elab_ComputedFields_initFn___closed__8_00___x40_Lean_Elab_ComputedFields_4242877025____hygCtx___hyg_2__value_aux_2),((lean_object*)&l___private_Lean_Elab_ComputedFields_0__Lean_Elab_ComputedFields_initFn___closed__7_00___x40_Lean_Elab_ComputedFields_4242877025____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(253, 92, 222, 191, 91, 60, 99, 108)}};
static const lean_object* l___private_Lean_Elab_ComputedFields_0__Lean_Elab_ComputedFields_initFn___closed__8_00___x40_Lean_Elab_ComputedFields_4242877025____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Elab_ComputedFields_0__Lean_Elab_ComputedFields_initFn___closed__8_00___x40_Lean_Elab_ComputedFields_4242877025____hygCtx___hyg_2__value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_ComputedFields_0__Lean_Elab_ComputedFields_initFn_00___x40_Lean_Elab_ComputedFields_4242877025____hygCtx___hyg_2_();
LEAN_EXPORT lean_object* l___private_Lean_Elab_ComputedFields_0__Lean_Elab_ComputedFields_initFn_00___x40_Lean_Elab_ComputedFields_4242877025____hygCtx___hyg_2____boxed(lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00__private_Lean_Elab_ComputedFields_0__Lean_Elab_ComputedFields_initFn_00___x40_Lean_Elab_ComputedFields_4242877025____hygCtx___hyg_2__spec__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00__private_Lean_Elab_ComputedFields_0__Lean_Elab_ComputedFields_initFn_00___x40_Lean_Elab_ComputedFields_4242877025____hygCtx___hyg_2__spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_ComputedFields_computedFieldAttr;
static const lean_string_object l___private_Lean_Elab_ComputedFields_0__Lean_Elab_ComputedFields_computedFieldAttr___regBuiltin_Lean_Elab_ComputedFields_computedFieldAttr_docString__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 537, .m_capacity = 537, .m_length = 528, .m_data = "Marks a function as a computed field of an inductive.\n\nComputed fields are specified in the with-block of an inductive type declaration. They can be used\nto allow certain values to be computed only once at the time of construction and then later be\naccessed immediately.\n\nExample:\n```\ninductive NatList where\n  | nil\n  | cons : Nat → NatList → NatList\nwith\n  @[computed_field] sum : NatList → Nat\n  | .nil => 0\n  | .cons x l => x + l.sum\n  @[computed_field] length : NatList → Nat\n  | .nil => 0\n  | .cons _ l => l.length + 1\n```"};
static const lean_object* l___private_Lean_Elab_ComputedFields_0__Lean_Elab_ComputedFields_computedFieldAttr___regBuiltin_Lean_Elab_ComputedFields_computedFieldAttr_docString__1___closed__0 = (const lean_object*)&l___private_Lean_Elab_ComputedFields_0__Lean_Elab_ComputedFields_computedFieldAttr___regBuiltin_Lean_Elab_ComputedFields_computedFieldAttr_docString__1___closed__0_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_ComputedFields_0__Lean_Elab_ComputedFields_computedFieldAttr___regBuiltin_Lean_Elab_ComputedFields_computedFieldAttr_docString__1();
LEAN_EXPORT lean_object* l___private_Lean_Elab_ComputedFields_0__Lean_Elab_ComputedFields_computedFieldAttr___regBuiltin_Lean_Elab_ComputedFields_computedFieldAttr_docString__1___boxed(lean_object*);
static const lean_ctor_object l___private_Lean_Elab_ComputedFields_0__Lean_Elab_ComputedFields_computedFieldAttr___regBuiltin_Lean_Elab_ComputedFields_computedFieldAttr_declRange__3___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(43) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l___private_Lean_Elab_ComputedFields_0__Lean_Elab_ComputedFields_computedFieldAttr___regBuiltin_Lean_Elab_ComputedFields_computedFieldAttr_declRange__3___closed__0 = (const lean_object*)&l___private_Lean_Elab_ComputedFields_0__Lean_Elab_ComputedFields_computedFieldAttr___regBuiltin_Lean_Elab_ComputedFields_computedFieldAttr_declRange__3___closed__0_value;
static const lean_ctor_object l___private_Lean_Elab_ComputedFields_0__Lean_Elab_ComputedFields_computedFieldAttr___regBuiltin_Lean_Elab_ComputedFields_computedFieldAttr_declRange__3___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(68) << 1) | 1)),((lean_object*)(((size_t)(102) << 1) | 1))}};
static const lean_object* l___private_Lean_Elab_ComputedFields_0__Lean_Elab_ComputedFields_computedFieldAttr___regBuiltin_Lean_Elab_ComputedFields_computedFieldAttr_declRange__3___closed__1 = (const lean_object*)&l___private_Lean_Elab_ComputedFields_0__Lean_Elab_ComputedFields_computedFieldAttr___regBuiltin_Lean_Elab_ComputedFields_computedFieldAttr_declRange__3___closed__1_value;
static const lean_ctor_object l___private_Lean_Elab_ComputedFields_0__Lean_Elab_ComputedFields_computedFieldAttr___regBuiltin_Lean_Elab_ComputedFields_computedFieldAttr_declRange__3___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*4 + 0, .m_other = 4, .m_tag = 0}, .m_objs = {((lean_object*)&l___private_Lean_Elab_ComputedFields_0__Lean_Elab_ComputedFields_computedFieldAttr___regBuiltin_Lean_Elab_ComputedFields_computedFieldAttr_declRange__3___closed__0_value),((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Elab_ComputedFields_0__Lean_Elab_ComputedFields_computedFieldAttr___regBuiltin_Lean_Elab_ComputedFields_computedFieldAttr_declRange__3___closed__1_value),((lean_object*)(((size_t)(102) << 1) | 1))}};
static const lean_object* l___private_Lean_Elab_ComputedFields_0__Lean_Elab_ComputedFields_computedFieldAttr___regBuiltin_Lean_Elab_ComputedFields_computedFieldAttr_declRange__3___closed__2 = (const lean_object*)&l___private_Lean_Elab_ComputedFields_0__Lean_Elab_ComputedFields_computedFieldAttr___regBuiltin_Lean_Elab_ComputedFields_computedFieldAttr_declRange__3___closed__2_value;
static const lean_ctor_object l___private_Lean_Elab_ComputedFields_0__Lean_Elab_ComputedFields_computedFieldAttr___regBuiltin_Lean_Elab_ComputedFields_computedFieldAttr_declRange__3___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(65) << 1) | 1)),((lean_object*)(((size_t)(19) << 1) | 1))}};
static const lean_object* l___private_Lean_Elab_ComputedFields_0__Lean_Elab_ComputedFields_computedFieldAttr___regBuiltin_Lean_Elab_ComputedFields_computedFieldAttr_declRange__3___closed__3 = (const lean_object*)&l___private_Lean_Elab_ComputedFields_0__Lean_Elab_ComputedFields_computedFieldAttr___regBuiltin_Lean_Elab_ComputedFields_computedFieldAttr_declRange__3___closed__3_value;
static const lean_ctor_object l___private_Lean_Elab_ComputedFields_0__Lean_Elab_ComputedFields_computedFieldAttr___regBuiltin_Lean_Elab_ComputedFields_computedFieldAttr_declRange__3___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(65) << 1) | 1)),((lean_object*)(((size_t)(36) << 1) | 1))}};
static const lean_object* l___private_Lean_Elab_ComputedFields_0__Lean_Elab_ComputedFields_computedFieldAttr___regBuiltin_Lean_Elab_ComputedFields_computedFieldAttr_declRange__3___closed__4 = (const lean_object*)&l___private_Lean_Elab_ComputedFields_0__Lean_Elab_ComputedFields_computedFieldAttr___regBuiltin_Lean_Elab_ComputedFields_computedFieldAttr_declRange__3___closed__4_value;
static const lean_ctor_object l___private_Lean_Elab_ComputedFields_0__Lean_Elab_ComputedFields_computedFieldAttr___regBuiltin_Lean_Elab_ComputedFields_computedFieldAttr_declRange__3___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*4 + 0, .m_other = 4, .m_tag = 0}, .m_objs = {((lean_object*)&l___private_Lean_Elab_ComputedFields_0__Lean_Elab_ComputedFields_computedFieldAttr___regBuiltin_Lean_Elab_ComputedFields_computedFieldAttr_declRange__3___closed__3_value),((lean_object*)(((size_t)(19) << 1) | 1)),((lean_object*)&l___private_Lean_Elab_ComputedFields_0__Lean_Elab_ComputedFields_computedFieldAttr___regBuiltin_Lean_Elab_ComputedFields_computedFieldAttr_declRange__3___closed__4_value),((lean_object*)(((size_t)(36) << 1) | 1))}};
static const lean_object* l___private_Lean_Elab_ComputedFields_0__Lean_Elab_ComputedFields_computedFieldAttr___regBuiltin_Lean_Elab_ComputedFields_computedFieldAttr_declRange__3___closed__5 = (const lean_object*)&l___private_Lean_Elab_ComputedFields_0__Lean_Elab_ComputedFields_computedFieldAttr___regBuiltin_Lean_Elab_ComputedFields_computedFieldAttr_declRange__3___closed__5_value;
static const lean_ctor_object l___private_Lean_Elab_ComputedFields_0__Lean_Elab_ComputedFields_computedFieldAttr___regBuiltin_Lean_Elab_ComputedFields_computedFieldAttr_declRange__3___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)&l___private_Lean_Elab_ComputedFields_0__Lean_Elab_ComputedFields_computedFieldAttr___regBuiltin_Lean_Elab_ComputedFields_computedFieldAttr_declRange__3___closed__2_value),((lean_object*)&l___private_Lean_Elab_ComputedFields_0__Lean_Elab_ComputedFields_computedFieldAttr___regBuiltin_Lean_Elab_ComputedFields_computedFieldAttr_declRange__3___closed__5_value)}};
static const lean_object* l___private_Lean_Elab_ComputedFields_0__Lean_Elab_ComputedFields_computedFieldAttr___regBuiltin_Lean_Elab_ComputedFields_computedFieldAttr_declRange__3___closed__6 = (const lean_object*)&l___private_Lean_Elab_ComputedFields_0__Lean_Elab_ComputedFields_computedFieldAttr___regBuiltin_Lean_Elab_ComputedFields_computedFieldAttr_declRange__3___closed__6_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_ComputedFields_0__Lean_Elab_ComputedFields_computedFieldAttr___regBuiltin_Lean_Elab_ComputedFields_computedFieldAttr_declRange__3();
LEAN_EXPORT lean_object* l___private_Lean_Elab_ComputedFields_0__Lean_Elab_ComputedFields_computedFieldAttr___regBuiltin_Lean_Elab_ComputedFields_computedFieldAttr_declRange__3___boxed(lean_object*);
static const lean_string_object l_Lean_Elab_ComputedFields_mkUnsafeCastTo___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "unsafeCast"};
static const lean_object* l_Lean_Elab_ComputedFields_mkUnsafeCastTo___closed__0 = (const lean_object*)&l_Lean_Elab_ComputedFields_mkUnsafeCastTo___closed__0_value;
static const lean_ctor_object l_Lean_Elab_ComputedFields_mkUnsafeCastTo___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Elab_ComputedFields_mkUnsafeCastTo___closed__0_value),LEAN_SCALAR_PTR_LITERAL(190, 168, 242, 108, 36, 6, 114, 127)}};
static const lean_object* l_Lean_Elab_ComputedFields_mkUnsafeCastTo___closed__1 = (const lean_object*)&l_Lean_Elab_ComputedFields_mkUnsafeCastTo___closed__1_value;
static lean_once_cell_t l_Lean_Elab_ComputedFields_mkUnsafeCastTo___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_ComputedFields_mkUnsafeCastTo___closed__2;
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_ComputedFields_mkUnsafeCastTo(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_ComputedFields_mkUnsafeCastTo___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_panic___at___00Lean_getConstInfoCtor___at___00Lean_Elab_ComputedFields_isScalarField_spec__0_spec__0___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_panic___at___00Lean_getConstInfoCtor___at___00Lean_Elab_ComputedFields_isScalarField_spec__0_spec__0___closed__0;
static const lean_closure_object l_panic___at___00Lean_getConstInfoCtor___at___00Lean_Elab_ComputedFields_isScalarField_spec__0_spec__0___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Core_instMonadCoreM___lam__0___boxed, .m_arity = 5, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_panic___at___00Lean_getConstInfoCtor___at___00Lean_Elab_ComputedFields_isScalarField_spec__0_spec__0___closed__1 = (const lean_object*)&l_panic___at___00Lean_getConstInfoCtor___at___00Lean_Elab_ComputedFields_isScalarField_spec__0_spec__0___closed__1_value;
static const lean_closure_object l_panic___at___00Lean_getConstInfoCtor___at___00Lean_Elab_ComputedFields_isScalarField_spec__0_spec__0___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Core_instMonadCoreM___lam__1___boxed, .m_arity = 7, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_panic___at___00Lean_getConstInfoCtor___at___00Lean_Elab_ComputedFields_isScalarField_spec__0_spec__0___closed__2 = (const lean_object*)&l_panic___at___00Lean_getConstInfoCtor___at___00Lean_Elab_ComputedFields_isScalarField_spec__0_spec__0___closed__2_value;
LEAN_EXPORT struct lean_results_1 l_panic___at___00Lean_getConstInfoCtor___at___00Lean_Elab_ComputedFields_isScalarField_spec__0_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_panic___at___00Lean_getConstInfoCtor___at___00Lean_Elab_ComputedFields_isScalarField_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_getConstInfoCtor___at___00Lean_Elab_ComputedFields_isScalarField_spec__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "`"};
static const lean_object* l_Lean_getConstInfoCtor___at___00Lean_Elab_ComputedFields_isScalarField_spec__0___closed__0 = (const lean_object*)&l_Lean_getConstInfoCtor___at___00Lean_Elab_ComputedFields_isScalarField_spec__0___closed__0_value;
static lean_once_cell_t l_Lean_getConstInfoCtor___at___00Lean_Elab_ComputedFields_isScalarField_spec__0___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_getConstInfoCtor___at___00Lean_Elab_ComputedFields_isScalarField_spec__0___closed__1;
static const lean_string_object l_Lean_getConstInfoCtor___at___00Lean_Elab_ComputedFields_isScalarField_spec__0___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 23, .m_capacity = 23, .m_length = 22, .m_data = "` is not a constructor"};
static const lean_object* l_Lean_getConstInfoCtor___at___00Lean_Elab_ComputedFields_isScalarField_spec__0___closed__2 = (const lean_object*)&l_Lean_getConstInfoCtor___at___00Lean_Elab_ComputedFields_isScalarField_spec__0___closed__2_value;
static lean_once_cell_t l_Lean_getConstInfoCtor___at___00Lean_Elab_ComputedFields_isScalarField_spec__0___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_getConstInfoCtor___at___00Lean_Elab_ComputedFields_isScalarField_spec__0___closed__3;
static const lean_string_object l_Lean_getConstInfoCtor___at___00Lean_Elab_ComputedFields_isScalarField_spec__0___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 13, .m_data = "Lean.MonadEnv"};
static const lean_object* l_Lean_getConstInfoCtor___at___00Lean_Elab_ComputedFields_isScalarField_spec__0___closed__4 = (const lean_object*)&l_Lean_getConstInfoCtor___at___00Lean_Elab_ComputedFields_isScalarField_spec__0___closed__4_value;
static const lean_string_object l_Lean_getConstInfoCtor___at___00Lean_Elab_ComputedFields_isScalarField_spec__0___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 13, .m_capacity = 13, .m_length = 12, .m_data = "Lean.isCtor\?"};
static const lean_object* l_Lean_getConstInfoCtor___at___00Lean_Elab_ComputedFields_isScalarField_spec__0___closed__5 = (const lean_object*)&l_Lean_getConstInfoCtor___at___00Lean_Elab_ComputedFields_isScalarField_spec__0___closed__5_value;
static const lean_string_object l_Lean_getConstInfoCtor___at___00Lean_Elab_ComputedFields_isScalarField_spec__0___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 34, .m_capacity = 34, .m_length = 33, .m_data = "unreachable code has been reached"};
static const lean_object* l_Lean_getConstInfoCtor___at___00Lean_Elab_ComputedFields_isScalarField_spec__0___closed__6 = (const lean_object*)&l_Lean_getConstInfoCtor___at___00Lean_Elab_ComputedFields_isScalarField_spec__0___closed__6_value;
static lean_once_cell_t l_Lean_getConstInfoCtor___at___00Lean_Elab_ComputedFields_isScalarField_spec__0___closed__7_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_getConstInfoCtor___at___00Lean_Elab_ComputedFields_isScalarField_spec__0___closed__7;
LEAN_EXPORT struct lean_results_1 l_Lean_getConstInfoCtor___at___00Lean_Elab_ComputedFields_isScalarField_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_getConstInfoCtor___at___00Lean_Elab_ComputedFields_isScalarField_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_ComputedFields_isScalarField(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_ComputedFields_isScalarField___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_Elab_ComputedFields_getComputedFieldValue_spec__1_spec__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_Elab_ComputedFields_getComputedFieldValue_spec__1_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_Elab_ComputedFields_getComputedFieldValue_spec__1___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Elab_ComputedFields_getComputedFieldValue_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_Meta_whnfEasyCases___at___00Lean_Meta_whnfHeadPred___at___00Lean_Elab_ComputedFields_getComputedFieldValue_spec__0_spec__0_spec__3___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_Meta_whnfEasyCases___at___00Lean_Meta_whnfHeadPred___at___00Lean_Elab_ComputedFields_getComputedFieldValue_spec__0_spec__0_spec__3___redArg___boxed(lean_object*, lean_object*);
static const lean_closure_object l_panic___at___00Lean_Meta_whnfEasyCases___at___00Lean_Meta_whnfHeadPred___at___00Lean_Elab_ComputedFields_getComputedFieldValue_spec__0_spec__0_spec__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Meta_instInhabitedMetaM___redArg___lam__0___boxed, .m_arity = 5, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_panic___at___00Lean_Meta_whnfEasyCases___at___00Lean_Meta_whnfHeadPred___at___00Lean_Elab_ComputedFields_getComputedFieldValue_spec__0_spec__0_spec__1___closed__0 = (const lean_object*)&l_panic___at___00Lean_Meta_whnfEasyCases___at___00Lean_Meta_whnfHeadPred___at___00Lean_Elab_ComputedFields_getComputedFieldValue_spec__0_spec__0_spec__1___closed__0_value;
LEAN_EXPORT struct lean_results_1 l_panic___at___00Lean_Meta_whnfEasyCases___at___00Lean_Meta_whnfHeadPred___at___00Lean_Elab_ComputedFields_getComputedFieldValue_spec__0_spec__0_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_panic___at___00Lean_Meta_whnfEasyCases___at___00Lean_Meta_whnfHeadPred___at___00Lean_Elab_ComputedFields_getComputedFieldValue_spec__0_spec__0_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_getExprMVarAssignment_x3f___at___00Lean_Meta_whnfEasyCases___at___00Lean_Meta_whnfHeadPred___at___00Lean_Elab_ComputedFields_getComputedFieldValue_spec__0_spec__0_spec__4___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_getExprMVarAssignment_x3f___at___00Lean_Meta_whnfEasyCases___at___00Lean_Meta_whnfHeadPred___at___00Lean_Elab_ComputedFields_getComputedFieldValue_spec__0_spec__0_spec__4___redArg___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Meta_whnfEasyCases___at___00Lean_Meta_whnfEasyCases___at___00Lean_Meta_whnfHeadPred___at___00Lean_Elab_ComputedFields_getComputedFieldValue_spec__0_spec__0_spec__2___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 25, .m_capacity = 25, .m_length = 24, .m_data = "loose bvar in expression"};
static const lean_object* l_Lean_Meta_whnfEasyCases___at___00Lean_Meta_whnfEasyCases___at___00Lean_Meta_whnfHeadPred___at___00Lean_Elab_ComputedFields_getComputedFieldValue_spec__0_spec__0_spec__2___closed__2 = (const lean_object*)&l_Lean_Meta_whnfEasyCases___at___00Lean_Meta_whnfEasyCases___at___00Lean_Meta_whnfHeadPred___at___00Lean_Elab_ComputedFields_getComputedFieldValue_spec__0_spec__0_spec__2___closed__2_value;
static const lean_string_object l_Lean_Meta_whnfEasyCases___at___00Lean_Meta_whnfEasyCases___at___00Lean_Meta_whnfHeadPred___at___00Lean_Elab_ComputedFields_getComputedFieldValue_spec__0_spec__0_spec__2___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 24, .m_capacity = 24, .m_length = 23, .m_data = "Lean.Meta.whnfEasyCases"};
static const lean_object* l_Lean_Meta_whnfEasyCases___at___00Lean_Meta_whnfEasyCases___at___00Lean_Meta_whnfHeadPred___at___00Lean_Elab_ComputedFields_getComputedFieldValue_spec__0_spec__0_spec__2___closed__1 = (const lean_object*)&l_Lean_Meta_whnfEasyCases___at___00Lean_Meta_whnfEasyCases___at___00Lean_Meta_whnfHeadPred___at___00Lean_Elab_ComputedFields_getComputedFieldValue_spec__0_spec__0_spec__2___closed__1_value;
static const lean_string_object l_Lean_Meta_whnfEasyCases___at___00Lean_Meta_whnfEasyCases___at___00Lean_Meta_whnfHeadPred___at___00Lean_Elab_ComputedFields_getComputedFieldValue_spec__0_spec__0_spec__2___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 15, .m_capacity = 15, .m_length = 14, .m_data = "Lean.Meta.WHNF"};
static const lean_object* l_Lean_Meta_whnfEasyCases___at___00Lean_Meta_whnfEasyCases___at___00Lean_Meta_whnfHeadPred___at___00Lean_Elab_ComputedFields_getComputedFieldValue_spec__0_spec__0_spec__2___closed__0 = (const lean_object*)&l_Lean_Meta_whnfEasyCases___at___00Lean_Meta_whnfEasyCases___at___00Lean_Meta_whnfHeadPred___at___00Lean_Elab_ComputedFields_getComputedFieldValue_spec__0_spec__0_spec__2___closed__0_value;
static lean_once_cell_t l_Lean_Meta_whnfEasyCases___at___00Lean_Meta_whnfEasyCases___at___00Lean_Meta_whnfHeadPred___at___00Lean_Elab_ComputedFields_getComputedFieldValue_spec__0_spec__0_spec__2___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_whnfEasyCases___at___00Lean_Meta_whnfEasyCases___at___00Lean_Meta_whnfHeadPred___at___00Lean_Elab_ComputedFields_getComputedFieldValue_spec__0_spec__0_spec__2___closed__3;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_whnfEasyCases___at___00Lean_Meta_whnfEasyCases___at___00Lean_Meta_whnfHeadPred___at___00Lean_Elab_ComputedFields_getComputedFieldValue_spec__0_spec__0_spec__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_whnfEasyCases___at___00Lean_Meta_whnfHeadPred___at___00Lean_Elab_ComputedFields_getComputedFieldValue_spec__0_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_whnfHeadPred___at___00Lean_Elab_ComputedFields_getComputedFieldValue_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_whnfHeadPred___at___00Lean_Elab_ComputedFields_getComputedFieldValue_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_whnfEasyCases___at___00Lean_Meta_whnfEasyCases___at___00Lean_Meta_whnfHeadPred___at___00Lean_Elab_ComputedFields_getComputedFieldValue_spec__0_spec__0_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_whnfEasyCases___at___00Lean_Meta_whnfHeadPred___at___00Lean_Elab_ComputedFields_getComputedFieldValue_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_getConstInfoInduct___at___00Lean_Elab_ComputedFields_getComputedFieldValue_spec__3___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 27, .m_capacity = 27, .m_length = 26, .m_data = "` is not an inductive type"};
static const lean_object* l_Lean_getConstInfoInduct___at___00Lean_Elab_ComputedFields_getComputedFieldValue_spec__3___closed__0 = (const lean_object*)&l_Lean_getConstInfoInduct___at___00Lean_Elab_ComputedFields_getComputedFieldValue_spec__3___closed__0_value;
static lean_once_cell_t l_Lean_getConstInfoInduct___at___00Lean_Elab_ComputedFields_getComputedFieldValue_spec__3___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_getConstInfoInduct___at___00Lean_Elab_ComputedFields_getComputedFieldValue_spec__3___closed__1;
LEAN_EXPORT struct lean_results_1 l_Lean_getConstInfoInduct___at___00Lean_Elab_ComputedFields_getComputedFieldValue_spec__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_getConstInfoInduct___at___00Lean_Elab_ComputedFields_getComputedFieldValue_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_panic___at___00Lean_getConstInfoCtor___at___00Lean_Elab_ComputedFields_getComputedFieldValue_spec__2_spec__4___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Meta_instMonadMetaM___lam__0___boxed, .m_arity = 7, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_panic___at___00Lean_getConstInfoCtor___at___00Lean_Elab_ComputedFields_getComputedFieldValue_spec__2_spec__4___closed__0 = (const lean_object*)&l_panic___at___00Lean_getConstInfoCtor___at___00Lean_Elab_ComputedFields_getComputedFieldValue_spec__2_spec__4___closed__0_value;
static const lean_closure_object l_panic___at___00Lean_getConstInfoCtor___at___00Lean_Elab_ComputedFields_getComputedFieldValue_spec__2_spec__4___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Meta_instMonadMetaM___lam__1___boxed, .m_arity = 9, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_panic___at___00Lean_getConstInfoCtor___at___00Lean_Elab_ComputedFields_getComputedFieldValue_spec__2_spec__4___closed__1 = (const lean_object*)&l_panic___at___00Lean_getConstInfoCtor___at___00Lean_Elab_ComputedFields_getComputedFieldValue_spec__2_spec__4___closed__1_value;
LEAN_EXPORT struct lean_results_1 l_panic___at___00Lean_getConstInfoCtor___at___00Lean_Elab_ComputedFields_getComputedFieldValue_spec__2_spec__4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_panic___at___00Lean_getConstInfoCtor___at___00Lean_Elab_ComputedFields_getComputedFieldValue_spec__2_spec__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_getConstInfoCtor___at___00Lean_Elab_ComputedFields_getComputedFieldValue_spec__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_getConstInfoCtor___at___00Lean_Elab_ComputedFields_getComputedFieldValue_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Elab_ComputedFields_getComputedFieldValue___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 16, .m_capacity = 16, .m_length = 15, .m_data = "computed field "};
static const lean_object* l_Lean_Elab_ComputedFields_getComputedFieldValue___closed__0 = (const lean_object*)&l_Lean_Elab_ComputedFields_getComputedFieldValue___closed__0_value;
static lean_once_cell_t l_Lean_Elab_ComputedFields_getComputedFieldValue___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_ComputedFields_getComputedFieldValue___closed__1;
static const lean_string_object l_Lean_Elab_ComputedFields_getComputedFieldValue___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 34, .m_capacity = 34, .m_length = 33, .m_data = " does not reduce for constructor "};
static const lean_object* l_Lean_Elab_ComputedFields_getComputedFieldValue___closed__2 = (const lean_object*)&l_Lean_Elab_ComputedFields_getComputedFieldValue___closed__2_value;
static lean_once_cell_t l_Lean_Elab_ComputedFields_getComputedFieldValue___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_ComputedFields_getComputedFieldValue___closed__3;
static const lean_array_object l_Lean_Elab_ComputedFields_getComputedFieldValue___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_Elab_ComputedFields_getComputedFieldValue___closed__4 = (const lean_object*)&l_Lean_Elab_ComputedFields_getComputedFieldValue___closed__4_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_ComputedFields_getComputedFieldValue(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_ComputedFields_getComputedFieldValue___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_Elab_ComputedFields_getComputedFieldValue_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Elab_ComputedFields_getComputedFieldValue_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_getExprMVarAssignment_x3f___at___00Lean_Meta_whnfEasyCases___at___00Lean_Meta_whnfHeadPred___at___00Lean_Elab_ComputedFields_getComputedFieldValue_spec__0_spec__0_spec__4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_getExprMVarAssignment_x3f___at___00Lean_Meta_whnfEasyCases___at___00Lean_Meta_whnfHeadPred___at___00Lean_Elab_ComputedFields_getComputedFieldValue_spec__0_spec__0_spec__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_Meta_whnfEasyCases___at___00Lean_Meta_whnfHeadPred___at___00Lean_Elab_ComputedFields_getComputedFieldValue_spec__0_spec__0_spec__3(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_Meta_whnfEasyCases___at___00Lean_Meta_whnfHeadPred___at___00Lean_Elab_ComputedFields_getComputedFieldValue_spec__0_spec__0_spec__3___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_Elab_ComputedFields_validateComputedFields_spec__1___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Elab_ComputedFields_validateComputedFields_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_ComputedFields_validateComputedFields_spec__2___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 17, .m_capacity = 17, .m_length = 16, .m_data = "computed field `"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_ComputedFields_validateComputedFields_spec__2___closed__0 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_ComputedFields_validateComputedFields_spec__2___closed__0_value;
static lean_once_cell_t l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_ComputedFields_validateComputedFields_spec__2___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_ComputedFields_validateComputedFields_spec__2___closed__1;
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_ComputedFields_validateComputedFields_spec__2___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 42, .m_capacity = 42, .m_length = 41, .m_data = "` must not be tagged with `@[specialize]`"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_ComputedFields_validateComputedFields_spec__2___closed__2 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_ComputedFields_validateComputedFields_spec__2___closed__2_value;
static lean_once_cell_t l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_ComputedFields_validateComputedFields_spec__2___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_ComputedFields_validateComputedFields_spec__2___closed__3;
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_ComputedFields_validateComputedFields_spec__2___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 44, .m_capacity = 44, .m_length = 43, .m_data = "` must not be tagged with `@[macro_inline]`"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_ComputedFields_validateComputedFields_spec__2___closed__4 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_ComputedFields_validateComputedFields_spec__2___closed__4_value;
static lean_once_cell_t l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_ComputedFields_validateComputedFields_spec__2___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_ComputedFields_validateComputedFields_spec__2___closed__5;
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_ComputedFields_validateComputedFields_spec__2(lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_ComputedFields_validateComputedFields_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_Elab_ComputedFields_validateComputedFields_spec__0(lean_object*, lean_object*, size_t, size_t);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_Elab_ComputedFields_validateComputedFields_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_ComputedFields_validateComputedFields_spec__3___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 35, .m_capacity = 35, .m_length = 34, .m_data = "'s type must not depend on indices"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_ComputedFields_validateComputedFields_spec__3___closed__0 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_ComputedFields_validateComputedFields_spec__3___closed__0_value;
static lean_once_cell_t l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_ComputedFields_validateComputedFields_spec__3___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_ComputedFields_validateComputedFields_spec__3___closed__1;
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_ComputedFields_validateComputedFields_spec__3___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 33, .m_capacity = 33, .m_length = 32, .m_data = "'s type must not depend on value"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_ComputedFields_validateComputedFields_spec__3___closed__2 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_ComputedFields_validateComputedFields_spec__3___closed__2_value;
static lean_once_cell_t l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_ComputedFields_validateComputedFields_spec__3___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_ComputedFields_validateComputedFields_spec__3___closed__3;
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_ComputedFields_validateComputedFields_spec__3(lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_ComputedFields_validateComputedFields_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_ComputedFields_validateComputedFields(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_ComputedFields_validateComputedFields___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_Elab_ComputedFields_validateComputedFields_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Elab_ComputedFields_validateComputedFields_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_forallTelescope___at___00Lean_Elab_ComputedFields_mkImplType_spec__0___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_forallTelescope___at___00Lean_Elab_ComputedFields_mkImplType_spec__0___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_forallTelescope___at___00Lean_Elab_ComputedFields_mkImplType_spec__0___redArg(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_forallTelescope___at___00Lean_Elab_ComputedFields_mkImplType_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_forallTelescope___at___00Lean_Elab_ComputedFields_mkImplType_spec__0(lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_forallTelescope___at___00Lean_Elab_ComputedFields_mkImplType_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_List_mapM_loop___at___00Lean_Elab_ComputedFields_mkImplType_spec__1___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_mapM_loop___at___00Lean_Elab_ComputedFields_mkImplType_spec__1___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_List_mapM_loop___at___00Lean_Elab_ComputedFields_mkImplType_spec__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "_impl"};
static const lean_object* l_List_mapM_loop___at___00Lean_Elab_ComputedFields_mkImplType_spec__1___closed__0 = (const lean_object*)&l_List_mapM_loop___at___00Lean_Elab_ComputedFields_mkImplType_spec__1___closed__0_value;
static const lean_ctor_object l_List_mapM_loop___at___00Lean_Elab_ComputedFields_mkImplType_spec__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_List_mapM_loop___at___00Lean_Elab_ComputedFields_mkImplType_spec__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(130, 78, 106, 49, 240, 167, 66, 80)}};
static const lean_object* l_List_mapM_loop___at___00Lean_Elab_ComputedFields_mkImplType_spec__1___closed__1 = (const lean_object*)&l_List_mapM_loop___at___00Lean_Elab_ComputedFields_mkImplType_spec__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l_List_mapM_loop___at___00Lean_Elab_ComputedFields_mkImplType_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_mapM_loop___at___00Lean_Elab_ComputedFields_mkImplType_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_ComputedFields_mkImplType(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_ComputedFields_mkImplType___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLetDecl___at___00Lean_Elab_ComputedFields_overrideCasesOn_spec__2___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLetDecl___at___00Lean_Elab_ComputedFields_overrideCasesOn_spec__2___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLetDecl___at___00Lean_Elab_ComputedFields_overrideCasesOn_spec__2___redArg(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLetDecl___at___00Lean_Elab_ComputedFields_overrideCasesOn_spec__2___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLetDecl___at___00Lean_Elab_ComputedFields_overrideCasesOn_spec__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLetDecl___at___00Lean_Elab_ComputedFields_overrideCasesOn_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_ComputedFields_overrideCasesOn___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_ComputedFields_overrideCasesOn___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Elab_ComputedFields_overrideCasesOn___lam__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "m"};
static const lean_object* l_Lean_Elab_ComputedFields_overrideCasesOn___lam__1___closed__0 = (const lean_object*)&l_Lean_Elab_ComputedFields_overrideCasesOn___lam__1___closed__0_value;
static const lean_ctor_object l_Lean_Elab_ComputedFields_overrideCasesOn___lam__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Elab_ComputedFields_overrideCasesOn___lam__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(165, 239, 73, 172, 230, 126, 139, 134)}};
static const lean_object* l_Lean_Elab_ComputedFields_overrideCasesOn___lam__1___closed__1 = (const lean_object*)&l_Lean_Elab_ComputedFields_overrideCasesOn___lam__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_ComputedFields_overrideCasesOn___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_ComputedFields_overrideCasesOn___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00Lean_Elab_ComputedFields_overrideCasesOn_spec__3_spec__4___redArg(lean_object*, uint8_t, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00Lean_Elab_ComputedFields_overrideCasesOn_spec__3_spec__4___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDeclD___at___00Lean_Elab_ComputedFields_overrideCasesOn_spec__3___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDeclD___at___00Lean_Elab_ComputedFields_overrideCasesOn_spec__3___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00Lean_Elab_ComputedFields_overrideCasesOn_spec__5(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00Lean_Elab_ComputedFields_overrideCasesOn_spec__1___redArg(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Array_zipWithMAux___at___00Lean_Elab_ComputedFields_overrideCasesOn_spec__4___lam__0(lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_zipWithMAux___at___00Lean_Elab_ComputedFields_overrideCasesOn_spec__4___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Array_zipWithMAux___at___00Lean_Elab_ComputedFields_overrideCasesOn_spec__4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_zipWithMAux___at___00Lean_Elab_ComputedFields_overrideCasesOn_spec__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Elab_ComputedFields_overrideCasesOn___lam__2___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "a"};
static const lean_object* l_Lean_Elab_ComputedFields_overrideCasesOn___lam__2___closed__0 = (const lean_object*)&l_Lean_Elab_ComputedFields_overrideCasesOn___lam__2___closed__0_value;
static const lean_ctor_object l_Lean_Elab_ComputedFields_overrideCasesOn___lam__2___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Elab_ComputedFields_overrideCasesOn___lam__2___closed__0_value),LEAN_SCALAR_PTR_LITERAL(247, 80, 99, 121, 74, 33, 203, 108)}};
static const lean_object* l_Lean_Elab_ComputedFields_overrideCasesOn___lam__2___closed__1 = (const lean_object*)&l_Lean_Elab_ComputedFields_overrideCasesOn___lam__2___closed__1_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_ComputedFields_overrideCasesOn___lam__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_ComputedFields_overrideCasesOn___lam__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_setEnv___at___00Lean_setImplementedBy___at___00Lean_Elab_ComputedFields_overrideCasesOn_spec__6_spec__8_spec__9_spec__10___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_setEnv___at___00Lean_setImplementedBy___at___00Lean_Elab_ComputedFields_overrideCasesOn_spec__6_spec__8_spec__9_spec__10___redArg___closed__0;
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_setEnv___at___00Lean_setImplementedBy___at___00Lean_Elab_ComputedFields_overrideCasesOn_spec__6_spec__8_spec__9_spec__10___redArg();
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_setEnv___at___00Lean_setImplementedBy___at___00Lean_Elab_ComputedFields_overrideCasesOn_spec__6_spec__8_spec__9_spec__10___redArg___boxed(lean_object*);
static lean_once_cell_t l_Lean_PersistentHashMap_empty___at___00Lean_setEnv___at___00Lean_setImplementedBy___at___00Lean_Elab_ComputedFields_overrideCasesOn_spec__6_spec__8_spec__10___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_setEnv___at___00Lean_setImplementedBy___at___00Lean_Elab_ComputedFields_overrideCasesOn_spec__6_spec__8_spec__10___redArg___closed__0;
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_setEnv___at___00Lean_setImplementedBy___at___00Lean_Elab_ComputedFields_overrideCasesOn_spec__6_spec__8_spec__10___redArg();
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_setEnv___at___00Lean_setImplementedBy___at___00Lean_Elab_ComputedFields_overrideCasesOn_spec__6_spec__8_spec__10___redArg___boxed(lean_object*);
static lean_once_cell_t l_Lean_setEnv___at___00Lean_setImplementedBy___at___00Lean_Elab_ComputedFields_overrideCasesOn_spec__6_spec__8___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_setEnv___at___00Lean_setImplementedBy___at___00Lean_Elab_ComputedFields_overrideCasesOn_spec__6_spec__8___redArg___closed__0;
static lean_once_cell_t l_Lean_setEnv___at___00Lean_setImplementedBy___at___00Lean_Elab_ComputedFields_overrideCasesOn_spec__6_spec__8___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_setEnv___at___00Lean_setImplementedBy___at___00Lean_Elab_ComputedFields_overrideCasesOn_spec__6_spec__8___redArg___closed__1;
static lean_once_cell_t l_Lean_setEnv___at___00Lean_setImplementedBy___at___00Lean_Elab_ComputedFields_overrideCasesOn_spec__6_spec__8___redArg___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_setEnv___at___00Lean_setImplementedBy___at___00Lean_Elab_ComputedFields_overrideCasesOn_spec__6_spec__8___redArg___closed__2;
static lean_once_cell_t l_Lean_setEnv___at___00Lean_setImplementedBy___at___00Lean_Elab_ComputedFields_overrideCasesOn_spec__6_spec__8___redArg___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_setEnv___at___00Lean_setImplementedBy___at___00Lean_Elab_ComputedFields_overrideCasesOn_spec__6_spec__8___redArg___closed__3;
static lean_once_cell_t l_Lean_setEnv___at___00Lean_setImplementedBy___at___00Lean_Elab_ComputedFields_overrideCasesOn_spec__6_spec__8___redArg___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_setEnv___at___00Lean_setImplementedBy___at___00Lean_Elab_ComputedFields_overrideCasesOn_spec__6_spec__8___redArg___closed__4;
static lean_once_cell_t l_Lean_setEnv___at___00Lean_setImplementedBy___at___00Lean_Elab_ComputedFields_overrideCasesOn_spec__6_spec__8___redArg___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_setEnv___at___00Lean_setImplementedBy___at___00Lean_Elab_ComputedFields_overrideCasesOn_spec__6_spec__8___redArg___closed__5;
static lean_once_cell_t l_Lean_setEnv___at___00Lean_setImplementedBy___at___00Lean_Elab_ComputedFields_overrideCasesOn_spec__6_spec__8___redArg___closed__6_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_setEnv___at___00Lean_setImplementedBy___at___00Lean_Elab_ComputedFields_overrideCasesOn_spec__6_spec__8___redArg___closed__6;
static lean_once_cell_t l_Lean_setEnv___at___00Lean_setImplementedBy___at___00Lean_Elab_ComputedFields_overrideCasesOn_spec__6_spec__8___redArg___closed__7_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_setEnv___at___00Lean_setImplementedBy___at___00Lean_Elab_ComputedFields_overrideCasesOn_spec__6_spec__8___redArg___closed__7;
LEAN_EXPORT struct lean_results_1 l_Lean_setEnv___at___00Lean_setImplementedBy___at___00Lean_Elab_ComputedFields_overrideCasesOn_spec__6_spec__8___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_setEnv___at___00Lean_setImplementedBy___at___00Lean_Elab_ComputedFields_overrideCasesOn_spec__6_spec__8___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_setImplementedBy___at___00Lean_Elab_ComputedFields_overrideCasesOn_spec__6(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_setImplementedBy___at___00Lean_Elab_ComputedFields_overrideCasesOn_spec__6___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_panic___at___00Lean_getConstInfoDefn___at___00Lean_Elab_ComputedFields_overrideCasesOn_spec__0_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_panic___at___00Lean_getConstInfoDefn___at___00Lean_Elab_ComputedFields_overrideCasesOn_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_getConstInfoDefn___at___00Lean_Elab_ComputedFields_overrideCasesOn_spec__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 22, .m_capacity = 22, .m_length = 21, .m_data = "` is not a definition"};
static const lean_object* l_Lean_getConstInfoDefn___at___00Lean_Elab_ComputedFields_overrideCasesOn_spec__0___closed__0 = (const lean_object*)&l_Lean_getConstInfoDefn___at___00Lean_Elab_ComputedFields_overrideCasesOn_spec__0___closed__0_value;
static lean_once_cell_t l_Lean_getConstInfoDefn___at___00Lean_Elab_ComputedFields_overrideCasesOn_spec__0___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_getConstInfoDefn___at___00Lean_Elab_ComputedFields_overrideCasesOn_spec__0___closed__1;
static const lean_string_object l_Lean_getConstInfoDefn___at___00Lean_Elab_ComputedFields_overrideCasesOn_spec__0___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 13, .m_capacity = 13, .m_length = 12, .m_data = "Lean.isDefn\?"};
static const lean_object* l_Lean_getConstInfoDefn___at___00Lean_Elab_ComputedFields_overrideCasesOn_spec__0___closed__2 = (const lean_object*)&l_Lean_getConstInfoDefn___at___00Lean_Elab_ComputedFields_overrideCasesOn_spec__0___closed__2_value;
static lean_once_cell_t l_Lean_getConstInfoDefn___at___00Lean_Elab_ComputedFields_overrideCasesOn_spec__0___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_getConstInfoDefn___at___00Lean_Elab_ComputedFields_overrideCasesOn_spec__0___closed__3;
LEAN_EXPORT struct lean_results_1 l_Lean_getConstInfoDefn___at___00Lean_Elab_ComputedFields_overrideCasesOn_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_getConstInfoDefn___at___00Lean_Elab_ComputedFields_overrideCasesOn_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Elab_ComputedFields_overrideCasesOn___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "_override"};
static const lean_object* l_Lean_Elab_ComputedFields_overrideCasesOn___closed__0 = (const lean_object*)&l_Lean_Elab_ComputedFields_overrideCasesOn___closed__0_value;
static const lean_ctor_object l_Lean_Elab_ComputedFields_overrideCasesOn___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Elab_ComputedFields_overrideCasesOn___closed__0_value),LEAN_SCALAR_PTR_LITERAL(76, 29, 17, 63, 243, 44, 199, 82)}};
static const lean_object* l_Lean_Elab_ComputedFields_overrideCasesOn___closed__1 = (const lean_object*)&l_Lean_Elab_ComputedFields_overrideCasesOn___closed__1_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_ComputedFields_overrideCasesOn(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_ComputedFields_overrideCasesOn___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00Lean_Elab_ComputedFields_overrideCasesOn_spec__1(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00Lean_Elab_ComputedFields_overrideCasesOn_spec__3_spec__4(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00Lean_Elab_ComputedFields_overrideCasesOn_spec__3_spec__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDeclD___at___00Lean_Elab_ComputedFields_overrideCasesOn_spec__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDeclD___at___00Lean_Elab_ComputedFields_overrideCasesOn_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_setEnv___at___00Lean_setImplementedBy___at___00Lean_Elab_ComputedFields_overrideCasesOn_spec__6_spec__8_spec__10(lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_setEnv___at___00Lean_setImplementedBy___at___00Lean_Elab_ComputedFields_overrideCasesOn_spec__6_spec__8(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_setEnv___at___00Lean_setImplementedBy___at___00Lean_Elab_ComputedFields_overrideCasesOn_spec__6_spec__8___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_setEnv___at___00Lean_setImplementedBy___at___00Lean_Elab_ComputedFields_overrideCasesOn_spec__6_spec__8_spec__9_spec__10(lean_object*);
LEAN_EXPORT lean_object* l_Lean_instInhabitedBudgetedCache_default___at___00Lean_setEnv___at___00Lean_setImplementedBy___at___00Lean_Elab_ComputedFields_overrideCasesOn_spec__6_spec__8_spec__9___redArg();
LEAN_EXPORT lean_object* l_Lean_instInhabitedBudgetedCache_default___at___00Lean_setEnv___at___00Lean_setImplementedBy___at___00Lean_Elab_ComputedFields_overrideCasesOn_spec__6_spec__8_spec__9___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_instInhabitedBudgetedCache_default___at___00Lean_setEnv___at___00Lean_setImplementedBy___at___00Lean_Elab_ComputedFields_overrideCasesOn_spec__6_spec__8_spec__9(lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_ComputedFields_overrideConstructors_spec__0___redArg(lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_ComputedFields_overrideConstructors_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_List_forIn_x27_loop___at___00Lean_Elab_ComputedFields_overrideConstructors_spec__2___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00Lean_Elab_ComputedFields_overrideConstructors_spec__2___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Elab_ComputedFields_overrideConstructors_spec__1_spec__1___redArg___lam__0(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Elab_ComputedFields_overrideConstructors_spec__1_spec__1___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Elab_ComputedFields_overrideConstructors_spec__1_spec__1___redArg(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Elab_ComputedFields_overrideConstructors_spec__1_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_withoutExporting___at___00Lean_Elab_ComputedFields_overrideConstructors_spec__1___redArg(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_withoutExporting___at___00Lean_Elab_ComputedFields_overrideConstructors_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_List_forIn_x27_loop___at___00Lean_Elab_ComputedFields_overrideConstructors_spec__2___redArg___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00Lean_Elab_ComputedFields_overrideConstructors_spec__2___redArg___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_List_forIn_x27_loop___at___00Lean_Elab_ComputedFields_overrideConstructors_spec__2___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00Lean_Elab_ComputedFields_overrideConstructors_spec__2___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_ComputedFields_overrideConstructors(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_ComputedFields_overrideConstructors___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_ComputedFields_overrideConstructors_spec__0(lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_ComputedFields_overrideConstructors_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_withoutExporting___at___00Lean_Elab_ComputedFields_overrideConstructors_spec__1(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_withoutExporting___at___00Lean_Elab_ComputedFields_overrideConstructors_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_List_forIn_x27_loop___at___00Lean_Elab_ComputedFields_overrideConstructors_spec__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00Lean_Elab_ComputedFields_overrideConstructors_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Elab_ComputedFields_overrideConstructors_spec__1_spec__1(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Elab_ComputedFields_overrideConstructors_spec__1_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_ComputedFields_overrideComputedFields_spec__0___lam__0(lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_ComputedFields_overrideComputedFields_spec__0___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_ComputedFields_overrideComputedFields_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_ComputedFields_overrideComputedFields_spec__0___boxed(lean_object**);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_ComputedFields_overrideComputedFields_spec__1(size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_ComputedFields_overrideComputedFields_spec__1___boxed(lean_object*, lean_object*, lean_object*);
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_ComputedFields_overrideComputedFields_spec__2_spec__2___boxed__const__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*0 + sizeof(size_t)*1, .m_other = 0, .m_tag = 0}, .m_objs = {(lean_object*)(size_t)(0ULL)}};
LEAN_EXPORT const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_ComputedFields_overrideComputedFields_spec__2_spec__2___boxed__const__1 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_ComputedFields_overrideComputedFields_spec__2_spec__2___boxed__const__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_ComputedFields_overrideComputedFields_spec__2_spec__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_ComputedFields_overrideComputedFields_spec__2_spec__2___boxed(lean_object**);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_ComputedFields_overrideComputedFields_spec__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_ComputedFields_overrideComputedFields_spec__2___boxed(lean_object**);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_ComputedFields_overrideComputedFields___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_ComputedFields_overrideComputedFields___lam__0___boxed(lean_object**);
static const lean_string_object l_Lean_Elab_ComputedFields_overrideComputedFields___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "x"};
static const lean_object* l_Lean_Elab_ComputedFields_overrideComputedFields___closed__0 = (const lean_object*)&l_Lean_Elab_ComputedFields_overrideComputedFields___closed__0_value;
static const lean_ctor_object l_Lean_Elab_ComputedFields_overrideComputedFields___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Elab_ComputedFields_overrideComputedFields___closed__0_value),LEAN_SCALAR_PTR_LITERAL(243, 101, 181, 186, 114, 114, 131, 189)}};
static const lean_object* l_Lean_Elab_ComputedFields_overrideComputedFields___closed__1 = (const lean_object*)&l_Lean_Elab_ComputedFields_overrideComputedFields___closed__1_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_ComputedFields_overrideComputedFields(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_ComputedFields_overrideComputedFields___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_forallTelescope___at___00Lean_Elab_ComputedFields_mkComputedFieldOverrides_spec__3___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_forallTelescope___at___00Lean_Elab_ComputedFields_mkComputedFieldOverrides_spec__3___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_forallTelescope___at___00Lean_Elab_ComputedFields_mkComputedFieldOverrides_spec__3___redArg(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_forallTelescope___at___00Lean_Elab_ComputedFields_mkComputedFieldOverrides_spec__3___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_forallTelescope___at___00Lean_Elab_ComputedFields_mkComputedFieldOverrides_spec__3(lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_forallTelescope___at___00Lean_Elab_ComputedFields_mkComputedFieldOverrides_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_ComputedFields_mkComputedFieldOverrides___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_ComputedFields_mkComputedFieldOverrides___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_ComputedFields_mkComputedFieldOverrides_spec__0___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_ComputedFields_mkComputedFieldOverrides_spec__0___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_ComputedFields_mkComputedFieldOverrides_spec__0(lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_ComputedFields_mkComputedFieldOverrides_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_withLocalDeclsD___at___00Lean_Elab_ComputedFields_mkComputedFieldOverrides_spec__1_spec__1(size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_withLocalDeclsD___at___00Lean_Elab_ComputedFields_mkComputedFieldOverrides_spec__1_spec__1___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalDecls_loop___at___00Lean_Meta_withLocalDecls___at___00Lean_Meta_withLocalDeclsD___at___00Lean_Elab_ComputedFields_mkComputedFieldOverrides_spec__1_spec__2_spec__4___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalDecls_loop___at___00Lean_Meta_withLocalDecls___at___00Lean_Meta_withLocalDeclsD___at___00Lean_Elab_ComputedFields_mkComputedFieldOverrides_spec__1_spec__2_spec__4___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00Lean_Elab_ComputedFields_mkComputedFieldOverrides_spec__2_spec__4___at___00__private_Lean_Meta_Basic_0__Lean_Meta_withLocalDecls_loop___at___00Lean_Meta_withLocalDecls___at___00Lean_Meta_withLocalDeclsD___at___00Lean_Elab_ComputedFields_mkComputedFieldOverrides_spec__1_spec__2_spec__4_spec__8___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00Lean_Elab_ComputedFields_mkComputedFieldOverrides_spec__2_spec__4___at___00__private_Lean_Meta_Basic_0__Lean_Meta_withLocalDecls_loop___at___00Lean_Meta_withLocalDecls___at___00Lean_Meta_withLocalDeclsD___at___00Lean_Elab_ComputedFields_mkComputedFieldOverrides_spec__1_spec__2_spec__4_spec__8(lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, uint8_t, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalDecls_loop___at___00Lean_Meta_withLocalDecls___at___00Lean_Meta_withLocalDeclsD___at___00Lean_Elab_ComputedFields_mkComputedFieldOverrides_spec__1_spec__2_spec__4(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00Lean_Elab_ComputedFields_mkComputedFieldOverrides_spec__2_spec__4___at___00__private_Lean_Meta_Basic_0__Lean_Meta_withLocalDecls_loop___at___00Lean_Meta_withLocalDecls___at___00Lean_Meta_withLocalDeclsD___at___00Lean_Elab_ComputedFields_mkComputedFieldOverrides_spec__1_spec__2_spec__4_spec__8___lam__0(lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00Lean_Elab_ComputedFields_mkComputedFieldOverrides_spec__2_spec__4___at___00__private_Lean_Meta_Basic_0__Lean_Meta_withLocalDecls_loop___at___00Lean_Meta_withLocalDecls___at___00Lean_Meta_withLocalDeclsD___at___00Lean_Elab_ComputedFields_mkComputedFieldOverrides_spec__1_spec__2_spec__4_spec__8___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalDecls_loop___at___00Lean_Meta_withLocalDecls___at___00Lean_Meta_withLocalDeclsD___at___00Lean_Elab_ComputedFields_mkComputedFieldOverrides_spec__1_spec__2_spec__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDecls___at___00Lean_Meta_withLocalDeclsD___at___00Lean_Elab_ComputedFields_mkComputedFieldOverrides_spec__1_spec__2(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecls___at___00Lean_Meta_withLocalDeclsD___at___00Lean_Elab_ComputedFields_mkComputedFieldOverrides_spec__1_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDeclsD___at___00Lean_Elab_ComputedFields_mkComputedFieldOverrides_spec__1(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDeclsD___at___00Lean_Elab_ComputedFields_mkComputedFieldOverrides_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_ComputedFields_mkComputedFieldOverrides___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_ComputedFields_mkComputedFieldOverrides___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00Lean_Elab_ComputedFields_mkComputedFieldOverrides_spec__2_spec__4___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00Lean_Elab_ComputedFields_mkComputedFieldOverrides_spec__2_spec__4___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00Lean_Elab_ComputedFields_mkComputedFieldOverrides_spec__2_spec__4___redArg(lean_object*, uint8_t, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00Lean_Elab_ComputedFields_mkComputedFieldOverrides_spec__2_spec__4___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDeclD___at___00Lean_Elab_ComputedFields_mkComputedFieldOverrides_spec__2___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDeclD___at___00Lean_Elab_ComputedFields_mkComputedFieldOverrides_spec__2___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_ComputedFields_mkComputedFieldOverrides___lam__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_ComputedFields_mkComputedFieldOverrides___lam__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Elab_ComputedFields_mkComputedFieldOverrides___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 50, .m_capacity = 50, .m_length = 49, .m_data = "computed fields require at least two constructors"};
static const lean_object* l_Lean_Elab_ComputedFields_mkComputedFieldOverrides___closed__0 = (const lean_object*)&l_Lean_Elab_ComputedFields_mkComputedFieldOverrides___closed__0_value;
static lean_once_cell_t l_Lean_Elab_ComputedFields_mkComputedFieldOverrides___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_ComputedFields_mkComputedFieldOverrides___closed__1;
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_ComputedFields_mkComputedFieldOverrides(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_ComputedFields_mkComputedFieldOverrides___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00Lean_Elab_ComputedFields_mkComputedFieldOverrides_spec__2_spec__4(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00Lean_Elab_ComputedFields_mkComputedFieldOverrides_spec__2_spec__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDeclD___at___00Lean_Elab_ComputedFields_mkComputedFieldOverrides_spec__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDeclD___at___00Lean_Elab_ComputedFields_mkComputedFieldOverrides_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_TagAttribute_setTag___at___00Lean_Elab_ComputedFields_setComputedFields_spec__2___lam__0(lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_throwAttrDeclInImportedModule___at___00Lean_TagAttribute_setTag___at___00Lean_Elab_ComputedFields_setComputedFields_spec__2_spec__3___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 24, .m_capacity = 24, .m_length = 23, .m_data = "Cannot add attribute `["};
static const lean_object* l_Lean_throwAttrDeclInImportedModule___at___00Lean_TagAttribute_setTag___at___00Lean_Elab_ComputedFields_setComputedFields_spec__2_spec__3___redArg___closed__0 = (const lean_object*)&l_Lean_throwAttrDeclInImportedModule___at___00Lean_TagAttribute_setTag___at___00Lean_Elab_ComputedFields_setComputedFields_spec__2_spec__3___redArg___closed__0_value;
static lean_once_cell_t l_Lean_throwAttrDeclInImportedModule___at___00Lean_TagAttribute_setTag___at___00Lean_Elab_ComputedFields_setComputedFields_spec__2_spec__3___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_throwAttrDeclInImportedModule___at___00Lean_TagAttribute_setTag___at___00Lean_Elab_ComputedFields_setComputedFields_spec__2_spec__3___redArg___closed__1;
static const lean_string_object l_Lean_throwAttrDeclInImportedModule___at___00Lean_TagAttribute_setTag___at___00Lean_Elab_ComputedFields_setComputedFields_spec__2_spec__3___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 20, .m_capacity = 20, .m_length = 19, .m_data = "]` to declaration `"};
static const lean_object* l_Lean_throwAttrDeclInImportedModule___at___00Lean_TagAttribute_setTag___at___00Lean_Elab_ComputedFields_setComputedFields_spec__2_spec__3___redArg___closed__2 = (const lean_object*)&l_Lean_throwAttrDeclInImportedModule___at___00Lean_TagAttribute_setTag___at___00Lean_Elab_ComputedFields_setComputedFields_spec__2_spec__3___redArg___closed__2_value;
static lean_once_cell_t l_Lean_throwAttrDeclInImportedModule___at___00Lean_TagAttribute_setTag___at___00Lean_Elab_ComputedFields_setComputedFields_spec__2_spec__3___redArg___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_throwAttrDeclInImportedModule___at___00Lean_TagAttribute_setTag___at___00Lean_Elab_ComputedFields_setComputedFields_spec__2_spec__3___redArg___closed__3;
static const lean_string_object l_Lean_throwAttrDeclInImportedModule___at___00Lean_TagAttribute_setTag___at___00Lean_Elab_ComputedFields_setComputedFields_spec__2_spec__3___redArg___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 38, .m_capacity = 38, .m_length = 37, .m_data = "` because it is in an imported module"};
static const lean_object* l_Lean_throwAttrDeclInImportedModule___at___00Lean_TagAttribute_setTag___at___00Lean_Elab_ComputedFields_setComputedFields_spec__2_spec__3___redArg___closed__4 = (const lean_object*)&l_Lean_throwAttrDeclInImportedModule___at___00Lean_TagAttribute_setTag___at___00Lean_Elab_ComputedFields_setComputedFields_spec__2_spec__3___redArg___closed__4_value;
static lean_once_cell_t l_Lean_throwAttrDeclInImportedModule___at___00Lean_TagAttribute_setTag___at___00Lean_Elab_ComputedFields_setComputedFields_spec__2_spec__3___redArg___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_throwAttrDeclInImportedModule___at___00Lean_TagAttribute_setTag___at___00Lean_Elab_ComputedFields_setComputedFields_spec__2_spec__3___redArg___closed__5;
LEAN_EXPORT struct lean_results_1 l_Lean_throwAttrDeclInImportedModule___at___00Lean_TagAttribute_setTag___at___00Lean_Elab_ComputedFields_setComputedFields_spec__2_spec__3___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwAttrDeclInImportedModule___at___00Lean_TagAttribute_setTag___at___00Lean_Elab_ComputedFields_setComputedFields_spec__2_spec__3___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00Lean_Elab_ComputedFields_setComputedFields_spec__2_spec__2___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 51, .m_capacity = 51, .m_length = 50, .m_data = "` because it is not from the present async context"};
static const lean_object* l_Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00Lean_Elab_ComputedFields_setComputedFields_spec__2_spec__2___redArg___closed__0 = (const lean_object*)&l_Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00Lean_Elab_ComputedFields_setComputedFields_spec__2_spec__2___redArg___closed__0_value;
static lean_once_cell_t l_Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00Lean_Elab_ComputedFields_setComputedFields_spec__2_spec__2___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00Lean_Elab_ComputedFields_setComputedFields_spec__2_spec__2___redArg___closed__1;
static const lean_string_object l_Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00Lean_Elab_ComputedFields_setComputedFields_spec__2_spec__2___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = " `"};
static const lean_object* l_Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00Lean_Elab_ComputedFields_setComputedFields_spec__2_spec__2___redArg___closed__2 = (const lean_object*)&l_Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00Lean_Elab_ComputedFields_setComputedFields_spec__2_spec__2___redArg___closed__2_value;
static lean_once_cell_t l_Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00Lean_Elab_ComputedFields_setComputedFields_spec__2_spec__2___redArg___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00Lean_Elab_ComputedFields_setComputedFields_spec__2_spec__2___redArg___closed__3;
LEAN_EXPORT struct lean_results_1 l_Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00Lean_Elab_ComputedFields_setComputedFields_spec__2_spec__2___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00Lean_Elab_ComputedFields_setComputedFields_spec__2_spec__2___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_TagAttribute_setTag___at___00Lean_Elab_ComputedFields_setComputedFields_spec__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_TagAttribute_setTag___at___00Lean_Elab_ComputedFields_setComputedFields_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_ComputedFields_setComputedFields_spec__8(lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_ComputedFields_setComputedFields_spec__8___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_ComputedFields_setComputedFields_spec__6(size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_ComputedFields_setComputedFields_spec__6___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_Option_get___at___00Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00Lean_Elab_ComputedFields_setComputedFields_spec__3_spec__5_spec__6_spec__12(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00Lean_Elab_ComputedFields_setComputedFields_spec__3_spec__5_spec__6_spec__12___boxed(lean_object*, lean_object*);
static const lean_string_object l_Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00Lean_Elab_ComputedFields_setComputedFields_spec__3_spec__5_spec__6___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "Tactic"};
static const lean_object* l_Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00Lean_Elab_ComputedFields_setComputedFields_spec__3_spec__5_spec__6___lam__0___closed__0 = (const lean_object*)&l_Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00Lean_Elab_ComputedFields_setComputedFields_spec__3_spec__5_spec__6___lam__0___closed__0_value;
static const lean_string_object l_Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00Lean_Elab_ComputedFields_setComputedFields_spec__3_spec__5_spec__6___lam__0___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 13, .m_data = "unsolvedGoals"};
static const lean_object* l_Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00Lean_Elab_ComputedFields_setComputedFields_spec__3_spec__5_spec__6___lam__0___closed__1 = (const lean_object*)&l_Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00Lean_Elab_ComputedFields_setComputedFields_spec__3_spec__5_spec__6___lam__0___closed__1_value;
static const lean_string_object l_Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00Lean_Elab_ComputedFields_setComputedFields_spec__3_spec__5_spec__6___lam__0___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 17, .m_capacity = 17, .m_length = 16, .m_data = "synthPlaceholder"};
static const lean_object* l_Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00Lean_Elab_ComputedFields_setComputedFields_spec__3_spec__5_spec__6___lam__0___closed__2 = (const lean_object*)&l_Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00Lean_Elab_ComputedFields_setComputedFields_spec__3_spec__5_spec__6___lam__0___closed__2_value;
static const lean_string_object l_Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00Lean_Elab_ComputedFields_setComputedFields_spec__3_spec__5_spec__6___lam__0___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "lean"};
static const lean_object* l_Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00Lean_Elab_ComputedFields_setComputedFields_spec__3_spec__5_spec__6___lam__0___closed__3 = (const lean_object*)&l_Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00Lean_Elab_ComputedFields_setComputedFields_spec__3_spec__5_spec__6___lam__0___closed__3_value;
static const lean_string_object l_Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00Lean_Elab_ComputedFields_setComputedFields_spec__3_spec__5_spec__6___lam__0___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 20, .m_capacity = 20, .m_length = 19, .m_data = "inductionWithNoAlts"};
static const lean_object* l_Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00Lean_Elab_ComputedFields_setComputedFields_spec__3_spec__5_spec__6___lam__0___closed__4 = (const lean_object*)&l_Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00Lean_Elab_ComputedFields_setComputedFields_spec__3_spec__5_spec__6___lam__0___closed__4_value;
static const lean_string_object l_Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00Lean_Elab_ComputedFields_setComputedFields_spec__3_spec__5_spec__6___lam__0___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "_namedError"};
static const lean_object* l_Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00Lean_Elab_ComputedFields_setComputedFields_spec__3_spec__5_spec__6___lam__0___closed__5 = (const lean_object*)&l_Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00Lean_Elab_ComputedFields_setComputedFields_spec__3_spec__5_spec__6___lam__0___closed__5_value;
static const lean_string_object l_Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00Lean_Elab_ComputedFields_setComputedFields_spec__3_spec__5_spec__6___lam__0___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "trace"};
static const lean_object* l_Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00Lean_Elab_ComputedFields_setComputedFields_spec__3_spec__5_spec__6___lam__0___closed__6 = (const lean_object*)&l_Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00Lean_Elab_ComputedFields_setComputedFields_spec__3_spec__5_spec__6___lam__0___closed__6_value;
LEAN_EXPORT uint8_t l_Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00Lean_Elab_ComputedFields_setComputedFields_spec__3_spec__5_spec__6___lam__0(uint8_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00Lean_Elab_ComputedFields_setComputedFields_spec__3_spec__5_spec__6___lam__0___boxed(lean_object*, lean_object*);
static const lean_string_object l_Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00Lean_Elab_ComputedFields_setComputedFields_spec__3_spec__5_spec__6___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 1, .m_capacity = 1, .m_length = 0, .m_data = ""};
static const lean_object* l_Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00Lean_Elab_ComputedFields_setComputedFields_spec__3_spec__5_spec__6___closed__0 = (const lean_object*)&l_Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00Lean_Elab_ComputedFields_setComputedFields_spec__3_spec__5_spec__6___closed__0_value;
LEAN_EXPORT struct lean_results_1 l_Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00Lean_Elab_ComputedFields_setComputedFields_spec__3_spec__5_spec__6(lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00Lean_Elab_ComputedFields_setComputedFields_spec__3_spec__5_spec__6___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_log___at___00Lean_logError___at___00Lean_Elab_ComputedFields_setComputedFields_spec__3_spec__5(lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_log___at___00Lean_logError___at___00Lean_Elab_ComputedFields_setComputedFields_spec__3_spec__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_logError___at___00Lean_Elab_ComputedFields_setComputedFields_spec__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_logError___at___00Lean_Elab_ComputedFields_setComputedFields_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_ComputedFields_setComputedFields_spec__4___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "'"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_ComputedFields_setComputedFields_spec__4___closed__0 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_ComputedFields_setComputedFields_spec__4___closed__0_value;
static lean_once_cell_t l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_ComputedFields_setComputedFields_spec__4___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_ComputedFields_setComputedFields_spec__4___closed__1;
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_ComputedFields_setComputedFields_spec__4___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 40, .m_capacity = 40, .m_length = 39, .m_data = "' must be tagged with @[computed_field]"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_ComputedFields_setComputedFields_spec__4___closed__2 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_ComputedFields_setComputedFields_spec__4___closed__2_value;
static lean_once_cell_t l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_ComputedFields_setComputedFields_spec__4___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_ComputedFields_setComputedFields_spec__4___closed__3;
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_ComputedFields_setComputedFields_spec__4(lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_ComputedFields_setComputedFields_spec__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_ComputedFields_setComputedFields_spec__5(lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_ComputedFields_setComputedFields_spec__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_ComputedFields_setComputedFields_spec__1___redArg(lean_object*, size_t, size_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_ComputedFields_setComputedFields_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_List_forIn_x27_loop___at___00Lean_Elab_ComputedFields_setComputedFields_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00Lean_Elab_ComputedFields_setComputedFields_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_ComputedFields_setComputedFields_spec__7(lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_ComputedFields_setComputedFields_spec__7___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_array_object l_Lean_Elab_ComputedFields_setComputedFields___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_Elab_ComputedFields_setComputedFields___closed__0 = (const lean_object*)&l_Lean_Elab_ComputedFields_setComputedFields___closed__0_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_ComputedFields_setComputedFields(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_ComputedFields_setComputedFields___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_List_forIn_x27_loop___at___00Lean_Elab_ComputedFields_setComputedFields_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00Lean_Elab_ComputedFields_setComputedFields_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_ComputedFields_setComputedFields_spec__1(lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_ComputedFields_setComputedFields_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00Lean_Elab_ComputedFields_setComputedFields_spec__2_spec__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00Lean_Elab_ComputedFields_setComputedFields_spec__2_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwAttrDeclInImportedModule___at___00Lean_TagAttribute_setTag___at___00Lean_Elab_ComputedFields_setComputedFields_spec__2_spec__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwAttrDeclInImportedModule___at___00Lean_TagAttribute_setTag___at___00Lean_Elab_ComputedFields_setComputedFields_spec__2_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_object* _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Elab_ComputedFields_0__Lean_Elab_ComputedFields_initFn_00___x40_Lean_Elab_ComputedFields_4242877025____hygCtx___hyg_2__spec__0_spec__0___closed__0(void){
_start:
{
lean_object* v___x_1_; 
v___x_1_ = l_Lean_PersistentHashMap_mkEmptyEntriesArray___redArg();
return v___x_1_;
}
}
static lean_object* _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Elab_ComputedFields_0__Lean_Elab_ComputedFields_initFn_00___x40_Lean_Elab_ComputedFields_4242877025____hygCtx___hyg_2__spec__0_spec__0___closed__1(void){
_start:
{
lean_object* v___x_2_; lean_object* v___x_3_; 
v___x_2_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Elab_ComputedFields_0__Lean_Elab_ComputedFields_initFn_00___x40_Lean_Elab_ComputedFields_4242877025____hygCtx___hyg_2__spec__0_spec__0___closed__0, &l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Elab_ComputedFields_0__Lean_Elab_ComputedFields_initFn_00___x40_Lean_Elab_ComputedFields_4242877025____hygCtx___hyg_2__spec__0_spec__0___closed__0_once, _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Elab_ComputedFields_0__Lean_Elab_ComputedFields_initFn_00___x40_Lean_Elab_ComputedFields_4242877025____hygCtx___hyg_2__spec__0_spec__0___closed__0);
v___x_3_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3_, 0, v___x_2_);
return v___x_3_;
}
}
static lean_object* _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Elab_ComputedFields_0__Lean_Elab_ComputedFields_initFn_00___x40_Lean_Elab_ComputedFields_4242877025____hygCtx___hyg_2__spec__0_spec__0___closed__2(void){
_start:
{
lean_object* v___x_4_; lean_object* v___x_5_; lean_object* v___x_6_; 
v___x_4_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Elab_ComputedFields_0__Lean_Elab_ComputedFields_initFn_00___x40_Lean_Elab_ComputedFields_4242877025____hygCtx___hyg_2__spec__0_spec__0___closed__1, &l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Elab_ComputedFields_0__Lean_Elab_ComputedFields_initFn_00___x40_Lean_Elab_ComputedFields_4242877025____hygCtx___hyg_2__spec__0_spec__0___closed__1_once, _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Elab_ComputedFields_0__Lean_Elab_ComputedFields_initFn_00___x40_Lean_Elab_ComputedFields_4242877025____hygCtx___hyg_2__spec__0_spec__0___closed__1);
v___x_5_ = lean_unsigned_to_nat(0u);
v___x_6_ = lean_alloc_ctor(0, 11, 0);
lean_ctor_set(v___x_6_, 0, v___x_5_);
lean_ctor_set(v___x_6_, 1, v___x_5_);
lean_ctor_set(v___x_6_, 2, v___x_5_);
lean_ctor_set(v___x_6_, 3, v___x_5_);
lean_ctor_set(v___x_6_, 4, v___x_4_);
lean_ctor_set(v___x_6_, 5, v___x_4_);
lean_ctor_set(v___x_6_, 6, v___x_4_);
lean_ctor_set(v___x_6_, 7, v___x_4_);
lean_ctor_set(v___x_6_, 8, v___x_4_);
lean_ctor_set(v___x_6_, 9, v___x_4_);
lean_ctor_set(v___x_6_, 10, v___x_4_);
return v___x_6_;
}
}
static lean_object* _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Elab_ComputedFields_0__Lean_Elab_ComputedFields_initFn_00___x40_Lean_Elab_ComputedFields_4242877025____hygCtx___hyg_2__spec__0_spec__0___closed__3(void){
_start:
{
lean_object* v___x_7_; lean_object* v___x_8_; lean_object* v___x_9_; 
v___x_7_ = lean_unsigned_to_nat(32u);
v___x_8_ = lean_mk_empty_array_with_capacity(v___x_7_);
v___x_9_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_9_, 0, v___x_8_);
return v___x_9_;
}
}
static lean_object* _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Elab_ComputedFields_0__Lean_Elab_ComputedFields_initFn_00___x40_Lean_Elab_ComputedFields_4242877025____hygCtx___hyg_2__spec__0_spec__0___closed__4(void){
_start:
{
size_t v___x_10_; lean_object* v___x_11_; lean_object* v___x_12_; lean_object* v___x_13_; lean_object* v___x_14_; lean_object* v___x_15_; 
v___x_10_ = ((size_t)5ULL);
v___x_11_ = lean_unsigned_to_nat(0u);
v___x_12_ = lean_unsigned_to_nat(32u);
v___x_13_ = lean_mk_empty_array_with_capacity(v___x_12_);
v___x_14_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Elab_ComputedFields_0__Lean_Elab_ComputedFields_initFn_00___x40_Lean_Elab_ComputedFields_4242877025____hygCtx___hyg_2__spec__0_spec__0___closed__3, &l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Elab_ComputedFields_0__Lean_Elab_ComputedFields_initFn_00___x40_Lean_Elab_ComputedFields_4242877025____hygCtx___hyg_2__spec__0_spec__0___closed__3_once, _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Elab_ComputedFields_0__Lean_Elab_ComputedFields_initFn_00___x40_Lean_Elab_ComputedFields_4242877025____hygCtx___hyg_2__spec__0_spec__0___closed__3);
v___x_15_ = lean_alloc_ctor(0, 4, sizeof(size_t)*1);
lean_ctor_set(v___x_15_, 0, v___x_14_);
lean_ctor_set(v___x_15_, 1, v___x_13_);
lean_ctor_set(v___x_15_, 2, v___x_11_);
lean_ctor_set(v___x_15_, 3, v___x_11_);
lean_ctor_set_usize(v___x_15_, 4, v___x_10_);
return v___x_15_;
}
}
static lean_object* _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Elab_ComputedFields_0__Lean_Elab_ComputedFields_initFn_00___x40_Lean_Elab_ComputedFields_4242877025____hygCtx___hyg_2__spec__0_spec__0___closed__5(void){
_start:
{
lean_object* v___x_16_; lean_object* v___x_17_; lean_object* v___x_18_; lean_object* v___x_19_; 
v___x_16_ = lean_box(1);
v___x_17_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Elab_ComputedFields_0__Lean_Elab_ComputedFields_initFn_00___x40_Lean_Elab_ComputedFields_4242877025____hygCtx___hyg_2__spec__0_spec__0___closed__4, &l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Elab_ComputedFields_0__Lean_Elab_ComputedFields_initFn_00___x40_Lean_Elab_ComputedFields_4242877025____hygCtx___hyg_2__spec__0_spec__0___closed__4_once, _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Elab_ComputedFields_0__Lean_Elab_ComputedFields_initFn_00___x40_Lean_Elab_ComputedFields_4242877025____hygCtx___hyg_2__spec__0_spec__0___closed__4);
v___x_18_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Elab_ComputedFields_0__Lean_Elab_ComputedFields_initFn_00___x40_Lean_Elab_ComputedFields_4242877025____hygCtx___hyg_2__spec__0_spec__0___closed__1, &l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Elab_ComputedFields_0__Lean_Elab_ComputedFields_initFn_00___x40_Lean_Elab_ComputedFields_4242877025____hygCtx___hyg_2__spec__0_spec__0___closed__1_once, _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Elab_ComputedFields_0__Lean_Elab_ComputedFields_initFn_00___x40_Lean_Elab_ComputedFields_4242877025____hygCtx___hyg_2__spec__0_spec__0___closed__1);
v___x_19_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_19_, 0, v___x_18_);
lean_ctor_set(v___x_19_, 1, v___x_17_);
lean_ctor_set(v___x_19_, 2, v___x_16_);
return v___x_19_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Elab_ComputedFields_0__Lean_Elab_ComputedFields_initFn_00___x40_Lean_Elab_ComputedFields_4242877025____hygCtx___hyg_2__spec__0_spec__0(lean_object* v_msgData_20_, lean_object* v___y_21_, lean_object* v___y_22_){
_start:
{
lean_object* v___x_24_; lean_object* v_toCold_25_; lean_object* v_env_26_; lean_object* v_options_27_; uint8_t v___x_28_; lean_object* v_env_29_; lean_object* v___x_30_; lean_object* v___x_31_; lean_object* v___x_32_; lean_object* v___x_33_; uint8_t v_tag_34_; 
v___x_24_ = lean_st_ref_get(v___y_22_);
v_toCold_25_ = lean_ctor_get(v___y_21_, 0);
v_env_26_ = lean_ctor_get(v___x_24_, 0);
lean_inc_ref(v_env_26_);
lean_dec(v___x_24_);
v_options_27_ = lean_ctor_get(v_toCold_25_, 2);
v___x_28_ = 0;
v_env_29_ = l_Lean_Environment_setRecordingDeps(v_env_26_, v___x_28_);
v___x_30_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Elab_ComputedFields_0__Lean_Elab_ComputedFields_initFn_00___x40_Lean_Elab_ComputedFields_4242877025____hygCtx___hyg_2__spec__0_spec__0___closed__2, &l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Elab_ComputedFields_0__Lean_Elab_ComputedFields_initFn_00___x40_Lean_Elab_ComputedFields_4242877025____hygCtx___hyg_2__spec__0_spec__0___closed__2_once, _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Elab_ComputedFields_0__Lean_Elab_ComputedFields_initFn_00___x40_Lean_Elab_ComputedFields_4242877025____hygCtx___hyg_2__spec__0_spec__0___closed__2);
v___x_31_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Elab_ComputedFields_0__Lean_Elab_ComputedFields_initFn_00___x40_Lean_Elab_ComputedFields_4242877025____hygCtx___hyg_2__spec__0_spec__0___closed__5, &l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Elab_ComputedFields_0__Lean_Elab_ComputedFields_initFn_00___x40_Lean_Elab_ComputedFields_4242877025____hygCtx___hyg_2__spec__0_spec__0___closed__5_once, _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Elab_ComputedFields_0__Lean_Elab_ComputedFields_initFn_00___x40_Lean_Elab_ComputedFields_4242877025____hygCtx___hyg_2__spec__0_spec__0___closed__5);
lean_inc_ref(v_options_27_);
v___x_32_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_32_, 0, v_env_29_);
lean_ctor_set(v___x_32_, 1, v___x_30_);
lean_ctor_set(v___x_32_, 2, v___x_31_);
lean_ctor_set(v___x_32_, 3, v_options_27_);
v___x_33_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_33_, 0, v___x_32_);
lean_ctor_set(v___x_33_, 1, v_msgData_20_);
v_tag_34_ = 0;
struct lean_results_1 _res = {v___x_33_, v_tag_34_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Elab_ComputedFields_0__Lean_Elab_ComputedFields_initFn_00___x40_Lean_Elab_ComputedFields_4242877025____hygCtx___hyg_2__spec__0_spec__0___boxed(lean_object* v_msgData_35_, lean_object* v___y_36_, lean_object* v___y_37_, lean_object* v___y_38_){
_start:
{
lean_object* v_res_39_; 
{
struct lean_results_1 _res = l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Elab_ComputedFields_0__Lean_Elab_ComputedFields_initFn_00___x40_Lean_Elab_ComputedFields_4242877025____hygCtx___hyg_2__spec__0_spec__0(v_msgData_35_, v___y_36_, v___y_37_);
v_res_39_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_39_, 0, _res.v0);
}
lean_dec(v___y_37_);
lean_dec_ref(v___y_36_);
return v_res_39_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00__private_Lean_Elab_ComputedFields_0__Lean_Elab_ComputedFields_initFn_00___x40_Lean_Elab_ComputedFields_4242877025____hygCtx___hyg_2__spec__0___redArg(lean_object* v_msg_40_, lean_object* v___y_41_, lean_object* v___y_42_){
_start:
{
lean_object* v_ref_44_; lean_object* v___y_45_; uint8_t v___y_46_; lean_object* v___x_47_; uint8_t v_tag_48_; 
v_ref_44_ = lean_ctor_get(v___y_41_, 2);
{
struct lean_results_1 _res = l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Elab_ComputedFields_0__Lean_Elab_ComputedFields_initFn_00___x40_Lean_Elab_ComputedFields_4242877025____hygCtx___hyg_2__spec__0_spec__0(v_msg_40_, v___y_41_, v___y_42_);
v___y_45_ = _res.v0;
v___y_46_ = _res.v1;
}
lean_inc(v_ref_44_);
v___x_47_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_47_, 0, v_ref_44_);
lean_ctor_set(v___x_47_, 1, v___y_45_);
v_tag_48_ = 1;
struct lean_results_1 _res = {v___x_47_, v_tag_48_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00__private_Lean_Elab_ComputedFields_0__Lean_Elab_ComputedFields_initFn_00___x40_Lean_Elab_ComputedFields_4242877025____hygCtx___hyg_2__spec__0___redArg___boxed(lean_object* v_msg_49_, lean_object* v___y_50_, lean_object* v___y_51_, lean_object* v___y_52_){
_start:
{
lean_object* v_res_53_; 
{
struct lean_results_1 _res = l_Lean_throwError___at___00__private_Lean_Elab_ComputedFields_0__Lean_Elab_ComputedFields_initFn_00___x40_Lean_Elab_ComputedFields_4242877025____hygCtx___hyg_2__spec__0___redArg(v_msg_49_, v___y_50_, v___y_51_);
v_res_53_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_53_, 0, _res.v0);
}
lean_dec(v___y_51_);
lean_dec_ref(v___y_50_);
return v_res_53_;
}
}
static lean_object* _init_l___private_Lean_Elab_ComputedFields_0__Lean_Elab_ComputedFields_initFn___lam__0___closed__1_00___x40_Lean_Elab_ComputedFields_4242877025____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_55_; lean_object* v___x_56_; 
v___x_55_ = ((lean_object*)(l___private_Lean_Elab_ComputedFields_0__Lean_Elab_ComputedFields_initFn___lam__0___closed__0_00___x40_Lean_Elab_ComputedFields_4242877025____hygCtx___hyg_2_));
v___x_56_ = l_Lean_stringToMessageData(v___x_55_);
return v___x_56_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_ComputedFields_0__Lean_Elab_ComputedFields_initFn___lam__0_00___x40_Lean_Elab_ComputedFields_4242877025____hygCtx___hyg_2_(lean_object* v_x_60_, lean_object* v___y_61_, lean_object* v___y_62_){
_start:
{
lean_object* v___x_68_; lean_object* v_map_69_; lean_object* v___x_70_; lean_object* v___x_71_; 
v___x_68_ = l_Lean_Core_instMonadOptionsCoreM_checkedOptions(v___y_61_);
v_map_69_ = lean_ctor_get(v___x_68_, 0);
lean_inc(v_map_69_);
lean_dec_ref(v___x_68_);
v___x_70_ = ((lean_object*)(l___private_Lean_Elab_ComputedFields_0__Lean_Elab_ComputedFields_initFn___lam__0___closed__3_00___x40_Lean_Elab_ComputedFields_4242877025____hygCtx___hyg_2_));
v___x_71_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(v_map_69_, v___x_70_);
lean_dec(v_map_69_);
if (!lean_is_scalar(v___x_71_))
{
lean_object* v_val_72_; 
v_val_72_ = lean_ctor_get(v___x_71_, 0);
lean_inc(v_val_72_);
lean_dec_ref_known(v___x_71_, 1);
if (lean_obj_tag(v_val_72_) == 1)
{
uint8_t v_v_73_; 
v_v_73_ = lean_ctor_get_uint8(v_val_72_, 0);
lean_dec_ref_known(v_val_72_, 0);
if (v_v_73_ == 0)
{
goto v___jp_64_;
}
else
{
lean_object* v___x_74_; uint8_t v_tag_75_; 
v___x_74_ = lean_box(0);
v_tag_75_ = 0;
struct lean_results_1 _res = {v___x_74_, v_tag_75_};
return _res;
}
}
else
{
lean_dec(v_val_72_);
goto v___jp_64_;
}
}
else
{
goto v___jp_64_;
}
v___jp_64_:
{
lean_object* v___x_65_; 
v___x_65_ = lean_obj_once(&l___private_Lean_Elab_ComputedFields_0__Lean_Elab_ComputedFields_initFn___lam__0___closed__1_00___x40_Lean_Elab_ComputedFields_4242877025____hygCtx___hyg_2_, &l___private_Lean_Elab_ComputedFields_0__Lean_Elab_ComputedFields_initFn___lam__0___closed__1_00___x40_Lean_Elab_ComputedFields_4242877025____hygCtx___hyg_2__once, _init_l___private_Lean_Elab_ComputedFields_0__Lean_Elab_ComputedFields_initFn___lam__0___closed__1_00___x40_Lean_Elab_ComputedFields_4242877025____hygCtx___hyg_2_);
return l_Lean_throwError___at___00__private_Lean_Elab_ComputedFields_0__Lean_Elab_ComputedFields_initFn_00___x40_Lean_Elab_ComputedFields_4242877025____hygCtx___hyg_2__spec__0___redArg(v___x_65_, v___y_61_, v___y_62_);
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_ComputedFields_0__Lean_Elab_ComputedFields_initFn___lam__0_00___x40_Lean_Elab_ComputedFields_4242877025____hygCtx___hyg_2____boxed(lean_object* v_x_76_, lean_object* v___y_77_, lean_object* v___y_78_, lean_object* v___y_79_){
_start:
{
lean_object* v_res_80_; 
{
struct lean_results_1 _res = l___private_Lean_Elab_ComputedFields_0__Lean_Elab_ComputedFields_initFn___lam__0_00___x40_Lean_Elab_ComputedFields_4242877025____hygCtx___hyg_2_(v_x_76_, v___y_77_, v___y_78_);
v_res_80_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_80_, 0, _res.v0);
}
lean_dec(v___y_78_);
lean_dec_ref(v___y_77_);
lean_dec(v_x_76_);
return v_res_80_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_ComputedFields_0__Lean_Elab_ComputedFields_initFn_00___x40_Lean_Elab_ComputedFields_4242877025____hygCtx___hyg_2_(){
_start:
{
lean_object* v___f_96_; lean_object* v___x_97_; lean_object* v___x_98_; lean_object* v___x_99_; uint8_t v___x_100_; lean_object* v___x_101_; uint8_t v___x_102_; 
v___f_96_ = ((lean_object*)(l___private_Lean_Elab_ComputedFields_0__Lean_Elab_ComputedFields_initFn___closed__0_00___x40_Lean_Elab_ComputedFields_4242877025____hygCtx___hyg_2_));
v___x_97_ = ((lean_object*)(l___private_Lean_Elab_ComputedFields_0__Lean_Elab_ComputedFields_initFn___closed__2_00___x40_Lean_Elab_ComputedFields_4242877025____hygCtx___hyg_2_));
v___x_98_ = ((lean_object*)(l___private_Lean_Elab_ComputedFields_0__Lean_Elab_ComputedFields_initFn___closed__3_00___x40_Lean_Elab_ComputedFields_4242877025____hygCtx___hyg_2_));
v___x_99_ = ((lean_object*)(l___private_Lean_Elab_ComputedFields_0__Lean_Elab_ComputedFields_initFn___closed__8_00___x40_Lean_Elab_ComputedFields_4242877025____hygCtx___hyg_2_));
v___x_100_ = 0;
v___x_101_ = lean_box(2);
v___x_102_ = 0;
return l_Lean_registerTagAttribute(v___x_97_, v___x_98_, v___f_96_, v___x_99_, v___x_100_, v___x_101_, v___x_102_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_ComputedFields_0__Lean_Elab_ComputedFields_initFn_00___x40_Lean_Elab_ComputedFields_4242877025____hygCtx___hyg_2____boxed(lean_object* v_a_105_){
_start:
{
lean_object* v_res_106_; 
{
struct lean_results_1 _res = l___private_Lean_Elab_ComputedFields_0__Lean_Elab_ComputedFields_initFn_00___x40_Lean_Elab_ComputedFields_4242877025____hygCtx___hyg_2_();
v_res_106_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_106_, 0, _res.v0);
}
return v_res_106_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00__private_Lean_Elab_ComputedFields_0__Lean_Elab_ComputedFields_initFn_00___x40_Lean_Elab_ComputedFields_4242877025____hygCtx___hyg_2__spec__0(lean_object* v_00_u03b1_107_, lean_object* v_msg_108_, lean_object* v___y_109_, lean_object* v___y_110_){
_start:
{
return l_Lean_throwError___at___00__private_Lean_Elab_ComputedFields_0__Lean_Elab_ComputedFields_initFn_00___x40_Lean_Elab_ComputedFields_4242877025____hygCtx___hyg_2__spec__0___redArg(v_msg_108_, v___y_109_, v___y_110_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00__private_Lean_Elab_ComputedFields_0__Lean_Elab_ComputedFields_initFn_00___x40_Lean_Elab_ComputedFields_4242877025____hygCtx___hyg_2__spec__0___boxed(lean_object* v_00_u03b1_114_, lean_object* v_msg_115_, lean_object* v___y_116_, lean_object* v___y_117_, lean_object* v___y_118_){
_start:
{
lean_object* v_res_119_; 
{
struct lean_results_1 _res = l_Lean_throwError___at___00__private_Lean_Elab_ComputedFields_0__Lean_Elab_ComputedFields_initFn_00___x40_Lean_Elab_ComputedFields_4242877025____hygCtx___hyg_2__spec__0(v_00_u03b1_114_, v_msg_115_, v___y_116_, v___y_117_);
v_res_119_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_119_, 0, _res.v0);
}
lean_dec(v___y_117_);
lean_dec_ref(v___y_116_);
return v_res_119_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_ComputedFields_0__Lean_Elab_ComputedFields_computedFieldAttr___regBuiltin_Lean_Elab_ComputedFields_computedFieldAttr_docString__1(){
_start:
{
lean_object* v___x_122_; lean_object* v___x_123_; 
v___x_122_ = ((lean_object*)(l___private_Lean_Elab_ComputedFields_0__Lean_Elab_ComputedFields_initFn___closed__8_00___x40_Lean_Elab_ComputedFields_4242877025____hygCtx___hyg_2_));
v___x_123_ = ((lean_object*)(l___private_Lean_Elab_ComputedFields_0__Lean_Elab_ComputedFields_computedFieldAttr___regBuiltin_Lean_Elab_ComputedFields_computedFieldAttr_docString__1___closed__0));
return l_Lean_addBuiltinDocString(v___x_122_, v___x_123_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_ComputedFields_0__Lean_Elab_ComputedFields_computedFieldAttr___regBuiltin_Lean_Elab_ComputedFields_computedFieldAttr_docString__1___boxed(lean_object* v_a_126_){
_start:
{
lean_object* v_res_127_; 
{
struct lean_results_1 _res = l___private_Lean_Elab_ComputedFields_0__Lean_Elab_ComputedFields_computedFieldAttr___regBuiltin_Lean_Elab_ComputedFields_computedFieldAttr_docString__1();
v_res_127_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_127_, 0, _res.v0);
}
return v_res_127_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_ComputedFields_0__Lean_Elab_ComputedFields_computedFieldAttr___regBuiltin_Lean_Elab_ComputedFields_computedFieldAttr_declRange__3(){
_start:
{
lean_object* v___x_154_; lean_object* v___x_155_; 
v___x_154_ = ((lean_object*)(l___private_Lean_Elab_ComputedFields_0__Lean_Elab_ComputedFields_initFn___closed__8_00___x40_Lean_Elab_ComputedFields_4242877025____hygCtx___hyg_2_));
v___x_155_ = ((lean_object*)(l___private_Lean_Elab_ComputedFields_0__Lean_Elab_ComputedFields_computedFieldAttr___regBuiltin_Lean_Elab_ComputedFields_computedFieldAttr_declRange__3___closed__6));
return l_Lean_addBuiltinDeclarationRanges(v___x_154_, v___x_155_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_ComputedFields_0__Lean_Elab_ComputedFields_computedFieldAttr___regBuiltin_Lean_Elab_ComputedFields_computedFieldAttr_declRange__3___boxed(lean_object* v_a_158_){
_start:
{
lean_object* v_res_159_; 
{
struct lean_results_1 _res = l___private_Lean_Elab_ComputedFields_0__Lean_Elab_ComputedFields_computedFieldAttr___regBuiltin_Lean_Elab_ComputedFields_computedFieldAttr_declRange__3();
v_res_159_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_159_, 0, _res.v0);
}
return v_res_159_;
}
}
static lean_object* _init_l_Lean_Elab_ComputedFields_mkUnsafeCastTo___closed__2(void){
_start:
{
lean_object* v___x_163_; lean_object* v___x_164_; lean_object* v___x_165_; lean_object* v___x_166_; 
v___x_163_ = lean_box(0);
v___x_164_ = lean_unsigned_to_nat(3u);
v___x_165_ = lean_mk_empty_array_with_capacity(v___x_164_);
v___x_166_ = lean_array_push(v___x_165_, v___x_163_);
return v___x_166_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_ComputedFields_mkUnsafeCastTo(lean_object* v_expectedType_167_, lean_object* v_e_168_, lean_object* v_a_169_, lean_object* v_a_170_, lean_object* v_a_171_, lean_object* v_a_172_){
_start:
{
lean_object* v___x_174_; lean_object* v___x_175_; lean_object* v___x_176_; lean_object* v___x_177_; lean_object* v___x_178_; lean_object* v___x_179_; 
v___x_174_ = ((lean_object*)(l_Lean_Elab_ComputedFields_mkUnsafeCastTo___closed__1));
v___x_175_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_175_, 0, v_expectedType_167_);
v___x_176_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_176_, 0, v_e_168_);
v___x_177_ = lean_obj_once(&l_Lean_Elab_ComputedFields_mkUnsafeCastTo___closed__2, &l_Lean_Elab_ComputedFields_mkUnsafeCastTo___closed__2_once, _init_l_Lean_Elab_ComputedFields_mkUnsafeCastTo___closed__2);
v___x_178_ = lean_array_push(v___x_177_, v___x_175_);
v___x_179_ = lean_array_push(v___x_178_, v___x_176_);
return l_Lean_Meta_mkAppOptM(v___x_174_, v___x_179_, v_a_169_, v_a_170_, v_a_171_, v_a_172_);
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_ComputedFields_mkUnsafeCastTo___boxed(lean_object* v_expectedType_182_, lean_object* v_e_183_, lean_object* v_a_184_, lean_object* v_a_185_, lean_object* v_a_186_, lean_object* v_a_187_, lean_object* v_a_188_){
_start:
{
lean_object* v_res_189_; 
{
struct lean_results_1 _res = l_Lean_Elab_ComputedFields_mkUnsafeCastTo(v_expectedType_182_, v_e_183_, v_a_184_, v_a_185_, v_a_186_, v_a_187_);
v_res_189_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_189_, 0, _res.v0);
}
lean_dec(v_a_187_);
lean_dec_ref(v_a_186_);
lean_dec(v_a_185_);
lean_dec_ref(v_a_184_);
return v_res_189_;
}
}
static lean_object* _init_l_panic___at___00Lean_getConstInfoCtor___at___00Lean_Elab_ComputedFields_isScalarField_spec__0_spec__0___closed__0(void){
_start:
{
lean_object* v___x_190_; 
v___x_190_ = l_instMonadEIO___redArg();
return v___x_190_;
}
}
LEAN_EXPORT struct lean_results_1 l_panic___at___00Lean_getConstInfoCtor___at___00Lean_Elab_ComputedFields_isScalarField_spec__0_spec__0(lean_object* v_msg_193_, lean_object* v___y_194_, lean_object* v___y_195_){
_start:
{
lean_object* v___x_197_; lean_object* v___x_198_; lean_object* v_toApplicative_199_; lean_object* v___x_201_; uint8_t v_isShared_202_; uint8_t v_isSharedCheck_230_; 
v___x_197_ = lean_obj_once(&l_panic___at___00Lean_getConstInfoCtor___at___00Lean_Elab_ComputedFields_isScalarField_spec__0_spec__0___closed__0, &l_panic___at___00Lean_getConstInfoCtor___at___00Lean_Elab_ComputedFields_isScalarField_spec__0_spec__0___closed__0_once, _init_l_panic___at___00Lean_getConstInfoCtor___at___00Lean_Elab_ComputedFields_isScalarField_spec__0_spec__0___closed__0);
v___x_198_ = l_StateRefT_x27_instMonad___redArg(v___x_197_);
v_toApplicative_199_ = lean_ctor_get(v___x_198_, 0);
v_isSharedCheck_230_ = !lean_is_exclusive(v___x_198_);
if (v_isSharedCheck_230_ == 0)
{
lean_object* v_unused_231_; 
v_unused_231_ = lean_ctor_get(v___x_198_, 1);
lean_dec(v_unused_231_);
v___x_201_ = v___x_198_;
v_isShared_202_ = v_isSharedCheck_230_;
goto v_resetjp_200_;
}
else
{
lean_inc(v_toApplicative_199_);
lean_dec(v___x_198_);
v___x_201_ = lean_box(0);
v_isShared_202_ = v_isSharedCheck_230_;
goto v_resetjp_200_;
}
v_resetjp_200_:
{
lean_object* v_toFunctor_203_; lean_object* v_toSeq_204_; lean_object* v_toSeqLeft_205_; lean_object* v_toSeqRight_206_; lean_object* v___x_208_; uint8_t v_isShared_209_; uint8_t v_isSharedCheck_228_; 
v_toFunctor_203_ = lean_ctor_get(v_toApplicative_199_, 0);
v_toSeq_204_ = lean_ctor_get(v_toApplicative_199_, 2);
v_toSeqLeft_205_ = lean_ctor_get(v_toApplicative_199_, 3);
v_toSeqRight_206_ = lean_ctor_get(v_toApplicative_199_, 4);
v_isSharedCheck_228_ = !lean_is_exclusive(v_toApplicative_199_);
if (v_isSharedCheck_228_ == 0)
{
lean_object* v_unused_229_; 
v_unused_229_ = lean_ctor_get(v_toApplicative_199_, 1);
lean_dec(v_unused_229_);
v___x_208_ = v_toApplicative_199_;
v_isShared_209_ = v_isSharedCheck_228_;
goto v_resetjp_207_;
}
else
{
lean_inc(v_toSeqRight_206_);
lean_inc(v_toSeqLeft_205_);
lean_inc(v_toSeq_204_);
lean_inc(v_toFunctor_203_);
lean_dec(v_toApplicative_199_);
v___x_208_ = lean_box(0);
v_isShared_209_ = v_isSharedCheck_228_;
goto v_resetjp_207_;
}
v_resetjp_207_:
{
lean_object* v___f_210_; lean_object* v___f_211_; lean_object* v___f_212_; lean_object* v___f_213_; lean_object* v___x_214_; lean_object* v___f_215_; lean_object* v___f_216_; lean_object* v___f_217_; lean_object* v___x_219_; 
v___f_210_ = ((lean_object*)(l_panic___at___00Lean_getConstInfoCtor___at___00Lean_Elab_ComputedFields_isScalarField_spec__0_spec__0___closed__1));
v___f_211_ = ((lean_object*)(l_panic___at___00Lean_getConstInfoCtor___at___00Lean_Elab_ComputedFields_isScalarField_spec__0_spec__0___closed__2));
lean_inc_ref(v_toFunctor_203_);
v___f_212_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__0), 6, 1);
lean_closure_set(v___f_212_, 0, v_toFunctor_203_);
v___f_213_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_213_, 0, v_toFunctor_203_);
v___x_214_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_214_, 0, v___f_212_);
lean_ctor_set(v___x_214_, 1, v___f_213_);
v___f_215_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_215_, 0, v_toSeqRight_206_);
v___f_216_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__3), 6, 1);
lean_closure_set(v___f_216_, 0, v_toSeqLeft_205_);
v___f_217_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__4), 6, 1);
lean_closure_set(v___f_217_, 0, v_toSeq_204_);
if (v_isShared_209_ == 0)
{
lean_ctor_set(v___x_208_, 4, v___f_215_);
lean_ctor_set(v___x_208_, 3, v___f_216_);
lean_ctor_set(v___x_208_, 2, v___f_217_);
lean_ctor_set(v___x_208_, 1, v___f_210_);
lean_ctor_set(v___x_208_, 0, v___x_214_);
v___x_219_ = v___x_208_;
goto v_reusejp_218_;
}
else
{
lean_object* v_reuseFailAlloc_227_; 
v_reuseFailAlloc_227_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_227_, 0, v___x_214_);
lean_ctor_set(v_reuseFailAlloc_227_, 1, v___f_210_);
lean_ctor_set(v_reuseFailAlloc_227_, 2, v___f_217_);
lean_ctor_set(v_reuseFailAlloc_227_, 3, v___f_216_);
lean_ctor_set(v_reuseFailAlloc_227_, 4, v___f_215_);
v___x_219_ = v_reuseFailAlloc_227_;
goto v_reusejp_218_;
}
v_reusejp_218_:
{
lean_object* v___x_221_; 
if (v_isShared_202_ == 0)
{
lean_ctor_set(v___x_201_, 1, v___f_211_);
lean_ctor_set(v___x_201_, 0, v___x_219_);
v___x_221_ = v___x_201_;
goto v_reusejp_220_;
}
else
{
lean_object* v_reuseFailAlloc_226_; 
v_reuseFailAlloc_226_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_226_, 0, v___x_219_);
lean_ctor_set(v_reuseFailAlloc_226_, 1, v___f_211_);
v___x_221_ = v_reuseFailAlloc_226_;
goto v_reusejp_220_;
}
v_reusejp_220_:
{
lean_object* v___x_222_; lean_object* v___x_223_; lean_object* v___x_503__overap_224_; lean_object* v___x_225_; 
v___x_222_ = lean_box(0);
v___x_223_ = l_instInhabitedOfMonad___redArg(v___x_221_, v___x_222_);
v___x_503__overap_224_ = lean_panic_fn_borrowed(v___x_223_, v_msg_193_);
lean_dec(v___x_223_);
lean_inc(v___y_195_);
lean_inc_ref(v___y_194_);
v___x_225_ = lean_apply_3(v___x_503__overap_224_, v___y_194_, v___y_195_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_225_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_225_);
lean_dec_ref(v___x_225_);
return _res;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_panic___at___00Lean_getConstInfoCtor___at___00Lean_Elab_ComputedFields_isScalarField_spec__0_spec__0___boxed(lean_object* v_msg_232_, lean_object* v___y_233_, lean_object* v___y_234_, lean_object* v___y_235_){
_start:
{
lean_object* v_res_236_; 
{
struct lean_results_1 _res = l_panic___at___00Lean_getConstInfoCtor___at___00Lean_Elab_ComputedFields_isScalarField_spec__0_spec__0(v_msg_232_, v___y_233_, v___y_234_);
v_res_236_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_236_, 0, _res.v0);
}
lean_dec(v___y_234_);
lean_dec_ref(v___y_233_);
return v_res_236_;
}
}
static lean_object* _init_l_Lean_getConstInfoCtor___at___00Lean_Elab_ComputedFields_isScalarField_spec__0___closed__1(void){
_start:
{
lean_object* v___x_238_; lean_object* v___x_239_; 
v___x_238_ = ((lean_object*)(l_Lean_getConstInfoCtor___at___00Lean_Elab_ComputedFields_isScalarField_spec__0___closed__0));
v___x_239_ = l_Lean_stringToMessageData(v___x_238_);
return v___x_239_;
}
}
static lean_object* _init_l_Lean_getConstInfoCtor___at___00Lean_Elab_ComputedFields_isScalarField_spec__0___closed__3(void){
_start:
{
lean_object* v___x_241_; lean_object* v___x_242_; 
v___x_241_ = ((lean_object*)(l_Lean_getConstInfoCtor___at___00Lean_Elab_ComputedFields_isScalarField_spec__0___closed__2));
v___x_242_ = l_Lean_stringToMessageData(v___x_241_);
return v___x_242_;
}
}
static lean_object* _init_l_Lean_getConstInfoCtor___at___00Lean_Elab_ComputedFields_isScalarField_spec__0___closed__7(void){
_start:
{
lean_object* v___x_246_; lean_object* v___x_247_; lean_object* v___x_248_; lean_object* v___x_249_; lean_object* v___x_250_; lean_object* v___x_251_; 
v___x_246_ = ((lean_object*)(l_Lean_getConstInfoCtor___at___00Lean_Elab_ComputedFields_isScalarField_spec__0___closed__6));
v___x_247_ = lean_unsigned_to_nat(11u);
v___x_248_ = lean_unsigned_to_nat(122u);
v___x_249_ = ((lean_object*)(l_Lean_getConstInfoCtor___at___00Lean_Elab_ComputedFields_isScalarField_spec__0___closed__5));
v___x_250_ = ((lean_object*)(l_Lean_getConstInfoCtor___at___00Lean_Elab_ComputedFields_isScalarField_spec__0___closed__4));
v___x_251_ = l_mkPanicMessageWithDecl(v___x_250_, v___x_249_, v___x_248_, v___x_247_, v___x_246_);
return v___x_251_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_getConstInfoCtor___at___00Lean_Elab_ComputedFields_isScalarField_spec__0(lean_object* v_constName_252_, lean_object* v___y_253_, lean_object* v___y_254_){
_start:
{
lean_object* v___x_265_; lean_object* v_env_266_; uint8_t v___x_267_; lean_object* v___x_268_; 
v___x_265_ = lean_st_ref_get(v___y_254_);
v_env_266_ = lean_ctor_get(v___x_265_, 0);
lean_inc_ref(v_env_266_);
lean_dec(v___x_265_);
v___x_267_ = 0;
v___x_268_ = l_Lean_Environment_findAsync_x3f(v_env_266_, v_constName_252_, v___x_267_);
lean_dec_ref(v_env_266_);
if (lean_obj_tag(v___x_268_) == 1)
{
lean_object* v_val_269_; uint8_t v_kind_270_; 
v_val_269_ = lean_ctor_get(v___x_268_, 0);
lean_inc(v_val_269_);
lean_dec_ref_known(v___x_268_, 1);
v_kind_270_ = lean_ctor_get_uint8(v_val_269_, sizeof(void*)*3);
if (v_kind_270_ == 6)
{
lean_object* v___x_271_; 
v___x_271_ = l_Lean_AsyncConstantInfo_toConstantInfo(v_val_269_);
if (lean_ptr_tag(v___x_271_) == 6)
{
lean_object* v_val_272_; uint8_t v_tag_273_; 
lean_dec(v_constName_252_);
v_val_272_ = lean_ctor_get(v___x_271_, 0);
lean_inc_ref(v_val_272_);
lean_dec_ref_known(v___x_271_, 1);
v_tag_273_ = 0;
struct lean_results_1 _res = {v_val_272_, v_tag_273_};
return _res;
}
else
{
lean_object* v___x_274_; lean_object* v___y_275_; uint8_t v___y_276_; 
lean_dec_ref(v___x_271_);
v___x_274_ = lean_obj_once(&l_Lean_getConstInfoCtor___at___00Lean_Elab_ComputedFields_isScalarField_spec__0___closed__7, &l_Lean_getConstInfoCtor___at___00Lean_Elab_ComputedFields_isScalarField_spec__0___closed__7_once, _init_l_Lean_getConstInfoCtor___at___00Lean_Elab_ComputedFields_isScalarField_spec__0___closed__7);
{
struct lean_results_1 _res = l_panic___at___00Lean_getConstInfoCtor___at___00Lean_Elab_ComputedFields_isScalarField_spec__0_spec__0(v___x_274_, v___y_253_, v___y_254_);
v___y_275_ = _res.v0;
v___y_276_ = _res.v1;
}
if (v___y_276_ == 0)
{
if (!lean_is_scalar(v___y_275_))
{
lean_object* v_val_277_; uint8_t v_tag_278_; 
lean_dec(v_constName_252_);
v_val_277_ = lean_ctor_get(v___y_275_, 0);
lean_inc(v_val_277_);
lean_dec_ref_known(v___y_275_, 1);
v_tag_278_ = 0;
struct lean_results_1 _res = {v_val_277_, v_tag_278_};
return _res;
}
else
{
goto v___jp_256_;
}
}
else
{
uint8_t v_tag_279_; 
lean_dec(v_constName_252_);
v_tag_279_ = 1;
struct lean_results_1 _res = {v___y_275_, v_tag_279_};
return _res;
}
}
}
else
{
lean_dec(v_val_269_);
goto v___jp_256_;
}
}
else
{
lean_dec(v___x_268_);
goto v___jp_256_;
}
v___jp_256_:
{
lean_object* v___x_257_; uint8_t v___x_258_; lean_object* v___x_259_; lean_object* v___x_260_; lean_object* v___x_261_; lean_object* v___x_262_; 
v___x_257_ = lean_obj_once(&l_Lean_getConstInfoCtor___at___00Lean_Elab_ComputedFields_isScalarField_spec__0___closed__1, &l_Lean_getConstInfoCtor___at___00Lean_Elab_ComputedFields_isScalarField_spec__0___closed__1_once, _init_l_Lean_getConstInfoCtor___at___00Lean_Elab_ComputedFields_isScalarField_spec__0___closed__1);
v___x_258_ = 0;
v___x_259_ = l_Lean_MessageData_ofConstName(v_constName_252_, v___x_258_);
v___x_260_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_260_, 0, v___x_257_);
lean_ctor_set(v___x_260_, 1, v___x_259_);
v___x_261_ = lean_obj_once(&l_Lean_getConstInfoCtor___at___00Lean_Elab_ComputedFields_isScalarField_spec__0___closed__3, &l_Lean_getConstInfoCtor___at___00Lean_Elab_ComputedFields_isScalarField_spec__0___closed__3_once, _init_l_Lean_getConstInfoCtor___at___00Lean_Elab_ComputedFields_isScalarField_spec__0___closed__3);
v___x_262_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_262_, 0, v___x_260_);
lean_ctor_set(v___x_262_, 1, v___x_261_);
return l_Lean_throwError___at___00__private_Lean_Elab_ComputedFields_0__Lean_Elab_ComputedFields_initFn_00___x40_Lean_Elab_ComputedFields_4242877025____hygCtx___hyg_2__spec__0___redArg(v___x_262_, v___y_253_, v___y_254_);
}
}
}
LEAN_EXPORT lean_object* l_Lean_getConstInfoCtor___at___00Lean_Elab_ComputedFields_isScalarField_spec__0___boxed(lean_object* v_constName_280_, lean_object* v___y_281_, lean_object* v___y_282_, lean_object* v___y_283_){
_start:
{
lean_object* v_res_284_; 
{
struct lean_results_1 _res = l_Lean_getConstInfoCtor___at___00Lean_Elab_ComputedFields_isScalarField_spec__0(v_constName_280_, v___y_281_, v___y_282_);
v_res_284_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_284_, 0, _res.v0);
}
lean_dec(v___y_282_);
lean_dec_ref(v___y_281_);
return v_res_284_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_ComputedFields_isScalarField(lean_object* v_ctor_285_, lean_object* v_a_286_, lean_object* v_a_287_){
_start:
{
lean_object* v___y_289_; uint8_t v___y_290_; 
{
struct lean_results_1 _res = l_Lean_getConstInfoCtor___at___00Lean_Elab_ComputedFields_isScalarField_spec__0(v_ctor_285_, v_a_286_, v_a_287_);
v___y_289_ = _res.v0;
v___y_290_ = _res.v1;
}
if (v___y_290_ == 0)
{
lean_object* v___y_291_; uint8_t v___y_292_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_ctorHasRelevantField(v___y_289_, v_a_286_, v_a_287_);
v___y_291_ = _res.v0;
v___y_292_ = _res.v1;
}
if (v___y_292_ == 0)
{
uint8_t v___x_293_; 
v___x_293_ = lean_unbox(v___y_291_);
lean_dec(v___y_291_);
if (v___x_293_ == 0)
{
uint8_t v___x_294_; uint8_t v_tag_295_; lean_object* v___x_296_; 
v___x_294_ = 1;
v_tag_295_ = 0;
v___x_296_ = lean_box(v___x_294_);
struct lean_results_1 _res = {v___x_296_, v_tag_295_};
return _res;
}
else
{
uint8_t v___x_297_; uint8_t v_tag_298_; lean_object* v___x_299_; 
v___x_297_ = 0;
v_tag_298_ = 0;
v___x_299_ = lean_box(v___x_297_);
struct lean_results_1 _res = {v___x_299_, v_tag_298_};
return _res;
}
}
else
{
struct lean_results_1 _res = {v___y_291_, v___y_292_};
return _res;
}
}
else
{
uint8_t v_tag_300_; 
v_tag_300_ = 1;
struct lean_results_1 _res = {v___y_289_, v_tag_300_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_ComputedFields_isScalarField___boxed(lean_object* v_ctor_301_, lean_object* v_a_302_, lean_object* v_a_303_, lean_object* v_a_304_){
_start:
{
lean_object* v_res_305_; 
{
struct lean_results_1 _res = l_Lean_Elab_ComputedFields_isScalarField(v_ctor_301_, v_a_302_, v_a_303_);
v_res_305_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_305_, 0, _res.v0);
}
lean_dec(v_a_303_);
lean_dec_ref(v_a_302_);
return v_res_305_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_Elab_ComputedFields_getComputedFieldValue_spec__1_spec__2(lean_object* v_msgData_306_, lean_object* v___y_307_, lean_object* v___y_308_, lean_object* v___y_309_, lean_object* v___y_310_){
_start:
{
lean_object* v___x_312_; lean_object* v_env_313_; uint8_t v___x_314_; lean_object* v_env_315_; lean_object* v___x_316_; lean_object* v_toCold_317_; lean_object* v_mctx_318_; lean_object* v_lctx_319_; lean_object* v_options_320_; lean_object* v___x_321_; lean_object* v___x_322_; uint8_t v_tag_323_; 
v___x_312_ = lean_st_ref_get(v___y_310_);
v_env_313_ = lean_ctor_get(v___x_312_, 0);
lean_inc_ref(v_env_313_);
lean_dec(v___x_312_);
v___x_314_ = 0;
v_env_315_ = l_Lean_Environment_setRecordingDeps(v_env_313_, v___x_314_);
v___x_316_ = lean_st_ref_get(v___y_308_);
v_toCold_317_ = lean_ctor_get(v___y_309_, 0);
v_mctx_318_ = lean_ctor_get(v___x_316_, 0);
lean_inc_ref(v_mctx_318_);
lean_dec(v___x_316_);
v_lctx_319_ = lean_ctor_get(v___y_307_, 2);
v_options_320_ = lean_ctor_get(v_toCold_317_, 2);
lean_inc_ref(v_options_320_);
lean_inc_ref(v_lctx_319_);
v___x_321_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_321_, 0, v_env_315_);
lean_ctor_set(v___x_321_, 1, v_mctx_318_);
lean_ctor_set(v___x_321_, 2, v_lctx_319_);
lean_ctor_set(v___x_321_, 3, v_options_320_);
v___x_322_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_322_, 0, v___x_321_);
lean_ctor_set(v___x_322_, 1, v_msgData_306_);
v_tag_323_ = 0;
struct lean_results_1 _res = {v___x_322_, v_tag_323_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_Elab_ComputedFields_getComputedFieldValue_spec__1_spec__2___boxed(lean_object* v_msgData_324_, lean_object* v___y_325_, lean_object* v___y_326_, lean_object* v___y_327_, lean_object* v___y_328_, lean_object* v___y_329_){
_start:
{
lean_object* v_res_330_; 
{
struct lean_results_1 _res = l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_Elab_ComputedFields_getComputedFieldValue_spec__1_spec__2(v_msgData_324_, v___y_325_, v___y_326_, v___y_327_, v___y_328_);
v_res_330_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_330_, 0, _res.v0);
}
lean_dec(v___y_328_);
lean_dec_ref(v___y_327_);
lean_dec(v___y_326_);
lean_dec_ref(v___y_325_);
return v_res_330_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_Elab_ComputedFields_getComputedFieldValue_spec__1___redArg(lean_object* v_msg_331_, lean_object* v___y_332_, lean_object* v___y_333_, lean_object* v___y_334_, lean_object* v___y_335_){
_start:
{
lean_object* v_ref_337_; lean_object* v___y_338_; uint8_t v___y_339_; lean_object* v___x_340_; uint8_t v_tag_341_; 
v_ref_337_ = lean_ctor_get(v___y_334_, 2);
{
struct lean_results_1 _res = l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_Elab_ComputedFields_getComputedFieldValue_spec__1_spec__2(v_msg_331_, v___y_332_, v___y_333_, v___y_334_, v___y_335_);
v___y_338_ = _res.v0;
v___y_339_ = _res.v1;
}
lean_inc(v_ref_337_);
v___x_340_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_340_, 0, v_ref_337_);
lean_ctor_set(v___x_340_, 1, v___y_338_);
v_tag_341_ = 1;
struct lean_results_1 _res = {v___x_340_, v_tag_341_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Elab_ComputedFields_getComputedFieldValue_spec__1___redArg___boxed(lean_object* v_msg_342_, lean_object* v___y_343_, lean_object* v___y_344_, lean_object* v___y_345_, lean_object* v___y_346_, lean_object* v___y_347_){
_start:
{
lean_object* v_res_348_; 
{
struct lean_results_1 _res = l_Lean_throwError___at___00Lean_Elab_ComputedFields_getComputedFieldValue_spec__1___redArg(v_msg_342_, v___y_343_, v___y_344_, v___y_345_, v___y_346_);
v_res_348_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_348_, 0, _res.v0);
}
lean_dec(v___y_346_);
lean_dec_ref(v___y_345_);
lean_dec(v___y_344_);
lean_dec_ref(v___y_343_);
return v_res_348_;
}
}
LEAN_EXPORT uint8_t l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_Meta_whnfEasyCases___at___00Lean_Meta_whnfHeadPred___at___00Lean_Elab_ComputedFields_getComputedFieldValue_spec__0_spec__0_spec__3___redArg(lean_object* v_k_349_, lean_object* v_t_350_){
_start:
{
if (!lean_is_scalar(v_t_350_))
{
lean_object* v_k_351_; lean_object* v_l_352_; lean_object* v_r_353_; uint8_t v___x_354_; 
v_k_351_ = lean_ctor_get(v_t_350_, 1);
v_l_352_ = lean_ctor_get(v_t_350_, 3);
v_r_353_ = lean_ctor_get(v_t_350_, 4);
v___x_354_ = l___private_Lean_Data_Name_0__Lean_Name_quickCmpImpl(v_k_349_, v_k_351_);
switch(v___x_354_)
{
case 0:
{
v_t_350_ = v_l_352_;
goto _start;
}
case 1:
{
uint8_t v___x_356_; 
v___x_356_ = 1;
return v___x_356_;
}
case 2:
{
v_t_350_ = v_r_353_;
goto _start;
}
default: LEAN_UNREACHABLE();
}
}
else
{
uint8_t v___x_358_; 
v___x_358_ = 0;
return v___x_358_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_Meta_whnfEasyCases___at___00Lean_Meta_whnfHeadPred___at___00Lean_Elab_ComputedFields_getComputedFieldValue_spec__0_spec__0_spec__3___redArg___boxed(lean_object* v_k_359_, lean_object* v_t_360_){
_start:
{
uint8_t v_res_361_; lean_object* v_r_362_; 
v_res_361_ = l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_Meta_whnfEasyCases___at___00Lean_Meta_whnfHeadPred___at___00Lean_Elab_ComputedFields_getComputedFieldValue_spec__0_spec__0_spec__3___redArg(v_k_359_, v_t_360_);
lean_dec(v_t_360_);
lean_dec(v_k_359_);
v_r_362_ = lean_box(v_res_361_);
return v_r_362_;
}
}
LEAN_EXPORT struct lean_results_1 l_panic___at___00Lean_Meta_whnfEasyCases___at___00Lean_Meta_whnfHeadPred___at___00Lean_Elab_ComputedFields_getComputedFieldValue_spec__0_spec__0_spec__1(lean_object* v_msg_364_, lean_object* v___y_365_, lean_object* v___y_366_, lean_object* v___y_367_, lean_object* v___y_368_){
_start:
{
lean_object* v___f_370_; lean_object* v___x_3050__overap_371_; lean_object* v___x_372_; 
v___f_370_ = ((lean_object*)(l_panic___at___00Lean_Meta_whnfEasyCases___at___00Lean_Meta_whnfHeadPred___at___00Lean_Elab_ComputedFields_getComputedFieldValue_spec__0_spec__0_spec__1___closed__0));
v___x_3050__overap_371_ = lean_panic_fn_borrowed(v___f_370_, v_msg_364_);
lean_inc(v___y_368_);
lean_inc_ref(v___y_367_);
lean_inc(v___y_366_);
lean_inc_ref(v___y_365_);
v___x_372_ = lean_apply_5(v___x_3050__overap_371_, v___y_365_, v___y_366_, v___y_367_, v___y_368_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_372_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_372_);
lean_dec_ref(v___x_372_);
return _res;
}
}
LEAN_EXPORT lean_object* l_panic___at___00Lean_Meta_whnfEasyCases___at___00Lean_Meta_whnfHeadPred___at___00Lean_Elab_ComputedFields_getComputedFieldValue_spec__0_spec__0_spec__1___boxed(lean_object* v_msg_373_, lean_object* v___y_374_, lean_object* v___y_375_, lean_object* v___y_376_, lean_object* v___y_377_, lean_object* v___y_378_){
_start:
{
lean_object* v_res_379_; 
{
struct lean_results_1 _res = l_panic___at___00Lean_Meta_whnfEasyCases___at___00Lean_Meta_whnfHeadPred___at___00Lean_Elab_ComputedFields_getComputedFieldValue_spec__0_spec__0_spec__1(v_msg_373_, v___y_374_, v___y_375_, v___y_376_, v___y_377_);
v_res_379_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_379_, 0, _res.v0);
}
lean_dec(v___y_377_);
lean_dec_ref(v___y_376_);
lean_dec(v___y_375_);
lean_dec_ref(v___y_374_);
return v_res_379_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_getExprMVarAssignment_x3f___at___00Lean_Meta_whnfEasyCases___at___00Lean_Meta_whnfHeadPred___at___00Lean_Elab_ComputedFields_getComputedFieldValue_spec__0_spec__0_spec__4___redArg(lean_object* v_mvarId_380_, lean_object* v___y_381_){
_start:
{
lean_object* v___x_383_; lean_object* v_mctx_384_; lean_object* v___x_385_; uint8_t v_tag_386_; 
v___x_383_ = lean_st_ref_get(v___y_381_);
v_mctx_384_ = lean_ctor_get(v___x_383_, 0);
lean_inc_ref(v_mctx_384_);
lean_dec(v___x_383_);
v___x_385_ = l_Lean_MetavarContext_getExprAssignmentCore_x3f(v_mctx_384_, v_mvarId_380_);
lean_dec_ref(v_mctx_384_);
v_tag_386_ = 0;
struct lean_results_1 _res = {v___x_385_, v_tag_386_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_getExprMVarAssignment_x3f___at___00Lean_Meta_whnfEasyCases___at___00Lean_Meta_whnfHeadPred___at___00Lean_Elab_ComputedFields_getComputedFieldValue_spec__0_spec__0_spec__4___redArg___boxed(lean_object* v_mvarId_387_, lean_object* v___y_388_, lean_object* v___y_389_){
_start:
{
lean_object* v_res_390_; 
{
struct lean_results_1 _res = l_Lean_getExprMVarAssignment_x3f___at___00Lean_Meta_whnfEasyCases___at___00Lean_Meta_whnfHeadPred___at___00Lean_Elab_ComputedFields_getComputedFieldValue_spec__0_spec__0_spec__4___redArg(v_mvarId_387_, v___y_388_);
v_res_390_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_390_, 0, _res.v0);
}
lean_dec(v___y_388_);
lean_dec(v_mvarId_387_);
return v_res_390_;
}
}
static lean_object* _init_l_Lean_Meta_whnfEasyCases___at___00Lean_Meta_whnfEasyCases___at___00Lean_Meta_whnfHeadPred___at___00Lean_Elab_ComputedFields_getComputedFieldValue_spec__0_spec__0_spec__2___closed__3(void){
_start:
{
lean_object* v___x_394_; lean_object* v___x_395_; lean_object* v___x_396_; lean_object* v___x_397_; lean_object* v___x_398_; lean_object* v___x_399_; 
v___x_394_ = ((lean_object*)(l_Lean_Meta_whnfEasyCases___at___00Lean_Meta_whnfEasyCases___at___00Lean_Meta_whnfHeadPred___at___00Lean_Elab_ComputedFields_getComputedFieldValue_spec__0_spec__0_spec__2___closed__2));
v___x_395_ = lean_unsigned_to_nat(22u);
v___x_396_ = lean_unsigned_to_nat(441u);
v___x_397_ = ((lean_object*)(l_Lean_Meta_whnfEasyCases___at___00Lean_Meta_whnfEasyCases___at___00Lean_Meta_whnfHeadPred___at___00Lean_Elab_ComputedFields_getComputedFieldValue_spec__0_spec__0_spec__2___closed__1));
v___x_398_ = ((lean_object*)(l_Lean_Meta_whnfEasyCases___at___00Lean_Meta_whnfEasyCases___at___00Lean_Meta_whnfHeadPred___at___00Lean_Elab_ComputedFields_getComputedFieldValue_spec__0_spec__0_spec__2___closed__0));
v___x_399_ = l_mkPanicMessageWithDecl(v___x_398_, v___x_397_, v___x_396_, v___x_395_, v___x_394_);
return v___x_399_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_whnfEasyCases___at___00Lean_Meta_whnfEasyCases___at___00Lean_Meta_whnfHeadPred___at___00Lean_Elab_ComputedFields_getComputedFieldValue_spec__0_spec__0_spec__2(lean_object* v_ctorTerm_400_, lean_object* v_e_401_, lean_object* v_a_402_, lean_object* v_a_403_, lean_object* v_a_404_, lean_object* v_a_405_){
_start:
{
switch(lean_ptr_tag(v_e_401_))
{
case 0:
{
lean_object* v___x_407_; 
lean_dec_ref_known(v_e_401_, 1);
lean_dec_ref(v_ctorTerm_400_);
v___x_407_ = lean_obj_once(&l_Lean_Meta_whnfEasyCases___at___00Lean_Meta_whnfEasyCases___at___00Lean_Meta_whnfHeadPred___at___00Lean_Elab_ComputedFields_getComputedFieldValue_spec__0_spec__0_spec__2___closed__3, &l_Lean_Meta_whnfEasyCases___at___00Lean_Meta_whnfEasyCases___at___00Lean_Meta_whnfHeadPred___at___00Lean_Elab_ComputedFields_getComputedFieldValue_spec__0_spec__0_spec__2___closed__3_once, _init_l_Lean_Meta_whnfEasyCases___at___00Lean_Meta_whnfEasyCases___at___00Lean_Meta_whnfHeadPred___at___00Lean_Elab_ComputedFields_getComputedFieldValue_spec__0_spec__0_spec__2___closed__3);
return l_panic___at___00Lean_Meta_whnfEasyCases___at___00Lean_Meta_whnfHeadPred___at___00Lean_Elab_ComputedFields_getComputedFieldValue_spec__0_spec__0_spec__1(v___x_407_, v_a_402_, v_a_403_, v_a_404_, v_a_405_);
}
case 1:
{
lean_object* v_fvarId_410_; lean_object* v___y_411_; uint8_t v___y_412_; 
v_fvarId_410_ = lean_ctor_get(v_e_401_, 0);
lean_inc(v_fvarId_410_);
{
struct lean_results_1 _res = l_Lean_FVarId_getDecl___redArg(v_fvarId_410_, v_a_402_, v_a_404_, v_a_405_);
v___y_411_ = _res.v0;
v___y_412_ = _res.v1;
}
if (v___y_412_ == 0)
{
if (lean_obj_tag(v___y_411_) == 1)
{
lean_object* v_value_413_; uint8_t v_nondep_414_; lean_object* v___y_416_; uint8_t v_trackZetaDelta_417_; lean_object* v___y_418_; lean_object* v___y_419_; lean_object* v___y_420_; lean_object* v___y_429_; lean_object* v___y_430_; lean_object* v___y_431_; lean_object* v___y_432_; 
v_value_413_ = lean_ctor_get(v___y_411_, 4);
lean_inc_ref(v_value_413_);
v_nondep_414_ = lean_ctor_get_uint8(v___y_411_, sizeof(void*)*5);
if (v_nondep_414_ == 0)
{
uint8_t v___x_434_; 
v___x_434_ = l_Lean_LocalDecl_isImplementationDetail(v___y_411_);
lean_dec_ref_known(v___y_411_, 5);
if (v___x_434_ == 0)
{
lean_object* v___x_435_; uint8_t v_zetaDelta_436_; 
v___x_435_ = l_Lean_Meta_Context_config(v_a_402_);
v_zetaDelta_436_ = lean_ctor_get_uint8(v___x_435_, 16);
lean_dec_ref(v___x_435_);
if (v_zetaDelta_436_ == 0)
{
uint8_t v_trackZetaDelta_437_; lean_object* v_zetaDeltaSet_438_; uint8_t v___x_439_; 
v_trackZetaDelta_437_ = lean_ctor_get_uint8(v_a_402_, sizeof(void*)*7);
v_zetaDeltaSet_438_ = lean_ctor_get(v_a_402_, 1);
v___x_439_ = l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_Meta_whnfEasyCases___at___00Lean_Meta_whnfHeadPred___at___00Lean_Elab_ComputedFields_getComputedFieldValue_spec__0_spec__0_spec__3___redArg(v_fvarId_410_, v_zetaDeltaSet_438_);
if (v___x_439_ == 0)
{
uint8_t v_tag_440_; 
lean_dec_ref(v_value_413_);
lean_dec_ref(v_ctorTerm_400_);
v_tag_440_ = 0;
struct lean_results_1 _res = {v_e_401_, v_tag_440_};
return _res;
}
else
{
lean_inc(v_fvarId_410_);
lean_dec_ref_known(v_e_401_, 1);
v___y_416_ = v_a_402_;
v_trackZetaDelta_417_ = v_trackZetaDelta_437_;
v___y_418_ = v_a_403_;
v___y_419_ = v_a_404_;
v___y_420_ = v_a_405_;
goto v___jp_415_;
}
}
else
{
lean_inc(v_fvarId_410_);
lean_dec_ref_known(v_e_401_, 1);
v___y_429_ = v_a_402_;
v___y_430_ = v_a_403_;
v___y_431_ = v_a_404_;
v___y_432_ = v_a_405_;
goto v___jp_428_;
}
}
else
{
lean_inc(v_fvarId_410_);
lean_dec_ref_known(v_e_401_, 1);
v___y_429_ = v_a_402_;
v___y_430_ = v_a_403_;
v___y_431_ = v_a_404_;
v___y_432_ = v_a_405_;
goto v___jp_428_;
}
}
else
{
uint8_t v_tag_441_; 
lean_dec_ref(v_value_413_);
lean_dec_ref_known(v___y_411_, 5);
lean_dec_ref(v_ctorTerm_400_);
v_tag_441_ = 0;
struct lean_results_1 _res = {v_e_401_, v_tag_441_};
return _res;
}
v___jp_415_:
{
if (v_trackZetaDelta_417_ == 0)
{
lean_dec(v_fvarId_410_);
v_e_401_ = v_value_413_;
v_a_402_ = v___y_416_;
v_a_403_ = v___y_418_;
v_a_404_ = v___y_419_;
v_a_405_ = v___y_420_;
goto _start;
}
else
{
lean_object* v___y_423_; uint8_t v___y_424_; 
{
struct lean_results_1 _res = l_Lean_Meta_addZetaDeltaFVarId___redArg(v_fvarId_410_, v___y_418_);
v___y_423_ = _res.v0;
v___y_424_ = _res.v1;
}
if (v___y_424_ == 0)
{
lean_dec(v___y_423_);
v_e_401_ = v_value_413_;
v_a_402_ = v___y_416_;
v_a_403_ = v___y_418_;
v_a_404_ = v___y_419_;
v_a_405_ = v___y_420_;
goto _start;
}
else
{
uint8_t v_tag_427_; 
lean_dec_ref(v_value_413_);
lean_dec_ref(v_ctorTerm_400_);
v_tag_427_ = 1;
struct lean_results_1 _res = {v___y_423_, v_tag_427_};
return _res;
}
}
}
v___jp_428_:
{
uint8_t v_trackZetaDelta_433_; 
v_trackZetaDelta_433_ = lean_ctor_get_uint8(v___y_429_, sizeof(void*)*7);
v___y_416_ = v___y_429_;
v_trackZetaDelta_417_ = v_trackZetaDelta_433_;
v___y_418_ = v___y_430_;
v___y_419_ = v___y_431_;
v___y_420_ = v___y_432_;
goto v___jp_415_;
}
}
else
{
uint8_t v_tag_442_; 
lean_dec(v___y_411_);
lean_dec_ref(v_ctorTerm_400_);
v_tag_442_ = 0;
struct lean_results_1 _res = {v_e_401_, v_tag_442_};
return _res;
}
}
else
{
uint8_t v_tag_443_; 
lean_dec_ref_known(v_e_401_, 1);
lean_dec_ref(v_ctorTerm_400_);
v_tag_443_ = 1;
struct lean_results_1 _res = {v___y_411_, v_tag_443_};
return _res;
}
}
case 2:
{
lean_object* v_mvarId_444_; lean_object* v___y_445_; uint8_t v___y_446_; 
v_mvarId_444_ = lean_ctor_get(v_e_401_, 0);
{
struct lean_results_1 _res = l_Lean_getExprMVarAssignment_x3f___at___00Lean_Meta_whnfEasyCases___at___00Lean_Meta_whnfHeadPred___at___00Lean_Elab_ComputedFields_getComputedFieldValue_spec__0_spec__0_spec__4___redArg(v_mvarId_444_, v_a_403_);
v___y_445_ = _res.v0;
v___y_446_ = _res.v1;
}
if (v___y_446_ == 0)
{
if (!lean_is_scalar(v___y_445_))
{
lean_object* v_val_448_; 
lean_dec_ref_known(v_e_401_, 1);
v_val_448_ = lean_ctor_get(v___y_445_, 0);
lean_inc(v_val_448_);
lean_dec_ref_known(v___y_445_, 1);
v_e_401_ = v_val_448_;
goto _start;
}
else
{
uint8_t v_tag_447_; 
lean_dec_ref(v_ctorTerm_400_);
v_tag_447_ = 0;
struct lean_results_1 _res = {v_e_401_, v_tag_447_};
return _res;
}
}
else
{
uint8_t v_tag_451_; 
lean_dec_ref_known(v_e_401_, 1);
lean_dec_ref(v_ctorTerm_400_);
v_tag_451_ = 1;
struct lean_results_1 _res = {v___y_445_, v_tag_451_};
return _res;
}
}
case 3:
{
uint8_t v_tag_452_; 
lean_dec_ref(v_ctorTerm_400_);
v_tag_452_ = 0;
struct lean_results_1 _res = {v_e_401_, v_tag_452_};
return _res;
}
case 6:
{
uint8_t v_tag_453_; 
lean_dec_ref(v_ctorTerm_400_);
v_tag_453_ = 0;
struct lean_results_1 _res = {v_e_401_, v_tag_453_};
return _res;
}
case 7:
{
uint8_t v_tag_454_; 
lean_dec_ref(v_ctorTerm_400_);
v_tag_454_ = 0;
struct lean_results_1 _res = {v_e_401_, v_tag_454_};
return _res;
}
case 9:
{
uint8_t v_tag_455_; 
lean_dec_ref(v_ctorTerm_400_);
v_tag_455_ = 0;
struct lean_results_1 _res = {v_e_401_, v_tag_455_};
return _res;
}
case 10:
{
lean_object* v_expr_456_; 
v_expr_456_ = lean_ctor_get(v_e_401_, 1);
lean_inc_ref(v_expr_456_);
lean_dec_ref_known(v_e_401_, 2);
v_e_401_ = v_expr_456_;
goto _start;
}
default: 
{
lean_object* v___y_459_; uint8_t v___y_460_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_WHNF_0__Lean_Meta_whnfCore_go(v_e_401_, v_a_402_, v_a_403_, v_a_404_, v_a_405_);
v___y_459_ = _res.v0;
v___y_460_ = _res.v1;
}
if (v___y_460_ == 0)
{
uint8_t v___x_461_; 
lean_inc_ref(v_ctorTerm_400_);
v___x_461_ = l_Lean_Expr_occurs(v_ctorTerm_400_, v___y_459_);
if (v___x_461_ == 0)
{
lean_dec_ref(v_ctorTerm_400_);
struct lean_results_1 _res = {v___y_459_, v___y_460_};
return _res;
}
else
{
uint8_t v___x_462_; lean_object* v___y_463_; uint8_t v___y_464_; 
v___x_462_ = 0;
lean_inc(v___y_459_);
{
struct lean_results_1 _res = l_Lean_Meta_unfoldDefinition_x3f(v___y_459_, v___x_462_, v_a_402_, v_a_403_, v_a_404_, v_a_405_);
v___y_463_ = _res.v0;
v___y_464_ = _res.v1;
}
if (v___y_464_ == 0)
{
if (!lean_is_scalar(v___y_463_))
{
lean_object* v_val_466_; 
lean_dec(v___y_459_);
v_val_466_ = lean_ctor_get(v___y_463_, 0);
lean_inc(v_val_466_);
lean_dec_ref_known(v___y_463_, 1);
return l_Lean_Meta_whnfHeadPred___at___00Lean_Elab_ComputedFields_getComputedFieldValue_spec__0(v_ctorTerm_400_, v_val_466_, v_a_402_, v_a_403_, v_a_404_, v_a_405_);
}
else
{
uint8_t v_tag_465_; 
lean_dec_ref(v_ctorTerm_400_);
v_tag_465_ = 0;
struct lean_results_1 _res = {v___y_459_, v_tag_465_};
return _res;
}
}
else
{
uint8_t v_tag_469_; 
lean_dec(v___y_459_);
lean_dec_ref(v_ctorTerm_400_);
v_tag_469_ = 1;
struct lean_results_1 _res = {v___y_463_, v_tag_469_};
return _res;
}
}
}
else
{
lean_dec_ref(v_ctorTerm_400_);
struct lean_results_1 _res = {v___y_459_, v___y_460_};
return _res;
}
}
}
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_whnfEasyCases___at___00Lean_Meta_whnfHeadPred___at___00Lean_Elab_ComputedFields_getComputedFieldValue_spec__0_spec__0(lean_object* v_ctorTerm_470_, lean_object* v_e_471_, lean_object* v_a_472_, lean_object* v_a_473_, lean_object* v_a_474_, lean_object* v_a_475_){
_start:
{
switch(lean_ptr_tag(v_e_471_))
{
case 0:
{
lean_object* v___x_477_; 
lean_dec_ref_known(v_e_471_, 1);
lean_dec_ref(v_ctorTerm_470_);
v___x_477_ = lean_obj_once(&l_Lean_Meta_whnfEasyCases___at___00Lean_Meta_whnfEasyCases___at___00Lean_Meta_whnfHeadPred___at___00Lean_Elab_ComputedFields_getComputedFieldValue_spec__0_spec__0_spec__2___closed__3, &l_Lean_Meta_whnfEasyCases___at___00Lean_Meta_whnfEasyCases___at___00Lean_Meta_whnfHeadPred___at___00Lean_Elab_ComputedFields_getComputedFieldValue_spec__0_spec__0_spec__2___closed__3_once, _init_l_Lean_Meta_whnfEasyCases___at___00Lean_Meta_whnfEasyCases___at___00Lean_Meta_whnfHeadPred___at___00Lean_Elab_ComputedFields_getComputedFieldValue_spec__0_spec__0_spec__2___closed__3);
return l_panic___at___00Lean_Meta_whnfEasyCases___at___00Lean_Meta_whnfHeadPred___at___00Lean_Elab_ComputedFields_getComputedFieldValue_spec__0_spec__0_spec__1(v___x_477_, v_a_472_, v_a_473_, v_a_474_, v_a_475_);
}
case 1:
{
lean_object* v_fvarId_480_; lean_object* v___y_481_; uint8_t v___y_482_; 
v_fvarId_480_ = lean_ctor_get(v_e_471_, 0);
lean_inc(v_fvarId_480_);
{
struct lean_results_1 _res = l_Lean_FVarId_getDecl___redArg(v_fvarId_480_, v_a_472_, v_a_474_, v_a_475_);
v___y_481_ = _res.v0;
v___y_482_ = _res.v1;
}
if (v___y_482_ == 0)
{
if (lean_obj_tag(v___y_481_) == 1)
{
lean_object* v_value_483_; uint8_t v_nondep_484_; lean_object* v___y_486_; uint8_t v_trackZetaDelta_487_; lean_object* v___y_488_; lean_object* v___y_489_; lean_object* v___y_490_; lean_object* v___y_499_; lean_object* v___y_500_; lean_object* v___y_501_; lean_object* v___y_502_; 
v_value_483_ = lean_ctor_get(v___y_481_, 4);
lean_inc_ref(v_value_483_);
v_nondep_484_ = lean_ctor_get_uint8(v___y_481_, sizeof(void*)*5);
if (v_nondep_484_ == 0)
{
uint8_t v___x_504_; 
v___x_504_ = l_Lean_LocalDecl_isImplementationDetail(v___y_481_);
lean_dec_ref_known(v___y_481_, 5);
if (v___x_504_ == 0)
{
lean_object* v___x_505_; uint8_t v_zetaDelta_506_; 
v___x_505_ = l_Lean_Meta_Context_config(v_a_472_);
v_zetaDelta_506_ = lean_ctor_get_uint8(v___x_505_, 16);
lean_dec_ref(v___x_505_);
if (v_zetaDelta_506_ == 0)
{
uint8_t v_trackZetaDelta_507_; lean_object* v_zetaDeltaSet_508_; uint8_t v___x_509_; 
v_trackZetaDelta_507_ = lean_ctor_get_uint8(v_a_472_, sizeof(void*)*7);
v_zetaDeltaSet_508_ = lean_ctor_get(v_a_472_, 1);
v___x_509_ = l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_Meta_whnfEasyCases___at___00Lean_Meta_whnfHeadPred___at___00Lean_Elab_ComputedFields_getComputedFieldValue_spec__0_spec__0_spec__3___redArg(v_fvarId_480_, v_zetaDeltaSet_508_);
if (v___x_509_ == 0)
{
uint8_t v_tag_510_; 
lean_dec_ref(v_value_483_);
lean_dec_ref(v_ctorTerm_470_);
v_tag_510_ = 0;
struct lean_results_1 _res = {v_e_471_, v_tag_510_};
return _res;
}
else
{
lean_inc(v_fvarId_480_);
lean_dec_ref_known(v_e_471_, 1);
v___y_486_ = v_a_472_;
v_trackZetaDelta_487_ = v_trackZetaDelta_507_;
v___y_488_ = v_a_473_;
v___y_489_ = v_a_474_;
v___y_490_ = v_a_475_;
goto v___jp_485_;
}
}
else
{
lean_inc(v_fvarId_480_);
lean_dec_ref_known(v_e_471_, 1);
v___y_499_ = v_a_472_;
v___y_500_ = v_a_473_;
v___y_501_ = v_a_474_;
v___y_502_ = v_a_475_;
goto v___jp_498_;
}
}
else
{
lean_inc(v_fvarId_480_);
lean_dec_ref_known(v_e_471_, 1);
v___y_499_ = v_a_472_;
v___y_500_ = v_a_473_;
v___y_501_ = v_a_474_;
v___y_502_ = v_a_475_;
goto v___jp_498_;
}
}
else
{
uint8_t v_tag_511_; 
lean_dec_ref(v_value_483_);
lean_dec_ref_known(v___y_481_, 5);
lean_dec_ref(v_ctorTerm_470_);
v_tag_511_ = 0;
struct lean_results_1 _res = {v_e_471_, v_tag_511_};
return _res;
}
v___jp_485_:
{
if (v_trackZetaDelta_487_ == 0)
{
lean_dec(v_fvarId_480_);
return l_Lean_Meta_whnfEasyCases___at___00Lean_Meta_whnfEasyCases___at___00Lean_Meta_whnfHeadPred___at___00Lean_Elab_ComputedFields_getComputedFieldValue_spec__0_spec__0_spec__2(v_ctorTerm_470_, v_value_483_, v___y_486_, v___y_488_, v___y_489_, v___y_490_);
}
else
{
lean_object* v___y_493_; uint8_t v___y_494_; 
{
struct lean_results_1 _res = l_Lean_Meta_addZetaDeltaFVarId___redArg(v_fvarId_480_, v___y_488_);
v___y_493_ = _res.v0;
v___y_494_ = _res.v1;
}
if (v___y_494_ == 0)
{
lean_dec(v___y_493_);
return l_Lean_Meta_whnfEasyCases___at___00Lean_Meta_whnfEasyCases___at___00Lean_Meta_whnfHeadPred___at___00Lean_Elab_ComputedFields_getComputedFieldValue_spec__0_spec__0_spec__2(v_ctorTerm_470_, v_value_483_, v___y_486_, v___y_488_, v___y_489_, v___y_490_);
}
else
{
uint8_t v_tag_497_; 
lean_dec_ref(v_value_483_);
lean_dec_ref(v_ctorTerm_470_);
v_tag_497_ = 1;
struct lean_results_1 _res = {v___y_493_, v_tag_497_};
return _res;
}
}
}
v___jp_498_:
{
uint8_t v_trackZetaDelta_503_; 
v_trackZetaDelta_503_ = lean_ctor_get_uint8(v___y_499_, sizeof(void*)*7);
v___y_486_ = v___y_499_;
v_trackZetaDelta_487_ = v_trackZetaDelta_503_;
v___y_488_ = v___y_500_;
v___y_489_ = v___y_501_;
v___y_490_ = v___y_502_;
goto v___jp_485_;
}
}
else
{
uint8_t v_tag_512_; 
lean_dec(v___y_481_);
lean_dec_ref(v_ctorTerm_470_);
v_tag_512_ = 0;
struct lean_results_1 _res = {v_e_471_, v_tag_512_};
return _res;
}
}
else
{
uint8_t v_tag_513_; 
lean_dec_ref_known(v_e_471_, 1);
lean_dec_ref(v_ctorTerm_470_);
v_tag_513_ = 1;
struct lean_results_1 _res = {v___y_481_, v_tag_513_};
return _res;
}
}
case 2:
{
lean_object* v_mvarId_514_; lean_object* v___y_515_; uint8_t v___y_516_; 
v_mvarId_514_ = lean_ctor_get(v_e_471_, 0);
{
struct lean_results_1 _res = l_Lean_getExprMVarAssignment_x3f___at___00Lean_Meta_whnfEasyCases___at___00Lean_Meta_whnfHeadPred___at___00Lean_Elab_ComputedFields_getComputedFieldValue_spec__0_spec__0_spec__4___redArg(v_mvarId_514_, v_a_473_);
v___y_515_ = _res.v0;
v___y_516_ = _res.v1;
}
if (v___y_516_ == 0)
{
if (!lean_is_scalar(v___y_515_))
{
lean_object* v_val_518_; 
lean_dec_ref_known(v_e_471_, 1);
v_val_518_ = lean_ctor_get(v___y_515_, 0);
lean_inc(v_val_518_);
lean_dec_ref_known(v___y_515_, 1);
return l_Lean_Meta_whnfEasyCases___at___00Lean_Meta_whnfEasyCases___at___00Lean_Meta_whnfHeadPred___at___00Lean_Elab_ComputedFields_getComputedFieldValue_spec__0_spec__0_spec__2(v_ctorTerm_470_, v_val_518_, v_a_472_, v_a_473_, v_a_474_, v_a_475_);
}
else
{
uint8_t v_tag_517_; 
lean_dec_ref(v_ctorTerm_470_);
v_tag_517_ = 0;
struct lean_results_1 _res = {v_e_471_, v_tag_517_};
return _res;
}
}
else
{
uint8_t v_tag_521_; 
lean_dec_ref_known(v_e_471_, 1);
lean_dec_ref(v_ctorTerm_470_);
v_tag_521_ = 1;
struct lean_results_1 _res = {v___y_515_, v_tag_521_};
return _res;
}
}
case 3:
{
uint8_t v_tag_522_; 
lean_dec_ref(v_ctorTerm_470_);
v_tag_522_ = 0;
struct lean_results_1 _res = {v_e_471_, v_tag_522_};
return _res;
}
case 6:
{
uint8_t v_tag_523_; 
lean_dec_ref(v_ctorTerm_470_);
v_tag_523_ = 0;
struct lean_results_1 _res = {v_e_471_, v_tag_523_};
return _res;
}
case 7:
{
uint8_t v_tag_524_; 
lean_dec_ref(v_ctorTerm_470_);
v_tag_524_ = 0;
struct lean_results_1 _res = {v_e_471_, v_tag_524_};
return _res;
}
case 9:
{
uint8_t v_tag_525_; 
lean_dec_ref(v_ctorTerm_470_);
v_tag_525_ = 0;
struct lean_results_1 _res = {v_e_471_, v_tag_525_};
return _res;
}
case 10:
{
lean_object* v_expr_526_; 
v_expr_526_ = lean_ctor_get(v_e_471_, 1);
lean_inc_ref(v_expr_526_);
lean_dec_ref_known(v_e_471_, 2);
return l_Lean_Meta_whnfEasyCases___at___00Lean_Meta_whnfEasyCases___at___00Lean_Meta_whnfHeadPred___at___00Lean_Elab_ComputedFields_getComputedFieldValue_spec__0_spec__0_spec__2(v_ctorTerm_470_, v_expr_526_, v_a_472_, v_a_473_, v_a_474_, v_a_475_);
}
default: 
{
lean_object* v___y_529_; uint8_t v___y_530_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_WHNF_0__Lean_Meta_whnfCore_go(v_e_471_, v_a_472_, v_a_473_, v_a_474_, v_a_475_);
v___y_529_ = _res.v0;
v___y_530_ = _res.v1;
}
if (v___y_530_ == 0)
{
uint8_t v___x_531_; 
lean_inc_ref(v_ctorTerm_470_);
v___x_531_ = l_Lean_Expr_occurs(v_ctorTerm_470_, v___y_529_);
if (v___x_531_ == 0)
{
lean_dec_ref(v_ctorTerm_470_);
struct lean_results_1 _res = {v___y_529_, v___y_530_};
return _res;
}
else
{
uint8_t v___x_532_; lean_object* v___y_533_; uint8_t v___y_534_; 
v___x_532_ = 0;
lean_inc(v___y_529_);
{
struct lean_results_1 _res = l_Lean_Meta_unfoldDefinition_x3f(v___y_529_, v___x_532_, v_a_472_, v_a_473_, v_a_474_, v_a_475_);
v___y_533_ = _res.v0;
v___y_534_ = _res.v1;
}
if (v___y_534_ == 0)
{
if (!lean_is_scalar(v___y_533_))
{
lean_object* v_val_536_; 
lean_dec(v___y_529_);
v_val_536_ = lean_ctor_get(v___y_533_, 0);
lean_inc(v_val_536_);
lean_dec_ref_known(v___y_533_, 1);
return l_Lean_Meta_whnfHeadPred___at___00Lean_Elab_ComputedFields_getComputedFieldValue_spec__0(v_ctorTerm_470_, v_val_536_, v_a_472_, v_a_473_, v_a_474_, v_a_475_);
}
else
{
uint8_t v_tag_535_; 
lean_dec_ref(v_ctorTerm_470_);
v_tag_535_ = 0;
struct lean_results_1 _res = {v___y_529_, v_tag_535_};
return _res;
}
}
else
{
uint8_t v_tag_539_; 
lean_dec(v___y_529_);
lean_dec_ref(v_ctorTerm_470_);
v_tag_539_ = 1;
struct lean_results_1 _res = {v___y_533_, v_tag_539_};
return _res;
}
}
}
else
{
lean_dec_ref(v_ctorTerm_470_);
struct lean_results_1 _res = {v___y_529_, v___y_530_};
return _res;
}
}
}
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_whnfHeadPred___at___00Lean_Elab_ComputedFields_getComputedFieldValue_spec__0(lean_object* v_ctorTerm_540_, lean_object* v_e_541_, lean_object* v_a_542_, lean_object* v_a_543_, lean_object* v_a_544_, lean_object* v_a_545_){
_start:
{
return l_Lean_Meta_whnfEasyCases___at___00Lean_Meta_whnfHeadPred___at___00Lean_Elab_ComputedFields_getComputedFieldValue_spec__0_spec__0(v_ctorTerm_540_, v_e_541_, v_a_542_, v_a_543_, v_a_544_, v_a_545_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_whnfHeadPred___at___00Lean_Elab_ComputedFields_getComputedFieldValue_spec__0___boxed(lean_object* v_ctorTerm_549_, lean_object* v_e_550_, lean_object* v_a_551_, lean_object* v_a_552_, lean_object* v_a_553_, lean_object* v_a_554_, lean_object* v_a_555_){
_start:
{
lean_object* v_res_556_; 
{
struct lean_results_1 _res = l_Lean_Meta_whnfHeadPred___at___00Lean_Elab_ComputedFields_getComputedFieldValue_spec__0(v_ctorTerm_549_, v_e_550_, v_a_551_, v_a_552_, v_a_553_, v_a_554_);
v_res_556_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_556_, 0, _res.v0);
}
lean_dec(v_a_554_);
lean_dec_ref(v_a_553_);
lean_dec(v_a_552_);
lean_dec_ref(v_a_551_);
return v_res_556_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_whnfEasyCases___at___00Lean_Meta_whnfEasyCases___at___00Lean_Meta_whnfHeadPred___at___00Lean_Elab_ComputedFields_getComputedFieldValue_spec__0_spec__0_spec__2___boxed(lean_object* v_ctorTerm_557_, lean_object* v_e_558_, lean_object* v_a_559_, lean_object* v_a_560_, lean_object* v_a_561_, lean_object* v_a_562_, lean_object* v_a_563_){
_start:
{
lean_object* v_res_564_; 
{
struct lean_results_1 _res = l_Lean_Meta_whnfEasyCases___at___00Lean_Meta_whnfEasyCases___at___00Lean_Meta_whnfHeadPred___at___00Lean_Elab_ComputedFields_getComputedFieldValue_spec__0_spec__0_spec__2(v_ctorTerm_557_, v_e_558_, v_a_559_, v_a_560_, v_a_561_, v_a_562_);
v_res_564_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_564_, 0, _res.v0);
}
lean_dec(v_a_562_);
lean_dec_ref(v_a_561_);
lean_dec(v_a_560_);
lean_dec_ref(v_a_559_);
return v_res_564_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_whnfEasyCases___at___00Lean_Meta_whnfHeadPred___at___00Lean_Elab_ComputedFields_getComputedFieldValue_spec__0_spec__0___boxed(lean_object* v_ctorTerm_565_, lean_object* v_e_566_, lean_object* v_a_567_, lean_object* v_a_568_, lean_object* v_a_569_, lean_object* v_a_570_, lean_object* v_a_571_){
_start:
{
lean_object* v_res_572_; 
{
struct lean_results_1 _res = l_Lean_Meta_whnfEasyCases___at___00Lean_Meta_whnfHeadPred___at___00Lean_Elab_ComputedFields_getComputedFieldValue_spec__0_spec__0(v_ctorTerm_565_, v_e_566_, v_a_567_, v_a_568_, v_a_569_, v_a_570_);
v_res_572_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_572_, 0, _res.v0);
}
lean_dec(v_a_570_);
lean_dec_ref(v_a_569_);
lean_dec(v_a_568_);
lean_dec_ref(v_a_567_);
return v_res_572_;
}
}
static lean_object* _init_l_Lean_getConstInfoInduct___at___00Lean_Elab_ComputedFields_getComputedFieldValue_spec__3___closed__1(void){
_start:
{
lean_object* v___x_574_; lean_object* v___x_575_; 
v___x_574_ = ((lean_object*)(l_Lean_getConstInfoInduct___at___00Lean_Elab_ComputedFields_getComputedFieldValue_spec__3___closed__0));
v___x_575_ = l_Lean_stringToMessageData(v___x_574_);
return v___x_575_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_getConstInfoInduct___at___00Lean_Elab_ComputedFields_getComputedFieldValue_spec__3(lean_object* v_constName_576_, lean_object* v___y_577_, lean_object* v___y_578_, lean_object* v___y_579_, lean_object* v___y_580_){
_start:
{
lean_object* v___x_582_; lean_object* v_env_583_; lean_object* v___x_584_; 
v___x_582_ = lean_st_ref_get(v___y_580_);
v_env_583_ = lean_ctor_get(v___x_582_, 0);
lean_inc_ref(v_env_583_);
lean_dec(v___x_582_);
v___x_584_ = l_Lean_isInductiveCore_x3f(v_env_583_, v_constName_576_);
lean_dec_ref(v_env_583_);
if (!lean_is_scalar(v___x_584_))
{
lean_object* v_val_593_; uint8_t v_tag_594_; 
lean_dec(v_constName_576_);
v_val_593_ = lean_ctor_get(v___x_584_, 0);
lean_inc(v_val_593_);
lean_dec_ref_known(v___x_584_, 1);
v_tag_594_ = 0;
struct lean_results_1 _res = {v_val_593_, v_tag_594_};
return _res;
}
else
{
lean_object* v___x_585_; uint8_t v___x_586_; lean_object* v___x_587_; lean_object* v___x_588_; lean_object* v___x_589_; lean_object* v___x_590_; 
v___x_585_ = lean_obj_once(&l_Lean_getConstInfoCtor___at___00Lean_Elab_ComputedFields_isScalarField_spec__0___closed__1, &l_Lean_getConstInfoCtor___at___00Lean_Elab_ComputedFields_isScalarField_spec__0___closed__1_once, _init_l_Lean_getConstInfoCtor___at___00Lean_Elab_ComputedFields_isScalarField_spec__0___closed__1);
v___x_586_ = 0;
v___x_587_ = l_Lean_MessageData_ofConstName(v_constName_576_, v___x_586_);
v___x_588_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_588_, 0, v___x_585_);
lean_ctor_set(v___x_588_, 1, v___x_587_);
v___x_589_ = lean_obj_once(&l_Lean_getConstInfoInduct___at___00Lean_Elab_ComputedFields_getComputedFieldValue_spec__3___closed__1, &l_Lean_getConstInfoInduct___at___00Lean_Elab_ComputedFields_getComputedFieldValue_spec__3___closed__1_once, _init_l_Lean_getConstInfoInduct___at___00Lean_Elab_ComputedFields_getComputedFieldValue_spec__3___closed__1);
v___x_590_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_590_, 0, v___x_588_);
lean_ctor_set(v___x_590_, 1, v___x_589_);
return l_Lean_throwError___at___00Lean_Elab_ComputedFields_getComputedFieldValue_spec__1___redArg(v___x_590_, v___y_577_, v___y_578_, v___y_579_, v___y_580_);
}
}
}
LEAN_EXPORT lean_object* l_Lean_getConstInfoInduct___at___00Lean_Elab_ComputedFields_getComputedFieldValue_spec__3___boxed(lean_object* v_constName_595_, lean_object* v___y_596_, lean_object* v___y_597_, lean_object* v___y_598_, lean_object* v___y_599_, lean_object* v___y_600_){
_start:
{
lean_object* v_res_601_; 
{
struct lean_results_1 _res = l_Lean_getConstInfoInduct___at___00Lean_Elab_ComputedFields_getComputedFieldValue_spec__3(v_constName_595_, v___y_596_, v___y_597_, v___y_598_, v___y_599_);
v_res_601_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_601_, 0, _res.v0);
}
lean_dec(v___y_599_);
lean_dec_ref(v___y_598_);
lean_dec(v___y_597_);
lean_dec_ref(v___y_596_);
return v_res_601_;
}
}
LEAN_EXPORT struct lean_results_1 l_panic___at___00Lean_getConstInfoCtor___at___00Lean_Elab_ComputedFields_getComputedFieldValue_spec__2_spec__4(lean_object* v_msg_604_, lean_object* v___y_605_, lean_object* v___y_606_, lean_object* v___y_607_, lean_object* v___y_608_){
_start:
{
lean_object* v___x_610_; lean_object* v___x_611_; lean_object* v_toApplicative_612_; lean_object* v___x_614_; uint8_t v_isShared_615_; uint8_t v_isSharedCheck_673_; 
v___x_610_ = lean_obj_once(&l_panic___at___00Lean_getConstInfoCtor___at___00Lean_Elab_ComputedFields_isScalarField_spec__0_spec__0___closed__0, &l_panic___at___00Lean_getConstInfoCtor___at___00Lean_Elab_ComputedFields_isScalarField_spec__0_spec__0___closed__0_once, _init_l_panic___at___00Lean_getConstInfoCtor___at___00Lean_Elab_ComputedFields_isScalarField_spec__0_spec__0___closed__0);
v___x_611_ = l_StateRefT_x27_instMonad___redArg(v___x_610_);
v_toApplicative_612_ = lean_ctor_get(v___x_611_, 0);
v_isSharedCheck_673_ = !lean_is_exclusive(v___x_611_);
if (v_isSharedCheck_673_ == 0)
{
lean_object* v_unused_674_; 
v_unused_674_ = lean_ctor_get(v___x_611_, 1);
lean_dec(v_unused_674_);
v___x_614_ = v___x_611_;
v_isShared_615_ = v_isSharedCheck_673_;
goto v_resetjp_613_;
}
else
{
lean_inc(v_toApplicative_612_);
lean_dec(v___x_611_);
v___x_614_ = lean_box(0);
v_isShared_615_ = v_isSharedCheck_673_;
goto v_resetjp_613_;
}
v_resetjp_613_:
{
lean_object* v_toFunctor_616_; lean_object* v_toSeq_617_; lean_object* v_toSeqLeft_618_; lean_object* v_toSeqRight_619_; lean_object* v___x_621_; uint8_t v_isShared_622_; uint8_t v_isSharedCheck_671_; 
v_toFunctor_616_ = lean_ctor_get(v_toApplicative_612_, 0);
v_toSeq_617_ = lean_ctor_get(v_toApplicative_612_, 2);
v_toSeqLeft_618_ = lean_ctor_get(v_toApplicative_612_, 3);
v_toSeqRight_619_ = lean_ctor_get(v_toApplicative_612_, 4);
v_isSharedCheck_671_ = !lean_is_exclusive(v_toApplicative_612_);
if (v_isSharedCheck_671_ == 0)
{
lean_object* v_unused_672_; 
v_unused_672_ = lean_ctor_get(v_toApplicative_612_, 1);
lean_dec(v_unused_672_);
v___x_621_ = v_toApplicative_612_;
v_isShared_622_ = v_isSharedCheck_671_;
goto v_resetjp_620_;
}
else
{
lean_inc(v_toSeqRight_619_);
lean_inc(v_toSeqLeft_618_);
lean_inc(v_toSeq_617_);
lean_inc(v_toFunctor_616_);
lean_dec(v_toApplicative_612_);
v___x_621_ = lean_box(0);
v_isShared_622_ = v_isSharedCheck_671_;
goto v_resetjp_620_;
}
v_resetjp_620_:
{
lean_object* v___f_623_; lean_object* v___f_624_; lean_object* v___f_625_; lean_object* v___f_626_; lean_object* v___x_627_; lean_object* v___f_628_; lean_object* v___f_629_; lean_object* v___f_630_; lean_object* v___x_632_; 
v___f_623_ = ((lean_object*)(l_panic___at___00Lean_getConstInfoCtor___at___00Lean_Elab_ComputedFields_isScalarField_spec__0_spec__0___closed__1));
v___f_624_ = ((lean_object*)(l_panic___at___00Lean_getConstInfoCtor___at___00Lean_Elab_ComputedFields_isScalarField_spec__0_spec__0___closed__2));
lean_inc_ref(v_toFunctor_616_);
v___f_625_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__0), 6, 1);
lean_closure_set(v___f_625_, 0, v_toFunctor_616_);
v___f_626_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_626_, 0, v_toFunctor_616_);
v___x_627_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_627_, 0, v___f_625_);
lean_ctor_set(v___x_627_, 1, v___f_626_);
v___f_628_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_628_, 0, v_toSeqRight_619_);
v___f_629_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__3), 6, 1);
lean_closure_set(v___f_629_, 0, v_toSeqLeft_618_);
v___f_630_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__4), 6, 1);
lean_closure_set(v___f_630_, 0, v_toSeq_617_);
if (v_isShared_622_ == 0)
{
lean_ctor_set(v___x_621_, 4, v___f_628_);
lean_ctor_set(v___x_621_, 3, v___f_629_);
lean_ctor_set(v___x_621_, 2, v___f_630_);
lean_ctor_set(v___x_621_, 1, v___f_623_);
lean_ctor_set(v___x_621_, 0, v___x_627_);
v___x_632_ = v___x_621_;
goto v_reusejp_631_;
}
else
{
lean_object* v_reuseFailAlloc_670_; 
v_reuseFailAlloc_670_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_670_, 0, v___x_627_);
lean_ctor_set(v_reuseFailAlloc_670_, 1, v___f_623_);
lean_ctor_set(v_reuseFailAlloc_670_, 2, v___f_630_);
lean_ctor_set(v_reuseFailAlloc_670_, 3, v___f_629_);
lean_ctor_set(v_reuseFailAlloc_670_, 4, v___f_628_);
v___x_632_ = v_reuseFailAlloc_670_;
goto v_reusejp_631_;
}
v_reusejp_631_:
{
lean_object* v___x_634_; 
if (v_isShared_615_ == 0)
{
lean_ctor_set(v___x_614_, 1, v___f_624_);
lean_ctor_set(v___x_614_, 0, v___x_632_);
v___x_634_ = v___x_614_;
goto v_reusejp_633_;
}
else
{
lean_object* v_reuseFailAlloc_669_; 
v_reuseFailAlloc_669_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_669_, 0, v___x_632_);
lean_ctor_set(v_reuseFailAlloc_669_, 1, v___f_624_);
v___x_634_ = v_reuseFailAlloc_669_;
goto v_reusejp_633_;
}
v_reusejp_633_:
{
lean_object* v___x_635_; lean_object* v_toApplicative_636_; lean_object* v___x_638_; uint8_t v_isShared_639_; uint8_t v_isSharedCheck_667_; 
v___x_635_ = l_StateRefT_x27_instMonad___redArg(v___x_634_);
v_toApplicative_636_ = lean_ctor_get(v___x_635_, 0);
v_isSharedCheck_667_ = !lean_is_exclusive(v___x_635_);
if (v_isSharedCheck_667_ == 0)
{
lean_object* v_unused_668_; 
v_unused_668_ = lean_ctor_get(v___x_635_, 1);
lean_dec(v_unused_668_);
v___x_638_ = v___x_635_;
v_isShared_639_ = v_isSharedCheck_667_;
goto v_resetjp_637_;
}
else
{
lean_inc(v_toApplicative_636_);
lean_dec(v___x_635_);
v___x_638_ = lean_box(0);
v_isShared_639_ = v_isSharedCheck_667_;
goto v_resetjp_637_;
}
v_resetjp_637_:
{
lean_object* v_toFunctor_640_; lean_object* v_toSeq_641_; lean_object* v_toSeqLeft_642_; lean_object* v_toSeqRight_643_; lean_object* v___x_645_; uint8_t v_isShared_646_; uint8_t v_isSharedCheck_665_; 
v_toFunctor_640_ = lean_ctor_get(v_toApplicative_636_, 0);
v_toSeq_641_ = lean_ctor_get(v_toApplicative_636_, 2);
v_toSeqLeft_642_ = lean_ctor_get(v_toApplicative_636_, 3);
v_toSeqRight_643_ = lean_ctor_get(v_toApplicative_636_, 4);
v_isSharedCheck_665_ = !lean_is_exclusive(v_toApplicative_636_);
if (v_isSharedCheck_665_ == 0)
{
lean_object* v_unused_666_; 
v_unused_666_ = lean_ctor_get(v_toApplicative_636_, 1);
lean_dec(v_unused_666_);
v___x_645_ = v_toApplicative_636_;
v_isShared_646_ = v_isSharedCheck_665_;
goto v_resetjp_644_;
}
else
{
lean_inc(v_toSeqRight_643_);
lean_inc(v_toSeqLeft_642_);
lean_inc(v_toSeq_641_);
lean_inc(v_toFunctor_640_);
lean_dec(v_toApplicative_636_);
v___x_645_ = lean_box(0);
v_isShared_646_ = v_isSharedCheck_665_;
goto v_resetjp_644_;
}
v_resetjp_644_:
{
lean_object* v___f_647_; lean_object* v___f_648_; lean_object* v___f_649_; lean_object* v___f_650_; lean_object* v___x_651_; lean_object* v___f_652_; lean_object* v___f_653_; lean_object* v___f_654_; lean_object* v___x_656_; 
v___f_647_ = ((lean_object*)(l_panic___at___00Lean_getConstInfoCtor___at___00Lean_Elab_ComputedFields_getComputedFieldValue_spec__2_spec__4___closed__0));
v___f_648_ = ((lean_object*)(l_panic___at___00Lean_getConstInfoCtor___at___00Lean_Elab_ComputedFields_getComputedFieldValue_spec__2_spec__4___closed__1));
lean_inc_ref(v_toFunctor_640_);
v___f_649_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__0), 6, 1);
lean_closure_set(v___f_649_, 0, v_toFunctor_640_);
v___f_650_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_650_, 0, v_toFunctor_640_);
v___x_651_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_651_, 0, v___f_649_);
lean_ctor_set(v___x_651_, 1, v___f_650_);
v___f_652_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_652_, 0, v_toSeqRight_643_);
v___f_653_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__3), 6, 1);
lean_closure_set(v___f_653_, 0, v_toSeqLeft_642_);
v___f_654_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__4), 6, 1);
lean_closure_set(v___f_654_, 0, v_toSeq_641_);
if (v_isShared_646_ == 0)
{
lean_ctor_set(v___x_645_, 4, v___f_652_);
lean_ctor_set(v___x_645_, 3, v___f_653_);
lean_ctor_set(v___x_645_, 2, v___f_654_);
lean_ctor_set(v___x_645_, 1, v___f_647_);
lean_ctor_set(v___x_645_, 0, v___x_651_);
v___x_656_ = v___x_645_;
goto v_reusejp_655_;
}
else
{
lean_object* v_reuseFailAlloc_664_; 
v_reuseFailAlloc_664_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_664_, 0, v___x_651_);
lean_ctor_set(v_reuseFailAlloc_664_, 1, v___f_647_);
lean_ctor_set(v_reuseFailAlloc_664_, 2, v___f_654_);
lean_ctor_set(v_reuseFailAlloc_664_, 3, v___f_653_);
lean_ctor_set(v_reuseFailAlloc_664_, 4, v___f_652_);
v___x_656_ = v_reuseFailAlloc_664_;
goto v_reusejp_655_;
}
v_reusejp_655_:
{
lean_object* v___x_658_; 
if (v_isShared_639_ == 0)
{
lean_ctor_set(v___x_638_, 1, v___f_648_);
lean_ctor_set(v___x_638_, 0, v___x_656_);
v___x_658_ = v___x_638_;
goto v_reusejp_657_;
}
else
{
lean_object* v_reuseFailAlloc_663_; 
v_reuseFailAlloc_663_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_663_, 0, v___x_656_);
lean_ctor_set(v_reuseFailAlloc_663_, 1, v___f_648_);
v___x_658_ = v_reuseFailAlloc_663_;
goto v_reusejp_657_;
}
v_reusejp_657_:
{
lean_object* v___x_659_; lean_object* v___x_660_; lean_object* v___x_3040__overap_661_; lean_object* v___x_662_; 
v___x_659_ = lean_box(0);
v___x_660_ = l_instInhabitedOfMonad___redArg(v___x_658_, v___x_659_);
v___x_3040__overap_661_ = lean_panic_fn_borrowed(v___x_660_, v_msg_604_);
lean_dec(v___x_660_);
lean_inc(v___y_608_);
lean_inc_ref(v___y_607_);
lean_inc(v___y_606_);
lean_inc_ref(v___y_605_);
v___x_662_ = lean_apply_5(v___x_3040__overap_661_, v___y_605_, v___y_606_, v___y_607_, v___y_608_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_662_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_662_);
lean_dec_ref(v___x_662_);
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
LEAN_EXPORT lean_object* l_panic___at___00Lean_getConstInfoCtor___at___00Lean_Elab_ComputedFields_getComputedFieldValue_spec__2_spec__4___boxed(lean_object* v_msg_675_, lean_object* v___y_676_, lean_object* v___y_677_, lean_object* v___y_678_, lean_object* v___y_679_, lean_object* v___y_680_){
_start:
{
lean_object* v_res_681_; 
{
struct lean_results_1 _res = l_panic___at___00Lean_getConstInfoCtor___at___00Lean_Elab_ComputedFields_getComputedFieldValue_spec__2_spec__4(v_msg_675_, v___y_676_, v___y_677_, v___y_678_, v___y_679_);
v_res_681_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_681_, 0, _res.v0);
}
lean_dec(v___y_679_);
lean_dec_ref(v___y_678_);
lean_dec(v___y_677_);
lean_dec_ref(v___y_676_);
return v_res_681_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_getConstInfoCtor___at___00Lean_Elab_ComputedFields_getComputedFieldValue_spec__2(lean_object* v_constName_682_, lean_object* v___y_683_, lean_object* v___y_684_, lean_object* v___y_685_, lean_object* v___y_686_){
_start:
{
lean_object* v___x_697_; lean_object* v_env_698_; uint8_t v___x_699_; lean_object* v___x_700_; 
v___x_697_ = lean_st_ref_get(v___y_686_);
v_env_698_ = lean_ctor_get(v___x_697_, 0);
lean_inc_ref(v_env_698_);
lean_dec(v___x_697_);
v___x_699_ = 0;
v___x_700_ = l_Lean_Environment_findAsync_x3f(v_env_698_, v_constName_682_, v___x_699_);
lean_dec_ref(v_env_698_);
if (lean_obj_tag(v___x_700_) == 1)
{
lean_object* v_val_701_; uint8_t v_kind_702_; 
v_val_701_ = lean_ctor_get(v___x_700_, 0);
lean_inc(v_val_701_);
lean_dec_ref_known(v___x_700_, 1);
v_kind_702_ = lean_ctor_get_uint8(v_val_701_, sizeof(void*)*3);
if (v_kind_702_ == 6)
{
lean_object* v___x_703_; 
v___x_703_ = l_Lean_AsyncConstantInfo_toConstantInfo(v_val_701_);
if (lean_ptr_tag(v___x_703_) == 6)
{
lean_object* v_val_704_; uint8_t v_tag_705_; 
lean_dec(v_constName_682_);
v_val_704_ = lean_ctor_get(v___x_703_, 0);
lean_inc_ref(v_val_704_);
lean_dec_ref_known(v___x_703_, 1);
v_tag_705_ = 0;
struct lean_results_1 _res = {v_val_704_, v_tag_705_};
return _res;
}
else
{
lean_object* v___x_706_; lean_object* v___y_707_; uint8_t v___y_708_; 
lean_dec_ref(v___x_703_);
v___x_706_ = lean_obj_once(&l_Lean_getConstInfoCtor___at___00Lean_Elab_ComputedFields_isScalarField_spec__0___closed__7, &l_Lean_getConstInfoCtor___at___00Lean_Elab_ComputedFields_isScalarField_spec__0___closed__7_once, _init_l_Lean_getConstInfoCtor___at___00Lean_Elab_ComputedFields_isScalarField_spec__0___closed__7);
{
struct lean_results_1 _res = l_panic___at___00Lean_getConstInfoCtor___at___00Lean_Elab_ComputedFields_getComputedFieldValue_spec__2_spec__4(v___x_706_, v___y_683_, v___y_684_, v___y_685_, v___y_686_);
v___y_707_ = _res.v0;
v___y_708_ = _res.v1;
}
if (v___y_708_ == 0)
{
if (!lean_is_scalar(v___y_707_))
{
lean_object* v_val_709_; uint8_t v_tag_710_; 
lean_dec(v_constName_682_);
v_val_709_ = lean_ctor_get(v___y_707_, 0);
lean_inc(v_val_709_);
lean_dec_ref_known(v___y_707_, 1);
v_tag_710_ = 0;
struct lean_results_1 _res = {v_val_709_, v_tag_710_};
return _res;
}
else
{
goto v___jp_688_;
}
}
else
{
uint8_t v_tag_711_; 
lean_dec(v_constName_682_);
v_tag_711_ = 1;
struct lean_results_1 _res = {v___y_707_, v_tag_711_};
return _res;
}
}
}
else
{
lean_dec(v_val_701_);
goto v___jp_688_;
}
}
else
{
lean_dec(v___x_700_);
goto v___jp_688_;
}
v___jp_688_:
{
lean_object* v___x_689_; uint8_t v___x_690_; lean_object* v___x_691_; lean_object* v___x_692_; lean_object* v___x_693_; lean_object* v___x_694_; 
v___x_689_ = lean_obj_once(&l_Lean_getConstInfoCtor___at___00Lean_Elab_ComputedFields_isScalarField_spec__0___closed__1, &l_Lean_getConstInfoCtor___at___00Lean_Elab_ComputedFields_isScalarField_spec__0___closed__1_once, _init_l_Lean_getConstInfoCtor___at___00Lean_Elab_ComputedFields_isScalarField_spec__0___closed__1);
v___x_690_ = 0;
v___x_691_ = l_Lean_MessageData_ofConstName(v_constName_682_, v___x_690_);
v___x_692_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_692_, 0, v___x_689_);
lean_ctor_set(v___x_692_, 1, v___x_691_);
v___x_693_ = lean_obj_once(&l_Lean_getConstInfoCtor___at___00Lean_Elab_ComputedFields_isScalarField_spec__0___closed__3, &l_Lean_getConstInfoCtor___at___00Lean_Elab_ComputedFields_isScalarField_spec__0___closed__3_once, _init_l_Lean_getConstInfoCtor___at___00Lean_Elab_ComputedFields_isScalarField_spec__0___closed__3);
v___x_694_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_694_, 0, v___x_692_);
lean_ctor_set(v___x_694_, 1, v___x_693_);
return l_Lean_throwError___at___00Lean_Elab_ComputedFields_getComputedFieldValue_spec__1___redArg(v___x_694_, v___y_683_, v___y_684_, v___y_685_, v___y_686_);
}
}
}
LEAN_EXPORT lean_object* l_Lean_getConstInfoCtor___at___00Lean_Elab_ComputedFields_getComputedFieldValue_spec__2___boxed(lean_object* v_constName_712_, lean_object* v___y_713_, lean_object* v___y_714_, lean_object* v___y_715_, lean_object* v___y_716_, lean_object* v___y_717_){
_start:
{
lean_object* v_res_718_; 
{
struct lean_results_1 _res = l_Lean_getConstInfoCtor___at___00Lean_Elab_ComputedFields_getComputedFieldValue_spec__2(v_constName_712_, v___y_713_, v___y_714_, v___y_715_, v___y_716_);
v_res_718_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_718_, 0, _res.v0);
}
lean_dec(v___y_716_);
lean_dec_ref(v___y_715_);
lean_dec(v___y_714_);
lean_dec_ref(v___y_713_);
return v_res_718_;
}
}
static lean_object* _init_l_Lean_Elab_ComputedFields_getComputedFieldValue___closed__1(void){
_start:
{
lean_object* v___x_720_; lean_object* v___x_721_; 
v___x_720_ = ((lean_object*)(l_Lean_Elab_ComputedFields_getComputedFieldValue___closed__0));
v___x_721_ = l_Lean_stringToMessageData(v___x_720_);
return v___x_721_;
}
}
static lean_object* _init_l_Lean_Elab_ComputedFields_getComputedFieldValue___closed__3(void){
_start:
{
lean_object* v___x_723_; lean_object* v___x_724_; 
v___x_723_ = ((lean_object*)(l_Lean_Elab_ComputedFields_getComputedFieldValue___closed__2));
v___x_724_ = l_Lean_stringToMessageData(v___x_723_);
return v___x_724_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_ComputedFields_getComputedFieldValue(lean_object* v_computedField_727_, lean_object* v_ctorTerm_728_, lean_object* v_a_729_, lean_object* v_a_730_, lean_object* v_a_731_, lean_object* v_a_732_){
_start:
{
lean_object* v___x_734_; lean_object* v_ctorName_735_; lean_object* v_val_737_; lean_object* v___y_738_; lean_object* v___y_739_; lean_object* v___y_740_; lean_object* v___y_741_; lean_object* v___y_754_; uint8_t v___y_755_; 
v___x_734_ = l_Lean_Expr_getAppFn(v_ctorTerm_728_);
v_ctorName_735_ = l_Lean_Expr_constName_x21(v___x_734_);
lean_dec_ref(v___x_734_);
lean_inc(v_ctorName_735_);
{
struct lean_results_1 _res = l_Lean_getConstInfoCtor___at___00Lean_Elab_ComputedFields_getComputedFieldValue_spec__2(v_ctorName_735_, v_a_729_, v_a_730_, v_a_731_, v_a_732_);
v___y_754_ = _res.v0;
v___y_755_ = _res.v1;
}
if (v___y_755_ == 0)
{
lean_object* v_induct_756_; lean_object* v___y_757_; uint8_t v___y_758_; 
v_induct_756_ = lean_ctor_get(v___y_754_, 1);
lean_inc(v_induct_756_);
lean_dec(v___y_754_);
{
struct lean_results_1 _res = l_Lean_getConstInfoInduct___at___00Lean_Elab_ComputedFields_getComputedFieldValue_spec__3(v_induct_756_, v_a_729_, v_a_730_, v_a_731_, v_a_732_);
v___y_757_ = _res.v0;
v___y_758_ = _res.v1;
}
if (v___y_758_ == 0)
{
lean_object* v_numParams_759_; lean_object* v_numIndices_760_; lean_object* v___x_761_; lean_object* v___x_762_; lean_object* v___x_763_; lean_object* v___x_764_; lean_object* v___x_765_; lean_object* v___x_766_; lean_object* v___x_767_; lean_object* v___x_768_; lean_object* v___y_769_; uint8_t v___y_770_; 
v_numParams_759_ = lean_ctor_get(v___y_757_, 1);
lean_inc(v_numParams_759_);
v_numIndices_760_ = lean_ctor_get(v___y_757_, 2);
lean_inc(v_numIndices_760_);
lean_dec(v___y_757_);
v___x_761_ = lean_nat_add(v_numParams_759_, v_numIndices_760_);
lean_dec(v_numIndices_760_);
lean_dec(v_numParams_759_);
v___x_762_ = lean_box(0);
v___x_763_ = lean_mk_array(v___x_761_, v___x_762_);
lean_inc_ref(v_ctorTerm_728_);
v___x_764_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_764_, 0, v_ctorTerm_728_);
v___x_765_ = lean_unsigned_to_nat(1u);
v___x_766_ = lean_mk_empty_array_with_capacity(v___x_765_);
v___x_767_ = lean_array_push(v___x_766_, v___x_764_);
v___x_768_ = l_Array_append___redArg(v___x_763_, v___x_767_);
lean_dec_ref(v___x_767_);
lean_inc(v_computedField_727_);
{
struct lean_results_1 _res = l_Lean_Meta_mkAppOptM(v_computedField_727_, v___x_768_, v_a_729_, v_a_730_, v_a_731_, v_a_732_);
v___y_769_ = _res.v0;
v___y_770_ = _res.v1;
}
if (v___y_770_ == 0)
{
lean_object* v___x_771_; lean_object* v_env_772_; lean_object* v___x_773_; lean_object* v_toEnvExtension_774_; lean_object* v_asyncMode_775_; uint8_t v___x_776_; lean_object* v___x_777_; 
v___x_771_ = lean_st_ref_get(v_a_732_);
v_env_772_ = lean_ctor_get(v___x_771_, 0);
lean_inc_ref(v_env_772_);
lean_dec(v___x_771_);
v___x_773_ = l_Lean_Elab_WF_eqnInfoExt;
v_toEnvExtension_774_ = lean_ctor_get(v___x_773_, 0);
v_asyncMode_775_ = lean_ctor_get(v_toEnvExtension_774_, 2);
v___x_776_ = 0;
lean_inc(v_computedField_727_);
v___x_777_ = l_Lean_MapDeclarationExtension_find_x3f___redArg(v___x_773_, v_env_772_, v_computedField_727_, v_asyncMode_775_, v___x_776_);
lean_dec_ref(v_env_772_);
if (lean_obj_tag(v___x_777_) == 1)
{
lean_object* v_val_778_; lean_object* v_levelParams_779_; lean_object* v_value_780_; lean_object* v___x_781_; lean_object* v___x_782_; lean_object* v___x_783_; lean_object* v___y_785_; uint8_t v___x_787_; 
v_val_778_ = lean_ctor_get(v___x_777_, 0);
lean_inc(v_val_778_);
lean_dec_ref_known(v___x_777_, 1);
v_levelParams_779_ = lean_ctor_get(v_val_778_, 1);
lean_inc(v_levelParams_779_);
v_value_780_ = lean_ctor_get(v_val_778_, 3);
lean_inc_ref(v_value_780_);
lean_dec(v_val_778_);
v___x_781_ = l_Lean_Expr_getAppFn(v___y_769_);
v___x_782_ = l_Lean_Expr_constLevels_x21(v___x_781_);
lean_dec_ref(v___x_781_);
v___x_783_ = l_Lean_Expr_instantiateLevelParams(v_value_780_, v_levelParams_779_, v___x_782_);
lean_dec(v___x_782_);
lean_dec(v_levelParams_779_);
lean_dec_ref(v_value_780_);
v___x_787_ = l_Lean_Expr_isApp(v___y_769_);
if (v___x_787_ == 0)
{
lean_object* v___x_788_; 
lean_dec(v___y_769_);
v___x_788_ = ((lean_object*)(l_Lean_Elab_ComputedFields_getComputedFieldValue___closed__4));
v___y_785_ = v___x_788_;
goto v___jp_784_;
}
else
{
lean_object* v___x_789_; lean_object* v___x_790_; 
v___x_789_ = l_Lean_Expr_getAppNumArgs(v___y_769_);
v___x_790_ = l___private_Lean_Expr_0__Lean_Expr_getAppArgsAux(v___x_789_, v___y_769_);
lean_dec(v___y_769_);
lean_dec(v___x_789_);
v___y_785_ = v___x_790_;
goto v___jp_784_;
}
v___jp_784_:
{
lean_object* v___x_786_; 
v___x_786_ = l_Lean_mkAppN(v___x_783_, v___y_785_);
lean_dec_ref(v___y_785_);
v_val_737_ = v___x_786_;
v___y_738_ = v_a_729_;
v___y_739_ = v_a_730_;
v___y_740_ = v_a_731_;
v___y_741_ = v_a_732_;
goto v___jp_736_;
}
}
else
{
lean_object* v___y_791_; uint8_t v___y_792_; 
lean_dec(v___x_777_);
{
struct lean_results_1 _res = l_Lean_Meta_unfoldDefinition(v___y_769_, v_a_729_, v_a_730_, v_a_731_, v_a_732_);
v___y_791_ = _res.v0;
v___y_792_ = _res.v1;
}
if (v___y_792_ == 0)
{
v_val_737_ = v___y_791_;
v___y_738_ = v_a_729_;
v___y_739_ = v_a_730_;
v___y_740_ = v_a_731_;
v___y_741_ = v_a_732_;
goto v___jp_736_;
}
else
{
lean_dec(v_ctorName_735_);
lean_dec_ref(v_ctorTerm_728_);
lean_dec(v_computedField_727_);
struct lean_results_1 _res = {v___y_791_, v___y_792_};
return _res;
}
}
}
else
{
lean_dec(v_ctorName_735_);
lean_dec_ref(v_ctorTerm_728_);
lean_dec(v_computedField_727_);
struct lean_results_1 _res = {v___y_769_, v___y_770_};
return _res;
}
}
else
{
uint8_t v_tag_793_; 
lean_dec(v_ctorName_735_);
lean_dec_ref(v_ctorTerm_728_);
lean_dec(v_computedField_727_);
v_tag_793_ = 1;
struct lean_results_1 _res = {v___y_757_, v_tag_793_};
return _res;
}
}
else
{
uint8_t v_tag_794_; 
lean_dec(v_ctorName_735_);
lean_dec_ref(v_ctorTerm_728_);
lean_dec(v_computedField_727_);
v_tag_794_ = 1;
struct lean_results_1 _res = {v___y_754_, v_tag_794_};
return _res;
}
v___jp_736_:
{
lean_object* v___y_742_; uint8_t v___y_743_; 
lean_inc_ref(v_ctorTerm_728_);
{
struct lean_results_1 _res = l_Lean_Meta_whnfHeadPred___at___00Lean_Elab_ComputedFields_getComputedFieldValue_spec__0(v_ctorTerm_728_, v_val_737_, v___y_738_, v___y_739_, v___y_740_, v___y_741_);
v___y_742_ = _res.v0;
v___y_743_ = _res.v1;
}
if (v___y_743_ == 0)
{
uint8_t v___x_744_; 
v___x_744_ = l_Lean_Expr_occurs(v_ctorTerm_728_, v___y_742_);
if (v___x_744_ == 0)
{
lean_dec(v_ctorName_735_);
lean_dec(v_computedField_727_);
struct lean_results_1 _res = {v___y_742_, v___y_743_};
return _res;
}
else
{
lean_object* v___x_745_; lean_object* v___x_746_; lean_object* v___x_747_; lean_object* v___x_748_; lean_object* v___x_749_; lean_object* v___x_750_; lean_object* v___x_751_; 
lean_dec(v___y_742_);
v___x_745_ = lean_obj_once(&l_Lean_Elab_ComputedFields_getComputedFieldValue___closed__1, &l_Lean_Elab_ComputedFields_getComputedFieldValue___closed__1_once, _init_l_Lean_Elab_ComputedFields_getComputedFieldValue___closed__1);
v___x_746_ = l_Lean_MessageData_ofName(v_computedField_727_);
v___x_747_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_747_, 0, v___x_745_);
lean_ctor_set(v___x_747_, 1, v___x_746_);
v___x_748_ = lean_obj_once(&l_Lean_Elab_ComputedFields_getComputedFieldValue___closed__3, &l_Lean_Elab_ComputedFields_getComputedFieldValue___closed__3_once, _init_l_Lean_Elab_ComputedFields_getComputedFieldValue___closed__3);
v___x_749_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_749_, 0, v___x_747_);
lean_ctor_set(v___x_749_, 1, v___x_748_);
v___x_750_ = l_Lean_MessageData_ofName(v_ctorName_735_);
v___x_751_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_751_, 0, v___x_749_);
lean_ctor_set(v___x_751_, 1, v___x_750_);
return l_Lean_throwError___at___00Lean_Elab_ComputedFields_getComputedFieldValue_spec__1___redArg(v___x_751_, v___y_738_, v___y_739_, v___y_740_, v___y_741_);
}
}
else
{
lean_dec(v_ctorName_735_);
lean_dec_ref(v_ctorTerm_728_);
lean_dec(v_computedField_727_);
struct lean_results_1 _res = {v___y_742_, v___y_743_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_ComputedFields_getComputedFieldValue___boxed(lean_object* v_computedField_795_, lean_object* v_ctorTerm_796_, lean_object* v_a_797_, lean_object* v_a_798_, lean_object* v_a_799_, lean_object* v_a_800_, lean_object* v_a_801_){
_start:
{
lean_object* v_res_802_; 
{
struct lean_results_1 _res = l_Lean_Elab_ComputedFields_getComputedFieldValue(v_computedField_795_, v_ctorTerm_796_, v_a_797_, v_a_798_, v_a_799_, v_a_800_);
v_res_802_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_802_, 0, _res.v0);
}
lean_dec(v_a_800_);
lean_dec_ref(v_a_799_);
lean_dec(v_a_798_);
lean_dec_ref(v_a_797_);
return v_res_802_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_Elab_ComputedFields_getComputedFieldValue_spec__1(lean_object* v_00_u03b1_803_, lean_object* v_msg_804_, lean_object* v___y_805_, lean_object* v___y_806_, lean_object* v___y_807_, lean_object* v___y_808_){
_start:
{
return l_Lean_throwError___at___00Lean_Elab_ComputedFields_getComputedFieldValue_spec__1___redArg(v_msg_804_, v___y_805_, v___y_806_, v___y_807_, v___y_808_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Elab_ComputedFields_getComputedFieldValue_spec__1___boxed(lean_object* v_00_u03b1_812_, lean_object* v_msg_813_, lean_object* v___y_814_, lean_object* v___y_815_, lean_object* v___y_816_, lean_object* v___y_817_, lean_object* v___y_818_){
_start:
{
lean_object* v_res_819_; 
{
struct lean_results_1 _res = l_Lean_throwError___at___00Lean_Elab_ComputedFields_getComputedFieldValue_spec__1(v_00_u03b1_812_, v_msg_813_, v___y_814_, v___y_815_, v___y_816_, v___y_817_);
v_res_819_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_819_, 0, _res.v0);
}
lean_dec(v___y_817_);
lean_dec_ref(v___y_816_);
lean_dec(v___y_815_);
lean_dec_ref(v___y_814_);
return v_res_819_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_getExprMVarAssignment_x3f___at___00Lean_Meta_whnfEasyCases___at___00Lean_Meta_whnfHeadPred___at___00Lean_Elab_ComputedFields_getComputedFieldValue_spec__0_spec__0_spec__4(lean_object* v_mvarId_820_, lean_object* v___y_821_, lean_object* v___y_822_, lean_object* v___y_823_, lean_object* v___y_824_){
_start:
{
return l_Lean_getExprMVarAssignment_x3f___at___00Lean_Meta_whnfEasyCases___at___00Lean_Meta_whnfHeadPred___at___00Lean_Elab_ComputedFields_getComputedFieldValue_spec__0_spec__0_spec__4___redArg(v_mvarId_820_, v___y_822_);
}
}
LEAN_EXPORT lean_object* l_Lean_getExprMVarAssignment_x3f___at___00Lean_Meta_whnfEasyCases___at___00Lean_Meta_whnfHeadPred___at___00Lean_Elab_ComputedFields_getComputedFieldValue_spec__0_spec__0_spec__4___boxed(lean_object* v_mvarId_828_, lean_object* v___y_829_, lean_object* v___y_830_, lean_object* v___y_831_, lean_object* v___y_832_, lean_object* v___y_833_){
_start:
{
lean_object* v_res_834_; 
{
struct lean_results_1 _res = l_Lean_getExprMVarAssignment_x3f___at___00Lean_Meta_whnfEasyCases___at___00Lean_Meta_whnfHeadPred___at___00Lean_Elab_ComputedFields_getComputedFieldValue_spec__0_spec__0_spec__4(v_mvarId_828_, v___y_829_, v___y_830_, v___y_831_, v___y_832_);
v_res_834_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_834_, 0, _res.v0);
}
lean_dec(v___y_832_);
lean_dec_ref(v___y_831_);
lean_dec(v___y_830_);
lean_dec_ref(v___y_829_);
lean_dec(v_mvarId_828_);
return v_res_834_;
}
}
LEAN_EXPORT uint8_t l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_Meta_whnfEasyCases___at___00Lean_Meta_whnfHeadPred___at___00Lean_Elab_ComputedFields_getComputedFieldValue_spec__0_spec__0_spec__3(lean_object* v_00_u03b2_835_, lean_object* v_k_836_, lean_object* v_t_837_){
_start:
{
uint8_t v___x_838_; 
v___x_838_ = l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_Meta_whnfEasyCases___at___00Lean_Meta_whnfHeadPred___at___00Lean_Elab_ComputedFields_getComputedFieldValue_spec__0_spec__0_spec__3___redArg(v_k_836_, v_t_837_);
return v___x_838_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_Meta_whnfEasyCases___at___00Lean_Meta_whnfHeadPred___at___00Lean_Elab_ComputedFields_getComputedFieldValue_spec__0_spec__0_spec__3___boxed(lean_object* v_00_u03b2_839_, lean_object* v_k_840_, lean_object* v_t_841_){
_start:
{
uint8_t v_res_842_; lean_object* v_r_843_; 
v_res_842_ = l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_Meta_whnfEasyCases___at___00Lean_Meta_whnfHeadPred___at___00Lean_Elab_ComputedFields_getComputedFieldValue_spec__0_spec__0_spec__3(v_00_u03b2_839_, v_k_840_, v_t_841_);
lean_dec(v_t_841_);
lean_dec(v_k_840_);
v_r_843_ = lean_box(v_res_842_);
return v_r_843_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_Elab_ComputedFields_validateComputedFields_spec__1___redArg(lean_object* v_msg_844_, lean_object* v___y_845_, lean_object* v___y_846_, lean_object* v___y_847_, lean_object* v___y_848_){
_start:
{
lean_object* v_ref_850_; lean_object* v___y_851_; uint8_t v___y_852_; lean_object* v___x_853_; uint8_t v_tag_854_; 
v_ref_850_ = lean_ctor_get(v___y_847_, 2);
{
struct lean_results_1 _res = l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_Elab_ComputedFields_getComputedFieldValue_spec__1_spec__2(v_msg_844_, v___y_845_, v___y_846_, v___y_847_, v___y_848_);
v___y_851_ = _res.v0;
v___y_852_ = _res.v1;
}
lean_inc(v_ref_850_);
v___x_853_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_853_, 0, v_ref_850_);
lean_ctor_set(v___x_853_, 1, v___y_851_);
v_tag_854_ = 1;
struct lean_results_1 _res = {v___x_853_, v_tag_854_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Elab_ComputedFields_validateComputedFields_spec__1___redArg___boxed(lean_object* v_msg_855_, lean_object* v___y_856_, lean_object* v___y_857_, lean_object* v___y_858_, lean_object* v___y_859_, lean_object* v___y_860_){
_start:
{
lean_object* v_res_861_; 
{
struct lean_results_1 _res = l_Lean_throwError___at___00Lean_Elab_ComputedFields_validateComputedFields_spec__1___redArg(v_msg_855_, v___y_856_, v___y_857_, v___y_858_, v___y_859_);
v_res_861_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_861_, 0, _res.v0);
}
lean_dec(v___y_859_);
lean_dec_ref(v___y_858_);
lean_dec(v___y_857_);
lean_dec_ref(v___y_856_);
return v_res_861_;
}
}
static lean_object* _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_ComputedFields_validateComputedFields_spec__2___closed__1(void){
_start:
{
lean_object* v___x_863_; lean_object* v___x_864_; 
v___x_863_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_ComputedFields_validateComputedFields_spec__2___closed__0));
v___x_864_ = l_Lean_stringToMessageData(v___x_863_);
return v___x_864_;
}
}
static lean_object* _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_ComputedFields_validateComputedFields_spec__2___closed__3(void){
_start:
{
lean_object* v___x_866_; lean_object* v___x_867_; 
v___x_866_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_ComputedFields_validateComputedFields_spec__2___closed__2));
v___x_867_ = l_Lean_stringToMessageData(v___x_866_);
return v___x_867_;
}
}
static lean_object* _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_ComputedFields_validateComputedFields_spec__2___closed__5(void){
_start:
{
lean_object* v___x_869_; lean_object* v___x_870_; 
v___x_869_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_ComputedFields_validateComputedFields_spec__2___closed__4));
v___x_870_ = l_Lean_stringToMessageData(v___x_869_);
return v___x_870_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_ComputedFields_validateComputedFields_spec__2(lean_object* v_as_871_, size_t v_sz_872_, size_t v_i_873_, lean_object* v_b_874_, lean_object* v___y_875_, lean_object* v___y_876_, lean_object* v___y_877_, lean_object* v___y_878_, lean_object* v___y_879_){
_start:
{
lean_object* v_a_882_; uint8_t v___x_887_; 
v___x_887_ = lean_usize_dec_lt(v_i_873_, v_sz_872_);
if (v___x_887_ == 0)
{
uint8_t v_tag_888_; 
v_tag_888_ = 0;
struct lean_results_1 _res = {v_b_874_, v_tag_888_};
return _res;
}
else
{
lean_object* v___x_889_; lean_object* v_a_890_; lean_object* v___y_892_; lean_object* v___y_893_; lean_object* v___y_894_; lean_object* v___y_895_; lean_object* v___y_896_; lean_object* v___x_908_; lean_object* v_env_909_; uint8_t v___x_910_; 
v___x_889_ = lean_box(0);
v_a_890_ = lean_array_uget_borrowed(v_as_871_, v_i_873_);
v___x_908_ = lean_st_ref_get(v___y_879_);
v_env_909_ = lean_ctor_get(v___x_908_, 0);
lean_inc_ref(v_env_909_);
lean_dec(v___x_908_);
lean_inc(v_a_890_);
v___x_910_ = l_Lean_Compiler_hasMacroInlineAttribute(v_env_909_, v_a_890_);
lean_dec_ref(v_env_909_);
if (v___x_910_ == 0)
{
v___y_892_ = v___y_875_;
v___y_893_ = v___y_876_;
v___y_894_ = v___y_877_;
v___y_895_ = v___y_878_;
v___y_896_ = v___y_879_;
goto v___jp_891_;
}
else
{
lean_object* v___x_911_; uint8_t v___x_912_; lean_object* v___x_913_; lean_object* v___x_914_; lean_object* v___x_915_; lean_object* v___x_916_; lean_object* v___y_917_; uint8_t v___y_918_; 
v___x_911_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_ComputedFields_validateComputedFields_spec__2___closed__1, &l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_ComputedFields_validateComputedFields_spec__2___closed__1_once, _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_ComputedFields_validateComputedFields_spec__2___closed__1);
v___x_912_ = 0;
lean_inc(v_a_890_);
v___x_913_ = l_Lean_MessageData_ofConstName(v_a_890_, v___x_912_);
v___x_914_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_914_, 0, v___x_911_);
lean_ctor_set(v___x_914_, 1, v___x_913_);
v___x_915_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_ComputedFields_validateComputedFields_spec__2___closed__5, &l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_ComputedFields_validateComputedFields_spec__2___closed__5_once, _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_ComputedFields_validateComputedFields_spec__2___closed__5);
v___x_916_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_916_, 0, v___x_914_);
lean_ctor_set(v___x_916_, 1, v___x_915_);
{
struct lean_results_1 _res = l_Lean_throwError___at___00Lean_Elab_ComputedFields_validateComputedFields_spec__1___redArg(v___x_916_, v___y_876_, v___y_877_, v___y_878_, v___y_879_);
v___y_917_ = _res.v0;
v___y_918_ = _res.v1;
}
if (v___y_918_ == 0)
{
lean_dec(v___y_917_);
v___y_892_ = v___y_875_;
v___y_893_ = v___y_876_;
v___y_894_ = v___y_877_;
v___y_895_ = v___y_878_;
v___y_896_ = v___y_879_;
goto v___jp_891_;
}
else
{
struct lean_results_1 _res = {v___y_917_, v___y_918_};
return _res;
}
}
v___jp_891_:
{
lean_object* v___x_897_; lean_object* v_env_898_; uint8_t v___x_899_; 
v___x_897_ = lean_st_ref_get(v___y_896_);
v_env_898_ = lean_ctor_get(v___x_897_, 0);
lean_inc_ref(v_env_898_);
lean_dec(v___x_897_);
lean_inc(v_a_890_);
v___x_899_ = l_Lean_Compiler_hasSpecializeAttribute(v_env_898_, v_a_890_);
lean_dec_ref(v_env_898_);
if (v___x_899_ == 0)
{
v_a_882_ = v___x_889_;
goto v___jp_881_;
}
else
{
lean_object* v___x_900_; uint8_t v___x_901_; lean_object* v___x_902_; lean_object* v___x_903_; lean_object* v___x_904_; lean_object* v___x_905_; lean_object* v___y_906_; uint8_t v___y_907_; 
v___x_900_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_ComputedFields_validateComputedFields_spec__2___closed__1, &l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_ComputedFields_validateComputedFields_spec__2___closed__1_once, _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_ComputedFields_validateComputedFields_spec__2___closed__1);
v___x_901_ = 0;
lean_inc(v_a_890_);
v___x_902_ = l_Lean_MessageData_ofConstName(v_a_890_, v___x_901_);
v___x_903_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_903_, 0, v___x_900_);
lean_ctor_set(v___x_903_, 1, v___x_902_);
v___x_904_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_ComputedFields_validateComputedFields_spec__2___closed__3, &l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_ComputedFields_validateComputedFields_spec__2___closed__3_once, _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_ComputedFields_validateComputedFields_spec__2___closed__3);
v___x_905_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_905_, 0, v___x_903_);
lean_ctor_set(v___x_905_, 1, v___x_904_);
{
struct lean_results_1 _res = l_Lean_throwError___at___00Lean_Elab_ComputedFields_validateComputedFields_spec__1___redArg(v___x_905_, v___y_893_, v___y_894_, v___y_895_, v___y_896_);
v___y_906_ = _res.v0;
v___y_907_ = _res.v1;
}
if (v___y_907_ == 0)
{
lean_dec(v___y_906_);
v_a_882_ = v___x_889_;
goto v___jp_881_;
}
else
{
struct lean_results_1 _res = {v___y_906_, v___y_907_};
return _res;
}
}
}
}
v___jp_881_:
{
size_t v___x_883_; size_t v___x_884_; 
v___x_883_ = ((size_t)1ULL);
v___x_884_ = lean_usize_add(v_i_873_, v___x_883_);
v_i_873_ = v___x_884_;
v_b_874_ = v_a_882_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_ComputedFields_validateComputedFields_spec__2___boxed(lean_object* v_as_919_, lean_object* v_sz_920_, lean_object* v_i_921_, lean_object* v_b_922_, lean_object* v___y_923_, lean_object* v___y_924_, lean_object* v___y_925_, lean_object* v___y_926_, lean_object* v___y_927_, lean_object* v___y_928_){
_start:
{
size_t v_sz_boxed_929_; size_t v_i_boxed_930_; lean_object* v_res_931_; 
v_sz_boxed_929_ = lean_unbox_usize(v_sz_920_);
lean_dec(v_sz_920_);
v_i_boxed_930_ = lean_unbox_usize(v_i_921_);
lean_dec(v_i_921_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_ComputedFields_validateComputedFields_spec__2(v_as_919_, v_sz_boxed_929_, v_i_boxed_930_, v_b_922_, v___y_923_, v___y_924_, v___y_925_, v___y_926_, v___y_927_);
v_res_931_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_931_, 0, _res.v0);
}
lean_dec(v___y_927_);
lean_dec_ref(v___y_926_);
lean_dec(v___y_925_);
lean_dec_ref(v___y_924_);
lean_dec_ref(v___y_923_);
lean_dec_ref(v_as_919_);
return v_res_931_;
}
}
LEAN_EXPORT uint8_t l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_Elab_ComputedFields_validateComputedFields_spec__0(lean_object* v_a_932_, lean_object* v_as_933_, size_t v_i_934_, size_t v_stop_935_){
_start:
{
uint8_t v___x_936_; 
v___x_936_ = lean_usize_dec_eq(v_i_934_, v_stop_935_);
if (v___x_936_ == 0)
{
lean_object* v___x_937_; lean_object* v___x_938_; uint8_t v___x_939_; 
v___x_937_ = lean_array_uget_borrowed(v_as_933_, v_i_934_);
v___x_938_ = l_Lean_Expr_fvarId_x21(v___x_937_);
v___x_939_ = l_Lean_Expr_containsFVar(v_a_932_, v___x_938_);
if (v___x_939_ == 0)
{
size_t v___x_940_; size_t v___x_941_; 
v___x_940_ = ((size_t)1ULL);
v___x_941_ = lean_usize_add(v_i_934_, v___x_940_);
v_i_934_ = v___x_941_;
goto _start;
}
else
{
return v___x_939_;
}
}
else
{
uint8_t v___x_943_; 
v___x_943_ = 0;
return v___x_943_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_Elab_ComputedFields_validateComputedFields_spec__0___boxed(lean_object* v_a_944_, lean_object* v_as_945_, lean_object* v_i_946_, lean_object* v_stop_947_){
_start:
{
size_t v_i_boxed_948_; size_t v_stop_boxed_949_; uint8_t v_res_950_; lean_object* v_r_951_; 
v_i_boxed_948_ = lean_unbox_usize(v_i_946_);
lean_dec(v_i_946_);
v_stop_boxed_949_ = lean_unbox_usize(v_stop_947_);
lean_dec(v_stop_947_);
v_res_950_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_Elab_ComputedFields_validateComputedFields_spec__0(v_a_944_, v_as_945_, v_i_boxed_948_, v_stop_boxed_949_);
lean_dec_ref(v_as_945_);
lean_dec_ref(v_a_944_);
v_r_951_ = lean_box(v_res_950_);
return v_r_951_;
}
}
static lean_object* _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_ComputedFields_validateComputedFields_spec__3___closed__1(void){
_start:
{
lean_object* v___x_953_; lean_object* v___x_954_; 
v___x_953_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_ComputedFields_validateComputedFields_spec__3___closed__0));
v___x_954_ = l_Lean_stringToMessageData(v___x_953_);
return v___x_954_;
}
}
static lean_object* _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_ComputedFields_validateComputedFields_spec__3___closed__3(void){
_start:
{
lean_object* v___x_956_; lean_object* v___x_957_; 
v___x_956_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_ComputedFields_validateComputedFields_spec__3___closed__2));
v___x_957_ = l_Lean_stringToMessageData(v___x_956_);
return v___x_957_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_ComputedFields_validateComputedFields_spec__3(lean_object* v_indices_958_, lean_object* v_val_959_, lean_object* v_as_960_, size_t v_sz_961_, size_t v_i_962_, lean_object* v_b_963_, lean_object* v___y_964_, lean_object* v___y_965_, lean_object* v___y_966_, lean_object* v___y_967_, lean_object* v___y_968_){
_start:
{
lean_object* v_a_971_; uint8_t v___x_976_; 
v___x_976_ = lean_usize_dec_lt(v_i_962_, v_sz_961_);
if (v___x_976_ == 0)
{
uint8_t v_tag_977_; 
v_tag_977_ = 0;
struct lean_results_1 _res = {v_b_963_, v_tag_977_};
return _res;
}
else
{
lean_object* v___x_978_; lean_object* v_a_979_; lean_object* v___x_980_; 
v___x_978_ = lean_box(0);
v_a_979_ = lean_array_uget_borrowed(v_as_960_, v_i_962_);
lean_inc(v_a_979_);
v___x_980_ = lean_infer_type(v_a_979_, v___y_965_, v___y_966_, v___y_967_, v___y_968_);
if (lean_ptr_tag(v___x_980_) == 0)
{
lean_object* v_a_981_; lean_object* v___y_983_; lean_object* v___y_984_; lean_object* v___y_985_; lean_object* v___y_986_; lean_object* v___y_987_; lean_object* v___x_1003_; uint8_t v___x_1004_; 
v_a_981_ = lean_ctor_get(v___x_980_, 0);
lean_inc(v_a_981_);
lean_dec_ref_known(v___x_980_, 1);
v___x_1003_ = l_Lean_Expr_fvarId_x21(v_val_959_);
v___x_1004_ = l_Lean_Expr_containsFVar(v_a_981_, v___x_1003_);
if (v___x_1004_ == 0)
{
v___y_983_ = v___y_964_;
v___y_984_ = v___y_965_;
v___y_985_ = v___y_966_;
v___y_986_ = v___y_967_;
v___y_987_ = v___y_968_;
goto v___jp_982_;
}
else
{
lean_object* v___x_1005_; lean_object* v___x_1006_; lean_object* v___x_1007_; lean_object* v___x_1008_; lean_object* v___x_1009_; lean_object* v___x_1010_; lean_object* v___x_1011_; lean_object* v___y_1012_; uint8_t v___y_1013_; 
v___x_1005_ = lean_obj_once(&l_Lean_Elab_ComputedFields_getComputedFieldValue___closed__1, &l_Lean_Elab_ComputedFields_getComputedFieldValue___closed__1_once, _init_l_Lean_Elab_ComputedFields_getComputedFieldValue___closed__1);
lean_inc(v_a_979_);
v___x_1006_ = l_Lean_MessageData_ofExpr(v_a_979_);
v___x_1007_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1007_, 0, v___x_1005_);
lean_ctor_set(v___x_1007_, 1, v___x_1006_);
v___x_1008_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_ComputedFields_validateComputedFields_spec__3___closed__3, &l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_ComputedFields_validateComputedFields_spec__3___closed__3_once, _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_ComputedFields_validateComputedFields_spec__3___closed__3);
v___x_1009_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1009_, 0, v___x_1007_);
lean_ctor_set(v___x_1009_, 1, v___x_1008_);
lean_inc(v_a_981_);
v___x_1010_ = l_Lean_indentExpr(v_a_981_);
v___x_1011_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1011_, 0, v___x_1009_);
lean_ctor_set(v___x_1011_, 1, v___x_1010_);
{
struct lean_results_1 _res = l_Lean_throwError___at___00Lean_Elab_ComputedFields_validateComputedFields_spec__1___redArg(v___x_1011_, v___y_965_, v___y_966_, v___y_967_, v___y_968_);
v___y_1012_ = _res.v0;
v___y_1013_ = _res.v1;
}
if (v___y_1013_ == 0)
{
lean_dec(v___y_1012_);
v___y_983_ = v___y_964_;
v___y_984_ = v___y_965_;
v___y_985_ = v___y_966_;
v___y_986_ = v___y_967_;
v___y_987_ = v___y_968_;
goto v___jp_982_;
}
else
{
lean_dec(v_a_981_);
struct lean_results_1 _res = {v___y_1012_, v___y_1013_};
return _res;
}
}
v___jp_982_:
{
lean_object* v___x_988_; lean_object* v___x_989_; uint8_t v___x_990_; 
v___x_988_ = lean_unsigned_to_nat(0u);
v___x_989_ = lean_array_get_size(v_indices_958_);
v___x_990_ = lean_nat_dec_lt(v___x_988_, v___x_989_);
if (v___x_990_ == 0)
{
lean_dec(v_a_981_);
v_a_971_ = v___x_978_;
goto v___jp_970_;
}
else
{
if (v___x_990_ == 0)
{
lean_dec(v_a_981_);
v_a_971_ = v___x_978_;
goto v___jp_970_;
}
else
{
size_t v___x_991_; size_t v___x_992_; uint8_t v___x_993_; 
v___x_991_ = ((size_t)0ULL);
v___x_992_ = lean_usize_of_nat(v___x_989_);
v___x_993_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_Elab_ComputedFields_validateComputedFields_spec__0(v_a_981_, v_indices_958_, v___x_991_, v___x_992_);
if (v___x_993_ == 0)
{
lean_dec(v_a_981_);
v_a_971_ = v___x_978_;
goto v___jp_970_;
}
else
{
lean_object* v___x_994_; lean_object* v___x_995_; lean_object* v___x_996_; lean_object* v___x_997_; lean_object* v___x_998_; lean_object* v___x_999_; lean_object* v___x_1000_; lean_object* v___y_1001_; uint8_t v___y_1002_; 
v___x_994_ = lean_obj_once(&l_Lean_Elab_ComputedFields_getComputedFieldValue___closed__1, &l_Lean_Elab_ComputedFields_getComputedFieldValue___closed__1_once, _init_l_Lean_Elab_ComputedFields_getComputedFieldValue___closed__1);
lean_inc(v_a_979_);
v___x_995_ = l_Lean_MessageData_ofExpr(v_a_979_);
v___x_996_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_996_, 0, v___x_994_);
lean_ctor_set(v___x_996_, 1, v___x_995_);
v___x_997_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_ComputedFields_validateComputedFields_spec__3___closed__1, &l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_ComputedFields_validateComputedFields_spec__3___closed__1_once, _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_ComputedFields_validateComputedFields_spec__3___closed__1);
v___x_998_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_998_, 0, v___x_996_);
lean_ctor_set(v___x_998_, 1, v___x_997_);
v___x_999_ = l_Lean_indentExpr(v_a_981_);
v___x_1000_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1000_, 0, v___x_998_);
lean_ctor_set(v___x_1000_, 1, v___x_999_);
{
struct lean_results_1 _res = l_Lean_throwError___at___00Lean_Elab_ComputedFields_validateComputedFields_spec__1___redArg(v___x_1000_, v___y_984_, v___y_985_, v___y_986_, v___y_987_);
v___y_1001_ = _res.v0;
v___y_1002_ = _res.v1;
}
if (v___y_1002_ == 0)
{
lean_dec(v___y_1001_);
v_a_971_ = v___x_978_;
goto v___jp_970_;
}
else
{
struct lean_results_1 _res = {v___y_1001_, v___y_1002_};
return _res;
}
}
}
}
}
}
else
{
lean_object* v_a_1014_; uint8_t v_tag_1015_; 
v_a_1014_ = lean_ctor_get(v___x_980_, 0);
lean_inc(v_a_1014_);
lean_dec_ref_known(v___x_980_, 1);
v_tag_1015_ = 1;
struct lean_results_1 _res = {v_a_1014_, v_tag_1015_};
return _res;
}
}
v___jp_970_:
{
size_t v___x_972_; size_t v___x_973_; 
v___x_972_ = ((size_t)1ULL);
v___x_973_ = lean_usize_add(v_i_962_, v___x_972_);
v_i_962_ = v___x_973_;
v_b_963_ = v_a_971_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_ComputedFields_validateComputedFields_spec__3___boxed(lean_object* v_indices_1016_, lean_object* v_val_1017_, lean_object* v_as_1018_, lean_object* v_sz_1019_, lean_object* v_i_1020_, lean_object* v_b_1021_, lean_object* v___y_1022_, lean_object* v___y_1023_, lean_object* v___y_1024_, lean_object* v___y_1025_, lean_object* v___y_1026_, lean_object* v___y_1027_){
_start:
{
size_t v_sz_boxed_1028_; size_t v_i_boxed_1029_; lean_object* v_res_1030_; 
v_sz_boxed_1028_ = lean_unbox_usize(v_sz_1019_);
lean_dec(v_sz_1019_);
v_i_boxed_1029_ = lean_unbox_usize(v_i_1020_);
lean_dec(v_i_1020_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_ComputedFields_validateComputedFields_spec__3(v_indices_1016_, v_val_1017_, v_as_1018_, v_sz_boxed_1028_, v_i_boxed_1029_, v_b_1021_, v___y_1022_, v___y_1023_, v___y_1024_, v___y_1025_, v___y_1026_);
v_res_1030_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1030_, 0, _res.v0);
}
lean_dec(v___y_1026_);
lean_dec_ref(v___y_1025_);
lean_dec(v___y_1024_);
lean_dec_ref(v___y_1023_);
lean_dec_ref(v___y_1022_);
lean_dec_ref(v_as_1018_);
lean_dec_ref(v_val_1017_);
lean_dec_ref(v_indices_1016_);
return v_res_1030_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_ComputedFields_validateComputedFields(lean_object* v_a_1031_, lean_object* v_a_1032_, lean_object* v_a_1033_, lean_object* v_a_1034_, lean_object* v_a_1035_){
_start:
{
lean_object* v_compFields_1037_; lean_object* v_compFieldVars_1038_; lean_object* v_indices_1039_; lean_object* v_val_1040_; lean_object* v___x_1041_; size_t v_sz_1042_; size_t v___x_1043_; lean_object* v___y_1044_; uint8_t v___y_1045_; 
v_compFields_1037_ = lean_ctor_get(v_a_1031_, 3);
v_compFieldVars_1038_ = lean_ctor_get(v_a_1031_, 4);
v_indices_1039_ = lean_ctor_get(v_a_1031_, 5);
v_val_1040_ = lean_ctor_get(v_a_1031_, 6);
v___x_1041_ = lean_box(0);
v_sz_1042_ = lean_array_size(v_compFields_1037_);
v___x_1043_ = ((size_t)0ULL);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_ComputedFields_validateComputedFields_spec__2(v_compFields_1037_, v_sz_1042_, v___x_1043_, v___x_1041_, v_a_1031_, v_a_1032_, v_a_1033_, v_a_1034_, v_a_1035_);
v___y_1044_ = _res.v0;
v___y_1045_ = _res.v1;
}
if (v___y_1045_ == 0)
{
size_t v_sz_1046_; lean_object* v___y_1047_; uint8_t v___y_1048_; 
lean_dec(v___y_1044_);
v_sz_1046_ = lean_array_size(v_compFieldVars_1038_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_ComputedFields_validateComputedFields_spec__3(v_indices_1039_, v_val_1040_, v_compFieldVars_1038_, v_sz_1046_, v___x_1043_, v___x_1041_, v_a_1031_, v_a_1032_, v_a_1033_, v_a_1034_, v_a_1035_);
v___y_1047_ = _res.v0;
v___y_1048_ = _res.v1;
}
if (v___y_1048_ == 0)
{
uint8_t v_tag_1049_; 
lean_dec(v___y_1047_);
v_tag_1049_ = 0;
struct lean_results_1 _res = {v___x_1041_, v_tag_1049_};
return _res;
}
else
{
struct lean_results_1 _res = {v___y_1047_, v___y_1048_};
return _res;
}
}
else
{
struct lean_results_1 _res = {v___y_1044_, v___y_1045_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_ComputedFields_validateComputedFields___boxed(lean_object* v_a_1050_, lean_object* v_a_1051_, lean_object* v_a_1052_, lean_object* v_a_1053_, lean_object* v_a_1054_, lean_object* v_a_1055_){
_start:
{
lean_object* v_res_1056_; 
{
struct lean_results_1 _res = l_Lean_Elab_ComputedFields_validateComputedFields(v_a_1050_, v_a_1051_, v_a_1052_, v_a_1053_, v_a_1054_);
v_res_1056_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1056_, 0, _res.v0);
}
lean_dec(v_a_1054_);
lean_dec_ref(v_a_1053_);
lean_dec(v_a_1052_);
lean_dec_ref(v_a_1051_);
lean_dec_ref(v_a_1050_);
return v_res_1056_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_Elab_ComputedFields_validateComputedFields_spec__1(lean_object* v_00_u03b1_1057_, lean_object* v_msg_1058_, lean_object* v___y_1059_, lean_object* v___y_1060_, lean_object* v___y_1061_, lean_object* v___y_1062_, lean_object* v___y_1063_){
_start:
{
return l_Lean_throwError___at___00Lean_Elab_ComputedFields_validateComputedFields_spec__1___redArg(v_msg_1058_, v___y_1060_, v___y_1061_, v___y_1062_, v___y_1063_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Elab_ComputedFields_validateComputedFields_spec__1___boxed(lean_object* v_00_u03b1_1067_, lean_object* v_msg_1068_, lean_object* v___y_1069_, lean_object* v___y_1070_, lean_object* v___y_1071_, lean_object* v___y_1072_, lean_object* v___y_1073_, lean_object* v___y_1074_){
_start:
{
lean_object* v_res_1075_; 
{
struct lean_results_1 _res = l_Lean_throwError___at___00Lean_Elab_ComputedFields_validateComputedFields_spec__1(v_00_u03b1_1067_, v_msg_1068_, v___y_1069_, v___y_1070_, v___y_1071_, v___y_1072_, v___y_1073_);
v_res_1075_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1075_, 0, _res.v0);
}
lean_dec(v___y_1073_);
lean_dec_ref(v___y_1072_);
lean_dec(v___y_1071_);
lean_dec_ref(v___y_1070_);
lean_dec_ref(v___y_1069_);
return v_res_1075_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_forallTelescope___at___00Lean_Elab_ComputedFields_mkImplType_spec__0___redArg___lam__0(lean_object* v_k_1076_, lean_object* v___y_1077_, lean_object* v_b_1078_, lean_object* v_c_1079_, lean_object* v___y_1080_, lean_object* v___y_1081_, lean_object* v___y_1082_, lean_object* v___y_1083_){
_start:
{
lean_object* v___x_1085_; 
lean_inc(v___y_1083_);
lean_inc_ref(v___y_1082_);
lean_inc(v___y_1081_);
lean_inc_ref(v___y_1080_);
lean_inc_ref(v___y_1077_);
v___x_1085_ = lean_apply_8(v_k_1076_, v_b_1078_, v_c_1079_, v___y_1077_, v___y_1080_, v___y_1081_, v___y_1082_, v___y_1083_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_1085_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_1085_);
lean_dec_ref(v___x_1085_);
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_forallTelescope___at___00Lean_Elab_ComputedFields_mkImplType_spec__0___redArg___lam__0___boxed(lean_object* v_k_1086_, lean_object* v___y_1087_, lean_object* v_b_1088_, lean_object* v_c_1089_, lean_object* v___y_1090_, lean_object* v___y_1091_, lean_object* v___y_1092_, lean_object* v___y_1093_, lean_object* v___y_1094_){
_start:
{
lean_object* v_res_1095_; 
{
struct lean_results_1 _res = l_Lean_Meta_forallTelescope___at___00Lean_Elab_ComputedFields_mkImplType_spec__0___redArg___lam__0(v_k_1086_, v___y_1087_, v_b_1088_, v_c_1089_, v___y_1090_, v___y_1091_, v___y_1092_, v___y_1093_);
v_res_1095_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1095_, 0, _res.v0);
}
lean_dec(v___y_1093_);
lean_dec_ref(v___y_1092_);
lean_dec(v___y_1091_);
lean_dec_ref(v___y_1090_);
lean_dec_ref(v___y_1087_);
return v_res_1095_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_forallTelescope___at___00Lean_Elab_ComputedFields_mkImplType_spec__0___redArg(lean_object* v_type_1096_, lean_object* v_k_1097_, uint8_t v_cleanupAnnotations_1098_, lean_object* v___y_1099_, lean_object* v___y_1100_, lean_object* v___y_1101_, lean_object* v___y_1102_, lean_object* v___y_1103_){
_start:
{
lean_object* v___f_1105_; uint8_t v___x_1106_; lean_object* v___x_1107_; lean_object* v___y_1108_; uint8_t v___y_1109_; 
lean_inc_ref(v___y_1099_);
v___f_1105_ = lean_alloc_closure((void*)(l_Lean_Meta_forallTelescope___at___00Lean_Elab_ComputedFields_mkImplType_spec__0___redArg___lam__0___boxed), 9, 2);
lean_closure_set(v___f_1105_, 0, v_k_1097_);
lean_closure_set(v___f_1105_, 1, v___y_1099_);
v___x_1106_ = 0;
v___x_1107_ = lean_box(0);
{
struct lean_results_1 _res = l___private_Lean_Meta_Basic_0__Lean_Meta_forallTelescopeReducingAuxAux(lean_box(0), v___x_1106_, v___x_1107_, v_type_1096_, v___f_1105_, v_cleanupAnnotations_1098_, v___x_1106_, v___y_1100_, v___y_1101_, v___y_1102_, v___y_1103_);
v___y_1108_ = _res.v0;
v___y_1109_ = _res.v1;
}
if (v___y_1109_ == 0)
{
struct lean_results_1 _res = {v___y_1108_, v___y_1109_};
return _res;
}
else
{
uint8_t v_tag_1110_; 
v_tag_1110_ = 1;
struct lean_results_1 _res = {v___y_1108_, v_tag_1110_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_forallTelescope___at___00Lean_Elab_ComputedFields_mkImplType_spec__0___redArg___boxed(lean_object* v_type_1111_, lean_object* v_k_1112_, lean_object* v_cleanupAnnotations_1113_, lean_object* v___y_1114_, lean_object* v___y_1115_, lean_object* v___y_1116_, lean_object* v___y_1117_, lean_object* v___y_1118_, lean_object* v___y_1119_){
_start:
{
uint8_t v_cleanupAnnotations_boxed_1120_; lean_object* v_res_1121_; 
v_cleanupAnnotations_boxed_1120_ = lean_unbox(v_cleanupAnnotations_1113_);
{
struct lean_results_1 _res = l_Lean_Meta_forallTelescope___at___00Lean_Elab_ComputedFields_mkImplType_spec__0___redArg(v_type_1111_, v_k_1112_, v_cleanupAnnotations_boxed_1120_, v___y_1114_, v___y_1115_, v___y_1116_, v___y_1117_, v___y_1118_);
v_res_1121_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1121_, 0, _res.v0);
}
lean_dec(v___y_1118_);
lean_dec_ref(v___y_1117_);
lean_dec(v___y_1116_);
lean_dec_ref(v___y_1115_);
lean_dec_ref(v___y_1114_);
return v_res_1121_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_forallTelescope___at___00Lean_Elab_ComputedFields_mkImplType_spec__0(lean_object* v_00_u03b1_1122_, lean_object* v_type_1123_, lean_object* v_k_1124_, uint8_t v_cleanupAnnotations_1125_, lean_object* v___y_1126_, lean_object* v___y_1127_, lean_object* v___y_1128_, lean_object* v___y_1129_, lean_object* v___y_1130_){
_start:
{
return l_Lean_Meta_forallTelescope___at___00Lean_Elab_ComputedFields_mkImplType_spec__0___redArg(v_type_1123_, v_k_1124_, v_cleanupAnnotations_1125_, v___y_1126_, v___y_1127_, v___y_1128_, v___y_1129_, v___y_1130_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_forallTelescope___at___00Lean_Elab_ComputedFields_mkImplType_spec__0___boxed(lean_object* v_00_u03b1_1134_, lean_object* v_type_1135_, lean_object* v_k_1136_, lean_object* v_cleanupAnnotations_1137_, lean_object* v___y_1138_, lean_object* v___y_1139_, lean_object* v___y_1140_, lean_object* v___y_1141_, lean_object* v___y_1142_, lean_object* v___y_1143_){
_start:
{
uint8_t v_cleanupAnnotations_boxed_1144_; lean_object* v_res_1145_; 
v_cleanupAnnotations_boxed_1144_ = lean_unbox(v_cleanupAnnotations_1137_);
{
struct lean_results_1 _res = l_Lean_Meta_forallTelescope___at___00Lean_Elab_ComputedFields_mkImplType_spec__0(v_00_u03b1_1134_, v_type_1135_, v_k_1136_, v_cleanupAnnotations_boxed_1144_, v___y_1138_, v___y_1139_, v___y_1140_, v___y_1141_, v___y_1142_);
v_res_1145_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1145_, 0, _res.v0);
}
lean_dec(v___y_1142_);
lean_dec_ref(v___y_1141_);
lean_dec(v___y_1140_);
lean_dec_ref(v___y_1139_);
lean_dec_ref(v___y_1138_);
return v_res_1145_;
}
}
LEAN_EXPORT struct lean_results_1 l_List_mapM_loop___at___00Lean_Elab_ComputedFields_mkImplType_spec__1___lam__0(lean_object* v_params_1146_, lean_object* v_head_1147_, lean_object* v___x_1148_, lean_object* v___x_1149_, lean_object* v_lparams_1150_, lean_object* v_compFieldVars_1151_, lean_object* v_fields_1152_, lean_object* v_retTy_1153_, lean_object* v___y_1154_, lean_object* v___y_1155_, lean_object* v___y_1156_, lean_object* v___y_1157_, lean_object* v___y_1158_){
_start:
{
uint8_t v___y_1161_; lean_object* v___y_1162_; lean_object* v___y_1163_; lean_object* v___x_1174_; lean_object* v___y_1176_; uint8_t v___x_1184_; 
v___x_1174_ = l_Lean_mkConst(v___x_1149_, v_lparams_1150_);
v___x_1184_ = l_Lean_Expr_isApp(v_retTy_1153_);
if (v___x_1184_ == 0)
{
lean_object* v___x_1185_; 
v___x_1185_ = ((lean_object*)(l_Lean_Elab_ComputedFields_getComputedFieldValue___closed__4));
v___y_1176_ = v___x_1185_;
goto v___jp_1175_;
}
else
{
lean_object* v___x_1186_; lean_object* v___x_1187_; 
v___x_1186_ = l_Lean_Expr_getAppNumArgs(v_retTy_1153_);
v___x_1187_ = l___private_Lean_Expr_0__Lean_Expr_getAppArgsAux(v___x_1186_, v_retTy_1153_);
lean_dec(v___x_1186_);
v___y_1176_ = v___x_1187_;
goto v___jp_1175_;
}
v___jp_1160_:
{
lean_object* v___x_1164_; lean_object* v___x_1165_; uint8_t v___x_1166_; uint8_t v___x_1167_; lean_object* v___y_1168_; uint8_t v___y_1169_; 
v___x_1164_ = l_Array_append___redArg(v_params_1146_, v___y_1163_);
v___x_1165_ = l_Array_append___redArg(v___x_1164_, v_fields_1152_);
v___x_1166_ = 0;
v___x_1167_ = 1;
{
struct lean_results_1 _res = l_Lean_Meta_mkForallFVars(v___x_1165_, v___y_1162_, v___x_1166_, v___y_1161_, v___y_1161_, v___x_1167_, v___y_1155_, v___y_1156_, v___y_1157_, v___y_1158_);
v___y_1168_ = _res.v0;
v___y_1169_ = _res.v1;
}
lean_dec_ref(v___x_1165_);
if (v___y_1169_ == 0)
{
lean_object* v___x_1170_; lean_object* v___x_1171_; uint8_t v_tag_1172_; 
v___x_1170_ = l_Lean_Name_append(v_head_1147_, v___x_1148_);
v___x_1171_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1171_, 0, v___x_1170_);
lean_ctor_set(v___x_1171_, 1, v___y_1168_);
v_tag_1172_ = 0;
struct lean_results_1 _res = {v___x_1171_, v_tag_1172_};
return _res;
}
else
{
uint8_t v_tag_1173_; 
lean_dec(v___x_1148_);
lean_dec(v_head_1147_);
v_tag_1173_ = 1;
struct lean_results_1 _res = {v___y_1168_, v_tag_1173_};
return _res;
}
}
v___jp_1175_:
{
lean_object* v___x_1177_; lean_object* v___y_1178_; uint8_t v___y_1179_; 
v___x_1177_ = l_Lean_mkAppN(v___x_1174_, v___y_1176_);
lean_dec_ref(v___y_1176_);
lean_inc(v_head_1147_);
{
struct lean_results_1 _res = l_Lean_Elab_ComputedFields_isScalarField(v_head_1147_, v___y_1157_, v___y_1158_);
v___y_1178_ = _res.v0;
v___y_1179_ = _res.v1;
}
if (v___y_1179_ == 0)
{
uint8_t v___x_1180_; uint8_t v___x_1181_; 
v___x_1180_ = 1;
v___x_1181_ = lean_unbox(v___y_1178_);
lean_dec(v___y_1178_);
if (v___x_1181_ == 0)
{
v___y_1161_ = v___x_1180_;
v___y_1162_ = v___x_1177_;
v___y_1163_ = v_compFieldVars_1151_;
goto v___jp_1160_;
}
else
{
lean_object* v___x_1182_; 
v___x_1182_ = ((lean_object*)(l_Lean_Elab_ComputedFields_getComputedFieldValue___closed__4));
v___y_1161_ = v___x_1180_;
v___y_1162_ = v___x_1177_;
v___y_1163_ = v___x_1182_;
goto v___jp_1160_;
}
}
else
{
uint8_t v_tag_1183_; 
lean_dec_ref(v___x_1177_);
lean_dec(v___x_1148_);
lean_dec(v_head_1147_);
lean_dec_ref(v_params_1146_);
v_tag_1183_ = 1;
struct lean_results_1 _res = {v___y_1178_, v_tag_1183_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_List_mapM_loop___at___00Lean_Elab_ComputedFields_mkImplType_spec__1___lam__0___boxed(lean_object* v_params_1188_, lean_object* v_head_1189_, lean_object* v___x_1190_, lean_object* v___x_1191_, lean_object* v_lparams_1192_, lean_object* v_compFieldVars_1193_, lean_object* v_fields_1194_, lean_object* v_retTy_1195_, lean_object* v___y_1196_, lean_object* v___y_1197_, lean_object* v___y_1198_, lean_object* v___y_1199_, lean_object* v___y_1200_, lean_object* v___y_1201_){
_start:
{
lean_object* v_res_1202_; 
{
struct lean_results_1 _res = l_List_mapM_loop___at___00Lean_Elab_ComputedFields_mkImplType_spec__1___lam__0(v_params_1188_, v_head_1189_, v___x_1190_, v___x_1191_, v_lparams_1192_, v_compFieldVars_1193_, v_fields_1194_, v_retTy_1195_, v___y_1196_, v___y_1197_, v___y_1198_, v___y_1199_, v___y_1200_);
v_res_1202_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1202_, 0, _res.v0);
}
lean_dec(v___y_1200_);
lean_dec_ref(v___y_1199_);
lean_dec(v___y_1198_);
lean_dec_ref(v___y_1197_);
lean_dec_ref(v___y_1196_);
lean_dec_ref(v_retTy_1195_);
lean_dec_ref(v_fields_1194_);
lean_dec_ref(v_compFieldVars_1193_);
return v_res_1202_;
}
}
LEAN_EXPORT struct lean_results_1 l_List_mapM_loop___at___00Lean_Elab_ComputedFields_mkImplType_spec__1(lean_object* v___x_1206_, lean_object* v_lparams_1207_, lean_object* v_params_1208_, lean_object* v_compFieldVars_1209_, lean_object* v_x_1210_, lean_object* v_x_1211_, lean_object* v___y_1212_, lean_object* v___y_1213_, lean_object* v___y_1214_, lean_object* v___y_1215_, lean_object* v___y_1216_){
_start:
{
if (!lean_is_scalar(v_x_1210_))
{
lean_object* v_head_1220_; lean_object* v_tail_1221_; lean_object* v___x_1223_; uint8_t v_isShared_1224_; uint8_t v_isSharedCheck_1242_; 
v_head_1220_ = lean_ctor_get(v_x_1210_, 0);
v_tail_1221_ = lean_ctor_get(v_x_1210_, 1);
v_isSharedCheck_1242_ = !lean_is_exclusive(v_x_1210_);
if (v_isSharedCheck_1242_ == 0)
{
v___x_1223_ = v_x_1210_;
v_isShared_1224_ = v_isSharedCheck_1242_;
goto v_resetjp_1222_;
}
else
{
lean_inc(v_tail_1221_);
lean_inc(v_head_1220_);
lean_dec(v_x_1210_);
v___x_1223_ = lean_box(0);
v_isShared_1224_ = v_isSharedCheck_1242_;
goto v_resetjp_1222_;
}
v_resetjp_1222_:
{
lean_object* v___x_1225_; lean_object* v___f_1226_; lean_object* v___x_1227_; lean_object* v___x_1228_; lean_object* v___x_1229_; 
v___x_1225_ = ((lean_object*)(l_List_mapM_loop___at___00Lean_Elab_ComputedFields_mkImplType_spec__1___closed__1));
lean_inc_ref(v_compFieldVars_1209_);
lean_inc_n(v_lparams_1207_, 2);
lean_inc(v___x_1206_);
lean_inc(v_head_1220_);
lean_inc_ref(v_params_1208_);
v___f_1226_ = lean_alloc_closure((void*)(l_List_mapM_loop___at___00Lean_Elab_ComputedFields_mkImplType_spec__1___lam__0___boxed), 14, 6);
lean_closure_set(v___f_1226_, 0, v_params_1208_);
lean_closure_set(v___f_1226_, 1, v_head_1220_);
lean_closure_set(v___f_1226_, 2, v___x_1225_);
lean_closure_set(v___f_1226_, 3, v___x_1206_);
lean_closure_set(v___f_1226_, 4, v_lparams_1207_);
lean_closure_set(v___f_1226_, 5, v_compFieldVars_1209_);
v___x_1227_ = l_Lean_mkConst(v_head_1220_, v_lparams_1207_);
v___x_1228_ = l_Lean_mkAppN(v___x_1227_, v_params_1208_);
v___x_1229_ = lean_infer_type(v___x_1228_, v___y_1213_, v___y_1214_, v___y_1215_, v___y_1216_);
if (lean_ptr_tag(v___x_1229_) == 0)
{
lean_object* v_a_1230_; uint8_t v___x_1231_; lean_object* v___y_1232_; uint8_t v___y_1233_; 
v_a_1230_ = lean_ctor_get(v___x_1229_, 0);
lean_inc(v_a_1230_);
lean_dec_ref_known(v___x_1229_, 1);
v___x_1231_ = 0;
{
struct lean_results_1 _res = l_Lean_Meta_forallTelescope___at___00Lean_Elab_ComputedFields_mkImplType_spec__0___redArg(v_a_1230_, v___f_1226_, v___x_1231_, v___y_1212_, v___y_1213_, v___y_1214_, v___y_1215_, v___y_1216_);
v___y_1232_ = _res.v0;
v___y_1233_ = _res.v1;
}
if (v___y_1233_ == 0)
{
lean_object* v___x_1235_; 
if (v_isShared_1224_ == 0)
{
lean_ctor_set(v___x_1223_, 1, v_x_1211_);
lean_ctor_set(v___x_1223_, 0, v___y_1232_);
v___x_1235_ = v___x_1223_;
goto v_reusejp_1234_;
}
else
{
lean_object* v_reuseFailAlloc_1238_; 
v_reuseFailAlloc_1238_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1238_, 0, v___y_1232_);
lean_ctor_set(v_reuseFailAlloc_1238_, 1, v_x_1211_);
v___x_1235_ = v_reuseFailAlloc_1238_;
goto v_reusejp_1234_;
}
v_reusejp_1234_:
{
v_x_1210_ = v_tail_1221_;
v_x_1211_ = v___x_1235_;
goto _start;
}
}
else
{
uint8_t v_tag_1239_; 
lean_del_object(v___x_1223_);
lean_dec(v_tail_1221_);
lean_dec(v_x_1211_);
lean_dec_ref(v_compFieldVars_1209_);
lean_dec_ref(v_params_1208_);
lean_dec(v_lparams_1207_);
lean_dec(v___x_1206_);
v_tag_1239_ = 1;
struct lean_results_1 _res = {v___y_1232_, v_tag_1239_};
return _res;
}
}
else
{
lean_object* v_a_1240_; uint8_t v_tag_1241_; 
lean_dec_ref(v___f_1226_);
lean_del_object(v___x_1223_);
lean_dec(v_tail_1221_);
lean_dec(v_x_1211_);
lean_dec_ref(v_compFieldVars_1209_);
lean_dec_ref(v_params_1208_);
lean_dec(v_lparams_1207_);
lean_dec(v___x_1206_);
v_a_1240_ = lean_ctor_get(v___x_1229_, 0);
lean_inc(v_a_1240_);
lean_dec_ref_known(v___x_1229_, 1);
v_tag_1241_ = 1;
struct lean_results_1 _res = {v_a_1240_, v_tag_1241_};
return _res;
}
}
}
else
{
lean_object* v___x_1218_; uint8_t v_tag_1219_; 
lean_dec_ref(v_compFieldVars_1209_);
lean_dec_ref(v_params_1208_);
lean_dec(v_lparams_1207_);
lean_dec(v___x_1206_);
v___x_1218_ = l_List_reverse___redArg(v_x_1211_);
v_tag_1219_ = 0;
struct lean_results_1 _res = {v___x_1218_, v_tag_1219_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_List_mapM_loop___at___00Lean_Elab_ComputedFields_mkImplType_spec__1___boxed(lean_object* v___x_1243_, lean_object* v_lparams_1244_, lean_object* v_params_1245_, lean_object* v_compFieldVars_1246_, lean_object* v_x_1247_, lean_object* v_x_1248_, lean_object* v___y_1249_, lean_object* v___y_1250_, lean_object* v___y_1251_, lean_object* v___y_1252_, lean_object* v___y_1253_, lean_object* v___y_1254_){
_start:
{
lean_object* v_res_1255_; 
{
struct lean_results_1 _res = l_List_mapM_loop___at___00Lean_Elab_ComputedFields_mkImplType_spec__1(v___x_1243_, v_lparams_1244_, v_params_1245_, v_compFieldVars_1246_, v_x_1247_, v_x_1248_, v___y_1249_, v___y_1250_, v___y_1251_, v___y_1252_, v___y_1253_);
v_res_1255_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1255_, 0, _res.v0);
}
lean_dec(v___y_1253_);
lean_dec_ref(v___y_1252_);
lean_dec(v___y_1251_);
lean_dec_ref(v___y_1250_);
lean_dec_ref(v___y_1249_);
return v_res_1255_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_ComputedFields_mkImplType(lean_object* v_a_1256_, lean_object* v_a_1257_, lean_object* v_a_1258_, lean_object* v_a_1259_, lean_object* v_a_1260_){
_start:
{
lean_object* v_toInductiveVal_1262_; lean_object* v_toConstantVal_1263_; lean_object* v_lparams_1264_; lean_object* v_params_1265_; lean_object* v_compFieldVars_1266_; lean_object* v_numParams_1267_; lean_object* v_ctors_1268_; uint8_t v_isUnsafe_1269_; uint8_t v_isImpredicative_1270_; uint8_t v_isK_1271_; uint8_t v_hasProjections_1272_; uint8_t v_hasEta_1273_; uint8_t v_hasLargeElim_1274_; lean_object* v_name_1275_; lean_object* v_levelParams_1276_; lean_object* v_type_1277_; lean_object* v___x_1278_; lean_object* v___x_1279_; lean_object* v___x_1280_; lean_object* v___y_1281_; uint8_t v___y_1282_; 
v_toInductiveVal_1262_ = lean_ctor_get(v_a_1256_, 0);
v_toConstantVal_1263_ = lean_ctor_get(v_toInductiveVal_1262_, 0);
v_lparams_1264_ = lean_ctor_get(v_a_1256_, 1);
v_params_1265_ = lean_ctor_get(v_a_1256_, 2);
v_compFieldVars_1266_ = lean_ctor_get(v_a_1256_, 4);
v_numParams_1267_ = lean_ctor_get(v_toInductiveVal_1262_, 1);
v_ctors_1268_ = lean_ctor_get(v_toInductiveVal_1262_, 4);
v_isUnsafe_1269_ = lean_ctor_get_uint8(v_toInductiveVal_1262_, sizeof(void*)*6 + 1);
v_isImpredicative_1270_ = lean_ctor_get_uint8(v_toInductiveVal_1262_, sizeof(void*)*6 + 2);
v_isK_1271_ = lean_ctor_get_uint8(v_toInductiveVal_1262_, sizeof(void*)*6 + 3);
v_hasProjections_1272_ = lean_ctor_get_uint8(v_toInductiveVal_1262_, sizeof(void*)*6 + 4);
v_hasEta_1273_ = lean_ctor_get_uint8(v_toInductiveVal_1262_, sizeof(void*)*6 + 5);
v_hasLargeElim_1274_ = lean_ctor_get_uint8(v_toInductiveVal_1262_, sizeof(void*)*6 + 6);
v_name_1275_ = lean_ctor_get(v_toConstantVal_1263_, 0);
v_levelParams_1276_ = lean_ctor_get(v_toConstantVal_1263_, 1);
v_type_1277_ = lean_ctor_get(v_toConstantVal_1263_, 2);
v___x_1278_ = ((lean_object*)(l_List_mapM_loop___at___00Lean_Elab_ComputedFields_mkImplType_spec__1___closed__1));
lean_inc(v_name_1275_);
v___x_1279_ = l_Lean_Name_append(v_name_1275_, v___x_1278_);
v___x_1280_ = lean_box(0);
lean_inc(v_ctors_1268_);
lean_inc_ref(v_compFieldVars_1266_);
lean_inc_ref(v_params_1265_);
lean_inc(v_lparams_1264_);
lean_inc(v___x_1279_);
{
struct lean_results_1 _res = l_List_mapM_loop___at___00Lean_Elab_ComputedFields_mkImplType_spec__1(v___x_1279_, v_lparams_1264_, v_params_1265_, v_compFieldVars_1266_, v_ctors_1268_, v___x_1280_, v_a_1256_, v_a_1257_, v_a_1258_, v_a_1259_, v_a_1260_);
v___y_1281_ = _res.v0;
v___y_1282_ = _res.v1;
}
if (v___y_1282_ == 0)
{
lean_object* v___x_1283_; lean_object* v___x_1284_; lean_object* v___x_1285_; uint8_t v___x_1286_; lean_object* v___y_1287_; uint8_t v___y_1288_; 
lean_inc_ref(v_type_1277_);
lean_inc(v___x_1279_);
v___x_1283_ = lean_alloc_ctor(0, 3, 5);
lean_ctor_set(v___x_1283_, 0, v___x_1279_);
lean_ctor_set(v___x_1283_, 1, v_type_1277_);
lean_ctor_set(v___x_1283_, 2, v___y_1281_);
lean_ctor_set_uint8(v___x_1283_, sizeof(void*)*3, v_isImpredicative_1270_);
lean_ctor_set_uint8(v___x_1283_, sizeof(void*)*3 + 1, v_isK_1271_);
lean_ctor_set_uint8(v___x_1283_, sizeof(void*)*3 + 2, v_hasProjections_1272_);
lean_ctor_set_uint8(v___x_1283_, sizeof(void*)*3 + 3, v_hasEta_1273_);
lean_ctor_set_uint8(v___x_1283_, sizeof(void*)*3 + 4, v_hasLargeElim_1274_);
v___x_1284_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1284_, 0, v___x_1283_);
lean_ctor_set(v___x_1284_, 1, v___x_1280_);
lean_inc(v_numParams_1267_);
lean_inc(v_levelParams_1276_);
v___x_1285_ = lean_alloc_ctor(6, 3, 1);
lean_ctor_set(v___x_1285_, 0, v_levelParams_1276_);
lean_ctor_set(v___x_1285_, 1, v_numParams_1267_);
lean_ctor_set(v___x_1285_, 2, v___x_1284_);
lean_ctor_set_uint8(v___x_1285_, sizeof(void*)*3, v_isUnsafe_1269_);
v___x_1286_ = 0;
{
struct lean_results_1 _res = l_Lean_addDecl(v___x_1285_, v___x_1286_, v_a_1259_, v_a_1260_);
v___y_1287_ = _res.v0;
v___y_1288_ = _res.v1;
}
if (v___y_1288_ == 0)
{
uint8_t v_tag_1289_; 
lean_dec(v___y_1287_);
v_tag_1289_ = 0;
struct lean_results_1 _res = {v___x_1279_, v_tag_1289_};
return _res;
}
else
{
uint8_t v_tag_1290_; 
lean_dec(v___x_1279_);
v_tag_1290_ = 1;
struct lean_results_1 _res = {v___y_1287_, v_tag_1290_};
return _res;
}
}
else
{
uint8_t v_tag_1291_; 
lean_dec(v___x_1279_);
v_tag_1291_ = 1;
struct lean_results_1 _res = {v___y_1281_, v_tag_1291_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_ComputedFields_mkImplType___boxed(lean_object* v_a_1292_, lean_object* v_a_1293_, lean_object* v_a_1294_, lean_object* v_a_1295_, lean_object* v_a_1296_, lean_object* v_a_1297_){
_start:
{
lean_object* v_res_1298_; 
{
struct lean_results_1 _res = l_Lean_Elab_ComputedFields_mkImplType(v_a_1292_, v_a_1293_, v_a_1294_, v_a_1295_, v_a_1296_);
v_res_1298_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1298_, 0, _res.v0);
}
lean_dec(v_a_1296_);
lean_dec_ref(v_a_1295_);
lean_dec(v_a_1294_);
lean_dec_ref(v_a_1293_);
lean_dec_ref(v_a_1292_);
return v_res_1298_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLetDecl___at___00Lean_Elab_ComputedFields_overrideCasesOn_spec__2___redArg___lam__0(lean_object* v_k_1299_, lean_object* v___y_1300_, lean_object* v_b_1301_, lean_object* v___y_1302_, lean_object* v___y_1303_, lean_object* v___y_1304_, lean_object* v___y_1305_){
_start:
{
lean_object* v___x_1307_; 
lean_inc(v___y_1305_);
lean_inc_ref(v___y_1304_);
lean_inc(v___y_1303_);
lean_inc_ref(v___y_1302_);
lean_inc_ref(v___y_1300_);
v___x_1307_ = lean_apply_7(v_k_1299_, v_b_1301_, v___y_1300_, v___y_1302_, v___y_1303_, v___y_1304_, v___y_1305_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_1307_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_1307_);
lean_dec_ref(v___x_1307_);
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLetDecl___at___00Lean_Elab_ComputedFields_overrideCasesOn_spec__2___redArg___lam__0___boxed(lean_object* v_k_1308_, lean_object* v___y_1309_, lean_object* v_b_1310_, lean_object* v___y_1311_, lean_object* v___y_1312_, lean_object* v___y_1313_, lean_object* v___y_1314_, lean_object* v___y_1315_){
_start:
{
lean_object* v_res_1316_; 
{
struct lean_results_1 _res = l_Lean_Meta_withLetDecl___at___00Lean_Elab_ComputedFields_overrideCasesOn_spec__2___redArg___lam__0(v_k_1308_, v___y_1309_, v_b_1310_, v___y_1311_, v___y_1312_, v___y_1313_, v___y_1314_);
v_res_1316_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1316_, 0, _res.v0);
}
lean_dec(v___y_1314_);
lean_dec_ref(v___y_1313_);
lean_dec(v___y_1312_);
lean_dec_ref(v___y_1311_);
lean_dec_ref(v___y_1309_);
return v_res_1316_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLetDecl___at___00Lean_Elab_ComputedFields_overrideCasesOn_spec__2___redArg(lean_object* v_name_1317_, lean_object* v_type_1318_, lean_object* v_val_1319_, lean_object* v_k_1320_, uint8_t v_nondep_1321_, uint8_t v_kind_1322_, lean_object* v___y_1323_, lean_object* v___y_1324_, lean_object* v___y_1325_, lean_object* v___y_1326_, lean_object* v___y_1327_){
_start:
{
lean_object* v___f_1329_; lean_object* v___y_1330_; uint8_t v___y_1331_; 
lean_inc_ref(v___y_1323_);
v___f_1329_ = lean_alloc_closure((void*)(l_Lean_Meta_withLetDecl___at___00Lean_Elab_ComputedFields_overrideCasesOn_spec__2___redArg___lam__0___boxed), 8, 2);
lean_closure_set(v___f_1329_, 0, v_k_1320_);
lean_closure_set(v___f_1329_, 1, v___y_1323_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Basic_0__Lean_Meta_withLetDeclImp(lean_box(0), v_name_1317_, v_type_1318_, v_val_1319_, v___f_1329_, v_nondep_1321_, v_kind_1322_, v___y_1324_, v___y_1325_, v___y_1326_, v___y_1327_);
v___y_1330_ = _res.v0;
v___y_1331_ = _res.v1;
}
if (v___y_1331_ == 0)
{
struct lean_results_1 _res = {v___y_1330_, v___y_1331_};
return _res;
}
else
{
uint8_t v_tag_1332_; 
v_tag_1332_ = 1;
struct lean_results_1 _res = {v___y_1330_, v_tag_1332_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLetDecl___at___00Lean_Elab_ComputedFields_overrideCasesOn_spec__2___redArg___boxed(lean_object* v_name_1333_, lean_object* v_type_1334_, lean_object* v_val_1335_, lean_object* v_k_1336_, lean_object* v_nondep_1337_, lean_object* v_kind_1338_, lean_object* v___y_1339_, lean_object* v___y_1340_, lean_object* v___y_1341_, lean_object* v___y_1342_, lean_object* v___y_1343_, lean_object* v___y_1344_){
_start:
{
uint8_t v_nondep_boxed_1345_; uint8_t v_kind_boxed_1346_; lean_object* v_res_1347_; 
v_nondep_boxed_1345_ = lean_unbox(v_nondep_1337_);
v_kind_boxed_1346_ = lean_unbox(v_kind_1338_);
{
struct lean_results_1 _res = l_Lean_Meta_withLetDecl___at___00Lean_Elab_ComputedFields_overrideCasesOn_spec__2___redArg(v_name_1333_, v_type_1334_, v_val_1335_, v_k_1336_, v_nondep_boxed_1345_, v_kind_boxed_1346_, v___y_1339_, v___y_1340_, v___y_1341_, v___y_1342_, v___y_1343_);
v_res_1347_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1347_, 0, _res.v0);
}
lean_dec(v___y_1343_);
lean_dec_ref(v___y_1342_);
lean_dec(v___y_1341_);
lean_dec_ref(v___y_1340_);
lean_dec_ref(v___y_1339_);
return v_res_1347_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLetDecl___at___00Lean_Elab_ComputedFields_overrideCasesOn_spec__2(lean_object* v_00_u03b1_1348_, lean_object* v_name_1349_, lean_object* v_type_1350_, lean_object* v_val_1351_, lean_object* v_k_1352_, uint8_t v_nondep_1353_, uint8_t v_kind_1354_, lean_object* v___y_1355_, lean_object* v___y_1356_, lean_object* v___y_1357_, lean_object* v___y_1358_, lean_object* v___y_1359_){
_start:
{
return l_Lean_Meta_withLetDecl___at___00Lean_Elab_ComputedFields_overrideCasesOn_spec__2___redArg(v_name_1349_, v_type_1350_, v_val_1351_, v_k_1352_, v_nondep_1353_, v_kind_1354_, v___y_1355_, v___y_1356_, v___y_1357_, v___y_1358_, v___y_1359_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLetDecl___at___00Lean_Elab_ComputedFields_overrideCasesOn_spec__2___boxed(lean_object* v_00_u03b1_1363_, lean_object* v_name_1364_, lean_object* v_type_1365_, lean_object* v_val_1366_, lean_object* v_k_1367_, lean_object* v_nondep_1368_, lean_object* v_kind_1369_, lean_object* v___y_1370_, lean_object* v___y_1371_, lean_object* v___y_1372_, lean_object* v___y_1373_, lean_object* v___y_1374_, lean_object* v___y_1375_){
_start:
{
uint8_t v_nondep_boxed_1376_; uint8_t v_kind_boxed_1377_; lean_object* v_res_1378_; 
v_nondep_boxed_1376_ = lean_unbox(v_nondep_1368_);
v_kind_boxed_1377_ = lean_unbox(v_kind_1369_);
{
struct lean_results_1 _res = l_Lean_Meta_withLetDecl___at___00Lean_Elab_ComputedFields_overrideCasesOn_spec__2(v_00_u03b1_1363_, v_name_1364_, v_type_1365_, v_val_1366_, v_k_1367_, v_nondep_boxed_1376_, v_kind_boxed_1377_, v___y_1370_, v___y_1371_, v___y_1372_, v___y_1373_, v___y_1374_);
v_res_1378_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1378_, 0, _res.v0);
}
lean_dec(v___y_1374_);
lean_dec_ref(v___y_1373_);
lean_dec(v___y_1372_);
lean_dec_ref(v___y_1371_);
lean_dec_ref(v___y_1370_);
return v_res_1378_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_ComputedFields_overrideCasesOn___lam__0(lean_object* v___x_1379_, lean_object* v___x_1380_, lean_object* v_majorImpl_1381_, lean_object* v_m_1382_, lean_object* v___y_1383_, lean_object* v___y_1384_, lean_object* v___y_1385_, lean_object* v___y_1386_, lean_object* v___y_1387_){
_start:
{
lean_object* v___x_1389_; lean_object* v___x_1390_; lean_object* v___x_1391_; lean_object* v___x_1392_; lean_object* v___x_1393_; uint8_t v___x_1394_; uint8_t v___x_1395_; uint8_t v___x_1396_; lean_object* v___y_1397_; uint8_t v___y_1398_; 
v___x_1389_ = lean_mk_empty_array_with_capacity(v___x_1379_);
lean_inc_ref(v_m_1382_);
lean_inc_ref(v___x_1389_);
v___x_1390_ = lean_array_push(v___x_1389_, v_m_1382_);
v___x_1391_ = l_Array_append___redArg(v___x_1390_, v___x_1380_);
v___x_1392_ = lean_array_push(v___x_1389_, v_majorImpl_1381_);
v___x_1393_ = l_Array_append___redArg(v___x_1391_, v___x_1392_);
lean_dec_ref(v___x_1392_);
v___x_1394_ = 0;
v___x_1395_ = 1;
v___x_1396_ = 1;
{
struct lean_results_1 _res = l_Lean_Meta_mkLambdaFVars(v___x_1393_, v_m_1382_, v___x_1394_, v___x_1395_, v___x_1394_, v___x_1395_, v___x_1396_, v___y_1384_, v___y_1385_, v___y_1386_, v___y_1387_);
v___y_1397_ = _res.v0;
v___y_1398_ = _res.v1;
}
lean_dec_ref(v___x_1393_);
struct lean_results_1 _res = {v___y_1397_, v___y_1398_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_ComputedFields_overrideCasesOn___lam__0___boxed(lean_object* v___x_1399_, lean_object* v___x_1400_, lean_object* v_majorImpl_1401_, lean_object* v_m_1402_, lean_object* v___y_1403_, lean_object* v___y_1404_, lean_object* v___y_1405_, lean_object* v___y_1406_, lean_object* v___y_1407_, lean_object* v___y_1408_){
_start:
{
lean_object* v_res_1409_; 
{
struct lean_results_1 _res = l_Lean_Elab_ComputedFields_overrideCasesOn___lam__0(v___x_1399_, v___x_1400_, v_majorImpl_1401_, v_m_1402_, v___y_1403_, v___y_1404_, v___y_1405_, v___y_1406_, v___y_1407_);
v_res_1409_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1409_, 0, _res.v0);
}
lean_dec(v___y_1407_);
lean_dec_ref(v___y_1406_);
lean_dec(v___y_1405_);
lean_dec_ref(v___y_1404_);
lean_dec_ref(v___y_1403_);
lean_dec_ref(v___x_1400_);
lean_dec(v___x_1399_);
return v_res_1409_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_ComputedFields_overrideCasesOn___lam__1(lean_object* v___x_1413_, lean_object* v___x_1414_, lean_object* v_constMotive_1415_, lean_object* v_majorImpl_1416_, lean_object* v___y_1417_, lean_object* v___y_1418_, lean_object* v___y_1419_, lean_object* v___y_1420_, lean_object* v___y_1421_){
_start:
{
lean_object* v___f_1423_; lean_object* v___x_1424_; 
v___f_1423_ = lean_alloc_closure((void*)(l_Lean_Elab_ComputedFields_overrideCasesOn___lam__0___boxed), 10, 3);
lean_closure_set(v___f_1423_, 0, v___x_1413_);
lean_closure_set(v___f_1423_, 1, v___x_1414_);
lean_closure_set(v___f_1423_, 2, v_majorImpl_1416_);
lean_inc_ref(v_constMotive_1415_);
v___x_1424_ = lean_infer_type(v_constMotive_1415_, v___y_1418_, v___y_1419_, v___y_1420_, v___y_1421_);
if (lean_ptr_tag(v___x_1424_) == 0)
{
lean_object* v_a_1425_; lean_object* v___x_1426_; uint8_t v___x_1427_; uint8_t v___x_1428_; 
v_a_1425_ = lean_ctor_get(v___x_1424_, 0);
lean_inc(v_a_1425_);
lean_dec_ref_known(v___x_1424_, 1);
v___x_1426_ = ((lean_object*)(l_Lean_Elab_ComputedFields_overrideCasesOn___lam__1___closed__1));
v___x_1427_ = 0;
v___x_1428_ = 0;
return l_Lean_Meta_withLetDecl___at___00Lean_Elab_ComputedFields_overrideCasesOn_spec__2___redArg(v___x_1426_, v_a_1425_, v_constMotive_1415_, v___f_1423_, v___x_1427_, v___x_1428_, v___y_1417_, v___y_1418_, v___y_1419_, v___y_1420_, v___y_1421_);
}
else
{
lean_dec_ref(v___f_1423_);
lean_dec_ref(v_constMotive_1415_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_1424_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_1424_);
lean_dec_ref(v___x_1424_);
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_ComputedFields_overrideCasesOn___lam__1___boxed(lean_object* v___x_1431_, lean_object* v___x_1432_, lean_object* v_constMotive_1433_, lean_object* v_majorImpl_1434_, lean_object* v___y_1435_, lean_object* v___y_1436_, lean_object* v___y_1437_, lean_object* v___y_1438_, lean_object* v___y_1439_, lean_object* v___y_1440_){
_start:
{
lean_object* v_res_1441_; 
{
struct lean_results_1 _res = l_Lean_Elab_ComputedFields_overrideCasesOn___lam__1(v___x_1431_, v___x_1432_, v_constMotive_1433_, v_majorImpl_1434_, v___y_1435_, v___y_1436_, v___y_1437_, v___y_1438_, v___y_1439_);
v_res_1441_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1441_, 0, _res.v0);
}
lean_dec(v___y_1439_);
lean_dec_ref(v___y_1438_);
lean_dec(v___y_1437_);
lean_dec_ref(v___y_1436_);
lean_dec_ref(v___y_1435_);
return v_res_1441_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00Lean_Elab_ComputedFields_overrideCasesOn_spec__3_spec__4___redArg(lean_object* v_name_1442_, uint8_t v_bi_1443_, lean_object* v_type_1444_, lean_object* v_k_1445_, uint8_t v_kind_1446_, lean_object* v___y_1447_, lean_object* v___y_1448_, lean_object* v___y_1449_, lean_object* v___y_1450_, lean_object* v___y_1451_){
_start:
{
lean_object* v___f_1453_; lean_object* v___y_1454_; uint8_t v___y_1455_; 
lean_inc_ref(v___y_1447_);
v___f_1453_ = lean_alloc_closure((void*)(l_Lean_Meta_withLetDecl___at___00Lean_Elab_ComputedFields_overrideCasesOn_spec__2___redArg___lam__0___boxed), 8, 2);
lean_closure_set(v___f_1453_, 0, v_k_1445_);
lean_closure_set(v___f_1453_, 1, v___y_1447_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalDeclImp(lean_box(0), v_name_1442_, v_bi_1443_, v_type_1444_, v___f_1453_, v_kind_1446_, v___y_1448_, v___y_1449_, v___y_1450_, v___y_1451_);
v___y_1454_ = _res.v0;
v___y_1455_ = _res.v1;
}
if (v___y_1455_ == 0)
{
struct lean_results_1 _res = {v___y_1454_, v___y_1455_};
return _res;
}
else
{
uint8_t v_tag_1456_; 
v_tag_1456_ = 1;
struct lean_results_1 _res = {v___y_1454_, v_tag_1456_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00Lean_Elab_ComputedFields_overrideCasesOn_spec__3_spec__4___redArg___boxed(lean_object* v_name_1457_, lean_object* v_bi_1458_, lean_object* v_type_1459_, lean_object* v_k_1460_, lean_object* v_kind_1461_, lean_object* v___y_1462_, lean_object* v___y_1463_, lean_object* v___y_1464_, lean_object* v___y_1465_, lean_object* v___y_1466_, lean_object* v___y_1467_){
_start:
{
uint8_t v_bi_boxed_1468_; uint8_t v_kind_boxed_1469_; lean_object* v_res_1470_; 
v_bi_boxed_1468_ = lean_unbox(v_bi_1458_);
v_kind_boxed_1469_ = lean_unbox(v_kind_1461_);
{
struct lean_results_1 _res = l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00Lean_Elab_ComputedFields_overrideCasesOn_spec__3_spec__4___redArg(v_name_1457_, v_bi_boxed_1468_, v_type_1459_, v_k_1460_, v_kind_boxed_1469_, v___y_1462_, v___y_1463_, v___y_1464_, v___y_1465_, v___y_1466_);
v_res_1470_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1470_, 0, _res.v0);
}
lean_dec(v___y_1466_);
lean_dec_ref(v___y_1465_);
lean_dec(v___y_1464_);
lean_dec_ref(v___y_1463_);
lean_dec_ref(v___y_1462_);
return v_res_1470_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDeclD___at___00Lean_Elab_ComputedFields_overrideCasesOn_spec__3___redArg(lean_object* v_name_1471_, lean_object* v_type_1472_, lean_object* v_k_1473_, lean_object* v___y_1474_, lean_object* v___y_1475_, lean_object* v___y_1476_, lean_object* v___y_1477_, lean_object* v___y_1478_){
_start:
{
uint8_t v___x_1480_; uint8_t v___x_1481_; 
v___x_1480_ = 0;
v___x_1481_ = 0;
return l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00Lean_Elab_ComputedFields_overrideCasesOn_spec__3_spec__4___redArg(v_name_1471_, v___x_1480_, v_type_1472_, v_k_1473_, v___x_1481_, v___y_1474_, v___y_1475_, v___y_1476_, v___y_1477_, v___y_1478_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDeclD___at___00Lean_Elab_ComputedFields_overrideCasesOn_spec__3___redArg___boxed(lean_object* v_name_1484_, lean_object* v_type_1485_, lean_object* v_k_1486_, lean_object* v___y_1487_, lean_object* v___y_1488_, lean_object* v___y_1489_, lean_object* v___y_1490_, lean_object* v___y_1491_, lean_object* v___y_1492_){
_start:
{
lean_object* v_res_1493_; 
{
struct lean_results_1 _res = l_Lean_Meta_withLocalDeclD___at___00Lean_Elab_ComputedFields_overrideCasesOn_spec__3___redArg(v_name_1484_, v_type_1485_, v_k_1486_, v___y_1487_, v___y_1488_, v___y_1489_, v___y_1490_, v___y_1491_);
v_res_1493_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1493_, 0, _res.v0);
}
lean_dec(v___y_1491_);
lean_dec_ref(v___y_1490_);
lean_dec(v___y_1489_);
lean_dec_ref(v___y_1488_);
lean_dec_ref(v___y_1487_);
return v_res_1493_;
}
}
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00Lean_Elab_ComputedFields_overrideCasesOn_spec__5(lean_object* v_a_1494_, lean_object* v_a_1495_){
_start:
{
if (!lean_is_scalar(v_a_1494_))
{
lean_object* v_head_1497_; lean_object* v_tail_1498_; lean_object* v___x_1500_; uint8_t v_isShared_1501_; uint8_t v_isSharedCheck_1507_; 
v_head_1497_ = lean_ctor_get(v_a_1494_, 0);
v_tail_1498_ = lean_ctor_get(v_a_1494_, 1);
v_isSharedCheck_1507_ = !lean_is_exclusive(v_a_1494_);
if (v_isSharedCheck_1507_ == 0)
{
v___x_1500_ = v_a_1494_;
v_isShared_1501_ = v_isSharedCheck_1507_;
goto v_resetjp_1499_;
}
else
{
lean_inc(v_tail_1498_);
lean_inc(v_head_1497_);
lean_dec(v_a_1494_);
v___x_1500_ = lean_box(0);
v_isShared_1501_ = v_isSharedCheck_1507_;
goto v_resetjp_1499_;
}
v_resetjp_1499_:
{
lean_object* v___x_1502_; lean_object* v___x_1504_; 
v___x_1502_ = l_Lean_mkLevelParam(v_head_1497_);
if (v_isShared_1501_ == 0)
{
lean_ctor_set(v___x_1500_, 1, v_a_1495_);
lean_ctor_set(v___x_1500_, 0, v___x_1502_);
v___x_1504_ = v___x_1500_;
goto v_reusejp_1503_;
}
else
{
lean_object* v_reuseFailAlloc_1506_; 
v_reuseFailAlloc_1506_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1506_, 0, v___x_1502_);
lean_ctor_set(v_reuseFailAlloc_1506_, 1, v_a_1495_);
v___x_1504_ = v_reuseFailAlloc_1506_;
goto v_reusejp_1503_;
}
v_reusejp_1503_:
{
v_a_1494_ = v_tail_1498_;
v_a_1495_ = v___x_1504_;
goto _start;
}
}
}
else
{
lean_object* v___x_1496_; 
v___x_1496_ = l_List_reverse___redArg(v_a_1495_);
return v___x_1496_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00Lean_Elab_ComputedFields_overrideCasesOn_spec__1___redArg(lean_object* v_a_1508_, lean_object* v_b_1509_){
_start:
{
lean_object* v_array_1510_; lean_object* v_start_1511_; lean_object* v_stop_1512_; lean_object* v___x_1514_; uint8_t v_isShared_1515_; uint8_t v_isSharedCheck_1525_; 
v_array_1510_ = lean_ctor_get(v_a_1508_, 0);
v_start_1511_ = lean_ctor_get(v_a_1508_, 1);
v_stop_1512_ = lean_ctor_get(v_a_1508_, 2);
v_isSharedCheck_1525_ = !lean_is_exclusive(v_a_1508_);
if (v_isSharedCheck_1525_ == 0)
{
v___x_1514_ = v_a_1508_;
v_isShared_1515_ = v_isSharedCheck_1525_;
goto v_resetjp_1513_;
}
else
{
lean_inc(v_stop_1512_);
lean_inc(v_start_1511_);
lean_inc(v_array_1510_);
lean_dec(v_a_1508_);
v___x_1514_ = lean_box(0);
v_isShared_1515_ = v_isSharedCheck_1525_;
goto v_resetjp_1513_;
}
v_resetjp_1513_:
{
uint8_t v___x_1516_; 
v___x_1516_ = lean_nat_dec_lt(v_start_1511_, v_stop_1512_);
if (v___x_1516_ == 0)
{
lean_del_object(v___x_1514_);
lean_dec(v_stop_1512_);
lean_dec(v_start_1511_);
lean_dec_ref(v_array_1510_);
return v_b_1509_;
}
else
{
lean_object* v___x_1517_; lean_object* v___x_1518_; lean_object* v___x_1520_; 
v___x_1517_ = lean_unsigned_to_nat(1u);
v___x_1518_ = lean_nat_add(v_start_1511_, v___x_1517_);
lean_inc_ref(v_array_1510_);
if (v_isShared_1515_ == 0)
{
lean_ctor_set(v___x_1514_, 1, v___x_1518_);
v___x_1520_ = v___x_1514_;
goto v_reusejp_1519_;
}
else
{
lean_object* v_reuseFailAlloc_1524_; 
v_reuseFailAlloc_1524_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_1524_, 0, v_array_1510_);
lean_ctor_set(v_reuseFailAlloc_1524_, 1, v___x_1518_);
lean_ctor_set(v_reuseFailAlloc_1524_, 2, v_stop_1512_);
v___x_1520_ = v_reuseFailAlloc_1524_;
goto v_reusejp_1519_;
}
v_reusejp_1519_:
{
lean_object* v___x_1521_; lean_object* v___x_1522_; 
v___x_1521_ = lean_array_fget(v_array_1510_, v_start_1511_);
lean_dec(v_start_1511_);
lean_dec_ref(v_array_1510_);
v___x_1522_ = lean_array_push(v_b_1509_, v___x_1521_);
v_a_1508_ = v___x_1520_;
v_b_1509_ = v___x_1522_;
goto _start;
}
}
}
}
}
LEAN_EXPORT struct lean_results_1 l_Array_zipWithMAux___at___00Lean_Elab_ComputedFields_overrideCasesOn_spec__4___lam__0(lean_object* v_b_1526_, lean_object* v_a_1527_, lean_object* v_constMotive_1528_, uint8_t v___x_1529_, lean_object* v_compFieldVars_1530_, lean_object* v_args_1531_, lean_object* v_x_1532_, lean_object* v___y_1533_, lean_object* v___y_1534_, lean_object* v___y_1535_, lean_object* v___y_1536_, lean_object* v___y_1537_){
_start:
{
lean_object* v___y_1539_; uint8_t v___y_1540_; 
{
struct lean_results_1 _res = l_Lean_Elab_ComputedFields_isScalarField(v_b_1526_, v___y_1536_, v___y_1537_);
v___y_1539_ = _res.v0;
v___y_1540_ = _res.v1;
}
if (v___y_1540_ == 0)
{
lean_object* v___x_1541_; lean_object* v___y_1542_; uint8_t v___y_1543_; 
v___x_1541_ = l_Lean_mkAppN(v_a_1527_, v_args_1531_);
{
struct lean_results_1 _res = l_Lean_Elab_ComputedFields_mkUnsafeCastTo(v_constMotive_1528_, v___x_1541_, v___y_1534_, v___y_1535_, v___y_1536_, v___y_1537_);
v___y_1542_ = _res.v0;
v___y_1543_ = _res.v1;
}
if (v___y_1543_ == 0)
{
lean_object* v___y_1545_; uint8_t v___x_1551_; 
v___x_1551_ = lean_unbox(v___y_1539_);
lean_dec(v___y_1539_);
if (v___x_1551_ == 0)
{
v___y_1545_ = v_compFieldVars_1530_;
goto v___jp_1544_;
}
else
{
lean_object* v___x_1552_; 
lean_dec_ref(v_compFieldVars_1530_);
v___x_1552_ = ((lean_object*)(l_Lean_Elab_ComputedFields_getComputedFieldValue___closed__4));
v___y_1545_ = v___x_1552_;
goto v___jp_1544_;
}
v___jp_1544_:
{
lean_object* v___x_1546_; uint8_t v___x_1547_; uint8_t v___x_1548_; lean_object* v___y_1549_; uint8_t v___y_1550_; 
v___x_1546_ = l_Array_append___redArg(v___y_1545_, v_args_1531_);
v___x_1547_ = 0;
v___x_1548_ = 1;
{
struct lean_results_1 _res = l_Lean_Meta_mkLambdaFVars(v___x_1546_, v___y_1542_, v___x_1547_, v___x_1529_, v___x_1547_, v___x_1529_, v___x_1548_, v___y_1534_, v___y_1535_, v___y_1536_, v___y_1537_);
v___y_1549_ = _res.v0;
v___y_1550_ = _res.v1;
}
lean_dec_ref(v___x_1546_);
struct lean_results_1 _res = {v___y_1549_, v___y_1550_};
return _res;
}
}
else
{
lean_dec(v___y_1539_);
lean_dec_ref(v_compFieldVars_1530_);
struct lean_results_1 _res = {v___y_1542_, v___y_1543_};
return _res;
}
}
else
{
uint8_t v_tag_1553_; 
lean_dec_ref(v_compFieldVars_1530_);
lean_dec_ref(v_constMotive_1528_);
lean_dec_ref(v_a_1527_);
v_tag_1553_ = 1;
struct lean_results_1 _res = {v___y_1539_, v_tag_1553_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Array_zipWithMAux___at___00Lean_Elab_ComputedFields_overrideCasesOn_spec__4___lam__0___boxed(lean_object* v_b_1554_, lean_object* v_a_1555_, lean_object* v_constMotive_1556_, lean_object* v___x_1557_, lean_object* v_compFieldVars_1558_, lean_object* v_args_1559_, lean_object* v_x_1560_, lean_object* v___y_1561_, lean_object* v___y_1562_, lean_object* v___y_1563_, lean_object* v___y_1564_, lean_object* v___y_1565_, lean_object* v___y_1566_){
_start:
{
uint8_t v___x_11617__boxed_1567_; lean_object* v_res_1568_; 
v___x_11617__boxed_1567_ = lean_unbox(v___x_1557_);
{
struct lean_results_1 _res = l_Array_zipWithMAux___at___00Lean_Elab_ComputedFields_overrideCasesOn_spec__4___lam__0(v_b_1554_, v_a_1555_, v_constMotive_1556_, v___x_11617__boxed_1567_, v_compFieldVars_1558_, v_args_1559_, v_x_1560_, v___y_1561_, v___y_1562_, v___y_1563_, v___y_1564_, v___y_1565_);
v_res_1568_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1568_, 0, _res.v0);
}
lean_dec(v___y_1565_);
lean_dec_ref(v___y_1564_);
lean_dec(v___y_1563_);
lean_dec_ref(v___y_1562_);
lean_dec_ref(v___y_1561_);
lean_dec_ref(v_x_1560_);
lean_dec_ref(v_args_1559_);
return v_res_1568_;
}
}
LEAN_EXPORT struct lean_results_1 l_Array_zipWithMAux___at___00Lean_Elab_ComputedFields_overrideCasesOn_spec__4(lean_object* v_constMotive_1569_, lean_object* v_compFieldVars_1570_, lean_object* v_as_1571_, lean_object* v_bs_1572_, lean_object* v_i_1573_, lean_object* v_cs_1574_, lean_object* v___y_1575_, lean_object* v___y_1576_, lean_object* v___y_1577_, lean_object* v___y_1578_, lean_object* v___y_1579_){
_start:
{
lean_object* v___x_1581_; uint8_t v___x_1582_; 
v___x_1581_ = lean_array_get_size(v_as_1571_);
v___x_1582_ = lean_nat_dec_lt(v_i_1573_, v___x_1581_);
if (v___x_1582_ == 0)
{
uint8_t v_tag_1583_; 
lean_dec(v_i_1573_);
lean_dec_ref(v_compFieldVars_1570_);
lean_dec_ref(v_constMotive_1569_);
v_tag_1583_ = 0;
struct lean_results_1 _res = {v_cs_1574_, v_tag_1583_};
return _res;
}
else
{
lean_object* v___x_1584_; uint8_t v___x_1585_; 
v___x_1584_ = lean_array_get_size(v_bs_1572_);
v___x_1585_ = lean_nat_dec_lt(v_i_1573_, v___x_1584_);
if (v___x_1585_ == 0)
{
uint8_t v_tag_1586_; 
lean_dec(v_i_1573_);
lean_dec_ref(v_compFieldVars_1570_);
lean_dec_ref(v_constMotive_1569_);
v_tag_1586_ = 0;
struct lean_results_1 _res = {v_cs_1574_, v_tag_1586_};
return _res;
}
else
{
lean_object* v_a_1587_; lean_object* v_b_1588_; lean_object* v___x_1589_; lean_object* v___f_1590_; lean_object* v___x_1591_; 
v_a_1587_ = lean_array_fget_borrowed(v_as_1571_, v_i_1573_);
v_b_1588_ = lean_array_fget_borrowed(v_bs_1572_, v_i_1573_);
v___x_1589_ = lean_box(v___x_1585_);
lean_inc_ref(v_compFieldVars_1570_);
lean_inc_ref(v_constMotive_1569_);
lean_inc_n(v_a_1587_, 2);
lean_inc(v_b_1588_);
v___f_1590_ = lean_alloc_closure((void*)(l_Array_zipWithMAux___at___00Lean_Elab_ComputedFields_overrideCasesOn_spec__4___lam__0___boxed), 13, 5);
lean_closure_set(v___f_1590_, 0, v_b_1588_);
lean_closure_set(v___f_1590_, 1, v_a_1587_);
lean_closure_set(v___f_1590_, 2, v_constMotive_1569_);
lean_closure_set(v___f_1590_, 3, v___x_1589_);
lean_closure_set(v___f_1590_, 4, v_compFieldVars_1570_);
v___x_1591_ = lean_infer_type(v_a_1587_, v___y_1576_, v___y_1577_, v___y_1578_, v___y_1579_);
if (lean_ptr_tag(v___x_1591_) == 0)
{
lean_object* v_a_1592_; uint8_t v___x_1593_; lean_object* v___y_1594_; uint8_t v___y_1595_; 
v_a_1592_ = lean_ctor_get(v___x_1591_, 0);
lean_inc(v_a_1592_);
lean_dec_ref_known(v___x_1591_, 1);
v___x_1593_ = 0;
{
struct lean_results_1 _res = l_Lean_Meta_forallTelescope___at___00Lean_Elab_ComputedFields_mkImplType_spec__0___redArg(v_a_1592_, v___f_1590_, v___x_1593_, v___y_1575_, v___y_1576_, v___y_1577_, v___y_1578_, v___y_1579_);
v___y_1594_ = _res.v0;
v___y_1595_ = _res.v1;
}
if (v___y_1595_ == 0)
{
lean_object* v___x_1596_; lean_object* v___x_1597_; lean_object* v___x_1598_; 
v___x_1596_ = lean_unsigned_to_nat(1u);
v___x_1597_ = lean_nat_add(v_i_1573_, v___x_1596_);
lean_dec(v_i_1573_);
v___x_1598_ = lean_array_push(v_cs_1574_, v___y_1594_);
v_i_1573_ = v___x_1597_;
v_cs_1574_ = v___x_1598_;
goto _start;
}
else
{
uint8_t v_tag_1601_; 
lean_dec_ref(v_cs_1574_);
lean_dec(v_i_1573_);
lean_dec_ref(v_compFieldVars_1570_);
lean_dec_ref(v_constMotive_1569_);
v_tag_1601_ = 1;
struct lean_results_1 _res = {v___y_1594_, v_tag_1601_};
return _res;
}
}
else
{
lean_object* v_a_1602_; uint8_t v_tag_1603_; 
lean_dec_ref(v___f_1590_);
lean_dec_ref(v_cs_1574_);
lean_dec(v_i_1573_);
lean_dec_ref(v_compFieldVars_1570_);
lean_dec_ref(v_constMotive_1569_);
v_a_1602_ = lean_ctor_get(v___x_1591_, 0);
lean_inc(v_a_1602_);
lean_dec_ref_known(v___x_1591_, 1);
v_tag_1603_ = 1;
struct lean_results_1 _res = {v_a_1602_, v_tag_1603_};
return _res;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Array_zipWithMAux___at___00Lean_Elab_ComputedFields_overrideCasesOn_spec__4___boxed(lean_object* v_constMotive_1604_, lean_object* v_compFieldVars_1605_, lean_object* v_as_1606_, lean_object* v_bs_1607_, lean_object* v_i_1608_, lean_object* v_cs_1609_, lean_object* v___y_1610_, lean_object* v___y_1611_, lean_object* v___y_1612_, lean_object* v___y_1613_, lean_object* v___y_1614_, lean_object* v___y_1615_){
_start:
{
lean_object* v_res_1616_; 
{
struct lean_results_1 _res = l_Array_zipWithMAux___at___00Lean_Elab_ComputedFields_overrideCasesOn_spec__4(v_constMotive_1604_, v_compFieldVars_1605_, v_as_1606_, v_bs_1607_, v_i_1608_, v_cs_1609_, v___y_1610_, v___y_1611_, v___y_1612_, v___y_1613_, v___y_1614_);
v_res_1616_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1616_, 0, _res.v0);
}
lean_dec(v___y_1614_);
lean_dec_ref(v___y_1613_);
lean_dec(v___y_1612_);
lean_dec_ref(v___y_1611_);
lean_dec_ref(v___y_1610_);
lean_dec_ref(v_bs_1607_);
lean_dec_ref(v_as_1606_);
return v_res_1616_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_ComputedFields_overrideCasesOn___lam__2(lean_object* v_numIndices_1620_, lean_object* v___x_1621_, lean_object* v___x_1622_, lean_object* v_lparams_1623_, lean_object* v_params_1624_, lean_object* v_ctors_1625_, lean_object* v_compFieldVars_1626_, lean_object* v_levelParams_1627_, lean_object* v_xs_1628_, lean_object* v_constMotive_1629_, lean_object* v___y_1630_, lean_object* v___y_1631_, lean_object* v___y_1632_, lean_object* v___y_1633_, lean_object* v___y_1634_){
_start:
{
lean_object* v___x_1636_; lean_object* v___x_1637_; lean_object* v___x_1638_; lean_object* v___x_1639_; lean_object* v___x_1640_; lean_object* v___x_1641_; lean_object* v___f_1642_; lean_object* v___x_1643_; lean_object* v_lower_1645_; lean_object* v_upper_1646_; lean_object* v___x_1679_; lean_object* v___x_1680_; lean_object* v___x_1681_; uint8_t v___x_1682_; 
v___x_1636_ = lean_unsigned_to_nat(1u);
v___x_1637_ = lean_nat_add(v_numIndices_1620_, v___x_1636_);
lean_inc(v___x_1637_);
lean_inc_ref(v_xs_1628_);
v___x_1638_ = l_Array_toSubarray___redArg(v_xs_1628_, v___x_1636_, v___x_1637_);
v___x_1639_ = lean_unsigned_to_nat(0u);
v___x_1640_ = ((lean_object*)(l_Lean_Elab_ComputedFields_getComputedFieldValue___closed__4));
v___x_1641_ = l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00Lean_Elab_ComputedFields_overrideCasesOn_spec__1___redArg(v___x_1638_, v___x_1640_);
lean_inc_ref(v_constMotive_1629_);
lean_inc_ref(v___x_1641_);
v___f_1642_ = lean_alloc_closure((void*)(l_Lean_Elab_ComputedFields_overrideCasesOn___lam__1___boxed), 10, 3);
lean_closure_set(v___f_1642_, 0, v___x_1636_);
lean_closure_set(v___f_1642_, 1, v___x_1641_);
lean_closure_set(v___f_1642_, 2, v_constMotive_1629_);
v___x_1643_ = lean_array_get_borrowed(v___x_1621_, v_xs_1628_, v___x_1637_);
lean_dec(v___x_1637_);
v___x_1679_ = lean_unsigned_to_nat(2u);
v___x_1680_ = lean_nat_add(v_numIndices_1620_, v___x_1679_);
v___x_1681_ = lean_array_get_size(v_xs_1628_);
v___x_1682_ = lean_nat_dec_le(v___x_1680_, v___x_1639_);
if (v___x_1682_ == 0)
{
v_lower_1645_ = v___x_1680_;
v_upper_1646_ = v___x_1681_;
goto v___jp_1644_;
}
else
{
lean_dec(v___x_1680_);
v_lower_1645_ = v___x_1639_;
v_upper_1646_ = v___x_1681_;
goto v___jp_1644_;
}
v___jp_1644_:
{
lean_object* v___x_1647_; lean_object* v___x_1648_; lean_object* v___x_1649_; lean_object* v___x_1650_; lean_object* v___x_1651_; lean_object* v___x_1652_; lean_object* v___y_1653_; uint8_t v___y_1654_; 
lean_inc_ref(v_xs_1628_);
v___x_1647_ = l_Array_toSubarray___redArg(v_xs_1628_, v_lower_1645_, v_upper_1646_);
v___x_1648_ = l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00Lean_Elab_ComputedFields_overrideCasesOn_spec__1___redArg(v___x_1647_, v___x_1640_);
lean_inc(v___x_1622_);
v___x_1649_ = l_Lean_mkConst(v___x_1622_, v_lparams_1623_);
lean_inc_ref(v_params_1624_);
v___x_1650_ = l_Array_append___redArg(v_params_1624_, v___x_1641_);
v___x_1651_ = l_Lean_mkAppN(v___x_1649_, v___x_1650_);
lean_dec_ref(v___x_1650_);
v___x_1652_ = ((lean_object*)(l_Lean_Elab_ComputedFields_overrideCasesOn___lam__2___closed__1));
lean_inc_ref(v___x_1651_);
{
struct lean_results_1 _res = l_Lean_Meta_withLocalDeclD___at___00Lean_Elab_ComputedFields_overrideCasesOn_spec__3___redArg(v___x_1652_, v___x_1651_, v___f_1642_, v___y_1630_, v___y_1631_, v___y_1632_, v___y_1633_, v___y_1634_);
v___y_1653_ = _res.v0;
v___y_1654_ = _res.v1;
}
if (v___y_1654_ == 0)
{
lean_object* v___y_1655_; uint8_t v___y_1656_; 
lean_inc(v___x_1643_);
{
struct lean_results_1 _res = l_Lean_Elab_ComputedFields_mkUnsafeCastTo(v___x_1651_, v___x_1643_, v___y_1631_, v___y_1632_, v___y_1633_, v___y_1634_);
v___y_1655_ = _res.v0;
v___y_1656_ = _res.v1;
}
if (v___y_1656_ == 0)
{
lean_object* v___x_1657_; lean_object* v___y_1658_; uint8_t v___y_1659_; 
v___x_1657_ = lean_array_mk(v_ctors_1625_);
{
struct lean_results_1 _res = l_Array_zipWithMAux___at___00Lean_Elab_ComputedFields_overrideCasesOn_spec__4(v_constMotive_1629_, v_compFieldVars_1626_, v___x_1648_, v___x_1657_, v___x_1639_, v___x_1640_, v___y_1630_, v___y_1631_, v___y_1632_, v___y_1633_, v___y_1634_);
v___y_1658_ = _res.v0;
v___y_1659_ = _res.v1;
}
lean_dec_ref(v___x_1657_);
lean_dec_ref(v___x_1648_);
if (v___y_1659_ == 0)
{
lean_object* v___x_1660_; lean_object* v___x_1661_; lean_object* v___x_1662_; lean_object* v___x_1663_; lean_object* v___x_1664_; lean_object* v___x_1665_; lean_object* v___x_1666_; lean_object* v___x_1667_; lean_object* v___x_1668_; lean_object* v___x_1669_; lean_object* v___x_1670_; lean_object* v___x_1671_; lean_object* v___x_1672_; uint8_t v___x_1673_; uint8_t v___x_1674_; uint8_t v___x_1675_; lean_object* v___y_1676_; uint8_t v___y_1677_; 
lean_inc_ref(v_params_1624_);
v___x_1660_ = l_Array_append___redArg(v_params_1624_, v_xs_1628_);
lean_dec_ref(v_xs_1628_);
v___x_1661_ = l_Lean_mkCasesOnName(v___x_1622_);
v___x_1662_ = lean_box(0);
v___x_1663_ = l_List_mapTR_loop___at___00Lean_Elab_ComputedFields_overrideCasesOn_spec__5(v_levelParams_1627_, v___x_1662_);
v___x_1664_ = l_Lean_mkConst(v___x_1661_, v___x_1663_);
v___x_1665_ = lean_mk_empty_array_with_capacity(v___x_1636_);
lean_inc_ref(v___x_1665_);
v___x_1666_ = lean_array_push(v___x_1665_, v___y_1653_);
v___x_1667_ = l_Array_append___redArg(v_params_1624_, v___x_1666_);
lean_dec_ref(v___x_1666_);
v___x_1668_ = l_Array_append___redArg(v___x_1667_, v___x_1641_);
lean_dec_ref(v___x_1641_);
v___x_1669_ = lean_array_push(v___x_1665_, v___y_1655_);
v___x_1670_ = l_Array_append___redArg(v___x_1668_, v___x_1669_);
lean_dec_ref(v___x_1669_);
v___x_1671_ = l_Array_append___redArg(v___x_1670_, v___y_1658_);
lean_dec(v___y_1658_);
v___x_1672_ = l_Lean_mkAppN(v___x_1664_, v___x_1671_);
lean_dec_ref(v___x_1671_);
v___x_1673_ = 0;
v___x_1674_ = 1;
v___x_1675_ = 1;
{
struct lean_results_1 _res = l_Lean_Meta_mkLambdaFVars(v___x_1660_, v___x_1672_, v___x_1673_, v___x_1674_, v___x_1673_, v___x_1674_, v___x_1675_, v___y_1631_, v___y_1632_, v___y_1633_, v___y_1634_);
v___y_1676_ = _res.v0;
v___y_1677_ = _res.v1;
}
lean_dec_ref(v___x_1660_);
struct lean_results_1 _res = {v___y_1676_, v___y_1677_};
return _res;
}
else
{
uint8_t v_tag_1678_; 
lean_dec(v___y_1655_);
lean_dec(v___y_1653_);
lean_dec_ref(v___x_1641_);
lean_dec_ref(v_xs_1628_);
lean_dec(v_levelParams_1627_);
lean_dec_ref(v_params_1624_);
lean_dec(v___x_1622_);
v_tag_1678_ = 1;
struct lean_results_1 _res = {v___y_1658_, v_tag_1678_};
return _res;
}
}
else
{
lean_dec(v___y_1653_);
lean_dec_ref(v___x_1648_);
lean_dec_ref(v___x_1641_);
lean_dec_ref(v_constMotive_1629_);
lean_dec_ref(v_xs_1628_);
lean_dec(v_levelParams_1627_);
lean_dec_ref(v_compFieldVars_1626_);
lean_dec(v_ctors_1625_);
lean_dec_ref(v_params_1624_);
lean_dec(v___x_1622_);
struct lean_results_1 _res = {v___y_1655_, v___y_1656_};
return _res;
}
}
else
{
lean_dec_ref(v___x_1651_);
lean_dec_ref(v___x_1648_);
lean_dec_ref(v___x_1641_);
lean_dec_ref(v_constMotive_1629_);
lean_dec_ref(v_xs_1628_);
lean_dec(v_levelParams_1627_);
lean_dec_ref(v_compFieldVars_1626_);
lean_dec(v_ctors_1625_);
lean_dec_ref(v_params_1624_);
lean_dec(v___x_1622_);
struct lean_results_1 _res = {v___y_1653_, v___y_1654_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_ComputedFields_overrideCasesOn___lam__2___boxed(lean_object* v_numIndices_1683_, lean_object* v___x_1684_, lean_object* v___x_1685_, lean_object* v_lparams_1686_, lean_object* v_params_1687_, lean_object* v_ctors_1688_, lean_object* v_compFieldVars_1689_, lean_object* v_levelParams_1690_, lean_object* v_xs_1691_, lean_object* v_constMotive_1692_, lean_object* v___y_1693_, lean_object* v___y_1694_, lean_object* v___y_1695_, lean_object* v___y_1696_, lean_object* v___y_1697_, lean_object* v___y_1698_){
_start:
{
lean_object* v_res_1699_; 
{
struct lean_results_1 _res = l_Lean_Elab_ComputedFields_overrideCasesOn___lam__2(v_numIndices_1683_, v___x_1684_, v___x_1685_, v_lparams_1686_, v_params_1687_, v_ctors_1688_, v_compFieldVars_1689_, v_levelParams_1690_, v_xs_1691_, v_constMotive_1692_, v___y_1693_, v___y_1694_, v___y_1695_, v___y_1696_, v___y_1697_);
v_res_1699_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1699_, 0, _res.v0);
}
lean_dec(v___y_1697_);
lean_dec_ref(v___y_1696_);
lean_dec(v___y_1695_);
lean_dec_ref(v___y_1694_);
lean_dec_ref(v___y_1693_);
lean_dec_ref(v___x_1684_);
lean_dec(v_numIndices_1683_);
return v_res_1699_;
}
}
static lean_object* _init_l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_setEnv___at___00Lean_setImplementedBy___at___00Lean_Elab_ComputedFields_overrideCasesOn_spec__6_spec__8_spec__9_spec__10___redArg___closed__0(void){
_start:
{
lean_object* v___x_1700_; lean_object* v___x_1701_; 
v___x_1700_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Elab_ComputedFields_0__Lean_Elab_ComputedFields_initFn_00___x40_Lean_Elab_ComputedFields_4242877025____hygCtx___hyg_2__spec__0_spec__0___closed__0, &l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Elab_ComputedFields_0__Lean_Elab_ComputedFields_initFn_00___x40_Lean_Elab_ComputedFields_4242877025____hygCtx___hyg_2__spec__0_spec__0___closed__0_once, _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Elab_ComputedFields_0__Lean_Elab_ComputedFields_initFn_00___x40_Lean_Elab_ComputedFields_4242877025____hygCtx___hyg_2__spec__0_spec__0___closed__0);
v___x_1701_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1701_, 0, v___x_1700_);
return v___x_1701_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_setEnv___at___00Lean_setImplementedBy___at___00Lean_Elab_ComputedFields_overrideCasesOn_spec__6_spec__8_spec__9_spec__10___redArg(){
_start:
{
lean_object* v___x_1703_; 
v___x_1703_ = lean_obj_once(&l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_setEnv___at___00Lean_setImplementedBy___at___00Lean_Elab_ComputedFields_overrideCasesOn_spec__6_spec__8_spec__9_spec__10___redArg___closed__0, &l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_setEnv___at___00Lean_setImplementedBy___at___00Lean_Elab_ComputedFields_overrideCasesOn_spec__6_spec__8_spec__9_spec__10___redArg___closed__0_once, _init_l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_setEnv___at___00Lean_setImplementedBy___at___00Lean_Elab_ComputedFields_overrideCasesOn_spec__6_spec__8_spec__9_spec__10___redArg___closed__0);
return v___x_1703_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_setEnv___at___00Lean_setImplementedBy___at___00Lean_Elab_ComputedFields_overrideCasesOn_spec__6_spec__8_spec__9_spec__10___redArg___boxed(lean_object* v___dummy_1704_){
_start:
{
lean_object* v_res_1705_; 
v_res_1705_ = l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_setEnv___at___00Lean_setImplementedBy___at___00Lean_Elab_ComputedFields_overrideCasesOn_spec__6_spec__8_spec__9_spec__10___redArg();
return v_res_1705_;
}
}
static lean_object* _init_l_Lean_PersistentHashMap_empty___at___00Lean_setEnv___at___00Lean_setImplementedBy___at___00Lean_Elab_ComputedFields_overrideCasesOn_spec__6_spec__8_spec__10___redArg___closed__0(void){
_start:
{
lean_object* v___x_1706_; lean_object* v___x_1707_; 
v___x_1706_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Elab_ComputedFields_0__Lean_Elab_ComputedFields_initFn_00___x40_Lean_Elab_ComputedFields_4242877025____hygCtx___hyg_2__spec__0_spec__0___closed__0, &l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Elab_ComputedFields_0__Lean_Elab_ComputedFields_initFn_00___x40_Lean_Elab_ComputedFields_4242877025____hygCtx___hyg_2__spec__0_spec__0___closed__0_once, _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Elab_ComputedFields_0__Lean_Elab_ComputedFields_initFn_00___x40_Lean_Elab_ComputedFields_4242877025____hygCtx___hyg_2__spec__0_spec__0___closed__0);
v___x_1707_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1707_, 0, v___x_1706_);
return v___x_1707_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_setEnv___at___00Lean_setImplementedBy___at___00Lean_Elab_ComputedFields_overrideCasesOn_spec__6_spec__8_spec__10___redArg(){
_start:
{
lean_object* v___x_1709_; 
v___x_1709_ = lean_obj_once(&l_Lean_PersistentHashMap_empty___at___00Lean_setEnv___at___00Lean_setImplementedBy___at___00Lean_Elab_ComputedFields_overrideCasesOn_spec__6_spec__8_spec__10___redArg___closed__0, &l_Lean_PersistentHashMap_empty___at___00Lean_setEnv___at___00Lean_setImplementedBy___at___00Lean_Elab_ComputedFields_overrideCasesOn_spec__6_spec__8_spec__10___redArg___closed__0_once, _init_l_Lean_PersistentHashMap_empty___at___00Lean_setEnv___at___00Lean_setImplementedBy___at___00Lean_Elab_ComputedFields_overrideCasesOn_spec__6_spec__8_spec__10___redArg___closed__0);
return v___x_1709_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_setEnv___at___00Lean_setImplementedBy___at___00Lean_Elab_ComputedFields_overrideCasesOn_spec__6_spec__8_spec__10___redArg___boxed(lean_object* v___dummy_1710_){
_start:
{
lean_object* v_res_1711_; 
v_res_1711_ = l_Lean_PersistentHashMap_empty___at___00Lean_setEnv___at___00Lean_setImplementedBy___at___00Lean_Elab_ComputedFields_overrideCasesOn_spec__6_spec__8_spec__10___redArg();
return v_res_1711_;
}
}
static lean_object* _init_l_Lean_setEnv___at___00Lean_setImplementedBy___at___00Lean_Elab_ComputedFields_overrideCasesOn_spec__6_spec__8___redArg___closed__0(void){
_start:
{
lean_object* v___x_1712_; lean_object* v___x_1713_; 
v___x_1712_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Elab_ComputedFields_0__Lean_Elab_ComputedFields_initFn_00___x40_Lean_Elab_ComputedFields_4242877025____hygCtx___hyg_2__spec__0_spec__0___closed__0, &l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Elab_ComputedFields_0__Lean_Elab_ComputedFields_initFn_00___x40_Lean_Elab_ComputedFields_4242877025____hygCtx___hyg_2__spec__0_spec__0___closed__0_once, _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Elab_ComputedFields_0__Lean_Elab_ComputedFields_initFn_00___x40_Lean_Elab_ComputedFields_4242877025____hygCtx___hyg_2__spec__0_spec__0___closed__0);
v___x_1713_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1713_, 0, v___x_1712_);
return v___x_1713_;
}
}
static lean_object* _init_l_Lean_setEnv___at___00Lean_setImplementedBy___at___00Lean_Elab_ComputedFields_overrideCasesOn_spec__6_spec__8___redArg___closed__1(void){
_start:
{
lean_object* v___x_1714_; lean_object* v___x_1715_; 
v___x_1714_ = lean_obj_once(&l_Lean_setEnv___at___00Lean_setImplementedBy___at___00Lean_Elab_ComputedFields_overrideCasesOn_spec__6_spec__8___redArg___closed__0, &l_Lean_setEnv___at___00Lean_setImplementedBy___at___00Lean_Elab_ComputedFields_overrideCasesOn_spec__6_spec__8___redArg___closed__0_once, _init_l_Lean_setEnv___at___00Lean_setImplementedBy___at___00Lean_Elab_ComputedFields_overrideCasesOn_spec__6_spec__8___redArg___closed__0);
v___x_1715_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1715_, 0, v___x_1714_);
lean_ctor_set(v___x_1715_, 1, v___x_1714_);
return v___x_1715_;
}
}
static lean_object* _init_l_Lean_setEnv___at___00Lean_setImplementedBy___at___00Lean_Elab_ComputedFields_overrideCasesOn_spec__6_spec__8___redArg___closed__2(void){
_start:
{
lean_object* v___x_1716_; 
v___x_1716_ = l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_setEnv___at___00Lean_setImplementedBy___at___00Lean_Elab_ComputedFields_overrideCasesOn_spec__6_spec__8_spec__9_spec__10___redArg();
return v___x_1716_;
}
}
static lean_object* _init_l_Lean_setEnv___at___00Lean_setImplementedBy___at___00Lean_Elab_ComputedFields_overrideCasesOn_spec__6_spec__8___redArg___closed__3(void){
_start:
{
lean_object* v___x_1717_; lean_object* v___x_1718_; 
v___x_1717_ = lean_obj_once(&l_Lean_setEnv___at___00Lean_setImplementedBy___at___00Lean_Elab_ComputedFields_overrideCasesOn_spec__6_spec__8___redArg___closed__0, &l_Lean_setEnv___at___00Lean_setImplementedBy___at___00Lean_Elab_ComputedFields_overrideCasesOn_spec__6_spec__8___redArg___closed__0_once, _init_l_Lean_setEnv___at___00Lean_setImplementedBy___at___00Lean_Elab_ComputedFields_overrideCasesOn_spec__6_spec__8___redArg___closed__0);
v___x_1718_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1718_, 0, v___x_1717_);
lean_ctor_set(v___x_1718_, 1, v___x_1717_);
return v___x_1718_;
}
}
static lean_object* _init_l_Lean_setEnv___at___00Lean_setImplementedBy___at___00Lean_Elab_ComputedFields_overrideCasesOn_spec__6_spec__8___redArg___closed__4(void){
_start:
{
lean_object* v___x_1719_; lean_object* v___x_1720_; lean_object* v___x_1721_; 
v___x_1719_ = lean_unsigned_to_nat(0u);
v___x_1720_ = lean_obj_once(&l_Lean_setEnv___at___00Lean_setImplementedBy___at___00Lean_Elab_ComputedFields_overrideCasesOn_spec__6_spec__8___redArg___closed__0, &l_Lean_setEnv___at___00Lean_setImplementedBy___at___00Lean_Elab_ComputedFields_overrideCasesOn_spec__6_spec__8___redArg___closed__0_once, _init_l_Lean_setEnv___at___00Lean_setImplementedBy___at___00Lean_Elab_ComputedFields_overrideCasesOn_spec__6_spec__8___redArg___closed__0);
v___x_1721_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_1721_, 0, v___x_1720_);
lean_ctor_set(v___x_1721_, 1, v___x_1720_);
lean_ctor_set(v___x_1721_, 2, v___x_1719_);
return v___x_1721_;
}
}
static lean_object* _init_l_Lean_setEnv___at___00Lean_setImplementedBy___at___00Lean_Elab_ComputedFields_overrideCasesOn_spec__6_spec__8___redArg___closed__5(void){
_start:
{
lean_object* v___x_1722_; 
v___x_1722_ = l_Lean_PersistentHashMap_empty___at___00Lean_setEnv___at___00Lean_setImplementedBy___at___00Lean_Elab_ComputedFields_overrideCasesOn_spec__6_spec__8_spec__10___redArg();
return v___x_1722_;
}
}
static lean_object* _init_l_Lean_setEnv___at___00Lean_setImplementedBy___at___00Lean_Elab_ComputedFields_overrideCasesOn_spec__6_spec__8___redArg___closed__6(void){
_start:
{
lean_object* v___x_1723_; lean_object* v___x_1724_; 
v___x_1723_ = lean_obj_once(&l_Lean_setEnv___at___00Lean_setImplementedBy___at___00Lean_Elab_ComputedFields_overrideCasesOn_spec__6_spec__8___redArg___closed__5, &l_Lean_setEnv___at___00Lean_setImplementedBy___at___00Lean_Elab_ComputedFields_overrideCasesOn_spec__6_spec__8___redArg___closed__5_once, _init_l_Lean_setEnv___at___00Lean_setImplementedBy___at___00Lean_Elab_ComputedFields_overrideCasesOn_spec__6_spec__8___redArg___closed__5);
v___x_1724_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1724_, 0, v___x_1723_);
lean_ctor_set(v___x_1724_, 1, v___x_1723_);
return v___x_1724_;
}
}
static lean_object* _init_l_Lean_setEnv___at___00Lean_setImplementedBy___at___00Lean_Elab_ComputedFields_overrideCasesOn_spec__6_spec__8___redArg___closed__7(void){
_start:
{
lean_object* v___x_1725_; lean_object* v___x_1726_; lean_object* v___x_1727_; lean_object* v___x_1728_; lean_object* v___x_1729_; lean_object* v___x_1730_; lean_object* v___x_1731_; 
v___x_1725_ = lean_obj_once(&l_Lean_setEnv___at___00Lean_setImplementedBy___at___00Lean_Elab_ComputedFields_overrideCasesOn_spec__6_spec__8___redArg___closed__5, &l_Lean_setEnv___at___00Lean_setImplementedBy___at___00Lean_Elab_ComputedFields_overrideCasesOn_spec__6_spec__8___redArg___closed__5_once, _init_l_Lean_setEnv___at___00Lean_setImplementedBy___at___00Lean_Elab_ComputedFields_overrideCasesOn_spec__6_spec__8___redArg___closed__5);
v___x_1726_ = lean_obj_once(&l_Lean_setEnv___at___00Lean_setImplementedBy___at___00Lean_Elab_ComputedFields_overrideCasesOn_spec__6_spec__8___redArg___closed__6, &l_Lean_setEnv___at___00Lean_setImplementedBy___at___00Lean_Elab_ComputedFields_overrideCasesOn_spec__6_spec__8___redArg___closed__6_once, _init_l_Lean_setEnv___at___00Lean_setImplementedBy___at___00Lean_Elab_ComputedFields_overrideCasesOn_spec__6_spec__8___redArg___closed__6);
v___x_1727_ = lean_obj_once(&l_Lean_setEnv___at___00Lean_setImplementedBy___at___00Lean_Elab_ComputedFields_overrideCasesOn_spec__6_spec__8___redArg___closed__4, &l_Lean_setEnv___at___00Lean_setImplementedBy___at___00Lean_Elab_ComputedFields_overrideCasesOn_spec__6_spec__8___redArg___closed__4_once, _init_l_Lean_setEnv___at___00Lean_setImplementedBy___at___00Lean_Elab_ComputedFields_overrideCasesOn_spec__6_spec__8___redArg___closed__4);
v___x_1728_ = lean_obj_once(&l_Lean_setEnv___at___00Lean_setImplementedBy___at___00Lean_Elab_ComputedFields_overrideCasesOn_spec__6_spec__8___redArg___closed__3, &l_Lean_setEnv___at___00Lean_setImplementedBy___at___00Lean_Elab_ComputedFields_overrideCasesOn_spec__6_spec__8___redArg___closed__3_once, _init_l_Lean_setEnv___at___00Lean_setImplementedBy___at___00Lean_Elab_ComputedFields_overrideCasesOn_spec__6_spec__8___redArg___closed__3);
v___x_1729_ = lean_obj_once(&l_Lean_setEnv___at___00Lean_setImplementedBy___at___00Lean_Elab_ComputedFields_overrideCasesOn_spec__6_spec__8___redArg___closed__0, &l_Lean_setEnv___at___00Lean_setImplementedBy___at___00Lean_Elab_ComputedFields_overrideCasesOn_spec__6_spec__8___redArg___closed__0_once, _init_l_Lean_setEnv___at___00Lean_setImplementedBy___at___00Lean_Elab_ComputedFields_overrideCasesOn_spec__6_spec__8___redArg___closed__0);
v___x_1730_ = lean_obj_once(&l_Lean_setEnv___at___00Lean_setImplementedBy___at___00Lean_Elab_ComputedFields_overrideCasesOn_spec__6_spec__8___redArg___closed__2, &l_Lean_setEnv___at___00Lean_setImplementedBy___at___00Lean_Elab_ComputedFields_overrideCasesOn_spec__6_spec__8___redArg___closed__2_once, _init_l_Lean_setEnv___at___00Lean_setImplementedBy___at___00Lean_Elab_ComputedFields_overrideCasesOn_spec__6_spec__8___redArg___closed__2);
v___x_1731_ = lean_alloc_ctor(0, 9, 0);
lean_ctor_set(v___x_1731_, 0, v___x_1730_);
lean_ctor_set(v___x_1731_, 1, v___x_1729_);
lean_ctor_set(v___x_1731_, 2, v___x_1728_);
lean_ctor_set(v___x_1731_, 3, v___x_1729_);
lean_ctor_set(v___x_1731_, 4, v___x_1729_);
lean_ctor_set(v___x_1731_, 5, v___x_1729_);
lean_ctor_set(v___x_1731_, 6, v___x_1727_);
lean_ctor_set(v___x_1731_, 7, v___x_1726_);
lean_ctor_set(v___x_1731_, 8, v___x_1725_);
return v___x_1731_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_setEnv___at___00Lean_setImplementedBy___at___00Lean_Elab_ComputedFields_overrideCasesOn_spec__6_spec__8___redArg(lean_object* v_env_1732_, lean_object* v___y_1733_, lean_object* v___y_1734_){
_start:
{
lean_object* v___x_1736_; lean_object* v_nextMacroScope_1737_; lean_object* v_ngen_1738_; lean_object* v_auxDeclNGen_1739_; lean_object* v_traceState_1740_; lean_object* v_recordedDeps_1741_; lean_object* v_messages_1742_; lean_object* v_infoState_1743_; lean_object* v_snapshotTasks_1744_; lean_object* v___x_1746_; uint8_t v_isShared_1747_; uint8_t v_isSharedCheck_1770_; 
v___x_1736_ = lean_st_ref_take(v___y_1734_);
v_nextMacroScope_1737_ = lean_ctor_get(v___x_1736_, 1);
v_ngen_1738_ = lean_ctor_get(v___x_1736_, 2);
v_auxDeclNGen_1739_ = lean_ctor_get(v___x_1736_, 3);
v_traceState_1740_ = lean_ctor_get(v___x_1736_, 4);
v_recordedDeps_1741_ = lean_ctor_get(v___x_1736_, 6);
v_messages_1742_ = lean_ctor_get(v___x_1736_, 7);
v_infoState_1743_ = lean_ctor_get(v___x_1736_, 8);
v_snapshotTasks_1744_ = lean_ctor_get(v___x_1736_, 9);
v_isSharedCheck_1770_ = !lean_is_exclusive(v___x_1736_);
if (v_isSharedCheck_1770_ == 0)
{
lean_object* v_unused_1771_; lean_object* v_unused_1772_; 
v_unused_1771_ = lean_ctor_get(v___x_1736_, 5);
lean_dec(v_unused_1771_);
v_unused_1772_ = lean_ctor_get(v___x_1736_, 0);
lean_dec(v_unused_1772_);
v___x_1746_ = v___x_1736_;
v_isShared_1747_ = v_isSharedCheck_1770_;
goto v_resetjp_1745_;
}
else
{
lean_inc(v_snapshotTasks_1744_);
lean_inc(v_infoState_1743_);
lean_inc(v_messages_1742_);
lean_inc(v_recordedDeps_1741_);
lean_inc(v_traceState_1740_);
lean_inc(v_auxDeclNGen_1739_);
lean_inc(v_ngen_1738_);
lean_inc(v_nextMacroScope_1737_);
lean_dec(v___x_1736_);
v___x_1746_ = lean_box(0);
v_isShared_1747_ = v_isSharedCheck_1770_;
goto v_resetjp_1745_;
}
v_resetjp_1745_:
{
lean_object* v___x_1748_; lean_object* v___x_1750_; 
v___x_1748_ = lean_obj_once(&l_Lean_setEnv___at___00Lean_setImplementedBy___at___00Lean_Elab_ComputedFields_overrideCasesOn_spec__6_spec__8___redArg___closed__1, &l_Lean_setEnv___at___00Lean_setImplementedBy___at___00Lean_Elab_ComputedFields_overrideCasesOn_spec__6_spec__8___redArg___closed__1_once, _init_l_Lean_setEnv___at___00Lean_setImplementedBy___at___00Lean_Elab_ComputedFields_overrideCasesOn_spec__6_spec__8___redArg___closed__1);
if (v_isShared_1747_ == 0)
{
lean_ctor_set(v___x_1746_, 5, v___x_1748_);
lean_ctor_set(v___x_1746_, 0, v_env_1732_);
v___x_1750_ = v___x_1746_;
goto v_reusejp_1749_;
}
else
{
lean_object* v_reuseFailAlloc_1769_; 
v_reuseFailAlloc_1769_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_1769_, 0, v_env_1732_);
lean_ctor_set(v_reuseFailAlloc_1769_, 1, v_nextMacroScope_1737_);
lean_ctor_set(v_reuseFailAlloc_1769_, 2, v_ngen_1738_);
lean_ctor_set(v_reuseFailAlloc_1769_, 3, v_auxDeclNGen_1739_);
lean_ctor_set(v_reuseFailAlloc_1769_, 4, v_traceState_1740_);
lean_ctor_set(v_reuseFailAlloc_1769_, 5, v___x_1748_);
lean_ctor_set(v_reuseFailAlloc_1769_, 6, v_recordedDeps_1741_);
lean_ctor_set(v_reuseFailAlloc_1769_, 7, v_messages_1742_);
lean_ctor_set(v_reuseFailAlloc_1769_, 8, v_infoState_1743_);
lean_ctor_set(v_reuseFailAlloc_1769_, 9, v_snapshotTasks_1744_);
v___x_1750_ = v_reuseFailAlloc_1769_;
goto v_reusejp_1749_;
}
v_reusejp_1749_:
{
lean_object* v___x_1751_; lean_object* v___x_1752_; lean_object* v_mctx_1753_; lean_object* v_zetaDeltaFVarIds_1754_; lean_object* v_postponed_1755_; lean_object* v_diag_1756_; lean_object* v___x_1758_; uint8_t v_isShared_1759_; uint8_t v_isSharedCheck_1767_; 
v___x_1751_ = lean_st_ref_put(v___y_1734_, v___x_1750_);
v___x_1752_ = lean_st_ref_take(v___y_1733_);
v_mctx_1753_ = lean_ctor_get(v___x_1752_, 0);
v_zetaDeltaFVarIds_1754_ = lean_ctor_get(v___x_1752_, 2);
v_postponed_1755_ = lean_ctor_get(v___x_1752_, 3);
v_diag_1756_ = lean_ctor_get(v___x_1752_, 4);
v_isSharedCheck_1767_ = !lean_is_exclusive(v___x_1752_);
if (v_isSharedCheck_1767_ == 0)
{
lean_object* v_unused_1768_; 
v_unused_1768_ = lean_ctor_get(v___x_1752_, 1);
lean_dec(v_unused_1768_);
v___x_1758_ = v___x_1752_;
v_isShared_1759_ = v_isSharedCheck_1767_;
goto v_resetjp_1757_;
}
else
{
lean_inc(v_diag_1756_);
lean_inc(v_postponed_1755_);
lean_inc(v_zetaDeltaFVarIds_1754_);
lean_inc(v_mctx_1753_);
lean_dec(v___x_1752_);
v___x_1758_ = lean_box(0);
v_isShared_1759_ = v_isSharedCheck_1767_;
goto v_resetjp_1757_;
}
v_resetjp_1757_:
{
lean_object* v___x_1760_; lean_object* v___x_1761_; lean_object* v___x_1763_; 
v___x_1760_ = lean_box(0);
v___x_1761_ = lean_obj_once(&l_Lean_setEnv___at___00Lean_setImplementedBy___at___00Lean_Elab_ComputedFields_overrideCasesOn_spec__6_spec__8___redArg___closed__7, &l_Lean_setEnv___at___00Lean_setImplementedBy___at___00Lean_Elab_ComputedFields_overrideCasesOn_spec__6_spec__8___redArg___closed__7_once, _init_l_Lean_setEnv___at___00Lean_setImplementedBy___at___00Lean_Elab_ComputedFields_overrideCasesOn_spec__6_spec__8___redArg___closed__7);
if (v_isShared_1759_ == 0)
{
lean_ctor_set(v___x_1758_, 1, v___x_1761_);
v___x_1763_ = v___x_1758_;
goto v_reusejp_1762_;
}
else
{
lean_object* v_reuseFailAlloc_1766_; 
v_reuseFailAlloc_1766_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1766_, 0, v_mctx_1753_);
lean_ctor_set(v_reuseFailAlloc_1766_, 1, v___x_1761_);
lean_ctor_set(v_reuseFailAlloc_1766_, 2, v_zetaDeltaFVarIds_1754_);
lean_ctor_set(v_reuseFailAlloc_1766_, 3, v_postponed_1755_);
lean_ctor_set(v_reuseFailAlloc_1766_, 4, v_diag_1756_);
v___x_1763_ = v_reuseFailAlloc_1766_;
goto v_reusejp_1762_;
}
v_reusejp_1762_:
{
lean_object* v___x_1764_; uint8_t v_tag_1765_; 
v___x_1764_ = lean_st_ref_put(v___y_1733_, v___x_1763_);
v_tag_1765_ = 0;
struct lean_results_1 _res = {v___x_1760_, v_tag_1765_};
return _res;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_setEnv___at___00Lean_setImplementedBy___at___00Lean_Elab_ComputedFields_overrideCasesOn_spec__6_spec__8___redArg___boxed(lean_object* v_env_1773_, lean_object* v___y_1774_, lean_object* v___y_1775_, lean_object* v___y_1776_){
_start:
{
lean_object* v_res_1777_; 
{
struct lean_results_1 _res = l_Lean_setEnv___at___00Lean_setImplementedBy___at___00Lean_Elab_ComputedFields_overrideCasesOn_spec__6_spec__8___redArg(v_env_1773_, v___y_1774_, v___y_1775_);
v_res_1777_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1777_, 0, _res.v0);
}
lean_dec(v___y_1775_);
lean_dec(v___y_1774_);
return v_res_1777_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_setImplementedBy___at___00Lean_Elab_ComputedFields_overrideCasesOn_spec__6(lean_object* v_declName_1778_, lean_object* v_impName_1779_, lean_object* v___y_1780_, lean_object* v___y_1781_, lean_object* v___y_1782_, lean_object* v___y_1783_, lean_object* v___y_1784_){
_start:
{
lean_object* v___x_1786_; lean_object* v_env_1787_; lean_object* v___y_1788_; uint8_t v___y_1789_; 
v___x_1786_ = lean_st_ref_get(v___y_1784_);
v_env_1787_ = lean_ctor_get(v___x_1786_, 0);
lean_inc_ref(v_env_1787_);
lean_dec(v___x_1786_);
{
struct lean_results_1 _res = l_Lean_Compiler_setImplementedBy(v_env_1787_, v_declName_1778_, v_impName_1779_);
v___y_1788_ = _res.v0;
v___y_1789_ = _res.v1;
}
if (v___y_1789_ == 0)
{
lean_object* v___x_1790_; lean_object* v___x_1791_; 
v___x_1790_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_1790_, 0, v___y_1788_);
v___x_1791_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1791_, 0, v___x_1790_);
return l_Lean_throwError___at___00Lean_Elab_ComputedFields_validateComputedFields_spec__1___redArg(v___x_1791_, v___y_1781_, v___y_1782_, v___y_1783_, v___y_1784_);
}
else
{
return l_Lean_setEnv___at___00Lean_setImplementedBy___at___00Lean_Elab_ComputedFields_overrideCasesOn_spec__6_spec__8___redArg(v___y_1788_, v___y_1782_, v___y_1784_);
}
}
}
LEAN_EXPORT lean_object* l_Lean_setImplementedBy___at___00Lean_Elab_ComputedFields_overrideCasesOn_spec__6___boxed(lean_object* v_declName_1796_, lean_object* v_impName_1797_, lean_object* v___y_1798_, lean_object* v___y_1799_, lean_object* v___y_1800_, lean_object* v___y_1801_, lean_object* v___y_1802_, lean_object* v___y_1803_){
_start:
{
lean_object* v_res_1804_; 
{
struct lean_results_1 _res = l_Lean_setImplementedBy___at___00Lean_Elab_ComputedFields_overrideCasesOn_spec__6(v_declName_1796_, v_impName_1797_, v___y_1798_, v___y_1799_, v___y_1800_, v___y_1801_, v___y_1802_);
v_res_1804_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1804_, 0, _res.v0);
}
lean_dec(v___y_1802_);
lean_dec_ref(v___y_1801_);
lean_dec(v___y_1800_);
lean_dec_ref(v___y_1799_);
lean_dec_ref(v___y_1798_);
return v_res_1804_;
}
}
LEAN_EXPORT struct lean_results_1 l_panic___at___00Lean_getConstInfoDefn___at___00Lean_Elab_ComputedFields_overrideCasesOn_spec__0_spec__0(lean_object* v_msg_1805_, lean_object* v___y_1806_, lean_object* v___y_1807_, lean_object* v___y_1808_, lean_object* v___y_1809_, lean_object* v___y_1810_){
_start:
{
lean_object* v___x_1812_; lean_object* v___x_1813_; lean_object* v_toApplicative_1814_; lean_object* v___x_1816_; uint8_t v_isShared_1817_; uint8_t v_isSharedCheck_1876_; 
v___x_1812_ = lean_obj_once(&l_panic___at___00Lean_getConstInfoCtor___at___00Lean_Elab_ComputedFields_isScalarField_spec__0_spec__0___closed__0, &l_panic___at___00Lean_getConstInfoCtor___at___00Lean_Elab_ComputedFields_isScalarField_spec__0_spec__0___closed__0_once, _init_l_panic___at___00Lean_getConstInfoCtor___at___00Lean_Elab_ComputedFields_isScalarField_spec__0_spec__0___closed__0);
v___x_1813_ = l_StateRefT_x27_instMonad___redArg(v___x_1812_);
v_toApplicative_1814_ = lean_ctor_get(v___x_1813_, 0);
v_isSharedCheck_1876_ = !lean_is_exclusive(v___x_1813_);
if (v_isSharedCheck_1876_ == 0)
{
lean_object* v_unused_1877_; 
v_unused_1877_ = lean_ctor_get(v___x_1813_, 1);
lean_dec(v_unused_1877_);
v___x_1816_ = v___x_1813_;
v_isShared_1817_ = v_isSharedCheck_1876_;
goto v_resetjp_1815_;
}
else
{
lean_inc(v_toApplicative_1814_);
lean_dec(v___x_1813_);
v___x_1816_ = lean_box(0);
v_isShared_1817_ = v_isSharedCheck_1876_;
goto v_resetjp_1815_;
}
v_resetjp_1815_:
{
lean_object* v_toFunctor_1818_; lean_object* v_toSeq_1819_; lean_object* v_toSeqLeft_1820_; lean_object* v_toSeqRight_1821_; lean_object* v___x_1823_; uint8_t v_isShared_1824_; uint8_t v_isSharedCheck_1874_; 
v_toFunctor_1818_ = lean_ctor_get(v_toApplicative_1814_, 0);
v_toSeq_1819_ = lean_ctor_get(v_toApplicative_1814_, 2);
v_toSeqLeft_1820_ = lean_ctor_get(v_toApplicative_1814_, 3);
v_toSeqRight_1821_ = lean_ctor_get(v_toApplicative_1814_, 4);
v_isSharedCheck_1874_ = !lean_is_exclusive(v_toApplicative_1814_);
if (v_isSharedCheck_1874_ == 0)
{
lean_object* v_unused_1875_; 
v_unused_1875_ = lean_ctor_get(v_toApplicative_1814_, 1);
lean_dec(v_unused_1875_);
v___x_1823_ = v_toApplicative_1814_;
v_isShared_1824_ = v_isSharedCheck_1874_;
goto v_resetjp_1822_;
}
else
{
lean_inc(v_toSeqRight_1821_);
lean_inc(v_toSeqLeft_1820_);
lean_inc(v_toSeq_1819_);
lean_inc(v_toFunctor_1818_);
lean_dec(v_toApplicative_1814_);
v___x_1823_ = lean_box(0);
v_isShared_1824_ = v_isSharedCheck_1874_;
goto v_resetjp_1822_;
}
v_resetjp_1822_:
{
lean_object* v___f_1825_; lean_object* v___f_1826_; lean_object* v___f_1827_; lean_object* v___f_1828_; lean_object* v___x_1829_; lean_object* v___f_1830_; lean_object* v___f_1831_; lean_object* v___f_1832_; lean_object* v___x_1834_; 
v___f_1825_ = ((lean_object*)(l_panic___at___00Lean_getConstInfoCtor___at___00Lean_Elab_ComputedFields_isScalarField_spec__0_spec__0___closed__1));
v___f_1826_ = ((lean_object*)(l_panic___at___00Lean_getConstInfoCtor___at___00Lean_Elab_ComputedFields_isScalarField_spec__0_spec__0___closed__2));
lean_inc_ref(v_toFunctor_1818_);
v___f_1827_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__0), 6, 1);
lean_closure_set(v___f_1827_, 0, v_toFunctor_1818_);
v___f_1828_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_1828_, 0, v_toFunctor_1818_);
v___x_1829_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1829_, 0, v___f_1827_);
lean_ctor_set(v___x_1829_, 1, v___f_1828_);
v___f_1830_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_1830_, 0, v_toSeqRight_1821_);
v___f_1831_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__3), 6, 1);
lean_closure_set(v___f_1831_, 0, v_toSeqLeft_1820_);
v___f_1832_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__4), 6, 1);
lean_closure_set(v___f_1832_, 0, v_toSeq_1819_);
if (v_isShared_1824_ == 0)
{
lean_ctor_set(v___x_1823_, 4, v___f_1830_);
lean_ctor_set(v___x_1823_, 3, v___f_1831_);
lean_ctor_set(v___x_1823_, 2, v___f_1832_);
lean_ctor_set(v___x_1823_, 1, v___f_1825_);
lean_ctor_set(v___x_1823_, 0, v___x_1829_);
v___x_1834_ = v___x_1823_;
goto v_reusejp_1833_;
}
else
{
lean_object* v_reuseFailAlloc_1873_; 
v_reuseFailAlloc_1873_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1873_, 0, v___x_1829_);
lean_ctor_set(v_reuseFailAlloc_1873_, 1, v___f_1825_);
lean_ctor_set(v_reuseFailAlloc_1873_, 2, v___f_1832_);
lean_ctor_set(v_reuseFailAlloc_1873_, 3, v___f_1831_);
lean_ctor_set(v_reuseFailAlloc_1873_, 4, v___f_1830_);
v___x_1834_ = v_reuseFailAlloc_1873_;
goto v_reusejp_1833_;
}
v_reusejp_1833_:
{
lean_object* v___x_1836_; 
if (v_isShared_1817_ == 0)
{
lean_ctor_set(v___x_1816_, 1, v___f_1826_);
lean_ctor_set(v___x_1816_, 0, v___x_1834_);
v___x_1836_ = v___x_1816_;
goto v_reusejp_1835_;
}
else
{
lean_object* v_reuseFailAlloc_1872_; 
v_reuseFailAlloc_1872_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1872_, 0, v___x_1834_);
lean_ctor_set(v_reuseFailAlloc_1872_, 1, v___f_1826_);
v___x_1836_ = v_reuseFailAlloc_1872_;
goto v_reusejp_1835_;
}
v_reusejp_1835_:
{
lean_object* v___x_1837_; lean_object* v_toApplicative_1838_; lean_object* v___x_1840_; uint8_t v_isShared_1841_; uint8_t v_isSharedCheck_1870_; 
v___x_1837_ = l_StateRefT_x27_instMonad___redArg(v___x_1836_);
v_toApplicative_1838_ = lean_ctor_get(v___x_1837_, 0);
v_isSharedCheck_1870_ = !lean_is_exclusive(v___x_1837_);
if (v_isSharedCheck_1870_ == 0)
{
lean_object* v_unused_1871_; 
v_unused_1871_ = lean_ctor_get(v___x_1837_, 1);
lean_dec(v_unused_1871_);
v___x_1840_ = v___x_1837_;
v_isShared_1841_ = v_isSharedCheck_1870_;
goto v_resetjp_1839_;
}
else
{
lean_inc(v_toApplicative_1838_);
lean_dec(v___x_1837_);
v___x_1840_ = lean_box(0);
v_isShared_1841_ = v_isSharedCheck_1870_;
goto v_resetjp_1839_;
}
v_resetjp_1839_:
{
lean_object* v_toFunctor_1842_; lean_object* v_toSeq_1843_; lean_object* v_toSeqLeft_1844_; lean_object* v_toSeqRight_1845_; lean_object* v___x_1847_; uint8_t v_isShared_1848_; uint8_t v_isSharedCheck_1868_; 
v_toFunctor_1842_ = lean_ctor_get(v_toApplicative_1838_, 0);
v_toSeq_1843_ = lean_ctor_get(v_toApplicative_1838_, 2);
v_toSeqLeft_1844_ = lean_ctor_get(v_toApplicative_1838_, 3);
v_toSeqRight_1845_ = lean_ctor_get(v_toApplicative_1838_, 4);
v_isSharedCheck_1868_ = !lean_is_exclusive(v_toApplicative_1838_);
if (v_isSharedCheck_1868_ == 0)
{
lean_object* v_unused_1869_; 
v_unused_1869_ = lean_ctor_get(v_toApplicative_1838_, 1);
lean_dec(v_unused_1869_);
v___x_1847_ = v_toApplicative_1838_;
v_isShared_1848_ = v_isSharedCheck_1868_;
goto v_resetjp_1846_;
}
else
{
lean_inc(v_toSeqRight_1845_);
lean_inc(v_toSeqLeft_1844_);
lean_inc(v_toSeq_1843_);
lean_inc(v_toFunctor_1842_);
lean_dec(v_toApplicative_1838_);
v___x_1847_ = lean_box(0);
v_isShared_1848_ = v_isSharedCheck_1868_;
goto v_resetjp_1846_;
}
v_resetjp_1846_:
{
lean_object* v___f_1849_; lean_object* v___f_1850_; lean_object* v___f_1851_; lean_object* v___f_1852_; lean_object* v___x_1853_; lean_object* v___f_1854_; lean_object* v___f_1855_; lean_object* v___f_1856_; lean_object* v___x_1858_; 
v___f_1849_ = ((lean_object*)(l_panic___at___00Lean_getConstInfoCtor___at___00Lean_Elab_ComputedFields_getComputedFieldValue_spec__2_spec__4___closed__0));
v___f_1850_ = ((lean_object*)(l_panic___at___00Lean_getConstInfoCtor___at___00Lean_Elab_ComputedFields_getComputedFieldValue_spec__2_spec__4___closed__1));
lean_inc_ref(v_toFunctor_1842_);
v___f_1851_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__0), 6, 1);
lean_closure_set(v___f_1851_, 0, v_toFunctor_1842_);
v___f_1852_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_1852_, 0, v_toFunctor_1842_);
v___x_1853_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1853_, 0, v___f_1851_);
lean_ctor_set(v___x_1853_, 1, v___f_1852_);
v___f_1854_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_1854_, 0, v_toSeqRight_1845_);
v___f_1855_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__3), 6, 1);
lean_closure_set(v___f_1855_, 0, v_toSeqLeft_1844_);
v___f_1856_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__4), 6, 1);
lean_closure_set(v___f_1856_, 0, v_toSeq_1843_);
if (v_isShared_1848_ == 0)
{
lean_ctor_set(v___x_1847_, 4, v___f_1854_);
lean_ctor_set(v___x_1847_, 3, v___f_1855_);
lean_ctor_set(v___x_1847_, 2, v___f_1856_);
lean_ctor_set(v___x_1847_, 1, v___f_1849_);
lean_ctor_set(v___x_1847_, 0, v___x_1853_);
v___x_1858_ = v___x_1847_;
goto v_reusejp_1857_;
}
else
{
lean_object* v_reuseFailAlloc_1867_; 
v_reuseFailAlloc_1867_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1867_, 0, v___x_1853_);
lean_ctor_set(v_reuseFailAlloc_1867_, 1, v___f_1849_);
lean_ctor_set(v_reuseFailAlloc_1867_, 2, v___f_1856_);
lean_ctor_set(v_reuseFailAlloc_1867_, 3, v___f_1855_);
lean_ctor_set(v_reuseFailAlloc_1867_, 4, v___f_1854_);
v___x_1858_ = v_reuseFailAlloc_1867_;
goto v_reusejp_1857_;
}
v_reusejp_1857_:
{
lean_object* v___x_1860_; 
if (v_isShared_1841_ == 0)
{
lean_ctor_set(v___x_1840_, 1, v___f_1850_);
lean_ctor_set(v___x_1840_, 0, v___x_1858_);
v___x_1860_ = v___x_1840_;
goto v_reusejp_1859_;
}
else
{
lean_object* v_reuseFailAlloc_1866_; 
v_reuseFailAlloc_1866_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1866_, 0, v___x_1858_);
lean_ctor_set(v_reuseFailAlloc_1866_, 1, v___f_1850_);
v___x_1860_ = v_reuseFailAlloc_1866_;
goto v_reusejp_1859_;
}
v_reusejp_1859_:
{
lean_object* v___x_1861_; lean_object* v___x_1862_; lean_object* v___x_1863_; lean_object* v___x_10093__overap_1864_; lean_object* v___x_1865_; 
v___x_1861_ = l_ReaderT_instMonad___redArg(v___x_1860_);
v___x_1862_ = lean_box(0);
v___x_1863_ = l_instInhabitedOfMonad___redArg(v___x_1861_, v___x_1862_);
v___x_10093__overap_1864_ = lean_panic_fn_borrowed(v___x_1863_, v_msg_1805_);
lean_dec(v___x_1863_);
lean_inc(v___y_1810_);
lean_inc_ref(v___y_1809_);
lean_inc(v___y_1808_);
lean_inc_ref(v___y_1807_);
lean_inc_ref(v___y_1806_);
v___x_1865_ = lean_apply_6(v___x_10093__overap_1864_, v___y_1806_, v___y_1807_, v___y_1808_, v___y_1809_, v___y_1810_, lean_box(0));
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
LEAN_EXPORT lean_object* l_panic___at___00Lean_getConstInfoDefn___at___00Lean_Elab_ComputedFields_overrideCasesOn_spec__0_spec__0___boxed(lean_object* v_msg_1878_, lean_object* v___y_1879_, lean_object* v___y_1880_, lean_object* v___y_1881_, lean_object* v___y_1882_, lean_object* v___y_1883_, lean_object* v___y_1884_){
_start:
{
lean_object* v_res_1885_; 
{
struct lean_results_1 _res = l_panic___at___00Lean_getConstInfoDefn___at___00Lean_Elab_ComputedFields_overrideCasesOn_spec__0_spec__0(v_msg_1878_, v___y_1879_, v___y_1880_, v___y_1881_, v___y_1882_, v___y_1883_);
v_res_1885_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1885_, 0, _res.v0);
}
lean_dec(v___y_1883_);
lean_dec_ref(v___y_1882_);
lean_dec(v___y_1881_);
lean_dec_ref(v___y_1880_);
lean_dec_ref(v___y_1879_);
return v_res_1885_;
}
}
static lean_object* _init_l_Lean_getConstInfoDefn___at___00Lean_Elab_ComputedFields_overrideCasesOn_spec__0___closed__1(void){
_start:
{
lean_object* v___x_1887_; lean_object* v___x_1888_; 
v___x_1887_ = ((lean_object*)(l_Lean_getConstInfoDefn___at___00Lean_Elab_ComputedFields_overrideCasesOn_spec__0___closed__0));
v___x_1888_ = l_Lean_stringToMessageData(v___x_1887_);
return v___x_1888_;
}
}
static lean_object* _init_l_Lean_getConstInfoDefn___at___00Lean_Elab_ComputedFields_overrideCasesOn_spec__0___closed__3(void){
_start:
{
lean_object* v___x_1890_; lean_object* v___x_1891_; lean_object* v___x_1892_; lean_object* v___x_1893_; lean_object* v___x_1894_; lean_object* v___x_1895_; 
v___x_1890_ = ((lean_object*)(l_Lean_getConstInfoCtor___at___00Lean_Elab_ComputedFields_isScalarField_spec__0___closed__6));
v___x_1891_ = lean_unsigned_to_nat(11u);
v___x_1892_ = lean_unsigned_to_nat(115u);
v___x_1893_ = ((lean_object*)(l_Lean_getConstInfoDefn___at___00Lean_Elab_ComputedFields_overrideCasesOn_spec__0___closed__2));
v___x_1894_ = ((lean_object*)(l_Lean_getConstInfoCtor___at___00Lean_Elab_ComputedFields_isScalarField_spec__0___closed__4));
v___x_1895_ = l_mkPanicMessageWithDecl(v___x_1894_, v___x_1893_, v___x_1892_, v___x_1891_, v___x_1890_);
return v___x_1895_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_getConstInfoDefn___at___00Lean_Elab_ComputedFields_overrideCasesOn_spec__0(lean_object* v_constName_1896_, lean_object* v___y_1897_, lean_object* v___y_1898_, lean_object* v___y_1899_, lean_object* v___y_1900_, lean_object* v___y_1901_){
_start:
{
lean_object* v___x_1912_; lean_object* v_env_1913_; uint8_t v___x_1914_; lean_object* v___x_1915_; 
v___x_1912_ = lean_st_ref_get(v___y_1901_);
v_env_1913_ = lean_ctor_get(v___x_1912_, 0);
lean_inc_ref(v_env_1913_);
lean_dec(v___x_1912_);
v___x_1914_ = 0;
v___x_1915_ = l_Lean_Environment_findAsync_x3f(v_env_1913_, v_constName_1896_, v___x_1914_);
lean_dec_ref(v_env_1913_);
if (lean_obj_tag(v___x_1915_) == 1)
{
lean_object* v_val_1916_; uint8_t v_kind_1917_; 
v_val_1916_ = lean_ctor_get(v___x_1915_, 0);
lean_inc(v_val_1916_);
lean_dec_ref_known(v___x_1915_, 1);
v_kind_1917_ = lean_ctor_get_uint8(v_val_1916_, sizeof(void*)*3);
if (v_kind_1917_ == 0)
{
lean_object* v___x_1918_; 
v___x_1918_ = l_Lean_AsyncConstantInfo_toConstantInfo(v_val_1916_);
if (lean_ptr_tag(v___x_1918_) == 1)
{
lean_object* v_val_1919_; uint8_t v_tag_1920_; 
lean_dec(v_constName_1896_);
v_val_1919_ = lean_ctor_get(v___x_1918_, 0);
lean_inc_ref(v_val_1919_);
lean_dec_ref_known(v___x_1918_, 1);
v_tag_1920_ = 0;
struct lean_results_1 _res = {v_val_1919_, v_tag_1920_};
return _res;
}
else
{
lean_object* v___x_1921_; lean_object* v___y_1922_; uint8_t v___y_1923_; 
lean_dec_ref(v___x_1918_);
v___x_1921_ = lean_obj_once(&l_Lean_getConstInfoDefn___at___00Lean_Elab_ComputedFields_overrideCasesOn_spec__0___closed__3, &l_Lean_getConstInfoDefn___at___00Lean_Elab_ComputedFields_overrideCasesOn_spec__0___closed__3_once, _init_l_Lean_getConstInfoDefn___at___00Lean_Elab_ComputedFields_overrideCasesOn_spec__0___closed__3);
{
struct lean_results_1 _res = l_panic___at___00Lean_getConstInfoDefn___at___00Lean_Elab_ComputedFields_overrideCasesOn_spec__0_spec__0(v___x_1921_, v___y_1897_, v___y_1898_, v___y_1899_, v___y_1900_, v___y_1901_);
v___y_1922_ = _res.v0;
v___y_1923_ = _res.v1;
}
if (v___y_1923_ == 0)
{
if (!lean_is_scalar(v___y_1922_))
{
lean_object* v_val_1924_; uint8_t v_tag_1925_; 
lean_dec(v_constName_1896_);
v_val_1924_ = lean_ctor_get(v___y_1922_, 0);
lean_inc(v_val_1924_);
lean_dec_ref_known(v___y_1922_, 1);
v_tag_1925_ = 0;
struct lean_results_1 _res = {v_val_1924_, v_tag_1925_};
return _res;
}
else
{
goto v___jp_1903_;
}
}
else
{
uint8_t v_tag_1926_; 
lean_dec(v_constName_1896_);
v_tag_1926_ = 1;
struct lean_results_1 _res = {v___y_1922_, v_tag_1926_};
return _res;
}
}
}
else
{
lean_dec(v_val_1916_);
goto v___jp_1903_;
}
}
else
{
lean_dec(v___x_1915_);
goto v___jp_1903_;
}
v___jp_1903_:
{
lean_object* v___x_1904_; uint8_t v___x_1905_; lean_object* v___x_1906_; lean_object* v___x_1907_; lean_object* v___x_1908_; lean_object* v___x_1909_; 
v___x_1904_ = lean_obj_once(&l_Lean_getConstInfoCtor___at___00Lean_Elab_ComputedFields_isScalarField_spec__0___closed__1, &l_Lean_getConstInfoCtor___at___00Lean_Elab_ComputedFields_isScalarField_spec__0___closed__1_once, _init_l_Lean_getConstInfoCtor___at___00Lean_Elab_ComputedFields_isScalarField_spec__0___closed__1);
v___x_1905_ = 0;
v___x_1906_ = l_Lean_MessageData_ofConstName(v_constName_1896_, v___x_1905_);
v___x_1907_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1907_, 0, v___x_1904_);
lean_ctor_set(v___x_1907_, 1, v___x_1906_);
v___x_1908_ = lean_obj_once(&l_Lean_getConstInfoDefn___at___00Lean_Elab_ComputedFields_overrideCasesOn_spec__0___closed__1, &l_Lean_getConstInfoDefn___at___00Lean_Elab_ComputedFields_overrideCasesOn_spec__0___closed__1_once, _init_l_Lean_getConstInfoDefn___at___00Lean_Elab_ComputedFields_overrideCasesOn_spec__0___closed__1);
v___x_1909_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1909_, 0, v___x_1907_);
lean_ctor_set(v___x_1909_, 1, v___x_1908_);
return l_Lean_throwError___at___00Lean_Elab_ComputedFields_validateComputedFields_spec__1___redArg(v___x_1909_, v___y_1898_, v___y_1899_, v___y_1900_, v___y_1901_);
}
}
}
LEAN_EXPORT lean_object* l_Lean_getConstInfoDefn___at___00Lean_Elab_ComputedFields_overrideCasesOn_spec__0___boxed(lean_object* v_constName_1927_, lean_object* v___y_1928_, lean_object* v___y_1929_, lean_object* v___y_1930_, lean_object* v___y_1931_, lean_object* v___y_1932_, lean_object* v___y_1933_){
_start:
{
lean_object* v_res_1934_; 
{
struct lean_results_1 _res = l_Lean_getConstInfoDefn___at___00Lean_Elab_ComputedFields_overrideCasesOn_spec__0(v_constName_1927_, v___y_1928_, v___y_1929_, v___y_1930_, v___y_1931_, v___y_1932_);
v_res_1934_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1934_, 0, _res.v0);
}
lean_dec(v___y_1932_);
lean_dec_ref(v___y_1931_);
lean_dec(v___y_1930_);
lean_dec_ref(v___y_1929_);
lean_dec_ref(v___y_1928_);
return v_res_1934_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_ComputedFields_overrideCasesOn(lean_object* v_a_1938_, lean_object* v_a_1939_, lean_object* v_a_1940_, lean_object* v_a_1941_, lean_object* v_a_1942_){
_start:
{
lean_object* v_toInductiveVal_1944_; lean_object* v_toConstantVal_1945_; lean_object* v_lparams_1946_; lean_object* v_params_1947_; lean_object* v_compFieldVars_1948_; lean_object* v_numIndices_1949_; lean_object* v_ctors_1950_; lean_object* v_name_1951_; lean_object* v___x_1952_; lean_object* v___x_1953_; lean_object* v___y_1954_; uint8_t v___y_1955_; 
v_toInductiveVal_1944_ = lean_ctor_get(v_a_1938_, 0);
v_toConstantVal_1945_ = lean_ctor_get(v_toInductiveVal_1944_, 0);
v_lparams_1946_ = lean_ctor_get(v_a_1938_, 1);
v_params_1947_ = lean_ctor_get(v_a_1938_, 2);
v_compFieldVars_1948_ = lean_ctor_get(v_a_1938_, 4);
v_numIndices_1949_ = lean_ctor_get(v_toInductiveVal_1944_, 2);
v_ctors_1950_ = lean_ctor_get(v_toInductiveVal_1944_, 4);
v_name_1951_ = lean_ctor_get(v_toConstantVal_1945_, 0);
v___x_1952_ = l_Lean_instInhabitedExpr;
lean_inc(v_name_1951_);
v___x_1953_ = l_Lean_mkCasesOnName(v_name_1951_);
lean_inc(v___x_1953_);
{
struct lean_results_1 _res = l_Lean_getConstInfoDefn___at___00Lean_Elab_ComputedFields_overrideCasesOn_spec__0(v___x_1953_, v_a_1938_, v_a_1939_, v_a_1940_, v_a_1941_, v_a_1942_);
v___y_1954_ = _res.v0;
v___y_1955_ = _res.v1;
}
if (v___y_1955_ == 0)
{
lean_object* v___x_1956_; lean_object* v___x_1957_; lean_object* v___y_1958_; uint8_t v___y_1959_; 
v___x_1956_ = ((lean_object*)(l_List_mapM_loop___at___00Lean_Elab_ComputedFields_mkImplType_spec__1___closed__1));
lean_inc(v_name_1951_);
v___x_1957_ = l_Lean_Name_append(v_name_1951_, v___x_1956_);
lean_inc(v___x_1957_);
{
struct lean_results_1 _res = l_Lean_mkCasesOn(v___x_1957_, v_a_1939_, v_a_1940_, v_a_1941_, v_a_1942_);
v___y_1958_ = _res.v0;
v___y_1959_ = _res.v1;
}
if (v___y_1959_ == 0)
{
lean_object* v_toConstantVal_1960_; lean_object* v___x_1962_; uint8_t v_isShared_1963_; uint8_t v_isSharedCheck_1999_; 
lean_dec(v___y_1958_);
v_toConstantVal_1960_ = lean_ctor_get(v___y_1954_, 0);
v_isSharedCheck_1999_ = !lean_is_exclusive(v___y_1954_);
if (v_isSharedCheck_1999_ == 0)
{
lean_object* v_unused_2000_; lean_object* v_unused_2001_; lean_object* v_unused_2002_; 
v_unused_2000_ = lean_ctor_get(v___y_1954_, 3);
lean_dec(v_unused_2000_);
v_unused_2001_ = lean_ctor_get(v___y_1954_, 2);
lean_dec(v_unused_2001_);
v_unused_2002_ = lean_ctor_get(v___y_1954_, 1);
lean_dec(v_unused_2002_);
v___x_1962_ = v___y_1954_;
v_isShared_1963_ = v_isSharedCheck_1999_;
goto v_resetjp_1961_;
}
else
{
lean_inc(v_toConstantVal_1960_);
lean_dec(v___y_1954_);
v___x_1962_ = lean_box(0);
v_isShared_1963_ = v_isSharedCheck_1999_;
goto v_resetjp_1961_;
}
v_resetjp_1961_:
{
lean_object* v_levelParams_1964_; lean_object* v_type_1965_; lean_object* v___x_1967_; uint8_t v_isShared_1968_; uint8_t v_isSharedCheck_1997_; 
v_levelParams_1964_ = lean_ctor_get(v_toConstantVal_1960_, 1);
v_type_1965_ = lean_ctor_get(v_toConstantVal_1960_, 2);
v_isSharedCheck_1997_ = !lean_is_exclusive(v_toConstantVal_1960_);
if (v_isSharedCheck_1997_ == 0)
{
lean_object* v_unused_1998_; 
v_unused_1998_ = lean_ctor_get(v_toConstantVal_1960_, 0);
lean_dec(v_unused_1998_);
v___x_1967_ = v_toConstantVal_1960_;
v_isShared_1968_ = v_isSharedCheck_1997_;
goto v_resetjp_1966_;
}
else
{
lean_inc(v_type_1965_);
lean_inc(v_levelParams_1964_);
lean_dec(v_toConstantVal_1960_);
v___x_1967_ = lean_box(0);
v_isShared_1968_ = v_isSharedCheck_1997_;
goto v_resetjp_1966_;
}
v_resetjp_1966_:
{
lean_object* v___f_1969_; lean_object* v___y_1970_; uint8_t v___y_1971_; 
lean_inc(v_levelParams_1964_);
lean_inc_ref(v_compFieldVars_1948_);
lean_inc(v_ctors_1950_);
lean_inc_ref(v_params_1947_);
lean_inc(v_lparams_1946_);
lean_inc(v_numIndices_1949_);
v___f_1969_ = lean_alloc_closure((void*)(l_Lean_Elab_ComputedFields_overrideCasesOn___lam__2___boxed), 16, 8);
lean_closure_set(v___f_1969_, 0, v_numIndices_1949_);
lean_closure_set(v___f_1969_, 1, v___x_1952_);
lean_closure_set(v___f_1969_, 2, v___x_1957_);
lean_closure_set(v___f_1969_, 3, v_lparams_1946_);
lean_closure_set(v___f_1969_, 4, v_params_1947_);
lean_closure_set(v___f_1969_, 5, v_ctors_1950_);
lean_closure_set(v___f_1969_, 6, v_compFieldVars_1948_);
lean_closure_set(v___f_1969_, 7, v_levelParams_1964_);
lean_inc_ref(v_type_1965_);
{
struct lean_results_1 _res = l_Lean_Meta_instantiateForall(v_type_1965_, v_params_1947_, v_a_1939_, v_a_1940_, v_a_1941_, v_a_1942_);
v___y_1970_ = _res.v0;
v___y_1971_ = _res.v1;
}
if (v___y_1971_ == 0)
{
uint8_t v___x_1972_; lean_object* v___y_1973_; uint8_t v___y_1974_; 
v___x_1972_ = 0;
{
struct lean_results_1 _res = l_Lean_Meta_forallTelescope___at___00Lean_Elab_ComputedFields_mkImplType_spec__0___redArg(v___y_1970_, v___f_1969_, v___x_1972_, v_a_1938_, v_a_1939_, v_a_1940_, v_a_1941_, v_a_1942_);
v___y_1973_ = _res.v0;
v___y_1974_ = _res.v1;
}
if (v___y_1974_ == 0)
{
lean_object* v___x_1975_; lean_object* v___x_1976_; lean_object* v___x_1978_; 
v___x_1975_ = ((lean_object*)(l_Lean_Elab_ComputedFields_overrideCasesOn___closed__1));
lean_inc(v___x_1953_);
v___x_1976_ = l_Lean_Name_append(v___x_1953_, v___x_1975_);
lean_inc(v___x_1976_);
if (v_isShared_1968_ == 0)
{
lean_ctor_set(v___x_1967_, 0, v___x_1976_);
v___x_1978_ = v___x_1967_;
goto v_reusejp_1977_;
}
else
{
lean_object* v_reuseFailAlloc_1994_; 
v_reuseFailAlloc_1994_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_1994_, 0, v___x_1976_);
lean_ctor_set(v_reuseFailAlloc_1994_, 1, v_levelParams_1964_);
lean_ctor_set(v_reuseFailAlloc_1994_, 2, v_type_1965_);
v___x_1978_ = v_reuseFailAlloc_1994_;
goto v_reusejp_1977_;
}
v_reusejp_1977_:
{
lean_object* v___x_1979_; uint8_t v___x_1980_; lean_object* v___x_1981_; lean_object* v___x_1982_; lean_object* v___x_1984_; 
v___x_1979_ = lean_box(0);
v___x_1980_ = 0;
v___x_1981_ = lean_box(0);
lean_inc(v___x_1976_);
v___x_1982_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1982_, 0, v___x_1976_);
lean_ctor_set(v___x_1982_, 1, v___x_1981_);
if (v_isShared_1963_ == 0)
{
lean_ctor_set(v___x_1962_, 3, v___x_1982_);
lean_ctor_set(v___x_1962_, 2, v___x_1979_);
lean_ctor_set(v___x_1962_, 1, v___y_1973_);
lean_ctor_set(v___x_1962_, 0, v___x_1978_);
v___x_1984_ = v___x_1962_;
goto v_reusejp_1983_;
}
else
{
lean_object* v_reuseFailAlloc_1993_; 
v_reuseFailAlloc_1993_ = lean_alloc_ctor(0, 4, 1);
lean_ctor_set(v_reuseFailAlloc_1993_, 0, v___x_1978_);
lean_ctor_set(v_reuseFailAlloc_1993_, 1, v___y_1973_);
lean_ctor_set(v_reuseFailAlloc_1993_, 2, v___x_1979_);
lean_ctor_set(v_reuseFailAlloc_1993_, 3, v___x_1982_);
v___x_1984_ = v_reuseFailAlloc_1993_;
goto v_reusejp_1983_;
}
v_reusejp_1983_:
{
lean_object* v___x_1985_; lean_object* v___y_1986_; uint8_t v___y_1987_; 
lean_ctor_set_uint8(v___x_1984_, sizeof(void*)*4, v___x_1980_);
v___x_1985_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1985_, 0, v___x_1984_);
{
struct lean_results_1 _res = l_Lean_addDecl(v___x_1985_, v___x_1972_, v_a_1941_, v_a_1942_);
v___y_1986_ = _res.v0;
v___y_1987_ = _res.v1;
}
if (v___y_1987_ == 0)
{
uint8_t v___x_1988_; lean_object* v___y_1989_; uint8_t v___y_1990_; 
lean_dec(v___y_1986_);
v___x_1988_ = 0;
lean_inc(v___x_1976_);
{
struct lean_results_1 _res = l_Lean_Meta_setInlineAttribute(v___x_1976_, v___x_1988_, v_a_1939_, v_a_1940_, v_a_1941_, v_a_1942_);
v___y_1989_ = _res.v0;
v___y_1990_ = _res.v1;
}
if (v___y_1990_ == 0)
{
lean_dec(v___y_1989_);
return l_Lean_setImplementedBy___at___00Lean_Elab_ComputedFields_overrideCasesOn_spec__6(v___x_1953_, v___x_1976_, v_a_1938_, v_a_1939_, v_a_1940_, v_a_1941_, v_a_1942_);
}
else
{
lean_dec(v___x_1976_);
lean_dec(v___x_1953_);
struct lean_results_1 _res = {v___y_1989_, v___y_1990_};
return _res;
}
}
else
{
lean_dec(v___x_1976_);
lean_dec(v___x_1953_);
struct lean_results_1 _res = {v___y_1986_, v___y_1987_};
return _res;
}
}
}
}
else
{
uint8_t v_tag_1995_; 
lean_del_object(v___x_1967_);
lean_dec_ref(v_type_1965_);
lean_dec(v_levelParams_1964_);
lean_del_object(v___x_1962_);
lean_dec(v___x_1953_);
v_tag_1995_ = 1;
struct lean_results_1 _res = {v___y_1973_, v_tag_1995_};
return _res;
}
}
else
{
uint8_t v_tag_1996_; 
lean_dec_ref(v___f_1969_);
lean_del_object(v___x_1967_);
lean_dec_ref(v_type_1965_);
lean_dec(v_levelParams_1964_);
lean_del_object(v___x_1962_);
lean_dec(v___x_1953_);
v_tag_1996_ = 1;
struct lean_results_1 _res = {v___y_1970_, v_tag_1996_};
return _res;
}
}
}
}
else
{
lean_dec(v___x_1957_);
lean_dec(v___y_1954_);
lean_dec(v___x_1953_);
struct lean_results_1 _res = {v___y_1958_, v___y_1959_};
return _res;
}
}
else
{
uint8_t v_tag_2003_; 
lean_dec(v___x_1953_);
v_tag_2003_ = 1;
struct lean_results_1 _res = {v___y_1954_, v_tag_2003_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_ComputedFields_overrideCasesOn___boxed(lean_object* v_a_2004_, lean_object* v_a_2005_, lean_object* v_a_2006_, lean_object* v_a_2007_, lean_object* v_a_2008_, lean_object* v_a_2009_){
_start:
{
lean_object* v_res_2010_; 
{
struct lean_results_1 _res = l_Lean_Elab_ComputedFields_overrideCasesOn(v_a_2004_, v_a_2005_, v_a_2006_, v_a_2007_, v_a_2008_);
v_res_2010_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2010_, 0, _res.v0);
}
lean_dec(v_a_2008_);
lean_dec_ref(v_a_2007_);
lean_dec(v_a_2006_);
lean_dec_ref(v_a_2005_);
lean_dec_ref(v_a_2004_);
return v_res_2010_;
}
}
LEAN_EXPORT lean_object* l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00Lean_Elab_ComputedFields_overrideCasesOn_spec__1(lean_object* v_inst_2011_, lean_object* v_R_2012_, lean_object* v_a_2013_, lean_object* v_b_2014_){
_start:
{
lean_object* v___x_2015_; 
v___x_2015_ = l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00Lean_Elab_ComputedFields_overrideCasesOn_spec__1___redArg(v_a_2013_, v_b_2014_);
return v___x_2015_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00Lean_Elab_ComputedFields_overrideCasesOn_spec__3_spec__4(lean_object* v_00_u03b1_2016_, lean_object* v_name_2017_, uint8_t v_bi_2018_, lean_object* v_type_2019_, lean_object* v_k_2020_, uint8_t v_kind_2021_, lean_object* v___y_2022_, lean_object* v___y_2023_, lean_object* v___y_2024_, lean_object* v___y_2025_, lean_object* v___y_2026_){
_start:
{
return l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00Lean_Elab_ComputedFields_overrideCasesOn_spec__3_spec__4___redArg(v_name_2017_, v_bi_2018_, v_type_2019_, v_k_2020_, v_kind_2021_, v___y_2022_, v___y_2023_, v___y_2024_, v___y_2025_, v___y_2026_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00Lean_Elab_ComputedFields_overrideCasesOn_spec__3_spec__4___boxed(lean_object* v_00_u03b1_2030_, lean_object* v_name_2031_, lean_object* v_bi_2032_, lean_object* v_type_2033_, lean_object* v_k_2034_, lean_object* v_kind_2035_, lean_object* v___y_2036_, lean_object* v___y_2037_, lean_object* v___y_2038_, lean_object* v___y_2039_, lean_object* v___y_2040_, lean_object* v___y_2041_){
_start:
{
uint8_t v_bi_boxed_2042_; uint8_t v_kind_boxed_2043_; lean_object* v_res_2044_; 
v_bi_boxed_2042_ = lean_unbox(v_bi_2032_);
v_kind_boxed_2043_ = lean_unbox(v_kind_2035_);
{
struct lean_results_1 _res = l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00Lean_Elab_ComputedFields_overrideCasesOn_spec__3_spec__4(v_00_u03b1_2030_, v_name_2031_, v_bi_boxed_2042_, v_type_2033_, v_k_2034_, v_kind_boxed_2043_, v___y_2036_, v___y_2037_, v___y_2038_, v___y_2039_, v___y_2040_);
v_res_2044_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2044_, 0, _res.v0);
}
lean_dec(v___y_2040_);
lean_dec_ref(v___y_2039_);
lean_dec(v___y_2038_);
lean_dec_ref(v___y_2037_);
lean_dec_ref(v___y_2036_);
return v_res_2044_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDeclD___at___00Lean_Elab_ComputedFields_overrideCasesOn_spec__3(lean_object* v_00_u03b1_2045_, lean_object* v_name_2046_, lean_object* v_type_2047_, lean_object* v_k_2048_, lean_object* v___y_2049_, lean_object* v___y_2050_, lean_object* v___y_2051_, lean_object* v___y_2052_, lean_object* v___y_2053_){
_start:
{
return l_Lean_Meta_withLocalDeclD___at___00Lean_Elab_ComputedFields_overrideCasesOn_spec__3___redArg(v_name_2046_, v_type_2047_, v_k_2048_, v___y_2049_, v___y_2050_, v___y_2051_, v___y_2052_, v___y_2053_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDeclD___at___00Lean_Elab_ComputedFields_overrideCasesOn_spec__3___boxed(lean_object* v_00_u03b1_2057_, lean_object* v_name_2058_, lean_object* v_type_2059_, lean_object* v_k_2060_, lean_object* v___y_2061_, lean_object* v___y_2062_, lean_object* v___y_2063_, lean_object* v___y_2064_, lean_object* v___y_2065_, lean_object* v___y_2066_){
_start:
{
lean_object* v_res_2067_; 
{
struct lean_results_1 _res = l_Lean_Meta_withLocalDeclD___at___00Lean_Elab_ComputedFields_overrideCasesOn_spec__3(v_00_u03b1_2057_, v_name_2058_, v_type_2059_, v_k_2060_, v___y_2061_, v___y_2062_, v___y_2063_, v___y_2064_, v___y_2065_);
v_res_2067_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2067_, 0, _res.v0);
}
lean_dec(v___y_2065_);
lean_dec_ref(v___y_2064_);
lean_dec(v___y_2063_);
lean_dec_ref(v___y_2062_);
lean_dec_ref(v___y_2061_);
return v_res_2067_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_setEnv___at___00Lean_setImplementedBy___at___00Lean_Elab_ComputedFields_overrideCasesOn_spec__6_spec__8_spec__10(lean_object* v_00_u03b2_2068_){
_start:
{
lean_object* v___x_2069_; 
v___x_2069_ = lean_obj_once(&l_Lean_setEnv___at___00Lean_setImplementedBy___at___00Lean_Elab_ComputedFields_overrideCasesOn_spec__6_spec__8___redArg___closed__5, &l_Lean_setEnv___at___00Lean_setImplementedBy___at___00Lean_Elab_ComputedFields_overrideCasesOn_spec__6_spec__8___redArg___closed__5_once, _init_l_Lean_setEnv___at___00Lean_setImplementedBy___at___00Lean_Elab_ComputedFields_overrideCasesOn_spec__6_spec__8___redArg___closed__5);
return v___x_2069_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_setEnv___at___00Lean_setImplementedBy___at___00Lean_Elab_ComputedFields_overrideCasesOn_spec__6_spec__8(lean_object* v_env_2070_, lean_object* v___y_2071_, lean_object* v___y_2072_, lean_object* v___y_2073_, lean_object* v___y_2074_, lean_object* v___y_2075_){
_start:
{
return l_Lean_setEnv___at___00Lean_setImplementedBy___at___00Lean_Elab_ComputedFields_overrideCasesOn_spec__6_spec__8___redArg(v_env_2070_, v___y_2073_, v___y_2075_);
}
}
LEAN_EXPORT lean_object* l_Lean_setEnv___at___00Lean_setImplementedBy___at___00Lean_Elab_ComputedFields_overrideCasesOn_spec__6_spec__8___boxed(lean_object* v_env_2079_, lean_object* v___y_2080_, lean_object* v___y_2081_, lean_object* v___y_2082_, lean_object* v___y_2083_, lean_object* v___y_2084_, lean_object* v___y_2085_){
_start:
{
lean_object* v_res_2086_; 
{
struct lean_results_1 _res = l_Lean_setEnv___at___00Lean_setImplementedBy___at___00Lean_Elab_ComputedFields_overrideCasesOn_spec__6_spec__8(v_env_2079_, v___y_2080_, v___y_2081_, v___y_2082_, v___y_2083_, v___y_2084_);
v_res_2086_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2086_, 0, _res.v0);
}
lean_dec(v___y_2084_);
lean_dec_ref(v___y_2083_);
lean_dec(v___y_2082_);
lean_dec_ref(v___y_2081_);
lean_dec_ref(v___y_2080_);
return v_res_2086_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_setEnv___at___00Lean_setImplementedBy___at___00Lean_Elab_ComputedFields_overrideCasesOn_spec__6_spec__8_spec__9_spec__10(lean_object* v_00_u03b2_2087_){
_start:
{
lean_object* v___x_2088_; 
v___x_2088_ = lean_obj_once(&l_Lean_setEnv___at___00Lean_setImplementedBy___at___00Lean_Elab_ComputedFields_overrideCasesOn_spec__6_spec__8___redArg___closed__2, &l_Lean_setEnv___at___00Lean_setImplementedBy___at___00Lean_Elab_ComputedFields_overrideCasesOn_spec__6_spec__8___redArg___closed__2_once, _init_l_Lean_setEnv___at___00Lean_setImplementedBy___at___00Lean_Elab_ComputedFields_overrideCasesOn_spec__6_spec__8___redArg___closed__2);
return v___x_2088_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedBudgetedCache_default___at___00Lean_setEnv___at___00Lean_setImplementedBy___at___00Lean_Elab_ComputedFields_overrideCasesOn_spec__6_spec__8_spec__9___redArg(){
_start:
{
lean_object* v___x_2090_; 
v___x_2090_ = lean_obj_once(&l_Lean_setEnv___at___00Lean_setImplementedBy___at___00Lean_Elab_ComputedFields_overrideCasesOn_spec__6_spec__8___redArg___closed__2, &l_Lean_setEnv___at___00Lean_setImplementedBy___at___00Lean_Elab_ComputedFields_overrideCasesOn_spec__6_spec__8___redArg___closed__2_once, _init_l_Lean_setEnv___at___00Lean_setImplementedBy___at___00Lean_Elab_ComputedFields_overrideCasesOn_spec__6_spec__8___redArg___closed__2);
return v___x_2090_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedBudgetedCache_default___at___00Lean_setEnv___at___00Lean_setImplementedBy___at___00Lean_Elab_ComputedFields_overrideCasesOn_spec__6_spec__8_spec__9___redArg___boxed(lean_object* v___dummy_2091_){
_start:
{
lean_object* v_res_2092_; 
v_res_2092_ = l_Lean_instInhabitedBudgetedCache_default___at___00Lean_setEnv___at___00Lean_setImplementedBy___at___00Lean_Elab_ComputedFields_overrideCasesOn_spec__6_spec__8_spec__9___redArg();
return v_res_2092_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedBudgetedCache_default___at___00Lean_setEnv___at___00Lean_setImplementedBy___at___00Lean_Elab_ComputedFields_overrideCasesOn_spec__6_spec__8_spec__9(lean_object* v_00_u03b2_2093_){
_start:
{
lean_object* v___x_2094_; 
v___x_2094_ = lean_obj_once(&l_Lean_setEnv___at___00Lean_setImplementedBy___at___00Lean_Elab_ComputedFields_overrideCasesOn_spec__6_spec__8___redArg___closed__2, &l_Lean_setEnv___at___00Lean_setImplementedBy___at___00Lean_Elab_ComputedFields_overrideCasesOn_spec__6_spec__8___redArg___closed__2_once, _init_l_Lean_setEnv___at___00Lean_setImplementedBy___at___00Lean_Elab_ComputedFields_overrideCasesOn_spec__6_spec__8___redArg___closed__2);
return v___x_2094_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_ComputedFields_overrideConstructors_spec__0___redArg(lean_object* v___x_2095_, size_t v_sz_2096_, size_t v_i_2097_, lean_object* v_bs_2098_, lean_object* v___y_2099_, lean_object* v___y_2100_, lean_object* v___y_2101_, lean_object* v___y_2102_){
_start:
{
uint8_t v___x_2104_; 
v___x_2104_ = lean_usize_dec_lt(v_i_2097_, v_sz_2096_);
if (v___x_2104_ == 0)
{
uint8_t v_tag_2105_; 
lean_dec_ref(v___x_2095_);
v_tag_2105_ = 0;
struct lean_results_1 _res = {v_bs_2098_, v_tag_2105_};
return _res;
}
else
{
lean_object* v_v_2106_; lean_object* v___x_2107_; lean_object* v_bs_x27_2108_; lean_object* v___y_2109_; uint8_t v___y_2110_; 
v_v_2106_ = lean_array_uget(v_bs_2098_, v_i_2097_);
v___x_2107_ = lean_unsigned_to_nat(0u);
v_bs_x27_2108_ = lean_array_uset(v_bs_2098_, v_i_2097_, v___x_2107_);
lean_inc_ref(v___x_2095_);
{
struct lean_results_1 _res = l_Lean_Elab_ComputedFields_getComputedFieldValue(v_v_2106_, v___x_2095_, v___y_2099_, v___y_2100_, v___y_2101_, v___y_2102_);
v___y_2109_ = _res.v0;
v___y_2110_ = _res.v1;
}
if (v___y_2110_ == 0)
{
size_t v___x_2111_; size_t v___x_2112_; lean_object* v___x_2113_; 
v___x_2111_ = ((size_t)1ULL);
v___x_2112_ = lean_usize_add(v_i_2097_, v___x_2111_);
v___x_2113_ = lean_array_uset(v_bs_x27_2108_, v_i_2097_, v___y_2109_);
v_i_2097_ = v___x_2112_;
v_bs_2098_ = v___x_2113_;
goto _start;
}
else
{
uint8_t v_tag_2116_; 
lean_dec_ref(v_bs_x27_2108_);
lean_dec_ref(v___x_2095_);
v_tag_2116_ = 1;
struct lean_results_1 _res = {v___y_2109_, v_tag_2116_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_ComputedFields_overrideConstructors_spec__0___redArg___boxed(lean_object* v___x_2117_, lean_object* v_sz_2118_, lean_object* v_i_2119_, lean_object* v_bs_2120_, lean_object* v___y_2121_, lean_object* v___y_2122_, lean_object* v___y_2123_, lean_object* v___y_2124_, lean_object* v___y_2125_){
_start:
{
size_t v_sz_boxed_2126_; size_t v_i_boxed_2127_; lean_object* v_res_2128_; 
v_sz_boxed_2126_ = lean_unbox_usize(v_sz_2118_);
lean_dec(v_sz_2118_);
v_i_boxed_2127_ = lean_unbox_usize(v_i_2119_);
lean_dec(v_i_2119_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_ComputedFields_overrideConstructors_spec__0___redArg(v___x_2117_, v_sz_boxed_2126_, v_i_boxed_2127_, v_bs_2120_, v___y_2121_, v___y_2122_, v___y_2123_, v___y_2124_);
v_res_2128_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2128_, 0, _res.v0);
}
lean_dec(v___y_2124_);
lean_dec_ref(v___y_2123_);
lean_dec(v___y_2122_);
lean_dec_ref(v___y_2121_);
return v_res_2128_;
}
}
LEAN_EXPORT struct lean_results_1 l_List_forIn_x27_loop___at___00Lean_Elab_ComputedFields_overrideConstructors_spec__2___redArg___lam__0(lean_object* v_head_2129_, lean_object* v_compFields_2130_, lean_object* v___x_2131_, lean_object* v___y_2132_, lean_object* v___y_2133_, lean_object* v___y_2134_, lean_object* v___y_2135_, lean_object* v___y_2136_){
_start:
{
lean_object* v___y_2138_; uint8_t v___y_2139_; 
{
struct lean_results_1 _res = l_Lean_Elab_ComputedFields_isScalarField(v_head_2129_, v___y_2135_, v___y_2136_);
v___y_2138_ = _res.v0;
v___y_2139_ = _res.v1;
}
if (v___y_2139_ == 0)
{
uint8_t v___x_2140_; 
v___x_2140_ = lean_unbox(v___y_2138_);
lean_dec(v___y_2138_);
if (v___x_2140_ == 0)
{
size_t v_sz_2141_; size_t v___x_2142_; 
v_sz_2141_ = lean_array_size(v_compFields_2130_);
v___x_2142_ = ((size_t)0ULL);
return l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_ComputedFields_overrideConstructors_spec__0___redArg(v___x_2131_, v_sz_2141_, v___x_2142_, v_compFields_2130_, v___y_2133_, v___y_2134_, v___y_2135_, v___y_2136_);
}
else
{
lean_object* v___x_2145_; uint8_t v_tag_2146_; 
lean_dec_ref(v___x_2131_);
lean_dec_ref(v_compFields_2130_);
v___x_2145_ = ((lean_object*)(l_Lean_Elab_ComputedFields_getComputedFieldValue___closed__4));
v_tag_2146_ = 0;
struct lean_results_1 _res = {v___x_2145_, v_tag_2146_};
return _res;
}
}
else
{
uint8_t v_tag_2147_; 
lean_dec_ref(v___x_2131_);
lean_dec_ref(v_compFields_2130_);
v_tag_2147_ = 1;
struct lean_results_1 _res = {v___y_2138_, v_tag_2147_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00Lean_Elab_ComputedFields_overrideConstructors_spec__2___redArg___lam__0___boxed(lean_object* v_head_2148_, lean_object* v_compFields_2149_, lean_object* v___x_2150_, lean_object* v___y_2151_, lean_object* v___y_2152_, lean_object* v___y_2153_, lean_object* v___y_2154_, lean_object* v___y_2155_, lean_object* v___y_2156_){
_start:
{
lean_object* v_res_2157_; 
{
struct lean_results_1 _res = l_List_forIn_x27_loop___at___00Lean_Elab_ComputedFields_overrideConstructors_spec__2___redArg___lam__0(v_head_2148_, v_compFields_2149_, v___x_2150_, v___y_2151_, v___y_2152_, v___y_2153_, v___y_2154_, v___y_2155_);
v_res_2157_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2157_, 0, _res.v0);
}
lean_dec(v___y_2155_);
lean_dec_ref(v___y_2154_);
lean_dec(v___y_2153_);
lean_dec_ref(v___y_2152_);
lean_dec_ref(v___y_2151_);
return v_res_2157_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Elab_ComputedFields_overrideConstructors_spec__1_spec__1___redArg___lam__0(lean_object* v___y_2158_, uint8_t v_isExporting_2159_, lean_object* v___x_2160_, lean_object* v___y_2161_, lean_object* v___x_2162_, lean_object* v_a_x3f_2163_){
_start:
{
lean_object* v___x_2165_; lean_object* v_env_2166_; lean_object* v_nextMacroScope_2167_; lean_object* v_ngen_2168_; lean_object* v_auxDeclNGen_2169_; lean_object* v_traceState_2170_; lean_object* v_recordedDeps_2171_; lean_object* v_messages_2172_; lean_object* v_infoState_2173_; lean_object* v_snapshotTasks_2174_; lean_object* v___x_2176_; uint8_t v_isShared_2177_; uint8_t v_isSharedCheck_2199_; 
v___x_2165_ = lean_st_ref_take(v___y_2158_);
v_env_2166_ = lean_ctor_get(v___x_2165_, 0);
v_nextMacroScope_2167_ = lean_ctor_get(v___x_2165_, 1);
v_ngen_2168_ = lean_ctor_get(v___x_2165_, 2);
v_auxDeclNGen_2169_ = lean_ctor_get(v___x_2165_, 3);
v_traceState_2170_ = lean_ctor_get(v___x_2165_, 4);
v_recordedDeps_2171_ = lean_ctor_get(v___x_2165_, 6);
v_messages_2172_ = lean_ctor_get(v___x_2165_, 7);
v_infoState_2173_ = lean_ctor_get(v___x_2165_, 8);
v_snapshotTasks_2174_ = lean_ctor_get(v___x_2165_, 9);
v_isSharedCheck_2199_ = !lean_is_exclusive(v___x_2165_);
if (v_isSharedCheck_2199_ == 0)
{
lean_object* v_unused_2200_; 
v_unused_2200_ = lean_ctor_get(v___x_2165_, 5);
lean_dec(v_unused_2200_);
v___x_2176_ = v___x_2165_;
v_isShared_2177_ = v_isSharedCheck_2199_;
goto v_resetjp_2175_;
}
else
{
lean_inc(v_snapshotTasks_2174_);
lean_inc(v_infoState_2173_);
lean_inc(v_messages_2172_);
lean_inc(v_recordedDeps_2171_);
lean_inc(v_traceState_2170_);
lean_inc(v_auxDeclNGen_2169_);
lean_inc(v_ngen_2168_);
lean_inc(v_nextMacroScope_2167_);
lean_inc(v_env_2166_);
lean_dec(v___x_2165_);
v___x_2176_ = lean_box(0);
v_isShared_2177_ = v_isSharedCheck_2199_;
goto v_resetjp_2175_;
}
v_resetjp_2175_:
{
lean_object* v___x_2178_; lean_object* v___x_2180_; 
v___x_2178_ = l_Lean_Environment_setExporting(v_env_2166_, v_isExporting_2159_);
if (v_isShared_2177_ == 0)
{
lean_ctor_set(v___x_2176_, 5, v___x_2160_);
lean_ctor_set(v___x_2176_, 0, v___x_2178_);
v___x_2180_ = v___x_2176_;
goto v_reusejp_2179_;
}
else
{
lean_object* v_reuseFailAlloc_2198_; 
v_reuseFailAlloc_2198_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_2198_, 0, v___x_2178_);
lean_ctor_set(v_reuseFailAlloc_2198_, 1, v_nextMacroScope_2167_);
lean_ctor_set(v_reuseFailAlloc_2198_, 2, v_ngen_2168_);
lean_ctor_set(v_reuseFailAlloc_2198_, 3, v_auxDeclNGen_2169_);
lean_ctor_set(v_reuseFailAlloc_2198_, 4, v_traceState_2170_);
lean_ctor_set(v_reuseFailAlloc_2198_, 5, v___x_2160_);
lean_ctor_set(v_reuseFailAlloc_2198_, 6, v_recordedDeps_2171_);
lean_ctor_set(v_reuseFailAlloc_2198_, 7, v_messages_2172_);
lean_ctor_set(v_reuseFailAlloc_2198_, 8, v_infoState_2173_);
lean_ctor_set(v_reuseFailAlloc_2198_, 9, v_snapshotTasks_2174_);
v___x_2180_ = v_reuseFailAlloc_2198_;
goto v_reusejp_2179_;
}
v_reusejp_2179_:
{
lean_object* v___x_2181_; lean_object* v___x_2182_; lean_object* v_mctx_2183_; lean_object* v_zetaDeltaFVarIds_2184_; lean_object* v_postponed_2185_; lean_object* v_diag_2186_; lean_object* v___x_2188_; uint8_t v_isShared_2189_; uint8_t v_isSharedCheck_2196_; 
v___x_2181_ = lean_st_ref_put(v___y_2158_, v___x_2180_);
v___x_2182_ = lean_st_ref_take(v___y_2161_);
v_mctx_2183_ = lean_ctor_get(v___x_2182_, 0);
v_zetaDeltaFVarIds_2184_ = lean_ctor_get(v___x_2182_, 2);
v_postponed_2185_ = lean_ctor_get(v___x_2182_, 3);
v_diag_2186_ = lean_ctor_get(v___x_2182_, 4);
v_isSharedCheck_2196_ = !lean_is_exclusive(v___x_2182_);
if (v_isSharedCheck_2196_ == 0)
{
lean_object* v_unused_2197_; 
v_unused_2197_ = lean_ctor_get(v___x_2182_, 1);
lean_dec(v_unused_2197_);
v___x_2188_ = v___x_2182_;
v_isShared_2189_ = v_isSharedCheck_2196_;
goto v_resetjp_2187_;
}
else
{
lean_inc(v_diag_2186_);
lean_inc(v_postponed_2185_);
lean_inc(v_zetaDeltaFVarIds_2184_);
lean_inc(v_mctx_2183_);
lean_dec(v___x_2182_);
v___x_2188_ = lean_box(0);
v_isShared_2189_ = v_isSharedCheck_2196_;
goto v_resetjp_2187_;
}
v_resetjp_2187_:
{
lean_object* v___x_2190_; lean_object* v___x_2192_; 
v___x_2190_ = lean_box(0);
if (v_isShared_2189_ == 0)
{
lean_ctor_set(v___x_2188_, 1, v___x_2162_);
v___x_2192_ = v___x_2188_;
goto v_reusejp_2191_;
}
else
{
lean_object* v_reuseFailAlloc_2195_; 
v_reuseFailAlloc_2195_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2195_, 0, v_mctx_2183_);
lean_ctor_set(v_reuseFailAlloc_2195_, 1, v___x_2162_);
lean_ctor_set(v_reuseFailAlloc_2195_, 2, v_zetaDeltaFVarIds_2184_);
lean_ctor_set(v_reuseFailAlloc_2195_, 3, v_postponed_2185_);
lean_ctor_set(v_reuseFailAlloc_2195_, 4, v_diag_2186_);
v___x_2192_ = v_reuseFailAlloc_2195_;
goto v_reusejp_2191_;
}
v_reusejp_2191_:
{
lean_object* v___x_2193_; uint8_t v_tag_2194_; 
v___x_2193_ = lean_st_ref_put(v___y_2161_, v___x_2192_);
v_tag_2194_ = 0;
struct lean_results_1 _res = {v___x_2190_, v_tag_2194_};
return _res;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Elab_ComputedFields_overrideConstructors_spec__1_spec__1___redArg___lam__0___boxed(lean_object* v___y_2201_, lean_object* v_isExporting_2202_, lean_object* v___x_2203_, lean_object* v___y_2204_, lean_object* v___x_2205_, lean_object* v_a_x3f_2206_, lean_object* v___y_2207_){
_start:
{
uint8_t v_isExporting_boxed_2208_; lean_object* v_res_2209_; 
v_isExporting_boxed_2208_ = lean_unbox(v_isExporting_2202_);
{
struct lean_results_1 _res = l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Elab_ComputedFields_overrideConstructors_spec__1_spec__1___redArg___lam__0(v___y_2201_, v_isExporting_boxed_2208_, v___x_2203_, v___y_2204_, v___x_2205_, v_a_x3f_2206_);
v_res_2209_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2209_, 0, _res.v0);
}
lean_dec(v_a_x3f_2206_);
lean_dec(v___y_2204_);
lean_dec(v___y_2201_);
return v_res_2209_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Elab_ComputedFields_overrideConstructors_spec__1_spec__1___redArg(lean_object* v_x_2210_, uint8_t v_isExporting_2211_, lean_object* v___y_2212_, lean_object* v___y_2213_, lean_object* v___y_2214_, lean_object* v___y_2215_, lean_object* v___y_2216_){
_start:
{
lean_object* v___x_2218_; lean_object* v_env_2219_; lean_object* v___x_2220_; uint8_t v_isModule_2221_; 
v___x_2218_ = lean_st_ref_get(v___y_2216_);
v_env_2219_ = lean_ctor_get(v___x_2218_, 0);
lean_inc_ref(v_env_2219_);
lean_dec(v___x_2218_);
v___x_2220_ = l_Lean_Environment_header(v_env_2219_);
v_isModule_2221_ = lean_ctor_get_uint8(v___x_2220_, sizeof(void*)*8 + 4);
lean_dec_ref(v___x_2220_);
if (v_isModule_2221_ == 0)
{
lean_object* v___x_2222_; 
lean_dec_ref(v_env_2219_);
lean_inc(v___y_2216_);
lean_inc_ref(v___y_2215_);
lean_inc(v___y_2214_);
lean_inc_ref(v___y_2213_);
lean_inc_ref(v___y_2212_);
v___x_2222_ = lean_apply_6(v_x_2210_, v___y_2212_, v___y_2213_, v___y_2214_, v___y_2215_, v___y_2216_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_2222_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_2222_);
lean_dec_ref(v___x_2222_);
return _res;
}
else
{
uint8_t v_isExporting_2223_; 
v_isExporting_2223_ = lean_ctor_get_uint8(v_env_2219_, sizeof(void*)*13);
lean_dec_ref(v_env_2219_);
if (v_isExporting_2211_ == 0)
{
if (v_isExporting_2223_ == 0)
{
lean_object* v___x_2278_; 
lean_inc(v___y_2216_);
lean_inc_ref(v___y_2215_);
lean_inc(v___y_2214_);
lean_inc_ref(v___y_2213_);
lean_inc_ref(v___y_2212_);
v___x_2278_ = lean_apply_6(v_x_2210_, v___y_2212_, v___y_2213_, v___y_2214_, v___y_2215_, v___y_2216_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_2278_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_2278_);
lean_dec_ref(v___x_2278_);
return _res;
}
else
{
goto v___jp_2224_;
}
}
else
{
if (v_isExporting_2223_ == 0)
{
goto v___jp_2224_;
}
else
{
lean_object* v___x_2279_; 
lean_inc(v___y_2216_);
lean_inc_ref(v___y_2215_);
lean_inc(v___y_2214_);
lean_inc_ref(v___y_2213_);
lean_inc_ref(v___y_2212_);
v___x_2279_ = lean_apply_6(v_x_2210_, v___y_2212_, v___y_2213_, v___y_2214_, v___y_2215_, v___y_2216_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_2279_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_2279_);
lean_dec_ref(v___x_2279_);
return _res;
}
}
v___jp_2224_:
{
lean_object* v___x_2225_; lean_object* v_env_2226_; lean_object* v_nextMacroScope_2227_; lean_object* v_ngen_2228_; lean_object* v_auxDeclNGen_2229_; lean_object* v_traceState_2230_; lean_object* v_recordedDeps_2231_; lean_object* v_messages_2232_; lean_object* v_infoState_2233_; lean_object* v_snapshotTasks_2234_; lean_object* v___x_2236_; uint8_t v_isShared_2237_; uint8_t v_isSharedCheck_2276_; 
v___x_2225_ = lean_st_ref_take(v___y_2216_);
v_env_2226_ = lean_ctor_get(v___x_2225_, 0);
v_nextMacroScope_2227_ = lean_ctor_get(v___x_2225_, 1);
v_ngen_2228_ = lean_ctor_get(v___x_2225_, 2);
v_auxDeclNGen_2229_ = lean_ctor_get(v___x_2225_, 3);
v_traceState_2230_ = lean_ctor_get(v___x_2225_, 4);
v_recordedDeps_2231_ = lean_ctor_get(v___x_2225_, 6);
v_messages_2232_ = lean_ctor_get(v___x_2225_, 7);
v_infoState_2233_ = lean_ctor_get(v___x_2225_, 8);
v_snapshotTasks_2234_ = lean_ctor_get(v___x_2225_, 9);
v_isSharedCheck_2276_ = !lean_is_exclusive(v___x_2225_);
if (v_isSharedCheck_2276_ == 0)
{
lean_object* v_unused_2277_; 
v_unused_2277_ = lean_ctor_get(v___x_2225_, 5);
lean_dec(v_unused_2277_);
v___x_2236_ = v___x_2225_;
v_isShared_2237_ = v_isSharedCheck_2276_;
goto v_resetjp_2235_;
}
else
{
lean_inc(v_snapshotTasks_2234_);
lean_inc(v_infoState_2233_);
lean_inc(v_messages_2232_);
lean_inc(v_recordedDeps_2231_);
lean_inc(v_traceState_2230_);
lean_inc(v_auxDeclNGen_2229_);
lean_inc(v_ngen_2228_);
lean_inc(v_nextMacroScope_2227_);
lean_inc(v_env_2226_);
lean_dec(v___x_2225_);
v___x_2236_ = lean_box(0);
v_isShared_2237_ = v_isSharedCheck_2276_;
goto v_resetjp_2235_;
}
v_resetjp_2235_:
{
lean_object* v___x_2238_; lean_object* v___x_2239_; lean_object* v___x_2241_; 
v___x_2238_ = l_Lean_Environment_setExporting(v_env_2226_, v_isExporting_2211_);
v___x_2239_ = lean_obj_once(&l_Lean_setEnv___at___00Lean_setImplementedBy___at___00Lean_Elab_ComputedFields_overrideCasesOn_spec__6_spec__8___redArg___closed__1, &l_Lean_setEnv___at___00Lean_setImplementedBy___at___00Lean_Elab_ComputedFields_overrideCasesOn_spec__6_spec__8___redArg___closed__1_once, _init_l_Lean_setEnv___at___00Lean_setImplementedBy___at___00Lean_Elab_ComputedFields_overrideCasesOn_spec__6_spec__8___redArg___closed__1);
if (v_isShared_2237_ == 0)
{
lean_ctor_set(v___x_2236_, 5, v___x_2239_);
lean_ctor_set(v___x_2236_, 0, v___x_2238_);
v___x_2241_ = v___x_2236_;
goto v_reusejp_2240_;
}
else
{
lean_object* v_reuseFailAlloc_2275_; 
v_reuseFailAlloc_2275_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_2275_, 0, v___x_2238_);
lean_ctor_set(v_reuseFailAlloc_2275_, 1, v_nextMacroScope_2227_);
lean_ctor_set(v_reuseFailAlloc_2275_, 2, v_ngen_2228_);
lean_ctor_set(v_reuseFailAlloc_2275_, 3, v_auxDeclNGen_2229_);
lean_ctor_set(v_reuseFailAlloc_2275_, 4, v_traceState_2230_);
lean_ctor_set(v_reuseFailAlloc_2275_, 5, v___x_2239_);
lean_ctor_set(v_reuseFailAlloc_2275_, 6, v_recordedDeps_2231_);
lean_ctor_set(v_reuseFailAlloc_2275_, 7, v_messages_2232_);
lean_ctor_set(v_reuseFailAlloc_2275_, 8, v_infoState_2233_);
lean_ctor_set(v_reuseFailAlloc_2275_, 9, v_snapshotTasks_2234_);
v___x_2241_ = v_reuseFailAlloc_2275_;
goto v_reusejp_2240_;
}
v_reusejp_2240_:
{
lean_object* v___x_2242_; lean_object* v___x_2243_; lean_object* v_mctx_2244_; lean_object* v_zetaDeltaFVarIds_2245_; lean_object* v_postponed_2246_; lean_object* v_diag_2247_; lean_object* v___x_2249_; uint8_t v_isShared_2250_; uint8_t v_isSharedCheck_2273_; 
v___x_2242_ = lean_st_ref_put(v___y_2216_, v___x_2241_);
v___x_2243_ = lean_st_ref_take(v___y_2214_);
v_mctx_2244_ = lean_ctor_get(v___x_2243_, 0);
v_zetaDeltaFVarIds_2245_ = lean_ctor_get(v___x_2243_, 2);
v_postponed_2246_ = lean_ctor_get(v___x_2243_, 3);
v_diag_2247_ = lean_ctor_get(v___x_2243_, 4);
v_isSharedCheck_2273_ = !lean_is_exclusive(v___x_2243_);
if (v_isSharedCheck_2273_ == 0)
{
lean_object* v_unused_2274_; 
v_unused_2274_ = lean_ctor_get(v___x_2243_, 1);
lean_dec(v_unused_2274_);
v___x_2249_ = v___x_2243_;
v_isShared_2250_ = v_isSharedCheck_2273_;
goto v_resetjp_2248_;
}
else
{
lean_inc(v_diag_2247_);
lean_inc(v_postponed_2246_);
lean_inc(v_zetaDeltaFVarIds_2245_);
lean_inc(v_mctx_2244_);
lean_dec(v___x_2243_);
v___x_2249_ = lean_box(0);
v_isShared_2250_ = v_isSharedCheck_2273_;
goto v_resetjp_2248_;
}
v_resetjp_2248_:
{
lean_object* v___x_2251_; lean_object* v___x_2253_; 
v___x_2251_ = lean_obj_once(&l_Lean_setEnv___at___00Lean_setImplementedBy___at___00Lean_Elab_ComputedFields_overrideCasesOn_spec__6_spec__8___redArg___closed__7, &l_Lean_setEnv___at___00Lean_setImplementedBy___at___00Lean_Elab_ComputedFields_overrideCasesOn_spec__6_spec__8___redArg___closed__7_once, _init_l_Lean_setEnv___at___00Lean_setImplementedBy___at___00Lean_Elab_ComputedFields_overrideCasesOn_spec__6_spec__8___redArg___closed__7);
if (v_isShared_2250_ == 0)
{
lean_ctor_set(v___x_2249_, 1, v___x_2251_);
v___x_2253_ = v___x_2249_;
goto v_reusejp_2252_;
}
else
{
lean_object* v_reuseFailAlloc_2272_; 
v_reuseFailAlloc_2272_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2272_, 0, v_mctx_2244_);
lean_ctor_set(v_reuseFailAlloc_2272_, 1, v___x_2251_);
lean_ctor_set(v_reuseFailAlloc_2272_, 2, v_zetaDeltaFVarIds_2245_);
lean_ctor_set(v_reuseFailAlloc_2272_, 3, v_postponed_2246_);
lean_ctor_set(v_reuseFailAlloc_2272_, 4, v_diag_2247_);
v___x_2253_ = v_reuseFailAlloc_2272_;
goto v_reusejp_2252_;
}
v_reusejp_2252_:
{
lean_object* v___x_2254_; lean_object* v_r_2255_; 
v___x_2254_ = lean_st_ref_put(v___y_2214_, v___x_2253_);
lean_inc(v___y_2216_);
lean_inc_ref(v___y_2215_);
lean_inc(v___y_2214_);
lean_inc_ref(v___y_2213_);
lean_inc_ref(v___y_2212_);
v_r_2255_ = lean_apply_6(v_x_2210_, v___y_2212_, v___y_2213_, v___y_2214_, v___y_2215_, v___y_2216_, lean_box(0));
if (lean_ptr_tag(v_r_2255_) == 0)
{
lean_object* v_a_2256_; lean_object* v___x_2258_; uint8_t v_isShared_2259_; uint8_t v_isSharedCheck_2266_; 
v_a_2256_ = lean_ctor_get(v_r_2255_, 0);
v_isSharedCheck_2266_ = !lean_is_exclusive(v_r_2255_);
if (v_isSharedCheck_2266_ == 0)
{
v___x_2258_ = v_r_2255_;
v_isShared_2259_ = v_isSharedCheck_2266_;
goto v_resetjp_2257_;
}
else
{
lean_inc(v_a_2256_);
lean_dec(v_r_2255_);
v___x_2258_ = lean_box(0);
v_isShared_2259_ = v_isSharedCheck_2266_;
goto v_resetjp_2257_;
}
v_resetjp_2257_:
{
lean_object* v___x_2261_; 
lean_inc(v_a_2256_);
if (v_isShared_2259_ == 0)
{
lean_ctor_set_tag(v___x_2258_, 1);
v___x_2261_ = v___x_2258_;
goto v_reusejp_2260_;
}
else
{
lean_object* v_reuseFailAlloc_2265_; 
v_reuseFailAlloc_2265_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2265_, 0, v_a_2256_);
v___x_2261_ = v_reuseFailAlloc_2265_;
goto v_reusejp_2260_;
}
v_reusejp_2260_:
{
lean_object* v___y_2262_; uint8_t v___y_2263_; uint8_t v_tag_2264_; 
{
struct lean_results_1 _res = l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Elab_ComputedFields_overrideConstructors_spec__1_spec__1___redArg___lam__0(v___y_2216_, v_isExporting_2223_, v___x_2239_, v___y_2214_, v___x_2251_, v___x_2261_);
v___y_2262_ = _res.v0;
v___y_2263_ = _res.v1;
}
lean_dec_ref(v___x_2261_);
lean_dec(v___y_2262_);
v_tag_2264_ = 0;
struct lean_results_1 _res = {v_a_2256_, v_tag_2264_};
return _res;
}
}
}
else
{
lean_object* v_a_2267_; lean_object* v___x_2268_; lean_object* v___y_2269_; uint8_t v___y_2270_; uint8_t v_tag_2271_; 
v_a_2267_ = lean_ctor_get(v_r_2255_, 0);
lean_inc(v_a_2267_);
lean_dec_ref_known(v_r_2255_, 1);
v___x_2268_ = lean_box(0);
{
struct lean_results_1 _res = l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Elab_ComputedFields_overrideConstructors_spec__1_spec__1___redArg___lam__0(v___y_2216_, v_isExporting_2223_, v___x_2239_, v___y_2214_, v___x_2251_, v___x_2268_);
v___y_2269_ = _res.v0;
v___y_2270_ = _res.v1;
}
lean_dec(v___y_2269_);
v_tag_2271_ = 1;
struct lean_results_1 _res = {v_a_2267_, v_tag_2271_};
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
LEAN_EXPORT lean_object* l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Elab_ComputedFields_overrideConstructors_spec__1_spec__1___redArg___boxed(lean_object* v_x_2280_, lean_object* v_isExporting_2281_, lean_object* v___y_2282_, lean_object* v___y_2283_, lean_object* v___y_2284_, lean_object* v___y_2285_, lean_object* v___y_2286_, lean_object* v___y_2287_){
_start:
{
uint8_t v_isExporting_boxed_2288_; lean_object* v_res_2289_; 
v_isExporting_boxed_2288_ = lean_unbox(v_isExporting_2281_);
{
struct lean_results_1 _res = l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Elab_ComputedFields_overrideConstructors_spec__1_spec__1___redArg(v_x_2280_, v_isExporting_boxed_2288_, v___y_2282_, v___y_2283_, v___y_2284_, v___y_2285_, v___y_2286_);
v_res_2289_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2289_, 0, _res.v0);
}
lean_dec(v___y_2286_);
lean_dec_ref(v___y_2285_);
lean_dec(v___y_2284_);
lean_dec_ref(v___y_2283_);
lean_dec_ref(v___y_2282_);
return v_res_2289_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_withoutExporting___at___00Lean_Elab_ComputedFields_overrideConstructors_spec__1___redArg(lean_object* v_x_2290_, uint8_t v_when_2291_, lean_object* v___y_2292_, lean_object* v___y_2293_, lean_object* v___y_2294_, lean_object* v___y_2295_, lean_object* v___y_2296_){
_start:
{
if (v_when_2291_ == 0)
{
lean_object* v___x_2298_; 
lean_inc(v___y_2296_);
lean_inc_ref(v___y_2295_);
lean_inc(v___y_2294_);
lean_inc_ref(v___y_2293_);
lean_inc_ref(v___y_2292_);
v___x_2298_ = lean_apply_6(v_x_2290_, v___y_2292_, v___y_2293_, v___y_2294_, v___y_2295_, v___y_2296_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_2298_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_2298_);
lean_dec_ref(v___x_2298_);
return _res;
}
else
{
uint8_t v___x_2299_; 
v___x_2299_ = 0;
return l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Elab_ComputedFields_overrideConstructors_spec__1_spec__1___redArg(v_x_2290_, v___x_2299_, v___y_2292_, v___y_2293_, v___y_2294_, v___y_2295_, v___y_2296_);
}
}
}
LEAN_EXPORT lean_object* l_Lean_withoutExporting___at___00Lean_Elab_ComputedFields_overrideConstructors_spec__1___redArg___boxed(lean_object* v_x_2302_, lean_object* v_when_2303_, lean_object* v___y_2304_, lean_object* v___y_2305_, lean_object* v___y_2306_, lean_object* v___y_2307_, lean_object* v___y_2308_, lean_object* v___y_2309_){
_start:
{
uint8_t v_when_boxed_2310_; lean_object* v_res_2311_; 
v_when_boxed_2310_ = lean_unbox(v_when_2303_);
{
struct lean_results_1 _res = l_Lean_withoutExporting___at___00Lean_Elab_ComputedFields_overrideConstructors_spec__1___redArg(v_x_2302_, v_when_boxed_2310_, v___y_2304_, v___y_2305_, v___y_2306_, v___y_2307_, v___y_2308_);
v_res_2311_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2311_, 0, _res.v0);
}
lean_dec(v___y_2308_);
lean_dec_ref(v___y_2307_);
lean_dec(v___y_2306_);
lean_dec_ref(v___y_2305_);
lean_dec_ref(v___y_2304_);
return v_res_2311_;
}
}
LEAN_EXPORT struct lean_results_1 l_List_forIn_x27_loop___at___00Lean_Elab_ComputedFields_overrideConstructors_spec__2___redArg___lam__1(lean_object* v_params_2312_, lean_object* v___x_2313_, lean_object* v_head_2314_, lean_object* v_compFields_2315_, lean_object* v_lparams_2316_, lean_object* v_levelParams_2317_, lean_object* v___x_2318_, lean_object* v_fields_2319_, lean_object* v_retTy_2320_, lean_object* v___y_2321_, lean_object* v___y_2322_, lean_object* v___y_2323_, lean_object* v___y_2324_, lean_object* v___y_2325_){
_start:
{
lean_object* v___x_2327_; lean_object* v___x_2328_; lean_object* v___f_2329_; uint8_t v___x_2330_; lean_object* v___y_2331_; uint8_t v___y_2332_; 
lean_inc_ref(v_params_2312_);
v___x_2327_ = l_Array_append___redArg(v_params_2312_, v_fields_2319_);
lean_inc_ref(v___x_2313_);
v___x_2328_ = l_Lean_mkAppN(v___x_2313_, v___x_2327_);
lean_inc(v_head_2314_);
v___f_2329_ = lean_alloc_closure((void*)(l_List_forIn_x27_loop___at___00Lean_Elab_ComputedFields_overrideConstructors_spec__2___redArg___lam__0___boxed), 9, 3);
lean_closure_set(v___f_2329_, 0, v_head_2314_);
lean_closure_set(v___f_2329_, 1, v_compFields_2315_);
lean_closure_set(v___f_2329_, 2, v___x_2328_);
v___x_2330_ = 1;
{
struct lean_results_1 _res = l_Lean_withoutExporting___at___00Lean_Elab_ComputedFields_overrideConstructors_spec__1___redArg(v___f_2329_, v___x_2330_, v___y_2321_, v___y_2322_, v___y_2323_, v___y_2324_, v___y_2325_);
v___y_2331_ = _res.v0;
v___y_2332_ = _res.v1;
}
if (v___y_2332_ == 0)
{
lean_object* v___x_2333_; 
v___x_2333_ = lean_infer_type(v___x_2313_, v___y_2322_, v___y_2323_, v___y_2324_, v___y_2325_);
if (lean_ptr_tag(v___x_2333_) == 0)
{
lean_object* v_a_2334_; lean_object* v___x_2336_; uint8_t v_isShared_2337_; uint8_t v_isSharedCheck_2375_; 
v_a_2334_ = lean_ctor_get(v___x_2333_, 0);
v_isSharedCheck_2375_ = !lean_is_exclusive(v___x_2333_);
if (v_isSharedCheck_2375_ == 0)
{
v___x_2336_ = v___x_2333_;
v_isShared_2337_ = v_isSharedCheck_2375_;
goto v_resetjp_2335_;
}
else
{
lean_inc(v_a_2334_);
lean_dec(v___x_2333_);
v___x_2336_ = lean_box(0);
v_isShared_2337_ = v_isSharedCheck_2375_;
goto v_resetjp_2335_;
}
v_resetjp_2335_:
{
lean_object* v___x_2338_; lean_object* v___x_2339_; lean_object* v___x_2340_; lean_object* v___x_2341_; lean_object* v___x_2342_; lean_object* v___x_2343_; lean_object* v___y_2344_; uint8_t v___y_2345_; 
v___x_2338_ = ((lean_object*)(l_List_mapM_loop___at___00Lean_Elab_ComputedFields_mkImplType_spec__1___closed__1));
lean_inc(v_head_2314_);
v___x_2339_ = l_Lean_Name_append(v_head_2314_, v___x_2338_);
v___x_2340_ = l_Lean_mkConst(v___x_2339_, v_lparams_2316_);
v___x_2341_ = l_Array_append___redArg(v_params_2312_, v___y_2331_);
lean_dec(v___y_2331_);
v___x_2342_ = l_Array_append___redArg(v___x_2341_, v_fields_2319_);
v___x_2343_ = l_Lean_mkAppN(v___x_2340_, v___x_2342_);
lean_dec_ref(v___x_2342_);
{
struct lean_results_1 _res = l_Lean_Elab_ComputedFields_mkUnsafeCastTo(v_retTy_2320_, v___x_2343_, v___y_2322_, v___y_2323_, v___y_2324_, v___y_2325_);
v___y_2344_ = _res.v0;
v___y_2345_ = _res.v1;
}
if (v___y_2345_ == 0)
{
uint8_t v___x_2346_; uint8_t v___x_2347_; lean_object* v___y_2348_; uint8_t v___y_2349_; 
v___x_2346_ = 0;
v___x_2347_ = 1;
{
struct lean_results_1 _res = l_Lean_Meta_mkLambdaFVars(v___x_2327_, v___y_2344_, v___x_2346_, v___x_2330_, v___x_2346_, v___x_2330_, v___x_2347_, v___y_2322_, v___y_2323_, v___y_2324_, v___y_2325_);
v___y_2348_ = _res.v0;
v___y_2349_ = _res.v1;
}
lean_dec_ref(v___x_2327_);
if (v___y_2349_ == 0)
{
lean_object* v___x_2350_; lean_object* v___x_2351_; lean_object* v___x_2352_; lean_object* v___x_2353_; uint8_t v___x_2354_; lean_object* v___x_2355_; lean_object* v___x_2356_; lean_object* v___x_2357_; lean_object* v___x_2359_; 
v___x_2350_ = ((lean_object*)(l_Lean_Elab_ComputedFields_overrideCasesOn___closed__1));
lean_inc(v_head_2314_);
v___x_2351_ = l_Lean_Name_append(v_head_2314_, v___x_2350_);
lean_inc_n(v___x_2351_, 2);
v___x_2352_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_2352_, 0, v___x_2351_);
lean_ctor_set(v___x_2352_, 1, v_levelParams_2317_);
lean_ctor_set(v___x_2352_, 2, v_a_2334_);
v___x_2353_ = lean_box(0);
v___x_2354_ = 0;
v___x_2355_ = lean_box(0);
v___x_2356_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2356_, 0, v___x_2351_);
lean_ctor_set(v___x_2356_, 1, v___x_2355_);
v___x_2357_ = lean_alloc_ctor(0, 4, 1);
lean_ctor_set(v___x_2357_, 0, v___x_2352_);
lean_ctor_set(v___x_2357_, 1, v___y_2348_);
lean_ctor_set(v___x_2357_, 2, v___x_2353_);
lean_ctor_set(v___x_2357_, 3, v___x_2356_);
lean_ctor_set_uint8(v___x_2357_, sizeof(void*)*4, v___x_2354_);
if (v_isShared_2337_ == 0)
{
lean_ctor_set_tag(v___x_2336_, 1);
lean_ctor_set(v___x_2336_, 0, v___x_2357_);
v___x_2359_ = v___x_2336_;
goto v_reusejp_2358_;
}
else
{
lean_object* v_reuseFailAlloc_2372_; 
v_reuseFailAlloc_2372_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2372_, 0, v___x_2357_);
v___x_2359_ = v_reuseFailAlloc_2372_;
goto v_reusejp_2358_;
}
v_reusejp_2358_:
{
lean_object* v___y_2360_; uint8_t v___y_2361_; 
{
struct lean_results_1 _res = l_Lean_addDecl(v___x_2359_, v___x_2346_, v___y_2324_, v___y_2325_);
v___y_2360_ = _res.v0;
v___y_2361_ = _res.v1;
}
if (v___y_2361_ == 0)
{
lean_object* v___y_2362_; uint8_t v___y_2363_; 
lean_dec(v___y_2360_);
lean_inc(v___x_2351_);
lean_inc(v_head_2314_);
{
struct lean_results_1 _res = l_Lean_setImplementedBy___at___00Lean_Elab_ComputedFields_overrideCasesOn_spec__6(v_head_2314_, v___x_2351_, v___y_2321_, v___y_2322_, v___y_2323_, v___y_2324_, v___y_2325_);
v___y_2362_ = _res.v0;
v___y_2363_ = _res.v1;
}
if (v___y_2363_ == 0)
{
lean_object* v___y_2364_; uint8_t v___y_2365_; 
lean_dec(v___y_2362_);
{
struct lean_results_1 _res = l_Lean_Elab_ComputedFields_isScalarField(v_head_2314_, v___y_2324_, v___y_2325_);
v___y_2364_ = _res.v0;
v___y_2365_ = _res.v1;
}
if (v___y_2365_ == 0)
{
uint8_t v___x_2366_; 
v___x_2366_ = lean_unbox(v___y_2364_);
lean_dec(v___y_2364_);
if (v___x_2366_ == 0)
{
uint8_t v_tag_2367_; 
lean_dec(v___x_2351_);
v_tag_2367_ = 0;
struct lean_results_1 _res = {v___x_2318_, v_tag_2367_};
return _res;
}
else
{
uint8_t v___x_2368_; 
v___x_2368_ = 0;
return l_Lean_Meta_setInlineAttribute(v___x_2351_, v___x_2368_, v___y_2322_, v___y_2323_, v___y_2324_, v___y_2325_);
}
}
else
{
uint8_t v_tag_2371_; 
lean_dec(v___x_2351_);
v_tag_2371_ = 1;
struct lean_results_1 _res = {v___y_2364_, v_tag_2371_};
return _res;
}
}
else
{
lean_dec(v___x_2351_);
lean_dec(v_head_2314_);
struct lean_results_1 _res = {v___y_2362_, v___y_2363_};
return _res;
}
}
else
{
lean_dec(v___x_2351_);
lean_dec(v_head_2314_);
struct lean_results_1 _res = {v___y_2360_, v___y_2361_};
return _res;
}
}
}
else
{
uint8_t v_tag_2373_; 
lean_del_object(v___x_2336_);
lean_dec(v_a_2334_);
lean_dec(v_levelParams_2317_);
lean_dec(v_head_2314_);
v_tag_2373_ = 1;
struct lean_results_1 _res = {v___y_2348_, v_tag_2373_};
return _res;
}
}
else
{
uint8_t v_tag_2374_; 
lean_del_object(v___x_2336_);
lean_dec(v_a_2334_);
lean_dec_ref(v___x_2327_);
lean_dec(v_levelParams_2317_);
lean_dec(v_head_2314_);
v_tag_2374_ = 1;
struct lean_results_1 _res = {v___y_2344_, v_tag_2374_};
return _res;
}
}
}
else
{
lean_object* v_a_2376_; uint8_t v_tag_2377_; 
lean_dec(v___y_2331_);
lean_dec_ref(v___x_2327_);
lean_dec_ref(v_retTy_2320_);
lean_dec(v_levelParams_2317_);
lean_dec(v_lparams_2316_);
lean_dec(v_head_2314_);
lean_dec_ref(v_params_2312_);
v_a_2376_ = lean_ctor_get(v___x_2333_, 0);
lean_inc(v_a_2376_);
lean_dec_ref_known(v___x_2333_, 1);
v_tag_2377_ = 1;
struct lean_results_1 _res = {v_a_2376_, v_tag_2377_};
return _res;
}
}
else
{
uint8_t v_tag_2378_; 
lean_dec_ref(v___x_2327_);
lean_dec_ref(v_retTy_2320_);
lean_dec(v_levelParams_2317_);
lean_dec(v_lparams_2316_);
lean_dec(v_head_2314_);
lean_dec_ref(v___x_2313_);
lean_dec_ref(v_params_2312_);
v_tag_2378_ = 1;
struct lean_results_1 _res = {v___y_2331_, v_tag_2378_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00Lean_Elab_ComputedFields_overrideConstructors_spec__2___redArg___lam__1___boxed(lean_object* v_params_2379_, lean_object* v___x_2380_, lean_object* v_head_2381_, lean_object* v_compFields_2382_, lean_object* v_lparams_2383_, lean_object* v_levelParams_2384_, lean_object* v___x_2385_, lean_object* v_fields_2386_, lean_object* v_retTy_2387_, lean_object* v___y_2388_, lean_object* v___y_2389_, lean_object* v___y_2390_, lean_object* v___y_2391_, lean_object* v___y_2392_, lean_object* v___y_2393_){
_start:
{
lean_object* v_res_2394_; 
{
struct lean_results_1 _res = l_List_forIn_x27_loop___at___00Lean_Elab_ComputedFields_overrideConstructors_spec__2___redArg___lam__1(v_params_2379_, v___x_2380_, v_head_2381_, v_compFields_2382_, v_lparams_2383_, v_levelParams_2384_, v___x_2385_, v_fields_2386_, v_retTy_2387_, v___y_2388_, v___y_2389_, v___y_2390_, v___y_2391_, v___y_2392_);
v_res_2394_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2394_, 0, _res.v0);
}
lean_dec(v___y_2392_);
lean_dec_ref(v___y_2391_);
lean_dec(v___y_2390_);
lean_dec_ref(v___y_2389_);
lean_dec_ref(v___y_2388_);
lean_dec_ref(v_fields_2386_);
return v_res_2394_;
}
}
LEAN_EXPORT struct lean_results_1 l_List_forIn_x27_loop___at___00Lean_Elab_ComputedFields_overrideConstructors_spec__2___redArg(lean_object* v_lparams_2395_, lean_object* v_params_2396_, lean_object* v_compFields_2397_, lean_object* v_levelParams_2398_, lean_object* v_as_x27_2399_, lean_object* v_b_2400_, lean_object* v___y_2401_, lean_object* v___y_2402_, lean_object* v___y_2403_, lean_object* v___y_2404_, lean_object* v___y_2405_){
_start:
{
if (!lean_is_scalar(v_as_x27_2399_))
{
lean_object* v_head_2408_; lean_object* v_tail_2409_; lean_object* v___x_2410_; lean_object* v___x_2411_; lean_object* v___f_2412_; lean_object* v___x_2413_; lean_object* v___x_2414_; 
v_head_2408_ = lean_ctor_get(v_as_x27_2399_, 0);
v_tail_2409_ = lean_ctor_get(v_as_x27_2399_, 1);
v___x_2410_ = lean_box(0);
lean_inc_n(v_lparams_2395_, 2);
lean_inc_n(v_head_2408_, 2);
v___x_2411_ = l_Lean_mkConst(v_head_2408_, v_lparams_2395_);
lean_inc(v_levelParams_2398_);
lean_inc_ref(v_compFields_2397_);
lean_inc_ref(v___x_2411_);
lean_inc_ref(v_params_2396_);
v___f_2412_ = lean_alloc_closure((void*)(l_List_forIn_x27_loop___at___00Lean_Elab_ComputedFields_overrideConstructors_spec__2___redArg___lam__1___boxed), 15, 7);
lean_closure_set(v___f_2412_, 0, v_params_2396_);
lean_closure_set(v___f_2412_, 1, v___x_2411_);
lean_closure_set(v___f_2412_, 2, v_head_2408_);
lean_closure_set(v___f_2412_, 3, v_compFields_2397_);
lean_closure_set(v___f_2412_, 4, v_lparams_2395_);
lean_closure_set(v___f_2412_, 5, v_levelParams_2398_);
lean_closure_set(v___f_2412_, 6, v___x_2410_);
v___x_2413_ = l_Lean_mkAppN(v___x_2411_, v_params_2396_);
v___x_2414_ = lean_infer_type(v___x_2413_, v___y_2402_, v___y_2403_, v___y_2404_, v___y_2405_);
if (lean_ptr_tag(v___x_2414_) == 0)
{
lean_object* v_a_2415_; uint8_t v___x_2416_; lean_object* v___y_2417_; uint8_t v___y_2418_; 
v_a_2415_ = lean_ctor_get(v___x_2414_, 0);
lean_inc(v_a_2415_);
lean_dec_ref_known(v___x_2414_, 1);
v___x_2416_ = 0;
{
struct lean_results_1 _res = l_Lean_Meta_forallTelescope___at___00Lean_Elab_ComputedFields_mkImplType_spec__0___redArg(v_a_2415_, v___f_2412_, v___x_2416_, v___y_2401_, v___y_2402_, v___y_2403_, v___y_2404_, v___y_2405_);
v___y_2417_ = _res.v0;
v___y_2418_ = _res.v1;
}
if (v___y_2418_ == 0)
{
lean_dec(v___y_2417_);
v_as_x27_2399_ = v_tail_2409_;
v_b_2400_ = v___x_2410_;
goto _start;
}
else
{
lean_dec(v_levelParams_2398_);
lean_dec_ref(v_compFields_2397_);
lean_dec_ref(v_params_2396_);
lean_dec(v_lparams_2395_);
struct lean_results_1 _res = {v___y_2417_, v___y_2418_};
return _res;
}
}
else
{
lean_object* v_a_2421_; uint8_t v_tag_2422_; 
lean_dec_ref(v___f_2412_);
lean_dec(v_levelParams_2398_);
lean_dec_ref(v_compFields_2397_);
lean_dec_ref(v_params_2396_);
lean_dec(v_lparams_2395_);
v_a_2421_ = lean_ctor_get(v___x_2414_, 0);
lean_inc(v_a_2421_);
lean_dec_ref_known(v___x_2414_, 1);
v_tag_2422_ = 1;
struct lean_results_1 _res = {v_a_2421_, v_tag_2422_};
return _res;
}
}
else
{
uint8_t v_tag_2407_; 
lean_dec(v_levelParams_2398_);
lean_dec_ref(v_compFields_2397_);
lean_dec_ref(v_params_2396_);
lean_dec(v_lparams_2395_);
v_tag_2407_ = 0;
struct lean_results_1 _res = {v_b_2400_, v_tag_2407_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00Lean_Elab_ComputedFields_overrideConstructors_spec__2___redArg___boxed(lean_object* v_lparams_2423_, lean_object* v_params_2424_, lean_object* v_compFields_2425_, lean_object* v_levelParams_2426_, lean_object* v_as_x27_2427_, lean_object* v_b_2428_, lean_object* v___y_2429_, lean_object* v___y_2430_, lean_object* v___y_2431_, lean_object* v___y_2432_, lean_object* v___y_2433_, lean_object* v___y_2434_){
_start:
{
lean_object* v_res_2435_; 
{
struct lean_results_1 _res = l_List_forIn_x27_loop___at___00Lean_Elab_ComputedFields_overrideConstructors_spec__2___redArg(v_lparams_2423_, v_params_2424_, v_compFields_2425_, v_levelParams_2426_, v_as_x27_2427_, v_b_2428_, v___y_2429_, v___y_2430_, v___y_2431_, v___y_2432_, v___y_2433_);
v_res_2435_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2435_, 0, _res.v0);
}
lean_dec(v___y_2433_);
lean_dec_ref(v___y_2432_);
lean_dec(v___y_2431_);
lean_dec_ref(v___y_2430_);
lean_dec_ref(v___y_2429_);
lean_dec(v_as_x27_2427_);
return v_res_2435_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_ComputedFields_overrideConstructors(lean_object* v_a_2436_, lean_object* v_a_2437_, lean_object* v_a_2438_, lean_object* v_a_2439_, lean_object* v_a_2440_){
_start:
{
lean_object* v_toInductiveVal_2442_; lean_object* v_toConstantVal_2443_; lean_object* v_lparams_2444_; lean_object* v_params_2445_; lean_object* v_compFields_2446_; lean_object* v_ctors_2447_; lean_object* v_levelParams_2448_; lean_object* v___x_2449_; lean_object* v___y_2450_; uint8_t v___y_2451_; 
v_toInductiveVal_2442_ = lean_ctor_get(v_a_2436_, 0);
v_toConstantVal_2443_ = lean_ctor_get(v_toInductiveVal_2442_, 0);
v_lparams_2444_ = lean_ctor_get(v_a_2436_, 1);
v_params_2445_ = lean_ctor_get(v_a_2436_, 2);
v_compFields_2446_ = lean_ctor_get(v_a_2436_, 3);
v_ctors_2447_ = lean_ctor_get(v_toInductiveVal_2442_, 4);
v_levelParams_2448_ = lean_ctor_get(v_toConstantVal_2443_, 1);
v___x_2449_ = lean_box(0);
lean_inc(v_levelParams_2448_);
lean_inc_ref(v_compFields_2446_);
lean_inc_ref(v_params_2445_);
lean_inc(v_lparams_2444_);
{
struct lean_results_1 _res = l_List_forIn_x27_loop___at___00Lean_Elab_ComputedFields_overrideConstructors_spec__2___redArg(v_lparams_2444_, v_params_2445_, v_compFields_2446_, v_levelParams_2448_, v_ctors_2447_, v___x_2449_, v_a_2436_, v_a_2437_, v_a_2438_, v_a_2439_, v_a_2440_);
v___y_2450_ = _res.v0;
v___y_2451_ = _res.v1;
}
if (v___y_2451_ == 0)
{
uint8_t v_tag_2452_; 
lean_dec(v___y_2450_);
v_tag_2452_ = 0;
struct lean_results_1 _res = {v___x_2449_, v_tag_2452_};
return _res;
}
else
{
struct lean_results_1 _res = {v___y_2450_, v___y_2451_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_ComputedFields_overrideConstructors___boxed(lean_object* v_a_2453_, lean_object* v_a_2454_, lean_object* v_a_2455_, lean_object* v_a_2456_, lean_object* v_a_2457_, lean_object* v_a_2458_){
_start:
{
lean_object* v_res_2459_; 
{
struct lean_results_1 _res = l_Lean_Elab_ComputedFields_overrideConstructors(v_a_2453_, v_a_2454_, v_a_2455_, v_a_2456_, v_a_2457_);
v_res_2459_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2459_, 0, _res.v0);
}
lean_dec(v_a_2457_);
lean_dec_ref(v_a_2456_);
lean_dec(v_a_2455_);
lean_dec_ref(v_a_2454_);
lean_dec_ref(v_a_2453_);
return v_res_2459_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_ComputedFields_overrideConstructors_spec__0(lean_object* v___x_2460_, size_t v_sz_2461_, size_t v_i_2462_, lean_object* v_bs_2463_, lean_object* v___y_2464_, lean_object* v___y_2465_, lean_object* v___y_2466_, lean_object* v___y_2467_, lean_object* v___y_2468_){
_start:
{
return l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_ComputedFields_overrideConstructors_spec__0___redArg(v___x_2460_, v_sz_2461_, v_i_2462_, v_bs_2463_, v___y_2465_, v___y_2466_, v___y_2467_, v___y_2468_);
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_ComputedFields_overrideConstructors_spec__0___boxed(lean_object* v___x_2472_, lean_object* v_sz_2473_, lean_object* v_i_2474_, lean_object* v_bs_2475_, lean_object* v___y_2476_, lean_object* v___y_2477_, lean_object* v___y_2478_, lean_object* v___y_2479_, lean_object* v___y_2480_, lean_object* v___y_2481_){
_start:
{
size_t v_sz_boxed_2482_; size_t v_i_boxed_2483_; lean_object* v_res_2484_; 
v_sz_boxed_2482_ = lean_unbox_usize(v_sz_2473_);
lean_dec(v_sz_2473_);
v_i_boxed_2483_ = lean_unbox_usize(v_i_2474_);
lean_dec(v_i_2474_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_ComputedFields_overrideConstructors_spec__0(v___x_2472_, v_sz_boxed_2482_, v_i_boxed_2483_, v_bs_2475_, v___y_2476_, v___y_2477_, v___y_2478_, v___y_2479_, v___y_2480_);
v_res_2484_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2484_, 0, _res.v0);
}
lean_dec(v___y_2480_);
lean_dec_ref(v___y_2479_);
lean_dec(v___y_2478_);
lean_dec_ref(v___y_2477_);
lean_dec_ref(v___y_2476_);
return v_res_2484_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_withoutExporting___at___00Lean_Elab_ComputedFields_overrideConstructors_spec__1(lean_object* v_00_u03b1_2485_, lean_object* v_x_2486_, uint8_t v_when_2487_, lean_object* v___y_2488_, lean_object* v___y_2489_, lean_object* v___y_2490_, lean_object* v___y_2491_, lean_object* v___y_2492_){
_start:
{
return l_Lean_withoutExporting___at___00Lean_Elab_ComputedFields_overrideConstructors_spec__1___redArg(v_x_2486_, v_when_2487_, v___y_2488_, v___y_2489_, v___y_2490_, v___y_2491_, v___y_2492_);
}
}
LEAN_EXPORT lean_object* l_Lean_withoutExporting___at___00Lean_Elab_ComputedFields_overrideConstructors_spec__1___boxed(lean_object* v_00_u03b1_2496_, lean_object* v_x_2497_, lean_object* v_when_2498_, lean_object* v___y_2499_, lean_object* v___y_2500_, lean_object* v___y_2501_, lean_object* v___y_2502_, lean_object* v___y_2503_, lean_object* v___y_2504_){
_start:
{
uint8_t v_when_boxed_2505_; lean_object* v_res_2506_; 
v_when_boxed_2505_ = lean_unbox(v_when_2498_);
{
struct lean_results_1 _res = l_Lean_withoutExporting___at___00Lean_Elab_ComputedFields_overrideConstructors_spec__1(v_00_u03b1_2496_, v_x_2497_, v_when_boxed_2505_, v___y_2499_, v___y_2500_, v___y_2501_, v___y_2502_, v___y_2503_);
v_res_2506_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2506_, 0, _res.v0);
}
lean_dec(v___y_2503_);
lean_dec_ref(v___y_2502_);
lean_dec(v___y_2501_);
lean_dec_ref(v___y_2500_);
lean_dec_ref(v___y_2499_);
return v_res_2506_;
}
}
LEAN_EXPORT struct lean_results_1 l_List_forIn_x27_loop___at___00Lean_Elab_ComputedFields_overrideConstructors_spec__2(lean_object* v_lparams_2507_, lean_object* v_params_2508_, lean_object* v_compFields_2509_, lean_object* v_levelParams_2510_, lean_object* v_as_2511_, lean_object* v_as_x27_2512_, lean_object* v_b_2513_, lean_object* v_a_2514_, lean_object* v___y_2515_, lean_object* v___y_2516_, lean_object* v___y_2517_, lean_object* v___y_2518_, lean_object* v___y_2519_){
_start:
{
return l_List_forIn_x27_loop___at___00Lean_Elab_ComputedFields_overrideConstructors_spec__2___redArg(v_lparams_2507_, v_params_2508_, v_compFields_2509_, v_levelParams_2510_, v_as_x27_2512_, v_b_2513_, v___y_2515_, v___y_2516_, v___y_2517_, v___y_2518_, v___y_2519_);
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00Lean_Elab_ComputedFields_overrideConstructors_spec__2___boxed(lean_object* v_lparams_2523_, lean_object* v_params_2524_, lean_object* v_compFields_2525_, lean_object* v_levelParams_2526_, lean_object* v_as_2527_, lean_object* v_as_x27_2528_, lean_object* v_b_2529_, lean_object* v_a_2530_, lean_object* v___y_2531_, lean_object* v___y_2532_, lean_object* v___y_2533_, lean_object* v___y_2534_, lean_object* v___y_2535_, lean_object* v___y_2536_){
_start:
{
lean_object* v_res_2537_; 
{
struct lean_results_1 _res = l_List_forIn_x27_loop___at___00Lean_Elab_ComputedFields_overrideConstructors_spec__2(v_lparams_2523_, v_params_2524_, v_compFields_2525_, v_levelParams_2526_, v_as_2527_, v_as_x27_2528_, v_b_2529_, v_a_2530_, v___y_2531_, v___y_2532_, v___y_2533_, v___y_2534_, v___y_2535_);
v_res_2537_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2537_, 0, _res.v0);
}
lean_dec(v___y_2535_);
lean_dec_ref(v___y_2534_);
lean_dec(v___y_2533_);
lean_dec_ref(v___y_2532_);
lean_dec_ref(v___y_2531_);
lean_dec(v_as_x27_2528_);
lean_dec(v_as_2527_);
return v_res_2537_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Elab_ComputedFields_overrideConstructors_spec__1_spec__1(lean_object* v_00_u03b1_2538_, lean_object* v_x_2539_, uint8_t v_isExporting_2540_, lean_object* v___y_2541_, lean_object* v___y_2542_, lean_object* v___y_2543_, lean_object* v___y_2544_, lean_object* v___y_2545_){
_start:
{
return l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Elab_ComputedFields_overrideConstructors_spec__1_spec__1___redArg(v_x_2539_, v_isExporting_2540_, v___y_2541_, v___y_2542_, v___y_2543_, v___y_2544_, v___y_2545_);
}
}
LEAN_EXPORT lean_object* l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Elab_ComputedFields_overrideConstructors_spec__1_spec__1___boxed(lean_object* v_00_u03b1_2549_, lean_object* v_x_2550_, lean_object* v_isExporting_2551_, lean_object* v___y_2552_, lean_object* v___y_2553_, lean_object* v___y_2554_, lean_object* v___y_2555_, lean_object* v___y_2556_, lean_object* v___y_2557_){
_start:
{
uint8_t v_isExporting_boxed_2558_; lean_object* v_res_2559_; 
v_isExporting_boxed_2558_ = lean_unbox(v_isExporting_2551_);
{
struct lean_results_1 _res = l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Elab_ComputedFields_overrideConstructors_spec__1_spec__1(v_00_u03b1_2549_, v_x_2550_, v_isExporting_boxed_2558_, v___y_2552_, v___y_2553_, v___y_2554_, v___y_2555_, v___y_2556_);
v_res_2559_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2559_, 0, _res.v0);
}
lean_dec(v___y_2556_);
lean_dec_ref(v___y_2555_);
lean_dec(v___y_2554_);
lean_dec_ref(v___y_2553_);
lean_dec_ref(v___y_2552_);
return v_res_2559_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_ComputedFields_overrideComputedFields_spec__0___lam__0(lean_object* v_v_2560_, lean_object* v_compFieldVars_2561_, lean_object* v___x_2562_, uint8_t v___x_2563_, lean_object* v_params_2564_, lean_object* v___x_2565_, lean_object* v_a_2566_, uint8_t v___x_2567_, lean_object* v_fields_2568_, lean_object* v_x_2569_, lean_object* v___y_2570_, lean_object* v___y_2571_, lean_object* v___y_2572_, lean_object* v___y_2573_, lean_object* v___y_2574_){
_start:
{
lean_object* v___y_2576_; uint8_t v___y_2577_; 
{
struct lean_results_1 _res = l_Lean_Elab_ComputedFields_isScalarField(v_v_2560_, v___y_2573_, v___y_2574_);
v___y_2576_ = _res.v0;
v___y_2577_ = _res.v1;
}
if (v___y_2577_ == 0)
{
uint8_t v___x_2578_; 
v___x_2578_ = lean_unbox(v___y_2576_);
if (v___x_2578_ == 0)
{
lean_object* v___x_2579_; uint8_t v___x_2580_; uint8_t v___x_2581_; uint8_t v___x_2582_; lean_object* v___y_2583_; uint8_t v___y_2584_; 
lean_dec(v_a_2566_);
lean_dec_ref(v___x_2565_);
lean_dec_ref(v_params_2564_);
v___x_2579_ = l_Array_append___redArg(v_compFieldVars_2561_, v_fields_2568_);
v___x_2580_ = 1;
v___x_2581_ = lean_unbox(v___y_2576_);
v___x_2582_ = lean_unbox(v___y_2576_);
lean_dec(v___y_2576_);
{
struct lean_results_1 _res = l_Lean_Meta_mkLambdaFVars(v___x_2579_, v___x_2562_, v___x_2581_, v___x_2563_, v___x_2582_, v___x_2563_, v___x_2580_, v___y_2571_, v___y_2572_, v___y_2573_, v___y_2574_);
v___y_2583_ = _res.v0;
v___y_2584_ = _res.v1;
}
lean_dec_ref(v___x_2579_);
struct lean_results_1 _res = {v___y_2583_, v___y_2584_};
return _res;
}
else
{
lean_object* v___x_2585_; lean_object* v___x_2586_; lean_object* v___y_2587_; uint8_t v___y_2588_; 
lean_dec(v___y_2576_);
lean_dec_ref(v___x_2562_);
lean_dec_ref(v_compFieldVars_2561_);
v___x_2585_ = l_Array_append___redArg(v_params_2564_, v_fields_2568_);
v___x_2586_ = l_Lean_mkAppN(v___x_2565_, v___x_2585_);
lean_dec_ref(v___x_2585_);
{
struct lean_results_1 _res = l_Lean_Elab_ComputedFields_getComputedFieldValue(v_a_2566_, v___x_2586_, v___y_2571_, v___y_2572_, v___y_2573_, v___y_2574_);
v___y_2587_ = _res.v0;
v___y_2588_ = _res.v1;
}
if (v___y_2588_ == 0)
{
uint8_t v___x_2589_; 
v___x_2589_ = 1;
return l_Lean_Meta_mkLambdaFVars(v_fields_2568_, v___y_2587_, v___x_2567_, v___x_2563_, v___x_2567_, v___x_2563_, v___x_2589_, v___y_2571_, v___y_2572_, v___y_2573_, v___y_2574_);
}
else
{
struct lean_results_1 _res = {v___y_2587_, v___y_2588_};
return _res;
}
}
}
else
{
uint8_t v_tag_2592_; 
lean_dec(v_a_2566_);
lean_dec_ref(v___x_2565_);
lean_dec_ref(v_params_2564_);
lean_dec_ref(v___x_2562_);
lean_dec_ref(v_compFieldVars_2561_);
v_tag_2592_ = 1;
struct lean_results_1 _res = {v___y_2576_, v_tag_2592_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_ComputedFields_overrideComputedFields_spec__0___lam__0___boxed(lean_object* v_v_2593_, lean_object* v_compFieldVars_2594_, lean_object* v___x_2595_, lean_object* v___x_2596_, lean_object* v_params_2597_, lean_object* v___x_2598_, lean_object* v_a_2599_, lean_object* v___x_2600_, lean_object* v_fields_2601_, lean_object* v_x_2602_, lean_object* v___y_2603_, lean_object* v___y_2604_, lean_object* v___y_2605_, lean_object* v___y_2606_, lean_object* v___y_2607_, lean_object* v___y_2608_){
_start:
{
uint8_t v___x_11578__boxed_2609_; uint8_t v___x_11581__boxed_2610_; lean_object* v_res_2611_; 
v___x_11578__boxed_2609_ = lean_unbox(v___x_2596_);
v___x_11581__boxed_2610_ = lean_unbox(v___x_2600_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_ComputedFields_overrideComputedFields_spec__0___lam__0(v_v_2593_, v_compFieldVars_2594_, v___x_2595_, v___x_11578__boxed_2609_, v_params_2597_, v___x_2598_, v_a_2599_, v___x_11581__boxed_2610_, v_fields_2601_, v_x_2602_, v___y_2603_, v___y_2604_, v___y_2605_, v___y_2606_, v___y_2607_);
v_res_2611_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2611_, 0, _res.v0);
}
lean_dec(v___y_2607_);
lean_dec_ref(v___y_2606_);
lean_dec(v___y_2605_);
lean_dec_ref(v___y_2604_);
lean_dec_ref(v___y_2603_);
lean_dec_ref(v_x_2602_);
lean_dec_ref(v_fields_2601_);
return v_res_2611_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_ComputedFields_overrideComputedFields_spec__0(lean_object* v_lparams_2612_, lean_object* v_compFieldVars_2613_, lean_object* v___x_2614_, lean_object* v___x_2615_, lean_object* v___x_2616_, lean_object* v_params_2617_, lean_object* v_a_2618_, uint8_t v___x_2619_, size_t v_sz_2620_, size_t v_i_2621_, lean_object* v_bs_2622_, lean_object* v___y_2623_, lean_object* v___y_2624_, lean_object* v___y_2625_, lean_object* v___y_2626_, lean_object* v___y_2627_){
_start:
{
uint8_t v___x_2629_; 
v___x_2629_ = lean_usize_dec_lt(v_i_2621_, v_sz_2620_);
if (v___x_2629_ == 0)
{
uint8_t v_tag_2630_; 
lean_dec(v_a_2618_);
lean_dec_ref(v_params_2617_);
lean_dec_ref(v___x_2614_);
lean_dec_ref(v_compFieldVars_2613_);
lean_dec(v_lparams_2612_);
v_tag_2630_ = 0;
struct lean_results_1 _res = {v_bs_2622_, v_tag_2630_};
return _res;
}
else
{
uint8_t v___x_2631_; lean_object* v_v_2632_; lean_object* v___x_2633_; lean_object* v_bs_x27_2634_; lean_object* v___x_2635_; lean_object* v___x_2636_; lean_object* v___x_2637_; lean_object* v___f_2638_; lean_object* v___x_2639_; lean_object* v___x_2640_; 
v___x_2631_ = lean_nat_dec_lt(v___x_2615_, v___x_2616_);
v_v_2632_ = lean_array_uget(v_bs_2622_, v_i_2621_);
v___x_2633_ = lean_unsigned_to_nat(0u);
v_bs_x27_2634_ = lean_array_uset(v_bs_2622_, v_i_2621_, v___x_2633_);
lean_inc(v_lparams_2612_);
lean_inc(v_v_2632_);
v___x_2635_ = l_Lean_mkConst(v_v_2632_, v_lparams_2612_);
v___x_2636_ = lean_box(v___x_2631_);
v___x_2637_ = lean_box(v___x_2619_);
lean_inc(v_a_2618_);
lean_inc_ref(v___x_2635_);
lean_inc_ref(v_params_2617_);
lean_inc_ref(v___x_2614_);
lean_inc_ref(v_compFieldVars_2613_);
v___f_2638_ = lean_alloc_closure((void*)(l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_ComputedFields_overrideComputedFields_spec__0___lam__0___boxed), 16, 8);
lean_closure_set(v___f_2638_, 0, v_v_2632_);
lean_closure_set(v___f_2638_, 1, v_compFieldVars_2613_);
lean_closure_set(v___f_2638_, 2, v___x_2614_);
lean_closure_set(v___f_2638_, 3, v___x_2636_);
lean_closure_set(v___f_2638_, 4, v_params_2617_);
lean_closure_set(v___f_2638_, 5, v___x_2635_);
lean_closure_set(v___f_2638_, 6, v_a_2618_);
lean_closure_set(v___f_2638_, 7, v___x_2637_);
v___x_2639_ = l_Lean_mkAppN(v___x_2635_, v_params_2617_);
v___x_2640_ = lean_infer_type(v___x_2639_, v___y_2624_, v___y_2625_, v___y_2626_, v___y_2627_);
if (lean_ptr_tag(v___x_2640_) == 0)
{
lean_object* v_a_2641_; lean_object* v___y_2642_; uint8_t v___y_2643_; 
v_a_2641_ = lean_ctor_get(v___x_2640_, 0);
lean_inc(v_a_2641_);
lean_dec_ref_known(v___x_2640_, 1);
{
struct lean_results_1 _res = l_Lean_Meta_forallTelescope___at___00Lean_Elab_ComputedFields_mkImplType_spec__0___redArg(v_a_2641_, v___f_2638_, v___x_2619_, v___y_2623_, v___y_2624_, v___y_2625_, v___y_2626_, v___y_2627_);
v___y_2642_ = _res.v0;
v___y_2643_ = _res.v1;
}
if (v___y_2643_ == 0)
{
size_t v___x_2644_; size_t v___x_2645_; lean_object* v___x_2646_; 
v___x_2644_ = ((size_t)1ULL);
v___x_2645_ = lean_usize_add(v_i_2621_, v___x_2644_);
v___x_2646_ = lean_array_uset(v_bs_x27_2634_, v_i_2621_, v___y_2642_);
v_i_2621_ = v___x_2645_;
v_bs_2622_ = v___x_2646_;
goto _start;
}
else
{
uint8_t v_tag_2649_; 
lean_dec_ref(v_bs_x27_2634_);
lean_dec(v_a_2618_);
lean_dec_ref(v_params_2617_);
lean_dec_ref(v___x_2614_);
lean_dec_ref(v_compFieldVars_2613_);
lean_dec(v_lparams_2612_);
v_tag_2649_ = 1;
struct lean_results_1 _res = {v___y_2642_, v_tag_2649_};
return _res;
}
}
else
{
lean_object* v_a_2650_; uint8_t v_tag_2651_; 
lean_dec_ref(v___f_2638_);
lean_dec_ref(v_bs_x27_2634_);
lean_dec(v_a_2618_);
lean_dec_ref(v_params_2617_);
lean_dec_ref(v___x_2614_);
lean_dec_ref(v_compFieldVars_2613_);
lean_dec(v_lparams_2612_);
v_a_2650_ = lean_ctor_get(v___x_2640_, 0);
lean_inc(v_a_2650_);
lean_dec_ref_known(v___x_2640_, 1);
v_tag_2651_ = 1;
struct lean_results_1 _res = {v_a_2650_, v_tag_2651_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_ComputedFields_overrideComputedFields_spec__0___boxed(lean_object** _args){
lean_object* v_lparams_2652_ = _args[0];
lean_object* v_compFieldVars_2653_ = _args[1];
lean_object* v___x_2654_ = _args[2];
lean_object* v___x_2655_ = _args[3];
lean_object* v___x_2656_ = _args[4];
lean_object* v_params_2657_ = _args[5];
lean_object* v_a_2658_ = _args[6];
lean_object* v___x_2659_ = _args[7];
lean_object* v_sz_2660_ = _args[8];
lean_object* v_i_2661_ = _args[9];
lean_object* v_bs_2662_ = _args[10];
lean_object* v___y_2663_ = _args[11];
lean_object* v___y_2664_ = _args[12];
lean_object* v___y_2665_ = _args[13];
lean_object* v___y_2666_ = _args[14];
lean_object* v___y_2667_ = _args[15];
lean_object* v___y_2668_ = _args[16];
_start:
{
uint8_t v___x_11662__boxed_2669_; size_t v_sz_boxed_2670_; size_t v_i_boxed_2671_; lean_object* v_res_2672_; 
v___x_11662__boxed_2669_ = lean_unbox(v___x_2659_);
v_sz_boxed_2670_ = lean_unbox_usize(v_sz_2660_);
lean_dec(v_sz_2660_);
v_i_boxed_2671_ = lean_unbox_usize(v_i_2661_);
lean_dec(v_i_2661_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_ComputedFields_overrideComputedFields_spec__0(v_lparams_2652_, v_compFieldVars_2653_, v___x_2654_, v___x_2655_, v___x_2656_, v_params_2657_, v_a_2658_, v___x_11662__boxed_2669_, v_sz_boxed_2670_, v_i_boxed_2671_, v_bs_2662_, v___y_2663_, v___y_2664_, v___y_2665_, v___y_2666_, v___y_2667_);
v_res_2672_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2672_, 0, _res.v0);
}
lean_dec(v___y_2667_);
lean_dec_ref(v___y_2666_);
lean_dec(v___y_2665_);
lean_dec_ref(v___y_2664_);
lean_dec_ref(v___y_2663_);
lean_dec(v___x_2656_);
lean_dec(v___x_2655_);
return v_res_2672_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_ComputedFields_overrideComputedFields_spec__1(size_t v_sz_2673_, size_t v_i_2674_, lean_object* v_bs_2675_){
_start:
{
uint8_t v___x_2676_; 
v___x_2676_ = lean_usize_dec_lt(v_i_2674_, v_sz_2673_);
if (v___x_2676_ == 0)
{
return v_bs_2675_;
}
else
{
lean_object* v_v_2677_; lean_object* v___x_2678_; lean_object* v_bs_x27_2679_; lean_object* v___x_2680_; size_t v___x_2681_; size_t v___x_2682_; lean_object* v___x_2683_; 
v_v_2677_ = lean_array_uget(v_bs_2675_, v_i_2674_);
v___x_2678_ = lean_unsigned_to_nat(0u);
v_bs_x27_2679_ = lean_array_uset(v_bs_2675_, v_i_2674_, v___x_2678_);
v___x_2680_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2680_, 0, v_v_2677_);
v___x_2681_ = ((size_t)1ULL);
v___x_2682_ = lean_usize_add(v_i_2674_, v___x_2681_);
v___x_2683_ = lean_array_uset(v_bs_x27_2679_, v_i_2674_, v___x_2680_);
v_i_2674_ = v___x_2682_;
v_bs_2675_ = v___x_2683_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_ComputedFields_overrideComputedFields_spec__1___boxed(lean_object* v_sz_2685_, lean_object* v_i_2686_, lean_object* v_bs_2687_){
_start:
{
size_t v_sz_boxed_2688_; size_t v_i_boxed_2689_; lean_object* v_res_2690_; 
v_sz_boxed_2688_ = lean_unbox_usize(v_sz_2685_);
lean_dec(v_sz_2685_);
v_i_boxed_2689_ = lean_unbox_usize(v_i_2686_);
lean_dec(v_i_2686_);
v_res_2690_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_ComputedFields_overrideComputedFields_spec__1(v_sz_boxed_2688_, v_i_boxed_2689_, v_bs_2687_);
return v_res_2690_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_ComputedFields_overrideComputedFields_spec__2_spec__2(lean_object* v_ctors_2693_, lean_object* v_lparams_2694_, lean_object* v_compFieldVars_2695_, lean_object* v_params_2696_, lean_object* v_val_2697_, lean_object* v___x_2698_, lean_object* v_indices_2699_, lean_object* v_xImpl_2700_, lean_object* v___x_2701_, lean_object* v_levelParams_2702_, lean_object* v_as_2703_, size_t v_sz_2704_, size_t v_i_2705_, lean_object* v_b_2706_, lean_object* v___y_2707_, lean_object* v___y_2708_, lean_object* v___y_2709_, lean_object* v___y_2710_, lean_object* v___y_2711_){
_start:
{
lean_object* v_a_2714_; uint8_t v___x_2719_; 
v___x_2719_ = lean_usize_dec_lt(v_i_2705_, v_sz_2704_);
if (v___x_2719_ == 0)
{
uint8_t v_tag_2720_; 
lean_dec(v_levelParams_2702_);
lean_dec(v___x_2701_);
lean_dec_ref(v_xImpl_2700_);
lean_dec_ref(v_indices_2699_);
lean_dec_ref(v___x_2698_);
lean_dec_ref(v_val_2697_);
lean_dec_ref(v_params_2696_);
lean_dec_ref(v_compFieldVars_2695_);
lean_dec(v_lparams_2694_);
lean_dec(v_ctors_2693_);
v_tag_2720_ = 0;
struct lean_results_1 _res = {v_b_2706_, v_tag_2720_};
return _res;
}
else
{
lean_object* v_array_2721_; lean_object* v_start_2722_; lean_object* v_stop_2723_; uint8_t v___x_2724_; 
v_array_2721_ = lean_ctor_get(v_b_2706_, 0);
v_start_2722_ = lean_ctor_get(v_b_2706_, 1);
v_stop_2723_ = lean_ctor_get(v_b_2706_, 2);
v___x_2724_ = lean_nat_dec_lt(v_start_2722_, v_stop_2723_);
if (v___x_2724_ == 0)
{
uint8_t v_tag_2725_; 
lean_dec(v_levelParams_2702_);
lean_dec(v___x_2701_);
lean_dec_ref(v_xImpl_2700_);
lean_dec_ref(v_indices_2699_);
lean_dec_ref(v___x_2698_);
lean_dec_ref(v_val_2697_);
lean_dec_ref(v_params_2696_);
lean_dec_ref(v_compFieldVars_2695_);
lean_dec(v_lparams_2694_);
lean_dec(v_ctors_2693_);
v_tag_2725_ = 0;
struct lean_results_1 _res = {v_b_2706_, v_tag_2725_};
return _res;
}
else
{
lean_object* v___x_2727_; uint8_t v_isShared_2728_; uint8_t v_isSharedCheck_2830_; 
lean_inc(v_stop_2723_);
lean_inc(v_start_2722_);
lean_inc_ref(v_array_2721_);
v_isSharedCheck_2830_ = !lean_is_exclusive(v_b_2706_);
if (v_isSharedCheck_2830_ == 0)
{
lean_object* v_unused_2831_; lean_object* v_unused_2832_; lean_object* v_unused_2833_; 
v_unused_2831_ = lean_ctor_get(v_b_2706_, 2);
lean_dec(v_unused_2831_);
v_unused_2832_ = lean_ctor_get(v_b_2706_, 1);
lean_dec(v_unused_2832_);
v_unused_2833_ = lean_ctor_get(v_b_2706_, 0);
lean_dec(v_unused_2833_);
v___x_2727_ = v_b_2706_;
v_isShared_2728_ = v_isSharedCheck_2830_;
goto v_resetjp_2726_;
}
else
{
lean_dec(v_b_2706_);
v___x_2727_ = lean_box(0);
v_isShared_2728_ = v_isSharedCheck_2830_;
goto v_resetjp_2726_;
}
v_resetjp_2726_:
{
lean_object* v_a_2729_; lean_object* v___x_2730_; lean_object* v___x_2731_; lean_object* v___x_2732_; lean_object* v___x_2734_; 
v_a_2729_ = lean_array_uget_borrowed(v_as_2703_, v_i_2705_);
v___x_2730_ = lean_array_fget(v_array_2721_, v_start_2722_);
v___x_2731_ = lean_unsigned_to_nat(1u);
v___x_2732_ = lean_nat_add(v_start_2722_, v___x_2731_);
lean_inc(v_stop_2723_);
if (v_isShared_2728_ == 0)
{
lean_ctor_set(v___x_2727_, 1, v___x_2732_);
v___x_2734_ = v___x_2727_;
goto v_reusejp_2733_;
}
else
{
lean_object* v_reuseFailAlloc_2829_; 
v_reuseFailAlloc_2829_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_2829_, 0, v_array_2721_);
lean_ctor_set(v_reuseFailAlloc_2829_, 1, v___x_2732_);
lean_ctor_set(v_reuseFailAlloc_2829_, 2, v_stop_2723_);
v___x_2734_ = v_reuseFailAlloc_2829_;
goto v_reusejp_2733_;
}
v_reusejp_2733_:
{
lean_object* v___x_2735_; lean_object* v_env_2736_; uint8_t v___x_2737_; 
v___x_2735_ = lean_st_ref_get(v___y_2711_);
v_env_2736_ = lean_ctor_get(v___x_2735_, 0);
lean_inc_ref(v_env_2736_);
lean_dec(v___x_2735_);
lean_inc(v_a_2729_);
v___x_2737_ = l_Lean_isExtern(v_env_2736_, v_a_2729_);
lean_dec_ref(v_env_2736_);
if (v___x_2737_ == 0)
{
lean_object* v___x_2738_; size_t v_sz_2739_; size_t v___x_2740_; lean_object* v___x_2741_; lean_object* v___x_2742_; lean_object* v___x_2743_; lean_object* v___x_2744_; lean_object* v___y_2745_; uint8_t v___y_2746_; 
lean_inc(v_ctors_2693_);
v___x_2738_ = lean_array_mk(v_ctors_2693_);
v_sz_2739_ = lean_array_size(v___x_2738_);
v___x_2740_ = ((size_t)0ULL);
v___x_2741_ = lean_box(v___x_2737_);
v___x_2742_ = lean_box_usize(v_sz_2739_);
v___x_2743_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_ComputedFields_overrideComputedFields_spec__2_spec__2___boxed__const__1));
lean_inc(v_a_2729_);
lean_inc_ref(v_params_2696_);
lean_inc(v___x_2730_);
lean_inc_ref(v_compFieldVars_2695_);
lean_inc(v_lparams_2694_);
v___x_2744_ = lean_alloc_closure((void*)(l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_ComputedFields_overrideComputedFields_spec__0___boxed), 17, 11);
lean_closure_set(v___x_2744_, 0, v_lparams_2694_);
lean_closure_set(v___x_2744_, 1, v_compFieldVars_2695_);
lean_closure_set(v___x_2744_, 2, v___x_2730_);
lean_closure_set(v___x_2744_, 3, v_start_2722_);
lean_closure_set(v___x_2744_, 4, v_stop_2723_);
lean_closure_set(v___x_2744_, 5, v_params_2696_);
lean_closure_set(v___x_2744_, 6, v_a_2729_);
lean_closure_set(v___x_2744_, 7, v___x_2741_);
lean_closure_set(v___x_2744_, 8, v___x_2742_);
lean_closure_set(v___x_2744_, 9, v___x_2743_);
lean_closure_set(v___x_2744_, 10, v___x_2738_);
{
struct lean_results_1 _res = l_Lean_withoutExporting___at___00Lean_Elab_ComputedFields_overrideConstructors_spec__1___redArg(v___x_2744_, v___x_2724_, v___y_2707_, v___y_2708_, v___y_2709_, v___y_2710_, v___y_2711_);
v___y_2745_ = _res.v0;
v___y_2746_ = _res.v1;
}
if (v___y_2746_ == 0)
{
lean_object* v___x_2747_; lean_object* v___x_2748_; lean_object* v___y_2750_; lean_object* v___y_2751_; lean_object* v___y_2752_; lean_object* v___y_2753_; lean_object* v___y_2754_; lean_object* v___x_2758_; 
v___x_2747_ = ((lean_object*)(l_Lean_Elab_ComputedFields_overrideCasesOn___closed__1));
lean_inc(v_a_2729_);
v___x_2748_ = l_Lean_Name_append(v_a_2729_, v___x_2747_);
lean_inc(v___x_2730_);
v___x_2758_ = lean_infer_type(v___x_2730_, v___y_2708_, v___y_2709_, v___y_2710_, v___y_2711_);
if (lean_ptr_tag(v___x_2758_) == 0)
{
lean_object* v_a_2759_; lean_object* v___x_2760_; lean_object* v___x_2761_; lean_object* v___x_2762_; uint8_t v___x_2763_; lean_object* v___y_2764_; uint8_t v___y_2765_; 
v_a_2759_ = lean_ctor_get(v___x_2758_, 0);
lean_inc(v_a_2759_);
lean_dec_ref_known(v___x_2758_, 1);
v___x_2760_ = lean_mk_empty_array_with_capacity(v___x_2731_);
lean_inc_ref(v_val_2697_);
lean_inc_ref(v___x_2760_);
v___x_2761_ = lean_array_push(v___x_2760_, v_val_2697_);
lean_inc_ref(v___x_2698_);
v___x_2762_ = l_Array_append___redArg(v___x_2698_, v___x_2761_);
lean_dec_ref(v___x_2761_);
v___x_2763_ = 1;
{
struct lean_results_1 _res = l_Lean_Meta_mkForallFVars(v___x_2762_, v_a_2759_, v___x_2737_, v___x_2724_, v___x_2724_, v___x_2763_, v___y_2708_, v___y_2709_, v___y_2710_, v___y_2711_);
v___y_2764_ = _res.v0;
v___y_2765_ = _res.v1;
}
if (v___y_2765_ == 0)
{
lean_object* v___x_2766_; 
v___x_2766_ = lean_infer_type(v___x_2730_, v___y_2708_, v___y_2709_, v___y_2710_, v___y_2711_);
if (lean_ptr_tag(v___x_2766_) == 0)
{
lean_object* v_a_2767_; lean_object* v___x_2768_; lean_object* v___y_2769_; uint8_t v___y_2770_; 
v_a_2767_ = lean_ctor_get(v___x_2766_, 0);
lean_inc(v_a_2767_);
lean_dec_ref_known(v___x_2766_, 1);
lean_inc_ref(v_xImpl_2700_);
lean_inc_ref(v_indices_2699_);
v___x_2768_ = lean_array_push(v_indices_2699_, v_xImpl_2700_);
{
struct lean_results_1 _res = l_Lean_Meta_mkLambdaFVars(v___x_2768_, v_a_2767_, v___x_2737_, v___x_2724_, v___x_2737_, v___x_2724_, v___x_2763_, v___y_2708_, v___y_2709_, v___y_2710_, v___y_2711_);
v___y_2769_ = _res.v0;
v___y_2770_ = _res.v1;
}
lean_dec_ref(v___x_2768_);
if (v___y_2770_ == 0)
{
lean_object* v___x_2771_; 
lean_inc_ref(v_xImpl_2700_);
v___x_2771_ = lean_infer_type(v_xImpl_2700_, v___y_2708_, v___y_2709_, v___y_2710_, v___y_2711_);
if (lean_ptr_tag(v___x_2771_) == 0)
{
lean_object* v_a_2772_; lean_object* v___x_2774_; uint8_t v_isShared_2775_; uint8_t v_isSharedCheck_2814_; 
v_a_2772_ = lean_ctor_get(v___x_2771_, 0);
v_isSharedCheck_2814_ = !lean_is_exclusive(v___x_2771_);
if (v_isSharedCheck_2814_ == 0)
{
v___x_2774_ = v___x_2771_;
v_isShared_2775_ = v_isSharedCheck_2814_;
goto v_resetjp_2773_;
}
else
{
lean_inc(v_a_2772_);
lean_dec(v___x_2771_);
v___x_2774_ = lean_box(0);
v_isShared_2775_ = v_isSharedCheck_2814_;
goto v_resetjp_2773_;
}
v_resetjp_2773_:
{
lean_object* v___y_2776_; uint8_t v___y_2777_; 
lean_inc_ref(v_val_2697_);
{
struct lean_results_1 _res = l_Lean_Elab_ComputedFields_mkUnsafeCastTo(v_a_2772_, v_val_2697_, v___y_2708_, v___y_2709_, v___y_2710_, v___y_2711_);
v___y_2776_ = _res.v0;
v___y_2777_ = _res.v1;
}
if (v___y_2777_ == 0)
{
lean_object* v___x_2778_; lean_object* v___x_2779_; lean_object* v___x_2780_; lean_object* v___x_2781_; lean_object* v___x_2782_; lean_object* v___x_2783_; lean_object* v___x_2784_; size_t v_sz_2785_; lean_object* v___x_2786_; lean_object* v___y_2787_; uint8_t v___y_2788_; 
lean_inc(v___x_2701_);
v___x_2778_ = l_Lean_mkCasesOnName(v___x_2701_);
lean_inc_ref(v___x_2760_);
v___x_2779_ = lean_array_push(v___x_2760_, v___y_2769_);
lean_inc_ref(v_params_2696_);
v___x_2780_ = l_Array_append___redArg(v_params_2696_, v___x_2779_);
lean_dec_ref(v___x_2779_);
v___x_2781_ = l_Array_append___redArg(v___x_2780_, v_indices_2699_);
v___x_2782_ = lean_array_push(v___x_2760_, v___y_2776_);
v___x_2783_ = l_Array_append___redArg(v___x_2781_, v___x_2782_);
lean_dec_ref(v___x_2782_);
v___x_2784_ = l_Array_append___redArg(v___x_2783_, v___y_2745_);
lean_dec(v___y_2745_);
v_sz_2785_ = lean_array_size(v___x_2784_);
v___x_2786_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_ComputedFields_overrideComputedFields_spec__1(v_sz_2785_, v___x_2740_, v___x_2784_);
{
struct lean_results_1 _res = l_Lean_Meta_mkAppOptM(v___x_2778_, v___x_2786_, v___y_2708_, v___y_2709_, v___y_2710_, v___y_2711_);
v___y_2787_ = _res.v0;
v___y_2788_ = _res.v1;
}
if (v___y_2788_ == 0)
{
lean_object* v___y_2789_; uint8_t v___y_2790_; 
{
struct lean_results_1 _res = l_Lean_Meta_mkLambdaFVars(v___x_2762_, v___y_2787_, v___x_2737_, v___x_2724_, v___x_2737_, v___x_2724_, v___x_2763_, v___y_2708_, v___y_2709_, v___y_2710_, v___y_2711_);
v___y_2789_ = _res.v0;
v___y_2790_ = _res.v1;
}
lean_dec_ref(v___x_2762_);
if (v___y_2790_ == 0)
{
lean_object* v___x_2791_; lean_object* v___x_2792_; uint8_t v___x_2793_; lean_object* v___x_2794_; lean_object* v___x_2795_; lean_object* v___x_2796_; lean_object* v___x_2798_; 
lean_inc(v_levelParams_2702_);
lean_inc_n(v___x_2748_, 2);
v___x_2791_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_2791_, 0, v___x_2748_);
lean_ctor_set(v___x_2791_, 1, v_levelParams_2702_);
lean_ctor_set(v___x_2791_, 2, v___y_2764_);
v___x_2792_ = lean_box(0);
v___x_2793_ = 0;
v___x_2794_ = lean_box(0);
v___x_2795_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2795_, 0, v___x_2748_);
lean_ctor_set(v___x_2795_, 1, v___x_2794_);
v___x_2796_ = lean_alloc_ctor(0, 4, 1);
lean_ctor_set(v___x_2796_, 0, v___x_2791_);
lean_ctor_set(v___x_2796_, 1, v___y_2789_);
lean_ctor_set(v___x_2796_, 2, v___x_2792_);
lean_ctor_set(v___x_2796_, 3, v___x_2795_);
lean_ctor_set_uint8(v___x_2796_, sizeof(void*)*4, v___x_2793_);
if (v_isShared_2775_ == 0)
{
lean_ctor_set_tag(v___x_2774_, 1);
lean_ctor_set(v___x_2774_, 0, v___x_2796_);
v___x_2798_ = v___x_2774_;
goto v_reusejp_2797_;
}
else
{
lean_object* v_reuseFailAlloc_2810_; 
v_reuseFailAlloc_2810_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2810_, 0, v___x_2796_);
v___x_2798_ = v_reuseFailAlloc_2810_;
goto v_reusejp_2797_;
}
v_reusejp_2797_:
{
lean_object* v___y_2799_; uint8_t v___y_2800_; 
{
struct lean_results_1 _res = l_Lean_addDecl(v___x_2798_, v___x_2737_, v___y_2710_, v___y_2711_);
v___y_2799_ = _res.v0;
v___y_2800_ = _res.v1;
}
if (v___y_2800_ == 0)
{
lean_object* v___x_2801_; lean_object* v_env_2802_; lean_object* v___x_2803_; 
lean_dec(v___y_2799_);
v___x_2801_ = lean_st_ref_get(v___y_2711_);
v_env_2802_ = lean_ctor_get(v___x_2801_, 0);
lean_inc_ref(v_env_2802_);
lean_dec(v___x_2801_);
lean_inc(v_a_2729_);
v___x_2803_ = l_Lean_Compiler_getInlineAttribute_x3f(v_env_2802_, v_a_2729_);
lean_dec_ref(v_env_2802_);
if (lean_obj_tag(v___x_2803_) == 1)
{
lean_object* v_val_2804_; uint8_t v___x_2805_; lean_object* v___y_2806_; uint8_t v___y_2807_; 
v_val_2804_ = lean_ctor_get(v___x_2803_, 0);
lean_inc(v_val_2804_);
lean_dec_ref_known(v___x_2803_, 1);
v___x_2805_ = lean_unbox(v_val_2804_);
lean_dec(v_val_2804_);
lean_inc(v___x_2748_);
{
struct lean_results_1 _res = l_Lean_Meta_setInlineAttribute(v___x_2748_, v___x_2805_, v___y_2708_, v___y_2709_, v___y_2710_, v___y_2711_);
v___y_2806_ = _res.v0;
v___y_2807_ = _res.v1;
}
if (v___y_2807_ == 0)
{
lean_dec(v___y_2806_);
v___y_2750_ = v___y_2707_;
v___y_2751_ = v___y_2708_;
v___y_2752_ = v___y_2709_;
v___y_2753_ = v___y_2710_;
v___y_2754_ = v___y_2711_;
goto v___jp_2749_;
}
else
{
uint8_t v_tag_2808_; 
lean_dec(v___x_2748_);
lean_dec_ref(v___x_2734_);
lean_dec(v_levelParams_2702_);
lean_dec(v___x_2701_);
lean_dec_ref(v_xImpl_2700_);
lean_dec_ref(v_indices_2699_);
lean_dec_ref(v___x_2698_);
lean_dec_ref(v_val_2697_);
lean_dec_ref(v_params_2696_);
lean_dec_ref(v_compFieldVars_2695_);
lean_dec(v_lparams_2694_);
lean_dec(v_ctors_2693_);
v_tag_2808_ = 1;
struct lean_results_1 _res = {v___y_2806_, v_tag_2808_};
return _res;
}
}
else
{
lean_dec(v___x_2803_);
v___y_2750_ = v___y_2707_;
v___y_2751_ = v___y_2708_;
v___y_2752_ = v___y_2709_;
v___y_2753_ = v___y_2710_;
v___y_2754_ = v___y_2711_;
goto v___jp_2749_;
}
}
else
{
uint8_t v_tag_2809_; 
lean_dec(v___x_2748_);
lean_dec_ref(v___x_2734_);
lean_dec(v_levelParams_2702_);
lean_dec(v___x_2701_);
lean_dec_ref(v_xImpl_2700_);
lean_dec_ref(v_indices_2699_);
lean_dec_ref(v___x_2698_);
lean_dec_ref(v_val_2697_);
lean_dec_ref(v_params_2696_);
lean_dec_ref(v_compFieldVars_2695_);
lean_dec(v_lparams_2694_);
lean_dec(v_ctors_2693_);
v_tag_2809_ = 1;
struct lean_results_1 _res = {v___y_2799_, v_tag_2809_};
return _res;
}
}
}
else
{
uint8_t v_tag_2811_; 
lean_del_object(v___x_2774_);
lean_dec(v___y_2764_);
lean_dec(v___x_2748_);
lean_dec_ref(v___x_2734_);
lean_dec(v_levelParams_2702_);
lean_dec(v___x_2701_);
lean_dec_ref(v_xImpl_2700_);
lean_dec_ref(v_indices_2699_);
lean_dec_ref(v___x_2698_);
lean_dec_ref(v_val_2697_);
lean_dec_ref(v_params_2696_);
lean_dec_ref(v_compFieldVars_2695_);
lean_dec(v_lparams_2694_);
lean_dec(v_ctors_2693_);
v_tag_2811_ = 1;
struct lean_results_1 _res = {v___y_2789_, v_tag_2811_};
return _res;
}
}
else
{
uint8_t v_tag_2812_; 
lean_del_object(v___x_2774_);
lean_dec(v___y_2764_);
lean_dec_ref(v___x_2762_);
lean_dec(v___x_2748_);
lean_dec_ref(v___x_2734_);
lean_dec(v_levelParams_2702_);
lean_dec(v___x_2701_);
lean_dec_ref(v_xImpl_2700_);
lean_dec_ref(v_indices_2699_);
lean_dec_ref(v___x_2698_);
lean_dec_ref(v_val_2697_);
lean_dec_ref(v_params_2696_);
lean_dec_ref(v_compFieldVars_2695_);
lean_dec(v_lparams_2694_);
lean_dec(v_ctors_2693_);
v_tag_2812_ = 1;
struct lean_results_1 _res = {v___y_2787_, v_tag_2812_};
return _res;
}
}
else
{
uint8_t v_tag_2813_; 
lean_del_object(v___x_2774_);
lean_dec(v___y_2769_);
lean_dec(v___y_2764_);
lean_dec_ref(v___x_2762_);
lean_dec_ref(v___x_2760_);
lean_dec(v___x_2748_);
lean_dec(v___y_2745_);
lean_dec_ref(v___x_2734_);
lean_dec(v_levelParams_2702_);
lean_dec(v___x_2701_);
lean_dec_ref(v_xImpl_2700_);
lean_dec_ref(v_indices_2699_);
lean_dec_ref(v___x_2698_);
lean_dec_ref(v_val_2697_);
lean_dec_ref(v_params_2696_);
lean_dec_ref(v_compFieldVars_2695_);
lean_dec(v_lparams_2694_);
lean_dec(v_ctors_2693_);
v_tag_2813_ = 1;
struct lean_results_1 _res = {v___y_2776_, v_tag_2813_};
return _res;
}
}
}
else
{
lean_object* v_a_2815_; uint8_t v_tag_2816_; 
lean_dec(v___y_2769_);
lean_dec(v___y_2764_);
lean_dec_ref(v___x_2762_);
lean_dec_ref(v___x_2760_);
lean_dec(v___x_2748_);
lean_dec(v___y_2745_);
lean_dec_ref(v___x_2734_);
lean_dec(v_levelParams_2702_);
lean_dec(v___x_2701_);
lean_dec_ref(v_xImpl_2700_);
lean_dec_ref(v_indices_2699_);
lean_dec_ref(v___x_2698_);
lean_dec_ref(v_val_2697_);
lean_dec_ref(v_params_2696_);
lean_dec_ref(v_compFieldVars_2695_);
lean_dec(v_lparams_2694_);
lean_dec(v_ctors_2693_);
v_a_2815_ = lean_ctor_get(v___x_2771_, 0);
lean_inc(v_a_2815_);
lean_dec_ref_known(v___x_2771_, 1);
v_tag_2816_ = 1;
struct lean_results_1 _res = {v_a_2815_, v_tag_2816_};
return _res;
}
}
else
{
uint8_t v_tag_2817_; 
lean_dec(v___y_2764_);
lean_dec_ref(v___x_2762_);
lean_dec_ref(v___x_2760_);
lean_dec(v___x_2748_);
lean_dec(v___y_2745_);
lean_dec_ref(v___x_2734_);
lean_dec(v_levelParams_2702_);
lean_dec(v___x_2701_);
lean_dec_ref(v_xImpl_2700_);
lean_dec_ref(v_indices_2699_);
lean_dec_ref(v___x_2698_);
lean_dec_ref(v_val_2697_);
lean_dec_ref(v_params_2696_);
lean_dec_ref(v_compFieldVars_2695_);
lean_dec(v_lparams_2694_);
lean_dec(v_ctors_2693_);
v_tag_2817_ = 1;
struct lean_results_1 _res = {v___y_2769_, v_tag_2817_};
return _res;
}
}
else
{
lean_object* v_a_2818_; uint8_t v_tag_2819_; 
lean_dec(v___y_2764_);
lean_dec_ref(v___x_2762_);
lean_dec_ref(v___x_2760_);
lean_dec(v___x_2748_);
lean_dec(v___y_2745_);
lean_dec_ref(v___x_2734_);
lean_dec(v_levelParams_2702_);
lean_dec(v___x_2701_);
lean_dec_ref(v_xImpl_2700_);
lean_dec_ref(v_indices_2699_);
lean_dec_ref(v___x_2698_);
lean_dec_ref(v_val_2697_);
lean_dec_ref(v_params_2696_);
lean_dec_ref(v_compFieldVars_2695_);
lean_dec(v_lparams_2694_);
lean_dec(v_ctors_2693_);
v_a_2818_ = lean_ctor_get(v___x_2766_, 0);
lean_inc(v_a_2818_);
lean_dec_ref_known(v___x_2766_, 1);
v_tag_2819_ = 1;
struct lean_results_1 _res = {v_a_2818_, v_tag_2819_};
return _res;
}
}
else
{
uint8_t v_tag_2820_; 
lean_dec_ref(v___x_2762_);
lean_dec_ref(v___x_2760_);
lean_dec(v___x_2748_);
lean_dec(v___y_2745_);
lean_dec_ref(v___x_2734_);
lean_dec(v___x_2730_);
lean_dec(v_levelParams_2702_);
lean_dec(v___x_2701_);
lean_dec_ref(v_xImpl_2700_);
lean_dec_ref(v_indices_2699_);
lean_dec_ref(v___x_2698_);
lean_dec_ref(v_val_2697_);
lean_dec_ref(v_params_2696_);
lean_dec_ref(v_compFieldVars_2695_);
lean_dec(v_lparams_2694_);
lean_dec(v_ctors_2693_);
v_tag_2820_ = 1;
struct lean_results_1 _res = {v___y_2764_, v_tag_2820_};
return _res;
}
}
else
{
lean_object* v_a_2821_; uint8_t v_tag_2822_; 
lean_dec(v___x_2748_);
lean_dec(v___y_2745_);
lean_dec_ref(v___x_2734_);
lean_dec(v___x_2730_);
lean_dec(v_levelParams_2702_);
lean_dec(v___x_2701_);
lean_dec_ref(v_xImpl_2700_);
lean_dec_ref(v_indices_2699_);
lean_dec_ref(v___x_2698_);
lean_dec_ref(v_val_2697_);
lean_dec_ref(v_params_2696_);
lean_dec_ref(v_compFieldVars_2695_);
lean_dec(v_lparams_2694_);
lean_dec(v_ctors_2693_);
v_a_2821_ = lean_ctor_get(v___x_2758_, 0);
lean_inc(v_a_2821_);
lean_dec_ref_known(v___x_2758_, 1);
v_tag_2822_ = 1;
struct lean_results_1 _res = {v_a_2821_, v_tag_2822_};
return _res;
}
v___jp_2749_:
{
lean_object* v___y_2755_; uint8_t v___y_2756_; 
lean_inc(v_a_2729_);
{
struct lean_results_1 _res = l_Lean_setImplementedBy___at___00Lean_Elab_ComputedFields_overrideCasesOn_spec__6(v_a_2729_, v___x_2748_, v___y_2750_, v___y_2751_, v___y_2752_, v___y_2753_, v___y_2754_);
v___y_2755_ = _res.v0;
v___y_2756_ = _res.v1;
}
if (v___y_2756_ == 0)
{
lean_dec(v___y_2755_);
v_a_2714_ = v___x_2734_;
goto v___jp_2713_;
}
else
{
uint8_t v_tag_2757_; 
lean_dec_ref(v___x_2734_);
lean_dec(v_levelParams_2702_);
lean_dec(v___x_2701_);
lean_dec_ref(v_xImpl_2700_);
lean_dec_ref(v_indices_2699_);
lean_dec_ref(v___x_2698_);
lean_dec_ref(v_val_2697_);
lean_dec_ref(v_params_2696_);
lean_dec_ref(v_compFieldVars_2695_);
lean_dec(v_lparams_2694_);
lean_dec(v_ctors_2693_);
v_tag_2757_ = 1;
struct lean_results_1 _res = {v___y_2755_, v_tag_2757_};
return _res;
}
}
}
else
{
uint8_t v_tag_2823_; 
lean_dec_ref(v___x_2734_);
lean_dec(v___x_2730_);
lean_dec(v_levelParams_2702_);
lean_dec(v___x_2701_);
lean_dec_ref(v_xImpl_2700_);
lean_dec_ref(v_indices_2699_);
lean_dec_ref(v___x_2698_);
lean_dec_ref(v_val_2697_);
lean_dec_ref(v_params_2696_);
lean_dec_ref(v_compFieldVars_2695_);
lean_dec(v_lparams_2694_);
lean_dec(v_ctors_2693_);
v_tag_2823_ = 1;
struct lean_results_1 _res = {v___y_2745_, v_tag_2823_};
return _res;
}
}
else
{
lean_object* v___x_2824_; lean_object* v___x_2825_; lean_object* v___y_2826_; uint8_t v___y_2827_; 
lean_dec(v___x_2730_);
lean_dec(v_stop_2723_);
lean_dec(v_start_2722_);
v___x_2824_ = lean_mk_empty_array_with_capacity(v___x_2731_);
lean_inc(v_a_2729_);
v___x_2825_ = lean_array_push(v___x_2824_, v_a_2729_);
{
struct lean_results_1 _res = l_Lean_compileDecls(v___x_2825_, v___x_2724_, v___y_2710_, v___y_2711_);
v___y_2826_ = _res.v0;
v___y_2827_ = _res.v1;
}
if (v___y_2827_ == 0)
{
lean_dec(v___y_2826_);
v_a_2714_ = v___x_2734_;
goto v___jp_2713_;
}
else
{
uint8_t v_tag_2828_; 
lean_dec_ref(v___x_2734_);
lean_dec(v_levelParams_2702_);
lean_dec(v___x_2701_);
lean_dec_ref(v_xImpl_2700_);
lean_dec_ref(v_indices_2699_);
lean_dec_ref(v___x_2698_);
lean_dec_ref(v_val_2697_);
lean_dec_ref(v_params_2696_);
lean_dec_ref(v_compFieldVars_2695_);
lean_dec(v_lparams_2694_);
lean_dec(v_ctors_2693_);
v_tag_2828_ = 1;
struct lean_results_1 _res = {v___y_2826_, v_tag_2828_};
return _res;
}
}
}
}
}
}
v___jp_2713_:
{
size_t v___x_2715_; size_t v___x_2716_; 
v___x_2715_ = ((size_t)1ULL);
v___x_2716_ = lean_usize_add(v_i_2705_, v___x_2715_);
v_i_2705_ = v___x_2716_;
v_b_2706_ = v_a_2714_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_ComputedFields_overrideComputedFields_spec__2_spec__2___boxed(lean_object** _args){
lean_object* v_ctors_2834_ = _args[0];
lean_object* v_lparams_2835_ = _args[1];
lean_object* v_compFieldVars_2836_ = _args[2];
lean_object* v_params_2837_ = _args[3];
lean_object* v_val_2838_ = _args[4];
lean_object* v___x_2839_ = _args[5];
lean_object* v_indices_2840_ = _args[6];
lean_object* v_xImpl_2841_ = _args[7];
lean_object* v___x_2842_ = _args[8];
lean_object* v_levelParams_2843_ = _args[9];
lean_object* v_as_2844_ = _args[10];
lean_object* v_sz_2845_ = _args[11];
lean_object* v_i_2846_ = _args[12];
lean_object* v_b_2847_ = _args[13];
lean_object* v___y_2848_ = _args[14];
lean_object* v___y_2849_ = _args[15];
lean_object* v___y_2850_ = _args[16];
lean_object* v___y_2851_ = _args[17];
lean_object* v___y_2852_ = _args[18];
lean_object* v___y_2853_ = _args[19];
_start:
{
size_t v_sz_boxed_2854_; size_t v_i_boxed_2855_; lean_object* v_res_2856_; 
v_sz_boxed_2854_ = lean_unbox_usize(v_sz_2845_);
lean_dec(v_sz_2845_);
v_i_boxed_2855_ = lean_unbox_usize(v_i_2846_);
lean_dec(v_i_2846_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_ComputedFields_overrideComputedFields_spec__2_spec__2(v_ctors_2834_, v_lparams_2835_, v_compFieldVars_2836_, v_params_2837_, v_val_2838_, v___x_2839_, v_indices_2840_, v_xImpl_2841_, v___x_2842_, v_levelParams_2843_, v_as_2844_, v_sz_boxed_2854_, v_i_boxed_2855_, v_b_2847_, v___y_2848_, v___y_2849_, v___y_2850_, v___y_2851_, v___y_2852_);
v_res_2856_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2856_, 0, _res.v0);
}
lean_dec(v___y_2852_);
lean_dec_ref(v___y_2851_);
lean_dec(v___y_2850_);
lean_dec_ref(v___y_2849_);
lean_dec_ref(v___y_2848_);
lean_dec_ref(v_as_2844_);
return v_res_2856_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_ComputedFields_overrideComputedFields_spec__2(lean_object* v_lparams_2857_, lean_object* v_compFieldVars_2858_, lean_object* v_params_2859_, lean_object* v_ctors_2860_, lean_object* v_val_2861_, lean_object* v___x_2862_, lean_object* v_indices_2863_, lean_object* v_xImpl_2864_, lean_object* v___x_2865_, lean_object* v_levelParams_2866_, lean_object* v_as_2867_, size_t v_sz_2868_, size_t v_i_2869_, lean_object* v_b_2870_, lean_object* v___y_2871_, lean_object* v___y_2872_, lean_object* v___y_2873_, lean_object* v___y_2874_, lean_object* v___y_2875_){
_start:
{
lean_object* v_a_2878_; uint8_t v___x_2883_; 
v___x_2883_ = lean_usize_dec_lt(v_i_2869_, v_sz_2868_);
if (v___x_2883_ == 0)
{
uint8_t v_tag_2884_; 
lean_dec(v_levelParams_2866_);
lean_dec(v___x_2865_);
lean_dec_ref(v_xImpl_2864_);
lean_dec_ref(v_indices_2863_);
lean_dec_ref(v___x_2862_);
lean_dec_ref(v_val_2861_);
lean_dec(v_ctors_2860_);
lean_dec_ref(v_params_2859_);
lean_dec_ref(v_compFieldVars_2858_);
lean_dec(v_lparams_2857_);
v_tag_2884_ = 0;
struct lean_results_1 _res = {v_b_2870_, v_tag_2884_};
return _res;
}
else
{
lean_object* v_array_2885_; lean_object* v_start_2886_; lean_object* v_stop_2887_; uint8_t v___x_2888_; 
v_array_2885_ = lean_ctor_get(v_b_2870_, 0);
v_start_2886_ = lean_ctor_get(v_b_2870_, 1);
v_stop_2887_ = lean_ctor_get(v_b_2870_, 2);
v___x_2888_ = lean_nat_dec_lt(v_start_2886_, v_stop_2887_);
if (v___x_2888_ == 0)
{
uint8_t v_tag_2889_; 
lean_dec(v_levelParams_2866_);
lean_dec(v___x_2865_);
lean_dec_ref(v_xImpl_2864_);
lean_dec_ref(v_indices_2863_);
lean_dec_ref(v___x_2862_);
lean_dec_ref(v_val_2861_);
lean_dec(v_ctors_2860_);
lean_dec_ref(v_params_2859_);
lean_dec_ref(v_compFieldVars_2858_);
lean_dec(v_lparams_2857_);
v_tag_2889_ = 0;
struct lean_results_1 _res = {v_b_2870_, v_tag_2889_};
return _res;
}
else
{
lean_object* v___x_2891_; uint8_t v_isShared_2892_; uint8_t v_isSharedCheck_2994_; 
lean_inc(v_stop_2887_);
lean_inc(v_start_2886_);
lean_inc_ref(v_array_2885_);
v_isSharedCheck_2994_ = !lean_is_exclusive(v_b_2870_);
if (v_isSharedCheck_2994_ == 0)
{
lean_object* v_unused_2995_; lean_object* v_unused_2996_; lean_object* v_unused_2997_; 
v_unused_2995_ = lean_ctor_get(v_b_2870_, 2);
lean_dec(v_unused_2995_);
v_unused_2996_ = lean_ctor_get(v_b_2870_, 1);
lean_dec(v_unused_2996_);
v_unused_2997_ = lean_ctor_get(v_b_2870_, 0);
lean_dec(v_unused_2997_);
v___x_2891_ = v_b_2870_;
v_isShared_2892_ = v_isSharedCheck_2994_;
goto v_resetjp_2890_;
}
else
{
lean_dec(v_b_2870_);
v___x_2891_ = lean_box(0);
v_isShared_2892_ = v_isSharedCheck_2994_;
goto v_resetjp_2890_;
}
v_resetjp_2890_:
{
lean_object* v_a_2893_; lean_object* v___x_2894_; lean_object* v___x_2895_; lean_object* v___x_2896_; lean_object* v___x_2898_; 
v_a_2893_ = lean_array_uget_borrowed(v_as_2867_, v_i_2869_);
v___x_2894_ = lean_array_fget(v_array_2885_, v_start_2886_);
v___x_2895_ = lean_unsigned_to_nat(1u);
v___x_2896_ = lean_nat_add(v_start_2886_, v___x_2895_);
lean_inc(v_stop_2887_);
if (v_isShared_2892_ == 0)
{
lean_ctor_set(v___x_2891_, 1, v___x_2896_);
v___x_2898_ = v___x_2891_;
goto v_reusejp_2897_;
}
else
{
lean_object* v_reuseFailAlloc_2993_; 
v_reuseFailAlloc_2993_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_2993_, 0, v_array_2885_);
lean_ctor_set(v_reuseFailAlloc_2993_, 1, v___x_2896_);
lean_ctor_set(v_reuseFailAlloc_2993_, 2, v_stop_2887_);
v___x_2898_ = v_reuseFailAlloc_2993_;
goto v_reusejp_2897_;
}
v_reusejp_2897_:
{
lean_object* v___x_2899_; lean_object* v_env_2900_; uint8_t v___x_2901_; 
v___x_2899_ = lean_st_ref_get(v___y_2875_);
v_env_2900_ = lean_ctor_get(v___x_2899_, 0);
lean_inc_ref(v_env_2900_);
lean_dec(v___x_2899_);
lean_inc(v_a_2893_);
v___x_2901_ = l_Lean_isExtern(v_env_2900_, v_a_2893_);
lean_dec_ref(v_env_2900_);
if (v___x_2901_ == 0)
{
lean_object* v___x_2902_; size_t v_sz_2903_; size_t v___x_2904_; lean_object* v___x_2905_; lean_object* v___x_2906_; lean_object* v___x_2907_; lean_object* v___x_2908_; lean_object* v___y_2909_; uint8_t v___y_2910_; 
lean_inc(v_ctors_2860_);
v___x_2902_ = lean_array_mk(v_ctors_2860_);
v_sz_2903_ = lean_array_size(v___x_2902_);
v___x_2904_ = ((size_t)0ULL);
v___x_2905_ = lean_box(v___x_2901_);
v___x_2906_ = lean_box_usize(v_sz_2903_);
v___x_2907_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_ComputedFields_overrideComputedFields_spec__2_spec__2___boxed__const__1));
lean_inc(v_a_2893_);
lean_inc_ref(v_params_2859_);
lean_inc(v___x_2894_);
lean_inc_ref(v_compFieldVars_2858_);
lean_inc(v_lparams_2857_);
v___x_2908_ = lean_alloc_closure((void*)(l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_ComputedFields_overrideComputedFields_spec__0___boxed), 17, 11);
lean_closure_set(v___x_2908_, 0, v_lparams_2857_);
lean_closure_set(v___x_2908_, 1, v_compFieldVars_2858_);
lean_closure_set(v___x_2908_, 2, v___x_2894_);
lean_closure_set(v___x_2908_, 3, v_start_2886_);
lean_closure_set(v___x_2908_, 4, v_stop_2887_);
lean_closure_set(v___x_2908_, 5, v_params_2859_);
lean_closure_set(v___x_2908_, 6, v_a_2893_);
lean_closure_set(v___x_2908_, 7, v___x_2905_);
lean_closure_set(v___x_2908_, 8, v___x_2906_);
lean_closure_set(v___x_2908_, 9, v___x_2907_);
lean_closure_set(v___x_2908_, 10, v___x_2902_);
{
struct lean_results_1 _res = l_Lean_withoutExporting___at___00Lean_Elab_ComputedFields_overrideConstructors_spec__1___redArg(v___x_2908_, v___x_2888_, v___y_2871_, v___y_2872_, v___y_2873_, v___y_2874_, v___y_2875_);
v___y_2909_ = _res.v0;
v___y_2910_ = _res.v1;
}
if (v___y_2910_ == 0)
{
lean_object* v___x_2911_; lean_object* v___x_2912_; lean_object* v___y_2914_; lean_object* v___y_2915_; lean_object* v___y_2916_; lean_object* v___y_2917_; lean_object* v___y_2918_; lean_object* v___x_2922_; 
v___x_2911_ = ((lean_object*)(l_Lean_Elab_ComputedFields_overrideCasesOn___closed__1));
lean_inc(v_a_2893_);
v___x_2912_ = l_Lean_Name_append(v_a_2893_, v___x_2911_);
lean_inc(v___x_2894_);
v___x_2922_ = lean_infer_type(v___x_2894_, v___y_2872_, v___y_2873_, v___y_2874_, v___y_2875_);
if (lean_ptr_tag(v___x_2922_) == 0)
{
lean_object* v_a_2923_; lean_object* v___x_2924_; lean_object* v___x_2925_; lean_object* v___x_2926_; uint8_t v___x_2927_; lean_object* v___y_2928_; uint8_t v___y_2929_; 
v_a_2923_ = lean_ctor_get(v___x_2922_, 0);
lean_inc(v_a_2923_);
lean_dec_ref_known(v___x_2922_, 1);
v___x_2924_ = lean_mk_empty_array_with_capacity(v___x_2895_);
lean_inc_ref(v_val_2861_);
lean_inc_ref(v___x_2924_);
v___x_2925_ = lean_array_push(v___x_2924_, v_val_2861_);
lean_inc_ref(v___x_2862_);
v___x_2926_ = l_Array_append___redArg(v___x_2862_, v___x_2925_);
lean_dec_ref(v___x_2925_);
v___x_2927_ = 1;
{
struct lean_results_1 _res = l_Lean_Meta_mkForallFVars(v___x_2926_, v_a_2923_, v___x_2901_, v___x_2888_, v___x_2888_, v___x_2927_, v___y_2872_, v___y_2873_, v___y_2874_, v___y_2875_);
v___y_2928_ = _res.v0;
v___y_2929_ = _res.v1;
}
if (v___y_2929_ == 0)
{
lean_object* v___x_2930_; 
v___x_2930_ = lean_infer_type(v___x_2894_, v___y_2872_, v___y_2873_, v___y_2874_, v___y_2875_);
if (lean_ptr_tag(v___x_2930_) == 0)
{
lean_object* v_a_2931_; lean_object* v___x_2932_; lean_object* v___y_2933_; uint8_t v___y_2934_; 
v_a_2931_ = lean_ctor_get(v___x_2930_, 0);
lean_inc(v_a_2931_);
lean_dec_ref_known(v___x_2930_, 1);
lean_inc_ref(v_xImpl_2864_);
lean_inc_ref(v_indices_2863_);
v___x_2932_ = lean_array_push(v_indices_2863_, v_xImpl_2864_);
{
struct lean_results_1 _res = l_Lean_Meta_mkLambdaFVars(v___x_2932_, v_a_2931_, v___x_2901_, v___x_2888_, v___x_2901_, v___x_2888_, v___x_2927_, v___y_2872_, v___y_2873_, v___y_2874_, v___y_2875_);
v___y_2933_ = _res.v0;
v___y_2934_ = _res.v1;
}
lean_dec_ref(v___x_2932_);
if (v___y_2934_ == 0)
{
lean_object* v___x_2935_; 
lean_inc_ref(v_xImpl_2864_);
v___x_2935_ = lean_infer_type(v_xImpl_2864_, v___y_2872_, v___y_2873_, v___y_2874_, v___y_2875_);
if (lean_ptr_tag(v___x_2935_) == 0)
{
lean_object* v_a_2936_; lean_object* v___x_2938_; uint8_t v_isShared_2939_; uint8_t v_isSharedCheck_2978_; 
v_a_2936_ = lean_ctor_get(v___x_2935_, 0);
v_isSharedCheck_2978_ = !lean_is_exclusive(v___x_2935_);
if (v_isSharedCheck_2978_ == 0)
{
v___x_2938_ = v___x_2935_;
v_isShared_2939_ = v_isSharedCheck_2978_;
goto v_resetjp_2937_;
}
else
{
lean_inc(v_a_2936_);
lean_dec(v___x_2935_);
v___x_2938_ = lean_box(0);
v_isShared_2939_ = v_isSharedCheck_2978_;
goto v_resetjp_2937_;
}
v_resetjp_2937_:
{
lean_object* v___y_2940_; uint8_t v___y_2941_; 
lean_inc_ref(v_val_2861_);
{
struct lean_results_1 _res = l_Lean_Elab_ComputedFields_mkUnsafeCastTo(v_a_2936_, v_val_2861_, v___y_2872_, v___y_2873_, v___y_2874_, v___y_2875_);
v___y_2940_ = _res.v0;
v___y_2941_ = _res.v1;
}
if (v___y_2941_ == 0)
{
lean_object* v___x_2942_; lean_object* v___x_2943_; lean_object* v___x_2944_; lean_object* v___x_2945_; lean_object* v___x_2946_; lean_object* v___x_2947_; lean_object* v___x_2948_; size_t v_sz_2949_; lean_object* v___x_2950_; lean_object* v___y_2951_; uint8_t v___y_2952_; 
lean_inc(v___x_2865_);
v___x_2942_ = l_Lean_mkCasesOnName(v___x_2865_);
lean_inc_ref(v___x_2924_);
v___x_2943_ = lean_array_push(v___x_2924_, v___y_2933_);
lean_inc_ref(v_params_2859_);
v___x_2944_ = l_Array_append___redArg(v_params_2859_, v___x_2943_);
lean_dec_ref(v___x_2943_);
v___x_2945_ = l_Array_append___redArg(v___x_2944_, v_indices_2863_);
v___x_2946_ = lean_array_push(v___x_2924_, v___y_2940_);
v___x_2947_ = l_Array_append___redArg(v___x_2945_, v___x_2946_);
lean_dec_ref(v___x_2946_);
v___x_2948_ = l_Array_append___redArg(v___x_2947_, v___y_2909_);
lean_dec(v___y_2909_);
v_sz_2949_ = lean_array_size(v___x_2948_);
v___x_2950_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_ComputedFields_overrideComputedFields_spec__1(v_sz_2949_, v___x_2904_, v___x_2948_);
{
struct lean_results_1 _res = l_Lean_Meta_mkAppOptM(v___x_2942_, v___x_2950_, v___y_2872_, v___y_2873_, v___y_2874_, v___y_2875_);
v___y_2951_ = _res.v0;
v___y_2952_ = _res.v1;
}
if (v___y_2952_ == 0)
{
lean_object* v___y_2953_; uint8_t v___y_2954_; 
{
struct lean_results_1 _res = l_Lean_Meta_mkLambdaFVars(v___x_2926_, v___y_2951_, v___x_2901_, v___x_2888_, v___x_2901_, v___x_2888_, v___x_2927_, v___y_2872_, v___y_2873_, v___y_2874_, v___y_2875_);
v___y_2953_ = _res.v0;
v___y_2954_ = _res.v1;
}
lean_dec_ref(v___x_2926_);
if (v___y_2954_ == 0)
{
lean_object* v___x_2955_; lean_object* v___x_2956_; uint8_t v___x_2957_; lean_object* v___x_2958_; lean_object* v___x_2959_; lean_object* v___x_2960_; lean_object* v___x_2962_; 
lean_inc(v_levelParams_2866_);
lean_inc_n(v___x_2912_, 2);
v___x_2955_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_2955_, 0, v___x_2912_);
lean_ctor_set(v___x_2955_, 1, v_levelParams_2866_);
lean_ctor_set(v___x_2955_, 2, v___y_2928_);
v___x_2956_ = lean_box(0);
v___x_2957_ = 0;
v___x_2958_ = lean_box(0);
v___x_2959_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2959_, 0, v___x_2912_);
lean_ctor_set(v___x_2959_, 1, v___x_2958_);
v___x_2960_ = lean_alloc_ctor(0, 4, 1);
lean_ctor_set(v___x_2960_, 0, v___x_2955_);
lean_ctor_set(v___x_2960_, 1, v___y_2953_);
lean_ctor_set(v___x_2960_, 2, v___x_2956_);
lean_ctor_set(v___x_2960_, 3, v___x_2959_);
lean_ctor_set_uint8(v___x_2960_, sizeof(void*)*4, v___x_2957_);
if (v_isShared_2939_ == 0)
{
lean_ctor_set_tag(v___x_2938_, 1);
lean_ctor_set(v___x_2938_, 0, v___x_2960_);
v___x_2962_ = v___x_2938_;
goto v_reusejp_2961_;
}
else
{
lean_object* v_reuseFailAlloc_2974_; 
v_reuseFailAlloc_2974_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2974_, 0, v___x_2960_);
v___x_2962_ = v_reuseFailAlloc_2974_;
goto v_reusejp_2961_;
}
v_reusejp_2961_:
{
lean_object* v___y_2963_; uint8_t v___y_2964_; 
{
struct lean_results_1 _res = l_Lean_addDecl(v___x_2962_, v___x_2901_, v___y_2874_, v___y_2875_);
v___y_2963_ = _res.v0;
v___y_2964_ = _res.v1;
}
if (v___y_2964_ == 0)
{
lean_object* v___x_2965_; lean_object* v_env_2966_; lean_object* v___x_2967_; 
lean_dec(v___y_2963_);
v___x_2965_ = lean_st_ref_get(v___y_2875_);
v_env_2966_ = lean_ctor_get(v___x_2965_, 0);
lean_inc_ref(v_env_2966_);
lean_dec(v___x_2965_);
lean_inc(v_a_2893_);
v___x_2967_ = l_Lean_Compiler_getInlineAttribute_x3f(v_env_2966_, v_a_2893_);
lean_dec_ref(v_env_2966_);
if (lean_obj_tag(v___x_2967_) == 1)
{
lean_object* v_val_2968_; uint8_t v___x_2969_; lean_object* v___y_2970_; uint8_t v___y_2971_; 
v_val_2968_ = lean_ctor_get(v___x_2967_, 0);
lean_inc(v_val_2968_);
lean_dec_ref_known(v___x_2967_, 1);
v___x_2969_ = lean_unbox(v_val_2968_);
lean_dec(v_val_2968_);
lean_inc(v___x_2912_);
{
struct lean_results_1 _res = l_Lean_Meta_setInlineAttribute(v___x_2912_, v___x_2969_, v___y_2872_, v___y_2873_, v___y_2874_, v___y_2875_);
v___y_2970_ = _res.v0;
v___y_2971_ = _res.v1;
}
if (v___y_2971_ == 0)
{
lean_dec(v___y_2970_);
v___y_2914_ = v___y_2871_;
v___y_2915_ = v___y_2872_;
v___y_2916_ = v___y_2873_;
v___y_2917_ = v___y_2874_;
v___y_2918_ = v___y_2875_;
goto v___jp_2913_;
}
else
{
uint8_t v_tag_2972_; 
lean_dec(v___x_2912_);
lean_dec_ref(v___x_2898_);
lean_dec(v_levelParams_2866_);
lean_dec(v___x_2865_);
lean_dec_ref(v_xImpl_2864_);
lean_dec_ref(v_indices_2863_);
lean_dec_ref(v___x_2862_);
lean_dec_ref(v_val_2861_);
lean_dec(v_ctors_2860_);
lean_dec_ref(v_params_2859_);
lean_dec_ref(v_compFieldVars_2858_);
lean_dec(v_lparams_2857_);
v_tag_2972_ = 1;
struct lean_results_1 _res = {v___y_2970_, v_tag_2972_};
return _res;
}
}
else
{
lean_dec(v___x_2967_);
v___y_2914_ = v___y_2871_;
v___y_2915_ = v___y_2872_;
v___y_2916_ = v___y_2873_;
v___y_2917_ = v___y_2874_;
v___y_2918_ = v___y_2875_;
goto v___jp_2913_;
}
}
else
{
uint8_t v_tag_2973_; 
lean_dec(v___x_2912_);
lean_dec_ref(v___x_2898_);
lean_dec(v_levelParams_2866_);
lean_dec(v___x_2865_);
lean_dec_ref(v_xImpl_2864_);
lean_dec_ref(v_indices_2863_);
lean_dec_ref(v___x_2862_);
lean_dec_ref(v_val_2861_);
lean_dec(v_ctors_2860_);
lean_dec_ref(v_params_2859_);
lean_dec_ref(v_compFieldVars_2858_);
lean_dec(v_lparams_2857_);
v_tag_2973_ = 1;
struct lean_results_1 _res = {v___y_2963_, v_tag_2973_};
return _res;
}
}
}
else
{
uint8_t v_tag_2975_; 
lean_del_object(v___x_2938_);
lean_dec(v___y_2928_);
lean_dec(v___x_2912_);
lean_dec_ref(v___x_2898_);
lean_dec(v_levelParams_2866_);
lean_dec(v___x_2865_);
lean_dec_ref(v_xImpl_2864_);
lean_dec_ref(v_indices_2863_);
lean_dec_ref(v___x_2862_);
lean_dec_ref(v_val_2861_);
lean_dec(v_ctors_2860_);
lean_dec_ref(v_params_2859_);
lean_dec_ref(v_compFieldVars_2858_);
lean_dec(v_lparams_2857_);
v_tag_2975_ = 1;
struct lean_results_1 _res = {v___y_2953_, v_tag_2975_};
return _res;
}
}
else
{
uint8_t v_tag_2976_; 
lean_del_object(v___x_2938_);
lean_dec(v___y_2928_);
lean_dec_ref(v___x_2926_);
lean_dec(v___x_2912_);
lean_dec_ref(v___x_2898_);
lean_dec(v_levelParams_2866_);
lean_dec(v___x_2865_);
lean_dec_ref(v_xImpl_2864_);
lean_dec_ref(v_indices_2863_);
lean_dec_ref(v___x_2862_);
lean_dec_ref(v_val_2861_);
lean_dec(v_ctors_2860_);
lean_dec_ref(v_params_2859_);
lean_dec_ref(v_compFieldVars_2858_);
lean_dec(v_lparams_2857_);
v_tag_2976_ = 1;
struct lean_results_1 _res = {v___y_2951_, v_tag_2976_};
return _res;
}
}
else
{
uint8_t v_tag_2977_; 
lean_del_object(v___x_2938_);
lean_dec(v___y_2933_);
lean_dec(v___y_2928_);
lean_dec_ref(v___x_2926_);
lean_dec_ref(v___x_2924_);
lean_dec(v___x_2912_);
lean_dec(v___y_2909_);
lean_dec_ref(v___x_2898_);
lean_dec(v_levelParams_2866_);
lean_dec(v___x_2865_);
lean_dec_ref(v_xImpl_2864_);
lean_dec_ref(v_indices_2863_);
lean_dec_ref(v___x_2862_);
lean_dec_ref(v_val_2861_);
lean_dec(v_ctors_2860_);
lean_dec_ref(v_params_2859_);
lean_dec_ref(v_compFieldVars_2858_);
lean_dec(v_lparams_2857_);
v_tag_2977_ = 1;
struct lean_results_1 _res = {v___y_2940_, v_tag_2977_};
return _res;
}
}
}
else
{
lean_object* v_a_2979_; uint8_t v_tag_2980_; 
lean_dec(v___y_2933_);
lean_dec(v___y_2928_);
lean_dec_ref(v___x_2926_);
lean_dec_ref(v___x_2924_);
lean_dec(v___x_2912_);
lean_dec(v___y_2909_);
lean_dec_ref(v___x_2898_);
lean_dec(v_levelParams_2866_);
lean_dec(v___x_2865_);
lean_dec_ref(v_xImpl_2864_);
lean_dec_ref(v_indices_2863_);
lean_dec_ref(v___x_2862_);
lean_dec_ref(v_val_2861_);
lean_dec(v_ctors_2860_);
lean_dec_ref(v_params_2859_);
lean_dec_ref(v_compFieldVars_2858_);
lean_dec(v_lparams_2857_);
v_a_2979_ = lean_ctor_get(v___x_2935_, 0);
lean_inc(v_a_2979_);
lean_dec_ref_known(v___x_2935_, 1);
v_tag_2980_ = 1;
struct lean_results_1 _res = {v_a_2979_, v_tag_2980_};
return _res;
}
}
else
{
uint8_t v_tag_2981_; 
lean_dec(v___y_2928_);
lean_dec_ref(v___x_2926_);
lean_dec_ref(v___x_2924_);
lean_dec(v___x_2912_);
lean_dec(v___y_2909_);
lean_dec_ref(v___x_2898_);
lean_dec(v_levelParams_2866_);
lean_dec(v___x_2865_);
lean_dec_ref(v_xImpl_2864_);
lean_dec_ref(v_indices_2863_);
lean_dec_ref(v___x_2862_);
lean_dec_ref(v_val_2861_);
lean_dec(v_ctors_2860_);
lean_dec_ref(v_params_2859_);
lean_dec_ref(v_compFieldVars_2858_);
lean_dec(v_lparams_2857_);
v_tag_2981_ = 1;
struct lean_results_1 _res = {v___y_2933_, v_tag_2981_};
return _res;
}
}
else
{
lean_object* v_a_2982_; uint8_t v_tag_2983_; 
lean_dec(v___y_2928_);
lean_dec_ref(v___x_2926_);
lean_dec_ref(v___x_2924_);
lean_dec(v___x_2912_);
lean_dec(v___y_2909_);
lean_dec_ref(v___x_2898_);
lean_dec(v_levelParams_2866_);
lean_dec(v___x_2865_);
lean_dec_ref(v_xImpl_2864_);
lean_dec_ref(v_indices_2863_);
lean_dec_ref(v___x_2862_);
lean_dec_ref(v_val_2861_);
lean_dec(v_ctors_2860_);
lean_dec_ref(v_params_2859_);
lean_dec_ref(v_compFieldVars_2858_);
lean_dec(v_lparams_2857_);
v_a_2982_ = lean_ctor_get(v___x_2930_, 0);
lean_inc(v_a_2982_);
lean_dec_ref_known(v___x_2930_, 1);
v_tag_2983_ = 1;
struct lean_results_1 _res = {v_a_2982_, v_tag_2983_};
return _res;
}
}
else
{
uint8_t v_tag_2984_; 
lean_dec_ref(v___x_2926_);
lean_dec_ref(v___x_2924_);
lean_dec(v___x_2912_);
lean_dec(v___y_2909_);
lean_dec_ref(v___x_2898_);
lean_dec(v___x_2894_);
lean_dec(v_levelParams_2866_);
lean_dec(v___x_2865_);
lean_dec_ref(v_xImpl_2864_);
lean_dec_ref(v_indices_2863_);
lean_dec_ref(v___x_2862_);
lean_dec_ref(v_val_2861_);
lean_dec(v_ctors_2860_);
lean_dec_ref(v_params_2859_);
lean_dec_ref(v_compFieldVars_2858_);
lean_dec(v_lparams_2857_);
v_tag_2984_ = 1;
struct lean_results_1 _res = {v___y_2928_, v_tag_2984_};
return _res;
}
}
else
{
lean_object* v_a_2985_; uint8_t v_tag_2986_; 
lean_dec(v___x_2912_);
lean_dec(v___y_2909_);
lean_dec_ref(v___x_2898_);
lean_dec(v___x_2894_);
lean_dec(v_levelParams_2866_);
lean_dec(v___x_2865_);
lean_dec_ref(v_xImpl_2864_);
lean_dec_ref(v_indices_2863_);
lean_dec_ref(v___x_2862_);
lean_dec_ref(v_val_2861_);
lean_dec(v_ctors_2860_);
lean_dec_ref(v_params_2859_);
lean_dec_ref(v_compFieldVars_2858_);
lean_dec(v_lparams_2857_);
v_a_2985_ = lean_ctor_get(v___x_2922_, 0);
lean_inc(v_a_2985_);
lean_dec_ref_known(v___x_2922_, 1);
v_tag_2986_ = 1;
struct lean_results_1 _res = {v_a_2985_, v_tag_2986_};
return _res;
}
v___jp_2913_:
{
lean_object* v___y_2919_; uint8_t v___y_2920_; 
lean_inc(v_a_2893_);
{
struct lean_results_1 _res = l_Lean_setImplementedBy___at___00Lean_Elab_ComputedFields_overrideCasesOn_spec__6(v_a_2893_, v___x_2912_, v___y_2914_, v___y_2915_, v___y_2916_, v___y_2917_, v___y_2918_);
v___y_2919_ = _res.v0;
v___y_2920_ = _res.v1;
}
if (v___y_2920_ == 0)
{
lean_dec(v___y_2919_);
v_a_2878_ = v___x_2898_;
goto v___jp_2877_;
}
else
{
uint8_t v_tag_2921_; 
lean_dec_ref(v___x_2898_);
lean_dec(v_levelParams_2866_);
lean_dec(v___x_2865_);
lean_dec_ref(v_xImpl_2864_);
lean_dec_ref(v_indices_2863_);
lean_dec_ref(v___x_2862_);
lean_dec_ref(v_val_2861_);
lean_dec(v_ctors_2860_);
lean_dec_ref(v_params_2859_);
lean_dec_ref(v_compFieldVars_2858_);
lean_dec(v_lparams_2857_);
v_tag_2921_ = 1;
struct lean_results_1 _res = {v___y_2919_, v_tag_2921_};
return _res;
}
}
}
else
{
uint8_t v_tag_2987_; 
lean_dec_ref(v___x_2898_);
lean_dec(v___x_2894_);
lean_dec(v_levelParams_2866_);
lean_dec(v___x_2865_);
lean_dec_ref(v_xImpl_2864_);
lean_dec_ref(v_indices_2863_);
lean_dec_ref(v___x_2862_);
lean_dec_ref(v_val_2861_);
lean_dec(v_ctors_2860_);
lean_dec_ref(v_params_2859_);
lean_dec_ref(v_compFieldVars_2858_);
lean_dec(v_lparams_2857_);
v_tag_2987_ = 1;
struct lean_results_1 _res = {v___y_2909_, v_tag_2987_};
return _res;
}
}
else
{
lean_object* v___x_2988_; lean_object* v___x_2989_; lean_object* v___y_2990_; uint8_t v___y_2991_; 
lean_dec(v___x_2894_);
lean_dec(v_stop_2887_);
lean_dec(v_start_2886_);
v___x_2988_ = lean_mk_empty_array_with_capacity(v___x_2895_);
lean_inc(v_a_2893_);
v___x_2989_ = lean_array_push(v___x_2988_, v_a_2893_);
{
struct lean_results_1 _res = l_Lean_compileDecls(v___x_2989_, v___x_2888_, v___y_2874_, v___y_2875_);
v___y_2990_ = _res.v0;
v___y_2991_ = _res.v1;
}
if (v___y_2991_ == 0)
{
lean_dec(v___y_2990_);
v_a_2878_ = v___x_2898_;
goto v___jp_2877_;
}
else
{
uint8_t v_tag_2992_; 
lean_dec_ref(v___x_2898_);
lean_dec(v_levelParams_2866_);
lean_dec(v___x_2865_);
lean_dec_ref(v_xImpl_2864_);
lean_dec_ref(v_indices_2863_);
lean_dec_ref(v___x_2862_);
lean_dec_ref(v_val_2861_);
lean_dec(v_ctors_2860_);
lean_dec_ref(v_params_2859_);
lean_dec_ref(v_compFieldVars_2858_);
lean_dec(v_lparams_2857_);
v_tag_2992_ = 1;
struct lean_results_1 _res = {v___y_2990_, v_tag_2992_};
return _res;
}
}
}
}
}
}
v___jp_2877_:
{
size_t v___x_2879_; size_t v___x_2880_; 
v___x_2879_ = ((size_t)1ULL);
v___x_2880_ = lean_usize_add(v_i_2869_, v___x_2879_);
return l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_ComputedFields_overrideComputedFields_spec__2_spec__2(v_ctors_2860_, v_lparams_2857_, v_compFieldVars_2858_, v_params_2859_, v_val_2861_, v___x_2862_, v_indices_2863_, v_xImpl_2864_, v___x_2865_, v_levelParams_2866_, v_as_2867_, v_sz_2868_, v___x_2880_, v_a_2878_, v___y_2871_, v___y_2872_, v___y_2873_, v___y_2874_, v___y_2875_);
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_ComputedFields_overrideComputedFields_spec__2___boxed(lean_object** _args){
lean_object* v_lparams_2998_ = _args[0];
lean_object* v_compFieldVars_2999_ = _args[1];
lean_object* v_params_3000_ = _args[2];
lean_object* v_ctors_3001_ = _args[3];
lean_object* v_val_3002_ = _args[4];
lean_object* v___x_3003_ = _args[5];
lean_object* v_indices_3004_ = _args[6];
lean_object* v_xImpl_3005_ = _args[7];
lean_object* v___x_3006_ = _args[8];
lean_object* v_levelParams_3007_ = _args[9];
lean_object* v_as_3008_ = _args[10];
lean_object* v_sz_3009_ = _args[11];
lean_object* v_i_3010_ = _args[12];
lean_object* v_b_3011_ = _args[13];
lean_object* v___y_3012_ = _args[14];
lean_object* v___y_3013_ = _args[15];
lean_object* v___y_3014_ = _args[16];
lean_object* v___y_3015_ = _args[17];
lean_object* v___y_3016_ = _args[18];
lean_object* v___y_3017_ = _args[19];
_start:
{
size_t v_sz_boxed_3018_; size_t v_i_boxed_3019_; lean_object* v_res_3020_; 
v_sz_boxed_3018_ = lean_unbox_usize(v_sz_3009_);
lean_dec(v_sz_3009_);
v_i_boxed_3019_ = lean_unbox_usize(v_i_3010_);
lean_dec(v_i_3010_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_ComputedFields_overrideComputedFields_spec__2(v_lparams_2998_, v_compFieldVars_2999_, v_params_3000_, v_ctors_3001_, v_val_3002_, v___x_3003_, v_indices_3004_, v_xImpl_3005_, v___x_3006_, v_levelParams_3007_, v_as_3008_, v_sz_boxed_3018_, v_i_boxed_3019_, v_b_3011_, v___y_3012_, v___y_3013_, v___y_3014_, v___y_3015_, v___y_3016_);
v_res_3020_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3020_, 0, _res.v0);
}
lean_dec(v___y_3016_);
lean_dec_ref(v___y_3015_);
lean_dec(v___y_3014_);
lean_dec_ref(v___y_3013_);
lean_dec_ref(v___y_3012_);
lean_dec_ref(v_as_3008_);
return v_res_3020_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_ComputedFields_overrideComputedFields___lam__0(lean_object* v_compFieldVars_3021_, lean_object* v_compFields_3022_, lean_object* v_lparams_3023_, lean_object* v_params_3024_, lean_object* v_ctors_3025_, lean_object* v_val_3026_, lean_object* v___x_3027_, lean_object* v_indices_3028_, lean_object* v___x_3029_, lean_object* v_levelParams_3030_, lean_object* v_xImpl_3031_, lean_object* v___y_3032_, lean_object* v___y_3033_, lean_object* v___y_3034_, lean_object* v___y_3035_, lean_object* v___y_3036_){
_start:
{
lean_object* v___x_3038_; lean_object* v___x_3039_; lean_object* v___x_3040_; size_t v_sz_3041_; size_t v___x_3042_; lean_object* v___y_3043_; uint8_t v___y_3044_; 
v___x_3038_ = lean_unsigned_to_nat(0u);
v___x_3039_ = lean_array_get_size(v_compFieldVars_3021_);
lean_inc_ref(v_compFieldVars_3021_);
v___x_3040_ = l_Array_toSubarray___redArg(v_compFieldVars_3021_, v___x_3038_, v___x_3039_);
v_sz_3041_ = lean_array_size(v_compFields_3022_);
v___x_3042_ = ((size_t)0ULL);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_ComputedFields_overrideComputedFields_spec__2(v_lparams_3023_, v_compFieldVars_3021_, v_params_3024_, v_ctors_3025_, v_val_3026_, v___x_3027_, v_indices_3028_, v_xImpl_3031_, v___x_3029_, v_levelParams_3030_, v_compFields_3022_, v_sz_3041_, v___x_3042_, v___x_3040_, v___y_3032_, v___y_3033_, v___y_3034_, v___y_3035_, v___y_3036_);
v___y_3043_ = _res.v0;
v___y_3044_ = _res.v1;
}
if (v___y_3044_ == 0)
{
lean_object* v___x_3045_; uint8_t v_tag_3046_; 
lean_dec(v___y_3043_);
v___x_3045_ = lean_box(0);
v_tag_3046_ = 0;
struct lean_results_1 _res = {v___x_3045_, v_tag_3046_};
return _res;
}
else
{
uint8_t v_tag_3047_; 
v_tag_3047_ = 1;
struct lean_results_1 _res = {v___y_3043_, v_tag_3047_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_ComputedFields_overrideComputedFields___lam__0___boxed(lean_object** _args){
lean_object* v_compFieldVars_3048_ = _args[0];
lean_object* v_compFields_3049_ = _args[1];
lean_object* v_lparams_3050_ = _args[2];
lean_object* v_params_3051_ = _args[3];
lean_object* v_ctors_3052_ = _args[4];
lean_object* v_val_3053_ = _args[5];
lean_object* v___x_3054_ = _args[6];
lean_object* v_indices_3055_ = _args[7];
lean_object* v___x_3056_ = _args[8];
lean_object* v_levelParams_3057_ = _args[9];
lean_object* v_xImpl_3058_ = _args[10];
lean_object* v___y_3059_ = _args[11];
lean_object* v___y_3060_ = _args[12];
lean_object* v___y_3061_ = _args[13];
lean_object* v___y_3062_ = _args[14];
lean_object* v___y_3063_ = _args[15];
lean_object* v___y_3064_ = _args[16];
_start:
{
lean_object* v_res_3065_; 
{
struct lean_results_1 _res = l_Lean_Elab_ComputedFields_overrideComputedFields___lam__0(v_compFieldVars_3048_, v_compFields_3049_, v_lparams_3050_, v_params_3051_, v_ctors_3052_, v_val_3053_, v___x_3054_, v_indices_3055_, v___x_3056_, v_levelParams_3057_, v_xImpl_3058_, v___y_3059_, v___y_3060_, v___y_3061_, v___y_3062_, v___y_3063_);
v_res_3065_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3065_, 0, _res.v0);
}
lean_dec(v___y_3063_);
lean_dec_ref(v___y_3062_);
lean_dec(v___y_3061_);
lean_dec_ref(v___y_3060_);
lean_dec_ref(v___y_3059_);
lean_dec_ref(v_compFields_3049_);
return v_res_3065_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_ComputedFields_overrideComputedFields(lean_object* v_a_3069_, lean_object* v_a_3070_, lean_object* v_a_3071_, lean_object* v_a_3072_, lean_object* v_a_3073_){
_start:
{
lean_object* v_toInductiveVal_3075_; lean_object* v_toConstantVal_3076_; lean_object* v_lparams_3077_; lean_object* v_params_3078_; lean_object* v_compFields_3079_; lean_object* v_compFieldVars_3080_; lean_object* v_indices_3081_; lean_object* v_val_3082_; lean_object* v_ctors_3083_; lean_object* v_name_3084_; lean_object* v_levelParams_3085_; lean_object* v___x_3086_; lean_object* v___x_3087_; lean_object* v___x_3088_; lean_object* v___x_3089_; lean_object* v___x_3090_; lean_object* v___f_3091_; lean_object* v___x_3092_; 
v_toInductiveVal_3075_ = lean_ctor_get(v_a_3069_, 0);
v_toConstantVal_3076_ = lean_ctor_get(v_toInductiveVal_3075_, 0);
v_lparams_3077_ = lean_ctor_get(v_a_3069_, 1);
v_params_3078_ = lean_ctor_get(v_a_3069_, 2);
v_compFields_3079_ = lean_ctor_get(v_a_3069_, 3);
v_compFieldVars_3080_ = lean_ctor_get(v_a_3069_, 4);
v_indices_3081_ = lean_ctor_get(v_a_3069_, 5);
v_val_3082_ = lean_ctor_get(v_a_3069_, 6);
v_ctors_3083_ = lean_ctor_get(v_toInductiveVal_3075_, 4);
v_name_3084_ = lean_ctor_get(v_toConstantVal_3076_, 0);
v_levelParams_3085_ = lean_ctor_get(v_toConstantVal_3076_, 1);
v___x_3086_ = ((lean_object*)(l_Lean_Elab_ComputedFields_overrideComputedFields___closed__1));
v___x_3087_ = ((lean_object*)(l_List_mapM_loop___at___00Lean_Elab_ComputedFields_mkImplType_spec__1___closed__1));
lean_inc(v_name_3084_);
v___x_3088_ = l_Lean_Name_append(v_name_3084_, v___x_3087_);
lean_inc_n(v_lparams_3077_, 2);
lean_inc(v___x_3088_);
v___x_3089_ = l_Lean_mkConst(v___x_3088_, v_lparams_3077_);
lean_inc_ref_n(v_params_3078_, 2);
v___x_3090_ = l_Array_append___redArg(v_params_3078_, v_indices_3081_);
lean_inc(v_levelParams_3085_);
lean_inc_ref(v_indices_3081_);
lean_inc_ref(v___x_3090_);
lean_inc_ref(v_val_3082_);
lean_inc(v_ctors_3083_);
lean_inc_ref(v_compFields_3079_);
lean_inc_ref(v_compFieldVars_3080_);
v___f_3091_ = lean_alloc_closure((void*)(l_Lean_Elab_ComputedFields_overrideComputedFields___lam__0___boxed), 17, 10);
lean_closure_set(v___f_3091_, 0, v_compFieldVars_3080_);
lean_closure_set(v___f_3091_, 1, v_compFields_3079_);
lean_closure_set(v___f_3091_, 2, v_lparams_3077_);
lean_closure_set(v___f_3091_, 3, v_params_3078_);
lean_closure_set(v___f_3091_, 4, v_ctors_3083_);
lean_closure_set(v___f_3091_, 5, v_val_3082_);
lean_closure_set(v___f_3091_, 6, v___x_3090_);
lean_closure_set(v___f_3091_, 7, v_indices_3081_);
lean_closure_set(v___f_3091_, 8, v___x_3088_);
lean_closure_set(v___f_3091_, 9, v_levelParams_3085_);
v___x_3092_ = l_Lean_mkAppN(v___x_3089_, v___x_3090_);
lean_dec_ref(v___x_3090_);
return l_Lean_Meta_withLocalDeclD___at___00Lean_Elab_ComputedFields_overrideCasesOn_spec__3___redArg(v___x_3086_, v___x_3092_, v___f_3091_, v_a_3069_, v_a_3070_, v_a_3071_, v_a_3072_, v_a_3073_);
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_ComputedFields_overrideComputedFields___boxed(lean_object* v_a_3095_, lean_object* v_a_3096_, lean_object* v_a_3097_, lean_object* v_a_3098_, lean_object* v_a_3099_, lean_object* v_a_3100_){
_start:
{
lean_object* v_res_3101_; 
{
struct lean_results_1 _res = l_Lean_Elab_ComputedFields_overrideComputedFields(v_a_3095_, v_a_3096_, v_a_3097_, v_a_3098_, v_a_3099_);
v_res_3101_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3101_, 0, _res.v0);
}
lean_dec(v_a_3099_);
lean_dec_ref(v_a_3098_);
lean_dec(v_a_3097_);
lean_dec_ref(v_a_3096_);
lean_dec_ref(v_a_3095_);
return v_res_3101_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_forallTelescope___at___00Lean_Elab_ComputedFields_mkComputedFieldOverrides_spec__3___redArg___lam__0(lean_object* v_k_3102_, lean_object* v_b_3103_, lean_object* v_c_3104_, lean_object* v___y_3105_, lean_object* v___y_3106_, lean_object* v___y_3107_, lean_object* v___y_3108_){
_start:
{
lean_object* v___x_3110_; 
lean_inc(v___y_3108_);
lean_inc_ref(v___y_3107_);
lean_inc(v___y_3106_);
lean_inc_ref(v___y_3105_);
v___x_3110_ = lean_apply_7(v_k_3102_, v_b_3103_, v_c_3104_, v___y_3105_, v___y_3106_, v___y_3107_, v___y_3108_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_3110_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_3110_);
lean_dec_ref(v___x_3110_);
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_forallTelescope___at___00Lean_Elab_ComputedFields_mkComputedFieldOverrides_spec__3___redArg___lam__0___boxed(lean_object* v_k_3111_, lean_object* v_b_3112_, lean_object* v_c_3113_, lean_object* v___y_3114_, lean_object* v___y_3115_, lean_object* v___y_3116_, lean_object* v___y_3117_, lean_object* v___y_3118_){
_start:
{
lean_object* v_res_3119_; 
{
struct lean_results_1 _res = l_Lean_Meta_forallTelescope___at___00Lean_Elab_ComputedFields_mkComputedFieldOverrides_spec__3___redArg___lam__0(v_k_3111_, v_b_3112_, v_c_3113_, v___y_3114_, v___y_3115_, v___y_3116_, v___y_3117_);
v_res_3119_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3119_, 0, _res.v0);
}
lean_dec(v___y_3117_);
lean_dec_ref(v___y_3116_);
lean_dec(v___y_3115_);
lean_dec_ref(v___y_3114_);
return v_res_3119_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_forallTelescope___at___00Lean_Elab_ComputedFields_mkComputedFieldOverrides_spec__3___redArg(lean_object* v_type_3120_, lean_object* v_k_3121_, uint8_t v_cleanupAnnotations_3122_, lean_object* v___y_3123_, lean_object* v___y_3124_, lean_object* v___y_3125_, lean_object* v___y_3126_){
_start:
{
lean_object* v___f_3128_; uint8_t v___x_3129_; lean_object* v___x_3130_; lean_object* v___y_3131_; uint8_t v___y_3132_; 
v___f_3128_ = lean_alloc_closure((void*)(l_Lean_Meta_forallTelescope___at___00Lean_Elab_ComputedFields_mkComputedFieldOverrides_spec__3___redArg___lam__0___boxed), 8, 1);
lean_closure_set(v___f_3128_, 0, v_k_3121_);
v___x_3129_ = 0;
v___x_3130_ = lean_box(0);
{
struct lean_results_1 _res = l___private_Lean_Meta_Basic_0__Lean_Meta_forallTelescopeReducingAuxAux(lean_box(0), v___x_3129_, v___x_3130_, v_type_3120_, v___f_3128_, v_cleanupAnnotations_3122_, v___x_3129_, v___y_3123_, v___y_3124_, v___y_3125_, v___y_3126_);
v___y_3131_ = _res.v0;
v___y_3132_ = _res.v1;
}
if (v___y_3132_ == 0)
{
uint8_t v_tag_3133_; 
v_tag_3133_ = 0;
struct lean_results_1 _res = {v___y_3131_, v_tag_3133_};
return _res;
}
else
{
uint8_t v_tag_3134_; 
v_tag_3134_ = 1;
struct lean_results_1 _res = {v___y_3131_, v_tag_3134_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_forallTelescope___at___00Lean_Elab_ComputedFields_mkComputedFieldOverrides_spec__3___redArg___boxed(lean_object* v_type_3135_, lean_object* v_k_3136_, lean_object* v_cleanupAnnotations_3137_, lean_object* v___y_3138_, lean_object* v___y_3139_, lean_object* v___y_3140_, lean_object* v___y_3141_, lean_object* v___y_3142_){
_start:
{
uint8_t v_cleanupAnnotations_boxed_3143_; lean_object* v_res_3144_; 
v_cleanupAnnotations_boxed_3143_ = lean_unbox(v_cleanupAnnotations_3137_);
{
struct lean_results_1 _res = l_Lean_Meta_forallTelescope___at___00Lean_Elab_ComputedFields_mkComputedFieldOverrides_spec__3___redArg(v_type_3135_, v_k_3136_, v_cleanupAnnotations_boxed_3143_, v___y_3138_, v___y_3139_, v___y_3140_, v___y_3141_);
v_res_3144_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3144_, 0, _res.v0);
}
lean_dec(v___y_3141_);
lean_dec_ref(v___y_3140_);
lean_dec(v___y_3139_);
lean_dec_ref(v___y_3138_);
return v_res_3144_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_forallTelescope___at___00Lean_Elab_ComputedFields_mkComputedFieldOverrides_spec__3(lean_object* v_00_u03b1_3145_, lean_object* v_type_3146_, lean_object* v_k_3147_, uint8_t v_cleanupAnnotations_3148_, lean_object* v___y_3149_, lean_object* v___y_3150_, lean_object* v___y_3151_, lean_object* v___y_3152_){
_start:
{
return l_Lean_Meta_forallTelescope___at___00Lean_Elab_ComputedFields_mkComputedFieldOverrides_spec__3___redArg(v_type_3146_, v_k_3147_, v_cleanupAnnotations_3148_, v___y_3149_, v___y_3150_, v___y_3151_, v___y_3152_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_forallTelescope___at___00Lean_Elab_ComputedFields_mkComputedFieldOverrides_spec__3___boxed(lean_object* v_00_u03b1_3156_, lean_object* v_type_3157_, lean_object* v_k_3158_, lean_object* v_cleanupAnnotations_3159_, lean_object* v___y_3160_, lean_object* v___y_3161_, lean_object* v___y_3162_, lean_object* v___y_3163_, lean_object* v___y_3164_){
_start:
{
uint8_t v_cleanupAnnotations_boxed_3165_; lean_object* v_res_3166_; 
v_cleanupAnnotations_boxed_3165_ = lean_unbox(v_cleanupAnnotations_3159_);
{
struct lean_results_1 _res = l_Lean_Meta_forallTelescope___at___00Lean_Elab_ComputedFields_mkComputedFieldOverrides_spec__3(v_00_u03b1_3156_, v_type_3157_, v_k_3158_, v_cleanupAnnotations_boxed_3165_, v___y_3160_, v___y_3161_, v___y_3162_, v___y_3163_);
v_res_3166_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3166_, 0, _res.v0);
}
lean_dec(v___y_3163_);
lean_dec_ref(v___y_3162_);
lean_dec(v___y_3161_);
lean_dec_ref(v___y_3160_);
return v_res_3166_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_ComputedFields_mkComputedFieldOverrides___lam__0(lean_object* v_a_3167_, lean_object* v___x_3168_, lean_object* v___x_3169_, lean_object* v_compFields_3170_, lean_object* v___x_3171_, lean_object* v_val_3172_, lean_object* v_compFieldVars_3173_, lean_object* v___y_3174_, lean_object* v___y_3175_, lean_object* v___y_3176_, lean_object* v___y_3177_){
_start:
{
lean_object* v___x_3179_; lean_object* v___y_3180_; uint8_t v___y_3181_; 
v___x_3179_ = lean_alloc_ctor(0, 7, 0);
lean_ctor_set(v___x_3179_, 0, v_a_3167_);
lean_ctor_set(v___x_3179_, 1, v___x_3168_);
lean_ctor_set(v___x_3179_, 2, v___x_3169_);
lean_ctor_set(v___x_3179_, 3, v_compFields_3170_);
lean_ctor_set(v___x_3179_, 4, v_compFieldVars_3173_);
lean_ctor_set(v___x_3179_, 5, v___x_3171_);
lean_ctor_set(v___x_3179_, 6, v_val_3172_);
{
struct lean_results_1 _res = l_Lean_Elab_ComputedFields_validateComputedFields(v___x_3179_, v___y_3174_, v___y_3175_, v___y_3176_, v___y_3177_);
v___y_3180_ = _res.v0;
v___y_3181_ = _res.v1;
}
if (v___y_3181_ == 0)
{
lean_object* v___y_3182_; uint8_t v___y_3183_; 
lean_dec(v___y_3180_);
{
struct lean_results_1 _res = l_Lean_Elab_ComputedFields_mkImplType(v___x_3179_, v___y_3174_, v___y_3175_, v___y_3176_, v___y_3177_);
v___y_3182_ = _res.v0;
v___y_3183_ = _res.v1;
}
if (v___y_3183_ == 0)
{
lean_object* v___x_3184_; lean_object* v___x_3185_; lean_object* v___x_3186_; uint8_t v___x_3187_; lean_object* v___y_3188_; uint8_t v___y_3189_; 
v___x_3184_ = lean_unsigned_to_nat(1u);
v___x_3185_ = lean_mk_empty_array_with_capacity(v___x_3184_);
v___x_3186_ = lean_array_push(v___x_3185_, v___y_3182_);
v___x_3187_ = 1;
{
struct lean_results_1 _res = l_Lean_compileDecls(v___x_3186_, v___x_3187_, v___y_3176_, v___y_3177_);
v___y_3188_ = _res.v0;
v___y_3189_ = _res.v1;
}
if (v___y_3189_ == 0)
{
lean_object* v___y_3190_; uint8_t v___y_3191_; 
lean_dec(v___y_3188_);
{
struct lean_results_1 _res = l_Lean_Elab_ComputedFields_overrideCasesOn(v___x_3179_, v___y_3174_, v___y_3175_, v___y_3176_, v___y_3177_);
v___y_3190_ = _res.v0;
v___y_3191_ = _res.v1;
}
if (v___y_3191_ == 0)
{
lean_object* v___y_3192_; uint8_t v___y_3193_; 
lean_dec(v___y_3190_);
{
struct lean_results_1 _res = l_Lean_Elab_ComputedFields_overrideConstructors(v___x_3179_, v___y_3174_, v___y_3175_, v___y_3176_, v___y_3177_);
v___y_3192_ = _res.v0;
v___y_3193_ = _res.v1;
}
if (v___y_3193_ == 0)
{
lean_object* v___y_3194_; uint8_t v___y_3195_; 
lean_dec(v___y_3192_);
{
struct lean_results_1 _res = l_Lean_Elab_ComputedFields_overrideComputedFields(v___x_3179_, v___y_3174_, v___y_3175_, v___y_3176_, v___y_3177_);
v___y_3194_ = _res.v0;
v___y_3195_ = _res.v1;
}
lean_dec_ref_known(v___x_3179_, 7);
struct lean_results_1 _res = {v___y_3194_, v___y_3195_};
return _res;
}
else
{
lean_dec_ref_known(v___x_3179_, 7);
struct lean_results_1 _res = {v___y_3192_, v___y_3193_};
return _res;
}
}
else
{
lean_dec_ref_known(v___x_3179_, 7);
struct lean_results_1 _res = {v___y_3190_, v___y_3191_};
return _res;
}
}
else
{
lean_dec_ref_known(v___x_3179_, 7);
struct lean_results_1 _res = {v___y_3188_, v___y_3189_};
return _res;
}
}
else
{
uint8_t v_tag_3196_; 
lean_dec_ref_known(v___x_3179_, 7);
v_tag_3196_ = 1;
struct lean_results_1 _res = {v___y_3182_, v_tag_3196_};
return _res;
}
}
else
{
lean_dec_ref_known(v___x_3179_, 7);
struct lean_results_1 _res = {v___y_3180_, v___y_3181_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_ComputedFields_mkComputedFieldOverrides___lam__0___boxed(lean_object* v_a_3197_, lean_object* v___x_3198_, lean_object* v___x_3199_, lean_object* v_compFields_3200_, lean_object* v___x_3201_, lean_object* v_val_3202_, lean_object* v_compFieldVars_3203_, lean_object* v___y_3204_, lean_object* v___y_3205_, lean_object* v___y_3206_, lean_object* v___y_3207_, lean_object* v___y_3208_){
_start:
{
lean_object* v_res_3209_; 
{
struct lean_results_1 _res = l_Lean_Elab_ComputedFields_mkComputedFieldOverrides___lam__0(v_a_3197_, v___x_3198_, v___x_3199_, v_compFields_3200_, v___x_3201_, v_val_3202_, v_compFieldVars_3203_, v___y_3204_, v___y_3205_, v___y_3206_, v___y_3207_);
v_res_3209_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3209_, 0, _res.v0);
}
lean_dec(v___y_3207_);
lean_dec_ref(v___y_3206_);
lean_dec(v___y_3205_);
lean_dec_ref(v___y_3204_);
return v_res_3209_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_ComputedFields_mkComputedFieldOverrides_spec__0___lam__0(lean_object* v___x_3210_, lean_object* v___x_3211_, lean_object* v_val_3212_, lean_object* v_v_3213_, lean_object* v_x_3214_, lean_object* v___y_3215_, lean_object* v___y_3216_, lean_object* v___y_3217_, lean_object* v___y_3218_){
_start:
{
lean_object* v___x_3220_; lean_object* v___x_3221_; lean_object* v___x_3222_; lean_object* v___x_3223_; lean_object* v___x_3224_; lean_object* v___y_3225_; uint8_t v___y_3226_; 
v___x_3220_ = l_Array_append___redArg(v___x_3210_, v___x_3211_);
v___x_3221_ = lean_unsigned_to_nat(1u);
v___x_3222_ = lean_mk_empty_array_with_capacity(v___x_3221_);
v___x_3223_ = lean_array_push(v___x_3222_, v_val_3212_);
v___x_3224_ = l_Array_append___redArg(v___x_3220_, v___x_3223_);
lean_dec_ref(v___x_3223_);
{
struct lean_results_1 _res = l_Lean_Meta_mkAppM(v_v_3213_, v___x_3224_, v___y_3215_, v___y_3216_, v___y_3217_, v___y_3218_);
v___y_3225_ = _res.v0;
v___y_3226_ = _res.v1;
}
if (v___y_3226_ == 0)
{
lean_object* v___x_3227_; 
v___x_3227_ = lean_infer_type(v___y_3225_, v___y_3215_, v___y_3216_, v___y_3217_, v___y_3218_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_3227_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_3227_);
lean_dec_ref(v___x_3227_);
return _res;
}
else
{
struct lean_results_1 _res = {v___y_3225_, v___y_3226_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_ComputedFields_mkComputedFieldOverrides_spec__0___lam__0___boxed(lean_object* v___x_3228_, lean_object* v___x_3229_, lean_object* v_val_3230_, lean_object* v_v_3231_, lean_object* v_x_3232_, lean_object* v___y_3233_, lean_object* v___y_3234_, lean_object* v___y_3235_, lean_object* v___y_3236_, lean_object* v___y_3237_){
_start:
{
lean_object* v_res_3238_; 
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_ComputedFields_mkComputedFieldOverrides_spec__0___lam__0(v___x_3228_, v___x_3229_, v_val_3230_, v_v_3231_, v_x_3232_, v___y_3233_, v___y_3234_, v___y_3235_, v___y_3236_);
v_res_3238_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3238_, 0, _res.v0);
}
lean_dec(v___y_3236_);
lean_dec_ref(v___y_3235_);
lean_dec(v___y_3234_);
lean_dec_ref(v___y_3233_);
lean_dec_ref(v_x_3232_);
lean_dec_ref(v___x_3229_);
return v_res_3238_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_ComputedFields_mkComputedFieldOverrides_spec__0(lean_object* v___x_3239_, lean_object* v___x_3240_, lean_object* v_val_3241_, size_t v_sz_3242_, size_t v_i_3243_, lean_object* v_bs_3244_){
_start:
{
uint8_t v___x_3245_; 
v___x_3245_ = lean_usize_dec_lt(v_i_3243_, v_sz_3242_);
if (v___x_3245_ == 0)
{
lean_dec_ref(v_val_3241_);
lean_dec_ref(v___x_3240_);
lean_dec_ref(v___x_3239_);
return v_bs_3244_;
}
else
{
lean_object* v_v_3246_; lean_object* v___f_3247_; lean_object* v___x_3248_; lean_object* v_bs_x27_3249_; lean_object* v___x_3250_; lean_object* v___x_3251_; lean_object* v___x_3252_; size_t v___x_3253_; size_t v___x_3254_; lean_object* v___x_3255_; 
v_v_3246_ = lean_array_uget(v_bs_3244_, v_i_3243_);
lean_inc(v_v_3246_);
lean_inc_ref(v_val_3241_);
lean_inc_ref(v___x_3240_);
lean_inc_ref(v___x_3239_);
v___f_3247_ = lean_alloc_closure((void*)(l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_ComputedFields_mkComputedFieldOverrides_spec__0___lam__0___boxed), 10, 4);
lean_closure_set(v___f_3247_, 0, v___x_3239_);
lean_closure_set(v___f_3247_, 1, v___x_3240_);
lean_closure_set(v___f_3247_, 2, v_val_3241_);
lean_closure_set(v___f_3247_, 3, v_v_3246_);
v___x_3248_ = lean_unsigned_to_nat(0u);
v_bs_x27_3249_ = lean_array_uset(v_bs_3244_, v_i_3243_, v___x_3248_);
v___x_3250_ = lean_box(0);
v___x_3251_ = l_Lean_Name_updatePrefix(v_v_3246_, v___x_3250_);
v___x_3252_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3252_, 0, v___x_3251_);
lean_ctor_set(v___x_3252_, 1, v___f_3247_);
v___x_3253_ = ((size_t)1ULL);
v___x_3254_ = lean_usize_add(v_i_3243_, v___x_3253_);
v___x_3255_ = lean_array_uset(v_bs_x27_3249_, v_i_3243_, v___x_3252_);
v_i_3243_ = v___x_3254_;
v_bs_3244_ = v___x_3255_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_ComputedFields_mkComputedFieldOverrides_spec__0___boxed(lean_object* v___x_3257_, lean_object* v___x_3258_, lean_object* v_val_3259_, lean_object* v_sz_3260_, lean_object* v_i_3261_, lean_object* v_bs_3262_){
_start:
{
size_t v_sz_boxed_3263_; size_t v_i_boxed_3264_; lean_object* v_res_3265_; 
v_sz_boxed_3263_ = lean_unbox_usize(v_sz_3260_);
lean_dec(v_sz_3260_);
v_i_boxed_3264_ = lean_unbox_usize(v_i_3261_);
lean_dec(v_i_3261_);
v_res_3265_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_ComputedFields_mkComputedFieldOverrides_spec__0(v___x_3257_, v___x_3258_, v_val_3259_, v_sz_boxed_3263_, v_i_boxed_3264_, v_bs_3262_);
return v_res_3265_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_withLocalDeclsD___at___00Lean_Elab_ComputedFields_mkComputedFieldOverrides_spec__1_spec__1(size_t v_sz_3266_, size_t v_i_3267_, lean_object* v_bs_3268_){
_start:
{
uint8_t v___x_3269_; 
v___x_3269_ = lean_usize_dec_lt(v_i_3267_, v_sz_3266_);
if (v___x_3269_ == 0)
{
return v_bs_3268_;
}
else
{
lean_object* v_v_3270_; lean_object* v_fst_3271_; lean_object* v_snd_3272_; lean_object* v___x_3274_; uint8_t v_isShared_3275_; uint8_t v_isSharedCheck_3288_; 
v_v_3270_ = lean_array_uget(v_bs_3268_, v_i_3267_);
v_fst_3271_ = lean_ctor_get(v_v_3270_, 0);
v_snd_3272_ = lean_ctor_get(v_v_3270_, 1);
v_isSharedCheck_3288_ = !lean_is_exclusive(v_v_3270_);
if (v_isSharedCheck_3288_ == 0)
{
v___x_3274_ = v_v_3270_;
v_isShared_3275_ = v_isSharedCheck_3288_;
goto v_resetjp_3273_;
}
else
{
lean_inc(v_snd_3272_);
lean_inc(v_fst_3271_);
lean_dec(v_v_3270_);
v___x_3274_ = lean_box(0);
v_isShared_3275_ = v_isSharedCheck_3288_;
goto v_resetjp_3273_;
}
v_resetjp_3273_:
{
lean_object* v___x_3276_; lean_object* v_bs_x27_3277_; uint8_t v___x_3278_; lean_object* v___x_3279_; lean_object* v___x_3281_; 
v___x_3276_ = lean_unsigned_to_nat(0u);
v_bs_x27_3277_ = lean_array_uset(v_bs_3268_, v_i_3267_, v___x_3276_);
v___x_3278_ = 0;
v___x_3279_ = lean_box(v___x_3278_);
if (v_isShared_3275_ == 0)
{
lean_ctor_set(v___x_3274_, 0, v___x_3279_);
v___x_3281_ = v___x_3274_;
goto v_reusejp_3280_;
}
else
{
lean_object* v_reuseFailAlloc_3287_; 
v_reuseFailAlloc_3287_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3287_, 0, v___x_3279_);
lean_ctor_set(v_reuseFailAlloc_3287_, 1, v_snd_3272_);
v___x_3281_ = v_reuseFailAlloc_3287_;
goto v_reusejp_3280_;
}
v_reusejp_3280_:
{
lean_object* v___x_3282_; size_t v___x_3283_; size_t v___x_3284_; lean_object* v___x_3285_; 
v___x_3282_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3282_, 0, v_fst_3271_);
lean_ctor_set(v___x_3282_, 1, v___x_3281_);
v___x_3283_ = ((size_t)1ULL);
v___x_3284_ = lean_usize_add(v_i_3267_, v___x_3283_);
v___x_3285_ = lean_array_uset(v_bs_x27_3277_, v_i_3267_, v___x_3282_);
v_i_3267_ = v___x_3284_;
v_bs_3268_ = v___x_3285_;
goto _start;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_withLocalDeclsD___at___00Lean_Elab_ComputedFields_mkComputedFieldOverrides_spec__1_spec__1___boxed(lean_object* v_sz_3289_, lean_object* v_i_3290_, lean_object* v_bs_3291_){
_start:
{
size_t v_sz_boxed_3292_; size_t v_i_boxed_3293_; lean_object* v_res_3294_; 
v_sz_boxed_3292_ = lean_unbox_usize(v_sz_3289_);
lean_dec(v_sz_3289_);
v_i_boxed_3293_ = lean_unbox_usize(v_i_3290_);
lean_dec(v_i_3290_);
v_res_3294_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_withLocalDeclsD___at___00Lean_Elab_ComputedFields_mkComputedFieldOverrides_spec__1_spec__1(v_sz_boxed_3292_, v_i_boxed_3293_, v_bs_3291_);
return v_res_3294_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalDecls_loop___at___00Lean_Meta_withLocalDecls___at___00Lean_Meta_withLocalDeclsD___at___00Lean_Elab_ComputedFields_mkComputedFieldOverrides_spec__1_spec__2_spec__4___lam__0(lean_object* v___x_3295_, lean_object* v___x_3296_, lean_object* v_a_3297_, lean_object* v___y_3298_, lean_object* v___y_3299_, lean_object* v___y_3300_, lean_object* v___y_3301_){
_start:
{
lean_object* v___x_2818__overap_3303_; lean_object* v___x_3304_; 
v___x_2818__overap_3303_ = l_instInhabitedOfMonad___redArg(v___x_3295_, v___x_3296_);
lean_inc(v___y_3301_);
lean_inc_ref(v___y_3300_);
lean_inc(v___y_3299_);
lean_inc_ref(v___y_3298_);
v___x_3304_ = lean_apply_5(v___x_2818__overap_3303_, v___y_3298_, v___y_3299_, v___y_3300_, v___y_3301_, lean_box(0));
return v___x_3304_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalDecls_loop___at___00Lean_Meta_withLocalDecls___at___00Lean_Meta_withLocalDeclsD___at___00Lean_Elab_ComputedFields_mkComputedFieldOverrides_spec__1_spec__2_spec__4___lam__0___boxed(lean_object* v___x_3305_, lean_object* v___x_3306_, lean_object* v_a_3307_, lean_object* v___y_3308_, lean_object* v___y_3309_, lean_object* v___y_3310_, lean_object* v___y_3311_, lean_object* v___y_3312_){
_start:
{
lean_object* v_res_3313_; 
v_res_3313_ = l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalDecls_loop___at___00Lean_Meta_withLocalDecls___at___00Lean_Meta_withLocalDeclsD___at___00Lean_Elab_ComputedFields_mkComputedFieldOverrides_spec__1_spec__2_spec__4___lam__0(v___x_3305_, v___x_3306_, v_a_3307_, v___y_3308_, v___y_3309_, v___y_3310_, v___y_3311_);
lean_dec(v___y_3311_);
lean_dec_ref(v___y_3310_);
lean_dec(v___y_3309_);
lean_dec_ref(v___y_3308_);
lean_dec_ref(v_a_3307_);
return v_res_3313_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00Lean_Elab_ComputedFields_mkComputedFieldOverrides_spec__2_spec__4___at___00__private_Lean_Meta_Basic_0__Lean_Meta_withLocalDecls_loop___at___00Lean_Meta_withLocalDecls___at___00Lean_Meta_withLocalDeclsD___at___00Lean_Elab_ComputedFields_mkComputedFieldOverrides_spec__1_spec__2_spec__4_spec__8___lam__0___boxed(lean_object* v_acc_3314_, lean_object* v_declInfos_3315_, lean_object* v_k_3316_, lean_object* v_kind_3317_, lean_object* v_b_3318_, lean_object* v___y_3319_, lean_object* v___y_3320_, lean_object* v___y_3321_, lean_object* v___y_3322_, lean_object* v___y_3323_){
_start:
{
uint8_t v_kind_boxed_3324_; lean_object* v_res_3325_; 
v_kind_boxed_3324_ = lean_unbox(v_kind_3317_);
{
struct lean_results_1 _res = l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00Lean_Elab_ComputedFields_mkComputedFieldOverrides_spec__2_spec__4___at___00__private_Lean_Meta_Basic_0__Lean_Meta_withLocalDecls_loop___at___00Lean_Meta_withLocalDecls___at___00Lean_Meta_withLocalDeclsD___at___00Lean_Elab_ComputedFields_mkComputedFieldOverrides_spec__1_spec__2_spec__4_spec__8___lam__0(v_acc_3314_, v_declInfos_3315_, v_k_3316_, v_kind_boxed_3324_, v_b_3318_, v___y_3319_, v___y_3320_, v___y_3321_, v___y_3322_);
v_res_3325_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3325_, 0, _res.v0);
}
lean_dec(v___y_3322_);
lean_dec_ref(v___y_3321_);
lean_dec(v___y_3320_);
lean_dec_ref(v___y_3319_);
return v_res_3325_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00Lean_Elab_ComputedFields_mkComputedFieldOverrides_spec__2_spec__4___at___00__private_Lean_Meta_Basic_0__Lean_Meta_withLocalDecls_loop___at___00Lean_Meta_withLocalDecls___at___00Lean_Meta_withLocalDeclsD___at___00Lean_Elab_ComputedFields_mkComputedFieldOverrides_spec__1_spec__2_spec__4_spec__8(lean_object* v_acc_3326_, lean_object* v_declInfos_3327_, lean_object* v_k_3328_, uint8_t v_kind_3329_, lean_object* v_name_3330_, uint8_t v_bi_3331_, lean_object* v_type_3332_, uint8_t v_kind_3333_, lean_object* v___y_3334_, lean_object* v___y_3335_, lean_object* v___y_3336_, lean_object* v___y_3337_){
_start:
{
lean_object* v___x_3339_; lean_object* v___f_3340_; lean_object* v___y_3341_; uint8_t v___y_3342_; 
v___x_3339_ = lean_box(v_kind_3329_);
v___f_3340_ = lean_alloc_closure((void*)(l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00Lean_Elab_ComputedFields_mkComputedFieldOverrides_spec__2_spec__4___at___00__private_Lean_Meta_Basic_0__Lean_Meta_withLocalDecls_loop___at___00Lean_Meta_withLocalDecls___at___00Lean_Meta_withLocalDeclsD___at___00Lean_Elab_ComputedFields_mkComputedFieldOverrides_spec__1_spec__2_spec__4_spec__8___lam__0___boxed), 10, 4);
lean_closure_set(v___f_3340_, 0, v_acc_3326_);
lean_closure_set(v___f_3340_, 1, v_declInfos_3327_);
lean_closure_set(v___f_3340_, 2, v_k_3328_);
lean_closure_set(v___f_3340_, 3, v___x_3339_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalDeclImp(lean_box(0), v_name_3330_, v_bi_3331_, v_type_3332_, v___f_3340_, v_kind_3333_, v___y_3334_, v___y_3335_, v___y_3336_, v___y_3337_);
v___y_3341_ = _res.v0;
v___y_3342_ = _res.v1;
}
if (v___y_3342_ == 0)
{
uint8_t v_tag_3343_; 
v_tag_3343_ = 0;
struct lean_results_1 _res = {v___y_3341_, v_tag_3343_};
return _res;
}
else
{
uint8_t v_tag_3344_; 
v_tag_3344_ = 1;
struct lean_results_1 _res = {v___y_3341_, v_tag_3344_};
return _res;
}
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalDecls_loop___at___00Lean_Meta_withLocalDecls___at___00Lean_Meta_withLocalDeclsD___at___00Lean_Elab_ComputedFields_mkComputedFieldOverrides_spec__1_spec__2_spec__4(lean_object* v_declInfos_3345_, lean_object* v_k_3346_, uint8_t v_kind_3347_, lean_object* v_acc_3348_, lean_object* v___y_3349_, lean_object* v___y_3350_, lean_object* v___y_3351_, lean_object* v___y_3352_){
_start:
{
lean_object* v___x_3354_; lean_object* v___x_3355_; lean_object* v_toApplicative_3356_; lean_object* v___x_3358_; uint8_t v_isShared_3359_; uint8_t v_isSharedCheck_3437_; 
v___x_3354_ = lean_obj_once(&l_panic___at___00Lean_getConstInfoCtor___at___00Lean_Elab_ComputedFields_isScalarField_spec__0_spec__0___closed__0, &l_panic___at___00Lean_getConstInfoCtor___at___00Lean_Elab_ComputedFields_isScalarField_spec__0_spec__0___closed__0_once, _init_l_panic___at___00Lean_getConstInfoCtor___at___00Lean_Elab_ComputedFields_isScalarField_spec__0_spec__0___closed__0);
v___x_3355_ = l_StateRefT_x27_instMonad___redArg(v___x_3354_);
v_toApplicative_3356_ = lean_ctor_get(v___x_3355_, 0);
v_isSharedCheck_3437_ = !lean_is_exclusive(v___x_3355_);
if (v_isSharedCheck_3437_ == 0)
{
lean_object* v_unused_3438_; 
v_unused_3438_ = lean_ctor_get(v___x_3355_, 1);
lean_dec(v_unused_3438_);
v___x_3358_ = v___x_3355_;
v_isShared_3359_ = v_isSharedCheck_3437_;
goto v_resetjp_3357_;
}
else
{
lean_inc(v_toApplicative_3356_);
lean_dec(v___x_3355_);
v___x_3358_ = lean_box(0);
v_isShared_3359_ = v_isSharedCheck_3437_;
goto v_resetjp_3357_;
}
v_resetjp_3357_:
{
lean_object* v_toFunctor_3360_; lean_object* v_toSeq_3361_; lean_object* v_toSeqLeft_3362_; lean_object* v_toSeqRight_3363_; lean_object* v___x_3365_; uint8_t v_isShared_3366_; uint8_t v_isSharedCheck_3435_; 
v_toFunctor_3360_ = lean_ctor_get(v_toApplicative_3356_, 0);
v_toSeq_3361_ = lean_ctor_get(v_toApplicative_3356_, 2);
v_toSeqLeft_3362_ = lean_ctor_get(v_toApplicative_3356_, 3);
v_toSeqRight_3363_ = lean_ctor_get(v_toApplicative_3356_, 4);
v_isSharedCheck_3435_ = !lean_is_exclusive(v_toApplicative_3356_);
if (v_isSharedCheck_3435_ == 0)
{
lean_object* v_unused_3436_; 
v_unused_3436_ = lean_ctor_get(v_toApplicative_3356_, 1);
lean_dec(v_unused_3436_);
v___x_3365_ = v_toApplicative_3356_;
v_isShared_3366_ = v_isSharedCheck_3435_;
goto v_resetjp_3364_;
}
else
{
lean_inc(v_toSeqRight_3363_);
lean_inc(v_toSeqLeft_3362_);
lean_inc(v_toSeq_3361_);
lean_inc(v_toFunctor_3360_);
lean_dec(v_toApplicative_3356_);
v___x_3365_ = lean_box(0);
v_isShared_3366_ = v_isSharedCheck_3435_;
goto v_resetjp_3364_;
}
v_resetjp_3364_:
{
lean_object* v___f_3367_; lean_object* v___f_3368_; lean_object* v___f_3369_; lean_object* v___f_3370_; lean_object* v___x_3371_; lean_object* v___f_3372_; lean_object* v___f_3373_; lean_object* v___f_3374_; lean_object* v___x_3376_; 
v___f_3367_ = ((lean_object*)(l_panic___at___00Lean_getConstInfoCtor___at___00Lean_Elab_ComputedFields_isScalarField_spec__0_spec__0___closed__1));
v___f_3368_ = ((lean_object*)(l_panic___at___00Lean_getConstInfoCtor___at___00Lean_Elab_ComputedFields_isScalarField_spec__0_spec__0___closed__2));
lean_inc_ref(v_toFunctor_3360_);
v___f_3369_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__0), 6, 1);
lean_closure_set(v___f_3369_, 0, v_toFunctor_3360_);
v___f_3370_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_3370_, 0, v_toFunctor_3360_);
v___x_3371_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3371_, 0, v___f_3369_);
lean_ctor_set(v___x_3371_, 1, v___f_3370_);
v___f_3372_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_3372_, 0, v_toSeqRight_3363_);
v___f_3373_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__3), 6, 1);
lean_closure_set(v___f_3373_, 0, v_toSeqLeft_3362_);
v___f_3374_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__4), 6, 1);
lean_closure_set(v___f_3374_, 0, v_toSeq_3361_);
if (v_isShared_3366_ == 0)
{
lean_ctor_set(v___x_3365_, 4, v___f_3372_);
lean_ctor_set(v___x_3365_, 3, v___f_3373_);
lean_ctor_set(v___x_3365_, 2, v___f_3374_);
lean_ctor_set(v___x_3365_, 1, v___f_3367_);
lean_ctor_set(v___x_3365_, 0, v___x_3371_);
v___x_3376_ = v___x_3365_;
goto v_reusejp_3375_;
}
else
{
lean_object* v_reuseFailAlloc_3434_; 
v_reuseFailAlloc_3434_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3434_, 0, v___x_3371_);
lean_ctor_set(v_reuseFailAlloc_3434_, 1, v___f_3367_);
lean_ctor_set(v_reuseFailAlloc_3434_, 2, v___f_3374_);
lean_ctor_set(v_reuseFailAlloc_3434_, 3, v___f_3373_);
lean_ctor_set(v_reuseFailAlloc_3434_, 4, v___f_3372_);
v___x_3376_ = v_reuseFailAlloc_3434_;
goto v_reusejp_3375_;
}
v_reusejp_3375_:
{
lean_object* v___x_3378_; 
if (v_isShared_3359_ == 0)
{
lean_ctor_set(v___x_3358_, 1, v___f_3368_);
lean_ctor_set(v___x_3358_, 0, v___x_3376_);
v___x_3378_ = v___x_3358_;
goto v_reusejp_3377_;
}
else
{
lean_object* v_reuseFailAlloc_3433_; 
v_reuseFailAlloc_3433_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3433_, 0, v___x_3376_);
lean_ctor_set(v_reuseFailAlloc_3433_, 1, v___f_3368_);
v___x_3378_ = v_reuseFailAlloc_3433_;
goto v_reusejp_3377_;
}
v_reusejp_3377_:
{
lean_object* v___x_3379_; lean_object* v_toApplicative_3380_; lean_object* v___x_3382_; uint8_t v_isShared_3383_; uint8_t v_isSharedCheck_3431_; 
v___x_3379_ = l_StateRefT_x27_instMonad___redArg(v___x_3378_);
v_toApplicative_3380_ = lean_ctor_get(v___x_3379_, 0);
v_isSharedCheck_3431_ = !lean_is_exclusive(v___x_3379_);
if (v_isSharedCheck_3431_ == 0)
{
lean_object* v_unused_3432_; 
v_unused_3432_ = lean_ctor_get(v___x_3379_, 1);
lean_dec(v_unused_3432_);
v___x_3382_ = v___x_3379_;
v_isShared_3383_ = v_isSharedCheck_3431_;
goto v_resetjp_3381_;
}
else
{
lean_inc(v_toApplicative_3380_);
lean_dec(v___x_3379_);
v___x_3382_ = lean_box(0);
v_isShared_3383_ = v_isSharedCheck_3431_;
goto v_resetjp_3381_;
}
v_resetjp_3381_:
{
lean_object* v_toFunctor_3384_; lean_object* v_toSeq_3385_; lean_object* v_toSeqLeft_3386_; lean_object* v_toSeqRight_3387_; lean_object* v___x_3389_; uint8_t v_isShared_3390_; uint8_t v_isSharedCheck_3429_; 
v_toFunctor_3384_ = lean_ctor_get(v_toApplicative_3380_, 0);
v_toSeq_3385_ = lean_ctor_get(v_toApplicative_3380_, 2);
v_toSeqLeft_3386_ = lean_ctor_get(v_toApplicative_3380_, 3);
v_toSeqRight_3387_ = lean_ctor_get(v_toApplicative_3380_, 4);
v_isSharedCheck_3429_ = !lean_is_exclusive(v_toApplicative_3380_);
if (v_isSharedCheck_3429_ == 0)
{
lean_object* v_unused_3430_; 
v_unused_3430_ = lean_ctor_get(v_toApplicative_3380_, 1);
lean_dec(v_unused_3430_);
v___x_3389_ = v_toApplicative_3380_;
v_isShared_3390_ = v_isSharedCheck_3429_;
goto v_resetjp_3388_;
}
else
{
lean_inc(v_toSeqRight_3387_);
lean_inc(v_toSeqLeft_3386_);
lean_inc(v_toSeq_3385_);
lean_inc(v_toFunctor_3384_);
lean_dec(v_toApplicative_3380_);
v___x_3389_ = lean_box(0);
v_isShared_3390_ = v_isSharedCheck_3429_;
goto v_resetjp_3388_;
}
v_resetjp_3388_:
{
lean_object* v___f_3391_; lean_object* v___f_3392_; lean_object* v___f_3393_; lean_object* v___f_3394_; lean_object* v___x_3395_; lean_object* v___f_3396_; lean_object* v___f_3397_; lean_object* v___f_3398_; lean_object* v___x_3400_; 
v___f_3391_ = ((lean_object*)(l_panic___at___00Lean_getConstInfoCtor___at___00Lean_Elab_ComputedFields_getComputedFieldValue_spec__2_spec__4___closed__0));
v___f_3392_ = ((lean_object*)(l_panic___at___00Lean_getConstInfoCtor___at___00Lean_Elab_ComputedFields_getComputedFieldValue_spec__2_spec__4___closed__1));
lean_inc_ref(v_toFunctor_3384_);
v___f_3393_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__0), 6, 1);
lean_closure_set(v___f_3393_, 0, v_toFunctor_3384_);
v___f_3394_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_3394_, 0, v_toFunctor_3384_);
v___x_3395_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3395_, 0, v___f_3393_);
lean_ctor_set(v___x_3395_, 1, v___f_3394_);
v___f_3396_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_3396_, 0, v_toSeqRight_3387_);
v___f_3397_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__3), 6, 1);
lean_closure_set(v___f_3397_, 0, v_toSeqLeft_3386_);
v___f_3398_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__4), 6, 1);
lean_closure_set(v___f_3398_, 0, v_toSeq_3385_);
if (v_isShared_3390_ == 0)
{
lean_ctor_set(v___x_3389_, 4, v___f_3396_);
lean_ctor_set(v___x_3389_, 3, v___f_3397_);
lean_ctor_set(v___x_3389_, 2, v___f_3398_);
lean_ctor_set(v___x_3389_, 1, v___f_3391_);
lean_ctor_set(v___x_3389_, 0, v___x_3395_);
v___x_3400_ = v___x_3389_;
goto v_reusejp_3399_;
}
else
{
lean_object* v_reuseFailAlloc_3428_; 
v_reuseFailAlloc_3428_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3428_, 0, v___x_3395_);
lean_ctor_set(v_reuseFailAlloc_3428_, 1, v___f_3391_);
lean_ctor_set(v_reuseFailAlloc_3428_, 2, v___f_3398_);
lean_ctor_set(v_reuseFailAlloc_3428_, 3, v___f_3397_);
lean_ctor_set(v_reuseFailAlloc_3428_, 4, v___f_3396_);
v___x_3400_ = v_reuseFailAlloc_3428_;
goto v_reusejp_3399_;
}
v_reusejp_3399_:
{
lean_object* v___x_3402_; 
if (v_isShared_3383_ == 0)
{
lean_ctor_set(v___x_3382_, 1, v___f_3392_);
lean_ctor_set(v___x_3382_, 0, v___x_3400_);
v___x_3402_ = v___x_3382_;
goto v_reusejp_3401_;
}
else
{
lean_object* v_reuseFailAlloc_3427_; 
v_reuseFailAlloc_3427_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3427_, 0, v___x_3400_);
lean_ctor_set(v_reuseFailAlloc_3427_, 1, v___f_3392_);
v___x_3402_ = v_reuseFailAlloc_3427_;
goto v_reusejp_3401_;
}
v_reusejp_3401_:
{
lean_object* v___x_3403_; lean_object* v___x_3404_; uint8_t v___x_3405_; 
v___x_3403_ = lean_array_get_size(v_acc_3348_);
v___x_3404_ = lean_array_get_size(v_declInfos_3345_);
v___x_3405_ = lean_nat_dec_lt(v___x_3403_, v___x_3404_);
if (v___x_3405_ == 0)
{
lean_object* v___x_3406_; 
lean_dec_ref(v___x_3402_);
lean_dec_ref(v_declInfos_3345_);
lean_inc(v___y_3352_);
lean_inc_ref(v___y_3351_);
lean_inc(v___y_3350_);
lean_inc_ref(v___y_3349_);
v___x_3406_ = lean_apply_6(v_k_3346_, v_acc_3348_, v___y_3349_, v___y_3350_, v___y_3351_, v___y_3352_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_3406_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_3406_);
lean_dec_ref(v___x_3406_);
return _res;
}
else
{
lean_object* v___x_3407_; uint8_t v___x_3408_; lean_object* v___x_3409_; lean_object* v___f_3410_; lean_object* v___f_3411_; lean_object* v___x_3412_; lean_object* v___x_3413_; lean_object* v___x_3414_; lean_object* v___x_3415_; lean_object* v_snd_3416_; lean_object* v_fst_3417_; lean_object* v_fst_3418_; lean_object* v_snd_3419_; lean_object* v___x_3420_; 
v___x_3407_ = lean_box(0);
v___x_3408_ = 0;
v___x_3409_ = l_Lean_instInhabitedExpr;
v___f_3410_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalDecls_loop___at___00Lean_Meta_withLocalDecls___at___00Lean_Meta_withLocalDeclsD___at___00Lean_Elab_ComputedFields_mkComputedFieldOverrides_spec__1_spec__2_spec__4___lam__0___boxed), 8, 2);
lean_closure_set(v___f_3410_, 0, v___x_3402_);
lean_closure_set(v___f_3410_, 1, v___x_3409_);
v___f_3411_ = lean_alloc_closure((void*)(l_Pi_instInhabited___redArg___lam__0), 2, 1);
lean_closure_set(v___f_3411_, 0, v___f_3410_);
v___x_3412_ = lean_box(v___x_3408_);
v___x_3413_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3413_, 0, v___x_3412_);
lean_ctor_set(v___x_3413_, 1, v___f_3411_);
v___x_3414_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3414_, 0, v___x_3407_);
lean_ctor_set(v___x_3414_, 1, v___x_3413_);
v___x_3415_ = lean_array_get(v___x_3414_, v_declInfos_3345_, v___x_3403_);
lean_dec_ref_known(v___x_3414_, 2);
v_snd_3416_ = lean_ctor_get(v___x_3415_, 1);
lean_inc(v_snd_3416_);
v_fst_3417_ = lean_ctor_get(v___x_3415_, 0);
lean_inc(v_fst_3417_);
lean_dec(v___x_3415_);
v_fst_3418_ = lean_ctor_get(v_snd_3416_, 0);
lean_inc(v_fst_3418_);
v_snd_3419_ = lean_ctor_get(v_snd_3416_, 1);
lean_inc(v_snd_3419_);
lean_dec(v_snd_3416_);
lean_inc(v___y_3352_);
lean_inc_ref(v___y_3351_);
lean_inc(v___y_3350_);
lean_inc_ref(v___y_3349_);
lean_inc_ref(v_acc_3348_);
v___x_3420_ = lean_apply_6(v_snd_3419_, v_acc_3348_, v___y_3349_, v___y_3350_, v___y_3351_, v___y_3352_, lean_box(0));
if (lean_ptr_tag(v___x_3420_) == 0)
{
lean_object* v_a_3421_; uint8_t v___x_3422_; 
v_a_3421_ = lean_ctor_get(v___x_3420_, 0);
lean_inc(v_a_3421_);
lean_dec_ref_known(v___x_3420_, 1);
v___x_3422_ = lean_unbox(v_fst_3418_);
lean_dec(v_fst_3418_);
return l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00Lean_Elab_ComputedFields_mkComputedFieldOverrides_spec__2_spec__4___at___00__private_Lean_Meta_Basic_0__Lean_Meta_withLocalDecls_loop___at___00Lean_Meta_withLocalDecls___at___00Lean_Meta_withLocalDeclsD___at___00Lean_Elab_ComputedFields_mkComputedFieldOverrides_spec__1_spec__2_spec__4_spec__8(v_acc_3348_, v_declInfos_3345_, v_k_3346_, v_kind_3347_, v_fst_3417_, v___x_3422_, v_a_3421_, v_kind_3347_, v___y_3349_, v___y_3350_, v___y_3351_, v___y_3352_);
}
else
{
lean_object* v_a_3425_; uint8_t v_tag_3426_; 
lean_dec(v_fst_3418_);
lean_dec(v_fst_3417_);
lean_dec_ref(v_acc_3348_);
lean_dec_ref(v_k_3346_);
lean_dec_ref(v_declInfos_3345_);
v_a_3425_ = lean_ctor_get(v___x_3420_, 0);
lean_inc(v_a_3425_);
lean_dec_ref_known(v___x_3420_, 1);
v_tag_3426_ = 1;
struct lean_results_1 _res = {v_a_3425_, v_tag_3426_};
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
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00Lean_Elab_ComputedFields_mkComputedFieldOverrides_spec__2_spec__4___at___00__private_Lean_Meta_Basic_0__Lean_Meta_withLocalDecls_loop___at___00Lean_Meta_withLocalDecls___at___00Lean_Meta_withLocalDeclsD___at___00Lean_Elab_ComputedFields_mkComputedFieldOverrides_spec__1_spec__2_spec__4_spec__8___lam__0(lean_object* v_acc_3439_, lean_object* v_declInfos_3440_, lean_object* v_k_3441_, uint8_t v_kind_3442_, lean_object* v_b_3443_, lean_object* v___y_3444_, lean_object* v___y_3445_, lean_object* v___y_3446_, lean_object* v___y_3447_){
_start:
{
lean_object* v___x_3449_; 
v___x_3449_ = lean_array_push(v_acc_3439_, v_b_3443_);
return l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalDecls_loop___at___00Lean_Meta_withLocalDecls___at___00Lean_Meta_withLocalDeclsD___at___00Lean_Elab_ComputedFields_mkComputedFieldOverrides_spec__1_spec__2_spec__4(v_declInfos_3440_, v_k_3441_, v_kind_3442_, v___x_3449_, v___y_3444_, v___y_3445_, v___y_3446_, v___y_3447_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00Lean_Elab_ComputedFields_mkComputedFieldOverrides_spec__2_spec__4___at___00__private_Lean_Meta_Basic_0__Lean_Meta_withLocalDecls_loop___at___00Lean_Meta_withLocalDecls___at___00Lean_Meta_withLocalDeclsD___at___00Lean_Elab_ComputedFields_mkComputedFieldOverrides_spec__1_spec__2_spec__4_spec__8___boxed(lean_object* v_acc_3452_, lean_object* v_declInfos_3453_, lean_object* v_k_3454_, lean_object* v_kind_3455_, lean_object* v_name_3456_, lean_object* v_bi_3457_, lean_object* v_type_3458_, lean_object* v_kind_3459_, lean_object* v___y_3460_, lean_object* v___y_3461_, lean_object* v___y_3462_, lean_object* v___y_3463_, lean_object* v___y_3464_){
_start:
{
uint8_t v_kind_boxed_3465_; uint8_t v_bi_boxed_3466_; uint8_t v_kind_boxed_3467_; lean_object* v_res_3468_; 
v_kind_boxed_3465_ = lean_unbox(v_kind_3455_);
v_bi_boxed_3466_ = lean_unbox(v_bi_3457_);
v_kind_boxed_3467_ = lean_unbox(v_kind_3459_);
{
struct lean_results_1 _res = l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00Lean_Elab_ComputedFields_mkComputedFieldOverrides_spec__2_spec__4___at___00__private_Lean_Meta_Basic_0__Lean_Meta_withLocalDecls_loop___at___00Lean_Meta_withLocalDecls___at___00Lean_Meta_withLocalDeclsD___at___00Lean_Elab_ComputedFields_mkComputedFieldOverrides_spec__1_spec__2_spec__4_spec__8(v_acc_3452_, v_declInfos_3453_, v_k_3454_, v_kind_boxed_3465_, v_name_3456_, v_bi_boxed_3466_, v_type_3458_, v_kind_boxed_3467_, v___y_3460_, v___y_3461_, v___y_3462_, v___y_3463_);
v_res_3468_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3468_, 0, _res.v0);
}
lean_dec(v___y_3463_);
lean_dec_ref(v___y_3462_);
lean_dec(v___y_3461_);
lean_dec_ref(v___y_3460_);
return v_res_3468_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalDecls_loop___at___00Lean_Meta_withLocalDecls___at___00Lean_Meta_withLocalDeclsD___at___00Lean_Elab_ComputedFields_mkComputedFieldOverrides_spec__1_spec__2_spec__4___boxed(lean_object* v_declInfos_3469_, lean_object* v_k_3470_, lean_object* v_kind_3471_, lean_object* v_acc_3472_, lean_object* v___y_3473_, lean_object* v___y_3474_, lean_object* v___y_3475_, lean_object* v___y_3476_, lean_object* v___y_3477_){
_start:
{
uint8_t v_kind_boxed_3478_; lean_object* v_res_3479_; 
v_kind_boxed_3478_ = lean_unbox(v_kind_3471_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalDecls_loop___at___00Lean_Meta_withLocalDecls___at___00Lean_Meta_withLocalDeclsD___at___00Lean_Elab_ComputedFields_mkComputedFieldOverrides_spec__1_spec__2_spec__4(v_declInfos_3469_, v_k_3470_, v_kind_boxed_3478_, v_acc_3472_, v___y_3473_, v___y_3474_, v___y_3475_, v___y_3476_);
v_res_3479_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3479_, 0, _res.v0);
}
lean_dec(v___y_3476_);
lean_dec_ref(v___y_3475_);
lean_dec(v___y_3474_);
lean_dec_ref(v___y_3473_);
return v_res_3479_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDecls___at___00Lean_Meta_withLocalDeclsD___at___00Lean_Elab_ComputedFields_mkComputedFieldOverrides_spec__1_spec__2(lean_object* v_declInfos_3480_, lean_object* v_k_3481_, uint8_t v_kind_3482_, lean_object* v___y_3483_, lean_object* v___y_3484_, lean_object* v___y_3485_, lean_object* v___y_3486_){
_start:
{
lean_object* v___x_3488_; 
v___x_3488_ = ((lean_object*)(l_Lean_Elab_ComputedFields_getComputedFieldValue___closed__4));
return l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalDecls_loop___at___00Lean_Meta_withLocalDecls___at___00Lean_Meta_withLocalDeclsD___at___00Lean_Elab_ComputedFields_mkComputedFieldOverrides_spec__1_spec__2_spec__4(v_declInfos_3480_, v_k_3481_, v_kind_3482_, v___x_3488_, v___y_3483_, v___y_3484_, v___y_3485_, v___y_3486_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecls___at___00Lean_Meta_withLocalDeclsD___at___00Lean_Elab_ComputedFields_mkComputedFieldOverrides_spec__1_spec__2___boxed(lean_object* v_declInfos_3491_, lean_object* v_k_3492_, lean_object* v_kind_3493_, lean_object* v___y_3494_, lean_object* v___y_3495_, lean_object* v___y_3496_, lean_object* v___y_3497_, lean_object* v___y_3498_){
_start:
{
uint8_t v_kind_boxed_3499_; lean_object* v_res_3500_; 
v_kind_boxed_3499_ = lean_unbox(v_kind_3493_);
{
struct lean_results_1 _res = l_Lean_Meta_withLocalDecls___at___00Lean_Meta_withLocalDeclsD___at___00Lean_Elab_ComputedFields_mkComputedFieldOverrides_spec__1_spec__2(v_declInfos_3491_, v_k_3492_, v_kind_boxed_3499_, v___y_3494_, v___y_3495_, v___y_3496_, v___y_3497_);
v_res_3500_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3500_, 0, _res.v0);
}
lean_dec(v___y_3497_);
lean_dec_ref(v___y_3496_);
lean_dec(v___y_3495_);
lean_dec_ref(v___y_3494_);
return v_res_3500_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDeclsD___at___00Lean_Elab_ComputedFields_mkComputedFieldOverrides_spec__1(lean_object* v_declInfos_3501_, lean_object* v_k_3502_, uint8_t v_kind_3503_, lean_object* v___y_3504_, lean_object* v___y_3505_, lean_object* v___y_3506_, lean_object* v___y_3507_){
_start:
{
size_t v_sz_3509_; size_t v___x_3510_; lean_object* v___x_3511_; 
v_sz_3509_ = lean_array_size(v_declInfos_3501_);
v___x_3510_ = ((size_t)0ULL);
v___x_3511_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_withLocalDeclsD___at___00Lean_Elab_ComputedFields_mkComputedFieldOverrides_spec__1_spec__1(v_sz_3509_, v___x_3510_, v_declInfos_3501_);
return l_Lean_Meta_withLocalDecls___at___00Lean_Meta_withLocalDeclsD___at___00Lean_Elab_ComputedFields_mkComputedFieldOverrides_spec__1_spec__2(v___x_3511_, v_k_3502_, v_kind_3503_, v___y_3504_, v___y_3505_, v___y_3506_, v___y_3507_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDeclsD___at___00Lean_Elab_ComputedFields_mkComputedFieldOverrides_spec__1___boxed(lean_object* v_declInfos_3514_, lean_object* v_k_3515_, lean_object* v_kind_3516_, lean_object* v___y_3517_, lean_object* v___y_3518_, lean_object* v___y_3519_, lean_object* v___y_3520_, lean_object* v___y_3521_){
_start:
{
uint8_t v_kind_boxed_3522_; lean_object* v_res_3523_; 
v_kind_boxed_3522_ = lean_unbox(v_kind_3516_);
{
struct lean_results_1 _res = l_Lean_Meta_withLocalDeclsD___at___00Lean_Elab_ComputedFields_mkComputedFieldOverrides_spec__1(v_declInfos_3514_, v_k_3515_, v_kind_boxed_3522_, v___y_3517_, v___y_3518_, v___y_3519_, v___y_3520_);
v_res_3523_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3523_, 0, _res.v0);
}
lean_dec(v___y_3520_);
lean_dec_ref(v___y_3519_);
lean_dec(v___y_3518_);
lean_dec_ref(v___y_3517_);
return v_res_3523_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_ComputedFields_mkComputedFieldOverrides___lam__1(lean_object* v_paramsIndices_3524_, lean_object* v_numParams_3525_, lean_object* v_a_3526_, lean_object* v___x_3527_, lean_object* v_compFields_3528_, lean_object* v_val_3529_, lean_object* v___y_3530_, lean_object* v___y_3531_, lean_object* v___y_3532_, lean_object* v___y_3533_){
_start:
{
lean_object* v___x_3535_; lean_object* v___x_3536_; lean_object* v___x_3537_; lean_object* v___x_3538_; lean_object* v_lower_3540_; lean_object* v_upper_3541_; lean_object* v___x_3551_; uint8_t v___x_3552_; 
v___x_3535_ = lean_unsigned_to_nat(0u);
lean_inc(v_numParams_3525_);
lean_inc_ref(v_paramsIndices_3524_);
v___x_3536_ = l_Array_toSubarray___redArg(v_paramsIndices_3524_, v___x_3535_, v_numParams_3525_);
v___x_3537_ = ((lean_object*)(l_Lean_Elab_ComputedFields_getComputedFieldValue___closed__4));
v___x_3538_ = l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00Lean_Elab_ComputedFields_overrideCasesOn_spec__1___redArg(v___x_3536_, v___x_3537_);
v___x_3551_ = lean_array_get_size(v_paramsIndices_3524_);
v___x_3552_ = lean_nat_dec_le(v_numParams_3525_, v___x_3535_);
if (v___x_3552_ == 0)
{
v_lower_3540_ = v_numParams_3525_;
v_upper_3541_ = v___x_3551_;
goto v___jp_3539_;
}
else
{
lean_dec(v_numParams_3525_);
v_lower_3540_ = v___x_3535_;
v_upper_3541_ = v___x_3551_;
goto v___jp_3539_;
}
v___jp_3539_:
{
lean_object* v___x_3542_; lean_object* v___x_3543_; lean_object* v___f_3544_; size_t v_sz_3545_; size_t v___x_3546_; lean_object* v___x_3547_; uint8_t v___x_3548_; 
v___x_3542_ = l_Array_toSubarray___redArg(v_paramsIndices_3524_, v_lower_3540_, v_upper_3541_);
v___x_3543_ = l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00Lean_Elab_ComputedFields_overrideCasesOn_spec__1___redArg(v___x_3542_, v___x_3537_);
lean_inc_ref(v_val_3529_);
lean_inc_ref(v___x_3543_);
lean_inc_ref(v_compFields_3528_);
lean_inc_ref(v___x_3538_);
v___f_3544_ = lean_alloc_closure((void*)(l_Lean_Elab_ComputedFields_mkComputedFieldOverrides___lam__0___boxed), 12, 6);
lean_closure_set(v___f_3544_, 0, v_a_3526_);
lean_closure_set(v___f_3544_, 1, v___x_3527_);
lean_closure_set(v___f_3544_, 2, v___x_3538_);
lean_closure_set(v___f_3544_, 3, v_compFields_3528_);
lean_closure_set(v___f_3544_, 4, v___x_3543_);
lean_closure_set(v___f_3544_, 5, v_val_3529_);
v_sz_3545_ = lean_array_size(v_compFields_3528_);
v___x_3546_ = ((size_t)0ULL);
v___x_3547_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_ComputedFields_mkComputedFieldOverrides_spec__0(v___x_3538_, v___x_3543_, v_val_3529_, v_sz_3545_, v___x_3546_, v_compFields_3528_);
v___x_3548_ = 0;
return l_Lean_Meta_withLocalDeclsD___at___00Lean_Elab_ComputedFields_mkComputedFieldOverrides_spec__1(v___x_3547_, v___f_3544_, v___x_3548_, v___y_3530_, v___y_3531_, v___y_3532_, v___y_3533_);
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_ComputedFields_mkComputedFieldOverrides___lam__1___boxed(lean_object* v_paramsIndices_3553_, lean_object* v_numParams_3554_, lean_object* v_a_3555_, lean_object* v___x_3556_, lean_object* v_compFields_3557_, lean_object* v_val_3558_, lean_object* v___y_3559_, lean_object* v___y_3560_, lean_object* v___y_3561_, lean_object* v___y_3562_, lean_object* v___y_3563_){
_start:
{
lean_object* v_res_3564_; 
{
struct lean_results_1 _res = l_Lean_Elab_ComputedFields_mkComputedFieldOverrides___lam__1(v_paramsIndices_3553_, v_numParams_3554_, v_a_3555_, v___x_3556_, v_compFields_3557_, v_val_3558_, v___y_3559_, v___y_3560_, v___y_3561_, v___y_3562_);
v_res_3564_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3564_, 0, _res.v0);
}
lean_dec(v___y_3562_);
lean_dec_ref(v___y_3561_);
lean_dec(v___y_3560_);
lean_dec_ref(v___y_3559_);
return v_res_3564_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00Lean_Elab_ComputedFields_mkComputedFieldOverrides_spec__2_spec__4___redArg___lam__0(lean_object* v_k_3565_, lean_object* v_b_3566_, lean_object* v___y_3567_, lean_object* v___y_3568_, lean_object* v___y_3569_, lean_object* v___y_3570_){
_start:
{
lean_object* v___x_3572_; 
lean_inc(v___y_3570_);
lean_inc_ref(v___y_3569_);
lean_inc(v___y_3568_);
lean_inc_ref(v___y_3567_);
v___x_3572_ = lean_apply_6(v_k_3565_, v_b_3566_, v___y_3567_, v___y_3568_, v___y_3569_, v___y_3570_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_3572_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_3572_);
lean_dec_ref(v___x_3572_);
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00Lean_Elab_ComputedFields_mkComputedFieldOverrides_spec__2_spec__4___redArg___lam__0___boxed(lean_object* v_k_3573_, lean_object* v_b_3574_, lean_object* v___y_3575_, lean_object* v___y_3576_, lean_object* v___y_3577_, lean_object* v___y_3578_, lean_object* v___y_3579_){
_start:
{
lean_object* v_res_3580_; 
{
struct lean_results_1 _res = l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00Lean_Elab_ComputedFields_mkComputedFieldOverrides_spec__2_spec__4___redArg___lam__0(v_k_3573_, v_b_3574_, v___y_3575_, v___y_3576_, v___y_3577_, v___y_3578_);
v_res_3580_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3580_, 0, _res.v0);
}
lean_dec(v___y_3578_);
lean_dec_ref(v___y_3577_);
lean_dec(v___y_3576_);
lean_dec_ref(v___y_3575_);
return v_res_3580_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00Lean_Elab_ComputedFields_mkComputedFieldOverrides_spec__2_spec__4___redArg(lean_object* v_name_3581_, uint8_t v_bi_3582_, lean_object* v_type_3583_, lean_object* v_k_3584_, uint8_t v_kind_3585_, lean_object* v___y_3586_, lean_object* v___y_3587_, lean_object* v___y_3588_, lean_object* v___y_3589_){
_start:
{
lean_object* v___f_3591_; lean_object* v___y_3592_; uint8_t v___y_3593_; 
v___f_3591_ = lean_alloc_closure((void*)(l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00Lean_Elab_ComputedFields_mkComputedFieldOverrides_spec__2_spec__4___redArg___lam__0___boxed), 7, 1);
lean_closure_set(v___f_3591_, 0, v_k_3584_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalDeclImp(lean_box(0), v_name_3581_, v_bi_3582_, v_type_3583_, v___f_3591_, v_kind_3585_, v___y_3586_, v___y_3587_, v___y_3588_, v___y_3589_);
v___y_3592_ = _res.v0;
v___y_3593_ = _res.v1;
}
if (v___y_3593_ == 0)
{
uint8_t v_tag_3594_; 
v_tag_3594_ = 0;
struct lean_results_1 _res = {v___y_3592_, v_tag_3594_};
return _res;
}
else
{
uint8_t v_tag_3595_; 
v_tag_3595_ = 1;
struct lean_results_1 _res = {v___y_3592_, v_tag_3595_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00Lean_Elab_ComputedFields_mkComputedFieldOverrides_spec__2_spec__4___redArg___boxed(lean_object* v_name_3596_, lean_object* v_bi_3597_, lean_object* v_type_3598_, lean_object* v_k_3599_, lean_object* v_kind_3600_, lean_object* v___y_3601_, lean_object* v___y_3602_, lean_object* v___y_3603_, lean_object* v___y_3604_, lean_object* v___y_3605_){
_start:
{
uint8_t v_bi_boxed_3606_; uint8_t v_kind_boxed_3607_; lean_object* v_res_3608_; 
v_bi_boxed_3606_ = lean_unbox(v_bi_3597_);
v_kind_boxed_3607_ = lean_unbox(v_kind_3600_);
{
struct lean_results_1 _res = l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00Lean_Elab_ComputedFields_mkComputedFieldOverrides_spec__2_spec__4___redArg(v_name_3596_, v_bi_boxed_3606_, v_type_3598_, v_k_3599_, v_kind_boxed_3607_, v___y_3601_, v___y_3602_, v___y_3603_, v___y_3604_);
v_res_3608_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3608_, 0, _res.v0);
}
lean_dec(v___y_3604_);
lean_dec_ref(v___y_3603_);
lean_dec(v___y_3602_);
lean_dec_ref(v___y_3601_);
return v_res_3608_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDeclD___at___00Lean_Elab_ComputedFields_mkComputedFieldOverrides_spec__2___redArg(lean_object* v_name_3609_, lean_object* v_type_3610_, lean_object* v_k_3611_, lean_object* v___y_3612_, lean_object* v___y_3613_, lean_object* v___y_3614_, lean_object* v___y_3615_){
_start:
{
uint8_t v___x_3617_; uint8_t v___x_3618_; 
v___x_3617_ = 0;
v___x_3618_ = 0;
return l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00Lean_Elab_ComputedFields_mkComputedFieldOverrides_spec__2_spec__4___redArg(v_name_3609_, v___x_3617_, v_type_3610_, v_k_3611_, v___x_3618_, v___y_3612_, v___y_3613_, v___y_3614_, v___y_3615_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDeclD___at___00Lean_Elab_ComputedFields_mkComputedFieldOverrides_spec__2___redArg___boxed(lean_object* v_name_3621_, lean_object* v_type_3622_, lean_object* v_k_3623_, lean_object* v___y_3624_, lean_object* v___y_3625_, lean_object* v___y_3626_, lean_object* v___y_3627_, lean_object* v___y_3628_){
_start:
{
lean_object* v_res_3629_; 
{
struct lean_results_1 _res = l_Lean_Meta_withLocalDeclD___at___00Lean_Elab_ComputedFields_mkComputedFieldOverrides_spec__2___redArg(v_name_3621_, v_type_3622_, v_k_3623_, v___y_3624_, v___y_3625_, v___y_3626_, v___y_3627_);
v_res_3629_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3629_, 0, _res.v0);
}
lean_dec(v___y_3627_);
lean_dec_ref(v___y_3626_);
lean_dec(v___y_3625_);
lean_dec_ref(v___y_3624_);
return v_res_3629_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_ComputedFields_mkComputedFieldOverrides___lam__2(lean_object* v_numParams_3630_, lean_object* v_a_3631_, lean_object* v___x_3632_, lean_object* v_compFields_3633_, lean_object* v_name_3634_, lean_object* v_paramsIndices_3635_, lean_object* v_x_3636_, lean_object* v___y_3637_, lean_object* v___y_3638_, lean_object* v___y_3639_, lean_object* v___y_3640_){
_start:
{
lean_object* v___f_3642_; lean_object* v___x_3643_; lean_object* v___x_3644_; lean_object* v___x_3645_; 
lean_inc(v___x_3632_);
lean_inc_ref(v_paramsIndices_3635_);
v___f_3642_ = lean_alloc_closure((void*)(l_Lean_Elab_ComputedFields_mkComputedFieldOverrides___lam__1___boxed), 11, 5);
lean_closure_set(v___f_3642_, 0, v_paramsIndices_3635_);
lean_closure_set(v___f_3642_, 1, v_numParams_3630_);
lean_closure_set(v___f_3642_, 2, v_a_3631_);
lean_closure_set(v___f_3642_, 3, v___x_3632_);
lean_closure_set(v___f_3642_, 4, v_compFields_3633_);
v___x_3643_ = ((lean_object*)(l_Lean_Elab_ComputedFields_overrideComputedFields___closed__1));
v___x_3644_ = l_Lean_mkConst(v_name_3634_, v___x_3632_);
v___x_3645_ = l_Lean_mkAppN(v___x_3644_, v_paramsIndices_3635_);
lean_dec_ref(v_paramsIndices_3635_);
return l_Lean_Meta_withLocalDeclD___at___00Lean_Elab_ComputedFields_mkComputedFieldOverrides_spec__2___redArg(v___x_3643_, v___x_3645_, v___f_3642_, v___y_3637_, v___y_3638_, v___y_3639_, v___y_3640_);
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_ComputedFields_mkComputedFieldOverrides___lam__2___boxed(lean_object* v_numParams_3648_, lean_object* v_a_3649_, lean_object* v___x_3650_, lean_object* v_compFields_3651_, lean_object* v_name_3652_, lean_object* v_paramsIndices_3653_, lean_object* v_x_3654_, lean_object* v___y_3655_, lean_object* v___y_3656_, lean_object* v___y_3657_, lean_object* v___y_3658_, lean_object* v___y_3659_){
_start:
{
lean_object* v_res_3660_; 
{
struct lean_results_1 _res = l_Lean_Elab_ComputedFields_mkComputedFieldOverrides___lam__2(v_numParams_3648_, v_a_3649_, v___x_3650_, v_compFields_3651_, v_name_3652_, v_paramsIndices_3653_, v_x_3654_, v___y_3655_, v___y_3656_, v___y_3657_, v___y_3658_);
v_res_3660_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3660_, 0, _res.v0);
}
lean_dec(v___y_3658_);
lean_dec_ref(v___y_3657_);
lean_dec(v___y_3656_);
lean_dec_ref(v___y_3655_);
lean_dec_ref(v_x_3654_);
return v_res_3660_;
}
}
static lean_object* _init_l_Lean_Elab_ComputedFields_mkComputedFieldOverrides___closed__1(void){
_start:
{
lean_object* v___x_3662_; lean_object* v___x_3663_; 
v___x_3662_ = ((lean_object*)(l_Lean_Elab_ComputedFields_mkComputedFieldOverrides___closed__0));
v___x_3663_ = l_Lean_stringToMessageData(v___x_3662_);
return v___x_3663_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_ComputedFields_mkComputedFieldOverrides(lean_object* v_declName_3664_, lean_object* v_compFields_3665_, lean_object* v_a_3666_, lean_object* v_a_3667_, lean_object* v_a_3668_, lean_object* v_a_3669_){
_start:
{
lean_object* v___y_3671_; uint8_t v___y_3672_; 
{
struct lean_results_1 _res = l_Lean_getConstInfoInduct___at___00Lean_Elab_ComputedFields_getComputedFieldValue_spec__3(v_declName_3664_, v_a_3666_, v_a_3667_, v_a_3668_, v_a_3669_);
v___y_3671_ = _res.v0;
v___y_3672_ = _res.v1;
}
if (v___y_3672_ == 0)
{
lean_object* v_toConstantVal_3673_; lean_object* v_numParams_3674_; lean_object* v_ctors_3675_; lean_object* v___y_3677_; lean_object* v___y_3678_; lean_object* v___y_3679_; lean_object* v___y_3680_; lean_object* v___x_3690_; lean_object* v___x_3691_; uint8_t v___x_3692_; 
v_toConstantVal_3673_ = lean_ctor_get(v___y_3671_, 0);
v_numParams_3674_ = lean_ctor_get(v___y_3671_, 1);
lean_inc(v_numParams_3674_);
v_ctors_3675_ = lean_ctor_get(v___y_3671_, 4);
v___x_3690_ = l_List_lengthTR___redArg(v_ctors_3675_);
v___x_3691_ = lean_unsigned_to_nat(2u);
v___x_3692_ = lean_nat_dec_lt(v___x_3690_, v___x_3691_);
lean_dec(v___x_3690_);
if (v___x_3692_ == 0)
{
v___y_3677_ = v_a_3666_;
v___y_3678_ = v_a_3667_;
v___y_3679_ = v_a_3668_;
v___y_3680_ = v_a_3669_;
goto v___jp_3676_;
}
else
{
lean_object* v___x_3693_; 
lean_dec(v_numParams_3674_);
lean_dec(v___y_3671_);
lean_dec_ref(v_compFields_3665_);
v___x_3693_ = lean_obj_once(&l_Lean_Elab_ComputedFields_mkComputedFieldOverrides___closed__1, &l_Lean_Elab_ComputedFields_mkComputedFieldOverrides___closed__1_once, _init_l_Lean_Elab_ComputedFields_mkComputedFieldOverrides___closed__1);
return l_Lean_throwError___at___00Lean_Elab_ComputedFields_getComputedFieldValue_spec__1___redArg(v___x_3693_, v_a_3666_, v_a_3667_, v_a_3668_, v_a_3669_);
}
v___jp_3676_:
{
lean_object* v_name_3681_; lean_object* v_levelParams_3682_; lean_object* v_type_3683_; lean_object* v___x_3684_; lean_object* v___x_3685_; lean_object* v___f_3686_; uint8_t v___x_3687_; 
v_name_3681_ = lean_ctor_get(v_toConstantVal_3673_, 0);
lean_inc(v_name_3681_);
v_levelParams_3682_ = lean_ctor_get(v_toConstantVal_3673_, 1);
v_type_3683_ = lean_ctor_get(v_toConstantVal_3673_, 2);
lean_inc_ref(v_type_3683_);
v___x_3684_ = lean_box(0);
lean_inc(v_levelParams_3682_);
v___x_3685_ = l_List_mapTR_loop___at___00Lean_Elab_ComputedFields_overrideCasesOn_spec__5(v_levelParams_3682_, v___x_3684_);
v___f_3686_ = lean_alloc_closure((void*)(l_Lean_Elab_ComputedFields_mkComputedFieldOverrides___lam__2___boxed), 12, 5);
lean_closure_set(v___f_3686_, 0, v_numParams_3674_);
lean_closure_set(v___f_3686_, 1, v___y_3671_);
lean_closure_set(v___f_3686_, 2, v___x_3685_);
lean_closure_set(v___f_3686_, 3, v_compFields_3665_);
lean_closure_set(v___f_3686_, 4, v_name_3681_);
v___x_3687_ = 0;
return l_Lean_Meta_forallTelescope___at___00Lean_Elab_ComputedFields_mkComputedFieldOverrides_spec__3___redArg(v_type_3683_, v___f_3686_, v___x_3687_, v___y_3677_, v___y_3678_, v___y_3679_, v___y_3680_);
}
}
else
{
uint8_t v_tag_3696_; 
lean_dec_ref(v_compFields_3665_);
v_tag_3696_ = 1;
struct lean_results_1 _res = {v___y_3671_, v_tag_3696_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_ComputedFields_mkComputedFieldOverrides___boxed(lean_object* v_declName_3697_, lean_object* v_compFields_3698_, lean_object* v_a_3699_, lean_object* v_a_3700_, lean_object* v_a_3701_, lean_object* v_a_3702_, lean_object* v_a_3703_){
_start:
{
lean_object* v_res_3704_; 
{
struct lean_results_1 _res = l_Lean_Elab_ComputedFields_mkComputedFieldOverrides(v_declName_3697_, v_compFields_3698_, v_a_3699_, v_a_3700_, v_a_3701_, v_a_3702_);
v_res_3704_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3704_, 0, _res.v0);
}
lean_dec(v_a_3702_);
lean_dec_ref(v_a_3701_);
lean_dec(v_a_3700_);
lean_dec_ref(v_a_3699_);
return v_res_3704_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00Lean_Elab_ComputedFields_mkComputedFieldOverrides_spec__2_spec__4(lean_object* v_00_u03b1_3705_, lean_object* v_name_3706_, uint8_t v_bi_3707_, lean_object* v_type_3708_, lean_object* v_k_3709_, uint8_t v_kind_3710_, lean_object* v___y_3711_, lean_object* v___y_3712_, lean_object* v___y_3713_, lean_object* v___y_3714_){
_start:
{
return l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00Lean_Elab_ComputedFields_mkComputedFieldOverrides_spec__2_spec__4___redArg(v_name_3706_, v_bi_3707_, v_type_3708_, v_k_3709_, v_kind_3710_, v___y_3711_, v___y_3712_, v___y_3713_, v___y_3714_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00Lean_Elab_ComputedFields_mkComputedFieldOverrides_spec__2_spec__4___boxed(lean_object* v_00_u03b1_3718_, lean_object* v_name_3719_, lean_object* v_bi_3720_, lean_object* v_type_3721_, lean_object* v_k_3722_, lean_object* v_kind_3723_, lean_object* v___y_3724_, lean_object* v___y_3725_, lean_object* v___y_3726_, lean_object* v___y_3727_, lean_object* v___y_3728_){
_start:
{
uint8_t v_bi_boxed_3729_; uint8_t v_kind_boxed_3730_; lean_object* v_res_3731_; 
v_bi_boxed_3729_ = lean_unbox(v_bi_3720_);
v_kind_boxed_3730_ = lean_unbox(v_kind_3723_);
{
struct lean_results_1 _res = l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00Lean_Elab_ComputedFields_mkComputedFieldOverrides_spec__2_spec__4(v_00_u03b1_3718_, v_name_3719_, v_bi_boxed_3729_, v_type_3721_, v_k_3722_, v_kind_boxed_3730_, v___y_3724_, v___y_3725_, v___y_3726_, v___y_3727_);
v_res_3731_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3731_, 0, _res.v0);
}
lean_dec(v___y_3727_);
lean_dec_ref(v___y_3726_);
lean_dec(v___y_3725_);
lean_dec_ref(v___y_3724_);
return v_res_3731_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDeclD___at___00Lean_Elab_ComputedFields_mkComputedFieldOverrides_spec__2(lean_object* v_00_u03b1_3732_, lean_object* v_name_3733_, lean_object* v_type_3734_, lean_object* v_k_3735_, lean_object* v___y_3736_, lean_object* v___y_3737_, lean_object* v___y_3738_, lean_object* v___y_3739_){
_start:
{
return l_Lean_Meta_withLocalDeclD___at___00Lean_Elab_ComputedFields_mkComputedFieldOverrides_spec__2___redArg(v_name_3733_, v_type_3734_, v_k_3735_, v___y_3736_, v___y_3737_, v___y_3738_, v___y_3739_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDeclD___at___00Lean_Elab_ComputedFields_mkComputedFieldOverrides_spec__2___boxed(lean_object* v_00_u03b1_3743_, lean_object* v_name_3744_, lean_object* v_type_3745_, lean_object* v_k_3746_, lean_object* v___y_3747_, lean_object* v___y_3748_, lean_object* v___y_3749_, lean_object* v___y_3750_, lean_object* v___y_3751_){
_start:
{
lean_object* v_res_3752_; 
{
struct lean_results_1 _res = l_Lean_Meta_withLocalDeclD___at___00Lean_Elab_ComputedFields_mkComputedFieldOverrides_spec__2(v_00_u03b1_3743_, v_name_3744_, v_type_3745_, v_k_3746_, v___y_3747_, v___y_3748_, v___y_3749_, v___y_3750_);
v_res_3752_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3752_, 0, _res.v0);
}
lean_dec(v___y_3750_);
lean_dec_ref(v___y_3749_);
lean_dec(v___y_3748_);
lean_dec_ref(v___y_3747_);
return v_res_3752_;
}
}
LEAN_EXPORT lean_object* l_Lean_TagAttribute_setTag___at___00Lean_Elab_ComputedFields_setComputedFields_spec__2___lam__0(lean_object* v_addEntryFn_3753_, lean_object* v_decl_3754_, lean_object* v_s_3755_){
_start:
{
lean_object* v_importedEntries_3756_; lean_object* v_state_3757_; lean_object* v___x_3759_; uint8_t v_isShared_3760_; uint8_t v_isSharedCheck_3765_; 
v_importedEntries_3756_ = lean_ctor_get(v_s_3755_, 0);
v_state_3757_ = lean_ctor_get(v_s_3755_, 1);
v_isSharedCheck_3765_ = !lean_is_exclusive(v_s_3755_);
if (v_isSharedCheck_3765_ == 0)
{
v___x_3759_ = v_s_3755_;
v_isShared_3760_ = v_isSharedCheck_3765_;
goto v_resetjp_3758_;
}
else
{
lean_inc(v_state_3757_);
lean_inc(v_importedEntries_3756_);
lean_dec(v_s_3755_);
v___x_3759_ = lean_box(0);
v_isShared_3760_ = v_isSharedCheck_3765_;
goto v_resetjp_3758_;
}
v_resetjp_3758_:
{
lean_object* v_state_3761_; lean_object* v___x_3763_; 
v_state_3761_ = lean_apply_2(v_addEntryFn_3753_, v_state_3757_, v_decl_3754_);
if (v_isShared_3760_ == 0)
{
lean_ctor_set(v___x_3759_, 1, v_state_3761_);
v___x_3763_ = v___x_3759_;
goto v_reusejp_3762_;
}
else
{
lean_object* v_reuseFailAlloc_3764_; 
v_reuseFailAlloc_3764_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3764_, 0, v_importedEntries_3756_);
lean_ctor_set(v_reuseFailAlloc_3764_, 1, v_state_3761_);
v___x_3763_ = v_reuseFailAlloc_3764_;
goto v_reusejp_3762_;
}
v_reusejp_3762_:
{
return v___x_3763_;
}
}
}
}
static lean_object* _init_l_Lean_throwAttrDeclInImportedModule___at___00Lean_TagAttribute_setTag___at___00Lean_Elab_ComputedFields_setComputedFields_spec__2_spec__3___redArg___closed__1(void){
_start:
{
lean_object* v___x_3767_; lean_object* v___x_3768_; 
v___x_3767_ = ((lean_object*)(l_Lean_throwAttrDeclInImportedModule___at___00Lean_TagAttribute_setTag___at___00Lean_Elab_ComputedFields_setComputedFields_spec__2_spec__3___redArg___closed__0));
v___x_3768_ = l_Lean_stringToMessageData(v___x_3767_);
return v___x_3768_;
}
}
static lean_object* _init_l_Lean_throwAttrDeclInImportedModule___at___00Lean_TagAttribute_setTag___at___00Lean_Elab_ComputedFields_setComputedFields_spec__2_spec__3___redArg___closed__3(void){
_start:
{
lean_object* v___x_3770_; lean_object* v___x_3771_; 
v___x_3770_ = ((lean_object*)(l_Lean_throwAttrDeclInImportedModule___at___00Lean_TagAttribute_setTag___at___00Lean_Elab_ComputedFields_setComputedFields_spec__2_spec__3___redArg___closed__2));
v___x_3771_ = l_Lean_stringToMessageData(v___x_3770_);
return v___x_3771_;
}
}
static lean_object* _init_l_Lean_throwAttrDeclInImportedModule___at___00Lean_TagAttribute_setTag___at___00Lean_Elab_ComputedFields_setComputedFields_spec__2_spec__3___redArg___closed__5(void){
_start:
{
lean_object* v___x_3773_; lean_object* v___x_3774_; 
v___x_3773_ = ((lean_object*)(l_Lean_throwAttrDeclInImportedModule___at___00Lean_TagAttribute_setTag___at___00Lean_Elab_ComputedFields_setComputedFields_spec__2_spec__3___redArg___closed__4));
v___x_3774_ = l_Lean_stringToMessageData(v___x_3773_);
return v___x_3774_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwAttrDeclInImportedModule___at___00Lean_TagAttribute_setTag___at___00Lean_Elab_ComputedFields_setComputedFields_spec__2_spec__3___redArg(lean_object* v_attrName_3775_, lean_object* v_declName_3776_, lean_object* v___y_3777_, lean_object* v___y_3778_, lean_object* v___y_3779_, lean_object* v___y_3780_){
_start:
{
lean_object* v___x_3782_; lean_object* v___x_3783_; lean_object* v___x_3784_; lean_object* v___x_3785_; lean_object* v___x_3786_; uint8_t v___x_3787_; lean_object* v___x_3788_; lean_object* v___x_3789_; lean_object* v___x_3790_; lean_object* v___x_3791_; 
v___x_3782_ = lean_obj_once(&l_Lean_throwAttrDeclInImportedModule___at___00Lean_TagAttribute_setTag___at___00Lean_Elab_ComputedFields_setComputedFields_spec__2_spec__3___redArg___closed__1, &l_Lean_throwAttrDeclInImportedModule___at___00Lean_TagAttribute_setTag___at___00Lean_Elab_ComputedFields_setComputedFields_spec__2_spec__3___redArg___closed__1_once, _init_l_Lean_throwAttrDeclInImportedModule___at___00Lean_TagAttribute_setTag___at___00Lean_Elab_ComputedFields_setComputedFields_spec__2_spec__3___redArg___closed__1);
v___x_3783_ = l_Lean_MessageData_ofName(v_attrName_3775_);
v___x_3784_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3784_, 0, v___x_3782_);
lean_ctor_set(v___x_3784_, 1, v___x_3783_);
v___x_3785_ = lean_obj_once(&l_Lean_throwAttrDeclInImportedModule___at___00Lean_TagAttribute_setTag___at___00Lean_Elab_ComputedFields_setComputedFields_spec__2_spec__3___redArg___closed__3, &l_Lean_throwAttrDeclInImportedModule___at___00Lean_TagAttribute_setTag___at___00Lean_Elab_ComputedFields_setComputedFields_spec__2_spec__3___redArg___closed__3_once, _init_l_Lean_throwAttrDeclInImportedModule___at___00Lean_TagAttribute_setTag___at___00Lean_Elab_ComputedFields_setComputedFields_spec__2_spec__3___redArg___closed__3);
v___x_3786_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3786_, 0, v___x_3784_);
lean_ctor_set(v___x_3786_, 1, v___x_3785_);
v___x_3787_ = 0;
v___x_3788_ = l_Lean_MessageData_ofConstName(v_declName_3776_, v___x_3787_);
v___x_3789_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3789_, 0, v___x_3786_);
lean_ctor_set(v___x_3789_, 1, v___x_3788_);
v___x_3790_ = lean_obj_once(&l_Lean_throwAttrDeclInImportedModule___at___00Lean_TagAttribute_setTag___at___00Lean_Elab_ComputedFields_setComputedFields_spec__2_spec__3___redArg___closed__5, &l_Lean_throwAttrDeclInImportedModule___at___00Lean_TagAttribute_setTag___at___00Lean_Elab_ComputedFields_setComputedFields_spec__2_spec__3___redArg___closed__5_once, _init_l_Lean_throwAttrDeclInImportedModule___at___00Lean_TagAttribute_setTag___at___00Lean_Elab_ComputedFields_setComputedFields_spec__2_spec__3___redArg___closed__5);
v___x_3791_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3791_, 0, v___x_3789_);
lean_ctor_set(v___x_3791_, 1, v___x_3790_);
return l_Lean_throwError___at___00Lean_Elab_ComputedFields_getComputedFieldValue_spec__1___redArg(v___x_3791_, v___y_3777_, v___y_3778_, v___y_3779_, v___y_3780_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwAttrDeclInImportedModule___at___00Lean_TagAttribute_setTag___at___00Lean_Elab_ComputedFields_setComputedFields_spec__2_spec__3___redArg___boxed(lean_object* v_attrName_3794_, lean_object* v_declName_3795_, lean_object* v___y_3796_, lean_object* v___y_3797_, lean_object* v___y_3798_, lean_object* v___y_3799_, lean_object* v___y_3800_){
_start:
{
lean_object* v_res_3801_; 
{
struct lean_results_1 _res = l_Lean_throwAttrDeclInImportedModule___at___00Lean_TagAttribute_setTag___at___00Lean_Elab_ComputedFields_setComputedFields_spec__2_spec__3___redArg(v_attrName_3794_, v_declName_3795_, v___y_3796_, v___y_3797_, v___y_3798_, v___y_3799_);
v_res_3801_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3801_, 0, _res.v0);
}
lean_dec(v___y_3799_);
lean_dec_ref(v___y_3798_);
lean_dec(v___y_3797_);
lean_dec_ref(v___y_3796_);
return v_res_3801_;
}
}
static lean_object* _init_l_Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00Lean_Elab_ComputedFields_setComputedFields_spec__2_spec__2___redArg___closed__1(void){
_start:
{
lean_object* v___x_3803_; lean_object* v___x_3804_; 
v___x_3803_ = ((lean_object*)(l_Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00Lean_Elab_ComputedFields_setComputedFields_spec__2_spec__2___redArg___closed__0));
v___x_3804_ = l_Lean_stringToMessageData(v___x_3803_);
return v___x_3804_;
}
}
static lean_object* _init_l_Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00Lean_Elab_ComputedFields_setComputedFields_spec__2_spec__2___redArg___closed__3(void){
_start:
{
lean_object* v___x_3806_; lean_object* v___x_3807_; 
v___x_3806_ = ((lean_object*)(l_Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00Lean_Elab_ComputedFields_setComputedFields_spec__2_spec__2___redArg___closed__2));
v___x_3807_ = l_Lean_stringToMessageData(v___x_3806_);
return v___x_3807_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00Lean_Elab_ComputedFields_setComputedFields_spec__2_spec__2___redArg(lean_object* v_attrName_3808_, lean_object* v_declName_3809_, lean_object* v_asyncPrefix_x3f_3810_, lean_object* v___y_3811_, lean_object* v___y_3812_, lean_object* v___y_3813_, lean_object* v___y_3814_){
_start:
{
lean_object* v___y_3817_; 
if (!lean_is_scalar(v_asyncPrefix_x3f_3810_))
{
lean_object* v_val_3832_; lean_object* v___x_3833_; lean_object* v___x_3834_; lean_object* v___x_3835_; lean_object* v___x_3836_; lean_object* v___x_3837_; 
v_val_3832_ = lean_ctor_get(v_asyncPrefix_x3f_3810_, 0);
lean_inc(v_val_3832_);
lean_dec_ref_known(v_asyncPrefix_x3f_3810_, 1);
v___x_3833_ = lean_obj_once(&l_Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00Lean_Elab_ComputedFields_setComputedFields_spec__2_spec__2___redArg___closed__3, &l_Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00Lean_Elab_ComputedFields_setComputedFields_spec__2_spec__2___redArg___closed__3_once, _init_l_Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00Lean_Elab_ComputedFields_setComputedFields_spec__2_spec__2___redArg___closed__3);
v___x_3834_ = l_Lean_MessageData_ofName(v_val_3832_);
v___x_3835_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3835_, 0, v___x_3833_);
lean_ctor_set(v___x_3835_, 1, v___x_3834_);
v___x_3836_ = lean_obj_once(&l_Lean_getConstInfoCtor___at___00Lean_Elab_ComputedFields_isScalarField_spec__0___closed__1, &l_Lean_getConstInfoCtor___at___00Lean_Elab_ComputedFields_isScalarField_spec__0___closed__1_once, _init_l_Lean_getConstInfoCtor___at___00Lean_Elab_ComputedFields_isScalarField_spec__0___closed__1);
v___x_3837_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3837_, 0, v___x_3835_);
lean_ctor_set(v___x_3837_, 1, v___x_3836_);
v___y_3817_ = v___x_3837_;
goto v___jp_3816_;
}
else
{
lean_object* v___x_3831_; 
v___x_3831_ = l_Lean_MessageData_nil;
v___y_3817_ = v___x_3831_;
goto v___jp_3816_;
}
v___jp_3816_:
{
lean_object* v___x_3818_; lean_object* v___x_3819_; lean_object* v___x_3820_; lean_object* v___x_3821_; lean_object* v___x_3822_; uint8_t v___x_3823_; lean_object* v___x_3824_; lean_object* v___x_3825_; lean_object* v___x_3826_; lean_object* v___x_3827_; lean_object* v___x_3828_; 
v___x_3818_ = lean_obj_once(&l_Lean_throwAttrDeclInImportedModule___at___00Lean_TagAttribute_setTag___at___00Lean_Elab_ComputedFields_setComputedFields_spec__2_spec__3___redArg___closed__1, &l_Lean_throwAttrDeclInImportedModule___at___00Lean_TagAttribute_setTag___at___00Lean_Elab_ComputedFields_setComputedFields_spec__2_spec__3___redArg___closed__1_once, _init_l_Lean_throwAttrDeclInImportedModule___at___00Lean_TagAttribute_setTag___at___00Lean_Elab_ComputedFields_setComputedFields_spec__2_spec__3___redArg___closed__1);
v___x_3819_ = l_Lean_MessageData_ofName(v_attrName_3808_);
v___x_3820_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3820_, 0, v___x_3818_);
lean_ctor_set(v___x_3820_, 1, v___x_3819_);
v___x_3821_ = lean_obj_once(&l_Lean_throwAttrDeclInImportedModule___at___00Lean_TagAttribute_setTag___at___00Lean_Elab_ComputedFields_setComputedFields_spec__2_spec__3___redArg___closed__3, &l_Lean_throwAttrDeclInImportedModule___at___00Lean_TagAttribute_setTag___at___00Lean_Elab_ComputedFields_setComputedFields_spec__2_spec__3___redArg___closed__3_once, _init_l_Lean_throwAttrDeclInImportedModule___at___00Lean_TagAttribute_setTag___at___00Lean_Elab_ComputedFields_setComputedFields_spec__2_spec__3___redArg___closed__3);
v___x_3822_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3822_, 0, v___x_3820_);
lean_ctor_set(v___x_3822_, 1, v___x_3821_);
v___x_3823_ = 0;
v___x_3824_ = l_Lean_MessageData_ofConstName(v_declName_3809_, v___x_3823_);
v___x_3825_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3825_, 0, v___x_3822_);
lean_ctor_set(v___x_3825_, 1, v___x_3824_);
v___x_3826_ = lean_obj_once(&l_Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00Lean_Elab_ComputedFields_setComputedFields_spec__2_spec__2___redArg___closed__1, &l_Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00Lean_Elab_ComputedFields_setComputedFields_spec__2_spec__2___redArg___closed__1_once, _init_l_Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00Lean_Elab_ComputedFields_setComputedFields_spec__2_spec__2___redArg___closed__1);
v___x_3827_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3827_, 0, v___x_3825_);
lean_ctor_set(v___x_3827_, 1, v___x_3826_);
v___x_3828_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3828_, 0, v___x_3827_);
lean_ctor_set(v___x_3828_, 1, v___y_3817_);
return l_Lean_throwError___at___00Lean_Elab_ComputedFields_getComputedFieldValue_spec__1___redArg(v___x_3828_, v___y_3811_, v___y_3812_, v___y_3813_, v___y_3814_);
}
}
}
LEAN_EXPORT lean_object* l_Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00Lean_Elab_ComputedFields_setComputedFields_spec__2_spec__2___redArg___boxed(lean_object* v_attrName_3838_, lean_object* v_declName_3839_, lean_object* v_asyncPrefix_x3f_3840_, lean_object* v___y_3841_, lean_object* v___y_3842_, lean_object* v___y_3843_, lean_object* v___y_3844_, lean_object* v___y_3845_){
_start:
{
lean_object* v_res_3846_; 
{
struct lean_results_1 _res = l_Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00Lean_Elab_ComputedFields_setComputedFields_spec__2_spec__2___redArg(v_attrName_3838_, v_declName_3839_, v_asyncPrefix_x3f_3840_, v___y_3841_, v___y_3842_, v___y_3843_, v___y_3844_);
v_res_3846_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3846_, 0, _res.v0);
}
lean_dec(v___y_3844_);
lean_dec_ref(v___y_3843_);
lean_dec(v___y_3842_);
lean_dec_ref(v___y_3841_);
return v_res_3846_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_TagAttribute_setTag___at___00Lean_Elab_ComputedFields_setComputedFields_spec__2(lean_object* v_attr_3847_, lean_object* v_decl_3848_, lean_object* v___y_3849_, lean_object* v___y_3850_, lean_object* v___y_3851_, lean_object* v___y_3852_){
_start:
{
lean_object* v___y_3855_; lean_object* v___y_3856_; lean_object* v___y_3857_; lean_object* v___y_3858_; lean_object* v___y_3859_; lean_object* v___y_3860_; lean_object* v___y_3861_; lean_object* v___y_3862_; lean_object* v___y_3863_; lean_object* v___y_3864_; lean_object* v___y_3865_; lean_object* v___y_3887_; lean_object* v___y_3888_; lean_object* v___x_3909_; lean_object* v_env_3910_; lean_object* v___y_3912_; lean_object* v___y_3913_; lean_object* v___y_3914_; lean_object* v___y_3915_; lean_object* v___x_3926_; 
v___x_3909_ = lean_st_ref_get(v___y_3852_);
v_env_3910_ = lean_ctor_get(v___x_3909_, 0);
lean_inc_ref(v_env_3910_);
lean_dec(v___x_3909_);
v___x_3926_ = l_Lean_Environment_getModuleIdxFor_x3f(v_env_3910_, v_decl_3848_);
if (!lean_is_scalar(v___x_3926_))
{
lean_object* v_attr_3927_; lean_object* v_toAttributeImplCore_3928_; lean_object* v_name_3929_; 
lean_dec_ref_known(v___x_3926_, 1);
lean_dec_ref(v_env_3910_);
v_attr_3927_ = lean_ctor_get(v_attr_3847_, 0);
lean_inc_ref(v_attr_3927_);
lean_dec_ref(v_attr_3847_);
v_toAttributeImplCore_3928_ = lean_ctor_get(v_attr_3927_, 0);
lean_inc_ref(v_toAttributeImplCore_3928_);
lean_dec_ref(v_attr_3927_);
v_name_3929_ = lean_ctor_get(v_toAttributeImplCore_3928_, 1);
lean_inc(v_name_3929_);
lean_dec_ref(v_toAttributeImplCore_3928_);
return l_Lean_throwAttrDeclInImportedModule___at___00Lean_TagAttribute_setTag___at___00Lean_Elab_ComputedFields_setComputedFields_spec__2_spec__3___redArg(v_name_3929_, v_decl_3848_, v___y_3849_, v___y_3850_, v___y_3851_, v___y_3852_);
}
else
{
v___y_3912_ = v___y_3849_;
v___y_3913_ = v___y_3850_;
v___y_3914_ = v___y_3851_;
v___y_3915_ = v___y_3852_;
goto v___jp_3911_;
}
v___jp_3854_:
{
lean_object* v___x_3866_; lean_object* v___x_3867_; lean_object* v___x_3868_; lean_object* v___x_3869_; lean_object* v_mctx_3870_; lean_object* v_zetaDeltaFVarIds_3871_; lean_object* v_postponed_3872_; lean_object* v_diag_3873_; lean_object* v___x_3875_; uint8_t v_isShared_3876_; uint8_t v_isSharedCheck_3884_; 
v___x_3866_ = lean_obj_once(&l_Lean_setEnv___at___00Lean_setImplementedBy___at___00Lean_Elab_ComputedFields_overrideCasesOn_spec__6_spec__8___redArg___closed__1, &l_Lean_setEnv___at___00Lean_setImplementedBy___at___00Lean_Elab_ComputedFields_overrideCasesOn_spec__6_spec__8___redArg___closed__1_once, _init_l_Lean_setEnv___at___00Lean_setImplementedBy___at___00Lean_Elab_ComputedFields_overrideCasesOn_spec__6_spec__8___redArg___closed__1);
v___x_3867_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v___x_3867_, 0, v___y_3865_);
lean_ctor_set(v___x_3867_, 1, v___y_3860_);
lean_ctor_set(v___x_3867_, 2, v___y_3864_);
lean_ctor_set(v___x_3867_, 3, v___y_3856_);
lean_ctor_set(v___x_3867_, 4, v___y_3855_);
lean_ctor_set(v___x_3867_, 5, v___x_3866_);
lean_ctor_set(v___x_3867_, 6, v___y_3858_);
lean_ctor_set(v___x_3867_, 7, v___y_3859_);
lean_ctor_set(v___x_3867_, 8, v___y_3861_);
lean_ctor_set(v___x_3867_, 9, v___y_3863_);
v___x_3868_ = lean_st_ref_put(v___y_3857_, v___x_3867_);
v___x_3869_ = lean_st_ref_take(v___y_3862_);
v_mctx_3870_ = lean_ctor_get(v___x_3869_, 0);
v_zetaDeltaFVarIds_3871_ = lean_ctor_get(v___x_3869_, 2);
v_postponed_3872_ = lean_ctor_get(v___x_3869_, 3);
v_diag_3873_ = lean_ctor_get(v___x_3869_, 4);
v_isSharedCheck_3884_ = !lean_is_exclusive(v___x_3869_);
if (v_isSharedCheck_3884_ == 0)
{
lean_object* v_unused_3885_; 
v_unused_3885_ = lean_ctor_get(v___x_3869_, 1);
lean_dec(v_unused_3885_);
v___x_3875_ = v___x_3869_;
v_isShared_3876_ = v_isSharedCheck_3884_;
goto v_resetjp_3874_;
}
else
{
lean_inc(v_diag_3873_);
lean_inc(v_postponed_3872_);
lean_inc(v_zetaDeltaFVarIds_3871_);
lean_inc(v_mctx_3870_);
lean_dec(v___x_3869_);
v___x_3875_ = lean_box(0);
v_isShared_3876_ = v_isSharedCheck_3884_;
goto v_resetjp_3874_;
}
v_resetjp_3874_:
{
lean_object* v___x_3877_; lean_object* v___x_3878_; lean_object* v___x_3880_; 
v___x_3877_ = lean_box(0);
v___x_3878_ = lean_obj_once(&l_Lean_setEnv___at___00Lean_setImplementedBy___at___00Lean_Elab_ComputedFields_overrideCasesOn_spec__6_spec__8___redArg___closed__7, &l_Lean_setEnv___at___00Lean_setImplementedBy___at___00Lean_Elab_ComputedFields_overrideCasesOn_spec__6_spec__8___redArg___closed__7_once, _init_l_Lean_setEnv___at___00Lean_setImplementedBy___at___00Lean_Elab_ComputedFields_overrideCasesOn_spec__6_spec__8___redArg___closed__7);
if (v_isShared_3876_ == 0)
{
lean_ctor_set(v___x_3875_, 1, v___x_3878_);
v___x_3880_ = v___x_3875_;
goto v_reusejp_3879_;
}
else
{
lean_object* v_reuseFailAlloc_3883_; 
v_reuseFailAlloc_3883_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3883_, 0, v_mctx_3870_);
lean_ctor_set(v_reuseFailAlloc_3883_, 1, v___x_3878_);
lean_ctor_set(v_reuseFailAlloc_3883_, 2, v_zetaDeltaFVarIds_3871_);
lean_ctor_set(v_reuseFailAlloc_3883_, 3, v_postponed_3872_);
lean_ctor_set(v_reuseFailAlloc_3883_, 4, v_diag_3873_);
v___x_3880_ = v_reuseFailAlloc_3883_;
goto v_reusejp_3879_;
}
v_reusejp_3879_:
{
lean_object* v___x_3881_; uint8_t v_tag_3882_; 
v___x_3881_ = lean_st_ref_put(v___y_3862_, v___x_3880_);
v_tag_3882_ = 0;
struct lean_results_1 _res = {v___x_3877_, v_tag_3882_};
return _res;
}
}
}
v___jp_3886_:
{
lean_object* v___x_3889_; lean_object* v_ext_3890_; lean_object* v_toEnvExtension_3891_; lean_object* v_env_3892_; lean_object* v_nextMacroScope_3893_; lean_object* v_ngen_3894_; lean_object* v_auxDeclNGen_3895_; lean_object* v_traceState_3896_; lean_object* v_recordedDeps_3897_; lean_object* v_messages_3898_; lean_object* v_infoState_3899_; lean_object* v_snapshotTasks_3900_; lean_object* v_addEntryFn_3901_; lean_object* v_asyncMode_3902_; uint8_t v_logWrites_3903_; lean_object* v___f_3904_; uint8_t v___x_3905_; 
v___x_3889_ = lean_st_ref_take(v___y_3888_);
v_ext_3890_ = lean_ctor_get(v_attr_3847_, 1);
lean_inc_ref(v_ext_3890_);
lean_dec_ref(v_attr_3847_);
v_toEnvExtension_3891_ = lean_ctor_get(v_ext_3890_, 0);
lean_inc_ref(v_toEnvExtension_3891_);
v_env_3892_ = lean_ctor_get(v___x_3889_, 0);
lean_inc_ref(v_env_3892_);
v_nextMacroScope_3893_ = lean_ctor_get(v___x_3889_, 1);
lean_inc(v_nextMacroScope_3893_);
v_ngen_3894_ = lean_ctor_get(v___x_3889_, 2);
lean_inc_ref(v_ngen_3894_);
v_auxDeclNGen_3895_ = lean_ctor_get(v___x_3889_, 3);
lean_inc_ref(v_auxDeclNGen_3895_);
v_traceState_3896_ = lean_ctor_get(v___x_3889_, 4);
lean_inc_ref(v_traceState_3896_);
v_recordedDeps_3897_ = lean_ctor_get(v___x_3889_, 6);
lean_inc_ref(v_recordedDeps_3897_);
v_messages_3898_ = lean_ctor_get(v___x_3889_, 7);
lean_inc_ref(v_messages_3898_);
v_infoState_3899_ = lean_ctor_get(v___x_3889_, 8);
lean_inc_ref(v_infoState_3899_);
v_snapshotTasks_3900_ = lean_ctor_get(v___x_3889_, 9);
lean_inc_ref(v_snapshotTasks_3900_);
lean_dec(v___x_3889_);
v_addEntryFn_3901_ = lean_ctor_get(v_ext_3890_, 3);
lean_inc(v_addEntryFn_3901_);
lean_dec_ref(v_ext_3890_);
v_asyncMode_3902_ = lean_ctor_get(v_toEnvExtension_3891_, 2);
lean_inc(v_asyncMode_3902_);
v_logWrites_3903_ = lean_ctor_get_uint8(v_toEnvExtension_3891_, sizeof(void*)*6);
lean_inc(v_decl_3848_);
v___f_3904_ = lean_alloc_closure((void*)(l_Lean_TagAttribute_setTag___at___00Lean_Elab_ComputedFields_setComputedFields_spec__2___lam__0), 3, 2);
lean_closure_set(v___f_3904_, 0, v_addEntryFn_3901_);
lean_closure_set(v___f_3904_, 1, v_decl_3848_);
v___x_3905_ = 1;
if (v_logWrites_3903_ == 0)
{
lean_object* v___x_3906_; 
v___x_3906_ = l___private_Lean_Environment_0__Lean_EnvExtension_modifyStateCore(lean_box(0), v_toEnvExtension_3891_, v_env_3892_, v___f_3904_, v_asyncMode_3902_, v_decl_3848_, v___x_3905_);
lean_dec(v_asyncMode_3902_);
v___y_3855_ = v_traceState_3896_;
v___y_3856_ = v_auxDeclNGen_3895_;
v___y_3857_ = v___y_3888_;
v___y_3858_ = v_recordedDeps_3897_;
v___y_3859_ = v_messages_3898_;
v___y_3860_ = v_nextMacroScope_3893_;
v___y_3861_ = v_infoState_3899_;
v___y_3862_ = v___y_3887_;
v___y_3863_ = v_snapshotTasks_3900_;
v___y_3864_ = v_ngen_3894_;
v___y_3865_ = v___x_3906_;
goto v___jp_3854_;
}
else
{
lean_object* v___x_3907_; lean_object* v___x_3908_; 
lean_inc_ref(v_toEnvExtension_3891_);
v___x_3907_ = l___private_Lean_Environment_0__Lean_EnvExtension_panicUnloggedWrite(lean_box(0), v_toEnvExtension_3891_, v_env_3892_);
lean_dec_ref(v_env_3892_);
v___x_3908_ = l___private_Lean_Environment_0__Lean_EnvExtension_modifyStateCore(lean_box(0), v_toEnvExtension_3891_, v___x_3907_, v___f_3904_, v_asyncMode_3902_, v_decl_3848_, v___x_3905_);
lean_dec(v_asyncMode_3902_);
v___y_3855_ = v_traceState_3896_;
v___y_3856_ = v_auxDeclNGen_3895_;
v___y_3857_ = v___y_3888_;
v___y_3858_ = v_recordedDeps_3897_;
v___y_3859_ = v_messages_3898_;
v___y_3860_ = v_nextMacroScope_3893_;
v___y_3861_ = v_infoState_3899_;
v___y_3862_ = v___y_3887_;
v___y_3863_ = v_snapshotTasks_3900_;
v___y_3864_ = v_ngen_3894_;
v___y_3865_ = v___x_3908_;
goto v___jp_3854_;
}
}
v___jp_3911_:
{
lean_object* v_ext_3916_; lean_object* v_toEnvExtension_3917_; lean_object* v_attr_3918_; lean_object* v_asyncMode_3919_; uint8_t v___x_3920_; 
v_ext_3916_ = lean_ctor_get(v_attr_3847_, 1);
v_toEnvExtension_3917_ = lean_ctor_get(v_ext_3916_, 0);
v_attr_3918_ = lean_ctor_get(v_attr_3847_, 0);
v_asyncMode_3919_ = lean_ctor_get(v_toEnvExtension_3917_, 2);
lean_inc(v_decl_3848_);
lean_inc_ref(v_env_3910_);
v___x_3920_ = l_Lean_EnvExtension_asyncMayModify___redArg(v_env_3910_, v_decl_3848_, v_asyncMode_3919_);
if (v___x_3920_ == 0)
{
lean_object* v_toAttributeImplCore_3921_; lean_object* v_name_3922_; lean_object* v___x_3923_; 
lean_inc_ref(v_attr_3918_);
lean_dec_ref(v_attr_3847_);
v_toAttributeImplCore_3921_ = lean_ctor_get(v_attr_3918_, 0);
lean_inc_ref(v_toAttributeImplCore_3921_);
lean_dec_ref(v_attr_3918_);
v_name_3922_ = lean_ctor_get(v_toAttributeImplCore_3921_, 1);
lean_inc(v_name_3922_);
lean_dec_ref(v_toAttributeImplCore_3921_);
v___x_3923_ = l_Lean_Environment_asyncPrefix_x3f(v_env_3910_);
return l_Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00Lean_Elab_ComputedFields_setComputedFields_spec__2_spec__2___redArg(v_name_3922_, v_decl_3848_, v___x_3923_, v___y_3912_, v___y_3913_, v___y_3914_, v___y_3915_);
}
else
{
lean_dec_ref(v_env_3910_);
v___y_3887_ = v___y_3913_;
v___y_3888_ = v___y_3915_;
goto v___jp_3886_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_TagAttribute_setTag___at___00Lean_Elab_ComputedFields_setComputedFields_spec__2___boxed(lean_object* v_attr_3932_, lean_object* v_decl_3933_, lean_object* v___y_3934_, lean_object* v___y_3935_, lean_object* v___y_3936_, lean_object* v___y_3937_, lean_object* v___y_3938_){
_start:
{
lean_object* v_res_3939_; 
{
struct lean_results_1 _res = l_Lean_TagAttribute_setTag___at___00Lean_Elab_ComputedFields_setComputedFields_spec__2(v_attr_3932_, v_decl_3933_, v___y_3934_, v___y_3935_, v___y_3936_, v___y_3937_);
v_res_3939_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3939_, 0, _res.v0);
}
lean_dec(v___y_3937_);
lean_dec_ref(v___y_3936_);
lean_dec(v___y_3935_);
lean_dec_ref(v___y_3934_);
return v_res_3939_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_ComputedFields_setComputedFields_spec__8(lean_object* v_as_3940_, size_t v_sz_3941_, size_t v_i_3942_, lean_object* v_b_3943_, lean_object* v___y_3944_, lean_object* v___y_3945_, lean_object* v___y_3946_, lean_object* v___y_3947_){
_start:
{
uint8_t v___x_3949_; 
v___x_3949_ = lean_usize_dec_lt(v_i_3942_, v_sz_3941_);
if (v___x_3949_ == 0)
{
uint8_t v_tag_3950_; 
v_tag_3950_ = 0;
struct lean_results_1 _res = {v_b_3943_, v_tag_3950_};
return _res;
}
else
{
lean_object* v___x_3951_; lean_object* v_a_3952_; lean_object* v___x_3953_; lean_object* v___y_3954_; uint8_t v___y_3955_; 
v___x_3951_ = lean_box(0);
v_a_3952_ = lean_array_uget_borrowed(v_as_3940_, v_i_3942_);
v___x_3953_ = l_Lean_Compiler_nospecializeAttr;
lean_inc(v_a_3952_);
{
struct lean_results_1 _res = l_Lean_TagAttribute_setTag___at___00Lean_Elab_ComputedFields_setComputedFields_spec__2(v___x_3953_, v_a_3952_, v___y_3944_, v___y_3945_, v___y_3946_, v___y_3947_);
v___y_3954_ = _res.v0;
v___y_3955_ = _res.v1;
}
if (v___y_3955_ == 0)
{
size_t v___x_3956_; size_t v___x_3957_; 
lean_dec(v___y_3954_);
v___x_3956_ = ((size_t)1ULL);
v___x_3957_ = lean_usize_add(v_i_3942_, v___x_3956_);
v_i_3942_ = v___x_3957_;
v_b_3943_ = v___x_3951_;
goto _start;
}
else
{
struct lean_results_1 _res = {v___y_3954_, v___y_3955_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_ComputedFields_setComputedFields_spec__8___boxed(lean_object* v_as_3960_, lean_object* v_sz_3961_, lean_object* v_i_3962_, lean_object* v_b_3963_, lean_object* v___y_3964_, lean_object* v___y_3965_, lean_object* v___y_3966_, lean_object* v___y_3967_, lean_object* v___y_3968_){
_start:
{
size_t v_sz_boxed_3969_; size_t v_i_boxed_3970_; lean_object* v_res_3971_; 
v_sz_boxed_3969_ = lean_unbox_usize(v_sz_3961_);
lean_dec(v_sz_3961_);
v_i_boxed_3970_ = lean_unbox_usize(v_i_3962_);
lean_dec(v_i_3962_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_ComputedFields_setComputedFields_spec__8(v_as_3960_, v_sz_boxed_3969_, v_i_boxed_3970_, v_b_3963_, v___y_3964_, v___y_3965_, v___y_3966_, v___y_3967_);
v_res_3971_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3971_, 0, _res.v0);
}
lean_dec(v___y_3967_);
lean_dec_ref(v___y_3966_);
lean_dec(v___y_3965_);
lean_dec_ref(v___y_3964_);
lean_dec_ref(v_as_3960_);
return v_res_3971_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_ComputedFields_setComputedFields_spec__6(size_t v_sz_3972_, size_t v_i_3973_, lean_object* v_bs_3974_){
_start:
{
uint8_t v___x_3975_; 
v___x_3975_ = lean_usize_dec_lt(v_i_3973_, v_sz_3972_);
if (v___x_3975_ == 0)
{
return v_bs_3974_;
}
else
{
lean_object* v_v_3976_; lean_object* v_fst_3977_; lean_object* v___x_3978_; lean_object* v_bs_x27_3979_; lean_object* v___x_3980_; lean_object* v___x_3981_; lean_object* v___x_3982_; size_t v___x_3983_; size_t v___x_3984_; lean_object* v___x_3985_; 
v_v_3976_ = lean_array_uget_borrowed(v_bs_3974_, v_i_3973_);
v_fst_3977_ = lean_ctor_get(v_v_3976_, 0);
lean_inc(v_fst_3977_);
v___x_3978_ = lean_unsigned_to_nat(0u);
v_bs_x27_3979_ = lean_array_uset(v_bs_3974_, v_i_3973_, v___x_3978_);
v___x_3980_ = l_Lean_mkCasesOnName(v_fst_3977_);
v___x_3981_ = ((lean_object*)(l_Lean_Elab_ComputedFields_overrideCasesOn___closed__1));
v___x_3982_ = l_Lean_Name_append(v___x_3980_, v___x_3981_);
v___x_3983_ = ((size_t)1ULL);
v___x_3984_ = lean_usize_add(v_i_3973_, v___x_3983_);
v___x_3985_ = lean_array_uset(v_bs_x27_3979_, v_i_3973_, v___x_3982_);
v_i_3973_ = v___x_3984_;
v_bs_3974_ = v___x_3985_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_ComputedFields_setComputedFields_spec__6___boxed(lean_object* v_sz_3987_, lean_object* v_i_3988_, lean_object* v_bs_3989_){
_start:
{
size_t v_sz_boxed_3990_; size_t v_i_boxed_3991_; lean_object* v_res_3992_; 
v_sz_boxed_3990_ = lean_unbox_usize(v_sz_3987_);
lean_dec(v_sz_3987_);
v_i_boxed_3991_ = lean_unbox_usize(v_i_3988_);
lean_dec(v_i_3988_);
v_res_3992_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_ComputedFields_setComputedFields_spec__6(v_sz_boxed_3990_, v_i_boxed_3991_, v_bs_3989_);
return v_res_3992_;
}
}
LEAN_EXPORT uint8_t l_Lean_Option_get___at___00Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00Lean_Elab_ComputedFields_setComputedFields_spec__3_spec__5_spec__6_spec__12(lean_object* v_opts_3993_, lean_object* v_opt_3994_){
_start:
{
lean_object* v_name_3995_; lean_object* v_defValue_3996_; lean_object* v_map_3997_; lean_object* v___x_3998_; 
v_name_3995_ = lean_ctor_get(v_opt_3994_, 0);
v_defValue_3996_ = lean_ctor_get(v_opt_3994_, 1);
v_map_3997_ = lean_ctor_get(v_opts_3993_, 0);
v___x_3998_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(v_map_3997_, v_name_3995_);
if (!lean_is_scalar(v___x_3998_))
{
lean_object* v_val_4000_; 
v_val_4000_ = lean_ctor_get(v___x_3998_, 0);
lean_inc(v_val_4000_);
lean_dec_ref_known(v___x_3998_, 1);
if (lean_obj_tag(v_val_4000_) == 1)
{
uint8_t v_v_4001_; 
v_v_4001_ = lean_ctor_get_uint8(v_val_4000_, 0);
lean_dec_ref_known(v_val_4000_, 0);
return v_v_4001_;
}
else
{
uint8_t v___x_4002_; 
lean_dec(v_val_4000_);
v___x_4002_ = lean_unbox(v_defValue_3996_);
return v___x_4002_;
}
}
else
{
uint8_t v___x_3999_; 
v___x_3999_ = lean_unbox(v_defValue_3996_);
return v___x_3999_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00Lean_Elab_ComputedFields_setComputedFields_spec__3_spec__5_spec__6_spec__12___boxed(lean_object* v_opts_4003_, lean_object* v_opt_4004_){
_start:
{
uint8_t v_res_4005_; lean_object* v_r_4006_; 
v_res_4005_ = l_Lean_Option_get___at___00Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00Lean_Elab_ComputedFields_setComputedFields_spec__3_spec__5_spec__6_spec__12(v_opts_4003_, v_opt_4004_);
lean_dec_ref(v_opt_4004_);
lean_dec_ref(v_opts_4003_);
v_r_4006_ = lean_box(v_res_4005_);
return v_r_4006_;
}
}
LEAN_EXPORT uint8_t l_Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00Lean_Elab_ComputedFields_setComputedFields_spec__3_spec__5_spec__6___lam__0(uint8_t v_suppressElabErrors_4014_, lean_object* v_x_4015_){
_start:
{
if (lean_obj_tag(v_x_4015_) == 1)
{
lean_object* v_pre_4016_; 
v_pre_4016_ = lean_ctor_get(v_x_4015_, 0);
switch(lean_obj_tag(v_pre_4016_))
{
case 1:
{
lean_object* v_pre_4017_; 
v_pre_4017_ = lean_ctor_get(v_pre_4016_, 0);
switch(lean_obj_tag(v_pre_4017_))
{
case 0:
{
lean_object* v_str_4018_; lean_object* v_str_4019_; lean_object* v___x_4020_; uint8_t v___x_4021_; 
v_str_4018_ = lean_ctor_get(v_x_4015_, 1);
v_str_4019_ = lean_ctor_get(v_pre_4016_, 1);
v___x_4020_ = ((lean_object*)(l___private_Lean_Elab_ComputedFields_0__Lean_Elab_ComputedFields_initFn___closed__5_00___x40_Lean_Elab_ComputedFields_4242877025____hygCtx___hyg_2_));
v___x_4021_ = lean_string_dec_eq(v_str_4019_, v___x_4020_);
if (v___x_4021_ == 0)
{
lean_object* v___x_4022_; uint8_t v___x_4023_; 
v___x_4022_ = ((lean_object*)(l_Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00Lean_Elab_ComputedFields_setComputedFields_spec__3_spec__5_spec__6___lam__0___closed__0));
v___x_4023_ = lean_string_dec_eq(v_str_4019_, v___x_4022_);
if (v___x_4023_ == 0)
{
return v___x_4023_;
}
else
{
lean_object* v___x_4024_; uint8_t v___x_4025_; 
v___x_4024_ = ((lean_object*)(l_Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00Lean_Elab_ComputedFields_setComputedFields_spec__3_spec__5_spec__6___lam__0___closed__1));
v___x_4025_ = lean_string_dec_eq(v_str_4018_, v___x_4024_);
if (v___x_4025_ == 0)
{
return v___x_4025_;
}
else
{
return v_suppressElabErrors_4014_;
}
}
}
else
{
lean_object* v___x_4026_; uint8_t v___x_4027_; 
v___x_4026_ = ((lean_object*)(l_Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00Lean_Elab_ComputedFields_setComputedFields_spec__3_spec__5_spec__6___lam__0___closed__2));
v___x_4027_ = lean_string_dec_eq(v_str_4018_, v___x_4026_);
if (v___x_4027_ == 0)
{
return v___x_4027_;
}
else
{
return v_suppressElabErrors_4014_;
}
}
}
case 1:
{
lean_object* v_pre_4028_; 
v_pre_4028_ = lean_ctor_get(v_pre_4017_, 0);
if (lean_obj_tag(v_pre_4028_) == 0)
{
lean_object* v_str_4029_; lean_object* v_str_4030_; lean_object* v_str_4031_; lean_object* v___x_4032_; uint8_t v___x_4033_; 
v_str_4029_ = lean_ctor_get(v_x_4015_, 1);
v_str_4030_ = lean_ctor_get(v_pre_4016_, 1);
v_str_4031_ = lean_ctor_get(v_pre_4017_, 1);
v___x_4032_ = ((lean_object*)(l_Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00Lean_Elab_ComputedFields_setComputedFields_spec__3_spec__5_spec__6___lam__0___closed__3));
v___x_4033_ = lean_string_dec_eq(v_str_4031_, v___x_4032_);
if (v___x_4033_ == 0)
{
return v___x_4033_;
}
else
{
lean_object* v___x_4034_; uint8_t v___x_4035_; 
v___x_4034_ = ((lean_object*)(l_Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00Lean_Elab_ComputedFields_setComputedFields_spec__3_spec__5_spec__6___lam__0___closed__4));
v___x_4035_ = lean_string_dec_eq(v_str_4030_, v___x_4034_);
if (v___x_4035_ == 0)
{
return v___x_4035_;
}
else
{
lean_object* v___x_4036_; uint8_t v___x_4037_; 
v___x_4036_ = ((lean_object*)(l_Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00Lean_Elab_ComputedFields_setComputedFields_spec__3_spec__5_spec__6___lam__0___closed__5));
v___x_4037_ = lean_string_dec_eq(v_str_4029_, v___x_4036_);
if (v___x_4037_ == 0)
{
return v___x_4037_;
}
else
{
return v_suppressElabErrors_4014_;
}
}
}
}
else
{
uint8_t v___x_4038_; 
v___x_4038_ = 0;
return v___x_4038_;
}
}
default: 
{
uint8_t v___x_4039_; 
v___x_4039_ = 0;
return v___x_4039_;
}
}
}
case 0:
{
lean_object* v_str_4040_; lean_object* v___x_4041_; uint8_t v___x_4042_; 
v_str_4040_ = lean_ctor_get(v_x_4015_, 1);
v___x_4041_ = ((lean_object*)(l_Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00Lean_Elab_ComputedFields_setComputedFields_spec__3_spec__5_spec__6___lam__0___closed__6));
v___x_4042_ = lean_string_dec_eq(v_str_4040_, v___x_4041_);
if (v___x_4042_ == 0)
{
return v___x_4042_;
}
else
{
return v_suppressElabErrors_4014_;
}
}
default: 
{
uint8_t v___x_4043_; 
v___x_4043_ = 0;
return v___x_4043_;
}
}
}
else
{
uint8_t v___x_4044_; 
v___x_4044_ = 0;
return v___x_4044_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00Lean_Elab_ComputedFields_setComputedFields_spec__3_spec__5_spec__6___lam__0___boxed(lean_object* v_suppressElabErrors_4045_, lean_object* v_x_4046_){
_start:
{
uint8_t v_suppressElabErrors_boxed_4047_; uint8_t v_res_4048_; lean_object* v_r_4049_; 
v_suppressElabErrors_boxed_4047_ = lean_unbox(v_suppressElabErrors_4045_);
v_res_4048_ = l_Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00Lean_Elab_ComputedFields_setComputedFields_spec__3_spec__5_spec__6___lam__0(v_suppressElabErrors_boxed_4047_, v_x_4046_);
lean_dec(v_x_4046_);
v_r_4049_ = lean_box(v_res_4048_);
return v_r_4049_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00Lean_Elab_ComputedFields_setComputedFields_spec__3_spec__5_spec__6(lean_object* v_ref_4051_, lean_object* v_msgData_4052_, uint8_t v_severity_4053_, uint8_t v_isSilent_4054_, lean_object* v___y_4055_, lean_object* v___y_4056_, lean_object* v___y_4057_, lean_object* v___y_4058_){
_start:
{
lean_object* v___y_4061_; lean_object* v___y_4062_; lean_object* v___y_4063_; lean_object* v___y_4064_; uint8_t v___y_4065_; uint8_t v___y_4066_; lean_object* v___y_4067_; lean_object* v_toCold_4068_; lean_object* v___y_4069_; lean_object* v___y_4098_; lean_object* v___y_4099_; lean_object* v___y_4100_; uint8_t v___y_4101_; uint8_t v___y_4102_; lean_object* v___y_4103_; uint8_t v___y_4104_; lean_object* v___y_4105_; lean_object* v___y_4119_; lean_object* v___y_4120_; uint8_t v___y_4121_; uint8_t v___y_4122_; lean_object* v___y_4123_; uint8_t v___y_4124_; lean_object* v___y_4125_; uint8_t v___y_4129_; uint8_t v___y_4130_; uint8_t v___x_4140_; uint8_t v___y_4142_; uint8_t v___x_4148_; 
v___x_4140_ = 2;
v___x_4148_ = l_Lean_instBEqMessageSeverity_beq(v_severity_4053_, v___x_4140_);
if (v___x_4148_ == 0)
{
v___y_4142_ = v___x_4148_;
goto v___jp_4141_;
}
else
{
uint8_t v___x_4149_; 
lean_inc_ref(v_msgData_4052_);
v___x_4149_ = l_Lean_MessageData_hasSyntheticSorry(v_msgData_4052_);
if (v___x_4149_ == 0)
{
v___y_4142_ = v___x_4149_;
goto v___jp_4141_;
}
else
{
lean_object* v___x_4150_; uint8_t v_tag_4151_; 
lean_dec_ref(v_msgData_4052_);
v___x_4150_ = lean_box(0);
v_tag_4151_ = 0;
struct lean_results_1 _res = {v___x_4150_, v_tag_4151_};
return _res;
}
}
v___jp_4060_:
{
lean_object* v_currNamespace_4070_; lean_object* v_openDecls_4071_; lean_object* v___x_4072_; lean_object* v___x_4073_; lean_object* v___x_4074_; lean_object* v___x_4075_; lean_object* v_env_4076_; lean_object* v_nextMacroScope_4077_; lean_object* v_ngen_4078_; lean_object* v_auxDeclNGen_4079_; lean_object* v_traceState_4080_; lean_object* v_cache_4081_; lean_object* v_recordedDeps_4082_; lean_object* v_messages_4083_; lean_object* v_infoState_4084_; lean_object* v_snapshotTasks_4085_; lean_object* v___x_4087_; uint8_t v_isShared_4088_; uint8_t v_isSharedCheck_4096_; 
v_currNamespace_4070_ = lean_ctor_get(v_toCold_4068_, 4);
v_openDecls_4071_ = lean_ctor_get(v_toCold_4068_, 5);
lean_inc(v_openDecls_4071_);
lean_inc(v_currNamespace_4070_);
v___x_4072_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4072_, 0, v_currNamespace_4070_);
lean_ctor_set(v___x_4072_, 1, v_openDecls_4071_);
v___x_4073_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_4073_, 0, v___x_4072_);
lean_ctor_set(v___x_4073_, 1, v___y_4064_);
lean_inc_ref(v___y_4061_);
lean_inc_ref(v___y_4062_);
v___x_4074_ = lean_alloc_ctor(0, 5, 3);
lean_ctor_set(v___x_4074_, 0, v___y_4062_);
lean_ctor_set(v___x_4074_, 1, v___y_4063_);
lean_ctor_set(v___x_4074_, 2, v___y_4067_);
lean_ctor_set(v___x_4074_, 3, v___y_4061_);
lean_ctor_set(v___x_4074_, 4, v___x_4073_);
lean_ctor_set_uint8(v___x_4074_, sizeof(void*)*5, v___y_4066_);
lean_ctor_set_uint8(v___x_4074_, sizeof(void*)*5 + 1, v___y_4065_);
lean_ctor_set_uint8(v___x_4074_, sizeof(void*)*5 + 2, v_isSilent_4054_);
v___x_4075_ = lean_st_ref_take(v___y_4069_);
v_env_4076_ = lean_ctor_get(v___x_4075_, 0);
v_nextMacroScope_4077_ = lean_ctor_get(v___x_4075_, 1);
v_ngen_4078_ = lean_ctor_get(v___x_4075_, 2);
v_auxDeclNGen_4079_ = lean_ctor_get(v___x_4075_, 3);
v_traceState_4080_ = lean_ctor_get(v___x_4075_, 4);
v_cache_4081_ = lean_ctor_get(v___x_4075_, 5);
v_recordedDeps_4082_ = lean_ctor_get(v___x_4075_, 6);
v_messages_4083_ = lean_ctor_get(v___x_4075_, 7);
v_infoState_4084_ = lean_ctor_get(v___x_4075_, 8);
v_snapshotTasks_4085_ = lean_ctor_get(v___x_4075_, 9);
v_isSharedCheck_4096_ = !lean_is_exclusive(v___x_4075_);
if (v_isSharedCheck_4096_ == 0)
{
v___x_4087_ = v___x_4075_;
v_isShared_4088_ = v_isSharedCheck_4096_;
goto v_resetjp_4086_;
}
else
{
lean_inc(v_snapshotTasks_4085_);
lean_inc(v_infoState_4084_);
lean_inc(v_messages_4083_);
lean_inc(v_recordedDeps_4082_);
lean_inc(v_cache_4081_);
lean_inc(v_traceState_4080_);
lean_inc(v_auxDeclNGen_4079_);
lean_inc(v_ngen_4078_);
lean_inc(v_nextMacroScope_4077_);
lean_inc(v_env_4076_);
lean_dec(v___x_4075_);
v___x_4087_ = lean_box(0);
v_isShared_4088_ = v_isSharedCheck_4096_;
goto v_resetjp_4086_;
}
v_resetjp_4086_:
{
lean_object* v___x_4089_; lean_object* v___x_4090_; lean_object* v___x_4092_; 
v___x_4089_ = lean_box(0);
v___x_4090_ = l_Lean_MessageLog_add(v___x_4074_, v_messages_4083_);
if (v_isShared_4088_ == 0)
{
lean_ctor_set(v___x_4087_, 7, v___x_4090_);
v___x_4092_ = v___x_4087_;
goto v_reusejp_4091_;
}
else
{
lean_object* v_reuseFailAlloc_4095_; 
v_reuseFailAlloc_4095_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_4095_, 0, v_env_4076_);
lean_ctor_set(v_reuseFailAlloc_4095_, 1, v_nextMacroScope_4077_);
lean_ctor_set(v_reuseFailAlloc_4095_, 2, v_ngen_4078_);
lean_ctor_set(v_reuseFailAlloc_4095_, 3, v_auxDeclNGen_4079_);
lean_ctor_set(v_reuseFailAlloc_4095_, 4, v_traceState_4080_);
lean_ctor_set(v_reuseFailAlloc_4095_, 5, v_cache_4081_);
lean_ctor_set(v_reuseFailAlloc_4095_, 6, v_recordedDeps_4082_);
lean_ctor_set(v_reuseFailAlloc_4095_, 7, v___x_4090_);
lean_ctor_set(v_reuseFailAlloc_4095_, 8, v_infoState_4084_);
lean_ctor_set(v_reuseFailAlloc_4095_, 9, v_snapshotTasks_4085_);
v___x_4092_ = v_reuseFailAlloc_4095_;
goto v_reusejp_4091_;
}
v_reusejp_4091_:
{
lean_object* v___x_4093_; uint8_t v_tag_4094_; 
v___x_4093_ = lean_st_ref_put(v___y_4069_, v___x_4092_);
v_tag_4094_ = 0;
struct lean_results_1 _res = {v___x_4089_, v_tag_4094_};
return _res;
}
}
}
v___jp_4097_:
{
lean_object* v_fileName_4106_; lean_object* v_fileMap_4107_; lean_object* v___x_4108_; lean_object* v___y_4109_; uint8_t v___y_4110_; lean_object* v___x_4111_; lean_object* v___x_4112_; lean_object* v___x_4113_; lean_object* v___x_4114_; 
v_fileName_4106_ = lean_ctor_get(v___y_4100_, 0);
v_fileMap_4107_ = lean_ctor_get(v___y_4100_, 1);
v___x_4108_ = l___private_Lean_Log_0__Lean_MessageData_appendDescriptionWidgetIfNamed(v_msgData_4052_);
{
struct lean_results_1 _res = l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_Elab_ComputedFields_getComputedFieldValue_spec__1_spec__2(v___x_4108_, v___y_4055_, v___y_4056_, v___y_4057_, v___y_4058_);
v___y_4109_ = _res.v0;
v___y_4110_ = _res.v1;
}
lean_inc_ref_n(v_fileMap_4107_, 2);
v___x_4111_ = l_Lean_FileMap_toPosition(v_fileMap_4107_, v___y_4103_);
lean_dec(v___y_4103_);
v___x_4112_ = l_Lean_FileMap_toPosition(v_fileMap_4107_, v___y_4105_);
lean_dec(v___y_4105_);
v___x_4113_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4113_, 0, v___x_4112_);
v___x_4114_ = ((lean_object*)(l_Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00Lean_Elab_ComputedFields_setComputedFields_spec__3_spec__5_spec__6___closed__0));
if (v___y_4102_ == 0)
{
lean_dec_ref(v___y_4099_);
v___y_4061_ = v___x_4114_;
v___y_4062_ = v_fileName_4106_;
v___y_4063_ = v___x_4111_;
v___y_4064_ = v___y_4109_;
v___y_4065_ = v___y_4101_;
v___y_4066_ = v___y_4104_;
v___y_4067_ = v___x_4113_;
v_toCold_4068_ = v___y_4098_;
v___y_4069_ = v___y_4058_;
goto v___jp_4060_;
}
else
{
uint8_t v___x_4115_; 
lean_inc(v___y_4109_);
v___x_4115_ = l_Lean_MessageData_hasTag(v___y_4099_, v___y_4109_);
if (v___x_4115_ == 0)
{
lean_object* v___x_4116_; uint8_t v_tag_4117_; 
lean_dec_ref_known(v___x_4113_, 1);
lean_dec_ref(v___x_4111_);
lean_dec(v___y_4109_);
v___x_4116_ = lean_box(0);
v_tag_4117_ = 0;
struct lean_results_1 _res = {v___x_4116_, v_tag_4117_};
return _res;
}
else
{
v___y_4061_ = v___x_4114_;
v___y_4062_ = v_fileName_4106_;
v___y_4063_ = v___x_4111_;
v___y_4064_ = v___y_4109_;
v___y_4065_ = v___y_4101_;
v___y_4066_ = v___y_4104_;
v___y_4067_ = v___x_4113_;
v_toCold_4068_ = v___y_4098_;
v___y_4069_ = v___y_4058_;
goto v___jp_4060_;
}
}
}
v___jp_4118_:
{
lean_object* v___x_4126_; 
v___x_4126_ = l_Lean_Syntax_getTailPos_x3f(v___y_4123_, v___y_4124_);
lean_dec(v___y_4123_);
if (!lean_is_scalar(v___x_4126_))
{
lean_object* v_val_4127_; 
v_val_4127_ = lean_ctor_get(v___x_4126_, 0);
lean_inc(v_val_4127_);
lean_dec_ref_known(v___x_4126_, 1);
v___y_4098_ = v___y_4119_;
v___y_4099_ = v___y_4120_;
v___y_4100_ = v___y_4119_;
v___y_4101_ = v___y_4122_;
v___y_4102_ = v___y_4121_;
v___y_4103_ = v___y_4125_;
v___y_4104_ = v___y_4124_;
v___y_4105_ = v_val_4127_;
goto v___jp_4097_;
}
else
{
lean_inc(v___y_4125_);
v___y_4098_ = v___y_4119_;
v___y_4099_ = v___y_4120_;
v___y_4100_ = v___y_4119_;
v___y_4101_ = v___y_4122_;
v___y_4102_ = v___y_4121_;
v___y_4103_ = v___y_4125_;
v___y_4104_ = v___y_4124_;
v___y_4105_ = v___y_4125_;
goto v___jp_4097_;
}
}
v___jp_4128_:
{
lean_object* v_toCold_4131_; lean_object* v_ref_4132_; uint8_t v_suppressElabErrors_4133_; lean_object* v___x_4134_; lean_object* v___f_4135_; lean_object* v_ref_4136_; lean_object* v___x_4137_; 
v_toCold_4131_ = lean_ctor_get(v___y_4057_, 0);
v_ref_4132_ = lean_ctor_get(v___y_4057_, 2);
v_suppressElabErrors_4133_ = lean_ctor_get_uint8(v___y_4057_, sizeof(void*)*3 + 2);
v___x_4134_ = lean_box(v_suppressElabErrors_4133_);
v___f_4135_ = lean_alloc_closure((void*)(l_Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00Lean_Elab_ComputedFields_setComputedFields_spec__3_spec__5_spec__6___lam__0___boxed), 2, 1);
lean_closure_set(v___f_4135_, 0, v___x_4134_);
v_ref_4136_ = l_Lean_replaceRef(v_ref_4051_, v_ref_4132_);
v___x_4137_ = l_Lean_Syntax_getPos_x3f(v_ref_4136_, v___y_4129_);
if (!lean_is_scalar(v___x_4137_))
{
lean_object* v_val_4139_; 
v_val_4139_ = lean_ctor_get(v___x_4137_, 0);
lean_inc(v_val_4139_);
lean_dec_ref_known(v___x_4137_, 1);
v___y_4119_ = v_toCold_4131_;
v___y_4120_ = v___f_4135_;
v___y_4121_ = v_suppressElabErrors_4133_;
v___y_4122_ = v___y_4130_;
v___y_4123_ = v_ref_4136_;
v___y_4124_ = v___y_4129_;
v___y_4125_ = v_val_4139_;
goto v___jp_4118_;
}
else
{
lean_object* v___x_4138_; 
v___x_4138_ = lean_unsigned_to_nat(0u);
v___y_4119_ = v_toCold_4131_;
v___y_4120_ = v___f_4135_;
v___y_4121_ = v_suppressElabErrors_4133_;
v___y_4122_ = v___y_4130_;
v___y_4123_ = v_ref_4136_;
v___y_4124_ = v___y_4129_;
v___y_4125_ = v___x_4138_;
goto v___jp_4118_;
}
}
v___jp_4141_:
{
uint8_t v___x_4143_; uint8_t v___x_4144_; 
v___x_4143_ = 1;
v___x_4144_ = l_Lean_instBEqMessageSeverity_beq(v_severity_4053_, v___x_4143_);
if (v___x_4144_ == 0)
{
v___y_4129_ = v___y_4142_;
v___y_4130_ = v_severity_4053_;
goto v___jp_4128_;
}
else
{
lean_object* v___x_4145_; lean_object* v___x_4146_; uint8_t v___x_4147_; 
v___x_4145_ = l_Lean_Core_instMonadOptionsCoreM_checkedOptions(v___y_4057_);
v___x_4146_ = l_Lean_warningAsError;
v___x_4147_ = l_Lean_Option_get___at___00Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00Lean_Elab_ComputedFields_setComputedFields_spec__3_spec__5_spec__6_spec__12(v___x_4145_, v___x_4146_);
lean_dec_ref(v___x_4145_);
if (v___x_4147_ == 0)
{
v___y_4129_ = v___y_4142_;
v___y_4130_ = v_severity_4053_;
goto v___jp_4128_;
}
else
{
v___y_4129_ = v___y_4142_;
v___y_4130_ = v___x_4140_;
goto v___jp_4128_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00Lean_Elab_ComputedFields_setComputedFields_spec__3_spec__5_spec__6___boxed(lean_object* v_ref_4152_, lean_object* v_msgData_4153_, lean_object* v_severity_4154_, lean_object* v_isSilent_4155_, lean_object* v___y_4156_, lean_object* v___y_4157_, lean_object* v___y_4158_, lean_object* v___y_4159_, lean_object* v___y_4160_){
_start:
{
uint8_t v_severity_boxed_4161_; uint8_t v_isSilent_boxed_4162_; lean_object* v_res_4163_; 
v_severity_boxed_4161_ = lean_unbox(v_severity_4154_);
v_isSilent_boxed_4162_ = lean_unbox(v_isSilent_4155_);
{
struct lean_results_1 _res = l_Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00Lean_Elab_ComputedFields_setComputedFields_spec__3_spec__5_spec__6(v_ref_4152_, v_msgData_4153_, v_severity_boxed_4161_, v_isSilent_boxed_4162_, v___y_4156_, v___y_4157_, v___y_4158_, v___y_4159_);
v_res_4163_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4163_, 0, _res.v0);
}
lean_dec(v___y_4159_);
lean_dec_ref(v___y_4158_);
lean_dec(v___y_4157_);
lean_dec_ref(v___y_4156_);
lean_dec(v_ref_4152_);
return v_res_4163_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_log___at___00Lean_logError___at___00Lean_Elab_ComputedFields_setComputedFields_spec__3_spec__5(lean_object* v_msgData_4164_, uint8_t v_severity_4165_, uint8_t v_isSilent_4166_, lean_object* v___y_4167_, lean_object* v___y_4168_, lean_object* v___y_4169_, lean_object* v___y_4170_){
_start:
{
lean_object* v_ref_4172_; 
v_ref_4172_ = lean_ctor_get(v___y_4169_, 2);
return l_Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00Lean_Elab_ComputedFields_setComputedFields_spec__3_spec__5_spec__6(v_ref_4172_, v_msgData_4164_, v_severity_4165_, v_isSilent_4166_, v___y_4167_, v___y_4168_, v___y_4169_, v___y_4170_);
}
}
LEAN_EXPORT lean_object* l_Lean_log___at___00Lean_logError___at___00Lean_Elab_ComputedFields_setComputedFields_spec__3_spec__5___boxed(lean_object* v_msgData_4175_, lean_object* v_severity_4176_, lean_object* v_isSilent_4177_, lean_object* v___y_4178_, lean_object* v___y_4179_, lean_object* v___y_4180_, lean_object* v___y_4181_, lean_object* v___y_4182_){
_start:
{
uint8_t v_severity_boxed_4183_; uint8_t v_isSilent_boxed_4184_; lean_object* v_res_4185_; 
v_severity_boxed_4183_ = lean_unbox(v_severity_4176_);
v_isSilent_boxed_4184_ = lean_unbox(v_isSilent_4177_);
{
struct lean_results_1 _res = l_Lean_log___at___00Lean_logError___at___00Lean_Elab_ComputedFields_setComputedFields_spec__3_spec__5(v_msgData_4175_, v_severity_boxed_4183_, v_isSilent_boxed_4184_, v___y_4178_, v___y_4179_, v___y_4180_, v___y_4181_);
v_res_4185_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4185_, 0, _res.v0);
}
lean_dec(v___y_4181_);
lean_dec_ref(v___y_4180_);
lean_dec(v___y_4179_);
lean_dec_ref(v___y_4178_);
return v_res_4185_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_logError___at___00Lean_Elab_ComputedFields_setComputedFields_spec__3(lean_object* v_msgData_4186_, lean_object* v___y_4187_, lean_object* v___y_4188_, lean_object* v___y_4189_, lean_object* v___y_4190_){
_start:
{
uint8_t v___x_4192_; uint8_t v___x_4193_; 
v___x_4192_ = 2;
v___x_4193_ = 0;
return l_Lean_log___at___00Lean_logError___at___00Lean_Elab_ComputedFields_setComputedFields_spec__3_spec__5(v_msgData_4186_, v___x_4192_, v___x_4193_, v___y_4187_, v___y_4188_, v___y_4189_, v___y_4190_);
}
}
LEAN_EXPORT lean_object* l_Lean_logError___at___00Lean_Elab_ComputedFields_setComputedFields_spec__3___boxed(lean_object* v_msgData_4196_, lean_object* v___y_4197_, lean_object* v___y_4198_, lean_object* v___y_4199_, lean_object* v___y_4200_, lean_object* v___y_4201_){
_start:
{
lean_object* v_res_4202_; 
{
struct lean_results_1 _res = l_Lean_logError___at___00Lean_Elab_ComputedFields_setComputedFields_spec__3(v_msgData_4196_, v___y_4197_, v___y_4198_, v___y_4199_, v___y_4200_);
v_res_4202_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4202_, 0, _res.v0);
}
lean_dec(v___y_4200_);
lean_dec_ref(v___y_4199_);
lean_dec(v___y_4198_);
lean_dec_ref(v___y_4197_);
return v_res_4202_;
}
}
static lean_object* _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_ComputedFields_setComputedFields_spec__4___closed__1(void){
_start:
{
lean_object* v___x_4204_; lean_object* v___x_4205_; 
v___x_4204_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_ComputedFields_setComputedFields_spec__4___closed__0));
v___x_4205_ = l_Lean_stringToMessageData(v___x_4204_);
return v___x_4205_;
}
}
static lean_object* _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_ComputedFields_setComputedFields_spec__4___closed__3(void){
_start:
{
lean_object* v___x_4207_; lean_object* v___x_4208_; 
v___x_4207_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_ComputedFields_setComputedFields_spec__4___closed__2));
v___x_4208_ = l_Lean_stringToMessageData(v___x_4207_);
return v___x_4208_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_ComputedFields_setComputedFields_spec__4(lean_object* v_as_4209_, size_t v_sz_4210_, size_t v_i_4211_, lean_object* v_b_4212_, lean_object* v___y_4213_, lean_object* v___y_4214_, lean_object* v___y_4215_, lean_object* v___y_4216_){
_start:
{
lean_object* v_a_4219_; uint8_t v___x_4224_; 
v___x_4224_ = lean_usize_dec_lt(v_i_4211_, v_sz_4210_);
if (v___x_4224_ == 0)
{
uint8_t v_tag_4225_; 
v_tag_4225_ = 0;
struct lean_results_1 _res = {v_b_4212_, v_tag_4225_};
return _res;
}
else
{
lean_object* v___x_4226_; lean_object* v_a_4227_; lean_object* v___x_4228_; lean_object* v_env_4229_; lean_object* v___x_4230_; uint8_t v___x_4231_; 
v___x_4226_ = lean_box(0);
v_a_4227_ = lean_array_uget_borrowed(v_as_4209_, v_i_4211_);
v___x_4228_ = lean_st_ref_get(v___y_4216_);
v_env_4229_ = lean_ctor_get(v___x_4228_, 0);
lean_inc_ref(v_env_4229_);
lean_dec(v___x_4228_);
v___x_4230_ = l_Lean_Elab_ComputedFields_computedFieldAttr;
lean_inc(v_a_4227_);
v___x_4231_ = l_Lean_TagAttribute_hasTag(v___x_4230_, v_env_4229_, v_a_4227_);
lean_dec_ref(v_env_4229_);
if (v___x_4231_ == 0)
{
lean_object* v___x_4232_; lean_object* v___x_4233_; lean_object* v___x_4234_; lean_object* v___x_4235_; lean_object* v___x_4236_; lean_object* v___y_4237_; uint8_t v___y_4238_; 
v___x_4232_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_ComputedFields_setComputedFields_spec__4___closed__1, &l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_ComputedFields_setComputedFields_spec__4___closed__1_once, _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_ComputedFields_setComputedFields_spec__4___closed__1);
lean_inc(v_a_4227_);
v___x_4233_ = l_Lean_MessageData_ofName(v_a_4227_);
v___x_4234_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_4234_, 0, v___x_4232_);
lean_ctor_set(v___x_4234_, 1, v___x_4233_);
v___x_4235_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_ComputedFields_setComputedFields_spec__4___closed__3, &l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_ComputedFields_setComputedFields_spec__4___closed__3_once, _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_ComputedFields_setComputedFields_spec__4___closed__3);
v___x_4236_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_4236_, 0, v___x_4234_);
lean_ctor_set(v___x_4236_, 1, v___x_4235_);
{
struct lean_results_1 _res = l_Lean_logError___at___00Lean_Elab_ComputedFields_setComputedFields_spec__3(v___x_4236_, v___y_4213_, v___y_4214_, v___y_4215_, v___y_4216_);
v___y_4237_ = _res.v0;
v___y_4238_ = _res.v1;
}
if (v___y_4238_ == 0)
{
lean_dec(v___y_4237_);
v_a_4219_ = v___x_4226_;
goto v___jp_4218_;
}
else
{
struct lean_results_1 _res = {v___y_4237_, v___y_4238_};
return _res;
}
}
else
{
v_a_4219_ = v___x_4226_;
goto v___jp_4218_;
}
}
v___jp_4218_:
{
size_t v___x_4220_; size_t v___x_4221_; 
v___x_4220_ = ((size_t)1ULL);
v___x_4221_ = lean_usize_add(v_i_4211_, v___x_4220_);
v_i_4211_ = v___x_4221_;
v_b_4212_ = v_a_4219_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_ComputedFields_setComputedFields_spec__4___boxed(lean_object* v_as_4239_, lean_object* v_sz_4240_, lean_object* v_i_4241_, lean_object* v_b_4242_, lean_object* v___y_4243_, lean_object* v___y_4244_, lean_object* v___y_4245_, lean_object* v___y_4246_, lean_object* v___y_4247_){
_start:
{
size_t v_sz_boxed_4248_; size_t v_i_boxed_4249_; lean_object* v_res_4250_; 
v_sz_boxed_4248_ = lean_unbox_usize(v_sz_4240_);
lean_dec(v_sz_4240_);
v_i_boxed_4249_ = lean_unbox_usize(v_i_4241_);
lean_dec(v_i_4241_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_ComputedFields_setComputedFields_spec__4(v_as_4239_, v_sz_boxed_4248_, v_i_boxed_4249_, v_b_4242_, v___y_4243_, v___y_4244_, v___y_4245_, v___y_4246_);
v_res_4250_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4250_, 0, _res.v0);
}
lean_dec(v___y_4246_);
lean_dec_ref(v___y_4245_);
lean_dec(v___y_4244_);
lean_dec_ref(v___y_4243_);
lean_dec_ref(v_as_4239_);
return v_res_4250_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_ComputedFields_setComputedFields_spec__5(lean_object* v_as_4251_, size_t v_sz_4252_, size_t v_i_4253_, lean_object* v_b_4254_, lean_object* v___y_4255_, lean_object* v___y_4256_, lean_object* v___y_4257_, lean_object* v___y_4258_){
_start:
{
uint8_t v___x_4260_; 
v___x_4260_ = lean_usize_dec_lt(v_i_4253_, v_sz_4252_);
if (v___x_4260_ == 0)
{
uint8_t v_tag_4261_; 
v_tag_4261_ = 0;
struct lean_results_1 _res = {v_b_4254_, v_tag_4261_};
return _res;
}
else
{
lean_object* v_a_4262_; lean_object* v_fst_4263_; lean_object* v_snd_4264_; lean_object* v___x_4265_; size_t v_sz_4266_; size_t v___x_4267_; lean_object* v___y_4268_; uint8_t v___y_4269_; 
v_a_4262_ = lean_array_uget_borrowed(v_as_4251_, v_i_4253_);
v_fst_4263_ = lean_ctor_get(v_a_4262_, 0);
v_snd_4264_ = lean_ctor_get(v_a_4262_, 1);
v___x_4265_ = lean_box(0);
v_sz_4266_ = lean_array_size(v_snd_4264_);
v___x_4267_ = ((size_t)0ULL);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_ComputedFields_setComputedFields_spec__4(v_snd_4264_, v_sz_4266_, v___x_4267_, v___x_4265_, v___y_4255_, v___y_4256_, v___y_4257_, v___y_4258_);
v___y_4268_ = _res.v0;
v___y_4269_ = _res.v1;
}
if (v___y_4269_ == 0)
{
lean_object* v___y_4270_; uint8_t v___y_4271_; 
lean_dec(v___y_4268_);
lean_inc(v_snd_4264_);
lean_inc(v_fst_4263_);
{
struct lean_results_1 _res = l_Lean_Elab_ComputedFields_mkComputedFieldOverrides(v_fst_4263_, v_snd_4264_, v___y_4255_, v___y_4256_, v___y_4257_, v___y_4258_);
v___y_4270_ = _res.v0;
v___y_4271_ = _res.v1;
}
if (v___y_4271_ == 0)
{
size_t v___x_4272_; size_t v___x_4273_; 
lean_dec(v___y_4270_);
v___x_4272_ = ((size_t)1ULL);
v___x_4273_ = lean_usize_add(v_i_4253_, v___x_4272_);
v_i_4253_ = v___x_4273_;
v_b_4254_ = v___x_4265_;
goto _start;
}
else
{
struct lean_results_1 _res = {v___y_4270_, v___y_4271_};
return _res;
}
}
else
{
struct lean_results_1 _res = {v___y_4268_, v___y_4269_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_ComputedFields_setComputedFields_spec__5___boxed(lean_object* v_as_4276_, lean_object* v_sz_4277_, lean_object* v_i_4278_, lean_object* v_b_4279_, lean_object* v___y_4280_, lean_object* v___y_4281_, lean_object* v___y_4282_, lean_object* v___y_4283_, lean_object* v___y_4284_){
_start:
{
size_t v_sz_boxed_4285_; size_t v_i_boxed_4286_; lean_object* v_res_4287_; 
v_sz_boxed_4285_ = lean_unbox_usize(v_sz_4277_);
lean_dec(v_sz_4277_);
v_i_boxed_4286_ = lean_unbox_usize(v_i_4278_);
lean_dec(v_i_4278_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_ComputedFields_setComputedFields_spec__5(v_as_4276_, v_sz_boxed_4285_, v_i_boxed_4286_, v_b_4279_, v___y_4280_, v___y_4281_, v___y_4282_, v___y_4283_);
v_res_4287_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4287_, 0, _res.v0);
}
lean_dec(v___y_4283_);
lean_dec_ref(v___y_4282_);
lean_dec(v___y_4281_);
lean_dec_ref(v___y_4280_);
lean_dec_ref(v_as_4276_);
return v_res_4287_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_ComputedFields_setComputedFields_spec__1___redArg(lean_object* v_as_4288_, size_t v_sz_4289_, size_t v_i_4290_, lean_object* v_b_4291_, lean_object* v___y_4292_){
_start:
{
lean_object* v_a_4295_; uint8_t v___x_4300_; 
v___x_4300_ = lean_usize_dec_lt(v_i_4290_, v_sz_4289_);
if (v___x_4300_ == 0)
{
uint8_t v_tag_4301_; 
v_tag_4301_ = 0;
struct lean_results_1 _res = {v_b_4291_, v_tag_4301_};
return _res;
}
else
{
lean_object* v_a_4302_; lean_object* v___x_4303_; lean_object* v_env_4304_; uint8_t v___x_4305_; 
v_a_4302_ = lean_array_uget_borrowed(v_as_4288_, v_i_4290_);
v___x_4303_ = lean_st_ref_get(v___y_4292_);
v_env_4304_ = lean_ctor_get(v___x_4303_, 0);
lean_inc_ref(v_env_4304_);
lean_dec(v___x_4303_);
lean_inc(v_a_4302_);
v___x_4305_ = l_Lean_isExtern(v_env_4304_, v_a_4302_);
lean_dec_ref(v_env_4304_);
if (v___x_4305_ == 0)
{
lean_object* v___x_4306_; lean_object* v___x_4307_; lean_object* v___x_4308_; 
v___x_4306_ = ((lean_object*)(l_Lean_Elab_ComputedFields_overrideCasesOn___closed__1));
lean_inc(v_a_4302_);
v___x_4307_ = l_Lean_Name_append(v_a_4302_, v___x_4306_);
v___x_4308_ = lean_array_push(v_b_4291_, v___x_4307_);
v_a_4295_ = v___x_4308_;
goto v___jp_4294_;
}
else
{
v_a_4295_ = v_b_4291_;
goto v___jp_4294_;
}
}
v___jp_4294_:
{
size_t v___x_4296_; size_t v___x_4297_; 
v___x_4296_ = ((size_t)1ULL);
v___x_4297_ = lean_usize_add(v_i_4290_, v___x_4296_);
v_i_4290_ = v___x_4297_;
v_b_4291_ = v_a_4295_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_ComputedFields_setComputedFields_spec__1___redArg___boxed(lean_object* v_as_4309_, lean_object* v_sz_4310_, lean_object* v_i_4311_, lean_object* v_b_4312_, lean_object* v___y_4313_, lean_object* v___y_4314_){
_start:
{
size_t v_sz_boxed_4315_; size_t v_i_boxed_4316_; lean_object* v_res_4317_; 
v_sz_boxed_4315_ = lean_unbox_usize(v_sz_4310_);
lean_dec(v_sz_4310_);
v_i_boxed_4316_ = lean_unbox_usize(v_i_4311_);
lean_dec(v_i_4311_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_ComputedFields_setComputedFields_spec__1___redArg(v_as_4309_, v_sz_boxed_4315_, v_i_boxed_4316_, v_b_4312_, v___y_4313_);
v_res_4317_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4317_, 0, _res.v0);
}
lean_dec(v___y_4313_);
lean_dec_ref(v_as_4309_);
return v_res_4317_;
}
}
LEAN_EXPORT struct lean_results_1 l_List_forIn_x27_loop___at___00Lean_Elab_ComputedFields_setComputedFields_spec__0___redArg(lean_object* v_as_x27_4318_, lean_object* v_b_4319_){
_start:
{
if (!lean_is_scalar(v_as_x27_4318_))
{
lean_object* v_head_4322_; lean_object* v_tail_4323_; lean_object* v___x_4324_; lean_object* v___x_4325_; lean_object* v___x_4326_; 
v_head_4322_ = lean_ctor_get(v_as_x27_4318_, 0);
v_tail_4323_ = lean_ctor_get(v_as_x27_4318_, 1);
v___x_4324_ = ((lean_object*)(l_Lean_Elab_ComputedFields_overrideCasesOn___closed__1));
lean_inc(v_head_4322_);
v___x_4325_ = l_Lean_Name_append(v_head_4322_, v___x_4324_);
v___x_4326_ = lean_array_push(v_b_4319_, v___x_4325_);
v_as_x27_4318_ = v_tail_4323_;
v_b_4319_ = v___x_4326_;
goto _start;
}
else
{
uint8_t v_tag_4321_; 
v_tag_4321_ = 0;
struct lean_results_1 _res = {v_b_4319_, v_tag_4321_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00Lean_Elab_ComputedFields_setComputedFields_spec__0___redArg___boxed(lean_object* v_as_x27_4329_, lean_object* v_b_4330_, lean_object* v___y_4331_){
_start:
{
lean_object* v_res_4332_; 
{
struct lean_results_1 _res = l_List_forIn_x27_loop___at___00Lean_Elab_ComputedFields_setComputedFields_spec__0___redArg(v_as_x27_4329_, v_b_4330_);
v_res_4332_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4332_, 0, _res.v0);
}
lean_dec(v_as_x27_4329_);
return v_res_4332_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_ComputedFields_setComputedFields_spec__7(lean_object* v_as_4333_, size_t v_sz_4334_, size_t v_i_4335_, lean_object* v_b_4336_, lean_object* v___y_4337_, lean_object* v___y_4338_, lean_object* v___y_4339_, lean_object* v___y_4340_){
_start:
{
uint8_t v___x_4342_; 
v___x_4342_ = lean_usize_dec_lt(v_i_4335_, v_sz_4334_);
if (v___x_4342_ == 0)
{
uint8_t v_tag_4343_; 
v_tag_4343_ = 0;
struct lean_results_1 _res = {v_b_4336_, v_tag_4343_};
return _res;
}
else
{
lean_object* v_a_4344_; lean_object* v_fst_4345_; lean_object* v_snd_4346_; lean_object* v___y_4347_; uint8_t v___y_4348_; 
v_a_4344_ = lean_array_uget_borrowed(v_as_4333_, v_i_4335_);
v_fst_4345_ = lean_ctor_get(v_a_4344_, 0);
v_snd_4346_ = lean_ctor_get(v_a_4344_, 1);
lean_inc(v_fst_4345_);
{
struct lean_results_1 _res = l_Lean_getConstInfoInduct___at___00Lean_Elab_ComputedFields_getComputedFieldValue_spec__3(v_fst_4345_, v___y_4337_, v___y_4338_, v___y_4339_, v___y_4340_);
v___y_4347_ = _res.v0;
v___y_4348_ = _res.v1;
}
if (v___y_4348_ == 0)
{
lean_object* v_ctors_4349_; lean_object* v___y_4350_; uint8_t v___y_4351_; 
v_ctors_4349_ = lean_ctor_get(v___y_4347_, 4);
lean_inc(v_ctors_4349_);
lean_dec(v___y_4347_);
{
struct lean_results_1 _res = l_List_forIn_x27_loop___at___00Lean_Elab_ComputedFields_setComputedFields_spec__0___redArg(v_ctors_4349_, v_b_4336_);
v___y_4350_ = _res.v0;
v___y_4351_ = _res.v1;
}
lean_dec(v_ctors_4349_);
if (v___y_4351_ == 0)
{
size_t v_sz_4352_; size_t v___x_4353_; lean_object* v___y_4354_; uint8_t v___y_4355_; 
v_sz_4352_ = lean_array_size(v_snd_4346_);
v___x_4353_ = ((size_t)0ULL);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_ComputedFields_setComputedFields_spec__1___redArg(v_snd_4346_, v_sz_4352_, v___x_4353_, v___y_4350_, v___y_4340_);
v___y_4354_ = _res.v0;
v___y_4355_ = _res.v1;
}
if (v___y_4355_ == 0)
{
size_t v___x_4356_; size_t v___x_4357_; 
v___x_4356_ = ((size_t)1ULL);
v___x_4357_ = lean_usize_add(v_i_4335_, v___x_4356_);
v_i_4335_ = v___x_4357_;
v_b_4336_ = v___y_4354_;
goto _start;
}
else
{
struct lean_results_1 _res = {v___y_4354_, v___y_4355_};
return _res;
}
}
else
{
struct lean_results_1 _res = {v___y_4350_, v___y_4351_};
return _res;
}
}
else
{
uint8_t v_tag_4360_; 
lean_dec_ref(v_b_4336_);
v_tag_4360_ = 1;
struct lean_results_1 _res = {v___y_4347_, v_tag_4360_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_ComputedFields_setComputedFields_spec__7___boxed(lean_object* v_as_4361_, lean_object* v_sz_4362_, lean_object* v_i_4363_, lean_object* v_b_4364_, lean_object* v___y_4365_, lean_object* v___y_4366_, lean_object* v___y_4367_, lean_object* v___y_4368_, lean_object* v___y_4369_){
_start:
{
size_t v_sz_boxed_4370_; size_t v_i_boxed_4371_; lean_object* v_res_4372_; 
v_sz_boxed_4370_ = lean_unbox_usize(v_sz_4362_);
lean_dec(v_sz_4362_);
v_i_boxed_4371_ = lean_unbox_usize(v_i_4363_);
lean_dec(v_i_4363_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_ComputedFields_setComputedFields_spec__7(v_as_4361_, v_sz_boxed_4370_, v_i_boxed_4371_, v_b_4364_, v___y_4365_, v___y_4366_, v___y_4367_, v___y_4368_);
v_res_4372_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4372_, 0, _res.v0);
}
lean_dec(v___y_4368_);
lean_dec_ref(v___y_4367_);
lean_dec(v___y_4366_);
lean_dec_ref(v___y_4365_);
lean_dec_ref(v_as_4361_);
return v_res_4372_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_ComputedFields_setComputedFields(lean_object* v_computedFields_4375_, lean_object* v_a_4376_, lean_object* v_a_4377_, lean_object* v_a_4378_, lean_object* v_a_4379_){
_start:
{
lean_object* v___x_4381_; size_t v_sz_4382_; size_t v___x_4383_; lean_object* v___y_4384_; uint8_t v___y_4385_; 
v___x_4381_ = lean_box(0);
v_sz_4382_ = lean_array_size(v_computedFields_4375_);
v___x_4383_ = ((size_t)0ULL);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_ComputedFields_setComputedFields_spec__5(v_computedFields_4375_, v_sz_4382_, v___x_4383_, v___x_4381_, v_a_4376_, v_a_4377_, v_a_4378_, v_a_4379_);
v___y_4384_ = _res.v0;
v___y_4385_ = _res.v1;
}
if (v___y_4385_ == 0)
{
lean_object* v___x_4386_; lean_object* v___x_4387_; lean_object* v___y_4388_; uint8_t v___y_4389_; 
lean_dec(v___y_4384_);
lean_inc_ref(v_computedFields_4375_);
v___x_4386_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_ComputedFields_setComputedFields_spec__6(v_sz_4382_, v___x_4383_, v_computedFields_4375_);
v___x_4387_ = ((lean_object*)(l_Lean_Elab_ComputedFields_setComputedFields___closed__0));
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_ComputedFields_setComputedFields_spec__7(v_computedFields_4375_, v_sz_4382_, v___x_4383_, v___x_4387_, v_a_4376_, v_a_4377_, v_a_4378_, v_a_4379_);
v___y_4388_ = _res.v0;
v___y_4389_ = _res.v1;
}
lean_dec_ref(v_computedFields_4375_);
if (v___y_4389_ == 0)
{
lean_object* v___x_4390_; size_t v_sz_4391_; lean_object* v___y_4392_; uint8_t v___y_4393_; 
lean_inc_ref(v___x_4386_);
v___x_4390_ = l_Array_append___redArg(v___x_4386_, v___y_4388_);
v_sz_4391_ = lean_array_size(v___x_4390_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_ComputedFields_setComputedFields_spec__8(v___x_4390_, v_sz_4391_, v___x_4383_, v___x_4381_, v_a_4376_, v_a_4377_, v_a_4378_, v_a_4379_);
v___y_4392_ = _res.v0;
v___y_4393_ = _res.v1;
}
lean_dec_ref(v___x_4390_);
if (v___y_4393_ == 0)
{
uint8_t v___x_4394_; lean_object* v___y_4395_; uint8_t v___y_4396_; 
lean_dec(v___y_4392_);
v___x_4394_ = 1;
{
struct lean_results_1 _res = l_Lean_compileDecls(v___x_4386_, v___x_4394_, v_a_4378_, v_a_4379_);
v___y_4395_ = _res.v0;
v___y_4396_ = _res.v1;
}
if (v___y_4396_ == 0)
{
lean_dec(v___y_4395_);
return l_Lean_compileDecls(v___y_4388_, v___x_4394_, v_a_4378_, v_a_4379_);
}
else
{
lean_dec(v___y_4388_);
struct lean_results_1 _res = {v___y_4395_, v___y_4396_};
return _res;
}
}
else
{
lean_dec(v___y_4388_);
lean_dec_ref(v___x_4386_);
struct lean_results_1 _res = {v___y_4392_, v___y_4393_};
return _res;
}
}
else
{
uint8_t v_tag_4399_; 
lean_dec_ref(v___x_4386_);
v_tag_4399_ = 1;
struct lean_results_1 _res = {v___y_4388_, v_tag_4399_};
return _res;
}
}
else
{
lean_dec_ref(v_computedFields_4375_);
struct lean_results_1 _res = {v___y_4384_, v___y_4385_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_ComputedFields_setComputedFields___boxed(lean_object* v_computedFields_4400_, lean_object* v_a_4401_, lean_object* v_a_4402_, lean_object* v_a_4403_, lean_object* v_a_4404_, lean_object* v_a_4405_){
_start:
{
lean_object* v_res_4406_; 
{
struct lean_results_1 _res = l_Lean_Elab_ComputedFields_setComputedFields(v_computedFields_4400_, v_a_4401_, v_a_4402_, v_a_4403_, v_a_4404_);
v_res_4406_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4406_, 0, _res.v0);
}
lean_dec(v_a_4404_);
lean_dec_ref(v_a_4403_);
lean_dec(v_a_4402_);
lean_dec_ref(v_a_4401_);
return v_res_4406_;
}
}
LEAN_EXPORT struct lean_results_1 l_List_forIn_x27_loop___at___00Lean_Elab_ComputedFields_setComputedFields_spec__0(lean_object* v_as_4407_, lean_object* v_as_x27_4408_, lean_object* v_b_4409_, lean_object* v_a_4410_, lean_object* v___y_4411_, lean_object* v___y_4412_, lean_object* v___y_4413_, lean_object* v___y_4414_){
_start:
{
return l_List_forIn_x27_loop___at___00Lean_Elab_ComputedFields_setComputedFields_spec__0___redArg(v_as_x27_4408_, v_b_4409_);
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00Lean_Elab_ComputedFields_setComputedFields_spec__0___boxed(lean_object* v_as_4418_, lean_object* v_as_x27_4419_, lean_object* v_b_4420_, lean_object* v_a_4421_, lean_object* v___y_4422_, lean_object* v___y_4423_, lean_object* v___y_4424_, lean_object* v___y_4425_, lean_object* v___y_4426_){
_start:
{
lean_object* v_res_4427_; 
{
struct lean_results_1 _res = l_List_forIn_x27_loop___at___00Lean_Elab_ComputedFields_setComputedFields_spec__0(v_as_4418_, v_as_x27_4419_, v_b_4420_, v_a_4421_, v___y_4422_, v___y_4423_, v___y_4424_, v___y_4425_);
v_res_4427_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4427_, 0, _res.v0);
}
lean_dec(v___y_4425_);
lean_dec_ref(v___y_4424_);
lean_dec(v___y_4423_);
lean_dec_ref(v___y_4422_);
lean_dec(v_as_x27_4419_);
lean_dec(v_as_4418_);
return v_res_4427_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_ComputedFields_setComputedFields_spec__1(lean_object* v_as_4428_, size_t v_sz_4429_, size_t v_i_4430_, lean_object* v_b_4431_, lean_object* v___y_4432_, lean_object* v___y_4433_, lean_object* v___y_4434_, lean_object* v___y_4435_){
_start:
{
return l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_ComputedFields_setComputedFields_spec__1___redArg(v_as_4428_, v_sz_4429_, v_i_4430_, v_b_4431_, v___y_4435_);
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_ComputedFields_setComputedFields_spec__1___boxed(lean_object* v_as_4439_, lean_object* v_sz_4440_, lean_object* v_i_4441_, lean_object* v_b_4442_, lean_object* v___y_4443_, lean_object* v___y_4444_, lean_object* v___y_4445_, lean_object* v___y_4446_, lean_object* v___y_4447_){
_start:
{
size_t v_sz_boxed_4448_; size_t v_i_boxed_4449_; lean_object* v_res_4450_; 
v_sz_boxed_4448_ = lean_unbox_usize(v_sz_4440_);
lean_dec(v_sz_4440_);
v_i_boxed_4449_ = lean_unbox_usize(v_i_4441_);
lean_dec(v_i_4441_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_ComputedFields_setComputedFields_spec__1(v_as_4439_, v_sz_boxed_4448_, v_i_boxed_4449_, v_b_4442_, v___y_4443_, v___y_4444_, v___y_4445_, v___y_4446_);
v_res_4450_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4450_, 0, _res.v0);
}
lean_dec(v___y_4446_);
lean_dec_ref(v___y_4445_);
lean_dec(v___y_4444_);
lean_dec_ref(v___y_4443_);
lean_dec_ref(v_as_4439_);
return v_res_4450_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00Lean_Elab_ComputedFields_setComputedFields_spec__2_spec__2(lean_object* v_00_u03b1_4451_, lean_object* v_attrName_4452_, lean_object* v_declName_4453_, lean_object* v_asyncPrefix_x3f_4454_, lean_object* v___y_4455_, lean_object* v___y_4456_, lean_object* v___y_4457_, lean_object* v___y_4458_){
_start:
{
return l_Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00Lean_Elab_ComputedFields_setComputedFields_spec__2_spec__2___redArg(v_attrName_4452_, v_declName_4453_, v_asyncPrefix_x3f_4454_, v___y_4455_, v___y_4456_, v___y_4457_, v___y_4458_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00Lean_Elab_ComputedFields_setComputedFields_spec__2_spec__2___boxed(lean_object* v_00_u03b1_4462_, lean_object* v_attrName_4463_, lean_object* v_declName_4464_, lean_object* v_asyncPrefix_x3f_4465_, lean_object* v___y_4466_, lean_object* v___y_4467_, lean_object* v___y_4468_, lean_object* v___y_4469_, lean_object* v___y_4470_){
_start:
{
lean_object* v_res_4471_; 
{
struct lean_results_1 _res = l_Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00Lean_Elab_ComputedFields_setComputedFields_spec__2_spec__2(v_00_u03b1_4462_, v_attrName_4463_, v_declName_4464_, v_asyncPrefix_x3f_4465_, v___y_4466_, v___y_4467_, v___y_4468_, v___y_4469_);
v_res_4471_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4471_, 0, _res.v0);
}
lean_dec(v___y_4469_);
lean_dec_ref(v___y_4468_);
lean_dec(v___y_4467_);
lean_dec_ref(v___y_4466_);
return v_res_4471_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwAttrDeclInImportedModule___at___00Lean_TagAttribute_setTag___at___00Lean_Elab_ComputedFields_setComputedFields_spec__2_spec__3(lean_object* v_00_u03b1_4472_, lean_object* v_attrName_4473_, lean_object* v_declName_4474_, lean_object* v___y_4475_, lean_object* v___y_4476_, lean_object* v___y_4477_, lean_object* v___y_4478_){
_start:
{
return l_Lean_throwAttrDeclInImportedModule___at___00Lean_TagAttribute_setTag___at___00Lean_Elab_ComputedFields_setComputedFields_spec__2_spec__3___redArg(v_attrName_4473_, v_declName_4474_, v___y_4475_, v___y_4476_, v___y_4477_, v___y_4478_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwAttrDeclInImportedModule___at___00Lean_TagAttribute_setTag___at___00Lean_Elab_ComputedFields_setComputedFields_spec__2_spec__3___boxed(lean_object* v_00_u03b1_4482_, lean_object* v_attrName_4483_, lean_object* v_declName_4484_, lean_object* v___y_4485_, lean_object* v___y_4486_, lean_object* v___y_4487_, lean_object* v___y_4488_, lean_object* v___y_4489_){
_start:
{
lean_object* v_res_4490_; 
{
struct lean_results_1 _res = l_Lean_throwAttrDeclInImportedModule___at___00Lean_TagAttribute_setTag___at___00Lean_Elab_ComputedFields_setComputedFields_spec__2_spec__3(v_00_u03b1_4482_, v_attrName_4483_, v_declName_4484_, v___y_4485_, v___y_4486_, v___y_4487_, v___y_4488_);
v_res_4490_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4490_, 0, _res.v0);
}
lean_dec(v___y_4488_);
lean_dec_ref(v___y_4487_);
lean_dec(v___y_4486_);
lean_dec_ref(v___y_4485_);
return v_res_4490_;
}
}
lean_object* runtime_initialize_Lean_Meta_Constructions_CasesOn(uint8_t builtin);
lean_object* runtime_initialize_Lean_Compiler_ImplementedByAttr(uint8_t builtin);
lean_object* runtime_initialize_Lean_Compiler_Specialize(uint8_t builtin);
lean_object* runtime_initialize_Lean_Compiler_LCNF_ToImpureType(uint8_t builtin);
lean_object* runtime_initialize_Lean_Elab_PreDefinition_WF_Eqns(uint8_t builtin);
lean_object* runtime_initialize_Lean_Compiler_ExternAttr(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lean_Elab_ComputedFields(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Lean_Meta_Constructions_CasesOn(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Compiler_ImplementedByAttr(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Compiler_Specialize(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Compiler_LCNF_ToImpureType(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Elab_PreDefinition_WF_Eqns(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Compiler_ExternAttr(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Elab_ComputedFields_0__Lean_Elab_ComputedFields_initFn_00___x40_Lean_Elab_ComputedFields_4242877025____hygCtx___hyg_2____boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
l_Lean_Elab_ComputedFields_computedFieldAttr = lean_io_result_get_value(res);
lean_mark_persistent(l_Lean_Elab_ComputedFields_computedFieldAttr);
lean_dec_ref(res);
res = l___private_Lean_Elab_ComputedFields_0__Lean_Elab_ComputedFields_computedFieldAttr___regBuiltin_Lean_Elab_ComputedFields_computedFieldAttr_docString__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Elab_ComputedFields_0__Lean_Elab_ComputedFields_computedFieldAttr___regBuiltin_Lean_Elab_ComputedFields_computedFieldAttr_declRange__3___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lean_Elab_ComputedFields(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Lean_Meta_Constructions_CasesOn(uint8_t builtin);
lean_object* initialize_Lean_Compiler_ImplementedByAttr(uint8_t builtin);
lean_object* initialize_Lean_Compiler_Specialize(uint8_t builtin);
lean_object* initialize_Lean_Compiler_LCNF_ToImpureType(uint8_t builtin);
lean_object* initialize_Lean_Elab_PreDefinition_WF_Eqns(uint8_t builtin);
lean_object* initialize_Lean_Compiler_ExternAttr(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lean_Elab_ComputedFields(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Lean_Meta_Constructions_CasesOn(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Compiler_ImplementedByAttr(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Compiler_Specialize(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Compiler_LCNF_ToImpureType(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Elab_PreDefinition_WF_Eqns(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Compiler_ExternAttr(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Elab_ComputedFields(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lean_Elab_ComputedFields(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lean_Elab_ComputedFields(builtin);
}
#ifdef __cplusplus
}
#endif
