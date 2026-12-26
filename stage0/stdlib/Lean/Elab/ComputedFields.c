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
lean_object* l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalDeclImp(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr1(lean_object*);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
lean_object* l_Lean_Meta_mkAppOptM(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_panic_fn_borrowed(lean_object*, lean_object*);
lean_object* lean_st_ref_get(lean_object*);
lean_object* l_Lean_Environment_setRecordingDeps(lean_object*, uint8_t);
lean_object* l_Lean_stringToMessageData(lean_object*);
lean_object* l___private_Lean_Meta_Basic_0__Lean_Meta_forallTelescopeReducingAuxAux(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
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
lean_object* l_Lean_Compiler_LCNF_ctorHasRelevantField(lean_object*, lean_object*, lean_object*);
lean_object* l_Array_append___redArg(lean_object*, lean_object*);
lean_object* l_Lean_Meta_mkLambdaFVars(lean_object*, lean_object*, uint8_t, uint8_t, uint8_t, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_mkAppN(lean_object*, lean_object*);
lean_object* l_Lean_Expr_getAppFn(lean_object*);
lean_object* l_Lean_Expr_constName_x21(lean_object*);
lean_object* l_Lean_Meta_instInhabitedMetaM___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_FVarId_getDecl___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_addZetaDeltaFVarId___redArg(lean_object*, lean_object*);
uint8_t l_Lean_LocalDecl_isImplementationDetail(lean_object*);
lean_object* l_Lean_Meta_Context_config(lean_object*);
uint8_t l___private_Lean_Data_Name_0__Lean_Name_quickCmpImpl(lean_object*, lean_object*);
lean_object* l_Lean_MetavarContext_getExprAssignmentCore_x3f(lean_object*, lean_object*);
lean_object* l___private_Lean_Meta_WHNF_0__Lean_Meta_whnfCore_go(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_Expr_occurs(lean_object*, lean_object*);
lean_object* l_Lean_Meta_unfoldDefinition_x3f(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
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
lean_object* l_Lean_Meta_unfoldDefinition(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_infer_type(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Environment_header(lean_object*);
lean_object* lean_st_ref_take(lean_object*);
lean_object* l_Lean_Environment_setExporting(lean_object*, uint8_t);
lean_object* lean_st_ref_put(lean_object*, lean_object*);
lean_object* l_Lean_Name_append(lean_object*, lean_object*);
lean_object* l_Lean_Compiler_setImplementedBy(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_MessageData_ofFormat(lean_object*);
lean_object* l_Lean_Meta_mkForallFVars(lean_object*, lean_object*, uint8_t, uint8_t, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_mkCasesOnName(lean_object*);
lean_object* l_Lean_addDecl(lean_object*, uint8_t, lean_object*, lean_object*);
lean_object* l_Lean_Compiler_getInlineAttribute_x3f(lean_object*, lean_object*);
lean_object* l_Lean_Meta_setInlineAttribute(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_compileDecls(lean_object*, uint8_t, lean_object*, lean_object*);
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
lean_object* l_Lean_addBuiltinDocString(lean_object*, lean_object*);
lean_object* l___private_Lean_Meta_Basic_0__Lean_Meta_withLetDeclImp(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_array_get_borrowed(lean_object*, lean_object*, lean_object*);
lean_object* lean_array_fget_borrowed(lean_object*, lean_object*);
lean_object* l_List_reverse___redArg(lean_object*);
lean_object* l_Lean_mkLevelParam(lean_object*);
uint8_t lean_nat_dec_le(lean_object*, lean_object*);
lean_object* l_Lean_Meta_mkAppM(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Name_updatePrefix(lean_object*, lean_object*);
size_t lean_usize_of_nat(lean_object*);
uint8_t lean_usize_dec_eq(size_t, size_t);
lean_object* l_Lean_Expr_fvarId_x21(lean_object*);
uint8_t l_Lean_Expr_containsFVar(lean_object*, lean_object*);
lean_object* l_Lean_MessageData_ofExpr(lean_object*);
lean_object* l_Lean_indentExpr(lean_object*);
lean_object* l_ReaderT_instMonad___redArg(lean_object*);
lean_object* l_Lean_mkCasesOn(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_instantiateForall(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_Compiler_hasSpecializeAttribute(lean_object*, lean_object*);
uint8_t l_Lean_Compiler_hasMacroInlineAttribute(lean_object*, lean_object*);
lean_object* l___private_Lean_Environment_0__Lean_EnvExtension_modifyStateCore(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t);
lean_object* l___private_Lean_Environment_0__Lean_EnvExtension_panicUnloggedWrite(lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_EnvExtension_asyncMayModify___redArg(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Environment_asyncPrefix_x3f(lean_object*);
extern lean_object* l_Lean_MessageData_nil;
lean_object* l_Lean_Environment_getModuleIdxFor_x3f(lean_object*, lean_object*);
lean_object* l_Lean_addBuiltinDeclarationRanges(lean_object*, lean_object*);
extern lean_object* l_Lean_Compiler_nospecializeAttr;
lean_object* l_Lean_registerTagAttribute(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, uint8_t);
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
LEAN_EXPORT lean_object* l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Elab_ComputedFields_0__Lean_Elab_ComputedFields_initFn_00___x40_Lean_Elab_ComputedFields_4242877025____hygCtx___hyg_2__spec__0_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Elab_ComputedFields_0__Lean_Elab_ComputedFields_initFn_00___x40_Lean_Elab_ComputedFields_4242877025____hygCtx___hyg_2__spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00__private_Lean_Elab_ComputedFields_0__Lean_Elab_ComputedFields_initFn_00___x40_Lean_Elab_ComputedFields_4242877025____hygCtx___hyg_2__spec__0___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00__private_Lean_Elab_ComputedFields_0__Lean_Elab_ComputedFields_initFn_00___x40_Lean_Elab_ComputedFields_4242877025____hygCtx___hyg_2__spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Elab_ComputedFields_0__Lean_Elab_ComputedFields_initFn___lam__0___closed__0_00___x40_Lean_Elab_ComputedFields_4242877025____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 84, .m_capacity = 84, .m_length = 83, .m_data = "The `[computed_field]` attribute can only be used in the with-block of an inductive"};
static const lean_object* l___private_Lean_Elab_ComputedFields_0__Lean_Elab_ComputedFields_initFn___lam__0___closed__0_00___x40_Lean_Elab_ComputedFields_4242877025____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Elab_ComputedFields_0__Lean_Elab_ComputedFields_initFn___lam__0___closed__0_00___x40_Lean_Elab_ComputedFields_4242877025____hygCtx___hyg_2__value;
static lean_once_cell_t l___private_Lean_Elab_ComputedFields_0__Lean_Elab_ComputedFields_initFn___lam__0___closed__1_00___x40_Lean_Elab_ComputedFields_4242877025____hygCtx___hyg_2__once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Elab_ComputedFields_0__Lean_Elab_ComputedFields_initFn___lam__0___closed__1_00___x40_Lean_Elab_ComputedFields_4242877025____hygCtx___hyg_2_;
static const lean_string_object l___private_Lean_Elab_ComputedFields_0__Lean_Elab_ComputedFields_initFn___lam__0___closed__2_00___x40_Lean_Elab_ComputedFields_4242877025____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 26, .m_capacity = 26, .m_length = 25, .m_data = "elaboratingComputedFields"};
static const lean_object* l___private_Lean_Elab_ComputedFields_0__Lean_Elab_ComputedFields_initFn___lam__0___closed__2_00___x40_Lean_Elab_ComputedFields_4242877025____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Elab_ComputedFields_0__Lean_Elab_ComputedFields_initFn___lam__0___closed__2_00___x40_Lean_Elab_ComputedFields_4242877025____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Elab_ComputedFields_0__Lean_Elab_ComputedFields_initFn___lam__0___closed__3_00___x40_Lean_Elab_ComputedFields_4242877025____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Elab_ComputedFields_0__Lean_Elab_ComputedFields_initFn___lam__0___closed__2_00___x40_Lean_Elab_ComputedFields_4242877025____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(43, 7, 196, 5, 246, 241, 200, 84)}};
static const lean_object* l___private_Lean_Elab_ComputedFields_0__Lean_Elab_ComputedFields_initFn___lam__0___closed__3_00___x40_Lean_Elab_ComputedFields_4242877025____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Elab_ComputedFields_0__Lean_Elab_ComputedFields_initFn___lam__0___closed__3_00___x40_Lean_Elab_ComputedFields_4242877025____hygCtx___hyg_2__value;
LEAN_EXPORT lean_object* l___private_Lean_Elab_ComputedFields_0__Lean_Elab_ComputedFields_initFn___lam__0_00___x40_Lean_Elab_ComputedFields_4242877025____hygCtx___hyg_2_(lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l___private_Lean_Elab_ComputedFields_0__Lean_Elab_ComputedFields_initFn_00___x40_Lean_Elab_ComputedFields_4242877025____hygCtx___hyg_2_();
LEAN_EXPORT lean_object* l___private_Lean_Elab_ComputedFields_0__Lean_Elab_ComputedFields_initFn_00___x40_Lean_Elab_ComputedFields_4242877025____hygCtx___hyg_2____boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00__private_Lean_Elab_ComputedFields_0__Lean_Elab_ComputedFields_initFn_00___x40_Lean_Elab_ComputedFields_4242877025____hygCtx___hyg_2__spec__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00__private_Lean_Elab_ComputedFields_0__Lean_Elab_ComputedFields_initFn_00___x40_Lean_Elab_ComputedFields_4242877025____hygCtx___hyg_2__spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_ComputedFields_computedFieldAttr;
static const lean_string_object l___private_Lean_Elab_ComputedFields_0__Lean_Elab_ComputedFields_computedFieldAttr___regBuiltin_Lean_Elab_ComputedFields_computedFieldAttr_docString__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 537, .m_capacity = 537, .m_length = 528, .m_data = "Marks a function as a computed field of an inductive.\n\nComputed fields are specified in the with-block of an inductive type declaration. They can be used\nto allow certain values to be computed only once at the time of construction and then later be\naccessed immediately.\n\nExample:\n```\ninductive NatList where\n  | nil\n  | cons : Nat → NatList → NatList\nwith\n  @[computed_field] sum : NatList → Nat\n  | .nil => 0\n  | .cons x l => x + l.sum\n  @[computed_field] length : NatList → Nat\n  | .nil => 0\n  | .cons _ l => l.length + 1\n```"};
static const lean_object* l___private_Lean_Elab_ComputedFields_0__Lean_Elab_ComputedFields_computedFieldAttr___regBuiltin_Lean_Elab_ComputedFields_computedFieldAttr_docString__1___closed__0 = (const lean_object*)&l___private_Lean_Elab_ComputedFields_0__Lean_Elab_ComputedFields_computedFieldAttr___regBuiltin_Lean_Elab_ComputedFields_computedFieldAttr_docString__1___closed__0_value;
LEAN_EXPORT lean_object* l___private_Lean_Elab_ComputedFields_0__Lean_Elab_ComputedFields_computedFieldAttr___regBuiltin_Lean_Elab_ComputedFields_computedFieldAttr_docString__1();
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
LEAN_EXPORT lean_object* l___private_Lean_Elab_ComputedFields_0__Lean_Elab_ComputedFields_computedFieldAttr___regBuiltin_Lean_Elab_ComputedFields_computedFieldAttr_declRange__3();
LEAN_EXPORT lean_object* l___private_Lean_Elab_ComputedFields_0__Lean_Elab_ComputedFields_computedFieldAttr___regBuiltin_Lean_Elab_ComputedFields_computedFieldAttr_declRange__3___boxed(lean_object*);
static const lean_string_object l_Lean_Elab_ComputedFields_mkUnsafeCastTo___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "unsafeCast"};
static const lean_object* l_Lean_Elab_ComputedFields_mkUnsafeCastTo___closed__0 = (const lean_object*)&l_Lean_Elab_ComputedFields_mkUnsafeCastTo___closed__0_value;
static const lean_ctor_object l_Lean_Elab_ComputedFields_mkUnsafeCastTo___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Elab_ComputedFields_mkUnsafeCastTo___closed__0_value),LEAN_SCALAR_PTR_LITERAL(190, 168, 242, 108, 36, 6, 114, 127)}};
static const lean_object* l_Lean_Elab_ComputedFields_mkUnsafeCastTo___closed__1 = (const lean_object*)&l_Lean_Elab_ComputedFields_mkUnsafeCastTo___closed__1_value;
static lean_once_cell_t l_Lean_Elab_ComputedFields_mkUnsafeCastTo___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_ComputedFields_mkUnsafeCastTo___closed__2;
LEAN_EXPORT lean_object* l_Lean_Elab_ComputedFields_mkUnsafeCastTo(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_ComputedFields_mkUnsafeCastTo___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_panic___at___00Lean_getConstInfoCtor___at___00Lean_Elab_ComputedFields_isScalarField_spec__0_spec__0___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_panic___at___00Lean_getConstInfoCtor___at___00Lean_Elab_ComputedFields_isScalarField_spec__0_spec__0___closed__0;
static const lean_closure_object l_panic___at___00Lean_getConstInfoCtor___at___00Lean_Elab_ComputedFields_isScalarField_spec__0_spec__0___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Core_instMonadCoreM___lam__0___boxed, .m_arity = 5, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_panic___at___00Lean_getConstInfoCtor___at___00Lean_Elab_ComputedFields_isScalarField_spec__0_spec__0___closed__1 = (const lean_object*)&l_panic___at___00Lean_getConstInfoCtor___at___00Lean_Elab_ComputedFields_isScalarField_spec__0_spec__0___closed__1_value;
static const lean_closure_object l_panic___at___00Lean_getConstInfoCtor___at___00Lean_Elab_ComputedFields_isScalarField_spec__0_spec__0___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Core_instMonadCoreM___lam__1___boxed, .m_arity = 7, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_panic___at___00Lean_getConstInfoCtor___at___00Lean_Elab_ComputedFields_isScalarField_spec__0_spec__0___closed__2 = (const lean_object*)&l_panic___at___00Lean_getConstInfoCtor___at___00Lean_Elab_ComputedFields_isScalarField_spec__0_spec__0___closed__2_value;
LEAN_EXPORT lean_object* l_panic___at___00Lean_getConstInfoCtor___at___00Lean_Elab_ComputedFields_isScalarField_spec__0_spec__0(lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l_Lean_getConstInfoCtor___at___00Lean_Elab_ComputedFields_isScalarField_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_getConstInfoCtor___at___00Lean_Elab_ComputedFields_isScalarField_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_ComputedFields_isScalarField(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_ComputedFields_isScalarField___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_Elab_ComputedFields_getComputedFieldValue_spec__1_spec__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_Elab_ComputedFields_getComputedFieldValue_spec__1_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Elab_ComputedFields_getComputedFieldValue_spec__1___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Elab_ComputedFields_getComputedFieldValue_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_Meta_whnfEasyCases___at___00Lean_Meta_whnfHeadPred___at___00Lean_Elab_ComputedFields_getComputedFieldValue_spec__0_spec__0_spec__3___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_Meta_whnfEasyCases___at___00Lean_Meta_whnfHeadPred___at___00Lean_Elab_ComputedFields_getComputedFieldValue_spec__0_spec__0_spec__3___redArg___boxed(lean_object*, lean_object*);
static const lean_closure_object l_panic___at___00Lean_Meta_whnfEasyCases___at___00Lean_Meta_whnfHeadPred___at___00Lean_Elab_ComputedFields_getComputedFieldValue_spec__0_spec__0_spec__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Meta_instInhabitedMetaM___redArg___lam__0___boxed, .m_arity = 5, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_panic___at___00Lean_Meta_whnfEasyCases___at___00Lean_Meta_whnfHeadPred___at___00Lean_Elab_ComputedFields_getComputedFieldValue_spec__0_spec__0_spec__1___closed__0 = (const lean_object*)&l_panic___at___00Lean_Meta_whnfEasyCases___at___00Lean_Meta_whnfHeadPred___at___00Lean_Elab_ComputedFields_getComputedFieldValue_spec__0_spec__0_spec__1___closed__0_value;
LEAN_EXPORT lean_object* l_panic___at___00Lean_Meta_whnfEasyCases___at___00Lean_Meta_whnfHeadPred___at___00Lean_Elab_ComputedFields_getComputedFieldValue_spec__0_spec__0_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_panic___at___00Lean_Meta_whnfEasyCases___at___00Lean_Meta_whnfHeadPred___at___00Lean_Elab_ComputedFields_getComputedFieldValue_spec__0_spec__0_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_getExprMVarAssignment_x3f___at___00Lean_Meta_whnfEasyCases___at___00Lean_Meta_whnfHeadPred___at___00Lean_Elab_ComputedFields_getComputedFieldValue_spec__0_spec__0_spec__4___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_getExprMVarAssignment_x3f___at___00Lean_Meta_whnfEasyCases___at___00Lean_Meta_whnfHeadPred___at___00Lean_Elab_ComputedFields_getComputedFieldValue_spec__0_spec__0_spec__4___redArg___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Meta_whnfEasyCases___at___00Lean_Meta_whnfEasyCases___at___00Lean_Meta_whnfHeadPred___at___00Lean_Elab_ComputedFields_getComputedFieldValue_spec__0_spec__0_spec__2___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 25, .m_capacity = 25, .m_length = 24, .m_data = "loose bvar in expression"};
static const lean_object* l_Lean_Meta_whnfEasyCases___at___00Lean_Meta_whnfEasyCases___at___00Lean_Meta_whnfHeadPred___at___00Lean_Elab_ComputedFields_getComputedFieldValue_spec__0_spec__0_spec__2___closed__2 = (const lean_object*)&l_Lean_Meta_whnfEasyCases___at___00Lean_Meta_whnfEasyCases___at___00Lean_Meta_whnfHeadPred___at___00Lean_Elab_ComputedFields_getComputedFieldValue_spec__0_spec__0_spec__2___closed__2_value;
static const lean_string_object l_Lean_Meta_whnfEasyCases___at___00Lean_Meta_whnfEasyCases___at___00Lean_Meta_whnfHeadPred___at___00Lean_Elab_ComputedFields_getComputedFieldValue_spec__0_spec__0_spec__2___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 24, .m_capacity = 24, .m_length = 23, .m_data = "Lean.Meta.whnfEasyCases"};
static const lean_object* l_Lean_Meta_whnfEasyCases___at___00Lean_Meta_whnfEasyCases___at___00Lean_Meta_whnfHeadPred___at___00Lean_Elab_ComputedFields_getComputedFieldValue_spec__0_spec__0_spec__2___closed__1 = (const lean_object*)&l_Lean_Meta_whnfEasyCases___at___00Lean_Meta_whnfEasyCases___at___00Lean_Meta_whnfHeadPred___at___00Lean_Elab_ComputedFields_getComputedFieldValue_spec__0_spec__0_spec__2___closed__1_value;
static const lean_string_object l_Lean_Meta_whnfEasyCases___at___00Lean_Meta_whnfEasyCases___at___00Lean_Meta_whnfHeadPred___at___00Lean_Elab_ComputedFields_getComputedFieldValue_spec__0_spec__0_spec__2___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 15, .m_capacity = 15, .m_length = 14, .m_data = "Lean.Meta.WHNF"};
static const lean_object* l_Lean_Meta_whnfEasyCases___at___00Lean_Meta_whnfEasyCases___at___00Lean_Meta_whnfHeadPred___at___00Lean_Elab_ComputedFields_getComputedFieldValue_spec__0_spec__0_spec__2___closed__0 = (const lean_object*)&l_Lean_Meta_whnfEasyCases___at___00Lean_Meta_whnfEasyCases___at___00Lean_Meta_whnfHeadPred___at___00Lean_Elab_ComputedFields_getComputedFieldValue_spec__0_spec__0_spec__2___closed__0_value;
static lean_once_cell_t l_Lean_Meta_whnfEasyCases___at___00Lean_Meta_whnfEasyCases___at___00Lean_Meta_whnfHeadPred___at___00Lean_Elab_ComputedFields_getComputedFieldValue_spec__0_spec__0_spec__2___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_whnfEasyCases___at___00Lean_Meta_whnfEasyCases___at___00Lean_Meta_whnfHeadPred___at___00Lean_Elab_ComputedFields_getComputedFieldValue_spec__0_spec__0_spec__2___closed__3;
LEAN_EXPORT lean_object* l_Lean_Meta_whnfEasyCases___at___00Lean_Meta_whnfEasyCases___at___00Lean_Meta_whnfHeadPred___at___00Lean_Elab_ComputedFields_getComputedFieldValue_spec__0_spec__0_spec__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_whnfEasyCases___at___00Lean_Meta_whnfHeadPred___at___00Lean_Elab_ComputedFields_getComputedFieldValue_spec__0_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_whnfHeadPred___at___00Lean_Elab_ComputedFields_getComputedFieldValue_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_whnfHeadPred___at___00Lean_Elab_ComputedFields_getComputedFieldValue_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_whnfEasyCases___at___00Lean_Meta_whnfEasyCases___at___00Lean_Meta_whnfHeadPred___at___00Lean_Elab_ComputedFields_getComputedFieldValue_spec__0_spec__0_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_whnfEasyCases___at___00Lean_Meta_whnfHeadPred___at___00Lean_Elab_ComputedFields_getComputedFieldValue_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_getConstInfoInduct___at___00Lean_Elab_ComputedFields_getComputedFieldValue_spec__3___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 27, .m_capacity = 27, .m_length = 26, .m_data = "` is not an inductive type"};
static const lean_object* l_Lean_getConstInfoInduct___at___00Lean_Elab_ComputedFields_getComputedFieldValue_spec__3___closed__0 = (const lean_object*)&l_Lean_getConstInfoInduct___at___00Lean_Elab_ComputedFields_getComputedFieldValue_spec__3___closed__0_value;
static lean_once_cell_t l_Lean_getConstInfoInduct___at___00Lean_Elab_ComputedFields_getComputedFieldValue_spec__3___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_getConstInfoInduct___at___00Lean_Elab_ComputedFields_getComputedFieldValue_spec__3___closed__1;
LEAN_EXPORT lean_object* l_Lean_getConstInfoInduct___at___00Lean_Elab_ComputedFields_getComputedFieldValue_spec__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_getConstInfoInduct___at___00Lean_Elab_ComputedFields_getComputedFieldValue_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_panic___at___00Lean_getConstInfoCtor___at___00Lean_Elab_ComputedFields_getComputedFieldValue_spec__2_spec__4___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Meta_instMonadMetaM___lam__0___boxed, .m_arity = 7, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_panic___at___00Lean_getConstInfoCtor___at___00Lean_Elab_ComputedFields_getComputedFieldValue_spec__2_spec__4___closed__0 = (const lean_object*)&l_panic___at___00Lean_getConstInfoCtor___at___00Lean_Elab_ComputedFields_getComputedFieldValue_spec__2_spec__4___closed__0_value;
static const lean_closure_object l_panic___at___00Lean_getConstInfoCtor___at___00Lean_Elab_ComputedFields_getComputedFieldValue_spec__2_spec__4___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Meta_instMonadMetaM___lam__1___boxed, .m_arity = 9, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_panic___at___00Lean_getConstInfoCtor___at___00Lean_Elab_ComputedFields_getComputedFieldValue_spec__2_spec__4___closed__1 = (const lean_object*)&l_panic___at___00Lean_getConstInfoCtor___at___00Lean_Elab_ComputedFields_getComputedFieldValue_spec__2_spec__4___closed__1_value;
LEAN_EXPORT lean_object* l_panic___at___00Lean_getConstInfoCtor___at___00Lean_Elab_ComputedFields_getComputedFieldValue_spec__2_spec__4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_panic___at___00Lean_getConstInfoCtor___at___00Lean_Elab_ComputedFields_getComputedFieldValue_spec__2_spec__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_getConstInfoCtor___at___00Lean_Elab_ComputedFields_getComputedFieldValue_spec__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l_Lean_Elab_ComputedFields_getComputedFieldValue(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_ComputedFields_getComputedFieldValue___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Elab_ComputedFields_getComputedFieldValue_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Elab_ComputedFields_getComputedFieldValue_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_getExprMVarAssignment_x3f___at___00Lean_Meta_whnfEasyCases___at___00Lean_Meta_whnfHeadPred___at___00Lean_Elab_ComputedFields_getComputedFieldValue_spec__0_spec__0_spec__4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_getExprMVarAssignment_x3f___at___00Lean_Meta_whnfEasyCases___at___00Lean_Meta_whnfHeadPred___at___00Lean_Elab_ComputedFields_getComputedFieldValue_spec__0_spec__0_spec__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_Meta_whnfEasyCases___at___00Lean_Meta_whnfHeadPred___at___00Lean_Elab_ComputedFields_getComputedFieldValue_spec__0_spec__0_spec__3(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_Meta_whnfEasyCases___at___00Lean_Meta_whnfHeadPred___at___00Lean_Elab_ComputedFields_getComputedFieldValue_spec__0_spec__0_spec__3___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Elab_ComputedFields_validateComputedFields_spec__1___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_ComputedFields_validateComputedFields_spec__2(lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_ComputedFields_validateComputedFields_spec__3(lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_ComputedFields_validateComputedFields_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_ComputedFields_validateComputedFields(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_ComputedFields_validateComputedFields___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Elab_ComputedFields_validateComputedFields_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Elab_ComputedFields_validateComputedFields_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_forallTelescope___at___00Lean_Elab_ComputedFields_mkImplType_spec__0___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_forallTelescope___at___00Lean_Elab_ComputedFields_mkImplType_spec__0___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_forallTelescope___at___00Lean_Elab_ComputedFields_mkImplType_spec__0___redArg(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_forallTelescope___at___00Lean_Elab_ComputedFields_mkImplType_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_forallTelescope___at___00Lean_Elab_ComputedFields_mkImplType_spec__0(lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_forallTelescope___at___00Lean_Elab_ComputedFields_mkImplType_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_mapM_loop___at___00Lean_Elab_ComputedFields_mkImplType_spec__1___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_mapM_loop___at___00Lean_Elab_ComputedFields_mkImplType_spec__1___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_List_mapM_loop___at___00Lean_Elab_ComputedFields_mkImplType_spec__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "_impl"};
static const lean_object* l_List_mapM_loop___at___00Lean_Elab_ComputedFields_mkImplType_spec__1___closed__0 = (const lean_object*)&l_List_mapM_loop___at___00Lean_Elab_ComputedFields_mkImplType_spec__1___closed__0_value;
static const lean_ctor_object l_List_mapM_loop___at___00Lean_Elab_ComputedFields_mkImplType_spec__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_List_mapM_loop___at___00Lean_Elab_ComputedFields_mkImplType_spec__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(130, 78, 106, 49, 240, 167, 66, 80)}};
static const lean_object* l_List_mapM_loop___at___00Lean_Elab_ComputedFields_mkImplType_spec__1___closed__1 = (const lean_object*)&l_List_mapM_loop___at___00Lean_Elab_ComputedFields_mkImplType_spec__1___closed__1_value;
LEAN_EXPORT lean_object* l_List_mapM_loop___at___00Lean_Elab_ComputedFields_mkImplType_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_mapM_loop___at___00Lean_Elab_ComputedFields_mkImplType_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_ComputedFields_mkImplType(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_ComputedFields_mkImplType___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLetDecl___at___00Lean_Elab_ComputedFields_overrideCasesOn_spec__2___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLetDecl___at___00Lean_Elab_ComputedFields_overrideCasesOn_spec__2___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLetDecl___at___00Lean_Elab_ComputedFields_overrideCasesOn_spec__2___redArg(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLetDecl___at___00Lean_Elab_ComputedFields_overrideCasesOn_spec__2___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLetDecl___at___00Lean_Elab_ComputedFields_overrideCasesOn_spec__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLetDecl___at___00Lean_Elab_ComputedFields_overrideCasesOn_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_ComputedFields_overrideCasesOn___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_ComputedFields_overrideCasesOn___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Elab_ComputedFields_overrideCasesOn___lam__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "m"};
static const lean_object* l_Lean_Elab_ComputedFields_overrideCasesOn___lam__1___closed__0 = (const lean_object*)&l_Lean_Elab_ComputedFields_overrideCasesOn___lam__1___closed__0_value;
static const lean_ctor_object l_Lean_Elab_ComputedFields_overrideCasesOn___lam__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Elab_ComputedFields_overrideCasesOn___lam__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(165, 239, 73, 172, 230, 126, 139, 134)}};
static const lean_object* l_Lean_Elab_ComputedFields_overrideCasesOn___lam__1___closed__1 = (const lean_object*)&l_Lean_Elab_ComputedFields_overrideCasesOn___lam__1___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Elab_ComputedFields_overrideCasesOn___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_ComputedFields_overrideCasesOn___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00Lean_Elab_ComputedFields_overrideCasesOn_spec__3_spec__4___redArg(lean_object*, uint8_t, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00Lean_Elab_ComputedFields_overrideCasesOn_spec__3_spec__4___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDeclD___at___00Lean_Elab_ComputedFields_overrideCasesOn_spec__3___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDeclD___at___00Lean_Elab_ComputedFields_overrideCasesOn_spec__3___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00Lean_Elab_ComputedFields_overrideCasesOn_spec__5(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00Lean_Elab_ComputedFields_overrideCasesOn_spec__1___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_zipWithMAux___at___00Lean_Elab_ComputedFields_overrideCasesOn_spec__4___lam__0(lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_zipWithMAux___at___00Lean_Elab_ComputedFields_overrideCasesOn_spec__4___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_zipWithMAux___at___00Lean_Elab_ComputedFields_overrideCasesOn_spec__4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_zipWithMAux___at___00Lean_Elab_ComputedFields_overrideCasesOn_spec__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Elab_ComputedFields_overrideCasesOn___lam__2___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "a"};
static const lean_object* l_Lean_Elab_ComputedFields_overrideCasesOn___lam__2___closed__0 = (const lean_object*)&l_Lean_Elab_ComputedFields_overrideCasesOn___lam__2___closed__0_value;
static const lean_ctor_object l_Lean_Elab_ComputedFields_overrideCasesOn___lam__2___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Elab_ComputedFields_overrideCasesOn___lam__2___closed__0_value),LEAN_SCALAR_PTR_LITERAL(247, 80, 99, 121, 74, 33, 203, 108)}};
static const lean_object* l_Lean_Elab_ComputedFields_overrideCasesOn___lam__2___closed__1 = (const lean_object*)&l_Lean_Elab_ComputedFields_overrideCasesOn___lam__2___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Elab_ComputedFields_overrideCasesOn___lam__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l_Lean_setEnv___at___00Lean_setImplementedBy___at___00Lean_Elab_ComputedFields_overrideCasesOn_spec__6_spec__8___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_setEnv___at___00Lean_setImplementedBy___at___00Lean_Elab_ComputedFields_overrideCasesOn_spec__6_spec__8___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_setImplementedBy___at___00Lean_Elab_ComputedFields_overrideCasesOn_spec__6(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_setImplementedBy___at___00Lean_Elab_ComputedFields_overrideCasesOn_spec__6___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_panic___at___00Lean_getConstInfoDefn___at___00Lean_Elab_ComputedFields_overrideCasesOn_spec__0_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_panic___at___00Lean_getConstInfoDefn___at___00Lean_Elab_ComputedFields_overrideCasesOn_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_getConstInfoDefn___at___00Lean_Elab_ComputedFields_overrideCasesOn_spec__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 22, .m_capacity = 22, .m_length = 21, .m_data = "` is not a definition"};
static const lean_object* l_Lean_getConstInfoDefn___at___00Lean_Elab_ComputedFields_overrideCasesOn_spec__0___closed__0 = (const lean_object*)&l_Lean_getConstInfoDefn___at___00Lean_Elab_ComputedFields_overrideCasesOn_spec__0___closed__0_value;
static lean_once_cell_t l_Lean_getConstInfoDefn___at___00Lean_Elab_ComputedFields_overrideCasesOn_spec__0___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_getConstInfoDefn___at___00Lean_Elab_ComputedFields_overrideCasesOn_spec__0___closed__1;
static const lean_string_object l_Lean_getConstInfoDefn___at___00Lean_Elab_ComputedFields_overrideCasesOn_spec__0___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 13, .m_capacity = 13, .m_length = 12, .m_data = "Lean.isDefn\?"};
static const lean_object* l_Lean_getConstInfoDefn___at___00Lean_Elab_ComputedFields_overrideCasesOn_spec__0___closed__2 = (const lean_object*)&l_Lean_getConstInfoDefn___at___00Lean_Elab_ComputedFields_overrideCasesOn_spec__0___closed__2_value;
static lean_once_cell_t l_Lean_getConstInfoDefn___at___00Lean_Elab_ComputedFields_overrideCasesOn_spec__0___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_getConstInfoDefn___at___00Lean_Elab_ComputedFields_overrideCasesOn_spec__0___closed__3;
LEAN_EXPORT lean_object* l_Lean_getConstInfoDefn___at___00Lean_Elab_ComputedFields_overrideCasesOn_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_getConstInfoDefn___at___00Lean_Elab_ComputedFields_overrideCasesOn_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Elab_ComputedFields_overrideCasesOn___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "_override"};
static const lean_object* l_Lean_Elab_ComputedFields_overrideCasesOn___closed__0 = (const lean_object*)&l_Lean_Elab_ComputedFields_overrideCasesOn___closed__0_value;
static const lean_ctor_object l_Lean_Elab_ComputedFields_overrideCasesOn___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Elab_ComputedFields_overrideCasesOn___closed__0_value),LEAN_SCALAR_PTR_LITERAL(76, 29, 17, 63, 243, 44, 199, 82)}};
static const lean_object* l_Lean_Elab_ComputedFields_overrideCasesOn___closed__1 = (const lean_object*)&l_Lean_Elab_ComputedFields_overrideCasesOn___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Elab_ComputedFields_overrideCasesOn(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_ComputedFields_overrideCasesOn___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00Lean_Elab_ComputedFields_overrideCasesOn_spec__1(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00Lean_Elab_ComputedFields_overrideCasesOn_spec__3_spec__4(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00Lean_Elab_ComputedFields_overrideCasesOn_spec__3_spec__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDeclD___at___00Lean_Elab_ComputedFields_overrideCasesOn_spec__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDeclD___at___00Lean_Elab_ComputedFields_overrideCasesOn_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_setEnv___at___00Lean_setImplementedBy___at___00Lean_Elab_ComputedFields_overrideCasesOn_spec__6_spec__8_spec__10(lean_object*);
LEAN_EXPORT lean_object* l_Lean_setEnv___at___00Lean_setImplementedBy___at___00Lean_Elab_ComputedFields_overrideCasesOn_spec__6_spec__8(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_setEnv___at___00Lean_setImplementedBy___at___00Lean_Elab_ComputedFields_overrideCasesOn_spec__6_spec__8___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_setEnv___at___00Lean_setImplementedBy___at___00Lean_Elab_ComputedFields_overrideCasesOn_spec__6_spec__8_spec__9_spec__10(lean_object*);
LEAN_EXPORT lean_object* l_Lean_instInhabitedBudgetedCache_default___at___00Lean_setEnv___at___00Lean_setImplementedBy___at___00Lean_Elab_ComputedFields_overrideCasesOn_spec__6_spec__8_spec__9___redArg();
LEAN_EXPORT lean_object* l_Lean_instInhabitedBudgetedCache_default___at___00Lean_setEnv___at___00Lean_setImplementedBy___at___00Lean_Elab_ComputedFields_overrideCasesOn_spec__6_spec__8_spec__9___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_instInhabitedBudgetedCache_default___at___00Lean_setEnv___at___00Lean_setImplementedBy___at___00Lean_Elab_ComputedFields_overrideCasesOn_spec__6_spec__8_spec__9(lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_ComputedFields_overrideConstructors_spec__0___redArg(lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_ComputedFields_overrideConstructors_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00Lean_Elab_ComputedFields_overrideConstructors_spec__2___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00Lean_Elab_ComputedFields_overrideConstructors_spec__2___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Elab_ComputedFields_overrideConstructors_spec__1_spec__1___redArg___lam__0(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Elab_ComputedFields_overrideConstructors_spec__1_spec__1___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Elab_ComputedFields_overrideConstructors_spec__1_spec__1___redArg(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Elab_ComputedFields_overrideConstructors_spec__1_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_withoutExporting___at___00Lean_Elab_ComputedFields_overrideConstructors_spec__1___redArg(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_withoutExporting___at___00Lean_Elab_ComputedFields_overrideConstructors_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00Lean_Elab_ComputedFields_overrideConstructors_spec__2___redArg___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00Lean_Elab_ComputedFields_overrideConstructors_spec__2___redArg___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00Lean_Elab_ComputedFields_overrideConstructors_spec__2___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00Lean_Elab_ComputedFields_overrideConstructors_spec__2___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_ComputedFields_overrideConstructors(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_ComputedFields_overrideConstructors___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_ComputedFields_overrideConstructors_spec__0(lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_ComputedFields_overrideConstructors_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_withoutExporting___at___00Lean_Elab_ComputedFields_overrideConstructors_spec__1(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_withoutExporting___at___00Lean_Elab_ComputedFields_overrideConstructors_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00Lean_Elab_ComputedFields_overrideConstructors_spec__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00Lean_Elab_ComputedFields_overrideConstructors_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Elab_ComputedFields_overrideConstructors_spec__1_spec__1(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Elab_ComputedFields_overrideConstructors_spec__1_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_ComputedFields_overrideComputedFields_spec__0___lam__0(lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_ComputedFields_overrideComputedFields_spec__0___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_ComputedFields_overrideComputedFields_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_ComputedFields_overrideComputedFields_spec__0___boxed(lean_object**);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_ComputedFields_overrideComputedFields_spec__1(size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_ComputedFields_overrideComputedFields_spec__1___boxed(lean_object*, lean_object*, lean_object*);
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_ComputedFields_overrideComputedFields_spec__2_spec__2___boxed__const__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*0 + sizeof(size_t)*1, .m_other = 0, .m_tag = 0}, .m_objs = {(lean_object*)(size_t)(0ULL)}};
LEAN_EXPORT const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_ComputedFields_overrideComputedFields_spec__2_spec__2___boxed__const__1 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_ComputedFields_overrideComputedFields_spec__2_spec__2___boxed__const__1_value;
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_ComputedFields_overrideComputedFields_spec__2_spec__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_ComputedFields_overrideComputedFields_spec__2_spec__2___boxed(lean_object**);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_ComputedFields_overrideComputedFields_spec__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_ComputedFields_overrideComputedFields_spec__2___boxed(lean_object**);
LEAN_EXPORT lean_object* l_Lean_Elab_ComputedFields_overrideComputedFields___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_ComputedFields_overrideComputedFields___lam__0___boxed(lean_object**);
static const lean_string_object l_Lean_Elab_ComputedFields_overrideComputedFields___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "x"};
static const lean_object* l_Lean_Elab_ComputedFields_overrideComputedFields___closed__0 = (const lean_object*)&l_Lean_Elab_ComputedFields_overrideComputedFields___closed__0_value;
static const lean_ctor_object l_Lean_Elab_ComputedFields_overrideComputedFields___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Elab_ComputedFields_overrideComputedFields___closed__0_value),LEAN_SCALAR_PTR_LITERAL(243, 101, 181, 186, 114, 114, 131, 189)}};
static const lean_object* l_Lean_Elab_ComputedFields_overrideComputedFields___closed__1 = (const lean_object*)&l_Lean_Elab_ComputedFields_overrideComputedFields___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Elab_ComputedFields_overrideComputedFields(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_ComputedFields_overrideComputedFields___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_forallTelescope___at___00Lean_Elab_ComputedFields_mkComputedFieldOverrides_spec__3___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_forallTelescope___at___00Lean_Elab_ComputedFields_mkComputedFieldOverrides_spec__3___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_forallTelescope___at___00Lean_Elab_ComputedFields_mkComputedFieldOverrides_spec__3___redArg(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_forallTelescope___at___00Lean_Elab_ComputedFields_mkComputedFieldOverrides_spec__3___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_forallTelescope___at___00Lean_Elab_ComputedFields_mkComputedFieldOverrides_spec__3(lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_forallTelescope___at___00Lean_Elab_ComputedFields_mkComputedFieldOverrides_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_ComputedFields_mkComputedFieldOverrides___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_ComputedFields_mkComputedFieldOverrides___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_ComputedFields_mkComputedFieldOverrides_spec__0___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_ComputedFields_mkComputedFieldOverrides_spec__0___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_ComputedFields_mkComputedFieldOverrides_spec__0(lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_ComputedFields_mkComputedFieldOverrides_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_withLocalDeclsD___at___00Lean_Elab_ComputedFields_mkComputedFieldOverrides_spec__1_spec__1(size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_withLocalDeclsD___at___00Lean_Elab_ComputedFields_mkComputedFieldOverrides_spec__1_spec__1___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalDecls_loop___at___00Lean_Meta_withLocalDecls___at___00Lean_Meta_withLocalDeclsD___at___00Lean_Elab_ComputedFields_mkComputedFieldOverrides_spec__1_spec__2_spec__4___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalDecls_loop___at___00Lean_Meta_withLocalDecls___at___00Lean_Meta_withLocalDeclsD___at___00Lean_Elab_ComputedFields_mkComputedFieldOverrides_spec__1_spec__2_spec__4___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00Lean_Elab_ComputedFields_mkComputedFieldOverrides_spec__2_spec__4___at___00__private_Lean_Meta_Basic_0__Lean_Meta_withLocalDecls_loop___at___00Lean_Meta_withLocalDecls___at___00Lean_Meta_withLocalDeclsD___at___00Lean_Elab_ComputedFields_mkComputedFieldOverrides_spec__1_spec__2_spec__4_spec__8___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00Lean_Elab_ComputedFields_mkComputedFieldOverrides_spec__2_spec__4___at___00__private_Lean_Meta_Basic_0__Lean_Meta_withLocalDecls_loop___at___00Lean_Meta_withLocalDecls___at___00Lean_Meta_withLocalDeclsD___at___00Lean_Elab_ComputedFields_mkComputedFieldOverrides_spec__1_spec__2_spec__4_spec__8(lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, uint8_t, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalDecls_loop___at___00Lean_Meta_withLocalDecls___at___00Lean_Meta_withLocalDeclsD___at___00Lean_Elab_ComputedFields_mkComputedFieldOverrides_spec__1_spec__2_spec__4(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00Lean_Elab_ComputedFields_mkComputedFieldOverrides_spec__2_spec__4___at___00__private_Lean_Meta_Basic_0__Lean_Meta_withLocalDecls_loop___at___00Lean_Meta_withLocalDecls___at___00Lean_Meta_withLocalDeclsD___at___00Lean_Elab_ComputedFields_mkComputedFieldOverrides_spec__1_spec__2_spec__4_spec__8___lam__0(lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00Lean_Elab_ComputedFields_mkComputedFieldOverrides_spec__2_spec__4___at___00__private_Lean_Meta_Basic_0__Lean_Meta_withLocalDecls_loop___at___00Lean_Meta_withLocalDecls___at___00Lean_Meta_withLocalDeclsD___at___00Lean_Elab_ComputedFields_mkComputedFieldOverrides_spec__1_spec__2_spec__4_spec__8___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalDecls_loop___at___00Lean_Meta_withLocalDecls___at___00Lean_Meta_withLocalDeclsD___at___00Lean_Elab_ComputedFields_mkComputedFieldOverrides_spec__1_spec__2_spec__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecls___at___00Lean_Meta_withLocalDeclsD___at___00Lean_Elab_ComputedFields_mkComputedFieldOverrides_spec__1_spec__2(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecls___at___00Lean_Meta_withLocalDeclsD___at___00Lean_Elab_ComputedFields_mkComputedFieldOverrides_spec__1_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDeclsD___at___00Lean_Elab_ComputedFields_mkComputedFieldOverrides_spec__1(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDeclsD___at___00Lean_Elab_ComputedFields_mkComputedFieldOverrides_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_ComputedFields_mkComputedFieldOverrides___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_ComputedFields_mkComputedFieldOverrides___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00Lean_Elab_ComputedFields_mkComputedFieldOverrides_spec__2_spec__4___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00Lean_Elab_ComputedFields_mkComputedFieldOverrides_spec__2_spec__4___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00Lean_Elab_ComputedFields_mkComputedFieldOverrides_spec__2_spec__4___redArg(lean_object*, uint8_t, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00Lean_Elab_ComputedFields_mkComputedFieldOverrides_spec__2_spec__4___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDeclD___at___00Lean_Elab_ComputedFields_mkComputedFieldOverrides_spec__2___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDeclD___at___00Lean_Elab_ComputedFields_mkComputedFieldOverrides_spec__2___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_ComputedFields_mkComputedFieldOverrides___lam__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_ComputedFields_mkComputedFieldOverrides___lam__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Elab_ComputedFields_mkComputedFieldOverrides___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 50, .m_capacity = 50, .m_length = 49, .m_data = "computed fields require at least two constructors"};
static const lean_object* l_Lean_Elab_ComputedFields_mkComputedFieldOverrides___closed__0 = (const lean_object*)&l_Lean_Elab_ComputedFields_mkComputedFieldOverrides___closed__0_value;
static lean_once_cell_t l_Lean_Elab_ComputedFields_mkComputedFieldOverrides___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_ComputedFields_mkComputedFieldOverrides___closed__1;
LEAN_EXPORT lean_object* l_Lean_Elab_ComputedFields_mkComputedFieldOverrides(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_ComputedFields_mkComputedFieldOverrides___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00Lean_Elab_ComputedFields_mkComputedFieldOverrides_spec__2_spec__4(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00Lean_Elab_ComputedFields_mkComputedFieldOverrides_spec__2_spec__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDeclD___at___00Lean_Elab_ComputedFields_mkComputedFieldOverrides_spec__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l_Lean_throwAttrDeclInImportedModule___at___00Lean_TagAttribute_setTag___at___00Lean_Elab_ComputedFields_setComputedFields_spec__2_spec__3___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwAttrDeclInImportedModule___at___00Lean_TagAttribute_setTag___at___00Lean_Elab_ComputedFields_setComputedFields_spec__2_spec__3___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00Lean_Elab_ComputedFields_setComputedFields_spec__2_spec__2___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 51, .m_capacity = 51, .m_length = 50, .m_data = "` because it is not from the present async context"};
static const lean_object* l_Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00Lean_Elab_ComputedFields_setComputedFields_spec__2_spec__2___redArg___closed__0 = (const lean_object*)&l_Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00Lean_Elab_ComputedFields_setComputedFields_spec__2_spec__2___redArg___closed__0_value;
static lean_once_cell_t l_Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00Lean_Elab_ComputedFields_setComputedFields_spec__2_spec__2___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00Lean_Elab_ComputedFields_setComputedFields_spec__2_spec__2___redArg___closed__1;
static const lean_string_object l_Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00Lean_Elab_ComputedFields_setComputedFields_spec__2_spec__2___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = " `"};
static const lean_object* l_Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00Lean_Elab_ComputedFields_setComputedFields_spec__2_spec__2___redArg___closed__2 = (const lean_object*)&l_Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00Lean_Elab_ComputedFields_setComputedFields_spec__2_spec__2___redArg___closed__2_value;
static lean_once_cell_t l_Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00Lean_Elab_ComputedFields_setComputedFields_spec__2_spec__2___redArg___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00Lean_Elab_ComputedFields_setComputedFields_spec__2_spec__2___redArg___closed__3;
LEAN_EXPORT lean_object* l_Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00Lean_Elab_ComputedFields_setComputedFields_spec__2_spec__2___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00Lean_Elab_ComputedFields_setComputedFields_spec__2_spec__2___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_TagAttribute_setTag___at___00Lean_Elab_ComputedFields_setComputedFields_spec__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_TagAttribute_setTag___at___00Lean_Elab_ComputedFields_setComputedFields_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_ComputedFields_setComputedFields_spec__8(lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l_Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00Lean_Elab_ComputedFields_setComputedFields_spec__3_spec__5_spec__6(lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00Lean_Elab_ComputedFields_setComputedFields_spec__3_spec__5_spec__6___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_log___at___00Lean_logError___at___00Lean_Elab_ComputedFields_setComputedFields_spec__3_spec__5(lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_log___at___00Lean_logError___at___00Lean_Elab_ComputedFields_setComputedFields_spec__3_spec__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_logError___at___00Lean_Elab_ComputedFields_setComputedFields_spec__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_logError___at___00Lean_Elab_ComputedFields_setComputedFields_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_ComputedFields_setComputedFields_spec__4___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "'"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_ComputedFields_setComputedFields_spec__4___closed__0 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_ComputedFields_setComputedFields_spec__4___closed__0_value;
static lean_once_cell_t l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_ComputedFields_setComputedFields_spec__4___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_ComputedFields_setComputedFields_spec__4___closed__1;
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_ComputedFields_setComputedFields_spec__4___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 40, .m_capacity = 40, .m_length = 39, .m_data = "' must be tagged with @[computed_field]"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_ComputedFields_setComputedFields_spec__4___closed__2 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_ComputedFields_setComputedFields_spec__4___closed__2_value;
static lean_once_cell_t l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_ComputedFields_setComputedFields_spec__4___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_ComputedFields_setComputedFields_spec__4___closed__3;
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_ComputedFields_setComputedFields_spec__4(lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_ComputedFields_setComputedFields_spec__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_ComputedFields_setComputedFields_spec__5(lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_ComputedFields_setComputedFields_spec__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_ComputedFields_setComputedFields_spec__1___redArg(lean_object*, size_t, size_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_ComputedFields_setComputedFields_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00Lean_Elab_ComputedFields_setComputedFields_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00Lean_Elab_ComputedFields_setComputedFields_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_ComputedFields_setComputedFields_spec__7(lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_ComputedFields_setComputedFields_spec__7___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_array_object l_Lean_Elab_ComputedFields_setComputedFields___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_Elab_ComputedFields_setComputedFields___closed__0 = (const lean_object*)&l_Lean_Elab_ComputedFields_setComputedFields___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_Elab_ComputedFields_setComputedFields(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_ComputedFields_setComputedFields___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00Lean_Elab_ComputedFields_setComputedFields_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00Lean_Elab_ComputedFields_setComputedFields_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_ComputedFields_setComputedFields_spec__1(lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_ComputedFields_setComputedFields_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00Lean_Elab_ComputedFields_setComputedFields_spec__2_spec__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00Lean_Elab_ComputedFields_setComputedFields_spec__2_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwAttrDeclInImportedModule___at___00Lean_TagAttribute_setTag___at___00Lean_Elab_ComputedFields_setComputedFields_spec__2_spec__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Elab_ComputedFields_0__Lean_Elab_ComputedFields_initFn_00___x40_Lean_Elab_ComputedFields_4242877025____hygCtx___hyg_2__spec__0_spec__0(lean_object* v_msgData_20_, lean_object* v___y_21_, lean_object* v___y_22_){
_start:
{
lean_object* v___x_24_; lean_object* v_toCold_25_; lean_object* v_env_26_; lean_object* v_options_27_; uint8_t v___x_28_; lean_object* v_env_29_; lean_object* v___x_30_; lean_object* v___x_31_; lean_object* v___x_32_; lean_object* v___x_33_; lean_object* v___x_34_; 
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
v___x_33_ = lean_alloc_ctor(3, 2, 0);
lean_ctor_set(v___x_33_, 0, v___x_32_);
lean_ctor_set(v___x_33_, 1, v_msgData_20_);
v___x_34_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_34_, 0, v___x_33_);
return v___x_34_;
}
}
LEAN_EXPORT lean_object* l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Elab_ComputedFields_0__Lean_Elab_ComputedFields_initFn_00___x40_Lean_Elab_ComputedFields_4242877025____hygCtx___hyg_2__spec__0_spec__0___boxed(lean_object* v_msgData_35_, lean_object* v___y_36_, lean_object* v___y_37_, lean_object* v___y_38_){
_start:
{
lean_object* v_res_39_; 
v_res_39_ = l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Elab_ComputedFields_0__Lean_Elab_ComputedFields_initFn_00___x40_Lean_Elab_ComputedFields_4242877025____hygCtx___hyg_2__spec__0_spec__0(v_msgData_35_, v___y_36_, v___y_37_);
lean_dec(v___y_37_);
lean_dec_ref(v___y_36_);
return v_res_39_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00__private_Lean_Elab_ComputedFields_0__Lean_Elab_ComputedFields_initFn_00___x40_Lean_Elab_ComputedFields_4242877025____hygCtx___hyg_2__spec__0___redArg(lean_object* v_msg_40_, lean_object* v___y_41_, lean_object* v___y_42_){
_start:
{
lean_object* v_ref_44_; lean_object* v___x_45_; lean_object* v_a_46_; lean_object* v___x_48_; uint8_t v_isShared_49_; uint8_t v_isSharedCheck_54_; 
v_ref_44_ = lean_ctor_get(v___y_41_, 2);
v___x_45_ = l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Elab_ComputedFields_0__Lean_Elab_ComputedFields_initFn_00___x40_Lean_Elab_ComputedFields_4242877025____hygCtx___hyg_2__spec__0_spec__0(v_msg_40_, v___y_41_, v___y_42_);
v_a_46_ = lean_ctor_get(v___x_45_, 0);
v_isSharedCheck_54_ = !lean_is_exclusive(v___x_45_);
if (v_isSharedCheck_54_ == 0)
{
v___x_48_ = v___x_45_;
v_isShared_49_ = v_isSharedCheck_54_;
goto v_resetjp_47_;
}
else
{
lean_inc(v_a_46_);
lean_dec(v___x_45_);
v___x_48_ = lean_box(0);
v_isShared_49_ = v_isSharedCheck_54_;
goto v_resetjp_47_;
}
v_resetjp_47_:
{
lean_object* v___x_50_; lean_object* v___x_52_; 
lean_inc(v_ref_44_);
v___x_50_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_50_, 0, v_ref_44_);
lean_ctor_set(v___x_50_, 1, v_a_46_);
if (v_isShared_49_ == 0)
{
lean_ctor_set_tag(v___x_48_, 1);
lean_ctor_set(v___x_48_, 0, v___x_50_);
v___x_52_ = v___x_48_;
goto v_reusejp_51_;
}
else
{
lean_object* v_reuseFailAlloc_53_; 
v_reuseFailAlloc_53_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_53_, 0, v___x_50_);
v___x_52_ = v_reuseFailAlloc_53_;
goto v_reusejp_51_;
}
v_reusejp_51_:
{
return v___x_52_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00__private_Lean_Elab_ComputedFields_0__Lean_Elab_ComputedFields_initFn_00___x40_Lean_Elab_ComputedFields_4242877025____hygCtx___hyg_2__spec__0___redArg___boxed(lean_object* v_msg_55_, lean_object* v___y_56_, lean_object* v___y_57_, lean_object* v___y_58_){
_start:
{
lean_object* v_res_59_; 
v_res_59_ = l_Lean_throwError___at___00__private_Lean_Elab_ComputedFields_0__Lean_Elab_ComputedFields_initFn_00___x40_Lean_Elab_ComputedFields_4242877025____hygCtx___hyg_2__spec__0___redArg(v_msg_55_, v___y_56_, v___y_57_);
lean_dec(v___y_57_);
lean_dec_ref(v___y_56_);
return v_res_59_;
}
}
static lean_object* _init_l___private_Lean_Elab_ComputedFields_0__Lean_Elab_ComputedFields_initFn___lam__0___closed__1_00___x40_Lean_Elab_ComputedFields_4242877025____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_61_; lean_object* v___x_62_; 
v___x_61_ = ((lean_object*)(l___private_Lean_Elab_ComputedFields_0__Lean_Elab_ComputedFields_initFn___lam__0___closed__0_00___x40_Lean_Elab_ComputedFields_4242877025____hygCtx___hyg_2_));
v___x_62_ = l_Lean_stringToMessageData(v___x_61_);
return v___x_62_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_ComputedFields_0__Lean_Elab_ComputedFields_initFn___lam__0_00___x40_Lean_Elab_ComputedFields_4242877025____hygCtx___hyg_2_(lean_object* v_x_66_, lean_object* v___y_67_, lean_object* v___y_68_){
_start:
{
lean_object* v___x_73_; lean_object* v_map_74_; lean_object* v___x_75_; lean_object* v___x_76_; 
v___x_73_ = l_Lean_Core_instMonadOptionsCoreM_checkedOptions(v___y_67_);
v_map_74_ = lean_ctor_get(v___x_73_, 0);
lean_inc(v_map_74_);
lean_dec_ref(v___x_73_);
v___x_75_ = ((lean_object*)(l___private_Lean_Elab_ComputedFields_0__Lean_Elab_ComputedFields_initFn___lam__0___closed__3_00___x40_Lean_Elab_ComputedFields_4242877025____hygCtx___hyg_2_));
v___x_76_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(v_map_74_, v___x_75_);
lean_dec(v_map_74_);
if (lean_obj_tag(v___x_76_) == 0)
{
goto v___jp_70_;
}
else
{
lean_object* v_val_77_; lean_object* v___x_79_; uint8_t v_isShared_80_; uint8_t v_isSharedCheck_86_; 
v_val_77_ = lean_ctor_get(v___x_76_, 0);
v_isSharedCheck_86_ = !lean_is_exclusive(v___x_76_);
if (v_isSharedCheck_86_ == 0)
{
v___x_79_ = v___x_76_;
v_isShared_80_ = v_isSharedCheck_86_;
goto v_resetjp_78_;
}
else
{
lean_inc(v_val_77_);
lean_dec(v___x_76_);
v___x_79_ = lean_box(0);
v_isShared_80_ = v_isSharedCheck_86_;
goto v_resetjp_78_;
}
v_resetjp_78_:
{
if (lean_obj_tag(v_val_77_) == 1)
{
uint8_t v_v_81_; 
v_v_81_ = lean_ctor_get_uint8(v_val_77_, 0);
lean_dec_ref_known(v_val_77_, 0);
if (v_v_81_ == 0)
{
lean_del_object(v___x_79_);
goto v___jp_70_;
}
else
{
lean_object* v___x_82_; lean_object* v___x_84_; 
v___x_82_ = lean_box(0);
if (v_isShared_80_ == 0)
{
lean_ctor_set_tag(v___x_79_, 0);
lean_ctor_set(v___x_79_, 0, v___x_82_);
v___x_84_ = v___x_79_;
goto v_reusejp_83_;
}
else
{
lean_object* v_reuseFailAlloc_85_; 
v_reuseFailAlloc_85_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_85_, 0, v___x_82_);
v___x_84_ = v_reuseFailAlloc_85_;
goto v_reusejp_83_;
}
v_reusejp_83_:
{
return v___x_84_;
}
}
}
else
{
lean_del_object(v___x_79_);
lean_dec(v_val_77_);
goto v___jp_70_;
}
}
}
v___jp_70_:
{
lean_object* v___x_71_; lean_object* v___x_72_; 
v___x_71_ = lean_obj_once(&l___private_Lean_Elab_ComputedFields_0__Lean_Elab_ComputedFields_initFn___lam__0___closed__1_00___x40_Lean_Elab_ComputedFields_4242877025____hygCtx___hyg_2_, &l___private_Lean_Elab_ComputedFields_0__Lean_Elab_ComputedFields_initFn___lam__0___closed__1_00___x40_Lean_Elab_ComputedFields_4242877025____hygCtx___hyg_2__once, _init_l___private_Lean_Elab_ComputedFields_0__Lean_Elab_ComputedFields_initFn___lam__0___closed__1_00___x40_Lean_Elab_ComputedFields_4242877025____hygCtx___hyg_2_);
v___x_72_ = l_Lean_throwError___at___00__private_Lean_Elab_ComputedFields_0__Lean_Elab_ComputedFields_initFn_00___x40_Lean_Elab_ComputedFields_4242877025____hygCtx___hyg_2__spec__0___redArg(v___x_71_, v___y_67_, v___y_68_);
return v___x_72_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_ComputedFields_0__Lean_Elab_ComputedFields_initFn___lam__0_00___x40_Lean_Elab_ComputedFields_4242877025____hygCtx___hyg_2____boxed(lean_object* v_x_87_, lean_object* v___y_88_, lean_object* v___y_89_, lean_object* v___y_90_){
_start:
{
lean_object* v_res_91_; 
v_res_91_ = l___private_Lean_Elab_ComputedFields_0__Lean_Elab_ComputedFields_initFn___lam__0_00___x40_Lean_Elab_ComputedFields_4242877025____hygCtx___hyg_2_(v_x_87_, v___y_88_, v___y_89_);
lean_dec(v___y_89_);
lean_dec_ref(v___y_88_);
lean_dec(v_x_87_);
return v_res_91_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_ComputedFields_0__Lean_Elab_ComputedFields_initFn_00___x40_Lean_Elab_ComputedFields_4242877025____hygCtx___hyg_2_(){
_start:
{
lean_object* v___f_107_; lean_object* v___x_108_; lean_object* v___x_109_; lean_object* v___x_110_; uint8_t v___x_111_; lean_object* v___x_112_; uint8_t v___x_113_; lean_object* v___x_114_; 
v___f_107_ = ((lean_object*)(l___private_Lean_Elab_ComputedFields_0__Lean_Elab_ComputedFields_initFn___closed__0_00___x40_Lean_Elab_ComputedFields_4242877025____hygCtx___hyg_2_));
v___x_108_ = ((lean_object*)(l___private_Lean_Elab_ComputedFields_0__Lean_Elab_ComputedFields_initFn___closed__2_00___x40_Lean_Elab_ComputedFields_4242877025____hygCtx___hyg_2_));
v___x_109_ = ((lean_object*)(l___private_Lean_Elab_ComputedFields_0__Lean_Elab_ComputedFields_initFn___closed__3_00___x40_Lean_Elab_ComputedFields_4242877025____hygCtx___hyg_2_));
v___x_110_ = ((lean_object*)(l___private_Lean_Elab_ComputedFields_0__Lean_Elab_ComputedFields_initFn___closed__8_00___x40_Lean_Elab_ComputedFields_4242877025____hygCtx___hyg_2_));
v___x_111_ = 0;
v___x_112_ = lean_box(2);
v___x_113_ = 0;
v___x_114_ = l_Lean_registerTagAttribute(v___x_108_, v___x_109_, v___f_107_, v___x_110_, v___x_111_, v___x_112_, v___x_113_);
return v___x_114_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_ComputedFields_0__Lean_Elab_ComputedFields_initFn_00___x40_Lean_Elab_ComputedFields_4242877025____hygCtx___hyg_2____boxed(lean_object* v_a_115_){
_start:
{
lean_object* v_res_116_; 
v_res_116_ = l___private_Lean_Elab_ComputedFields_0__Lean_Elab_ComputedFields_initFn_00___x40_Lean_Elab_ComputedFields_4242877025____hygCtx___hyg_2_();
return v_res_116_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00__private_Lean_Elab_ComputedFields_0__Lean_Elab_ComputedFields_initFn_00___x40_Lean_Elab_ComputedFields_4242877025____hygCtx___hyg_2__spec__0(lean_object* v_00_u03b1_117_, lean_object* v_msg_118_, lean_object* v___y_119_, lean_object* v___y_120_){
_start:
{
lean_object* v___x_122_; 
v___x_122_ = l_Lean_throwError___at___00__private_Lean_Elab_ComputedFields_0__Lean_Elab_ComputedFields_initFn_00___x40_Lean_Elab_ComputedFields_4242877025____hygCtx___hyg_2__spec__0___redArg(v_msg_118_, v___y_119_, v___y_120_);
return v___x_122_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00__private_Lean_Elab_ComputedFields_0__Lean_Elab_ComputedFields_initFn_00___x40_Lean_Elab_ComputedFields_4242877025____hygCtx___hyg_2__spec__0___boxed(lean_object* v_00_u03b1_123_, lean_object* v_msg_124_, lean_object* v___y_125_, lean_object* v___y_126_, lean_object* v___y_127_){
_start:
{
lean_object* v_res_128_; 
v_res_128_ = l_Lean_throwError___at___00__private_Lean_Elab_ComputedFields_0__Lean_Elab_ComputedFields_initFn_00___x40_Lean_Elab_ComputedFields_4242877025____hygCtx___hyg_2__spec__0(v_00_u03b1_123_, v_msg_124_, v___y_125_, v___y_126_);
lean_dec(v___y_126_);
lean_dec_ref(v___y_125_);
return v_res_128_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_ComputedFields_0__Lean_Elab_ComputedFields_computedFieldAttr___regBuiltin_Lean_Elab_ComputedFields_computedFieldAttr_docString__1(){
_start:
{
lean_object* v___x_131_; lean_object* v___x_132_; lean_object* v___x_133_; 
v___x_131_ = ((lean_object*)(l___private_Lean_Elab_ComputedFields_0__Lean_Elab_ComputedFields_initFn___closed__8_00___x40_Lean_Elab_ComputedFields_4242877025____hygCtx___hyg_2_));
v___x_132_ = ((lean_object*)(l___private_Lean_Elab_ComputedFields_0__Lean_Elab_ComputedFields_computedFieldAttr___regBuiltin_Lean_Elab_ComputedFields_computedFieldAttr_docString__1___closed__0));
v___x_133_ = l_Lean_addBuiltinDocString(v___x_131_, v___x_132_);
return v___x_133_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_ComputedFields_0__Lean_Elab_ComputedFields_computedFieldAttr___regBuiltin_Lean_Elab_ComputedFields_computedFieldAttr_docString__1___boxed(lean_object* v_a_134_){
_start:
{
lean_object* v_res_135_; 
v_res_135_ = l___private_Lean_Elab_ComputedFields_0__Lean_Elab_ComputedFields_computedFieldAttr___regBuiltin_Lean_Elab_ComputedFields_computedFieldAttr_docString__1();
return v_res_135_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_ComputedFields_0__Lean_Elab_ComputedFields_computedFieldAttr___regBuiltin_Lean_Elab_ComputedFields_computedFieldAttr_declRange__3(){
_start:
{
lean_object* v___x_162_; lean_object* v___x_163_; lean_object* v___x_164_; 
v___x_162_ = ((lean_object*)(l___private_Lean_Elab_ComputedFields_0__Lean_Elab_ComputedFields_initFn___closed__8_00___x40_Lean_Elab_ComputedFields_4242877025____hygCtx___hyg_2_));
v___x_163_ = ((lean_object*)(l___private_Lean_Elab_ComputedFields_0__Lean_Elab_ComputedFields_computedFieldAttr___regBuiltin_Lean_Elab_ComputedFields_computedFieldAttr_declRange__3___closed__6));
v___x_164_ = l_Lean_addBuiltinDeclarationRanges(v___x_162_, v___x_163_);
return v___x_164_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_ComputedFields_0__Lean_Elab_ComputedFields_computedFieldAttr___regBuiltin_Lean_Elab_ComputedFields_computedFieldAttr_declRange__3___boxed(lean_object* v_a_165_){
_start:
{
lean_object* v_res_166_; 
v_res_166_ = l___private_Lean_Elab_ComputedFields_0__Lean_Elab_ComputedFields_computedFieldAttr___regBuiltin_Lean_Elab_ComputedFields_computedFieldAttr_declRange__3();
return v_res_166_;
}
}
static lean_object* _init_l_Lean_Elab_ComputedFields_mkUnsafeCastTo___closed__2(void){
_start:
{
lean_object* v___x_170_; lean_object* v___x_171_; lean_object* v___x_172_; lean_object* v___x_173_; 
v___x_170_ = lean_box(0);
v___x_171_ = lean_unsigned_to_nat(3u);
v___x_172_ = lean_mk_empty_array_with_capacity(v___x_171_);
v___x_173_ = lean_array_push(v___x_172_, v___x_170_);
return v___x_173_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_ComputedFields_mkUnsafeCastTo(lean_object* v_expectedType_174_, lean_object* v_e_175_, lean_object* v_a_176_, lean_object* v_a_177_, lean_object* v_a_178_, lean_object* v_a_179_){
_start:
{
lean_object* v___x_181_; lean_object* v___x_182_; lean_object* v___x_183_; lean_object* v___x_184_; lean_object* v___x_185_; lean_object* v___x_186_; lean_object* v___x_187_; 
v___x_181_ = ((lean_object*)(l_Lean_Elab_ComputedFields_mkUnsafeCastTo___closed__1));
v___x_182_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_182_, 0, v_expectedType_174_);
v___x_183_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_183_, 0, v_e_175_);
v___x_184_ = lean_obj_once(&l_Lean_Elab_ComputedFields_mkUnsafeCastTo___closed__2, &l_Lean_Elab_ComputedFields_mkUnsafeCastTo___closed__2_once, _init_l_Lean_Elab_ComputedFields_mkUnsafeCastTo___closed__2);
v___x_185_ = lean_array_push(v___x_184_, v___x_182_);
v___x_186_ = lean_array_push(v___x_185_, v___x_183_);
v___x_187_ = l_Lean_Meta_mkAppOptM(v___x_181_, v___x_186_, v_a_176_, v_a_177_, v_a_178_, v_a_179_);
return v___x_187_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_ComputedFields_mkUnsafeCastTo___boxed(lean_object* v_expectedType_188_, lean_object* v_e_189_, lean_object* v_a_190_, lean_object* v_a_191_, lean_object* v_a_192_, lean_object* v_a_193_, lean_object* v_a_194_){
_start:
{
lean_object* v_res_195_; 
v_res_195_ = l_Lean_Elab_ComputedFields_mkUnsafeCastTo(v_expectedType_188_, v_e_189_, v_a_190_, v_a_191_, v_a_192_, v_a_193_);
lean_dec(v_a_193_);
lean_dec_ref(v_a_192_);
lean_dec(v_a_191_);
lean_dec_ref(v_a_190_);
return v_res_195_;
}
}
static lean_object* _init_l_panic___at___00Lean_getConstInfoCtor___at___00Lean_Elab_ComputedFields_isScalarField_spec__0_spec__0___closed__0(void){
_start:
{
lean_object* v___x_196_; 
v___x_196_ = l_instMonadEIO___redArg();
return v___x_196_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00Lean_getConstInfoCtor___at___00Lean_Elab_ComputedFields_isScalarField_spec__0_spec__0(lean_object* v_msg_199_, lean_object* v___y_200_, lean_object* v___y_201_){
_start:
{
lean_object* v___x_203_; lean_object* v___x_204_; lean_object* v_toApplicative_205_; lean_object* v___x_207_; uint8_t v_isShared_208_; uint8_t v_isSharedCheck_236_; 
v___x_203_ = lean_obj_once(&l_panic___at___00Lean_getConstInfoCtor___at___00Lean_Elab_ComputedFields_isScalarField_spec__0_spec__0___closed__0, &l_panic___at___00Lean_getConstInfoCtor___at___00Lean_Elab_ComputedFields_isScalarField_spec__0_spec__0___closed__0_once, _init_l_panic___at___00Lean_getConstInfoCtor___at___00Lean_Elab_ComputedFields_isScalarField_spec__0_spec__0___closed__0);
v___x_204_ = l_StateRefT_x27_instMonad___redArg(v___x_203_);
v_toApplicative_205_ = lean_ctor_get(v___x_204_, 0);
v_isSharedCheck_236_ = !lean_is_exclusive(v___x_204_);
if (v_isSharedCheck_236_ == 0)
{
lean_object* v_unused_237_; 
v_unused_237_ = lean_ctor_get(v___x_204_, 1);
lean_dec(v_unused_237_);
v___x_207_ = v___x_204_;
v_isShared_208_ = v_isSharedCheck_236_;
goto v_resetjp_206_;
}
else
{
lean_inc(v_toApplicative_205_);
lean_dec(v___x_204_);
v___x_207_ = lean_box(0);
v_isShared_208_ = v_isSharedCheck_236_;
goto v_resetjp_206_;
}
v_resetjp_206_:
{
lean_object* v_toFunctor_209_; lean_object* v_toSeq_210_; lean_object* v_toSeqLeft_211_; lean_object* v_toSeqRight_212_; lean_object* v___x_214_; uint8_t v_isShared_215_; uint8_t v_isSharedCheck_234_; 
v_toFunctor_209_ = lean_ctor_get(v_toApplicative_205_, 0);
v_toSeq_210_ = lean_ctor_get(v_toApplicative_205_, 2);
v_toSeqLeft_211_ = lean_ctor_get(v_toApplicative_205_, 3);
v_toSeqRight_212_ = lean_ctor_get(v_toApplicative_205_, 4);
v_isSharedCheck_234_ = !lean_is_exclusive(v_toApplicative_205_);
if (v_isSharedCheck_234_ == 0)
{
lean_object* v_unused_235_; 
v_unused_235_ = lean_ctor_get(v_toApplicative_205_, 1);
lean_dec(v_unused_235_);
v___x_214_ = v_toApplicative_205_;
v_isShared_215_ = v_isSharedCheck_234_;
goto v_resetjp_213_;
}
else
{
lean_inc(v_toSeqRight_212_);
lean_inc(v_toSeqLeft_211_);
lean_inc(v_toSeq_210_);
lean_inc(v_toFunctor_209_);
lean_dec(v_toApplicative_205_);
v___x_214_ = lean_box(0);
v_isShared_215_ = v_isSharedCheck_234_;
goto v_resetjp_213_;
}
v_resetjp_213_:
{
lean_object* v___f_216_; lean_object* v___f_217_; lean_object* v___f_218_; lean_object* v___f_219_; lean_object* v___x_220_; lean_object* v___f_221_; lean_object* v___f_222_; lean_object* v___f_223_; lean_object* v___x_225_; 
v___f_216_ = ((lean_object*)(l_panic___at___00Lean_getConstInfoCtor___at___00Lean_Elab_ComputedFields_isScalarField_spec__0_spec__0___closed__1));
v___f_217_ = ((lean_object*)(l_panic___at___00Lean_getConstInfoCtor___at___00Lean_Elab_ComputedFields_isScalarField_spec__0_spec__0___closed__2));
lean_inc_ref(v_toFunctor_209_);
v___f_218_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__0), 6, 1);
lean_closure_set(v___f_218_, 0, v_toFunctor_209_);
v___f_219_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_219_, 0, v_toFunctor_209_);
v___x_220_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_220_, 0, v___f_218_);
lean_ctor_set(v___x_220_, 1, v___f_219_);
v___f_221_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_221_, 0, v_toSeqRight_212_);
v___f_222_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__3), 6, 1);
lean_closure_set(v___f_222_, 0, v_toSeqLeft_211_);
v___f_223_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__4), 6, 1);
lean_closure_set(v___f_223_, 0, v_toSeq_210_);
if (v_isShared_215_ == 0)
{
lean_ctor_set(v___x_214_, 4, v___f_221_);
lean_ctor_set(v___x_214_, 3, v___f_222_);
lean_ctor_set(v___x_214_, 2, v___f_223_);
lean_ctor_set(v___x_214_, 1, v___f_216_);
lean_ctor_set(v___x_214_, 0, v___x_220_);
v___x_225_ = v___x_214_;
goto v_reusejp_224_;
}
else
{
lean_object* v_reuseFailAlloc_233_; 
v_reuseFailAlloc_233_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_233_, 0, v___x_220_);
lean_ctor_set(v_reuseFailAlloc_233_, 1, v___f_216_);
lean_ctor_set(v_reuseFailAlloc_233_, 2, v___f_223_);
lean_ctor_set(v_reuseFailAlloc_233_, 3, v___f_222_);
lean_ctor_set(v_reuseFailAlloc_233_, 4, v___f_221_);
v___x_225_ = v_reuseFailAlloc_233_;
goto v_reusejp_224_;
}
v_reusejp_224_:
{
lean_object* v___x_227_; 
if (v_isShared_208_ == 0)
{
lean_ctor_set(v___x_207_, 1, v___f_217_);
lean_ctor_set(v___x_207_, 0, v___x_225_);
v___x_227_ = v___x_207_;
goto v_reusejp_226_;
}
else
{
lean_object* v_reuseFailAlloc_232_; 
v_reuseFailAlloc_232_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_232_, 0, v___x_225_);
lean_ctor_set(v_reuseFailAlloc_232_, 1, v___f_217_);
v___x_227_ = v_reuseFailAlloc_232_;
goto v_reusejp_226_;
}
v_reusejp_226_:
{
lean_object* v___x_228_; lean_object* v___x_229_; lean_object* v___x_693__overap_230_; lean_object* v___x_231_; 
v___x_228_ = lean_box(0);
v___x_229_ = l_instInhabitedOfMonad___redArg(v___x_227_, v___x_228_);
v___x_693__overap_230_ = lean_panic_fn_borrowed(v___x_229_, v_msg_199_);
lean_dec(v___x_229_);
lean_inc(v___y_201_);
lean_inc_ref(v___y_200_);
v___x_231_ = lean_apply_3(v___x_693__overap_230_, v___y_200_, v___y_201_, lean_box(0));
return v___x_231_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_panic___at___00Lean_getConstInfoCtor___at___00Lean_Elab_ComputedFields_isScalarField_spec__0_spec__0___boxed(lean_object* v_msg_238_, lean_object* v___y_239_, lean_object* v___y_240_, lean_object* v___y_241_){
_start:
{
lean_object* v_res_242_; 
v_res_242_ = l_panic___at___00Lean_getConstInfoCtor___at___00Lean_Elab_ComputedFields_isScalarField_spec__0_spec__0(v_msg_238_, v___y_239_, v___y_240_);
lean_dec(v___y_240_);
lean_dec_ref(v___y_239_);
return v_res_242_;
}
}
static lean_object* _init_l_Lean_getConstInfoCtor___at___00Lean_Elab_ComputedFields_isScalarField_spec__0___closed__1(void){
_start:
{
lean_object* v___x_244_; lean_object* v___x_245_; 
v___x_244_ = ((lean_object*)(l_Lean_getConstInfoCtor___at___00Lean_Elab_ComputedFields_isScalarField_spec__0___closed__0));
v___x_245_ = l_Lean_stringToMessageData(v___x_244_);
return v___x_245_;
}
}
static lean_object* _init_l_Lean_getConstInfoCtor___at___00Lean_Elab_ComputedFields_isScalarField_spec__0___closed__3(void){
_start:
{
lean_object* v___x_247_; lean_object* v___x_248_; 
v___x_247_ = ((lean_object*)(l_Lean_getConstInfoCtor___at___00Lean_Elab_ComputedFields_isScalarField_spec__0___closed__2));
v___x_248_ = l_Lean_stringToMessageData(v___x_247_);
return v___x_248_;
}
}
static lean_object* _init_l_Lean_getConstInfoCtor___at___00Lean_Elab_ComputedFields_isScalarField_spec__0___closed__7(void){
_start:
{
lean_object* v___x_252_; lean_object* v___x_253_; lean_object* v___x_254_; lean_object* v___x_255_; lean_object* v___x_256_; lean_object* v___x_257_; 
v___x_252_ = ((lean_object*)(l_Lean_getConstInfoCtor___at___00Lean_Elab_ComputedFields_isScalarField_spec__0___closed__6));
v___x_253_ = lean_unsigned_to_nat(11u);
v___x_254_ = lean_unsigned_to_nat(122u);
v___x_255_ = ((lean_object*)(l_Lean_getConstInfoCtor___at___00Lean_Elab_ComputedFields_isScalarField_spec__0___closed__5));
v___x_256_ = ((lean_object*)(l_Lean_getConstInfoCtor___at___00Lean_Elab_ComputedFields_isScalarField_spec__0___closed__4));
v___x_257_ = l_mkPanicMessageWithDecl(v___x_256_, v___x_255_, v___x_254_, v___x_253_, v___x_252_);
return v___x_257_;
}
}
LEAN_EXPORT lean_object* l_Lean_getConstInfoCtor___at___00Lean_Elab_ComputedFields_isScalarField_spec__0(lean_object* v_constName_258_, lean_object* v___y_259_, lean_object* v___y_260_){
_start:
{
lean_object* v___x_270_; lean_object* v_env_271_; uint8_t v___x_272_; lean_object* v___x_273_; 
v___x_270_ = lean_st_ref_get(v___y_260_);
v_env_271_ = lean_ctor_get(v___x_270_, 0);
lean_inc_ref(v_env_271_);
lean_dec(v___x_270_);
v___x_272_ = 0;
v___x_273_ = l_Lean_Environment_findAsync_x3f(v_env_271_, v_constName_258_, v___x_272_);
lean_dec_ref(v_env_271_);
if (lean_obj_tag(v___x_273_) == 1)
{
lean_object* v_val_274_; uint8_t v_kind_275_; 
v_val_274_ = lean_ctor_get(v___x_273_, 0);
lean_inc(v_val_274_);
lean_dec_ref_known(v___x_273_, 1);
v_kind_275_ = lean_ctor_get_uint8(v_val_274_, sizeof(void*)*3);
if (v_kind_275_ == 6)
{
lean_object* v___x_276_; 
v___x_276_ = l_Lean_AsyncConstantInfo_toConstantInfo(v_val_274_);
if (lean_obj_tag(v___x_276_) == 6)
{
lean_object* v_val_277_; lean_object* v___x_279_; uint8_t v_isShared_280_; uint8_t v_isSharedCheck_284_; 
lean_dec(v_constName_258_);
v_val_277_ = lean_ctor_get(v___x_276_, 0);
v_isSharedCheck_284_ = !lean_is_exclusive(v___x_276_);
if (v_isSharedCheck_284_ == 0)
{
v___x_279_ = v___x_276_;
v_isShared_280_ = v_isSharedCheck_284_;
goto v_resetjp_278_;
}
else
{
lean_inc(v_val_277_);
lean_dec(v___x_276_);
v___x_279_ = lean_box(0);
v_isShared_280_ = v_isSharedCheck_284_;
goto v_resetjp_278_;
}
v_resetjp_278_:
{
lean_object* v___x_282_; 
if (v_isShared_280_ == 0)
{
lean_ctor_set_tag(v___x_279_, 0);
v___x_282_ = v___x_279_;
goto v_reusejp_281_;
}
else
{
lean_object* v_reuseFailAlloc_283_; 
v_reuseFailAlloc_283_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_283_, 0, v_val_277_);
v___x_282_ = v_reuseFailAlloc_283_;
goto v_reusejp_281_;
}
v_reusejp_281_:
{
return v___x_282_;
}
}
}
else
{
lean_object* v___x_285_; lean_object* v___x_286_; 
lean_dec_ref(v___x_276_);
v___x_285_ = lean_obj_once(&l_Lean_getConstInfoCtor___at___00Lean_Elab_ComputedFields_isScalarField_spec__0___closed__7, &l_Lean_getConstInfoCtor___at___00Lean_Elab_ComputedFields_isScalarField_spec__0___closed__7_once, _init_l_Lean_getConstInfoCtor___at___00Lean_Elab_ComputedFields_isScalarField_spec__0___closed__7);
v___x_286_ = l_panic___at___00Lean_getConstInfoCtor___at___00Lean_Elab_ComputedFields_isScalarField_spec__0_spec__0(v___x_285_, v___y_259_, v___y_260_);
if (lean_obj_tag(v___x_286_) == 0)
{
lean_object* v_a_287_; lean_object* v___x_289_; uint8_t v_isShared_290_; uint8_t v_isSharedCheck_295_; 
v_a_287_ = lean_ctor_get(v___x_286_, 0);
v_isSharedCheck_295_ = !lean_is_exclusive(v___x_286_);
if (v_isSharedCheck_295_ == 0)
{
v___x_289_ = v___x_286_;
v_isShared_290_ = v_isSharedCheck_295_;
goto v_resetjp_288_;
}
else
{
lean_inc(v_a_287_);
lean_dec(v___x_286_);
v___x_289_ = lean_box(0);
v_isShared_290_ = v_isSharedCheck_295_;
goto v_resetjp_288_;
}
v_resetjp_288_:
{
if (lean_obj_tag(v_a_287_) == 0)
{
lean_del_object(v___x_289_);
goto v___jp_262_;
}
else
{
lean_object* v_val_291_; lean_object* v___x_293_; 
lean_dec(v_constName_258_);
v_val_291_ = lean_ctor_get(v_a_287_, 0);
lean_inc(v_val_291_);
lean_dec_ref_known(v_a_287_, 1);
if (v_isShared_290_ == 0)
{
lean_ctor_set(v___x_289_, 0, v_val_291_);
v___x_293_ = v___x_289_;
goto v_reusejp_292_;
}
else
{
lean_object* v_reuseFailAlloc_294_; 
v_reuseFailAlloc_294_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_294_, 0, v_val_291_);
v___x_293_ = v_reuseFailAlloc_294_;
goto v_reusejp_292_;
}
v_reusejp_292_:
{
return v___x_293_;
}
}
}
}
else
{
lean_object* v_a_296_; lean_object* v___x_298_; uint8_t v_isShared_299_; uint8_t v_isSharedCheck_303_; 
lean_dec(v_constName_258_);
v_a_296_ = lean_ctor_get(v___x_286_, 0);
v_isSharedCheck_303_ = !lean_is_exclusive(v___x_286_);
if (v_isSharedCheck_303_ == 0)
{
v___x_298_ = v___x_286_;
v_isShared_299_ = v_isSharedCheck_303_;
goto v_resetjp_297_;
}
else
{
lean_inc(v_a_296_);
lean_dec(v___x_286_);
v___x_298_ = lean_box(0);
v_isShared_299_ = v_isSharedCheck_303_;
goto v_resetjp_297_;
}
v_resetjp_297_:
{
lean_object* v___x_301_; 
if (v_isShared_299_ == 0)
{
v___x_301_ = v___x_298_;
goto v_reusejp_300_;
}
else
{
lean_object* v_reuseFailAlloc_302_; 
v_reuseFailAlloc_302_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_302_, 0, v_a_296_);
v___x_301_ = v_reuseFailAlloc_302_;
goto v_reusejp_300_;
}
v_reusejp_300_:
{
return v___x_301_;
}
}
}
}
}
else
{
lean_dec(v_val_274_);
goto v___jp_262_;
}
}
else
{
lean_dec(v___x_273_);
goto v___jp_262_;
}
v___jp_262_:
{
lean_object* v___x_263_; uint8_t v___x_264_; lean_object* v___x_265_; lean_object* v___x_266_; lean_object* v___x_267_; lean_object* v___x_268_; lean_object* v___x_269_; 
v___x_263_ = lean_obj_once(&l_Lean_getConstInfoCtor___at___00Lean_Elab_ComputedFields_isScalarField_spec__0___closed__1, &l_Lean_getConstInfoCtor___at___00Lean_Elab_ComputedFields_isScalarField_spec__0___closed__1_once, _init_l_Lean_getConstInfoCtor___at___00Lean_Elab_ComputedFields_isScalarField_spec__0___closed__1);
v___x_264_ = 0;
v___x_265_ = l_Lean_MessageData_ofConstName(v_constName_258_, v___x_264_);
v___x_266_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_266_, 0, v___x_263_);
lean_ctor_set(v___x_266_, 1, v___x_265_);
v___x_267_ = lean_obj_once(&l_Lean_getConstInfoCtor___at___00Lean_Elab_ComputedFields_isScalarField_spec__0___closed__3, &l_Lean_getConstInfoCtor___at___00Lean_Elab_ComputedFields_isScalarField_spec__0___closed__3_once, _init_l_Lean_getConstInfoCtor___at___00Lean_Elab_ComputedFields_isScalarField_spec__0___closed__3);
v___x_268_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_268_, 0, v___x_266_);
lean_ctor_set(v___x_268_, 1, v___x_267_);
v___x_269_ = l_Lean_throwError___at___00__private_Lean_Elab_ComputedFields_0__Lean_Elab_ComputedFields_initFn_00___x40_Lean_Elab_ComputedFields_4242877025____hygCtx___hyg_2__spec__0___redArg(v___x_268_, v___y_259_, v___y_260_);
return v___x_269_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_getConstInfoCtor___at___00Lean_Elab_ComputedFields_isScalarField_spec__0___boxed(lean_object* v_constName_304_, lean_object* v___y_305_, lean_object* v___y_306_, lean_object* v___y_307_){
_start:
{
lean_object* v_res_308_; 
v_res_308_ = l_Lean_getConstInfoCtor___at___00Lean_Elab_ComputedFields_isScalarField_spec__0(v_constName_304_, v___y_305_, v___y_306_);
lean_dec(v___y_306_);
lean_dec_ref(v___y_305_);
return v_res_308_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_ComputedFields_isScalarField(lean_object* v_ctor_309_, lean_object* v_a_310_, lean_object* v_a_311_){
_start:
{
lean_object* v___x_313_; 
v___x_313_ = l_Lean_getConstInfoCtor___at___00Lean_Elab_ComputedFields_isScalarField_spec__0(v_ctor_309_, v_a_310_, v_a_311_);
if (lean_obj_tag(v___x_313_) == 0)
{
lean_object* v_a_314_; lean_object* v___x_315_; 
v_a_314_ = lean_ctor_get(v___x_313_, 0);
lean_inc(v_a_314_);
lean_dec_ref_known(v___x_313_, 1);
v___x_315_ = l_Lean_Compiler_LCNF_ctorHasRelevantField(v_a_314_, v_a_310_, v_a_311_);
if (lean_obj_tag(v___x_315_) == 0)
{
lean_object* v_a_316_; lean_object* v___x_318_; uint8_t v_isShared_319_; uint8_t v_isSharedCheck_331_; 
v_a_316_ = lean_ctor_get(v___x_315_, 0);
v_isSharedCheck_331_ = !lean_is_exclusive(v___x_315_);
if (v_isSharedCheck_331_ == 0)
{
v___x_318_ = v___x_315_;
v_isShared_319_ = v_isSharedCheck_331_;
goto v_resetjp_317_;
}
else
{
lean_inc(v_a_316_);
lean_dec(v___x_315_);
v___x_318_ = lean_box(0);
v_isShared_319_ = v_isSharedCheck_331_;
goto v_resetjp_317_;
}
v_resetjp_317_:
{
uint8_t v___x_320_; 
v___x_320_ = lean_unbox(v_a_316_);
lean_dec(v_a_316_);
if (v___x_320_ == 0)
{
uint8_t v___x_321_; lean_object* v___x_322_; lean_object* v___x_324_; 
v___x_321_ = 1;
v___x_322_ = lean_box(v___x_321_);
if (v_isShared_319_ == 0)
{
lean_ctor_set(v___x_318_, 0, v___x_322_);
v___x_324_ = v___x_318_;
goto v_reusejp_323_;
}
else
{
lean_object* v_reuseFailAlloc_325_; 
v_reuseFailAlloc_325_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_325_, 0, v___x_322_);
v___x_324_ = v_reuseFailAlloc_325_;
goto v_reusejp_323_;
}
v_reusejp_323_:
{
return v___x_324_;
}
}
else
{
uint8_t v___x_326_; lean_object* v___x_327_; lean_object* v___x_329_; 
v___x_326_ = 0;
v___x_327_ = lean_box(v___x_326_);
if (v_isShared_319_ == 0)
{
lean_ctor_set(v___x_318_, 0, v___x_327_);
v___x_329_ = v___x_318_;
goto v_reusejp_328_;
}
else
{
lean_object* v_reuseFailAlloc_330_; 
v_reuseFailAlloc_330_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_330_, 0, v___x_327_);
v___x_329_ = v_reuseFailAlloc_330_;
goto v_reusejp_328_;
}
v_reusejp_328_:
{
return v___x_329_;
}
}
}
}
else
{
return v___x_315_;
}
}
else
{
lean_object* v_a_332_; lean_object* v___x_334_; uint8_t v_isShared_335_; uint8_t v_isSharedCheck_339_; 
v_a_332_ = lean_ctor_get(v___x_313_, 0);
v_isSharedCheck_339_ = !lean_is_exclusive(v___x_313_);
if (v_isSharedCheck_339_ == 0)
{
v___x_334_ = v___x_313_;
v_isShared_335_ = v_isSharedCheck_339_;
goto v_resetjp_333_;
}
else
{
lean_inc(v_a_332_);
lean_dec(v___x_313_);
v___x_334_ = lean_box(0);
v_isShared_335_ = v_isSharedCheck_339_;
goto v_resetjp_333_;
}
v_resetjp_333_:
{
lean_object* v___x_337_; 
if (v_isShared_335_ == 0)
{
v___x_337_ = v___x_334_;
goto v_reusejp_336_;
}
else
{
lean_object* v_reuseFailAlloc_338_; 
v_reuseFailAlloc_338_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_338_, 0, v_a_332_);
v___x_337_ = v_reuseFailAlloc_338_;
goto v_reusejp_336_;
}
v_reusejp_336_:
{
return v___x_337_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_ComputedFields_isScalarField___boxed(lean_object* v_ctor_340_, lean_object* v_a_341_, lean_object* v_a_342_, lean_object* v_a_343_){
_start:
{
lean_object* v_res_344_; 
v_res_344_ = l_Lean_Elab_ComputedFields_isScalarField(v_ctor_340_, v_a_341_, v_a_342_);
lean_dec(v_a_342_);
lean_dec_ref(v_a_341_);
return v_res_344_;
}
}
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_Elab_ComputedFields_getComputedFieldValue_spec__1_spec__2(lean_object* v_msgData_345_, lean_object* v___y_346_, lean_object* v___y_347_, lean_object* v___y_348_, lean_object* v___y_349_){
_start:
{
lean_object* v___x_351_; lean_object* v_env_352_; uint8_t v___x_353_; lean_object* v_env_354_; lean_object* v___x_355_; lean_object* v_toCold_356_; lean_object* v_mctx_357_; lean_object* v_lctx_358_; lean_object* v_options_359_; lean_object* v___x_360_; lean_object* v___x_361_; lean_object* v___x_362_; 
v___x_351_ = lean_st_ref_get(v___y_349_);
v_env_352_ = lean_ctor_get(v___x_351_, 0);
lean_inc_ref(v_env_352_);
lean_dec(v___x_351_);
v___x_353_ = 0;
v_env_354_ = l_Lean_Environment_setRecordingDeps(v_env_352_, v___x_353_);
v___x_355_ = lean_st_ref_get(v___y_347_);
v_toCold_356_ = lean_ctor_get(v___y_348_, 0);
v_mctx_357_ = lean_ctor_get(v___x_355_, 0);
lean_inc_ref(v_mctx_357_);
lean_dec(v___x_355_);
v_lctx_358_ = lean_ctor_get(v___y_346_, 2);
v_options_359_ = lean_ctor_get(v_toCold_356_, 2);
lean_inc_ref(v_options_359_);
lean_inc_ref(v_lctx_358_);
v___x_360_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_360_, 0, v_env_354_);
lean_ctor_set(v___x_360_, 1, v_mctx_357_);
lean_ctor_set(v___x_360_, 2, v_lctx_358_);
lean_ctor_set(v___x_360_, 3, v_options_359_);
v___x_361_ = lean_alloc_ctor(3, 2, 0);
lean_ctor_set(v___x_361_, 0, v___x_360_);
lean_ctor_set(v___x_361_, 1, v_msgData_345_);
v___x_362_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_362_, 0, v___x_361_);
return v___x_362_;
}
}
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_Elab_ComputedFields_getComputedFieldValue_spec__1_spec__2___boxed(lean_object* v_msgData_363_, lean_object* v___y_364_, lean_object* v___y_365_, lean_object* v___y_366_, lean_object* v___y_367_, lean_object* v___y_368_){
_start:
{
lean_object* v_res_369_; 
v_res_369_ = l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_Elab_ComputedFields_getComputedFieldValue_spec__1_spec__2(v_msgData_363_, v___y_364_, v___y_365_, v___y_366_, v___y_367_);
lean_dec(v___y_367_);
lean_dec_ref(v___y_366_);
lean_dec(v___y_365_);
lean_dec_ref(v___y_364_);
return v_res_369_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Elab_ComputedFields_getComputedFieldValue_spec__1___redArg(lean_object* v_msg_370_, lean_object* v___y_371_, lean_object* v___y_372_, lean_object* v___y_373_, lean_object* v___y_374_){
_start:
{
lean_object* v_ref_376_; lean_object* v___x_377_; lean_object* v_a_378_; lean_object* v___x_380_; uint8_t v_isShared_381_; uint8_t v_isSharedCheck_386_; 
v_ref_376_ = lean_ctor_get(v___y_373_, 2);
v___x_377_ = l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_Elab_ComputedFields_getComputedFieldValue_spec__1_spec__2(v_msg_370_, v___y_371_, v___y_372_, v___y_373_, v___y_374_);
v_a_378_ = lean_ctor_get(v___x_377_, 0);
v_isSharedCheck_386_ = !lean_is_exclusive(v___x_377_);
if (v_isSharedCheck_386_ == 0)
{
v___x_380_ = v___x_377_;
v_isShared_381_ = v_isSharedCheck_386_;
goto v_resetjp_379_;
}
else
{
lean_inc(v_a_378_);
lean_dec(v___x_377_);
v___x_380_ = lean_box(0);
v_isShared_381_ = v_isSharedCheck_386_;
goto v_resetjp_379_;
}
v_resetjp_379_:
{
lean_object* v___x_382_; lean_object* v___x_384_; 
lean_inc(v_ref_376_);
v___x_382_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_382_, 0, v_ref_376_);
lean_ctor_set(v___x_382_, 1, v_a_378_);
if (v_isShared_381_ == 0)
{
lean_ctor_set_tag(v___x_380_, 1);
lean_ctor_set(v___x_380_, 0, v___x_382_);
v___x_384_ = v___x_380_;
goto v_reusejp_383_;
}
else
{
lean_object* v_reuseFailAlloc_385_; 
v_reuseFailAlloc_385_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_385_, 0, v___x_382_);
v___x_384_ = v_reuseFailAlloc_385_;
goto v_reusejp_383_;
}
v_reusejp_383_:
{
return v___x_384_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Elab_ComputedFields_getComputedFieldValue_spec__1___redArg___boxed(lean_object* v_msg_387_, lean_object* v___y_388_, lean_object* v___y_389_, lean_object* v___y_390_, lean_object* v___y_391_, lean_object* v___y_392_){
_start:
{
lean_object* v_res_393_; 
v_res_393_ = l_Lean_throwError___at___00Lean_Elab_ComputedFields_getComputedFieldValue_spec__1___redArg(v_msg_387_, v___y_388_, v___y_389_, v___y_390_, v___y_391_);
lean_dec(v___y_391_);
lean_dec_ref(v___y_390_);
lean_dec(v___y_389_);
lean_dec_ref(v___y_388_);
return v_res_393_;
}
}
LEAN_EXPORT uint8_t l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_Meta_whnfEasyCases___at___00Lean_Meta_whnfHeadPred___at___00Lean_Elab_ComputedFields_getComputedFieldValue_spec__0_spec__0_spec__3___redArg(lean_object* v_k_394_, lean_object* v_t_395_){
_start:
{
if (lean_obj_tag(v_t_395_) == 0)
{
lean_object* v_k_396_; lean_object* v_l_397_; lean_object* v_r_398_; uint8_t v___x_399_; 
v_k_396_ = lean_ctor_get(v_t_395_, 1);
v_l_397_ = lean_ctor_get(v_t_395_, 3);
v_r_398_ = lean_ctor_get(v_t_395_, 4);
v___x_399_ = l___private_Lean_Data_Name_0__Lean_Name_quickCmpImpl(v_k_394_, v_k_396_);
switch(v___x_399_)
{
case 0:
{
v_t_395_ = v_l_397_;
goto _start;
}
case 1:
{
uint8_t v___x_401_; 
v___x_401_ = 1;
return v___x_401_;
}
default: 
{
v_t_395_ = v_r_398_;
goto _start;
}
}
}
else
{
uint8_t v___x_403_; 
v___x_403_ = 0;
return v___x_403_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_Meta_whnfEasyCases___at___00Lean_Meta_whnfHeadPred___at___00Lean_Elab_ComputedFields_getComputedFieldValue_spec__0_spec__0_spec__3___redArg___boxed(lean_object* v_k_404_, lean_object* v_t_405_){
_start:
{
uint8_t v_res_406_; lean_object* v_r_407_; 
v_res_406_ = l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_Meta_whnfEasyCases___at___00Lean_Meta_whnfHeadPred___at___00Lean_Elab_ComputedFields_getComputedFieldValue_spec__0_spec__0_spec__3___redArg(v_k_404_, v_t_405_);
lean_dec(v_t_405_);
lean_dec(v_k_404_);
v_r_407_ = lean_box(v_res_406_);
return v_r_407_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00Lean_Meta_whnfEasyCases___at___00Lean_Meta_whnfHeadPred___at___00Lean_Elab_ComputedFields_getComputedFieldValue_spec__0_spec__0_spec__1(lean_object* v_msg_409_, lean_object* v___y_410_, lean_object* v___y_411_, lean_object* v___y_412_, lean_object* v___y_413_){
_start:
{
lean_object* v___f_415_; lean_object* v___x_3983__overap_416_; lean_object* v___x_417_; 
v___f_415_ = ((lean_object*)(l_panic___at___00Lean_Meta_whnfEasyCases___at___00Lean_Meta_whnfHeadPred___at___00Lean_Elab_ComputedFields_getComputedFieldValue_spec__0_spec__0_spec__1___closed__0));
v___x_3983__overap_416_ = lean_panic_fn_borrowed(v___f_415_, v_msg_409_);
lean_inc(v___y_413_);
lean_inc_ref(v___y_412_);
lean_inc(v___y_411_);
lean_inc_ref(v___y_410_);
v___x_417_ = lean_apply_5(v___x_3983__overap_416_, v___y_410_, v___y_411_, v___y_412_, v___y_413_, lean_box(0));
return v___x_417_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00Lean_Meta_whnfEasyCases___at___00Lean_Meta_whnfHeadPred___at___00Lean_Elab_ComputedFields_getComputedFieldValue_spec__0_spec__0_spec__1___boxed(lean_object* v_msg_418_, lean_object* v___y_419_, lean_object* v___y_420_, lean_object* v___y_421_, lean_object* v___y_422_, lean_object* v___y_423_){
_start:
{
lean_object* v_res_424_; 
v_res_424_ = l_panic___at___00Lean_Meta_whnfEasyCases___at___00Lean_Meta_whnfHeadPred___at___00Lean_Elab_ComputedFields_getComputedFieldValue_spec__0_spec__0_spec__1(v_msg_418_, v___y_419_, v___y_420_, v___y_421_, v___y_422_);
lean_dec(v___y_422_);
lean_dec_ref(v___y_421_);
lean_dec(v___y_420_);
lean_dec_ref(v___y_419_);
return v_res_424_;
}
}
LEAN_EXPORT lean_object* l_Lean_getExprMVarAssignment_x3f___at___00Lean_Meta_whnfEasyCases___at___00Lean_Meta_whnfHeadPred___at___00Lean_Elab_ComputedFields_getComputedFieldValue_spec__0_spec__0_spec__4___redArg(lean_object* v_mvarId_425_, lean_object* v___y_426_){
_start:
{
lean_object* v___x_428_; lean_object* v_mctx_429_; lean_object* v___x_430_; lean_object* v___x_431_; 
v___x_428_ = lean_st_ref_get(v___y_426_);
v_mctx_429_ = lean_ctor_get(v___x_428_, 0);
lean_inc_ref(v_mctx_429_);
lean_dec(v___x_428_);
v___x_430_ = l_Lean_MetavarContext_getExprAssignmentCore_x3f(v_mctx_429_, v_mvarId_425_);
lean_dec_ref(v_mctx_429_);
v___x_431_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_431_, 0, v___x_430_);
return v___x_431_;
}
}
LEAN_EXPORT lean_object* l_Lean_getExprMVarAssignment_x3f___at___00Lean_Meta_whnfEasyCases___at___00Lean_Meta_whnfHeadPred___at___00Lean_Elab_ComputedFields_getComputedFieldValue_spec__0_spec__0_spec__4___redArg___boxed(lean_object* v_mvarId_432_, lean_object* v___y_433_, lean_object* v___y_434_){
_start:
{
lean_object* v_res_435_; 
v_res_435_ = l_Lean_getExprMVarAssignment_x3f___at___00Lean_Meta_whnfEasyCases___at___00Lean_Meta_whnfHeadPred___at___00Lean_Elab_ComputedFields_getComputedFieldValue_spec__0_spec__0_spec__4___redArg(v_mvarId_432_, v___y_433_);
lean_dec(v___y_433_);
lean_dec(v_mvarId_432_);
return v_res_435_;
}
}
static lean_object* _init_l_Lean_Meta_whnfEasyCases___at___00Lean_Meta_whnfEasyCases___at___00Lean_Meta_whnfHeadPred___at___00Lean_Elab_ComputedFields_getComputedFieldValue_spec__0_spec__0_spec__2___closed__3(void){
_start:
{
lean_object* v___x_439_; lean_object* v___x_440_; lean_object* v___x_441_; lean_object* v___x_442_; lean_object* v___x_443_; lean_object* v___x_444_; 
v___x_439_ = ((lean_object*)(l_Lean_Meta_whnfEasyCases___at___00Lean_Meta_whnfEasyCases___at___00Lean_Meta_whnfHeadPred___at___00Lean_Elab_ComputedFields_getComputedFieldValue_spec__0_spec__0_spec__2___closed__2));
v___x_440_ = lean_unsigned_to_nat(22u);
v___x_441_ = lean_unsigned_to_nat(441u);
v___x_442_ = ((lean_object*)(l_Lean_Meta_whnfEasyCases___at___00Lean_Meta_whnfEasyCases___at___00Lean_Meta_whnfHeadPred___at___00Lean_Elab_ComputedFields_getComputedFieldValue_spec__0_spec__0_spec__2___closed__1));
v___x_443_ = ((lean_object*)(l_Lean_Meta_whnfEasyCases___at___00Lean_Meta_whnfEasyCases___at___00Lean_Meta_whnfHeadPred___at___00Lean_Elab_ComputedFields_getComputedFieldValue_spec__0_spec__0_spec__2___closed__0));
v___x_444_ = l_mkPanicMessageWithDecl(v___x_443_, v___x_442_, v___x_441_, v___x_440_, v___x_439_);
return v___x_444_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_whnfEasyCases___at___00Lean_Meta_whnfEasyCases___at___00Lean_Meta_whnfHeadPred___at___00Lean_Elab_ComputedFields_getComputedFieldValue_spec__0_spec__0_spec__2(lean_object* v_ctorTerm_445_, lean_object* v_e_446_, lean_object* v_a_447_, lean_object* v_a_448_, lean_object* v_a_449_, lean_object* v_a_450_){
_start:
{
switch(lean_obj_tag(v_e_446_))
{
case 0:
{
lean_object* v___x_452_; lean_object* v___x_453_; 
lean_dec_ref_known(v_e_446_, 1);
lean_dec_ref(v_ctorTerm_445_);
v___x_452_ = lean_obj_once(&l_Lean_Meta_whnfEasyCases___at___00Lean_Meta_whnfEasyCases___at___00Lean_Meta_whnfHeadPred___at___00Lean_Elab_ComputedFields_getComputedFieldValue_spec__0_spec__0_spec__2___closed__3, &l_Lean_Meta_whnfEasyCases___at___00Lean_Meta_whnfEasyCases___at___00Lean_Meta_whnfHeadPred___at___00Lean_Elab_ComputedFields_getComputedFieldValue_spec__0_spec__0_spec__2___closed__3_once, _init_l_Lean_Meta_whnfEasyCases___at___00Lean_Meta_whnfEasyCases___at___00Lean_Meta_whnfHeadPred___at___00Lean_Elab_ComputedFields_getComputedFieldValue_spec__0_spec__0_spec__2___closed__3);
v___x_453_ = l_panic___at___00Lean_Meta_whnfEasyCases___at___00Lean_Meta_whnfHeadPred___at___00Lean_Elab_ComputedFields_getComputedFieldValue_spec__0_spec__0_spec__1(v___x_452_, v_a_447_, v_a_448_, v_a_449_, v_a_450_);
return v___x_453_;
}
case 1:
{
lean_object* v_fvarId_454_; lean_object* v___x_455_; 
v_fvarId_454_ = lean_ctor_get(v_e_446_, 0);
lean_inc(v_fvarId_454_);
v___x_455_ = l_Lean_FVarId_getDecl___redArg(v_fvarId_454_, v_a_447_, v_a_449_, v_a_450_);
if (lean_obj_tag(v___x_455_) == 0)
{
lean_object* v_a_456_; lean_object* v___x_458_; uint8_t v_isShared_459_; uint8_t v_isSharedCheck_500_; 
v_a_456_ = lean_ctor_get(v___x_455_, 0);
v_isSharedCheck_500_ = !lean_is_exclusive(v___x_455_);
if (v_isSharedCheck_500_ == 0)
{
v___x_458_ = v___x_455_;
v_isShared_459_ = v_isSharedCheck_500_;
goto v_resetjp_457_;
}
else
{
lean_inc(v_a_456_);
lean_dec(v___x_455_);
v___x_458_ = lean_box(0);
v_isShared_459_ = v_isSharedCheck_500_;
goto v_resetjp_457_;
}
v_resetjp_457_:
{
if (lean_obj_tag(v_a_456_) == 1)
{
lean_object* v_value_460_; uint8_t v_nondep_461_; lean_object* v___y_463_; uint8_t v_trackZetaDelta_464_; lean_object* v___y_465_; lean_object* v___y_466_; lean_object* v___y_467_; lean_object* v___y_480_; lean_object* v___y_481_; lean_object* v___y_482_; lean_object* v___y_483_; 
v_value_460_ = lean_ctor_get(v_a_456_, 4);
lean_inc_ref(v_value_460_);
v_nondep_461_ = lean_ctor_get_uint8(v_a_456_, sizeof(void*)*5);
if (v_nondep_461_ == 0)
{
uint8_t v___x_485_; 
v___x_485_ = l_Lean_LocalDecl_isImplementationDetail(v_a_456_);
lean_dec_ref_known(v_a_456_, 5);
if (v___x_485_ == 0)
{
lean_object* v___x_486_; uint8_t v_zetaDelta_487_; 
v___x_486_ = l_Lean_Meta_Context_config(v_a_447_);
v_zetaDelta_487_ = lean_ctor_get_uint8(v___x_486_, 16);
lean_dec_ref(v___x_486_);
if (v_zetaDelta_487_ == 0)
{
uint8_t v_trackZetaDelta_488_; lean_object* v_zetaDeltaSet_489_; uint8_t v___x_490_; 
v_trackZetaDelta_488_ = lean_ctor_get_uint8(v_a_447_, sizeof(void*)*7);
v_zetaDeltaSet_489_ = lean_ctor_get(v_a_447_, 1);
v___x_490_ = l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_Meta_whnfEasyCases___at___00Lean_Meta_whnfHeadPred___at___00Lean_Elab_ComputedFields_getComputedFieldValue_spec__0_spec__0_spec__3___redArg(v_fvarId_454_, v_zetaDeltaSet_489_);
if (v___x_490_ == 0)
{
lean_object* v___x_492_; 
lean_dec_ref(v_value_460_);
lean_dec_ref(v_ctorTerm_445_);
if (v_isShared_459_ == 0)
{
lean_ctor_set(v___x_458_, 0, v_e_446_);
v___x_492_ = v___x_458_;
goto v_reusejp_491_;
}
else
{
lean_object* v_reuseFailAlloc_493_; 
v_reuseFailAlloc_493_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_493_, 0, v_e_446_);
v___x_492_ = v_reuseFailAlloc_493_;
goto v_reusejp_491_;
}
v_reusejp_491_:
{
return v___x_492_;
}
}
else
{
lean_inc(v_fvarId_454_);
lean_del_object(v___x_458_);
lean_dec_ref_known(v_e_446_, 1);
v___y_463_ = v_a_447_;
v_trackZetaDelta_464_ = v_trackZetaDelta_488_;
v___y_465_ = v_a_448_;
v___y_466_ = v_a_449_;
v___y_467_ = v_a_450_;
goto v___jp_462_;
}
}
else
{
lean_inc(v_fvarId_454_);
lean_del_object(v___x_458_);
lean_dec_ref_known(v_e_446_, 1);
v___y_480_ = v_a_447_;
v___y_481_ = v_a_448_;
v___y_482_ = v_a_449_;
v___y_483_ = v_a_450_;
goto v___jp_479_;
}
}
else
{
lean_inc(v_fvarId_454_);
lean_del_object(v___x_458_);
lean_dec_ref_known(v_e_446_, 1);
v___y_480_ = v_a_447_;
v___y_481_ = v_a_448_;
v___y_482_ = v_a_449_;
v___y_483_ = v_a_450_;
goto v___jp_479_;
}
}
else
{
lean_object* v___x_495_; 
lean_dec_ref(v_value_460_);
lean_dec_ref_known(v_a_456_, 5);
lean_dec_ref(v_ctorTerm_445_);
if (v_isShared_459_ == 0)
{
lean_ctor_set(v___x_458_, 0, v_e_446_);
v___x_495_ = v___x_458_;
goto v_reusejp_494_;
}
else
{
lean_object* v_reuseFailAlloc_496_; 
v_reuseFailAlloc_496_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_496_, 0, v_e_446_);
v___x_495_ = v_reuseFailAlloc_496_;
goto v_reusejp_494_;
}
v_reusejp_494_:
{
return v___x_495_;
}
}
v___jp_462_:
{
if (v_trackZetaDelta_464_ == 0)
{
lean_dec(v_fvarId_454_);
v_e_446_ = v_value_460_;
v_a_447_ = v___y_463_;
v_a_448_ = v___y_465_;
v_a_449_ = v___y_466_;
v_a_450_ = v___y_467_;
goto _start;
}
else
{
lean_object* v___x_469_; 
v___x_469_ = l_Lean_Meta_addZetaDeltaFVarId___redArg(v_fvarId_454_, v___y_465_);
if (lean_obj_tag(v___x_469_) == 0)
{
lean_dec_ref_known(v___x_469_, 1);
v_e_446_ = v_value_460_;
v_a_447_ = v___y_463_;
v_a_448_ = v___y_465_;
v_a_449_ = v___y_466_;
v_a_450_ = v___y_467_;
goto _start;
}
else
{
lean_object* v_a_471_; lean_object* v___x_473_; uint8_t v_isShared_474_; uint8_t v_isSharedCheck_478_; 
lean_dec_ref(v_value_460_);
lean_dec_ref(v_ctorTerm_445_);
v_a_471_ = lean_ctor_get(v___x_469_, 0);
v_isSharedCheck_478_ = !lean_is_exclusive(v___x_469_);
if (v_isSharedCheck_478_ == 0)
{
v___x_473_ = v___x_469_;
v_isShared_474_ = v_isSharedCheck_478_;
goto v_resetjp_472_;
}
else
{
lean_inc(v_a_471_);
lean_dec(v___x_469_);
v___x_473_ = lean_box(0);
v_isShared_474_ = v_isSharedCheck_478_;
goto v_resetjp_472_;
}
v_resetjp_472_:
{
lean_object* v___x_476_; 
if (v_isShared_474_ == 0)
{
v___x_476_ = v___x_473_;
goto v_reusejp_475_;
}
else
{
lean_object* v_reuseFailAlloc_477_; 
v_reuseFailAlloc_477_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_477_, 0, v_a_471_);
v___x_476_ = v_reuseFailAlloc_477_;
goto v_reusejp_475_;
}
v_reusejp_475_:
{
return v___x_476_;
}
}
}
}
}
v___jp_479_:
{
uint8_t v_trackZetaDelta_484_; 
v_trackZetaDelta_484_ = lean_ctor_get_uint8(v___y_480_, sizeof(void*)*7);
v___y_463_ = v___y_480_;
v_trackZetaDelta_464_ = v_trackZetaDelta_484_;
v___y_465_ = v___y_481_;
v___y_466_ = v___y_482_;
v___y_467_ = v___y_483_;
goto v___jp_462_;
}
}
else
{
lean_object* v___x_498_; 
lean_dec(v_a_456_);
lean_dec_ref(v_ctorTerm_445_);
if (v_isShared_459_ == 0)
{
lean_ctor_set(v___x_458_, 0, v_e_446_);
v___x_498_ = v___x_458_;
goto v_reusejp_497_;
}
else
{
lean_object* v_reuseFailAlloc_499_; 
v_reuseFailAlloc_499_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_499_, 0, v_e_446_);
v___x_498_ = v_reuseFailAlloc_499_;
goto v_reusejp_497_;
}
v_reusejp_497_:
{
return v___x_498_;
}
}
}
}
else
{
lean_object* v_a_501_; lean_object* v___x_503_; uint8_t v_isShared_504_; uint8_t v_isSharedCheck_508_; 
lean_dec_ref_known(v_e_446_, 1);
lean_dec_ref(v_ctorTerm_445_);
v_a_501_ = lean_ctor_get(v___x_455_, 0);
v_isSharedCheck_508_ = !lean_is_exclusive(v___x_455_);
if (v_isSharedCheck_508_ == 0)
{
v___x_503_ = v___x_455_;
v_isShared_504_ = v_isSharedCheck_508_;
goto v_resetjp_502_;
}
else
{
lean_inc(v_a_501_);
lean_dec(v___x_455_);
v___x_503_ = lean_box(0);
v_isShared_504_ = v_isSharedCheck_508_;
goto v_resetjp_502_;
}
v_resetjp_502_:
{
lean_object* v___x_506_; 
if (v_isShared_504_ == 0)
{
v___x_506_ = v___x_503_;
goto v_reusejp_505_;
}
else
{
lean_object* v_reuseFailAlloc_507_; 
v_reuseFailAlloc_507_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_507_, 0, v_a_501_);
v___x_506_ = v_reuseFailAlloc_507_;
goto v_reusejp_505_;
}
v_reusejp_505_:
{
return v___x_506_;
}
}
}
}
case 2:
{
lean_object* v_mvarId_509_; lean_object* v___x_510_; 
v_mvarId_509_ = lean_ctor_get(v_e_446_, 0);
v___x_510_ = l_Lean_getExprMVarAssignment_x3f___at___00Lean_Meta_whnfEasyCases___at___00Lean_Meta_whnfHeadPred___at___00Lean_Elab_ComputedFields_getComputedFieldValue_spec__0_spec__0_spec__4___redArg(v_mvarId_509_, v_a_448_);
if (lean_obj_tag(v___x_510_) == 0)
{
lean_object* v_a_511_; lean_object* v___x_513_; uint8_t v_isShared_514_; uint8_t v_isSharedCheck_520_; 
v_a_511_ = lean_ctor_get(v___x_510_, 0);
v_isSharedCheck_520_ = !lean_is_exclusive(v___x_510_);
if (v_isSharedCheck_520_ == 0)
{
v___x_513_ = v___x_510_;
v_isShared_514_ = v_isSharedCheck_520_;
goto v_resetjp_512_;
}
else
{
lean_inc(v_a_511_);
lean_dec(v___x_510_);
v___x_513_ = lean_box(0);
v_isShared_514_ = v_isSharedCheck_520_;
goto v_resetjp_512_;
}
v_resetjp_512_:
{
if (lean_obj_tag(v_a_511_) == 0)
{
lean_object* v___x_516_; 
lean_dec_ref(v_ctorTerm_445_);
if (v_isShared_514_ == 0)
{
lean_ctor_set(v___x_513_, 0, v_e_446_);
v___x_516_ = v___x_513_;
goto v_reusejp_515_;
}
else
{
lean_object* v_reuseFailAlloc_517_; 
v_reuseFailAlloc_517_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_517_, 0, v_e_446_);
v___x_516_ = v_reuseFailAlloc_517_;
goto v_reusejp_515_;
}
v_reusejp_515_:
{
return v___x_516_;
}
}
else
{
lean_object* v_val_518_; 
lean_del_object(v___x_513_);
lean_dec_ref_known(v_e_446_, 1);
v_val_518_ = lean_ctor_get(v_a_511_, 0);
lean_inc(v_val_518_);
lean_dec_ref_known(v_a_511_, 1);
v_e_446_ = v_val_518_;
goto _start;
}
}
}
else
{
lean_object* v_a_521_; lean_object* v___x_523_; uint8_t v_isShared_524_; uint8_t v_isSharedCheck_528_; 
lean_dec_ref_known(v_e_446_, 1);
lean_dec_ref(v_ctorTerm_445_);
v_a_521_ = lean_ctor_get(v___x_510_, 0);
v_isSharedCheck_528_ = !lean_is_exclusive(v___x_510_);
if (v_isSharedCheck_528_ == 0)
{
v___x_523_ = v___x_510_;
v_isShared_524_ = v_isSharedCheck_528_;
goto v_resetjp_522_;
}
else
{
lean_inc(v_a_521_);
lean_dec(v___x_510_);
v___x_523_ = lean_box(0);
v_isShared_524_ = v_isSharedCheck_528_;
goto v_resetjp_522_;
}
v_resetjp_522_:
{
lean_object* v___x_526_; 
if (v_isShared_524_ == 0)
{
v___x_526_ = v___x_523_;
goto v_reusejp_525_;
}
else
{
lean_object* v_reuseFailAlloc_527_; 
v_reuseFailAlloc_527_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_527_, 0, v_a_521_);
v___x_526_ = v_reuseFailAlloc_527_;
goto v_reusejp_525_;
}
v_reusejp_525_:
{
return v___x_526_;
}
}
}
}
case 3:
{
lean_object* v___x_529_; 
lean_dec_ref(v_ctorTerm_445_);
v___x_529_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_529_, 0, v_e_446_);
return v___x_529_;
}
case 6:
{
lean_object* v___x_530_; 
lean_dec_ref(v_ctorTerm_445_);
v___x_530_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_530_, 0, v_e_446_);
return v___x_530_;
}
case 7:
{
lean_object* v___x_531_; 
lean_dec_ref(v_ctorTerm_445_);
v___x_531_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_531_, 0, v_e_446_);
return v___x_531_;
}
case 9:
{
lean_object* v___x_532_; 
lean_dec_ref(v_ctorTerm_445_);
v___x_532_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_532_, 0, v_e_446_);
return v___x_532_;
}
case 10:
{
lean_object* v_expr_533_; 
v_expr_533_ = lean_ctor_get(v_e_446_, 1);
lean_inc_ref(v_expr_533_);
lean_dec_ref_known(v_e_446_, 2);
v_e_446_ = v_expr_533_;
goto _start;
}
default: 
{
lean_object* v___x_535_; 
v___x_535_ = l___private_Lean_Meta_WHNF_0__Lean_Meta_whnfCore_go(v_e_446_, v_a_447_, v_a_448_, v_a_449_, v_a_450_);
if (lean_obj_tag(v___x_535_) == 0)
{
lean_object* v_a_536_; uint8_t v___x_537_; 
v_a_536_ = lean_ctor_get(v___x_535_, 0);
lean_inc_ref(v_ctorTerm_445_);
v___x_537_ = l_Lean_Expr_occurs(v_ctorTerm_445_, v_a_536_);
if (v___x_537_ == 0)
{
lean_dec_ref(v_ctorTerm_445_);
return v___x_535_;
}
else
{
uint8_t v___x_538_; lean_object* v___x_539_; 
lean_inc_n(v_a_536_, 2);
lean_dec_ref_known(v___x_535_, 1);
v___x_538_ = 0;
v___x_539_ = l_Lean_Meta_unfoldDefinition_x3f(v_a_536_, v___x_538_, v_a_447_, v_a_448_, v_a_449_, v_a_450_);
if (lean_obj_tag(v___x_539_) == 0)
{
lean_object* v_a_540_; lean_object* v___x_542_; uint8_t v_isShared_543_; uint8_t v_isSharedCheck_549_; 
v_a_540_ = lean_ctor_get(v___x_539_, 0);
v_isSharedCheck_549_ = !lean_is_exclusive(v___x_539_);
if (v_isSharedCheck_549_ == 0)
{
v___x_542_ = v___x_539_;
v_isShared_543_ = v_isSharedCheck_549_;
goto v_resetjp_541_;
}
else
{
lean_inc(v_a_540_);
lean_dec(v___x_539_);
v___x_542_ = lean_box(0);
v_isShared_543_ = v_isSharedCheck_549_;
goto v_resetjp_541_;
}
v_resetjp_541_:
{
if (lean_obj_tag(v_a_540_) == 0)
{
lean_object* v___x_545_; 
lean_dec_ref(v_ctorTerm_445_);
if (v_isShared_543_ == 0)
{
lean_ctor_set(v___x_542_, 0, v_a_536_);
v___x_545_ = v___x_542_;
goto v_reusejp_544_;
}
else
{
lean_object* v_reuseFailAlloc_546_; 
v_reuseFailAlloc_546_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_546_, 0, v_a_536_);
v___x_545_ = v_reuseFailAlloc_546_;
goto v_reusejp_544_;
}
v_reusejp_544_:
{
return v___x_545_;
}
}
else
{
lean_object* v_val_547_; lean_object* v___x_548_; 
lean_del_object(v___x_542_);
lean_dec(v_a_536_);
v_val_547_ = lean_ctor_get(v_a_540_, 0);
lean_inc(v_val_547_);
lean_dec_ref_known(v_a_540_, 1);
v___x_548_ = l_Lean_Meta_whnfHeadPred___at___00Lean_Elab_ComputedFields_getComputedFieldValue_spec__0(v_ctorTerm_445_, v_val_547_, v_a_447_, v_a_448_, v_a_449_, v_a_450_);
return v___x_548_;
}
}
}
else
{
lean_object* v_a_550_; lean_object* v___x_552_; uint8_t v_isShared_553_; uint8_t v_isSharedCheck_557_; 
lean_dec(v_a_536_);
lean_dec_ref(v_ctorTerm_445_);
v_a_550_ = lean_ctor_get(v___x_539_, 0);
v_isSharedCheck_557_ = !lean_is_exclusive(v___x_539_);
if (v_isSharedCheck_557_ == 0)
{
v___x_552_ = v___x_539_;
v_isShared_553_ = v_isSharedCheck_557_;
goto v_resetjp_551_;
}
else
{
lean_inc(v_a_550_);
lean_dec(v___x_539_);
v___x_552_ = lean_box(0);
v_isShared_553_ = v_isSharedCheck_557_;
goto v_resetjp_551_;
}
v_resetjp_551_:
{
lean_object* v___x_555_; 
if (v_isShared_553_ == 0)
{
v___x_555_ = v___x_552_;
goto v_reusejp_554_;
}
else
{
lean_object* v_reuseFailAlloc_556_; 
v_reuseFailAlloc_556_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_556_, 0, v_a_550_);
v___x_555_ = v_reuseFailAlloc_556_;
goto v_reusejp_554_;
}
v_reusejp_554_:
{
return v___x_555_;
}
}
}
}
}
else
{
lean_dec_ref(v_ctorTerm_445_);
return v___x_535_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_whnfEasyCases___at___00Lean_Meta_whnfHeadPred___at___00Lean_Elab_ComputedFields_getComputedFieldValue_spec__0_spec__0(lean_object* v_ctorTerm_558_, lean_object* v_e_559_, lean_object* v_a_560_, lean_object* v_a_561_, lean_object* v_a_562_, lean_object* v_a_563_){
_start:
{
switch(lean_obj_tag(v_e_559_))
{
case 0:
{
lean_object* v___x_565_; lean_object* v___x_566_; 
lean_dec_ref_known(v_e_559_, 1);
lean_dec_ref(v_ctorTerm_558_);
v___x_565_ = lean_obj_once(&l_Lean_Meta_whnfEasyCases___at___00Lean_Meta_whnfEasyCases___at___00Lean_Meta_whnfHeadPred___at___00Lean_Elab_ComputedFields_getComputedFieldValue_spec__0_spec__0_spec__2___closed__3, &l_Lean_Meta_whnfEasyCases___at___00Lean_Meta_whnfEasyCases___at___00Lean_Meta_whnfHeadPred___at___00Lean_Elab_ComputedFields_getComputedFieldValue_spec__0_spec__0_spec__2___closed__3_once, _init_l_Lean_Meta_whnfEasyCases___at___00Lean_Meta_whnfEasyCases___at___00Lean_Meta_whnfHeadPred___at___00Lean_Elab_ComputedFields_getComputedFieldValue_spec__0_spec__0_spec__2___closed__3);
v___x_566_ = l_panic___at___00Lean_Meta_whnfEasyCases___at___00Lean_Meta_whnfHeadPred___at___00Lean_Elab_ComputedFields_getComputedFieldValue_spec__0_spec__0_spec__1(v___x_565_, v_a_560_, v_a_561_, v_a_562_, v_a_563_);
return v___x_566_;
}
case 1:
{
lean_object* v_fvarId_567_; lean_object* v___x_568_; 
v_fvarId_567_ = lean_ctor_get(v_e_559_, 0);
lean_inc(v_fvarId_567_);
v___x_568_ = l_Lean_FVarId_getDecl___redArg(v_fvarId_567_, v_a_560_, v_a_562_, v_a_563_);
if (lean_obj_tag(v___x_568_) == 0)
{
lean_object* v_a_569_; lean_object* v___x_571_; uint8_t v_isShared_572_; uint8_t v_isSharedCheck_613_; 
v_a_569_ = lean_ctor_get(v___x_568_, 0);
v_isSharedCheck_613_ = !lean_is_exclusive(v___x_568_);
if (v_isSharedCheck_613_ == 0)
{
v___x_571_ = v___x_568_;
v_isShared_572_ = v_isSharedCheck_613_;
goto v_resetjp_570_;
}
else
{
lean_inc(v_a_569_);
lean_dec(v___x_568_);
v___x_571_ = lean_box(0);
v_isShared_572_ = v_isSharedCheck_613_;
goto v_resetjp_570_;
}
v_resetjp_570_:
{
if (lean_obj_tag(v_a_569_) == 1)
{
lean_object* v_value_573_; uint8_t v_nondep_574_; lean_object* v___y_576_; uint8_t v_trackZetaDelta_577_; lean_object* v___y_578_; lean_object* v___y_579_; lean_object* v___y_580_; lean_object* v___y_593_; lean_object* v___y_594_; lean_object* v___y_595_; lean_object* v___y_596_; 
v_value_573_ = lean_ctor_get(v_a_569_, 4);
lean_inc_ref(v_value_573_);
v_nondep_574_ = lean_ctor_get_uint8(v_a_569_, sizeof(void*)*5);
if (v_nondep_574_ == 0)
{
uint8_t v___x_598_; 
v___x_598_ = l_Lean_LocalDecl_isImplementationDetail(v_a_569_);
lean_dec_ref_known(v_a_569_, 5);
if (v___x_598_ == 0)
{
lean_object* v___x_599_; uint8_t v_zetaDelta_600_; 
v___x_599_ = l_Lean_Meta_Context_config(v_a_560_);
v_zetaDelta_600_ = lean_ctor_get_uint8(v___x_599_, 16);
lean_dec_ref(v___x_599_);
if (v_zetaDelta_600_ == 0)
{
uint8_t v_trackZetaDelta_601_; lean_object* v_zetaDeltaSet_602_; uint8_t v___x_603_; 
v_trackZetaDelta_601_ = lean_ctor_get_uint8(v_a_560_, sizeof(void*)*7);
v_zetaDeltaSet_602_ = lean_ctor_get(v_a_560_, 1);
v___x_603_ = l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_Meta_whnfEasyCases___at___00Lean_Meta_whnfHeadPred___at___00Lean_Elab_ComputedFields_getComputedFieldValue_spec__0_spec__0_spec__3___redArg(v_fvarId_567_, v_zetaDeltaSet_602_);
if (v___x_603_ == 0)
{
lean_object* v___x_605_; 
lean_dec_ref(v_value_573_);
lean_dec_ref(v_ctorTerm_558_);
if (v_isShared_572_ == 0)
{
lean_ctor_set(v___x_571_, 0, v_e_559_);
v___x_605_ = v___x_571_;
goto v_reusejp_604_;
}
else
{
lean_object* v_reuseFailAlloc_606_; 
v_reuseFailAlloc_606_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_606_, 0, v_e_559_);
v___x_605_ = v_reuseFailAlloc_606_;
goto v_reusejp_604_;
}
v_reusejp_604_:
{
return v___x_605_;
}
}
else
{
lean_inc(v_fvarId_567_);
lean_del_object(v___x_571_);
lean_dec_ref_known(v_e_559_, 1);
v___y_576_ = v_a_560_;
v_trackZetaDelta_577_ = v_trackZetaDelta_601_;
v___y_578_ = v_a_561_;
v___y_579_ = v_a_562_;
v___y_580_ = v_a_563_;
goto v___jp_575_;
}
}
else
{
lean_inc(v_fvarId_567_);
lean_del_object(v___x_571_);
lean_dec_ref_known(v_e_559_, 1);
v___y_593_ = v_a_560_;
v___y_594_ = v_a_561_;
v___y_595_ = v_a_562_;
v___y_596_ = v_a_563_;
goto v___jp_592_;
}
}
else
{
lean_inc(v_fvarId_567_);
lean_del_object(v___x_571_);
lean_dec_ref_known(v_e_559_, 1);
v___y_593_ = v_a_560_;
v___y_594_ = v_a_561_;
v___y_595_ = v_a_562_;
v___y_596_ = v_a_563_;
goto v___jp_592_;
}
}
else
{
lean_object* v___x_608_; 
lean_dec_ref(v_value_573_);
lean_dec_ref_known(v_a_569_, 5);
lean_dec_ref(v_ctorTerm_558_);
if (v_isShared_572_ == 0)
{
lean_ctor_set(v___x_571_, 0, v_e_559_);
v___x_608_ = v___x_571_;
goto v_reusejp_607_;
}
else
{
lean_object* v_reuseFailAlloc_609_; 
v_reuseFailAlloc_609_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_609_, 0, v_e_559_);
v___x_608_ = v_reuseFailAlloc_609_;
goto v_reusejp_607_;
}
v_reusejp_607_:
{
return v___x_608_;
}
}
v___jp_575_:
{
if (v_trackZetaDelta_577_ == 0)
{
lean_object* v___x_581_; 
lean_dec(v_fvarId_567_);
v___x_581_ = l_Lean_Meta_whnfEasyCases___at___00Lean_Meta_whnfEasyCases___at___00Lean_Meta_whnfHeadPred___at___00Lean_Elab_ComputedFields_getComputedFieldValue_spec__0_spec__0_spec__2(v_ctorTerm_558_, v_value_573_, v___y_576_, v___y_578_, v___y_579_, v___y_580_);
return v___x_581_;
}
else
{
lean_object* v___x_582_; 
v___x_582_ = l_Lean_Meta_addZetaDeltaFVarId___redArg(v_fvarId_567_, v___y_578_);
if (lean_obj_tag(v___x_582_) == 0)
{
lean_object* v___x_583_; 
lean_dec_ref_known(v___x_582_, 1);
v___x_583_ = l_Lean_Meta_whnfEasyCases___at___00Lean_Meta_whnfEasyCases___at___00Lean_Meta_whnfHeadPred___at___00Lean_Elab_ComputedFields_getComputedFieldValue_spec__0_spec__0_spec__2(v_ctorTerm_558_, v_value_573_, v___y_576_, v___y_578_, v___y_579_, v___y_580_);
return v___x_583_;
}
else
{
lean_object* v_a_584_; lean_object* v___x_586_; uint8_t v_isShared_587_; uint8_t v_isSharedCheck_591_; 
lean_dec_ref(v_value_573_);
lean_dec_ref(v_ctorTerm_558_);
v_a_584_ = lean_ctor_get(v___x_582_, 0);
v_isSharedCheck_591_ = !lean_is_exclusive(v___x_582_);
if (v_isSharedCheck_591_ == 0)
{
v___x_586_ = v___x_582_;
v_isShared_587_ = v_isSharedCheck_591_;
goto v_resetjp_585_;
}
else
{
lean_inc(v_a_584_);
lean_dec(v___x_582_);
v___x_586_ = lean_box(0);
v_isShared_587_ = v_isSharedCheck_591_;
goto v_resetjp_585_;
}
v_resetjp_585_:
{
lean_object* v___x_589_; 
if (v_isShared_587_ == 0)
{
v___x_589_ = v___x_586_;
goto v_reusejp_588_;
}
else
{
lean_object* v_reuseFailAlloc_590_; 
v_reuseFailAlloc_590_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_590_, 0, v_a_584_);
v___x_589_ = v_reuseFailAlloc_590_;
goto v_reusejp_588_;
}
v_reusejp_588_:
{
return v___x_589_;
}
}
}
}
}
v___jp_592_:
{
uint8_t v_trackZetaDelta_597_; 
v_trackZetaDelta_597_ = lean_ctor_get_uint8(v___y_593_, sizeof(void*)*7);
v___y_576_ = v___y_593_;
v_trackZetaDelta_577_ = v_trackZetaDelta_597_;
v___y_578_ = v___y_594_;
v___y_579_ = v___y_595_;
v___y_580_ = v___y_596_;
goto v___jp_575_;
}
}
else
{
lean_object* v___x_611_; 
lean_dec(v_a_569_);
lean_dec_ref(v_ctorTerm_558_);
if (v_isShared_572_ == 0)
{
lean_ctor_set(v___x_571_, 0, v_e_559_);
v___x_611_ = v___x_571_;
goto v_reusejp_610_;
}
else
{
lean_object* v_reuseFailAlloc_612_; 
v_reuseFailAlloc_612_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_612_, 0, v_e_559_);
v___x_611_ = v_reuseFailAlloc_612_;
goto v_reusejp_610_;
}
v_reusejp_610_:
{
return v___x_611_;
}
}
}
}
else
{
lean_object* v_a_614_; lean_object* v___x_616_; uint8_t v_isShared_617_; uint8_t v_isSharedCheck_621_; 
lean_dec_ref_known(v_e_559_, 1);
lean_dec_ref(v_ctorTerm_558_);
v_a_614_ = lean_ctor_get(v___x_568_, 0);
v_isSharedCheck_621_ = !lean_is_exclusive(v___x_568_);
if (v_isSharedCheck_621_ == 0)
{
v___x_616_ = v___x_568_;
v_isShared_617_ = v_isSharedCheck_621_;
goto v_resetjp_615_;
}
else
{
lean_inc(v_a_614_);
lean_dec(v___x_568_);
v___x_616_ = lean_box(0);
v_isShared_617_ = v_isSharedCheck_621_;
goto v_resetjp_615_;
}
v_resetjp_615_:
{
lean_object* v___x_619_; 
if (v_isShared_617_ == 0)
{
v___x_619_ = v___x_616_;
goto v_reusejp_618_;
}
else
{
lean_object* v_reuseFailAlloc_620_; 
v_reuseFailAlloc_620_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_620_, 0, v_a_614_);
v___x_619_ = v_reuseFailAlloc_620_;
goto v_reusejp_618_;
}
v_reusejp_618_:
{
return v___x_619_;
}
}
}
}
case 2:
{
lean_object* v_mvarId_622_; lean_object* v___x_623_; 
v_mvarId_622_ = lean_ctor_get(v_e_559_, 0);
v___x_623_ = l_Lean_getExprMVarAssignment_x3f___at___00Lean_Meta_whnfEasyCases___at___00Lean_Meta_whnfHeadPred___at___00Lean_Elab_ComputedFields_getComputedFieldValue_spec__0_spec__0_spec__4___redArg(v_mvarId_622_, v_a_561_);
if (lean_obj_tag(v___x_623_) == 0)
{
lean_object* v_a_624_; lean_object* v___x_626_; uint8_t v_isShared_627_; uint8_t v_isSharedCheck_633_; 
v_a_624_ = lean_ctor_get(v___x_623_, 0);
v_isSharedCheck_633_ = !lean_is_exclusive(v___x_623_);
if (v_isSharedCheck_633_ == 0)
{
v___x_626_ = v___x_623_;
v_isShared_627_ = v_isSharedCheck_633_;
goto v_resetjp_625_;
}
else
{
lean_inc(v_a_624_);
lean_dec(v___x_623_);
v___x_626_ = lean_box(0);
v_isShared_627_ = v_isSharedCheck_633_;
goto v_resetjp_625_;
}
v_resetjp_625_:
{
if (lean_obj_tag(v_a_624_) == 0)
{
lean_object* v___x_629_; 
lean_dec_ref(v_ctorTerm_558_);
if (v_isShared_627_ == 0)
{
lean_ctor_set(v___x_626_, 0, v_e_559_);
v___x_629_ = v___x_626_;
goto v_reusejp_628_;
}
else
{
lean_object* v_reuseFailAlloc_630_; 
v_reuseFailAlloc_630_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_630_, 0, v_e_559_);
v___x_629_ = v_reuseFailAlloc_630_;
goto v_reusejp_628_;
}
v_reusejp_628_:
{
return v___x_629_;
}
}
else
{
lean_object* v_val_631_; lean_object* v___x_632_; 
lean_del_object(v___x_626_);
lean_dec_ref_known(v_e_559_, 1);
v_val_631_ = lean_ctor_get(v_a_624_, 0);
lean_inc(v_val_631_);
lean_dec_ref_known(v_a_624_, 1);
v___x_632_ = l_Lean_Meta_whnfEasyCases___at___00Lean_Meta_whnfEasyCases___at___00Lean_Meta_whnfHeadPred___at___00Lean_Elab_ComputedFields_getComputedFieldValue_spec__0_spec__0_spec__2(v_ctorTerm_558_, v_val_631_, v_a_560_, v_a_561_, v_a_562_, v_a_563_);
return v___x_632_;
}
}
}
else
{
lean_object* v_a_634_; lean_object* v___x_636_; uint8_t v_isShared_637_; uint8_t v_isSharedCheck_641_; 
lean_dec_ref_known(v_e_559_, 1);
lean_dec_ref(v_ctorTerm_558_);
v_a_634_ = lean_ctor_get(v___x_623_, 0);
v_isSharedCheck_641_ = !lean_is_exclusive(v___x_623_);
if (v_isSharedCheck_641_ == 0)
{
v___x_636_ = v___x_623_;
v_isShared_637_ = v_isSharedCheck_641_;
goto v_resetjp_635_;
}
else
{
lean_inc(v_a_634_);
lean_dec(v___x_623_);
v___x_636_ = lean_box(0);
v_isShared_637_ = v_isSharedCheck_641_;
goto v_resetjp_635_;
}
v_resetjp_635_:
{
lean_object* v___x_639_; 
if (v_isShared_637_ == 0)
{
v___x_639_ = v___x_636_;
goto v_reusejp_638_;
}
else
{
lean_object* v_reuseFailAlloc_640_; 
v_reuseFailAlloc_640_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_640_, 0, v_a_634_);
v___x_639_ = v_reuseFailAlloc_640_;
goto v_reusejp_638_;
}
v_reusejp_638_:
{
return v___x_639_;
}
}
}
}
case 3:
{
lean_object* v___x_642_; 
lean_dec_ref(v_ctorTerm_558_);
v___x_642_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_642_, 0, v_e_559_);
return v___x_642_;
}
case 6:
{
lean_object* v___x_643_; 
lean_dec_ref(v_ctorTerm_558_);
v___x_643_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_643_, 0, v_e_559_);
return v___x_643_;
}
case 7:
{
lean_object* v___x_644_; 
lean_dec_ref(v_ctorTerm_558_);
v___x_644_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_644_, 0, v_e_559_);
return v___x_644_;
}
case 9:
{
lean_object* v___x_645_; 
lean_dec_ref(v_ctorTerm_558_);
v___x_645_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_645_, 0, v_e_559_);
return v___x_645_;
}
case 10:
{
lean_object* v_expr_646_; lean_object* v___x_647_; 
v_expr_646_ = lean_ctor_get(v_e_559_, 1);
lean_inc_ref(v_expr_646_);
lean_dec_ref_known(v_e_559_, 2);
v___x_647_ = l_Lean_Meta_whnfEasyCases___at___00Lean_Meta_whnfEasyCases___at___00Lean_Meta_whnfHeadPred___at___00Lean_Elab_ComputedFields_getComputedFieldValue_spec__0_spec__0_spec__2(v_ctorTerm_558_, v_expr_646_, v_a_560_, v_a_561_, v_a_562_, v_a_563_);
return v___x_647_;
}
default: 
{
lean_object* v___x_648_; 
v___x_648_ = l___private_Lean_Meta_WHNF_0__Lean_Meta_whnfCore_go(v_e_559_, v_a_560_, v_a_561_, v_a_562_, v_a_563_);
if (lean_obj_tag(v___x_648_) == 0)
{
lean_object* v_a_649_; uint8_t v___x_650_; 
v_a_649_ = lean_ctor_get(v___x_648_, 0);
lean_inc_ref(v_ctorTerm_558_);
v___x_650_ = l_Lean_Expr_occurs(v_ctorTerm_558_, v_a_649_);
if (v___x_650_ == 0)
{
lean_dec_ref(v_ctorTerm_558_);
return v___x_648_;
}
else
{
uint8_t v___x_651_; lean_object* v___x_652_; 
lean_inc_n(v_a_649_, 2);
lean_dec_ref_known(v___x_648_, 1);
v___x_651_ = 0;
v___x_652_ = l_Lean_Meta_unfoldDefinition_x3f(v_a_649_, v___x_651_, v_a_560_, v_a_561_, v_a_562_, v_a_563_);
if (lean_obj_tag(v___x_652_) == 0)
{
lean_object* v_a_653_; lean_object* v___x_655_; uint8_t v_isShared_656_; uint8_t v_isSharedCheck_662_; 
v_a_653_ = lean_ctor_get(v___x_652_, 0);
v_isSharedCheck_662_ = !lean_is_exclusive(v___x_652_);
if (v_isSharedCheck_662_ == 0)
{
v___x_655_ = v___x_652_;
v_isShared_656_ = v_isSharedCheck_662_;
goto v_resetjp_654_;
}
else
{
lean_inc(v_a_653_);
lean_dec(v___x_652_);
v___x_655_ = lean_box(0);
v_isShared_656_ = v_isSharedCheck_662_;
goto v_resetjp_654_;
}
v_resetjp_654_:
{
if (lean_obj_tag(v_a_653_) == 0)
{
lean_object* v___x_658_; 
lean_dec_ref(v_ctorTerm_558_);
if (v_isShared_656_ == 0)
{
lean_ctor_set(v___x_655_, 0, v_a_649_);
v___x_658_ = v___x_655_;
goto v_reusejp_657_;
}
else
{
lean_object* v_reuseFailAlloc_659_; 
v_reuseFailAlloc_659_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_659_, 0, v_a_649_);
v___x_658_ = v_reuseFailAlloc_659_;
goto v_reusejp_657_;
}
v_reusejp_657_:
{
return v___x_658_;
}
}
else
{
lean_object* v_val_660_; lean_object* v___x_661_; 
lean_del_object(v___x_655_);
lean_dec(v_a_649_);
v_val_660_ = lean_ctor_get(v_a_653_, 0);
lean_inc(v_val_660_);
lean_dec_ref_known(v_a_653_, 1);
v___x_661_ = l_Lean_Meta_whnfHeadPred___at___00Lean_Elab_ComputedFields_getComputedFieldValue_spec__0(v_ctorTerm_558_, v_val_660_, v_a_560_, v_a_561_, v_a_562_, v_a_563_);
return v___x_661_;
}
}
}
else
{
lean_object* v_a_663_; lean_object* v___x_665_; uint8_t v_isShared_666_; uint8_t v_isSharedCheck_670_; 
lean_dec(v_a_649_);
lean_dec_ref(v_ctorTerm_558_);
v_a_663_ = lean_ctor_get(v___x_652_, 0);
v_isSharedCheck_670_ = !lean_is_exclusive(v___x_652_);
if (v_isSharedCheck_670_ == 0)
{
v___x_665_ = v___x_652_;
v_isShared_666_ = v_isSharedCheck_670_;
goto v_resetjp_664_;
}
else
{
lean_inc(v_a_663_);
lean_dec(v___x_652_);
v___x_665_ = lean_box(0);
v_isShared_666_ = v_isSharedCheck_670_;
goto v_resetjp_664_;
}
v_resetjp_664_:
{
lean_object* v___x_668_; 
if (v_isShared_666_ == 0)
{
v___x_668_ = v___x_665_;
goto v_reusejp_667_;
}
else
{
lean_object* v_reuseFailAlloc_669_; 
v_reuseFailAlloc_669_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_669_, 0, v_a_663_);
v___x_668_ = v_reuseFailAlloc_669_;
goto v_reusejp_667_;
}
v_reusejp_667_:
{
return v___x_668_;
}
}
}
}
}
else
{
lean_dec_ref(v_ctorTerm_558_);
return v___x_648_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_whnfHeadPred___at___00Lean_Elab_ComputedFields_getComputedFieldValue_spec__0(lean_object* v_ctorTerm_671_, lean_object* v_e_672_, lean_object* v_a_673_, lean_object* v_a_674_, lean_object* v_a_675_, lean_object* v_a_676_){
_start:
{
lean_object* v___x_678_; 
v___x_678_ = l_Lean_Meta_whnfEasyCases___at___00Lean_Meta_whnfHeadPred___at___00Lean_Elab_ComputedFields_getComputedFieldValue_spec__0_spec__0(v_ctorTerm_671_, v_e_672_, v_a_673_, v_a_674_, v_a_675_, v_a_676_);
return v___x_678_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_whnfHeadPred___at___00Lean_Elab_ComputedFields_getComputedFieldValue_spec__0___boxed(lean_object* v_ctorTerm_679_, lean_object* v_e_680_, lean_object* v_a_681_, lean_object* v_a_682_, lean_object* v_a_683_, lean_object* v_a_684_, lean_object* v_a_685_){
_start:
{
lean_object* v_res_686_; 
v_res_686_ = l_Lean_Meta_whnfHeadPred___at___00Lean_Elab_ComputedFields_getComputedFieldValue_spec__0(v_ctorTerm_679_, v_e_680_, v_a_681_, v_a_682_, v_a_683_, v_a_684_);
lean_dec(v_a_684_);
lean_dec_ref(v_a_683_);
lean_dec(v_a_682_);
lean_dec_ref(v_a_681_);
return v_res_686_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_whnfEasyCases___at___00Lean_Meta_whnfEasyCases___at___00Lean_Meta_whnfHeadPred___at___00Lean_Elab_ComputedFields_getComputedFieldValue_spec__0_spec__0_spec__2___boxed(lean_object* v_ctorTerm_687_, lean_object* v_e_688_, lean_object* v_a_689_, lean_object* v_a_690_, lean_object* v_a_691_, lean_object* v_a_692_, lean_object* v_a_693_){
_start:
{
lean_object* v_res_694_; 
v_res_694_ = l_Lean_Meta_whnfEasyCases___at___00Lean_Meta_whnfEasyCases___at___00Lean_Meta_whnfHeadPred___at___00Lean_Elab_ComputedFields_getComputedFieldValue_spec__0_spec__0_spec__2(v_ctorTerm_687_, v_e_688_, v_a_689_, v_a_690_, v_a_691_, v_a_692_);
lean_dec(v_a_692_);
lean_dec_ref(v_a_691_);
lean_dec(v_a_690_);
lean_dec_ref(v_a_689_);
return v_res_694_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_whnfEasyCases___at___00Lean_Meta_whnfHeadPred___at___00Lean_Elab_ComputedFields_getComputedFieldValue_spec__0_spec__0___boxed(lean_object* v_ctorTerm_695_, lean_object* v_e_696_, lean_object* v_a_697_, lean_object* v_a_698_, lean_object* v_a_699_, lean_object* v_a_700_, lean_object* v_a_701_){
_start:
{
lean_object* v_res_702_; 
v_res_702_ = l_Lean_Meta_whnfEasyCases___at___00Lean_Meta_whnfHeadPred___at___00Lean_Elab_ComputedFields_getComputedFieldValue_spec__0_spec__0(v_ctorTerm_695_, v_e_696_, v_a_697_, v_a_698_, v_a_699_, v_a_700_);
lean_dec(v_a_700_);
lean_dec_ref(v_a_699_);
lean_dec(v_a_698_);
lean_dec_ref(v_a_697_);
return v_res_702_;
}
}
static lean_object* _init_l_Lean_getConstInfoInduct___at___00Lean_Elab_ComputedFields_getComputedFieldValue_spec__3___closed__1(void){
_start:
{
lean_object* v___x_704_; lean_object* v___x_705_; 
v___x_704_ = ((lean_object*)(l_Lean_getConstInfoInduct___at___00Lean_Elab_ComputedFields_getComputedFieldValue_spec__3___closed__0));
v___x_705_ = l_Lean_stringToMessageData(v___x_704_);
return v___x_705_;
}
}
LEAN_EXPORT lean_object* l_Lean_getConstInfoInduct___at___00Lean_Elab_ComputedFields_getComputedFieldValue_spec__3(lean_object* v_constName_706_, lean_object* v___y_707_, lean_object* v___y_708_, lean_object* v___y_709_, lean_object* v___y_710_){
_start:
{
lean_object* v___x_712_; lean_object* v_env_713_; lean_object* v___x_714_; 
v___x_712_ = lean_st_ref_get(v___y_710_);
v_env_713_ = lean_ctor_get(v___x_712_, 0);
lean_inc_ref(v_env_713_);
lean_dec(v___x_712_);
v___x_714_ = l_Lean_isInductiveCore_x3f(v_env_713_, v_constName_706_);
lean_dec_ref(v_env_713_);
if (lean_obj_tag(v___x_714_) == 0)
{
lean_object* v___x_715_; uint8_t v___x_716_; lean_object* v___x_717_; lean_object* v___x_718_; lean_object* v___x_719_; lean_object* v___x_720_; lean_object* v___x_721_; 
v___x_715_ = lean_obj_once(&l_Lean_getConstInfoCtor___at___00Lean_Elab_ComputedFields_isScalarField_spec__0___closed__1, &l_Lean_getConstInfoCtor___at___00Lean_Elab_ComputedFields_isScalarField_spec__0___closed__1_once, _init_l_Lean_getConstInfoCtor___at___00Lean_Elab_ComputedFields_isScalarField_spec__0___closed__1);
v___x_716_ = 0;
v___x_717_ = l_Lean_MessageData_ofConstName(v_constName_706_, v___x_716_);
v___x_718_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_718_, 0, v___x_715_);
lean_ctor_set(v___x_718_, 1, v___x_717_);
v___x_719_ = lean_obj_once(&l_Lean_getConstInfoInduct___at___00Lean_Elab_ComputedFields_getComputedFieldValue_spec__3___closed__1, &l_Lean_getConstInfoInduct___at___00Lean_Elab_ComputedFields_getComputedFieldValue_spec__3___closed__1_once, _init_l_Lean_getConstInfoInduct___at___00Lean_Elab_ComputedFields_getComputedFieldValue_spec__3___closed__1);
v___x_720_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_720_, 0, v___x_718_);
lean_ctor_set(v___x_720_, 1, v___x_719_);
v___x_721_ = l_Lean_throwError___at___00Lean_Elab_ComputedFields_getComputedFieldValue_spec__1___redArg(v___x_720_, v___y_707_, v___y_708_, v___y_709_, v___y_710_);
return v___x_721_;
}
else
{
lean_object* v_val_722_; lean_object* v___x_724_; uint8_t v_isShared_725_; uint8_t v_isSharedCheck_729_; 
lean_dec(v_constName_706_);
v_val_722_ = lean_ctor_get(v___x_714_, 0);
v_isSharedCheck_729_ = !lean_is_exclusive(v___x_714_);
if (v_isSharedCheck_729_ == 0)
{
v___x_724_ = v___x_714_;
v_isShared_725_ = v_isSharedCheck_729_;
goto v_resetjp_723_;
}
else
{
lean_inc(v_val_722_);
lean_dec(v___x_714_);
v___x_724_ = lean_box(0);
v_isShared_725_ = v_isSharedCheck_729_;
goto v_resetjp_723_;
}
v_resetjp_723_:
{
lean_object* v___x_727_; 
if (v_isShared_725_ == 0)
{
lean_ctor_set_tag(v___x_724_, 0);
v___x_727_ = v___x_724_;
goto v_reusejp_726_;
}
else
{
lean_object* v_reuseFailAlloc_728_; 
v_reuseFailAlloc_728_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_728_, 0, v_val_722_);
v___x_727_ = v_reuseFailAlloc_728_;
goto v_reusejp_726_;
}
v_reusejp_726_:
{
return v___x_727_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_getConstInfoInduct___at___00Lean_Elab_ComputedFields_getComputedFieldValue_spec__3___boxed(lean_object* v_constName_730_, lean_object* v___y_731_, lean_object* v___y_732_, lean_object* v___y_733_, lean_object* v___y_734_, lean_object* v___y_735_){
_start:
{
lean_object* v_res_736_; 
v_res_736_ = l_Lean_getConstInfoInduct___at___00Lean_Elab_ComputedFields_getComputedFieldValue_spec__3(v_constName_730_, v___y_731_, v___y_732_, v___y_733_, v___y_734_);
lean_dec(v___y_734_);
lean_dec_ref(v___y_733_);
lean_dec(v___y_732_);
lean_dec_ref(v___y_731_);
return v_res_736_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00Lean_getConstInfoCtor___at___00Lean_Elab_ComputedFields_getComputedFieldValue_spec__2_spec__4(lean_object* v_msg_739_, lean_object* v___y_740_, lean_object* v___y_741_, lean_object* v___y_742_, lean_object* v___y_743_){
_start:
{
lean_object* v___x_745_; lean_object* v___x_746_; lean_object* v_toApplicative_747_; lean_object* v___x_749_; uint8_t v_isShared_750_; uint8_t v_isSharedCheck_808_; 
v___x_745_ = lean_obj_once(&l_panic___at___00Lean_getConstInfoCtor___at___00Lean_Elab_ComputedFields_isScalarField_spec__0_spec__0___closed__0, &l_panic___at___00Lean_getConstInfoCtor___at___00Lean_Elab_ComputedFields_isScalarField_spec__0_spec__0___closed__0_once, _init_l_panic___at___00Lean_getConstInfoCtor___at___00Lean_Elab_ComputedFields_isScalarField_spec__0_spec__0___closed__0);
v___x_746_ = l_StateRefT_x27_instMonad___redArg(v___x_745_);
v_toApplicative_747_ = lean_ctor_get(v___x_746_, 0);
v_isSharedCheck_808_ = !lean_is_exclusive(v___x_746_);
if (v_isSharedCheck_808_ == 0)
{
lean_object* v_unused_809_; 
v_unused_809_ = lean_ctor_get(v___x_746_, 1);
lean_dec(v_unused_809_);
v___x_749_ = v___x_746_;
v_isShared_750_ = v_isSharedCheck_808_;
goto v_resetjp_748_;
}
else
{
lean_inc(v_toApplicative_747_);
lean_dec(v___x_746_);
v___x_749_ = lean_box(0);
v_isShared_750_ = v_isSharedCheck_808_;
goto v_resetjp_748_;
}
v_resetjp_748_:
{
lean_object* v_toFunctor_751_; lean_object* v_toSeq_752_; lean_object* v_toSeqLeft_753_; lean_object* v_toSeqRight_754_; lean_object* v___x_756_; uint8_t v_isShared_757_; uint8_t v_isSharedCheck_806_; 
v_toFunctor_751_ = lean_ctor_get(v_toApplicative_747_, 0);
v_toSeq_752_ = lean_ctor_get(v_toApplicative_747_, 2);
v_toSeqLeft_753_ = lean_ctor_get(v_toApplicative_747_, 3);
v_toSeqRight_754_ = lean_ctor_get(v_toApplicative_747_, 4);
v_isSharedCheck_806_ = !lean_is_exclusive(v_toApplicative_747_);
if (v_isSharedCheck_806_ == 0)
{
lean_object* v_unused_807_; 
v_unused_807_ = lean_ctor_get(v_toApplicative_747_, 1);
lean_dec(v_unused_807_);
v___x_756_ = v_toApplicative_747_;
v_isShared_757_ = v_isSharedCheck_806_;
goto v_resetjp_755_;
}
else
{
lean_inc(v_toSeqRight_754_);
lean_inc(v_toSeqLeft_753_);
lean_inc(v_toSeq_752_);
lean_inc(v_toFunctor_751_);
lean_dec(v_toApplicative_747_);
v___x_756_ = lean_box(0);
v_isShared_757_ = v_isSharedCheck_806_;
goto v_resetjp_755_;
}
v_resetjp_755_:
{
lean_object* v___f_758_; lean_object* v___f_759_; lean_object* v___f_760_; lean_object* v___f_761_; lean_object* v___x_762_; lean_object* v___f_763_; lean_object* v___f_764_; lean_object* v___f_765_; lean_object* v___x_767_; 
v___f_758_ = ((lean_object*)(l_panic___at___00Lean_getConstInfoCtor___at___00Lean_Elab_ComputedFields_isScalarField_spec__0_spec__0___closed__1));
v___f_759_ = ((lean_object*)(l_panic___at___00Lean_getConstInfoCtor___at___00Lean_Elab_ComputedFields_isScalarField_spec__0_spec__0___closed__2));
lean_inc_ref(v_toFunctor_751_);
v___f_760_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__0), 6, 1);
lean_closure_set(v___f_760_, 0, v_toFunctor_751_);
v___f_761_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_761_, 0, v_toFunctor_751_);
v___x_762_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_762_, 0, v___f_760_);
lean_ctor_set(v___x_762_, 1, v___f_761_);
v___f_763_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_763_, 0, v_toSeqRight_754_);
v___f_764_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__3), 6, 1);
lean_closure_set(v___f_764_, 0, v_toSeqLeft_753_);
v___f_765_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__4), 6, 1);
lean_closure_set(v___f_765_, 0, v_toSeq_752_);
if (v_isShared_757_ == 0)
{
lean_ctor_set(v___x_756_, 4, v___f_763_);
lean_ctor_set(v___x_756_, 3, v___f_764_);
lean_ctor_set(v___x_756_, 2, v___f_765_);
lean_ctor_set(v___x_756_, 1, v___f_758_);
lean_ctor_set(v___x_756_, 0, v___x_762_);
v___x_767_ = v___x_756_;
goto v_reusejp_766_;
}
else
{
lean_object* v_reuseFailAlloc_805_; 
v_reuseFailAlloc_805_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_805_, 0, v___x_762_);
lean_ctor_set(v_reuseFailAlloc_805_, 1, v___f_758_);
lean_ctor_set(v_reuseFailAlloc_805_, 2, v___f_765_);
lean_ctor_set(v_reuseFailAlloc_805_, 3, v___f_764_);
lean_ctor_set(v_reuseFailAlloc_805_, 4, v___f_763_);
v___x_767_ = v_reuseFailAlloc_805_;
goto v_reusejp_766_;
}
v_reusejp_766_:
{
lean_object* v___x_769_; 
if (v_isShared_750_ == 0)
{
lean_ctor_set(v___x_749_, 1, v___f_759_);
lean_ctor_set(v___x_749_, 0, v___x_767_);
v___x_769_ = v___x_749_;
goto v_reusejp_768_;
}
else
{
lean_object* v_reuseFailAlloc_804_; 
v_reuseFailAlloc_804_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_804_, 0, v___x_767_);
lean_ctor_set(v_reuseFailAlloc_804_, 1, v___f_759_);
v___x_769_ = v_reuseFailAlloc_804_;
goto v_reusejp_768_;
}
v_reusejp_768_:
{
lean_object* v___x_770_; lean_object* v_toApplicative_771_; lean_object* v___x_773_; uint8_t v_isShared_774_; uint8_t v_isSharedCheck_802_; 
v___x_770_ = l_StateRefT_x27_instMonad___redArg(v___x_769_);
v_toApplicative_771_ = lean_ctor_get(v___x_770_, 0);
v_isSharedCheck_802_ = !lean_is_exclusive(v___x_770_);
if (v_isSharedCheck_802_ == 0)
{
lean_object* v_unused_803_; 
v_unused_803_ = lean_ctor_get(v___x_770_, 1);
lean_dec(v_unused_803_);
v___x_773_ = v___x_770_;
v_isShared_774_ = v_isSharedCheck_802_;
goto v_resetjp_772_;
}
else
{
lean_inc(v_toApplicative_771_);
lean_dec(v___x_770_);
v___x_773_ = lean_box(0);
v_isShared_774_ = v_isSharedCheck_802_;
goto v_resetjp_772_;
}
v_resetjp_772_:
{
lean_object* v_toFunctor_775_; lean_object* v_toSeq_776_; lean_object* v_toSeqLeft_777_; lean_object* v_toSeqRight_778_; lean_object* v___x_780_; uint8_t v_isShared_781_; uint8_t v_isSharedCheck_800_; 
v_toFunctor_775_ = lean_ctor_get(v_toApplicative_771_, 0);
v_toSeq_776_ = lean_ctor_get(v_toApplicative_771_, 2);
v_toSeqLeft_777_ = lean_ctor_get(v_toApplicative_771_, 3);
v_toSeqRight_778_ = lean_ctor_get(v_toApplicative_771_, 4);
v_isSharedCheck_800_ = !lean_is_exclusive(v_toApplicative_771_);
if (v_isSharedCheck_800_ == 0)
{
lean_object* v_unused_801_; 
v_unused_801_ = lean_ctor_get(v_toApplicative_771_, 1);
lean_dec(v_unused_801_);
v___x_780_ = v_toApplicative_771_;
v_isShared_781_ = v_isSharedCheck_800_;
goto v_resetjp_779_;
}
else
{
lean_inc(v_toSeqRight_778_);
lean_inc(v_toSeqLeft_777_);
lean_inc(v_toSeq_776_);
lean_inc(v_toFunctor_775_);
lean_dec(v_toApplicative_771_);
v___x_780_ = lean_box(0);
v_isShared_781_ = v_isSharedCheck_800_;
goto v_resetjp_779_;
}
v_resetjp_779_:
{
lean_object* v___f_782_; lean_object* v___f_783_; lean_object* v___f_784_; lean_object* v___f_785_; lean_object* v___x_786_; lean_object* v___f_787_; lean_object* v___f_788_; lean_object* v___f_789_; lean_object* v___x_791_; 
v___f_782_ = ((lean_object*)(l_panic___at___00Lean_getConstInfoCtor___at___00Lean_Elab_ComputedFields_getComputedFieldValue_spec__2_spec__4___closed__0));
v___f_783_ = ((lean_object*)(l_panic___at___00Lean_getConstInfoCtor___at___00Lean_Elab_ComputedFields_getComputedFieldValue_spec__2_spec__4___closed__1));
lean_inc_ref(v_toFunctor_775_);
v___f_784_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__0), 6, 1);
lean_closure_set(v___f_784_, 0, v_toFunctor_775_);
v___f_785_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_785_, 0, v_toFunctor_775_);
v___x_786_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_786_, 0, v___f_784_);
lean_ctor_set(v___x_786_, 1, v___f_785_);
v___f_787_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_787_, 0, v_toSeqRight_778_);
v___f_788_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__3), 6, 1);
lean_closure_set(v___f_788_, 0, v_toSeqLeft_777_);
v___f_789_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__4), 6, 1);
lean_closure_set(v___f_789_, 0, v_toSeq_776_);
if (v_isShared_781_ == 0)
{
lean_ctor_set(v___x_780_, 4, v___f_787_);
lean_ctor_set(v___x_780_, 3, v___f_788_);
lean_ctor_set(v___x_780_, 2, v___f_789_);
lean_ctor_set(v___x_780_, 1, v___f_782_);
lean_ctor_set(v___x_780_, 0, v___x_786_);
v___x_791_ = v___x_780_;
goto v_reusejp_790_;
}
else
{
lean_object* v_reuseFailAlloc_799_; 
v_reuseFailAlloc_799_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_799_, 0, v___x_786_);
lean_ctor_set(v_reuseFailAlloc_799_, 1, v___f_782_);
lean_ctor_set(v_reuseFailAlloc_799_, 2, v___f_789_);
lean_ctor_set(v_reuseFailAlloc_799_, 3, v___f_788_);
lean_ctor_set(v_reuseFailAlloc_799_, 4, v___f_787_);
v___x_791_ = v_reuseFailAlloc_799_;
goto v_reusejp_790_;
}
v_reusejp_790_:
{
lean_object* v___x_793_; 
if (v_isShared_774_ == 0)
{
lean_ctor_set(v___x_773_, 1, v___f_783_);
lean_ctor_set(v___x_773_, 0, v___x_791_);
v___x_793_ = v___x_773_;
goto v_reusejp_792_;
}
else
{
lean_object* v_reuseFailAlloc_798_; 
v_reuseFailAlloc_798_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_798_, 0, v___x_791_);
lean_ctor_set(v_reuseFailAlloc_798_, 1, v___f_783_);
v___x_793_ = v_reuseFailAlloc_798_;
goto v_reusejp_792_;
}
v_reusejp_792_:
{
lean_object* v___x_794_; lean_object* v___x_795_; lean_object* v___x_3973__overap_796_; lean_object* v___x_797_; 
v___x_794_ = lean_box(0);
v___x_795_ = l_instInhabitedOfMonad___redArg(v___x_793_, v___x_794_);
v___x_3973__overap_796_ = lean_panic_fn_borrowed(v___x_795_, v_msg_739_);
lean_dec(v___x_795_);
lean_inc(v___y_743_);
lean_inc_ref(v___y_742_);
lean_inc(v___y_741_);
lean_inc_ref(v___y_740_);
v___x_797_ = lean_apply_5(v___x_3973__overap_796_, v___y_740_, v___y_741_, v___y_742_, v___y_743_, lean_box(0));
return v___x_797_;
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
LEAN_EXPORT lean_object* l_panic___at___00Lean_getConstInfoCtor___at___00Lean_Elab_ComputedFields_getComputedFieldValue_spec__2_spec__4___boxed(lean_object* v_msg_810_, lean_object* v___y_811_, lean_object* v___y_812_, lean_object* v___y_813_, lean_object* v___y_814_, lean_object* v___y_815_){
_start:
{
lean_object* v_res_816_; 
v_res_816_ = l_panic___at___00Lean_getConstInfoCtor___at___00Lean_Elab_ComputedFields_getComputedFieldValue_spec__2_spec__4(v_msg_810_, v___y_811_, v___y_812_, v___y_813_, v___y_814_);
lean_dec(v___y_814_);
lean_dec_ref(v___y_813_);
lean_dec(v___y_812_);
lean_dec_ref(v___y_811_);
return v_res_816_;
}
}
LEAN_EXPORT lean_object* l_Lean_getConstInfoCtor___at___00Lean_Elab_ComputedFields_getComputedFieldValue_spec__2(lean_object* v_constName_817_, lean_object* v___y_818_, lean_object* v___y_819_, lean_object* v___y_820_, lean_object* v___y_821_){
_start:
{
lean_object* v___x_831_; lean_object* v_env_832_; uint8_t v___x_833_; lean_object* v___x_834_; 
v___x_831_ = lean_st_ref_get(v___y_821_);
v_env_832_ = lean_ctor_get(v___x_831_, 0);
lean_inc_ref(v_env_832_);
lean_dec(v___x_831_);
v___x_833_ = 0;
v___x_834_ = l_Lean_Environment_findAsync_x3f(v_env_832_, v_constName_817_, v___x_833_);
lean_dec_ref(v_env_832_);
if (lean_obj_tag(v___x_834_) == 1)
{
lean_object* v_val_835_; uint8_t v_kind_836_; 
v_val_835_ = lean_ctor_get(v___x_834_, 0);
lean_inc(v_val_835_);
lean_dec_ref_known(v___x_834_, 1);
v_kind_836_ = lean_ctor_get_uint8(v_val_835_, sizeof(void*)*3);
if (v_kind_836_ == 6)
{
lean_object* v___x_837_; 
v___x_837_ = l_Lean_AsyncConstantInfo_toConstantInfo(v_val_835_);
if (lean_obj_tag(v___x_837_) == 6)
{
lean_object* v_val_838_; lean_object* v___x_840_; uint8_t v_isShared_841_; uint8_t v_isSharedCheck_845_; 
lean_dec(v_constName_817_);
v_val_838_ = lean_ctor_get(v___x_837_, 0);
v_isSharedCheck_845_ = !lean_is_exclusive(v___x_837_);
if (v_isSharedCheck_845_ == 0)
{
v___x_840_ = v___x_837_;
v_isShared_841_ = v_isSharedCheck_845_;
goto v_resetjp_839_;
}
else
{
lean_inc(v_val_838_);
lean_dec(v___x_837_);
v___x_840_ = lean_box(0);
v_isShared_841_ = v_isSharedCheck_845_;
goto v_resetjp_839_;
}
v_resetjp_839_:
{
lean_object* v___x_843_; 
if (v_isShared_841_ == 0)
{
lean_ctor_set_tag(v___x_840_, 0);
v___x_843_ = v___x_840_;
goto v_reusejp_842_;
}
else
{
lean_object* v_reuseFailAlloc_844_; 
v_reuseFailAlloc_844_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_844_, 0, v_val_838_);
v___x_843_ = v_reuseFailAlloc_844_;
goto v_reusejp_842_;
}
v_reusejp_842_:
{
return v___x_843_;
}
}
}
else
{
lean_object* v___x_846_; lean_object* v___x_847_; 
lean_dec_ref(v___x_837_);
v___x_846_ = lean_obj_once(&l_Lean_getConstInfoCtor___at___00Lean_Elab_ComputedFields_isScalarField_spec__0___closed__7, &l_Lean_getConstInfoCtor___at___00Lean_Elab_ComputedFields_isScalarField_spec__0___closed__7_once, _init_l_Lean_getConstInfoCtor___at___00Lean_Elab_ComputedFields_isScalarField_spec__0___closed__7);
v___x_847_ = l_panic___at___00Lean_getConstInfoCtor___at___00Lean_Elab_ComputedFields_getComputedFieldValue_spec__2_spec__4(v___x_846_, v___y_818_, v___y_819_, v___y_820_, v___y_821_);
if (lean_obj_tag(v___x_847_) == 0)
{
lean_object* v_a_848_; lean_object* v___x_850_; uint8_t v_isShared_851_; uint8_t v_isSharedCheck_856_; 
v_a_848_ = lean_ctor_get(v___x_847_, 0);
v_isSharedCheck_856_ = !lean_is_exclusive(v___x_847_);
if (v_isSharedCheck_856_ == 0)
{
v___x_850_ = v___x_847_;
v_isShared_851_ = v_isSharedCheck_856_;
goto v_resetjp_849_;
}
else
{
lean_inc(v_a_848_);
lean_dec(v___x_847_);
v___x_850_ = lean_box(0);
v_isShared_851_ = v_isSharedCheck_856_;
goto v_resetjp_849_;
}
v_resetjp_849_:
{
if (lean_obj_tag(v_a_848_) == 0)
{
lean_del_object(v___x_850_);
goto v___jp_823_;
}
else
{
lean_object* v_val_852_; lean_object* v___x_854_; 
lean_dec(v_constName_817_);
v_val_852_ = lean_ctor_get(v_a_848_, 0);
lean_inc(v_val_852_);
lean_dec_ref_known(v_a_848_, 1);
if (v_isShared_851_ == 0)
{
lean_ctor_set(v___x_850_, 0, v_val_852_);
v___x_854_ = v___x_850_;
goto v_reusejp_853_;
}
else
{
lean_object* v_reuseFailAlloc_855_; 
v_reuseFailAlloc_855_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_855_, 0, v_val_852_);
v___x_854_ = v_reuseFailAlloc_855_;
goto v_reusejp_853_;
}
v_reusejp_853_:
{
return v___x_854_;
}
}
}
}
else
{
lean_object* v_a_857_; lean_object* v___x_859_; uint8_t v_isShared_860_; uint8_t v_isSharedCheck_864_; 
lean_dec(v_constName_817_);
v_a_857_ = lean_ctor_get(v___x_847_, 0);
v_isSharedCheck_864_ = !lean_is_exclusive(v___x_847_);
if (v_isSharedCheck_864_ == 0)
{
v___x_859_ = v___x_847_;
v_isShared_860_ = v_isSharedCheck_864_;
goto v_resetjp_858_;
}
else
{
lean_inc(v_a_857_);
lean_dec(v___x_847_);
v___x_859_ = lean_box(0);
v_isShared_860_ = v_isSharedCheck_864_;
goto v_resetjp_858_;
}
v_resetjp_858_:
{
lean_object* v___x_862_; 
if (v_isShared_860_ == 0)
{
v___x_862_ = v___x_859_;
goto v_reusejp_861_;
}
else
{
lean_object* v_reuseFailAlloc_863_; 
v_reuseFailAlloc_863_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_863_, 0, v_a_857_);
v___x_862_ = v_reuseFailAlloc_863_;
goto v_reusejp_861_;
}
v_reusejp_861_:
{
return v___x_862_;
}
}
}
}
}
else
{
lean_dec(v_val_835_);
goto v___jp_823_;
}
}
else
{
lean_dec(v___x_834_);
goto v___jp_823_;
}
v___jp_823_:
{
lean_object* v___x_824_; uint8_t v___x_825_; lean_object* v___x_826_; lean_object* v___x_827_; lean_object* v___x_828_; lean_object* v___x_829_; lean_object* v___x_830_; 
v___x_824_ = lean_obj_once(&l_Lean_getConstInfoCtor___at___00Lean_Elab_ComputedFields_isScalarField_spec__0___closed__1, &l_Lean_getConstInfoCtor___at___00Lean_Elab_ComputedFields_isScalarField_spec__0___closed__1_once, _init_l_Lean_getConstInfoCtor___at___00Lean_Elab_ComputedFields_isScalarField_spec__0___closed__1);
v___x_825_ = 0;
v___x_826_ = l_Lean_MessageData_ofConstName(v_constName_817_, v___x_825_);
v___x_827_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_827_, 0, v___x_824_);
lean_ctor_set(v___x_827_, 1, v___x_826_);
v___x_828_ = lean_obj_once(&l_Lean_getConstInfoCtor___at___00Lean_Elab_ComputedFields_isScalarField_spec__0___closed__3, &l_Lean_getConstInfoCtor___at___00Lean_Elab_ComputedFields_isScalarField_spec__0___closed__3_once, _init_l_Lean_getConstInfoCtor___at___00Lean_Elab_ComputedFields_isScalarField_spec__0___closed__3);
v___x_829_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_829_, 0, v___x_827_);
lean_ctor_set(v___x_829_, 1, v___x_828_);
v___x_830_ = l_Lean_throwError___at___00Lean_Elab_ComputedFields_getComputedFieldValue_spec__1___redArg(v___x_829_, v___y_818_, v___y_819_, v___y_820_, v___y_821_);
return v___x_830_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_getConstInfoCtor___at___00Lean_Elab_ComputedFields_getComputedFieldValue_spec__2___boxed(lean_object* v_constName_865_, lean_object* v___y_866_, lean_object* v___y_867_, lean_object* v___y_868_, lean_object* v___y_869_, lean_object* v___y_870_){
_start:
{
lean_object* v_res_871_; 
v_res_871_ = l_Lean_getConstInfoCtor___at___00Lean_Elab_ComputedFields_getComputedFieldValue_spec__2(v_constName_865_, v___y_866_, v___y_867_, v___y_868_, v___y_869_);
lean_dec(v___y_869_);
lean_dec_ref(v___y_868_);
lean_dec(v___y_867_);
lean_dec_ref(v___y_866_);
return v_res_871_;
}
}
static lean_object* _init_l_Lean_Elab_ComputedFields_getComputedFieldValue___closed__1(void){
_start:
{
lean_object* v___x_873_; lean_object* v___x_874_; 
v___x_873_ = ((lean_object*)(l_Lean_Elab_ComputedFields_getComputedFieldValue___closed__0));
v___x_874_ = l_Lean_stringToMessageData(v___x_873_);
return v___x_874_;
}
}
static lean_object* _init_l_Lean_Elab_ComputedFields_getComputedFieldValue___closed__3(void){
_start:
{
lean_object* v___x_876_; lean_object* v___x_877_; 
v___x_876_ = ((lean_object*)(l_Lean_Elab_ComputedFields_getComputedFieldValue___closed__2));
v___x_877_ = l_Lean_stringToMessageData(v___x_876_);
return v___x_877_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_ComputedFields_getComputedFieldValue(lean_object* v_computedField_880_, lean_object* v_ctorTerm_881_, lean_object* v_a_882_, lean_object* v_a_883_, lean_object* v_a_884_, lean_object* v_a_885_){
_start:
{
lean_object* v___x_887_; lean_object* v_ctorName_888_; lean_object* v_val_890_; lean_object* v___y_891_; lean_object* v___y_892_; lean_object* v___y_893_; lean_object* v___y_894_; lean_object* v___x_906_; 
v___x_887_ = l_Lean_Expr_getAppFn(v_ctorTerm_881_);
v_ctorName_888_ = l_Lean_Expr_constName_x21(v___x_887_);
lean_dec_ref(v___x_887_);
lean_inc(v_ctorName_888_);
v___x_906_ = l_Lean_getConstInfoCtor___at___00Lean_Elab_ComputedFields_getComputedFieldValue_spec__2(v_ctorName_888_, v_a_882_, v_a_883_, v_a_884_, v_a_885_);
if (lean_obj_tag(v___x_906_) == 0)
{
lean_object* v_a_907_; lean_object* v_induct_908_; lean_object* v___x_909_; 
v_a_907_ = lean_ctor_get(v___x_906_, 0);
lean_inc(v_a_907_);
lean_dec_ref_known(v___x_906_, 1);
v_induct_908_ = lean_ctor_get(v_a_907_, 1);
lean_inc(v_induct_908_);
lean_dec(v_a_907_);
v___x_909_ = l_Lean_getConstInfoInduct___at___00Lean_Elab_ComputedFields_getComputedFieldValue_spec__3(v_induct_908_, v_a_882_, v_a_883_, v_a_884_, v_a_885_);
if (lean_obj_tag(v___x_909_) == 0)
{
lean_object* v_a_910_; lean_object* v_numParams_911_; lean_object* v_numIndices_912_; lean_object* v___x_913_; lean_object* v___x_914_; lean_object* v___x_915_; lean_object* v___x_916_; lean_object* v___x_917_; lean_object* v___x_918_; lean_object* v___x_919_; lean_object* v___x_920_; lean_object* v___x_921_; 
v_a_910_ = lean_ctor_get(v___x_909_, 0);
lean_inc(v_a_910_);
lean_dec_ref_known(v___x_909_, 1);
v_numParams_911_ = lean_ctor_get(v_a_910_, 1);
lean_inc(v_numParams_911_);
v_numIndices_912_ = lean_ctor_get(v_a_910_, 2);
lean_inc(v_numIndices_912_);
lean_dec(v_a_910_);
v___x_913_ = lean_nat_add(v_numParams_911_, v_numIndices_912_);
lean_dec(v_numIndices_912_);
lean_dec(v_numParams_911_);
v___x_914_ = lean_box(0);
v___x_915_ = lean_mk_array(v___x_913_, v___x_914_);
lean_inc_ref(v_ctorTerm_881_);
v___x_916_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_916_, 0, v_ctorTerm_881_);
v___x_917_ = lean_unsigned_to_nat(1u);
v___x_918_ = lean_mk_empty_array_with_capacity(v___x_917_);
v___x_919_ = lean_array_push(v___x_918_, v___x_916_);
v___x_920_ = l_Array_append___redArg(v___x_915_, v___x_919_);
lean_dec_ref(v___x_919_);
lean_inc(v_computedField_880_);
v___x_921_ = l_Lean_Meta_mkAppOptM(v_computedField_880_, v___x_920_, v_a_882_, v_a_883_, v_a_884_, v_a_885_);
if (lean_obj_tag(v___x_921_) == 0)
{
lean_object* v_a_922_; lean_object* v___x_923_; lean_object* v_env_924_; lean_object* v___x_925_; lean_object* v_toEnvExtension_926_; lean_object* v_asyncMode_927_; uint8_t v___x_928_; lean_object* v___x_929_; 
v_a_922_ = lean_ctor_get(v___x_921_, 0);
lean_inc(v_a_922_);
lean_dec_ref_known(v___x_921_, 1);
v___x_923_ = lean_st_ref_get(v_a_885_);
v_env_924_ = lean_ctor_get(v___x_923_, 0);
lean_inc_ref(v_env_924_);
lean_dec(v___x_923_);
v___x_925_ = l_Lean_Elab_WF_eqnInfoExt;
v_toEnvExtension_926_ = lean_ctor_get(v___x_925_, 0);
v_asyncMode_927_ = lean_ctor_get(v_toEnvExtension_926_, 2);
v___x_928_ = 0;
lean_inc(v_computedField_880_);
v___x_929_ = l_Lean_MapDeclarationExtension_find_x3f___redArg(v___x_925_, v_env_924_, v_computedField_880_, v_asyncMode_927_, v___x_928_);
lean_dec_ref(v_env_924_);
if (lean_obj_tag(v___x_929_) == 1)
{
lean_object* v_val_930_; lean_object* v_levelParams_931_; lean_object* v_value_932_; lean_object* v___x_933_; lean_object* v___x_934_; lean_object* v___x_935_; lean_object* v___y_937_; uint8_t v___x_939_; 
v_val_930_ = lean_ctor_get(v___x_929_, 0);
lean_inc(v_val_930_);
lean_dec_ref_known(v___x_929_, 1);
v_levelParams_931_ = lean_ctor_get(v_val_930_, 1);
lean_inc(v_levelParams_931_);
v_value_932_ = lean_ctor_get(v_val_930_, 3);
lean_inc_ref(v_value_932_);
lean_dec(v_val_930_);
v___x_933_ = l_Lean_Expr_getAppFn(v_a_922_);
v___x_934_ = l_Lean_Expr_constLevels_x21(v___x_933_);
lean_dec_ref(v___x_933_);
v___x_935_ = l_Lean_Expr_instantiateLevelParams(v_value_932_, v_levelParams_931_, v___x_934_);
lean_dec(v___x_934_);
lean_dec(v_levelParams_931_);
lean_dec_ref(v_value_932_);
v___x_939_ = l_Lean_Expr_isApp(v_a_922_);
if (v___x_939_ == 0)
{
lean_object* v___x_940_; 
lean_dec(v_a_922_);
v___x_940_ = ((lean_object*)(l_Lean_Elab_ComputedFields_getComputedFieldValue___closed__4));
v___y_937_ = v___x_940_;
goto v___jp_936_;
}
else
{
lean_object* v___x_941_; lean_object* v___x_942_; 
v___x_941_ = l_Lean_Expr_getAppNumArgs(v_a_922_);
v___x_942_ = l___private_Lean_Expr_0__Lean_Expr_getAppArgsAux(v___x_941_, v_a_922_);
lean_dec(v_a_922_);
lean_dec(v___x_941_);
v___y_937_ = v___x_942_;
goto v___jp_936_;
}
v___jp_936_:
{
lean_object* v___x_938_; 
v___x_938_ = l_Lean_mkAppN(v___x_935_, v___y_937_);
lean_dec_ref(v___y_937_);
v_val_890_ = v___x_938_;
v___y_891_ = v_a_882_;
v___y_892_ = v_a_883_;
v___y_893_ = v_a_884_;
v___y_894_ = v_a_885_;
goto v___jp_889_;
}
}
else
{
lean_object* v___x_943_; 
lean_dec(v___x_929_);
v___x_943_ = l_Lean_Meta_unfoldDefinition(v_a_922_, v_a_882_, v_a_883_, v_a_884_, v_a_885_);
if (lean_obj_tag(v___x_943_) == 0)
{
lean_object* v_a_944_; 
v_a_944_ = lean_ctor_get(v___x_943_, 0);
lean_inc(v_a_944_);
lean_dec_ref_known(v___x_943_, 1);
v_val_890_ = v_a_944_;
v___y_891_ = v_a_882_;
v___y_892_ = v_a_883_;
v___y_893_ = v_a_884_;
v___y_894_ = v_a_885_;
goto v___jp_889_;
}
else
{
lean_dec(v_ctorName_888_);
lean_dec_ref(v_ctorTerm_881_);
lean_dec(v_computedField_880_);
return v___x_943_;
}
}
}
else
{
lean_dec(v_ctorName_888_);
lean_dec_ref(v_ctorTerm_881_);
lean_dec(v_computedField_880_);
return v___x_921_;
}
}
else
{
lean_object* v_a_945_; lean_object* v___x_947_; uint8_t v_isShared_948_; uint8_t v_isSharedCheck_952_; 
lean_dec(v_ctorName_888_);
lean_dec_ref(v_ctorTerm_881_);
lean_dec(v_computedField_880_);
v_a_945_ = lean_ctor_get(v___x_909_, 0);
v_isSharedCheck_952_ = !lean_is_exclusive(v___x_909_);
if (v_isSharedCheck_952_ == 0)
{
v___x_947_ = v___x_909_;
v_isShared_948_ = v_isSharedCheck_952_;
goto v_resetjp_946_;
}
else
{
lean_inc(v_a_945_);
lean_dec(v___x_909_);
v___x_947_ = lean_box(0);
v_isShared_948_ = v_isSharedCheck_952_;
goto v_resetjp_946_;
}
v_resetjp_946_:
{
lean_object* v___x_950_; 
if (v_isShared_948_ == 0)
{
v___x_950_ = v___x_947_;
goto v_reusejp_949_;
}
else
{
lean_object* v_reuseFailAlloc_951_; 
v_reuseFailAlloc_951_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_951_, 0, v_a_945_);
v___x_950_ = v_reuseFailAlloc_951_;
goto v_reusejp_949_;
}
v_reusejp_949_:
{
return v___x_950_;
}
}
}
}
else
{
lean_object* v_a_953_; lean_object* v___x_955_; uint8_t v_isShared_956_; uint8_t v_isSharedCheck_960_; 
lean_dec(v_ctorName_888_);
lean_dec_ref(v_ctorTerm_881_);
lean_dec(v_computedField_880_);
v_a_953_ = lean_ctor_get(v___x_906_, 0);
v_isSharedCheck_960_ = !lean_is_exclusive(v___x_906_);
if (v_isSharedCheck_960_ == 0)
{
v___x_955_ = v___x_906_;
v_isShared_956_ = v_isSharedCheck_960_;
goto v_resetjp_954_;
}
else
{
lean_inc(v_a_953_);
lean_dec(v___x_906_);
v___x_955_ = lean_box(0);
v_isShared_956_ = v_isSharedCheck_960_;
goto v_resetjp_954_;
}
v_resetjp_954_:
{
lean_object* v___x_958_; 
if (v_isShared_956_ == 0)
{
v___x_958_ = v___x_955_;
goto v_reusejp_957_;
}
else
{
lean_object* v_reuseFailAlloc_959_; 
v_reuseFailAlloc_959_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_959_, 0, v_a_953_);
v___x_958_ = v_reuseFailAlloc_959_;
goto v_reusejp_957_;
}
v_reusejp_957_:
{
return v___x_958_;
}
}
}
v___jp_889_:
{
lean_object* v___x_895_; 
lean_inc_ref(v_ctorTerm_881_);
v___x_895_ = l_Lean_Meta_whnfHeadPred___at___00Lean_Elab_ComputedFields_getComputedFieldValue_spec__0(v_ctorTerm_881_, v_val_890_, v___y_891_, v___y_892_, v___y_893_, v___y_894_);
if (lean_obj_tag(v___x_895_) == 0)
{
lean_object* v_a_896_; uint8_t v___x_897_; 
v_a_896_ = lean_ctor_get(v___x_895_, 0);
v___x_897_ = l_Lean_Expr_occurs(v_ctorTerm_881_, v_a_896_);
if (v___x_897_ == 0)
{
lean_dec(v_ctorName_888_);
lean_dec(v_computedField_880_);
return v___x_895_;
}
else
{
lean_object* v___x_898_; lean_object* v___x_899_; lean_object* v___x_900_; lean_object* v___x_901_; lean_object* v___x_902_; lean_object* v___x_903_; lean_object* v___x_904_; lean_object* v___x_905_; 
lean_dec_ref_known(v___x_895_, 1);
v___x_898_ = lean_obj_once(&l_Lean_Elab_ComputedFields_getComputedFieldValue___closed__1, &l_Lean_Elab_ComputedFields_getComputedFieldValue___closed__1_once, _init_l_Lean_Elab_ComputedFields_getComputedFieldValue___closed__1);
v___x_899_ = l_Lean_MessageData_ofName(v_computedField_880_);
v___x_900_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_900_, 0, v___x_898_);
lean_ctor_set(v___x_900_, 1, v___x_899_);
v___x_901_ = lean_obj_once(&l_Lean_Elab_ComputedFields_getComputedFieldValue___closed__3, &l_Lean_Elab_ComputedFields_getComputedFieldValue___closed__3_once, _init_l_Lean_Elab_ComputedFields_getComputedFieldValue___closed__3);
v___x_902_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_902_, 0, v___x_900_);
lean_ctor_set(v___x_902_, 1, v___x_901_);
v___x_903_ = l_Lean_MessageData_ofName(v_ctorName_888_);
v___x_904_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_904_, 0, v___x_902_);
lean_ctor_set(v___x_904_, 1, v___x_903_);
v___x_905_ = l_Lean_throwError___at___00Lean_Elab_ComputedFields_getComputedFieldValue_spec__1___redArg(v___x_904_, v___y_891_, v___y_892_, v___y_893_, v___y_894_);
return v___x_905_;
}
}
else
{
lean_dec(v_ctorName_888_);
lean_dec_ref(v_ctorTerm_881_);
lean_dec(v_computedField_880_);
return v___x_895_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_ComputedFields_getComputedFieldValue___boxed(lean_object* v_computedField_961_, lean_object* v_ctorTerm_962_, lean_object* v_a_963_, lean_object* v_a_964_, lean_object* v_a_965_, lean_object* v_a_966_, lean_object* v_a_967_){
_start:
{
lean_object* v_res_968_; 
v_res_968_ = l_Lean_Elab_ComputedFields_getComputedFieldValue(v_computedField_961_, v_ctorTerm_962_, v_a_963_, v_a_964_, v_a_965_, v_a_966_);
lean_dec(v_a_966_);
lean_dec_ref(v_a_965_);
lean_dec(v_a_964_);
lean_dec_ref(v_a_963_);
return v_res_968_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Elab_ComputedFields_getComputedFieldValue_spec__1(lean_object* v_00_u03b1_969_, lean_object* v_msg_970_, lean_object* v___y_971_, lean_object* v___y_972_, lean_object* v___y_973_, lean_object* v___y_974_){
_start:
{
lean_object* v___x_976_; 
v___x_976_ = l_Lean_throwError___at___00Lean_Elab_ComputedFields_getComputedFieldValue_spec__1___redArg(v_msg_970_, v___y_971_, v___y_972_, v___y_973_, v___y_974_);
return v___x_976_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Elab_ComputedFields_getComputedFieldValue_spec__1___boxed(lean_object* v_00_u03b1_977_, lean_object* v_msg_978_, lean_object* v___y_979_, lean_object* v___y_980_, lean_object* v___y_981_, lean_object* v___y_982_, lean_object* v___y_983_){
_start:
{
lean_object* v_res_984_; 
v_res_984_ = l_Lean_throwError___at___00Lean_Elab_ComputedFields_getComputedFieldValue_spec__1(v_00_u03b1_977_, v_msg_978_, v___y_979_, v___y_980_, v___y_981_, v___y_982_);
lean_dec(v___y_982_);
lean_dec_ref(v___y_981_);
lean_dec(v___y_980_);
lean_dec_ref(v___y_979_);
return v_res_984_;
}
}
LEAN_EXPORT lean_object* l_Lean_getExprMVarAssignment_x3f___at___00Lean_Meta_whnfEasyCases___at___00Lean_Meta_whnfHeadPred___at___00Lean_Elab_ComputedFields_getComputedFieldValue_spec__0_spec__0_spec__4(lean_object* v_mvarId_985_, lean_object* v___y_986_, lean_object* v___y_987_, lean_object* v___y_988_, lean_object* v___y_989_){
_start:
{
lean_object* v___x_991_; 
v___x_991_ = l_Lean_getExprMVarAssignment_x3f___at___00Lean_Meta_whnfEasyCases___at___00Lean_Meta_whnfHeadPred___at___00Lean_Elab_ComputedFields_getComputedFieldValue_spec__0_spec__0_spec__4___redArg(v_mvarId_985_, v___y_987_);
return v___x_991_;
}
}
LEAN_EXPORT lean_object* l_Lean_getExprMVarAssignment_x3f___at___00Lean_Meta_whnfEasyCases___at___00Lean_Meta_whnfHeadPred___at___00Lean_Elab_ComputedFields_getComputedFieldValue_spec__0_spec__0_spec__4___boxed(lean_object* v_mvarId_992_, lean_object* v___y_993_, lean_object* v___y_994_, lean_object* v___y_995_, lean_object* v___y_996_, lean_object* v___y_997_){
_start:
{
lean_object* v_res_998_; 
v_res_998_ = l_Lean_getExprMVarAssignment_x3f___at___00Lean_Meta_whnfEasyCases___at___00Lean_Meta_whnfHeadPred___at___00Lean_Elab_ComputedFields_getComputedFieldValue_spec__0_spec__0_spec__4(v_mvarId_992_, v___y_993_, v___y_994_, v___y_995_, v___y_996_);
lean_dec(v___y_996_);
lean_dec_ref(v___y_995_);
lean_dec(v___y_994_);
lean_dec_ref(v___y_993_);
lean_dec(v_mvarId_992_);
return v_res_998_;
}
}
LEAN_EXPORT uint8_t l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_Meta_whnfEasyCases___at___00Lean_Meta_whnfHeadPred___at___00Lean_Elab_ComputedFields_getComputedFieldValue_spec__0_spec__0_spec__3(lean_object* v_00_u03b2_999_, lean_object* v_k_1000_, lean_object* v_t_1001_){
_start:
{
uint8_t v___x_1002_; 
v___x_1002_ = l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_Meta_whnfEasyCases___at___00Lean_Meta_whnfHeadPred___at___00Lean_Elab_ComputedFields_getComputedFieldValue_spec__0_spec__0_spec__3___redArg(v_k_1000_, v_t_1001_);
return v___x_1002_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_Meta_whnfEasyCases___at___00Lean_Meta_whnfHeadPred___at___00Lean_Elab_ComputedFields_getComputedFieldValue_spec__0_spec__0_spec__3___boxed(lean_object* v_00_u03b2_1003_, lean_object* v_k_1004_, lean_object* v_t_1005_){
_start:
{
uint8_t v_res_1006_; lean_object* v_r_1007_; 
v_res_1006_ = l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_Meta_whnfEasyCases___at___00Lean_Meta_whnfHeadPred___at___00Lean_Elab_ComputedFields_getComputedFieldValue_spec__0_spec__0_spec__3(v_00_u03b2_1003_, v_k_1004_, v_t_1005_);
lean_dec(v_t_1005_);
lean_dec(v_k_1004_);
v_r_1007_ = lean_box(v_res_1006_);
return v_r_1007_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Elab_ComputedFields_validateComputedFields_spec__1___redArg(lean_object* v_msg_1008_, lean_object* v___y_1009_, lean_object* v___y_1010_, lean_object* v___y_1011_, lean_object* v___y_1012_){
_start:
{
lean_object* v_ref_1014_; lean_object* v___x_1015_; lean_object* v_a_1016_; lean_object* v___x_1018_; uint8_t v_isShared_1019_; uint8_t v_isSharedCheck_1024_; 
v_ref_1014_ = lean_ctor_get(v___y_1011_, 2);
v___x_1015_ = l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_Elab_ComputedFields_getComputedFieldValue_spec__1_spec__2(v_msg_1008_, v___y_1009_, v___y_1010_, v___y_1011_, v___y_1012_);
v_a_1016_ = lean_ctor_get(v___x_1015_, 0);
v_isSharedCheck_1024_ = !lean_is_exclusive(v___x_1015_);
if (v_isSharedCheck_1024_ == 0)
{
v___x_1018_ = v___x_1015_;
v_isShared_1019_ = v_isSharedCheck_1024_;
goto v_resetjp_1017_;
}
else
{
lean_inc(v_a_1016_);
lean_dec(v___x_1015_);
v___x_1018_ = lean_box(0);
v_isShared_1019_ = v_isSharedCheck_1024_;
goto v_resetjp_1017_;
}
v_resetjp_1017_:
{
lean_object* v___x_1020_; lean_object* v___x_1022_; 
lean_inc(v_ref_1014_);
v___x_1020_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1020_, 0, v_ref_1014_);
lean_ctor_set(v___x_1020_, 1, v_a_1016_);
if (v_isShared_1019_ == 0)
{
lean_ctor_set_tag(v___x_1018_, 1);
lean_ctor_set(v___x_1018_, 0, v___x_1020_);
v___x_1022_ = v___x_1018_;
goto v_reusejp_1021_;
}
else
{
lean_object* v_reuseFailAlloc_1023_; 
v_reuseFailAlloc_1023_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1023_, 0, v___x_1020_);
v___x_1022_ = v_reuseFailAlloc_1023_;
goto v_reusejp_1021_;
}
v_reusejp_1021_:
{
return v___x_1022_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Elab_ComputedFields_validateComputedFields_spec__1___redArg___boxed(lean_object* v_msg_1025_, lean_object* v___y_1026_, lean_object* v___y_1027_, lean_object* v___y_1028_, lean_object* v___y_1029_, lean_object* v___y_1030_){
_start:
{
lean_object* v_res_1031_; 
v_res_1031_ = l_Lean_throwError___at___00Lean_Elab_ComputedFields_validateComputedFields_spec__1___redArg(v_msg_1025_, v___y_1026_, v___y_1027_, v___y_1028_, v___y_1029_);
lean_dec(v___y_1029_);
lean_dec_ref(v___y_1028_);
lean_dec(v___y_1027_);
lean_dec_ref(v___y_1026_);
return v_res_1031_;
}
}
static lean_object* _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_ComputedFields_validateComputedFields_spec__2___closed__1(void){
_start:
{
lean_object* v___x_1033_; lean_object* v___x_1034_; 
v___x_1033_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_ComputedFields_validateComputedFields_spec__2___closed__0));
v___x_1034_ = l_Lean_stringToMessageData(v___x_1033_);
return v___x_1034_;
}
}
static lean_object* _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_ComputedFields_validateComputedFields_spec__2___closed__3(void){
_start:
{
lean_object* v___x_1036_; lean_object* v___x_1037_; 
v___x_1036_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_ComputedFields_validateComputedFields_spec__2___closed__2));
v___x_1037_ = l_Lean_stringToMessageData(v___x_1036_);
return v___x_1037_;
}
}
static lean_object* _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_ComputedFields_validateComputedFields_spec__2___closed__5(void){
_start:
{
lean_object* v___x_1039_; lean_object* v___x_1040_; 
v___x_1039_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_ComputedFields_validateComputedFields_spec__2___closed__4));
v___x_1040_ = l_Lean_stringToMessageData(v___x_1039_);
return v___x_1040_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_ComputedFields_validateComputedFields_spec__2(lean_object* v_as_1041_, size_t v_sz_1042_, size_t v_i_1043_, lean_object* v_b_1044_, lean_object* v___y_1045_, lean_object* v___y_1046_, lean_object* v___y_1047_, lean_object* v___y_1048_, lean_object* v___y_1049_){
_start:
{
lean_object* v_a_1052_; uint8_t v___x_1056_; 
v___x_1056_ = lean_usize_dec_lt(v_i_1043_, v_sz_1042_);
if (v___x_1056_ == 0)
{
lean_object* v___x_1057_; 
v___x_1057_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1057_, 0, v_b_1044_);
return v___x_1057_;
}
else
{
lean_object* v___x_1058_; lean_object* v_a_1059_; lean_object* v___y_1061_; lean_object* v___y_1062_; lean_object* v___y_1063_; lean_object* v___y_1064_; lean_object* v___y_1065_; lean_object* v___x_1076_; lean_object* v_env_1077_; uint8_t v___x_1078_; 
v___x_1058_ = lean_box(0);
v_a_1059_ = lean_array_uget_borrowed(v_as_1041_, v_i_1043_);
v___x_1076_ = lean_st_ref_get(v___y_1049_);
v_env_1077_ = lean_ctor_get(v___x_1076_, 0);
lean_inc_ref(v_env_1077_);
lean_dec(v___x_1076_);
lean_inc(v_a_1059_);
v___x_1078_ = l_Lean_Compiler_hasMacroInlineAttribute(v_env_1077_, v_a_1059_);
lean_dec_ref(v_env_1077_);
if (v___x_1078_ == 0)
{
v___y_1061_ = v___y_1045_;
v___y_1062_ = v___y_1046_;
v___y_1063_ = v___y_1047_;
v___y_1064_ = v___y_1048_;
v___y_1065_ = v___y_1049_;
goto v___jp_1060_;
}
else
{
lean_object* v___x_1079_; uint8_t v___x_1080_; lean_object* v___x_1081_; lean_object* v___x_1082_; lean_object* v___x_1083_; lean_object* v___x_1084_; lean_object* v___x_1085_; 
v___x_1079_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_ComputedFields_validateComputedFields_spec__2___closed__1, &l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_ComputedFields_validateComputedFields_spec__2___closed__1_once, _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_ComputedFields_validateComputedFields_spec__2___closed__1);
v___x_1080_ = 0;
lean_inc(v_a_1059_);
v___x_1081_ = l_Lean_MessageData_ofConstName(v_a_1059_, v___x_1080_);
v___x_1082_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_1082_, 0, v___x_1079_);
lean_ctor_set(v___x_1082_, 1, v___x_1081_);
v___x_1083_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_ComputedFields_validateComputedFields_spec__2___closed__5, &l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_ComputedFields_validateComputedFields_spec__2___closed__5_once, _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_ComputedFields_validateComputedFields_spec__2___closed__5);
v___x_1084_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_1084_, 0, v___x_1082_);
lean_ctor_set(v___x_1084_, 1, v___x_1083_);
v___x_1085_ = l_Lean_throwError___at___00Lean_Elab_ComputedFields_validateComputedFields_spec__1___redArg(v___x_1084_, v___y_1046_, v___y_1047_, v___y_1048_, v___y_1049_);
if (lean_obj_tag(v___x_1085_) == 0)
{
lean_dec_ref_known(v___x_1085_, 1);
v___y_1061_ = v___y_1045_;
v___y_1062_ = v___y_1046_;
v___y_1063_ = v___y_1047_;
v___y_1064_ = v___y_1048_;
v___y_1065_ = v___y_1049_;
goto v___jp_1060_;
}
else
{
return v___x_1085_;
}
}
v___jp_1060_:
{
lean_object* v___x_1066_; lean_object* v_env_1067_; uint8_t v___x_1068_; 
v___x_1066_ = lean_st_ref_get(v___y_1065_);
v_env_1067_ = lean_ctor_get(v___x_1066_, 0);
lean_inc_ref(v_env_1067_);
lean_dec(v___x_1066_);
lean_inc(v_a_1059_);
v___x_1068_ = l_Lean_Compiler_hasSpecializeAttribute(v_env_1067_, v_a_1059_);
lean_dec_ref(v_env_1067_);
if (v___x_1068_ == 0)
{
v_a_1052_ = v___x_1058_;
goto v___jp_1051_;
}
else
{
lean_object* v___x_1069_; uint8_t v___x_1070_; lean_object* v___x_1071_; lean_object* v___x_1072_; lean_object* v___x_1073_; lean_object* v___x_1074_; lean_object* v___x_1075_; 
v___x_1069_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_ComputedFields_validateComputedFields_spec__2___closed__1, &l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_ComputedFields_validateComputedFields_spec__2___closed__1_once, _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_ComputedFields_validateComputedFields_spec__2___closed__1);
v___x_1070_ = 0;
lean_inc(v_a_1059_);
v___x_1071_ = l_Lean_MessageData_ofConstName(v_a_1059_, v___x_1070_);
v___x_1072_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_1072_, 0, v___x_1069_);
lean_ctor_set(v___x_1072_, 1, v___x_1071_);
v___x_1073_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_ComputedFields_validateComputedFields_spec__2___closed__3, &l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_ComputedFields_validateComputedFields_spec__2___closed__3_once, _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_ComputedFields_validateComputedFields_spec__2___closed__3);
v___x_1074_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_1074_, 0, v___x_1072_);
lean_ctor_set(v___x_1074_, 1, v___x_1073_);
v___x_1075_ = l_Lean_throwError___at___00Lean_Elab_ComputedFields_validateComputedFields_spec__1___redArg(v___x_1074_, v___y_1062_, v___y_1063_, v___y_1064_, v___y_1065_);
if (lean_obj_tag(v___x_1075_) == 0)
{
lean_dec_ref_known(v___x_1075_, 1);
v_a_1052_ = v___x_1058_;
goto v___jp_1051_;
}
else
{
return v___x_1075_;
}
}
}
}
v___jp_1051_:
{
size_t v___x_1053_; size_t v___x_1054_; 
v___x_1053_ = ((size_t)1ULL);
v___x_1054_ = lean_usize_add(v_i_1043_, v___x_1053_);
v_i_1043_ = v___x_1054_;
v_b_1044_ = v_a_1052_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_ComputedFields_validateComputedFields_spec__2___boxed(lean_object* v_as_1086_, lean_object* v_sz_1087_, lean_object* v_i_1088_, lean_object* v_b_1089_, lean_object* v___y_1090_, lean_object* v___y_1091_, lean_object* v___y_1092_, lean_object* v___y_1093_, lean_object* v___y_1094_, lean_object* v___y_1095_){
_start:
{
size_t v_sz_boxed_1096_; size_t v_i_boxed_1097_; lean_object* v_res_1098_; 
v_sz_boxed_1096_ = lean_unbox_usize(v_sz_1087_);
lean_dec(v_sz_1087_);
v_i_boxed_1097_ = lean_unbox_usize(v_i_1088_);
lean_dec(v_i_1088_);
v_res_1098_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_ComputedFields_validateComputedFields_spec__2(v_as_1086_, v_sz_boxed_1096_, v_i_boxed_1097_, v_b_1089_, v___y_1090_, v___y_1091_, v___y_1092_, v___y_1093_, v___y_1094_);
lean_dec(v___y_1094_);
lean_dec_ref(v___y_1093_);
lean_dec(v___y_1092_);
lean_dec_ref(v___y_1091_);
lean_dec_ref(v___y_1090_);
lean_dec_ref(v_as_1086_);
return v_res_1098_;
}
}
LEAN_EXPORT uint8_t l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_Elab_ComputedFields_validateComputedFields_spec__0(lean_object* v_a_1099_, lean_object* v_as_1100_, size_t v_i_1101_, size_t v_stop_1102_){
_start:
{
uint8_t v___x_1103_; 
v___x_1103_ = lean_usize_dec_eq(v_i_1101_, v_stop_1102_);
if (v___x_1103_ == 0)
{
lean_object* v___x_1104_; lean_object* v___x_1105_; uint8_t v___x_1106_; 
v___x_1104_ = lean_array_uget_borrowed(v_as_1100_, v_i_1101_);
v___x_1105_ = l_Lean_Expr_fvarId_x21(v___x_1104_);
v___x_1106_ = l_Lean_Expr_containsFVar(v_a_1099_, v___x_1105_);
if (v___x_1106_ == 0)
{
size_t v___x_1107_; size_t v___x_1108_; 
v___x_1107_ = ((size_t)1ULL);
v___x_1108_ = lean_usize_add(v_i_1101_, v___x_1107_);
v_i_1101_ = v___x_1108_;
goto _start;
}
else
{
return v___x_1106_;
}
}
else
{
uint8_t v___x_1110_; 
v___x_1110_ = 0;
return v___x_1110_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_Elab_ComputedFields_validateComputedFields_spec__0___boxed(lean_object* v_a_1111_, lean_object* v_as_1112_, lean_object* v_i_1113_, lean_object* v_stop_1114_){
_start:
{
size_t v_i_boxed_1115_; size_t v_stop_boxed_1116_; uint8_t v_res_1117_; lean_object* v_r_1118_; 
v_i_boxed_1115_ = lean_unbox_usize(v_i_1113_);
lean_dec(v_i_1113_);
v_stop_boxed_1116_ = lean_unbox_usize(v_stop_1114_);
lean_dec(v_stop_1114_);
v_res_1117_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_Elab_ComputedFields_validateComputedFields_spec__0(v_a_1111_, v_as_1112_, v_i_boxed_1115_, v_stop_boxed_1116_);
lean_dec_ref(v_as_1112_);
lean_dec_ref(v_a_1111_);
v_r_1118_ = lean_box(v_res_1117_);
return v_r_1118_;
}
}
static lean_object* _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_ComputedFields_validateComputedFields_spec__3___closed__1(void){
_start:
{
lean_object* v___x_1120_; lean_object* v___x_1121_; 
v___x_1120_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_ComputedFields_validateComputedFields_spec__3___closed__0));
v___x_1121_ = l_Lean_stringToMessageData(v___x_1120_);
return v___x_1121_;
}
}
static lean_object* _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_ComputedFields_validateComputedFields_spec__3___closed__3(void){
_start:
{
lean_object* v___x_1123_; lean_object* v___x_1124_; 
v___x_1123_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_ComputedFields_validateComputedFields_spec__3___closed__2));
v___x_1124_ = l_Lean_stringToMessageData(v___x_1123_);
return v___x_1124_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_ComputedFields_validateComputedFields_spec__3(lean_object* v_indices_1125_, lean_object* v_val_1126_, lean_object* v_as_1127_, size_t v_sz_1128_, size_t v_i_1129_, lean_object* v_b_1130_, lean_object* v___y_1131_, lean_object* v___y_1132_, lean_object* v___y_1133_, lean_object* v___y_1134_, lean_object* v___y_1135_){
_start:
{
lean_object* v_a_1138_; uint8_t v___x_1142_; 
v___x_1142_ = lean_usize_dec_lt(v_i_1129_, v_sz_1128_);
if (v___x_1142_ == 0)
{
lean_object* v___x_1143_; 
v___x_1143_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1143_, 0, v_b_1130_);
return v___x_1143_;
}
else
{
lean_object* v___x_1144_; lean_object* v_a_1145_; lean_object* v___x_1146_; 
v___x_1144_ = lean_box(0);
v_a_1145_ = lean_array_uget_borrowed(v_as_1127_, v_i_1129_);
lean_inc(v_a_1145_);
v___x_1146_ = lean_infer_type(v_a_1145_, v___y_1132_, v___y_1133_, v___y_1134_, v___y_1135_);
if (lean_obj_tag(v___x_1146_) == 0)
{
lean_object* v_a_1147_; lean_object* v___y_1149_; lean_object* v___y_1150_; lean_object* v___y_1151_; lean_object* v___y_1152_; lean_object* v___y_1153_; lean_object* v___x_1168_; uint8_t v___x_1169_; 
v_a_1147_ = lean_ctor_get(v___x_1146_, 0);
lean_inc(v_a_1147_);
lean_dec_ref_known(v___x_1146_, 1);
v___x_1168_ = l_Lean_Expr_fvarId_x21(v_val_1126_);
v___x_1169_ = l_Lean_Expr_containsFVar(v_a_1147_, v___x_1168_);
if (v___x_1169_ == 0)
{
v___y_1149_ = v___y_1131_;
v___y_1150_ = v___y_1132_;
v___y_1151_ = v___y_1133_;
v___y_1152_ = v___y_1134_;
v___y_1153_ = v___y_1135_;
goto v___jp_1148_;
}
else
{
lean_object* v___x_1170_; lean_object* v___x_1171_; lean_object* v___x_1172_; lean_object* v___x_1173_; lean_object* v___x_1174_; lean_object* v___x_1175_; lean_object* v___x_1176_; lean_object* v___x_1177_; 
v___x_1170_ = lean_obj_once(&l_Lean_Elab_ComputedFields_getComputedFieldValue___closed__1, &l_Lean_Elab_ComputedFields_getComputedFieldValue___closed__1_once, _init_l_Lean_Elab_ComputedFields_getComputedFieldValue___closed__1);
lean_inc(v_a_1145_);
v___x_1171_ = l_Lean_MessageData_ofExpr(v_a_1145_);
v___x_1172_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_1172_, 0, v___x_1170_);
lean_ctor_set(v___x_1172_, 1, v___x_1171_);
v___x_1173_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_ComputedFields_validateComputedFields_spec__3___closed__3, &l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_ComputedFields_validateComputedFields_spec__3___closed__3_once, _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_ComputedFields_validateComputedFields_spec__3___closed__3);
v___x_1174_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_1174_, 0, v___x_1172_);
lean_ctor_set(v___x_1174_, 1, v___x_1173_);
lean_inc(v_a_1147_);
v___x_1175_ = l_Lean_indentExpr(v_a_1147_);
v___x_1176_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_1176_, 0, v___x_1174_);
lean_ctor_set(v___x_1176_, 1, v___x_1175_);
v___x_1177_ = l_Lean_throwError___at___00Lean_Elab_ComputedFields_validateComputedFields_spec__1___redArg(v___x_1176_, v___y_1132_, v___y_1133_, v___y_1134_, v___y_1135_);
if (lean_obj_tag(v___x_1177_) == 0)
{
lean_dec_ref_known(v___x_1177_, 1);
v___y_1149_ = v___y_1131_;
v___y_1150_ = v___y_1132_;
v___y_1151_ = v___y_1133_;
v___y_1152_ = v___y_1134_;
v___y_1153_ = v___y_1135_;
goto v___jp_1148_;
}
else
{
lean_dec(v_a_1147_);
return v___x_1177_;
}
}
v___jp_1148_:
{
lean_object* v___x_1154_; lean_object* v___x_1155_; uint8_t v___x_1156_; 
v___x_1154_ = lean_unsigned_to_nat(0u);
v___x_1155_ = lean_array_get_size(v_indices_1125_);
v___x_1156_ = lean_nat_dec_lt(v___x_1154_, v___x_1155_);
if (v___x_1156_ == 0)
{
lean_dec(v_a_1147_);
v_a_1138_ = v___x_1144_;
goto v___jp_1137_;
}
else
{
if (v___x_1156_ == 0)
{
lean_dec(v_a_1147_);
v_a_1138_ = v___x_1144_;
goto v___jp_1137_;
}
else
{
size_t v___x_1157_; size_t v___x_1158_; uint8_t v___x_1159_; 
v___x_1157_ = ((size_t)0ULL);
v___x_1158_ = lean_usize_of_nat(v___x_1155_);
v___x_1159_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_Elab_ComputedFields_validateComputedFields_spec__0(v_a_1147_, v_indices_1125_, v___x_1157_, v___x_1158_);
if (v___x_1159_ == 0)
{
lean_dec(v_a_1147_);
v_a_1138_ = v___x_1144_;
goto v___jp_1137_;
}
else
{
lean_object* v___x_1160_; lean_object* v___x_1161_; lean_object* v___x_1162_; lean_object* v___x_1163_; lean_object* v___x_1164_; lean_object* v___x_1165_; lean_object* v___x_1166_; lean_object* v___x_1167_; 
v___x_1160_ = lean_obj_once(&l_Lean_Elab_ComputedFields_getComputedFieldValue___closed__1, &l_Lean_Elab_ComputedFields_getComputedFieldValue___closed__1_once, _init_l_Lean_Elab_ComputedFields_getComputedFieldValue___closed__1);
lean_inc(v_a_1145_);
v___x_1161_ = l_Lean_MessageData_ofExpr(v_a_1145_);
v___x_1162_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_1162_, 0, v___x_1160_);
lean_ctor_set(v___x_1162_, 1, v___x_1161_);
v___x_1163_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_ComputedFields_validateComputedFields_spec__3___closed__1, &l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_ComputedFields_validateComputedFields_spec__3___closed__1_once, _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_ComputedFields_validateComputedFields_spec__3___closed__1);
v___x_1164_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_1164_, 0, v___x_1162_);
lean_ctor_set(v___x_1164_, 1, v___x_1163_);
v___x_1165_ = l_Lean_indentExpr(v_a_1147_);
v___x_1166_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_1166_, 0, v___x_1164_);
lean_ctor_set(v___x_1166_, 1, v___x_1165_);
v___x_1167_ = l_Lean_throwError___at___00Lean_Elab_ComputedFields_validateComputedFields_spec__1___redArg(v___x_1166_, v___y_1150_, v___y_1151_, v___y_1152_, v___y_1153_);
if (lean_obj_tag(v___x_1167_) == 0)
{
lean_dec_ref_known(v___x_1167_, 1);
v_a_1138_ = v___x_1144_;
goto v___jp_1137_;
}
else
{
return v___x_1167_;
}
}
}
}
}
}
else
{
lean_object* v_a_1178_; lean_object* v___x_1180_; uint8_t v_isShared_1181_; uint8_t v_isSharedCheck_1185_; 
v_a_1178_ = lean_ctor_get(v___x_1146_, 0);
v_isSharedCheck_1185_ = !lean_is_exclusive(v___x_1146_);
if (v_isSharedCheck_1185_ == 0)
{
v___x_1180_ = v___x_1146_;
v_isShared_1181_ = v_isSharedCheck_1185_;
goto v_resetjp_1179_;
}
else
{
lean_inc(v_a_1178_);
lean_dec(v___x_1146_);
v___x_1180_ = lean_box(0);
v_isShared_1181_ = v_isSharedCheck_1185_;
goto v_resetjp_1179_;
}
v_resetjp_1179_:
{
lean_object* v___x_1183_; 
if (v_isShared_1181_ == 0)
{
v___x_1183_ = v___x_1180_;
goto v_reusejp_1182_;
}
else
{
lean_object* v_reuseFailAlloc_1184_; 
v_reuseFailAlloc_1184_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1184_, 0, v_a_1178_);
v___x_1183_ = v_reuseFailAlloc_1184_;
goto v_reusejp_1182_;
}
v_reusejp_1182_:
{
return v___x_1183_;
}
}
}
}
v___jp_1137_:
{
size_t v___x_1139_; size_t v___x_1140_; 
v___x_1139_ = ((size_t)1ULL);
v___x_1140_ = lean_usize_add(v_i_1129_, v___x_1139_);
v_i_1129_ = v___x_1140_;
v_b_1130_ = v_a_1138_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_ComputedFields_validateComputedFields_spec__3___boxed(lean_object* v_indices_1186_, lean_object* v_val_1187_, lean_object* v_as_1188_, lean_object* v_sz_1189_, lean_object* v_i_1190_, lean_object* v_b_1191_, lean_object* v___y_1192_, lean_object* v___y_1193_, lean_object* v___y_1194_, lean_object* v___y_1195_, lean_object* v___y_1196_, lean_object* v___y_1197_){
_start:
{
size_t v_sz_boxed_1198_; size_t v_i_boxed_1199_; lean_object* v_res_1200_; 
v_sz_boxed_1198_ = lean_unbox_usize(v_sz_1189_);
lean_dec(v_sz_1189_);
v_i_boxed_1199_ = lean_unbox_usize(v_i_1190_);
lean_dec(v_i_1190_);
v_res_1200_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_ComputedFields_validateComputedFields_spec__3(v_indices_1186_, v_val_1187_, v_as_1188_, v_sz_boxed_1198_, v_i_boxed_1199_, v_b_1191_, v___y_1192_, v___y_1193_, v___y_1194_, v___y_1195_, v___y_1196_);
lean_dec(v___y_1196_);
lean_dec_ref(v___y_1195_);
lean_dec(v___y_1194_);
lean_dec_ref(v___y_1193_);
lean_dec_ref(v___y_1192_);
lean_dec_ref(v_as_1188_);
lean_dec_ref(v_val_1187_);
lean_dec_ref(v_indices_1186_);
return v_res_1200_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_ComputedFields_validateComputedFields(lean_object* v_a_1201_, lean_object* v_a_1202_, lean_object* v_a_1203_, lean_object* v_a_1204_, lean_object* v_a_1205_){
_start:
{
lean_object* v_compFields_1207_; lean_object* v_compFieldVars_1208_; lean_object* v_indices_1209_; lean_object* v_val_1210_; lean_object* v___x_1211_; size_t v_sz_1212_; size_t v___x_1213_; lean_object* v___x_1214_; 
v_compFields_1207_ = lean_ctor_get(v_a_1201_, 3);
v_compFieldVars_1208_ = lean_ctor_get(v_a_1201_, 4);
v_indices_1209_ = lean_ctor_get(v_a_1201_, 5);
v_val_1210_ = lean_ctor_get(v_a_1201_, 6);
v___x_1211_ = lean_box(0);
v_sz_1212_ = lean_array_size(v_compFields_1207_);
v___x_1213_ = ((size_t)0ULL);
v___x_1214_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_ComputedFields_validateComputedFields_spec__2(v_compFields_1207_, v_sz_1212_, v___x_1213_, v___x_1211_, v_a_1201_, v_a_1202_, v_a_1203_, v_a_1204_, v_a_1205_);
if (lean_obj_tag(v___x_1214_) == 0)
{
size_t v_sz_1215_; lean_object* v___x_1216_; 
lean_dec_ref_known(v___x_1214_, 1);
v_sz_1215_ = lean_array_size(v_compFieldVars_1208_);
v___x_1216_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_ComputedFields_validateComputedFields_spec__3(v_indices_1209_, v_val_1210_, v_compFieldVars_1208_, v_sz_1215_, v___x_1213_, v___x_1211_, v_a_1201_, v_a_1202_, v_a_1203_, v_a_1204_, v_a_1205_);
if (lean_obj_tag(v___x_1216_) == 0)
{
lean_object* v___x_1218_; uint8_t v_isShared_1219_; uint8_t v_isSharedCheck_1223_; 
v_isSharedCheck_1223_ = !lean_is_exclusive(v___x_1216_);
if (v_isSharedCheck_1223_ == 0)
{
lean_object* v_unused_1224_; 
v_unused_1224_ = lean_ctor_get(v___x_1216_, 0);
lean_dec(v_unused_1224_);
v___x_1218_ = v___x_1216_;
v_isShared_1219_ = v_isSharedCheck_1223_;
goto v_resetjp_1217_;
}
else
{
lean_dec(v___x_1216_);
v___x_1218_ = lean_box(0);
v_isShared_1219_ = v_isSharedCheck_1223_;
goto v_resetjp_1217_;
}
v_resetjp_1217_:
{
lean_object* v___x_1221_; 
if (v_isShared_1219_ == 0)
{
lean_ctor_set(v___x_1218_, 0, v___x_1211_);
v___x_1221_ = v___x_1218_;
goto v_reusejp_1220_;
}
else
{
lean_object* v_reuseFailAlloc_1222_; 
v_reuseFailAlloc_1222_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1222_, 0, v___x_1211_);
v___x_1221_ = v_reuseFailAlloc_1222_;
goto v_reusejp_1220_;
}
v_reusejp_1220_:
{
return v___x_1221_;
}
}
}
else
{
return v___x_1216_;
}
}
else
{
return v___x_1214_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_ComputedFields_validateComputedFields___boxed(lean_object* v_a_1225_, lean_object* v_a_1226_, lean_object* v_a_1227_, lean_object* v_a_1228_, lean_object* v_a_1229_, lean_object* v_a_1230_){
_start:
{
lean_object* v_res_1231_; 
v_res_1231_ = l_Lean_Elab_ComputedFields_validateComputedFields(v_a_1225_, v_a_1226_, v_a_1227_, v_a_1228_, v_a_1229_);
lean_dec(v_a_1229_);
lean_dec_ref(v_a_1228_);
lean_dec(v_a_1227_);
lean_dec_ref(v_a_1226_);
lean_dec_ref(v_a_1225_);
return v_res_1231_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Elab_ComputedFields_validateComputedFields_spec__1(lean_object* v_00_u03b1_1232_, lean_object* v_msg_1233_, lean_object* v___y_1234_, lean_object* v___y_1235_, lean_object* v___y_1236_, lean_object* v___y_1237_, lean_object* v___y_1238_){
_start:
{
lean_object* v___x_1240_; 
v___x_1240_ = l_Lean_throwError___at___00Lean_Elab_ComputedFields_validateComputedFields_spec__1___redArg(v_msg_1233_, v___y_1235_, v___y_1236_, v___y_1237_, v___y_1238_);
return v___x_1240_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Elab_ComputedFields_validateComputedFields_spec__1___boxed(lean_object* v_00_u03b1_1241_, lean_object* v_msg_1242_, lean_object* v___y_1243_, lean_object* v___y_1244_, lean_object* v___y_1245_, lean_object* v___y_1246_, lean_object* v___y_1247_, lean_object* v___y_1248_){
_start:
{
lean_object* v_res_1249_; 
v_res_1249_ = l_Lean_throwError___at___00Lean_Elab_ComputedFields_validateComputedFields_spec__1(v_00_u03b1_1241_, v_msg_1242_, v___y_1243_, v___y_1244_, v___y_1245_, v___y_1246_, v___y_1247_);
lean_dec(v___y_1247_);
lean_dec_ref(v___y_1246_);
lean_dec(v___y_1245_);
lean_dec_ref(v___y_1244_);
lean_dec_ref(v___y_1243_);
return v_res_1249_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_forallTelescope___at___00Lean_Elab_ComputedFields_mkImplType_spec__0___redArg___lam__0(lean_object* v_k_1250_, lean_object* v___y_1251_, lean_object* v_b_1252_, lean_object* v_c_1253_, lean_object* v___y_1254_, lean_object* v___y_1255_, lean_object* v___y_1256_, lean_object* v___y_1257_){
_start:
{
lean_object* v___x_1259_; 
lean_inc(v___y_1257_);
lean_inc_ref(v___y_1256_);
lean_inc(v___y_1255_);
lean_inc_ref(v___y_1254_);
lean_inc_ref(v___y_1251_);
v___x_1259_ = lean_apply_8(v_k_1250_, v_b_1252_, v_c_1253_, v___y_1251_, v___y_1254_, v___y_1255_, v___y_1256_, v___y_1257_, lean_box(0));
return v___x_1259_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_forallTelescope___at___00Lean_Elab_ComputedFields_mkImplType_spec__0___redArg___lam__0___boxed(lean_object* v_k_1260_, lean_object* v___y_1261_, lean_object* v_b_1262_, lean_object* v_c_1263_, lean_object* v___y_1264_, lean_object* v___y_1265_, lean_object* v___y_1266_, lean_object* v___y_1267_, lean_object* v___y_1268_){
_start:
{
lean_object* v_res_1269_; 
v_res_1269_ = l_Lean_Meta_forallTelescope___at___00Lean_Elab_ComputedFields_mkImplType_spec__0___redArg___lam__0(v_k_1260_, v___y_1261_, v_b_1262_, v_c_1263_, v___y_1264_, v___y_1265_, v___y_1266_, v___y_1267_);
lean_dec(v___y_1267_);
lean_dec_ref(v___y_1266_);
lean_dec(v___y_1265_);
lean_dec_ref(v___y_1264_);
lean_dec_ref(v___y_1261_);
return v_res_1269_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_forallTelescope___at___00Lean_Elab_ComputedFields_mkImplType_spec__0___redArg(lean_object* v_type_1270_, lean_object* v_k_1271_, uint8_t v_cleanupAnnotations_1272_, lean_object* v___y_1273_, lean_object* v___y_1274_, lean_object* v___y_1275_, lean_object* v___y_1276_, lean_object* v___y_1277_){
_start:
{
lean_object* v___f_1279_; uint8_t v___x_1280_; lean_object* v___x_1281_; lean_object* v___x_1282_; 
lean_inc_ref(v___y_1273_);
v___f_1279_ = lean_alloc_closure((void*)(l_Lean_Meta_forallTelescope___at___00Lean_Elab_ComputedFields_mkImplType_spec__0___redArg___lam__0___boxed), 9, 2);
lean_closure_set(v___f_1279_, 0, v_k_1271_);
lean_closure_set(v___f_1279_, 1, v___y_1273_);
v___x_1280_ = 0;
v___x_1281_ = lean_box(0);
v___x_1282_ = l___private_Lean_Meta_Basic_0__Lean_Meta_forallTelescopeReducingAuxAux(lean_box(0), v___x_1280_, v___x_1281_, v_type_1270_, v___f_1279_, v_cleanupAnnotations_1272_, v___x_1280_, v___y_1274_, v___y_1275_, v___y_1276_, v___y_1277_);
if (lean_obj_tag(v___x_1282_) == 0)
{
return v___x_1282_;
}
else
{
lean_object* v_a_1283_; lean_object* v___x_1285_; uint8_t v_isShared_1286_; uint8_t v_isSharedCheck_1290_; 
v_a_1283_ = lean_ctor_get(v___x_1282_, 0);
v_isSharedCheck_1290_ = !lean_is_exclusive(v___x_1282_);
if (v_isSharedCheck_1290_ == 0)
{
v___x_1285_ = v___x_1282_;
v_isShared_1286_ = v_isSharedCheck_1290_;
goto v_resetjp_1284_;
}
else
{
lean_inc(v_a_1283_);
lean_dec(v___x_1282_);
v___x_1285_ = lean_box(0);
v_isShared_1286_ = v_isSharedCheck_1290_;
goto v_resetjp_1284_;
}
v_resetjp_1284_:
{
lean_object* v___x_1288_; 
if (v_isShared_1286_ == 0)
{
v___x_1288_ = v___x_1285_;
goto v_reusejp_1287_;
}
else
{
lean_object* v_reuseFailAlloc_1289_; 
v_reuseFailAlloc_1289_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1289_, 0, v_a_1283_);
v___x_1288_ = v_reuseFailAlloc_1289_;
goto v_reusejp_1287_;
}
v_reusejp_1287_:
{
return v___x_1288_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_forallTelescope___at___00Lean_Elab_ComputedFields_mkImplType_spec__0___redArg___boxed(lean_object* v_type_1291_, lean_object* v_k_1292_, lean_object* v_cleanupAnnotations_1293_, lean_object* v___y_1294_, lean_object* v___y_1295_, lean_object* v___y_1296_, lean_object* v___y_1297_, lean_object* v___y_1298_, lean_object* v___y_1299_){
_start:
{
uint8_t v_cleanupAnnotations_boxed_1300_; lean_object* v_res_1301_; 
v_cleanupAnnotations_boxed_1300_ = lean_unbox(v_cleanupAnnotations_1293_);
v_res_1301_ = l_Lean_Meta_forallTelescope___at___00Lean_Elab_ComputedFields_mkImplType_spec__0___redArg(v_type_1291_, v_k_1292_, v_cleanupAnnotations_boxed_1300_, v___y_1294_, v___y_1295_, v___y_1296_, v___y_1297_, v___y_1298_);
lean_dec(v___y_1298_);
lean_dec_ref(v___y_1297_);
lean_dec(v___y_1296_);
lean_dec_ref(v___y_1295_);
lean_dec_ref(v___y_1294_);
return v_res_1301_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_forallTelescope___at___00Lean_Elab_ComputedFields_mkImplType_spec__0(lean_object* v_00_u03b1_1302_, lean_object* v_type_1303_, lean_object* v_k_1304_, uint8_t v_cleanupAnnotations_1305_, lean_object* v___y_1306_, lean_object* v___y_1307_, lean_object* v___y_1308_, lean_object* v___y_1309_, lean_object* v___y_1310_){
_start:
{
lean_object* v___x_1312_; 
v___x_1312_ = l_Lean_Meta_forallTelescope___at___00Lean_Elab_ComputedFields_mkImplType_spec__0___redArg(v_type_1303_, v_k_1304_, v_cleanupAnnotations_1305_, v___y_1306_, v___y_1307_, v___y_1308_, v___y_1309_, v___y_1310_);
return v___x_1312_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_forallTelescope___at___00Lean_Elab_ComputedFields_mkImplType_spec__0___boxed(lean_object* v_00_u03b1_1313_, lean_object* v_type_1314_, lean_object* v_k_1315_, lean_object* v_cleanupAnnotations_1316_, lean_object* v___y_1317_, lean_object* v___y_1318_, lean_object* v___y_1319_, lean_object* v___y_1320_, lean_object* v___y_1321_, lean_object* v___y_1322_){
_start:
{
uint8_t v_cleanupAnnotations_boxed_1323_; lean_object* v_res_1324_; 
v_cleanupAnnotations_boxed_1323_ = lean_unbox(v_cleanupAnnotations_1316_);
v_res_1324_ = l_Lean_Meta_forallTelescope___at___00Lean_Elab_ComputedFields_mkImplType_spec__0(v_00_u03b1_1313_, v_type_1314_, v_k_1315_, v_cleanupAnnotations_boxed_1323_, v___y_1317_, v___y_1318_, v___y_1319_, v___y_1320_, v___y_1321_);
lean_dec(v___y_1321_);
lean_dec_ref(v___y_1320_);
lean_dec(v___y_1319_);
lean_dec_ref(v___y_1318_);
lean_dec_ref(v___y_1317_);
return v_res_1324_;
}
}
LEAN_EXPORT lean_object* l_List_mapM_loop___at___00Lean_Elab_ComputedFields_mkImplType_spec__1___lam__0(lean_object* v_params_1325_, lean_object* v_head_1326_, lean_object* v___x_1327_, lean_object* v___x_1328_, lean_object* v_lparams_1329_, lean_object* v_compFieldVars_1330_, lean_object* v_fields_1331_, lean_object* v_retTy_1332_, lean_object* v___y_1333_, lean_object* v___y_1334_, lean_object* v___y_1335_, lean_object* v___y_1336_, lean_object* v___y_1337_){
_start:
{
lean_object* v___y_1340_; uint8_t v___y_1341_; lean_object* v___y_1342_; lean_object* v___x_1366_; lean_object* v___y_1368_; uint8_t v___x_1383_; 
v___x_1366_ = l_Lean_mkConst(v___x_1328_, v_lparams_1329_);
v___x_1383_ = l_Lean_Expr_isApp(v_retTy_1332_);
if (v___x_1383_ == 0)
{
lean_object* v___x_1384_; 
v___x_1384_ = ((lean_object*)(l_Lean_Elab_ComputedFields_getComputedFieldValue___closed__4));
v___y_1368_ = v___x_1384_;
goto v___jp_1367_;
}
else
{
lean_object* v___x_1385_; lean_object* v___x_1386_; 
v___x_1385_ = l_Lean_Expr_getAppNumArgs(v_retTy_1332_);
v___x_1386_ = l___private_Lean_Expr_0__Lean_Expr_getAppArgsAux(v___x_1385_, v_retTy_1332_);
lean_dec(v___x_1385_);
v___y_1368_ = v___x_1386_;
goto v___jp_1367_;
}
v___jp_1339_:
{
lean_object* v___x_1343_; lean_object* v___x_1344_; uint8_t v___x_1345_; uint8_t v___x_1346_; lean_object* v___x_1347_; 
v___x_1343_ = l_Array_append___redArg(v_params_1325_, v___y_1342_);
v___x_1344_ = l_Array_append___redArg(v___x_1343_, v_fields_1331_);
v___x_1345_ = 0;
v___x_1346_ = 1;
v___x_1347_ = l_Lean_Meta_mkForallFVars(v___x_1344_, v___y_1340_, v___x_1345_, v___y_1341_, v___y_1341_, v___x_1346_, v___y_1334_, v___y_1335_, v___y_1336_, v___y_1337_);
lean_dec_ref(v___x_1344_);
if (lean_obj_tag(v___x_1347_) == 0)
{
lean_object* v_a_1348_; lean_object* v___x_1350_; uint8_t v_isShared_1351_; uint8_t v_isSharedCheck_1357_; 
v_a_1348_ = lean_ctor_get(v___x_1347_, 0);
v_isSharedCheck_1357_ = !lean_is_exclusive(v___x_1347_);
if (v_isSharedCheck_1357_ == 0)
{
v___x_1350_ = v___x_1347_;
v_isShared_1351_ = v_isSharedCheck_1357_;
goto v_resetjp_1349_;
}
else
{
lean_inc(v_a_1348_);
lean_dec(v___x_1347_);
v___x_1350_ = lean_box(0);
v_isShared_1351_ = v_isSharedCheck_1357_;
goto v_resetjp_1349_;
}
v_resetjp_1349_:
{
lean_object* v___x_1352_; lean_object* v___x_1353_; lean_object* v___x_1355_; 
v___x_1352_ = l_Lean_Name_append(v_head_1326_, v___x_1327_);
v___x_1353_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1353_, 0, v___x_1352_);
lean_ctor_set(v___x_1353_, 1, v_a_1348_);
if (v_isShared_1351_ == 0)
{
lean_ctor_set(v___x_1350_, 0, v___x_1353_);
v___x_1355_ = v___x_1350_;
goto v_reusejp_1354_;
}
else
{
lean_object* v_reuseFailAlloc_1356_; 
v_reuseFailAlloc_1356_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1356_, 0, v___x_1353_);
v___x_1355_ = v_reuseFailAlloc_1356_;
goto v_reusejp_1354_;
}
v_reusejp_1354_:
{
return v___x_1355_;
}
}
}
else
{
lean_object* v_a_1358_; lean_object* v___x_1360_; uint8_t v_isShared_1361_; uint8_t v_isSharedCheck_1365_; 
lean_dec(v___x_1327_);
lean_dec(v_head_1326_);
v_a_1358_ = lean_ctor_get(v___x_1347_, 0);
v_isSharedCheck_1365_ = !lean_is_exclusive(v___x_1347_);
if (v_isSharedCheck_1365_ == 0)
{
v___x_1360_ = v___x_1347_;
v_isShared_1361_ = v_isSharedCheck_1365_;
goto v_resetjp_1359_;
}
else
{
lean_inc(v_a_1358_);
lean_dec(v___x_1347_);
v___x_1360_ = lean_box(0);
v_isShared_1361_ = v_isSharedCheck_1365_;
goto v_resetjp_1359_;
}
v_resetjp_1359_:
{
lean_object* v___x_1363_; 
if (v_isShared_1361_ == 0)
{
v___x_1363_ = v___x_1360_;
goto v_reusejp_1362_;
}
else
{
lean_object* v_reuseFailAlloc_1364_; 
v_reuseFailAlloc_1364_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1364_, 0, v_a_1358_);
v___x_1363_ = v_reuseFailAlloc_1364_;
goto v_reusejp_1362_;
}
v_reusejp_1362_:
{
return v___x_1363_;
}
}
}
}
v___jp_1367_:
{
lean_object* v___x_1369_; lean_object* v___x_1370_; 
v___x_1369_ = l_Lean_mkAppN(v___x_1366_, v___y_1368_);
lean_dec_ref(v___y_1368_);
lean_inc(v_head_1326_);
v___x_1370_ = l_Lean_Elab_ComputedFields_isScalarField(v_head_1326_, v___y_1336_, v___y_1337_);
if (lean_obj_tag(v___x_1370_) == 0)
{
lean_object* v_a_1371_; uint8_t v___x_1372_; uint8_t v___x_1373_; 
v_a_1371_ = lean_ctor_get(v___x_1370_, 0);
lean_inc(v_a_1371_);
lean_dec_ref_known(v___x_1370_, 1);
v___x_1372_ = 1;
v___x_1373_ = lean_unbox(v_a_1371_);
lean_dec(v_a_1371_);
if (v___x_1373_ == 0)
{
v___y_1340_ = v___x_1369_;
v___y_1341_ = v___x_1372_;
v___y_1342_ = v_compFieldVars_1330_;
goto v___jp_1339_;
}
else
{
lean_object* v___x_1374_; 
v___x_1374_ = ((lean_object*)(l_Lean_Elab_ComputedFields_getComputedFieldValue___closed__4));
v___y_1340_ = v___x_1369_;
v___y_1341_ = v___x_1372_;
v___y_1342_ = v___x_1374_;
goto v___jp_1339_;
}
}
else
{
lean_object* v_a_1375_; lean_object* v___x_1377_; uint8_t v_isShared_1378_; uint8_t v_isSharedCheck_1382_; 
lean_dec_ref(v___x_1369_);
lean_dec(v___x_1327_);
lean_dec(v_head_1326_);
lean_dec_ref(v_params_1325_);
v_a_1375_ = lean_ctor_get(v___x_1370_, 0);
v_isSharedCheck_1382_ = !lean_is_exclusive(v___x_1370_);
if (v_isSharedCheck_1382_ == 0)
{
v___x_1377_ = v___x_1370_;
v_isShared_1378_ = v_isSharedCheck_1382_;
goto v_resetjp_1376_;
}
else
{
lean_inc(v_a_1375_);
lean_dec(v___x_1370_);
v___x_1377_ = lean_box(0);
v_isShared_1378_ = v_isSharedCheck_1382_;
goto v_resetjp_1376_;
}
v_resetjp_1376_:
{
lean_object* v___x_1380_; 
if (v_isShared_1378_ == 0)
{
v___x_1380_ = v___x_1377_;
goto v_reusejp_1379_;
}
else
{
lean_object* v_reuseFailAlloc_1381_; 
v_reuseFailAlloc_1381_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1381_, 0, v_a_1375_);
v___x_1380_ = v_reuseFailAlloc_1381_;
goto v_reusejp_1379_;
}
v_reusejp_1379_:
{
return v___x_1380_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_List_mapM_loop___at___00Lean_Elab_ComputedFields_mkImplType_spec__1___lam__0___boxed(lean_object* v_params_1387_, lean_object* v_head_1388_, lean_object* v___x_1389_, lean_object* v___x_1390_, lean_object* v_lparams_1391_, lean_object* v_compFieldVars_1392_, lean_object* v_fields_1393_, lean_object* v_retTy_1394_, lean_object* v___y_1395_, lean_object* v___y_1396_, lean_object* v___y_1397_, lean_object* v___y_1398_, lean_object* v___y_1399_, lean_object* v___y_1400_){
_start:
{
lean_object* v_res_1401_; 
v_res_1401_ = l_List_mapM_loop___at___00Lean_Elab_ComputedFields_mkImplType_spec__1___lam__0(v_params_1387_, v_head_1388_, v___x_1389_, v___x_1390_, v_lparams_1391_, v_compFieldVars_1392_, v_fields_1393_, v_retTy_1394_, v___y_1395_, v___y_1396_, v___y_1397_, v___y_1398_, v___y_1399_);
lean_dec(v___y_1399_);
lean_dec_ref(v___y_1398_);
lean_dec(v___y_1397_);
lean_dec_ref(v___y_1396_);
lean_dec_ref(v___y_1395_);
lean_dec_ref(v_retTy_1394_);
lean_dec_ref(v_fields_1393_);
lean_dec_ref(v_compFieldVars_1392_);
return v_res_1401_;
}
}
LEAN_EXPORT lean_object* l_List_mapM_loop___at___00Lean_Elab_ComputedFields_mkImplType_spec__1(lean_object* v___x_1405_, lean_object* v_lparams_1406_, lean_object* v_params_1407_, lean_object* v_compFieldVars_1408_, lean_object* v_x_1409_, lean_object* v_x_1410_, lean_object* v___y_1411_, lean_object* v___y_1412_, lean_object* v___y_1413_, lean_object* v___y_1414_, lean_object* v___y_1415_){
_start:
{
if (lean_obj_tag(v_x_1409_) == 0)
{
lean_object* v___x_1417_; lean_object* v___x_1418_; 
lean_dec_ref(v_compFieldVars_1408_);
lean_dec_ref(v_params_1407_);
lean_dec(v_lparams_1406_);
lean_dec(v___x_1405_);
v___x_1417_ = l_List_reverse___redArg(v_x_1410_);
v___x_1418_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1418_, 0, v___x_1417_);
return v___x_1418_;
}
else
{
lean_object* v_head_1419_; lean_object* v_tail_1420_; lean_object* v___x_1422_; uint8_t v_isShared_1423_; uint8_t v_isSharedCheck_1453_; 
v_head_1419_ = lean_ctor_get(v_x_1409_, 0);
v_tail_1420_ = lean_ctor_get(v_x_1409_, 1);
v_isSharedCheck_1453_ = !lean_is_exclusive(v_x_1409_);
if (v_isSharedCheck_1453_ == 0)
{
v___x_1422_ = v_x_1409_;
v_isShared_1423_ = v_isSharedCheck_1453_;
goto v_resetjp_1421_;
}
else
{
lean_inc(v_tail_1420_);
lean_inc(v_head_1419_);
lean_dec(v_x_1409_);
v___x_1422_ = lean_box(0);
v_isShared_1423_ = v_isSharedCheck_1453_;
goto v_resetjp_1421_;
}
v_resetjp_1421_:
{
lean_object* v___x_1424_; lean_object* v___f_1425_; lean_object* v___x_1426_; lean_object* v___x_1427_; lean_object* v___x_1428_; 
v___x_1424_ = ((lean_object*)(l_List_mapM_loop___at___00Lean_Elab_ComputedFields_mkImplType_spec__1___closed__1));
lean_inc_ref(v_compFieldVars_1408_);
lean_inc_n(v_lparams_1406_, 2);
lean_inc(v___x_1405_);
lean_inc(v_head_1419_);
lean_inc_ref(v_params_1407_);
v___f_1425_ = lean_alloc_closure((void*)(l_List_mapM_loop___at___00Lean_Elab_ComputedFields_mkImplType_spec__1___lam__0___boxed), 14, 6);
lean_closure_set(v___f_1425_, 0, v_params_1407_);
lean_closure_set(v___f_1425_, 1, v_head_1419_);
lean_closure_set(v___f_1425_, 2, v___x_1424_);
lean_closure_set(v___f_1425_, 3, v___x_1405_);
lean_closure_set(v___f_1425_, 4, v_lparams_1406_);
lean_closure_set(v___f_1425_, 5, v_compFieldVars_1408_);
v___x_1426_ = l_Lean_mkConst(v_head_1419_, v_lparams_1406_);
v___x_1427_ = l_Lean_mkAppN(v___x_1426_, v_params_1407_);
v___x_1428_ = lean_infer_type(v___x_1427_, v___y_1412_, v___y_1413_, v___y_1414_, v___y_1415_);
if (lean_obj_tag(v___x_1428_) == 0)
{
lean_object* v_a_1429_; uint8_t v___x_1430_; lean_object* v___x_1431_; 
v_a_1429_ = lean_ctor_get(v___x_1428_, 0);
lean_inc(v_a_1429_);
lean_dec_ref_known(v___x_1428_, 1);
v___x_1430_ = 0;
v___x_1431_ = l_Lean_Meta_forallTelescope___at___00Lean_Elab_ComputedFields_mkImplType_spec__0___redArg(v_a_1429_, v___f_1425_, v___x_1430_, v___y_1411_, v___y_1412_, v___y_1413_, v___y_1414_, v___y_1415_);
if (lean_obj_tag(v___x_1431_) == 0)
{
lean_object* v_a_1432_; lean_object* v___x_1434_; 
v_a_1432_ = lean_ctor_get(v___x_1431_, 0);
lean_inc(v_a_1432_);
lean_dec_ref_known(v___x_1431_, 1);
if (v_isShared_1423_ == 0)
{
lean_ctor_set(v___x_1422_, 1, v_x_1410_);
lean_ctor_set(v___x_1422_, 0, v_a_1432_);
v___x_1434_ = v___x_1422_;
goto v_reusejp_1433_;
}
else
{
lean_object* v_reuseFailAlloc_1436_; 
v_reuseFailAlloc_1436_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1436_, 0, v_a_1432_);
lean_ctor_set(v_reuseFailAlloc_1436_, 1, v_x_1410_);
v___x_1434_ = v_reuseFailAlloc_1436_;
goto v_reusejp_1433_;
}
v_reusejp_1433_:
{
v_x_1409_ = v_tail_1420_;
v_x_1410_ = v___x_1434_;
goto _start;
}
}
else
{
lean_object* v_a_1437_; lean_object* v___x_1439_; uint8_t v_isShared_1440_; uint8_t v_isSharedCheck_1444_; 
lean_del_object(v___x_1422_);
lean_dec(v_tail_1420_);
lean_dec(v_x_1410_);
lean_dec_ref(v_compFieldVars_1408_);
lean_dec_ref(v_params_1407_);
lean_dec(v_lparams_1406_);
lean_dec(v___x_1405_);
v_a_1437_ = lean_ctor_get(v___x_1431_, 0);
v_isSharedCheck_1444_ = !lean_is_exclusive(v___x_1431_);
if (v_isSharedCheck_1444_ == 0)
{
v___x_1439_ = v___x_1431_;
v_isShared_1440_ = v_isSharedCheck_1444_;
goto v_resetjp_1438_;
}
else
{
lean_inc(v_a_1437_);
lean_dec(v___x_1431_);
v___x_1439_ = lean_box(0);
v_isShared_1440_ = v_isSharedCheck_1444_;
goto v_resetjp_1438_;
}
v_resetjp_1438_:
{
lean_object* v___x_1442_; 
if (v_isShared_1440_ == 0)
{
v___x_1442_ = v___x_1439_;
goto v_reusejp_1441_;
}
else
{
lean_object* v_reuseFailAlloc_1443_; 
v_reuseFailAlloc_1443_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1443_, 0, v_a_1437_);
v___x_1442_ = v_reuseFailAlloc_1443_;
goto v_reusejp_1441_;
}
v_reusejp_1441_:
{
return v___x_1442_;
}
}
}
}
else
{
lean_object* v_a_1445_; lean_object* v___x_1447_; uint8_t v_isShared_1448_; uint8_t v_isSharedCheck_1452_; 
lean_dec_ref(v___f_1425_);
lean_del_object(v___x_1422_);
lean_dec(v_tail_1420_);
lean_dec(v_x_1410_);
lean_dec_ref(v_compFieldVars_1408_);
lean_dec_ref(v_params_1407_);
lean_dec(v_lparams_1406_);
lean_dec(v___x_1405_);
v_a_1445_ = lean_ctor_get(v___x_1428_, 0);
v_isSharedCheck_1452_ = !lean_is_exclusive(v___x_1428_);
if (v_isSharedCheck_1452_ == 0)
{
v___x_1447_ = v___x_1428_;
v_isShared_1448_ = v_isSharedCheck_1452_;
goto v_resetjp_1446_;
}
else
{
lean_inc(v_a_1445_);
lean_dec(v___x_1428_);
v___x_1447_ = lean_box(0);
v_isShared_1448_ = v_isSharedCheck_1452_;
goto v_resetjp_1446_;
}
v_resetjp_1446_:
{
lean_object* v___x_1450_; 
if (v_isShared_1448_ == 0)
{
v___x_1450_ = v___x_1447_;
goto v_reusejp_1449_;
}
else
{
lean_object* v_reuseFailAlloc_1451_; 
v_reuseFailAlloc_1451_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1451_, 0, v_a_1445_);
v___x_1450_ = v_reuseFailAlloc_1451_;
goto v_reusejp_1449_;
}
v_reusejp_1449_:
{
return v___x_1450_;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_List_mapM_loop___at___00Lean_Elab_ComputedFields_mkImplType_spec__1___boxed(lean_object* v___x_1454_, lean_object* v_lparams_1455_, lean_object* v_params_1456_, lean_object* v_compFieldVars_1457_, lean_object* v_x_1458_, lean_object* v_x_1459_, lean_object* v___y_1460_, lean_object* v___y_1461_, lean_object* v___y_1462_, lean_object* v___y_1463_, lean_object* v___y_1464_, lean_object* v___y_1465_){
_start:
{
lean_object* v_res_1466_; 
v_res_1466_ = l_List_mapM_loop___at___00Lean_Elab_ComputedFields_mkImplType_spec__1(v___x_1454_, v_lparams_1455_, v_params_1456_, v_compFieldVars_1457_, v_x_1458_, v_x_1459_, v___y_1460_, v___y_1461_, v___y_1462_, v___y_1463_, v___y_1464_);
lean_dec(v___y_1464_);
lean_dec_ref(v___y_1463_);
lean_dec(v___y_1462_);
lean_dec_ref(v___y_1461_);
lean_dec_ref(v___y_1460_);
return v_res_1466_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_ComputedFields_mkImplType(lean_object* v_a_1467_, lean_object* v_a_1468_, lean_object* v_a_1469_, lean_object* v_a_1470_, lean_object* v_a_1471_){
_start:
{
lean_object* v_toInductiveVal_1473_; lean_object* v_toConstantVal_1474_; lean_object* v_lparams_1475_; lean_object* v_params_1476_; lean_object* v_compFieldVars_1477_; lean_object* v_numParams_1478_; lean_object* v_ctors_1479_; uint8_t v_isUnsafe_1480_; uint8_t v_isImpredicative_1481_; uint8_t v_isK_1482_; uint8_t v_hasProjections_1483_; uint8_t v_hasEta_1484_; uint8_t v_hasLargeElim_1485_; lean_object* v_name_1486_; lean_object* v_levelParams_1487_; lean_object* v_type_1488_; lean_object* v___x_1489_; lean_object* v___x_1490_; lean_object* v___x_1491_; lean_object* v___x_1492_; 
v_toInductiveVal_1473_ = lean_ctor_get(v_a_1467_, 0);
v_toConstantVal_1474_ = lean_ctor_get(v_toInductiveVal_1473_, 0);
v_lparams_1475_ = lean_ctor_get(v_a_1467_, 1);
v_params_1476_ = lean_ctor_get(v_a_1467_, 2);
v_compFieldVars_1477_ = lean_ctor_get(v_a_1467_, 4);
v_numParams_1478_ = lean_ctor_get(v_toInductiveVal_1473_, 1);
v_ctors_1479_ = lean_ctor_get(v_toInductiveVal_1473_, 4);
v_isUnsafe_1480_ = lean_ctor_get_uint8(v_toInductiveVal_1473_, sizeof(void*)*6 + 1);
v_isImpredicative_1481_ = lean_ctor_get_uint8(v_toInductiveVal_1473_, sizeof(void*)*6 + 2);
v_isK_1482_ = lean_ctor_get_uint8(v_toInductiveVal_1473_, sizeof(void*)*6 + 3);
v_hasProjections_1483_ = lean_ctor_get_uint8(v_toInductiveVal_1473_, sizeof(void*)*6 + 4);
v_hasEta_1484_ = lean_ctor_get_uint8(v_toInductiveVal_1473_, sizeof(void*)*6 + 5);
v_hasLargeElim_1485_ = lean_ctor_get_uint8(v_toInductiveVal_1473_, sizeof(void*)*6 + 6);
v_name_1486_ = lean_ctor_get(v_toConstantVal_1474_, 0);
v_levelParams_1487_ = lean_ctor_get(v_toConstantVal_1474_, 1);
v_type_1488_ = lean_ctor_get(v_toConstantVal_1474_, 2);
v___x_1489_ = ((lean_object*)(l_List_mapM_loop___at___00Lean_Elab_ComputedFields_mkImplType_spec__1___closed__1));
lean_inc(v_name_1486_);
v___x_1490_ = l_Lean_Name_append(v_name_1486_, v___x_1489_);
v___x_1491_ = lean_box(0);
lean_inc(v_ctors_1479_);
lean_inc_ref(v_compFieldVars_1477_);
lean_inc_ref(v_params_1476_);
lean_inc(v_lparams_1475_);
lean_inc(v___x_1490_);
v___x_1492_ = l_List_mapM_loop___at___00Lean_Elab_ComputedFields_mkImplType_spec__1(v___x_1490_, v_lparams_1475_, v_params_1476_, v_compFieldVars_1477_, v_ctors_1479_, v___x_1491_, v_a_1467_, v_a_1468_, v_a_1469_, v_a_1470_, v_a_1471_);
if (lean_obj_tag(v___x_1492_) == 0)
{
lean_object* v_a_1493_; lean_object* v___x_1494_; lean_object* v___x_1495_; lean_object* v___x_1496_; uint8_t v___x_1497_; lean_object* v___x_1498_; 
v_a_1493_ = lean_ctor_get(v___x_1492_, 0);
lean_inc(v_a_1493_);
lean_dec_ref_known(v___x_1492_, 1);
lean_inc_ref(v_type_1488_);
lean_inc(v___x_1490_);
v___x_1494_ = lean_alloc_ctor(0, 3, 5);
lean_ctor_set(v___x_1494_, 0, v___x_1490_);
lean_ctor_set(v___x_1494_, 1, v_type_1488_);
lean_ctor_set(v___x_1494_, 2, v_a_1493_);
lean_ctor_set_uint8(v___x_1494_, sizeof(void*)*3, v_isImpredicative_1481_);
lean_ctor_set_uint8(v___x_1494_, sizeof(void*)*3 + 1, v_isK_1482_);
lean_ctor_set_uint8(v___x_1494_, sizeof(void*)*3 + 2, v_hasProjections_1483_);
lean_ctor_set_uint8(v___x_1494_, sizeof(void*)*3 + 3, v_hasEta_1484_);
lean_ctor_set_uint8(v___x_1494_, sizeof(void*)*3 + 4, v_hasLargeElim_1485_);
v___x_1495_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1495_, 0, v___x_1494_);
lean_ctor_set(v___x_1495_, 1, v___x_1491_);
lean_inc(v_numParams_1478_);
lean_inc(v_levelParams_1487_);
v___x_1496_ = lean_alloc_ctor(6, 3, 1);
lean_ctor_set(v___x_1496_, 0, v_levelParams_1487_);
lean_ctor_set(v___x_1496_, 1, v_numParams_1478_);
lean_ctor_set(v___x_1496_, 2, v___x_1495_);
lean_ctor_set_uint8(v___x_1496_, sizeof(void*)*3, v_isUnsafe_1480_);
v___x_1497_ = 0;
v___x_1498_ = l_Lean_addDecl(v___x_1496_, v___x_1497_, v_a_1470_, v_a_1471_);
if (lean_obj_tag(v___x_1498_) == 0)
{
lean_object* v___x_1500_; uint8_t v_isShared_1501_; uint8_t v_isSharedCheck_1505_; 
v_isSharedCheck_1505_ = !lean_is_exclusive(v___x_1498_);
if (v_isSharedCheck_1505_ == 0)
{
lean_object* v_unused_1506_; 
v_unused_1506_ = lean_ctor_get(v___x_1498_, 0);
lean_dec(v_unused_1506_);
v___x_1500_ = v___x_1498_;
v_isShared_1501_ = v_isSharedCheck_1505_;
goto v_resetjp_1499_;
}
else
{
lean_dec(v___x_1498_);
v___x_1500_ = lean_box(0);
v_isShared_1501_ = v_isSharedCheck_1505_;
goto v_resetjp_1499_;
}
v_resetjp_1499_:
{
lean_object* v___x_1503_; 
if (v_isShared_1501_ == 0)
{
lean_ctor_set(v___x_1500_, 0, v___x_1490_);
v___x_1503_ = v___x_1500_;
goto v_reusejp_1502_;
}
else
{
lean_object* v_reuseFailAlloc_1504_; 
v_reuseFailAlloc_1504_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1504_, 0, v___x_1490_);
v___x_1503_ = v_reuseFailAlloc_1504_;
goto v_reusejp_1502_;
}
v_reusejp_1502_:
{
return v___x_1503_;
}
}
}
else
{
lean_object* v_a_1507_; lean_object* v___x_1509_; uint8_t v_isShared_1510_; uint8_t v_isSharedCheck_1514_; 
lean_dec(v___x_1490_);
v_a_1507_ = lean_ctor_get(v___x_1498_, 0);
v_isSharedCheck_1514_ = !lean_is_exclusive(v___x_1498_);
if (v_isSharedCheck_1514_ == 0)
{
v___x_1509_ = v___x_1498_;
v_isShared_1510_ = v_isSharedCheck_1514_;
goto v_resetjp_1508_;
}
else
{
lean_inc(v_a_1507_);
lean_dec(v___x_1498_);
v___x_1509_ = lean_box(0);
v_isShared_1510_ = v_isSharedCheck_1514_;
goto v_resetjp_1508_;
}
v_resetjp_1508_:
{
lean_object* v___x_1512_; 
if (v_isShared_1510_ == 0)
{
v___x_1512_ = v___x_1509_;
goto v_reusejp_1511_;
}
else
{
lean_object* v_reuseFailAlloc_1513_; 
v_reuseFailAlloc_1513_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1513_, 0, v_a_1507_);
v___x_1512_ = v_reuseFailAlloc_1513_;
goto v_reusejp_1511_;
}
v_reusejp_1511_:
{
return v___x_1512_;
}
}
}
}
else
{
lean_object* v_a_1515_; lean_object* v___x_1517_; uint8_t v_isShared_1518_; uint8_t v_isSharedCheck_1522_; 
lean_dec(v___x_1490_);
v_a_1515_ = lean_ctor_get(v___x_1492_, 0);
v_isSharedCheck_1522_ = !lean_is_exclusive(v___x_1492_);
if (v_isSharedCheck_1522_ == 0)
{
v___x_1517_ = v___x_1492_;
v_isShared_1518_ = v_isSharedCheck_1522_;
goto v_resetjp_1516_;
}
else
{
lean_inc(v_a_1515_);
lean_dec(v___x_1492_);
v___x_1517_ = lean_box(0);
v_isShared_1518_ = v_isSharedCheck_1522_;
goto v_resetjp_1516_;
}
v_resetjp_1516_:
{
lean_object* v___x_1520_; 
if (v_isShared_1518_ == 0)
{
v___x_1520_ = v___x_1517_;
goto v_reusejp_1519_;
}
else
{
lean_object* v_reuseFailAlloc_1521_; 
v_reuseFailAlloc_1521_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1521_, 0, v_a_1515_);
v___x_1520_ = v_reuseFailAlloc_1521_;
goto v_reusejp_1519_;
}
v_reusejp_1519_:
{
return v___x_1520_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_ComputedFields_mkImplType___boxed(lean_object* v_a_1523_, lean_object* v_a_1524_, lean_object* v_a_1525_, lean_object* v_a_1526_, lean_object* v_a_1527_, lean_object* v_a_1528_){
_start:
{
lean_object* v_res_1529_; 
v_res_1529_ = l_Lean_Elab_ComputedFields_mkImplType(v_a_1523_, v_a_1524_, v_a_1525_, v_a_1526_, v_a_1527_);
lean_dec(v_a_1527_);
lean_dec_ref(v_a_1526_);
lean_dec(v_a_1525_);
lean_dec_ref(v_a_1524_);
lean_dec_ref(v_a_1523_);
return v_res_1529_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLetDecl___at___00Lean_Elab_ComputedFields_overrideCasesOn_spec__2___redArg___lam__0(lean_object* v_k_1530_, lean_object* v___y_1531_, lean_object* v_b_1532_, lean_object* v___y_1533_, lean_object* v___y_1534_, lean_object* v___y_1535_, lean_object* v___y_1536_){
_start:
{
lean_object* v___x_1538_; 
lean_inc(v___y_1536_);
lean_inc_ref(v___y_1535_);
lean_inc(v___y_1534_);
lean_inc_ref(v___y_1533_);
lean_inc_ref(v___y_1531_);
v___x_1538_ = lean_apply_7(v_k_1530_, v_b_1532_, v___y_1531_, v___y_1533_, v___y_1534_, v___y_1535_, v___y_1536_, lean_box(0));
return v___x_1538_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLetDecl___at___00Lean_Elab_ComputedFields_overrideCasesOn_spec__2___redArg___lam__0___boxed(lean_object* v_k_1539_, lean_object* v___y_1540_, lean_object* v_b_1541_, lean_object* v___y_1542_, lean_object* v___y_1543_, lean_object* v___y_1544_, lean_object* v___y_1545_, lean_object* v___y_1546_){
_start:
{
lean_object* v_res_1547_; 
v_res_1547_ = l_Lean_Meta_withLetDecl___at___00Lean_Elab_ComputedFields_overrideCasesOn_spec__2___redArg___lam__0(v_k_1539_, v___y_1540_, v_b_1541_, v___y_1542_, v___y_1543_, v___y_1544_, v___y_1545_);
lean_dec(v___y_1545_);
lean_dec_ref(v___y_1544_);
lean_dec(v___y_1543_);
lean_dec_ref(v___y_1542_);
lean_dec_ref(v___y_1540_);
return v_res_1547_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLetDecl___at___00Lean_Elab_ComputedFields_overrideCasesOn_spec__2___redArg(lean_object* v_name_1548_, lean_object* v_type_1549_, lean_object* v_val_1550_, lean_object* v_k_1551_, uint8_t v_nondep_1552_, uint8_t v_kind_1553_, lean_object* v___y_1554_, lean_object* v___y_1555_, lean_object* v___y_1556_, lean_object* v___y_1557_, lean_object* v___y_1558_){
_start:
{
lean_object* v___f_1560_; lean_object* v___x_1561_; 
lean_inc_ref(v___y_1554_);
v___f_1560_ = lean_alloc_closure((void*)(l_Lean_Meta_withLetDecl___at___00Lean_Elab_ComputedFields_overrideCasesOn_spec__2___redArg___lam__0___boxed), 8, 2);
lean_closure_set(v___f_1560_, 0, v_k_1551_);
lean_closure_set(v___f_1560_, 1, v___y_1554_);
v___x_1561_ = l___private_Lean_Meta_Basic_0__Lean_Meta_withLetDeclImp(lean_box(0), v_name_1548_, v_type_1549_, v_val_1550_, v___f_1560_, v_nondep_1552_, v_kind_1553_, v___y_1555_, v___y_1556_, v___y_1557_, v___y_1558_);
if (lean_obj_tag(v___x_1561_) == 0)
{
return v___x_1561_;
}
else
{
lean_object* v_a_1562_; lean_object* v___x_1564_; uint8_t v_isShared_1565_; uint8_t v_isSharedCheck_1569_; 
v_a_1562_ = lean_ctor_get(v___x_1561_, 0);
v_isSharedCheck_1569_ = !lean_is_exclusive(v___x_1561_);
if (v_isSharedCheck_1569_ == 0)
{
v___x_1564_ = v___x_1561_;
v_isShared_1565_ = v_isSharedCheck_1569_;
goto v_resetjp_1563_;
}
else
{
lean_inc(v_a_1562_);
lean_dec(v___x_1561_);
v___x_1564_ = lean_box(0);
v_isShared_1565_ = v_isSharedCheck_1569_;
goto v_resetjp_1563_;
}
v_resetjp_1563_:
{
lean_object* v___x_1567_; 
if (v_isShared_1565_ == 0)
{
v___x_1567_ = v___x_1564_;
goto v_reusejp_1566_;
}
else
{
lean_object* v_reuseFailAlloc_1568_; 
v_reuseFailAlloc_1568_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1568_, 0, v_a_1562_);
v___x_1567_ = v_reuseFailAlloc_1568_;
goto v_reusejp_1566_;
}
v_reusejp_1566_:
{
return v___x_1567_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLetDecl___at___00Lean_Elab_ComputedFields_overrideCasesOn_spec__2___redArg___boxed(lean_object* v_name_1570_, lean_object* v_type_1571_, lean_object* v_val_1572_, lean_object* v_k_1573_, lean_object* v_nondep_1574_, lean_object* v_kind_1575_, lean_object* v___y_1576_, lean_object* v___y_1577_, lean_object* v___y_1578_, lean_object* v___y_1579_, lean_object* v___y_1580_, lean_object* v___y_1581_){
_start:
{
uint8_t v_nondep_boxed_1582_; uint8_t v_kind_boxed_1583_; lean_object* v_res_1584_; 
v_nondep_boxed_1582_ = lean_unbox(v_nondep_1574_);
v_kind_boxed_1583_ = lean_unbox(v_kind_1575_);
v_res_1584_ = l_Lean_Meta_withLetDecl___at___00Lean_Elab_ComputedFields_overrideCasesOn_spec__2___redArg(v_name_1570_, v_type_1571_, v_val_1572_, v_k_1573_, v_nondep_boxed_1582_, v_kind_boxed_1583_, v___y_1576_, v___y_1577_, v___y_1578_, v___y_1579_, v___y_1580_);
lean_dec(v___y_1580_);
lean_dec_ref(v___y_1579_);
lean_dec(v___y_1578_);
lean_dec_ref(v___y_1577_);
lean_dec_ref(v___y_1576_);
return v_res_1584_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLetDecl___at___00Lean_Elab_ComputedFields_overrideCasesOn_spec__2(lean_object* v_00_u03b1_1585_, lean_object* v_name_1586_, lean_object* v_type_1587_, lean_object* v_val_1588_, lean_object* v_k_1589_, uint8_t v_nondep_1590_, uint8_t v_kind_1591_, lean_object* v___y_1592_, lean_object* v___y_1593_, lean_object* v___y_1594_, lean_object* v___y_1595_, lean_object* v___y_1596_){
_start:
{
lean_object* v___x_1598_; 
v___x_1598_ = l_Lean_Meta_withLetDecl___at___00Lean_Elab_ComputedFields_overrideCasesOn_spec__2___redArg(v_name_1586_, v_type_1587_, v_val_1588_, v_k_1589_, v_nondep_1590_, v_kind_1591_, v___y_1592_, v___y_1593_, v___y_1594_, v___y_1595_, v___y_1596_);
return v___x_1598_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLetDecl___at___00Lean_Elab_ComputedFields_overrideCasesOn_spec__2___boxed(lean_object* v_00_u03b1_1599_, lean_object* v_name_1600_, lean_object* v_type_1601_, lean_object* v_val_1602_, lean_object* v_k_1603_, lean_object* v_nondep_1604_, lean_object* v_kind_1605_, lean_object* v___y_1606_, lean_object* v___y_1607_, lean_object* v___y_1608_, lean_object* v___y_1609_, lean_object* v___y_1610_, lean_object* v___y_1611_){
_start:
{
uint8_t v_nondep_boxed_1612_; uint8_t v_kind_boxed_1613_; lean_object* v_res_1614_; 
v_nondep_boxed_1612_ = lean_unbox(v_nondep_1604_);
v_kind_boxed_1613_ = lean_unbox(v_kind_1605_);
v_res_1614_ = l_Lean_Meta_withLetDecl___at___00Lean_Elab_ComputedFields_overrideCasesOn_spec__2(v_00_u03b1_1599_, v_name_1600_, v_type_1601_, v_val_1602_, v_k_1603_, v_nondep_boxed_1612_, v_kind_boxed_1613_, v___y_1606_, v___y_1607_, v___y_1608_, v___y_1609_, v___y_1610_);
lean_dec(v___y_1610_);
lean_dec_ref(v___y_1609_);
lean_dec(v___y_1608_);
lean_dec_ref(v___y_1607_);
lean_dec_ref(v___y_1606_);
return v_res_1614_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_ComputedFields_overrideCasesOn___lam__0(lean_object* v___x_1615_, lean_object* v___x_1616_, lean_object* v_majorImpl_1617_, lean_object* v_m_1618_, lean_object* v___y_1619_, lean_object* v___y_1620_, lean_object* v___y_1621_, lean_object* v___y_1622_, lean_object* v___y_1623_){
_start:
{
lean_object* v___x_1625_; lean_object* v___x_1626_; lean_object* v___x_1627_; lean_object* v___x_1628_; lean_object* v___x_1629_; uint8_t v___x_1630_; uint8_t v___x_1631_; uint8_t v___x_1632_; lean_object* v___x_1633_; 
v___x_1625_ = lean_mk_empty_array_with_capacity(v___x_1615_);
lean_inc_ref(v_m_1618_);
lean_inc_ref(v___x_1625_);
v___x_1626_ = lean_array_push(v___x_1625_, v_m_1618_);
v___x_1627_ = l_Array_append___redArg(v___x_1626_, v___x_1616_);
v___x_1628_ = lean_array_push(v___x_1625_, v_majorImpl_1617_);
v___x_1629_ = l_Array_append___redArg(v___x_1627_, v___x_1628_);
lean_dec_ref(v___x_1628_);
v___x_1630_ = 0;
v___x_1631_ = 1;
v___x_1632_ = 1;
v___x_1633_ = l_Lean_Meta_mkLambdaFVars(v___x_1629_, v_m_1618_, v___x_1630_, v___x_1631_, v___x_1630_, v___x_1631_, v___x_1632_, v___y_1620_, v___y_1621_, v___y_1622_, v___y_1623_);
lean_dec_ref(v___x_1629_);
return v___x_1633_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_ComputedFields_overrideCasesOn___lam__0___boxed(lean_object* v___x_1634_, lean_object* v___x_1635_, lean_object* v_majorImpl_1636_, lean_object* v_m_1637_, lean_object* v___y_1638_, lean_object* v___y_1639_, lean_object* v___y_1640_, lean_object* v___y_1641_, lean_object* v___y_1642_, lean_object* v___y_1643_){
_start:
{
lean_object* v_res_1644_; 
v_res_1644_ = l_Lean_Elab_ComputedFields_overrideCasesOn___lam__0(v___x_1634_, v___x_1635_, v_majorImpl_1636_, v_m_1637_, v___y_1638_, v___y_1639_, v___y_1640_, v___y_1641_, v___y_1642_);
lean_dec(v___y_1642_);
lean_dec_ref(v___y_1641_);
lean_dec(v___y_1640_);
lean_dec_ref(v___y_1639_);
lean_dec_ref(v___y_1638_);
lean_dec_ref(v___x_1635_);
lean_dec(v___x_1634_);
return v_res_1644_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_ComputedFields_overrideCasesOn___lam__1(lean_object* v___x_1648_, lean_object* v___x_1649_, lean_object* v_constMotive_1650_, lean_object* v_majorImpl_1651_, lean_object* v___y_1652_, lean_object* v___y_1653_, lean_object* v___y_1654_, lean_object* v___y_1655_, lean_object* v___y_1656_){
_start:
{
lean_object* v___f_1658_; lean_object* v___x_1659_; 
v___f_1658_ = lean_alloc_closure((void*)(l_Lean_Elab_ComputedFields_overrideCasesOn___lam__0___boxed), 10, 3);
lean_closure_set(v___f_1658_, 0, v___x_1648_);
lean_closure_set(v___f_1658_, 1, v___x_1649_);
lean_closure_set(v___f_1658_, 2, v_majorImpl_1651_);
lean_inc_ref(v_constMotive_1650_);
v___x_1659_ = lean_infer_type(v_constMotive_1650_, v___y_1653_, v___y_1654_, v___y_1655_, v___y_1656_);
if (lean_obj_tag(v___x_1659_) == 0)
{
lean_object* v_a_1660_; lean_object* v___x_1661_; uint8_t v___x_1662_; uint8_t v___x_1663_; lean_object* v___x_1664_; 
v_a_1660_ = lean_ctor_get(v___x_1659_, 0);
lean_inc(v_a_1660_);
lean_dec_ref_known(v___x_1659_, 1);
v___x_1661_ = ((lean_object*)(l_Lean_Elab_ComputedFields_overrideCasesOn___lam__1___closed__1));
v___x_1662_ = 0;
v___x_1663_ = 0;
v___x_1664_ = l_Lean_Meta_withLetDecl___at___00Lean_Elab_ComputedFields_overrideCasesOn_spec__2___redArg(v___x_1661_, v_a_1660_, v_constMotive_1650_, v___f_1658_, v___x_1662_, v___x_1663_, v___y_1652_, v___y_1653_, v___y_1654_, v___y_1655_, v___y_1656_);
return v___x_1664_;
}
else
{
lean_dec_ref(v___f_1658_);
lean_dec_ref(v_constMotive_1650_);
return v___x_1659_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_ComputedFields_overrideCasesOn___lam__1___boxed(lean_object* v___x_1665_, lean_object* v___x_1666_, lean_object* v_constMotive_1667_, lean_object* v_majorImpl_1668_, lean_object* v___y_1669_, lean_object* v___y_1670_, lean_object* v___y_1671_, lean_object* v___y_1672_, lean_object* v___y_1673_, lean_object* v___y_1674_){
_start:
{
lean_object* v_res_1675_; 
v_res_1675_ = l_Lean_Elab_ComputedFields_overrideCasesOn___lam__1(v___x_1665_, v___x_1666_, v_constMotive_1667_, v_majorImpl_1668_, v___y_1669_, v___y_1670_, v___y_1671_, v___y_1672_, v___y_1673_);
lean_dec(v___y_1673_);
lean_dec_ref(v___y_1672_);
lean_dec(v___y_1671_);
lean_dec_ref(v___y_1670_);
lean_dec_ref(v___y_1669_);
return v_res_1675_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00Lean_Elab_ComputedFields_overrideCasesOn_spec__3_spec__4___redArg(lean_object* v_name_1676_, uint8_t v_bi_1677_, lean_object* v_type_1678_, lean_object* v_k_1679_, uint8_t v_kind_1680_, lean_object* v___y_1681_, lean_object* v___y_1682_, lean_object* v___y_1683_, lean_object* v___y_1684_, lean_object* v___y_1685_){
_start:
{
lean_object* v___f_1687_; lean_object* v___x_1688_; 
lean_inc_ref(v___y_1681_);
v___f_1687_ = lean_alloc_closure((void*)(l_Lean_Meta_withLetDecl___at___00Lean_Elab_ComputedFields_overrideCasesOn_spec__2___redArg___lam__0___boxed), 8, 2);
lean_closure_set(v___f_1687_, 0, v_k_1679_);
lean_closure_set(v___f_1687_, 1, v___y_1681_);
v___x_1688_ = l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalDeclImp(lean_box(0), v_name_1676_, v_bi_1677_, v_type_1678_, v___f_1687_, v_kind_1680_, v___y_1682_, v___y_1683_, v___y_1684_, v___y_1685_);
if (lean_obj_tag(v___x_1688_) == 0)
{
return v___x_1688_;
}
else
{
lean_object* v_a_1689_; lean_object* v___x_1691_; uint8_t v_isShared_1692_; uint8_t v_isSharedCheck_1696_; 
v_a_1689_ = lean_ctor_get(v___x_1688_, 0);
v_isSharedCheck_1696_ = !lean_is_exclusive(v___x_1688_);
if (v_isSharedCheck_1696_ == 0)
{
v___x_1691_ = v___x_1688_;
v_isShared_1692_ = v_isSharedCheck_1696_;
goto v_resetjp_1690_;
}
else
{
lean_inc(v_a_1689_);
lean_dec(v___x_1688_);
v___x_1691_ = lean_box(0);
v_isShared_1692_ = v_isSharedCheck_1696_;
goto v_resetjp_1690_;
}
v_resetjp_1690_:
{
lean_object* v___x_1694_; 
if (v_isShared_1692_ == 0)
{
v___x_1694_ = v___x_1691_;
goto v_reusejp_1693_;
}
else
{
lean_object* v_reuseFailAlloc_1695_; 
v_reuseFailAlloc_1695_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1695_, 0, v_a_1689_);
v___x_1694_ = v_reuseFailAlloc_1695_;
goto v_reusejp_1693_;
}
v_reusejp_1693_:
{
return v___x_1694_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00Lean_Elab_ComputedFields_overrideCasesOn_spec__3_spec__4___redArg___boxed(lean_object* v_name_1697_, lean_object* v_bi_1698_, lean_object* v_type_1699_, lean_object* v_k_1700_, lean_object* v_kind_1701_, lean_object* v___y_1702_, lean_object* v___y_1703_, lean_object* v___y_1704_, lean_object* v___y_1705_, lean_object* v___y_1706_, lean_object* v___y_1707_){
_start:
{
uint8_t v_bi_boxed_1708_; uint8_t v_kind_boxed_1709_; lean_object* v_res_1710_; 
v_bi_boxed_1708_ = lean_unbox(v_bi_1698_);
v_kind_boxed_1709_ = lean_unbox(v_kind_1701_);
v_res_1710_ = l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00Lean_Elab_ComputedFields_overrideCasesOn_spec__3_spec__4___redArg(v_name_1697_, v_bi_boxed_1708_, v_type_1699_, v_k_1700_, v_kind_boxed_1709_, v___y_1702_, v___y_1703_, v___y_1704_, v___y_1705_, v___y_1706_);
lean_dec(v___y_1706_);
lean_dec_ref(v___y_1705_);
lean_dec(v___y_1704_);
lean_dec_ref(v___y_1703_);
lean_dec_ref(v___y_1702_);
return v_res_1710_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDeclD___at___00Lean_Elab_ComputedFields_overrideCasesOn_spec__3___redArg(lean_object* v_name_1711_, lean_object* v_type_1712_, lean_object* v_k_1713_, lean_object* v___y_1714_, lean_object* v___y_1715_, lean_object* v___y_1716_, lean_object* v___y_1717_, lean_object* v___y_1718_){
_start:
{
uint8_t v___x_1720_; uint8_t v___x_1721_; lean_object* v___x_1722_; 
v___x_1720_ = 0;
v___x_1721_ = 0;
v___x_1722_ = l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00Lean_Elab_ComputedFields_overrideCasesOn_spec__3_spec__4___redArg(v_name_1711_, v___x_1720_, v_type_1712_, v_k_1713_, v___x_1721_, v___y_1714_, v___y_1715_, v___y_1716_, v___y_1717_, v___y_1718_);
return v___x_1722_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDeclD___at___00Lean_Elab_ComputedFields_overrideCasesOn_spec__3___redArg___boxed(lean_object* v_name_1723_, lean_object* v_type_1724_, lean_object* v_k_1725_, lean_object* v___y_1726_, lean_object* v___y_1727_, lean_object* v___y_1728_, lean_object* v___y_1729_, lean_object* v___y_1730_, lean_object* v___y_1731_){
_start:
{
lean_object* v_res_1732_; 
v_res_1732_ = l_Lean_Meta_withLocalDeclD___at___00Lean_Elab_ComputedFields_overrideCasesOn_spec__3___redArg(v_name_1723_, v_type_1724_, v_k_1725_, v___y_1726_, v___y_1727_, v___y_1728_, v___y_1729_, v___y_1730_);
lean_dec(v___y_1730_);
lean_dec_ref(v___y_1729_);
lean_dec(v___y_1728_);
lean_dec_ref(v___y_1727_);
lean_dec_ref(v___y_1726_);
return v_res_1732_;
}
}
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00Lean_Elab_ComputedFields_overrideCasesOn_spec__5(lean_object* v_a_1733_, lean_object* v_a_1734_){
_start:
{
if (lean_obj_tag(v_a_1733_) == 0)
{
lean_object* v___x_1735_; 
v___x_1735_ = l_List_reverse___redArg(v_a_1734_);
return v___x_1735_;
}
else
{
lean_object* v_head_1736_; lean_object* v_tail_1737_; lean_object* v___x_1739_; uint8_t v_isShared_1740_; uint8_t v_isSharedCheck_1746_; 
v_head_1736_ = lean_ctor_get(v_a_1733_, 0);
v_tail_1737_ = lean_ctor_get(v_a_1733_, 1);
v_isSharedCheck_1746_ = !lean_is_exclusive(v_a_1733_);
if (v_isSharedCheck_1746_ == 0)
{
v___x_1739_ = v_a_1733_;
v_isShared_1740_ = v_isSharedCheck_1746_;
goto v_resetjp_1738_;
}
else
{
lean_inc(v_tail_1737_);
lean_inc(v_head_1736_);
lean_dec(v_a_1733_);
v___x_1739_ = lean_box(0);
v_isShared_1740_ = v_isSharedCheck_1746_;
goto v_resetjp_1738_;
}
v_resetjp_1738_:
{
lean_object* v___x_1741_; lean_object* v___x_1743_; 
v___x_1741_ = l_Lean_mkLevelParam(v_head_1736_);
if (v_isShared_1740_ == 0)
{
lean_ctor_set(v___x_1739_, 1, v_a_1734_);
lean_ctor_set(v___x_1739_, 0, v___x_1741_);
v___x_1743_ = v___x_1739_;
goto v_reusejp_1742_;
}
else
{
lean_object* v_reuseFailAlloc_1745_; 
v_reuseFailAlloc_1745_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1745_, 0, v___x_1741_);
lean_ctor_set(v_reuseFailAlloc_1745_, 1, v_a_1734_);
v___x_1743_ = v_reuseFailAlloc_1745_;
goto v_reusejp_1742_;
}
v_reusejp_1742_:
{
v_a_1733_ = v_tail_1737_;
v_a_1734_ = v___x_1743_;
goto _start;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00Lean_Elab_ComputedFields_overrideCasesOn_spec__1___redArg(lean_object* v_a_1747_, lean_object* v_b_1748_){
_start:
{
lean_object* v_array_1749_; lean_object* v_start_1750_; lean_object* v_stop_1751_; lean_object* v___x_1753_; uint8_t v_isShared_1754_; uint8_t v_isSharedCheck_1764_; 
v_array_1749_ = lean_ctor_get(v_a_1747_, 0);
v_start_1750_ = lean_ctor_get(v_a_1747_, 1);
v_stop_1751_ = lean_ctor_get(v_a_1747_, 2);
v_isSharedCheck_1764_ = !lean_is_exclusive(v_a_1747_);
if (v_isSharedCheck_1764_ == 0)
{
v___x_1753_ = v_a_1747_;
v_isShared_1754_ = v_isSharedCheck_1764_;
goto v_resetjp_1752_;
}
else
{
lean_inc(v_stop_1751_);
lean_inc(v_start_1750_);
lean_inc(v_array_1749_);
lean_dec(v_a_1747_);
v___x_1753_ = lean_box(0);
v_isShared_1754_ = v_isSharedCheck_1764_;
goto v_resetjp_1752_;
}
v_resetjp_1752_:
{
uint8_t v___x_1755_; 
v___x_1755_ = lean_nat_dec_lt(v_start_1750_, v_stop_1751_);
if (v___x_1755_ == 0)
{
lean_del_object(v___x_1753_);
lean_dec(v_stop_1751_);
lean_dec(v_start_1750_);
lean_dec_ref(v_array_1749_);
return v_b_1748_;
}
else
{
lean_object* v___x_1756_; lean_object* v___x_1757_; lean_object* v___x_1759_; 
v___x_1756_ = lean_unsigned_to_nat(1u);
v___x_1757_ = lean_nat_add(v_start_1750_, v___x_1756_);
lean_inc_ref(v_array_1749_);
if (v_isShared_1754_ == 0)
{
lean_ctor_set(v___x_1753_, 1, v___x_1757_);
v___x_1759_ = v___x_1753_;
goto v_reusejp_1758_;
}
else
{
lean_object* v_reuseFailAlloc_1763_; 
v_reuseFailAlloc_1763_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_1763_, 0, v_array_1749_);
lean_ctor_set(v_reuseFailAlloc_1763_, 1, v___x_1757_);
lean_ctor_set(v_reuseFailAlloc_1763_, 2, v_stop_1751_);
v___x_1759_ = v_reuseFailAlloc_1763_;
goto v_reusejp_1758_;
}
v_reusejp_1758_:
{
lean_object* v___x_1760_; lean_object* v___x_1761_; 
v___x_1760_ = lean_array_fget(v_array_1749_, v_start_1750_);
lean_dec(v_start_1750_);
lean_dec_ref(v_array_1749_);
v___x_1761_ = lean_array_push(v_b_1748_, v___x_1760_);
v_a_1747_ = v___x_1759_;
v_b_1748_ = v___x_1761_;
goto _start;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Array_zipWithMAux___at___00Lean_Elab_ComputedFields_overrideCasesOn_spec__4___lam__0(lean_object* v_b_1765_, lean_object* v_a_1766_, lean_object* v_constMotive_1767_, uint8_t v___x_1768_, lean_object* v_compFieldVars_1769_, lean_object* v_args_1770_, lean_object* v_x_1771_, lean_object* v___y_1772_, lean_object* v___y_1773_, lean_object* v___y_1774_, lean_object* v___y_1775_, lean_object* v___y_1776_){
_start:
{
lean_object* v___x_1778_; 
v___x_1778_ = l_Lean_Elab_ComputedFields_isScalarField(v_b_1765_, v___y_1775_, v___y_1776_);
if (lean_obj_tag(v___x_1778_) == 0)
{
lean_object* v_a_1779_; lean_object* v___x_1780_; lean_object* v___x_1781_; 
v_a_1779_ = lean_ctor_get(v___x_1778_, 0);
lean_inc(v_a_1779_);
lean_dec_ref_known(v___x_1778_, 1);
v___x_1780_ = l_Lean_mkAppN(v_a_1766_, v_args_1770_);
v___x_1781_ = l_Lean_Elab_ComputedFields_mkUnsafeCastTo(v_constMotive_1767_, v___x_1780_, v___y_1773_, v___y_1774_, v___y_1775_, v___y_1776_);
if (lean_obj_tag(v___x_1781_) == 0)
{
lean_object* v_a_1782_; lean_object* v___y_1784_; uint8_t v___x_1789_; 
v_a_1782_ = lean_ctor_get(v___x_1781_, 0);
lean_inc(v_a_1782_);
lean_dec_ref_known(v___x_1781_, 1);
v___x_1789_ = lean_unbox(v_a_1779_);
lean_dec(v_a_1779_);
if (v___x_1789_ == 0)
{
v___y_1784_ = v_compFieldVars_1769_;
goto v___jp_1783_;
}
else
{
lean_object* v___x_1790_; 
lean_dec_ref(v_compFieldVars_1769_);
v___x_1790_ = ((lean_object*)(l_Lean_Elab_ComputedFields_getComputedFieldValue___closed__4));
v___y_1784_ = v___x_1790_;
goto v___jp_1783_;
}
v___jp_1783_:
{
lean_object* v___x_1785_; uint8_t v___x_1786_; uint8_t v___x_1787_; lean_object* v___x_1788_; 
v___x_1785_ = l_Array_append___redArg(v___y_1784_, v_args_1770_);
v___x_1786_ = 0;
v___x_1787_ = 1;
v___x_1788_ = l_Lean_Meta_mkLambdaFVars(v___x_1785_, v_a_1782_, v___x_1786_, v___x_1768_, v___x_1786_, v___x_1768_, v___x_1787_, v___y_1773_, v___y_1774_, v___y_1775_, v___y_1776_);
lean_dec_ref(v___x_1785_);
return v___x_1788_;
}
}
else
{
lean_dec(v_a_1779_);
lean_dec_ref(v_compFieldVars_1769_);
return v___x_1781_;
}
}
else
{
lean_object* v_a_1791_; lean_object* v___x_1793_; uint8_t v_isShared_1794_; uint8_t v_isSharedCheck_1798_; 
lean_dec_ref(v_compFieldVars_1769_);
lean_dec_ref(v_constMotive_1767_);
lean_dec_ref(v_a_1766_);
v_a_1791_ = lean_ctor_get(v___x_1778_, 0);
v_isSharedCheck_1798_ = !lean_is_exclusive(v___x_1778_);
if (v_isSharedCheck_1798_ == 0)
{
v___x_1793_ = v___x_1778_;
v_isShared_1794_ = v_isSharedCheck_1798_;
goto v_resetjp_1792_;
}
else
{
lean_inc(v_a_1791_);
lean_dec(v___x_1778_);
v___x_1793_ = lean_box(0);
v_isShared_1794_ = v_isSharedCheck_1798_;
goto v_resetjp_1792_;
}
v_resetjp_1792_:
{
lean_object* v___x_1796_; 
if (v_isShared_1794_ == 0)
{
v___x_1796_ = v___x_1793_;
goto v_reusejp_1795_;
}
else
{
lean_object* v_reuseFailAlloc_1797_; 
v_reuseFailAlloc_1797_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1797_, 0, v_a_1791_);
v___x_1796_ = v_reuseFailAlloc_1797_;
goto v_reusejp_1795_;
}
v_reusejp_1795_:
{
return v___x_1796_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Array_zipWithMAux___at___00Lean_Elab_ComputedFields_overrideCasesOn_spec__4___lam__0___boxed(lean_object* v_b_1799_, lean_object* v_a_1800_, lean_object* v_constMotive_1801_, lean_object* v___x_1802_, lean_object* v_compFieldVars_1803_, lean_object* v_args_1804_, lean_object* v_x_1805_, lean_object* v___y_1806_, lean_object* v___y_1807_, lean_object* v___y_1808_, lean_object* v___y_1809_, lean_object* v___y_1810_, lean_object* v___y_1811_){
_start:
{
uint8_t v___x_12740__boxed_1812_; lean_object* v_res_1813_; 
v___x_12740__boxed_1812_ = lean_unbox(v___x_1802_);
v_res_1813_ = l_Array_zipWithMAux___at___00Lean_Elab_ComputedFields_overrideCasesOn_spec__4___lam__0(v_b_1799_, v_a_1800_, v_constMotive_1801_, v___x_12740__boxed_1812_, v_compFieldVars_1803_, v_args_1804_, v_x_1805_, v___y_1806_, v___y_1807_, v___y_1808_, v___y_1809_, v___y_1810_);
lean_dec(v___y_1810_);
lean_dec_ref(v___y_1809_);
lean_dec(v___y_1808_);
lean_dec_ref(v___y_1807_);
lean_dec_ref(v___y_1806_);
lean_dec_ref(v_x_1805_);
lean_dec_ref(v_args_1804_);
return v_res_1813_;
}
}
LEAN_EXPORT lean_object* l_Array_zipWithMAux___at___00Lean_Elab_ComputedFields_overrideCasesOn_spec__4(lean_object* v_constMotive_1814_, lean_object* v_compFieldVars_1815_, lean_object* v_as_1816_, lean_object* v_bs_1817_, lean_object* v_i_1818_, lean_object* v_cs_1819_, lean_object* v___y_1820_, lean_object* v___y_1821_, lean_object* v___y_1822_, lean_object* v___y_1823_, lean_object* v___y_1824_){
_start:
{
lean_object* v___x_1826_; uint8_t v___x_1827_; 
v___x_1826_ = lean_array_get_size(v_as_1816_);
v___x_1827_ = lean_nat_dec_lt(v_i_1818_, v___x_1826_);
if (v___x_1827_ == 0)
{
lean_object* v___x_1828_; 
lean_dec(v_i_1818_);
lean_dec_ref(v_compFieldVars_1815_);
lean_dec_ref(v_constMotive_1814_);
v___x_1828_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1828_, 0, v_cs_1819_);
return v___x_1828_;
}
else
{
lean_object* v___x_1829_; uint8_t v___x_1830_; 
v___x_1829_ = lean_array_get_size(v_bs_1817_);
v___x_1830_ = lean_nat_dec_lt(v_i_1818_, v___x_1829_);
if (v___x_1830_ == 0)
{
lean_object* v___x_1831_; 
lean_dec(v_i_1818_);
lean_dec_ref(v_compFieldVars_1815_);
lean_dec_ref(v_constMotive_1814_);
v___x_1831_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1831_, 0, v_cs_1819_);
return v___x_1831_;
}
else
{
lean_object* v_a_1832_; lean_object* v_b_1833_; lean_object* v___x_1834_; lean_object* v___f_1835_; lean_object* v___x_1836_; 
v_a_1832_ = lean_array_fget_borrowed(v_as_1816_, v_i_1818_);
v_b_1833_ = lean_array_fget_borrowed(v_bs_1817_, v_i_1818_);
v___x_1834_ = lean_box(v___x_1830_);
lean_inc_ref(v_compFieldVars_1815_);
lean_inc_ref(v_constMotive_1814_);
lean_inc_n(v_a_1832_, 2);
lean_inc(v_b_1833_);
v___f_1835_ = lean_alloc_closure((void*)(l_Array_zipWithMAux___at___00Lean_Elab_ComputedFields_overrideCasesOn_spec__4___lam__0___boxed), 13, 5);
lean_closure_set(v___f_1835_, 0, v_b_1833_);
lean_closure_set(v___f_1835_, 1, v_a_1832_);
lean_closure_set(v___f_1835_, 2, v_constMotive_1814_);
lean_closure_set(v___f_1835_, 3, v___x_1834_);
lean_closure_set(v___f_1835_, 4, v_compFieldVars_1815_);
v___x_1836_ = lean_infer_type(v_a_1832_, v___y_1821_, v___y_1822_, v___y_1823_, v___y_1824_);
if (lean_obj_tag(v___x_1836_) == 0)
{
lean_object* v_a_1837_; uint8_t v___x_1838_; lean_object* v___x_1839_; 
v_a_1837_ = lean_ctor_get(v___x_1836_, 0);
lean_inc(v_a_1837_);
lean_dec_ref_known(v___x_1836_, 1);
v___x_1838_ = 0;
v___x_1839_ = l_Lean_Meta_forallTelescope___at___00Lean_Elab_ComputedFields_mkImplType_spec__0___redArg(v_a_1837_, v___f_1835_, v___x_1838_, v___y_1820_, v___y_1821_, v___y_1822_, v___y_1823_, v___y_1824_);
if (lean_obj_tag(v___x_1839_) == 0)
{
lean_object* v_a_1840_; lean_object* v___x_1841_; lean_object* v___x_1842_; lean_object* v___x_1843_; 
v_a_1840_ = lean_ctor_get(v___x_1839_, 0);
lean_inc(v_a_1840_);
lean_dec_ref_known(v___x_1839_, 1);
v___x_1841_ = lean_unsigned_to_nat(1u);
v___x_1842_ = lean_nat_add(v_i_1818_, v___x_1841_);
lean_dec(v_i_1818_);
v___x_1843_ = lean_array_push(v_cs_1819_, v_a_1840_);
v_i_1818_ = v___x_1842_;
v_cs_1819_ = v___x_1843_;
goto _start;
}
else
{
lean_object* v_a_1845_; lean_object* v___x_1847_; uint8_t v_isShared_1848_; uint8_t v_isSharedCheck_1852_; 
lean_dec_ref(v_cs_1819_);
lean_dec(v_i_1818_);
lean_dec_ref(v_compFieldVars_1815_);
lean_dec_ref(v_constMotive_1814_);
v_a_1845_ = lean_ctor_get(v___x_1839_, 0);
v_isSharedCheck_1852_ = !lean_is_exclusive(v___x_1839_);
if (v_isSharedCheck_1852_ == 0)
{
v___x_1847_ = v___x_1839_;
v_isShared_1848_ = v_isSharedCheck_1852_;
goto v_resetjp_1846_;
}
else
{
lean_inc(v_a_1845_);
lean_dec(v___x_1839_);
v___x_1847_ = lean_box(0);
v_isShared_1848_ = v_isSharedCheck_1852_;
goto v_resetjp_1846_;
}
v_resetjp_1846_:
{
lean_object* v___x_1850_; 
if (v_isShared_1848_ == 0)
{
v___x_1850_ = v___x_1847_;
goto v_reusejp_1849_;
}
else
{
lean_object* v_reuseFailAlloc_1851_; 
v_reuseFailAlloc_1851_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1851_, 0, v_a_1845_);
v___x_1850_ = v_reuseFailAlloc_1851_;
goto v_reusejp_1849_;
}
v_reusejp_1849_:
{
return v___x_1850_;
}
}
}
}
else
{
lean_object* v_a_1853_; lean_object* v___x_1855_; uint8_t v_isShared_1856_; uint8_t v_isSharedCheck_1860_; 
lean_dec_ref(v___f_1835_);
lean_dec_ref(v_cs_1819_);
lean_dec(v_i_1818_);
lean_dec_ref(v_compFieldVars_1815_);
lean_dec_ref(v_constMotive_1814_);
v_a_1853_ = lean_ctor_get(v___x_1836_, 0);
v_isSharedCheck_1860_ = !lean_is_exclusive(v___x_1836_);
if (v_isSharedCheck_1860_ == 0)
{
v___x_1855_ = v___x_1836_;
v_isShared_1856_ = v_isSharedCheck_1860_;
goto v_resetjp_1854_;
}
else
{
lean_inc(v_a_1853_);
lean_dec(v___x_1836_);
v___x_1855_ = lean_box(0);
v_isShared_1856_ = v_isSharedCheck_1860_;
goto v_resetjp_1854_;
}
v_resetjp_1854_:
{
lean_object* v___x_1858_; 
if (v_isShared_1856_ == 0)
{
v___x_1858_ = v___x_1855_;
goto v_reusejp_1857_;
}
else
{
lean_object* v_reuseFailAlloc_1859_; 
v_reuseFailAlloc_1859_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1859_, 0, v_a_1853_);
v___x_1858_ = v_reuseFailAlloc_1859_;
goto v_reusejp_1857_;
}
v_reusejp_1857_:
{
return v___x_1858_;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Array_zipWithMAux___at___00Lean_Elab_ComputedFields_overrideCasesOn_spec__4___boxed(lean_object* v_constMotive_1861_, lean_object* v_compFieldVars_1862_, lean_object* v_as_1863_, lean_object* v_bs_1864_, lean_object* v_i_1865_, lean_object* v_cs_1866_, lean_object* v___y_1867_, lean_object* v___y_1868_, lean_object* v___y_1869_, lean_object* v___y_1870_, lean_object* v___y_1871_, lean_object* v___y_1872_){
_start:
{
lean_object* v_res_1873_; 
v_res_1873_ = l_Array_zipWithMAux___at___00Lean_Elab_ComputedFields_overrideCasesOn_spec__4(v_constMotive_1861_, v_compFieldVars_1862_, v_as_1863_, v_bs_1864_, v_i_1865_, v_cs_1866_, v___y_1867_, v___y_1868_, v___y_1869_, v___y_1870_, v___y_1871_);
lean_dec(v___y_1871_);
lean_dec_ref(v___y_1870_);
lean_dec(v___y_1869_);
lean_dec_ref(v___y_1868_);
lean_dec_ref(v___y_1867_);
lean_dec_ref(v_bs_1864_);
lean_dec_ref(v_as_1863_);
return v_res_1873_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_ComputedFields_overrideCasesOn___lam__2(lean_object* v_numIndices_1877_, lean_object* v___x_1878_, lean_object* v___x_1879_, lean_object* v_lparams_1880_, lean_object* v_params_1881_, lean_object* v_ctors_1882_, lean_object* v_compFieldVars_1883_, lean_object* v_levelParams_1884_, lean_object* v_xs_1885_, lean_object* v_constMotive_1886_, lean_object* v___y_1887_, lean_object* v___y_1888_, lean_object* v___y_1889_, lean_object* v___y_1890_, lean_object* v___y_1891_){
_start:
{
lean_object* v___x_1893_; lean_object* v___x_1894_; lean_object* v___x_1895_; lean_object* v___x_1896_; lean_object* v___x_1897_; lean_object* v___x_1898_; lean_object* v___f_1899_; lean_object* v___x_1900_; lean_object* v_lower_1902_; lean_object* v_upper_1903_; lean_object* v___x_1942_; lean_object* v___x_1943_; lean_object* v___x_1944_; uint8_t v___x_1945_; 
v___x_1893_ = lean_unsigned_to_nat(1u);
v___x_1894_ = lean_nat_add(v_numIndices_1877_, v___x_1893_);
lean_inc(v___x_1894_);
lean_inc_ref(v_xs_1885_);
v___x_1895_ = l_Array_toSubarray___redArg(v_xs_1885_, v___x_1893_, v___x_1894_);
v___x_1896_ = lean_unsigned_to_nat(0u);
v___x_1897_ = ((lean_object*)(l_Lean_Elab_ComputedFields_getComputedFieldValue___closed__4));
v___x_1898_ = l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00Lean_Elab_ComputedFields_overrideCasesOn_spec__1___redArg(v___x_1895_, v___x_1897_);
lean_inc_ref(v_constMotive_1886_);
lean_inc_ref(v___x_1898_);
v___f_1899_ = lean_alloc_closure((void*)(l_Lean_Elab_ComputedFields_overrideCasesOn___lam__1___boxed), 10, 3);
lean_closure_set(v___f_1899_, 0, v___x_1893_);
lean_closure_set(v___f_1899_, 1, v___x_1898_);
lean_closure_set(v___f_1899_, 2, v_constMotive_1886_);
v___x_1900_ = lean_array_get_borrowed(v___x_1878_, v_xs_1885_, v___x_1894_);
lean_dec(v___x_1894_);
v___x_1942_ = lean_unsigned_to_nat(2u);
v___x_1943_ = lean_nat_add(v_numIndices_1877_, v___x_1942_);
v___x_1944_ = lean_array_get_size(v_xs_1885_);
v___x_1945_ = lean_nat_dec_le(v___x_1943_, v___x_1896_);
if (v___x_1945_ == 0)
{
v_lower_1902_ = v___x_1943_;
v_upper_1903_ = v___x_1944_;
goto v___jp_1901_;
}
else
{
lean_dec(v___x_1943_);
v_lower_1902_ = v___x_1896_;
v_upper_1903_ = v___x_1944_;
goto v___jp_1901_;
}
v___jp_1901_:
{
lean_object* v___x_1904_; lean_object* v___x_1905_; lean_object* v___x_1906_; lean_object* v___x_1907_; lean_object* v___x_1908_; lean_object* v___x_1909_; lean_object* v___x_1910_; 
lean_inc_ref(v_xs_1885_);
v___x_1904_ = l_Array_toSubarray___redArg(v_xs_1885_, v_lower_1902_, v_upper_1903_);
v___x_1905_ = l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00Lean_Elab_ComputedFields_overrideCasesOn_spec__1___redArg(v___x_1904_, v___x_1897_);
lean_inc(v___x_1879_);
v___x_1906_ = l_Lean_mkConst(v___x_1879_, v_lparams_1880_);
lean_inc_ref(v_params_1881_);
v___x_1907_ = l_Array_append___redArg(v_params_1881_, v___x_1898_);
v___x_1908_ = l_Lean_mkAppN(v___x_1906_, v___x_1907_);
lean_dec_ref(v___x_1907_);
v___x_1909_ = ((lean_object*)(l_Lean_Elab_ComputedFields_overrideCasesOn___lam__2___closed__1));
lean_inc_ref(v___x_1908_);
v___x_1910_ = l_Lean_Meta_withLocalDeclD___at___00Lean_Elab_ComputedFields_overrideCasesOn_spec__3___redArg(v___x_1909_, v___x_1908_, v___f_1899_, v___y_1887_, v___y_1888_, v___y_1889_, v___y_1890_, v___y_1891_);
if (lean_obj_tag(v___x_1910_) == 0)
{
lean_object* v_a_1911_; lean_object* v___x_1912_; 
v_a_1911_ = lean_ctor_get(v___x_1910_, 0);
lean_inc(v_a_1911_);
lean_dec_ref_known(v___x_1910_, 1);
lean_inc(v___x_1900_);
v___x_1912_ = l_Lean_Elab_ComputedFields_mkUnsafeCastTo(v___x_1908_, v___x_1900_, v___y_1888_, v___y_1889_, v___y_1890_, v___y_1891_);
if (lean_obj_tag(v___x_1912_) == 0)
{
lean_object* v_a_1913_; lean_object* v___x_1914_; lean_object* v___x_1915_; 
v_a_1913_ = lean_ctor_get(v___x_1912_, 0);
lean_inc(v_a_1913_);
lean_dec_ref_known(v___x_1912_, 1);
v___x_1914_ = lean_array_mk(v_ctors_1882_);
v___x_1915_ = l_Array_zipWithMAux___at___00Lean_Elab_ComputedFields_overrideCasesOn_spec__4(v_constMotive_1886_, v_compFieldVars_1883_, v___x_1905_, v___x_1914_, v___x_1896_, v___x_1897_, v___y_1887_, v___y_1888_, v___y_1889_, v___y_1890_, v___y_1891_);
lean_dec_ref(v___x_1914_);
lean_dec_ref(v___x_1905_);
if (lean_obj_tag(v___x_1915_) == 0)
{
lean_object* v_a_1916_; lean_object* v___x_1917_; lean_object* v___x_1918_; lean_object* v___x_1919_; lean_object* v___x_1920_; lean_object* v___x_1921_; lean_object* v___x_1922_; lean_object* v___x_1923_; lean_object* v___x_1924_; lean_object* v___x_1925_; lean_object* v___x_1926_; lean_object* v___x_1927_; lean_object* v___x_1928_; lean_object* v___x_1929_; uint8_t v___x_1930_; uint8_t v___x_1931_; uint8_t v___x_1932_; lean_object* v___x_1933_; 
v_a_1916_ = lean_ctor_get(v___x_1915_, 0);
lean_inc(v_a_1916_);
lean_dec_ref_known(v___x_1915_, 1);
lean_inc_ref(v_params_1881_);
v___x_1917_ = l_Array_append___redArg(v_params_1881_, v_xs_1885_);
lean_dec_ref(v_xs_1885_);
v___x_1918_ = l_Lean_mkCasesOnName(v___x_1879_);
v___x_1919_ = lean_box(0);
v___x_1920_ = l_List_mapTR_loop___at___00Lean_Elab_ComputedFields_overrideCasesOn_spec__5(v_levelParams_1884_, v___x_1919_);
v___x_1921_ = l_Lean_mkConst(v___x_1918_, v___x_1920_);
v___x_1922_ = lean_mk_empty_array_with_capacity(v___x_1893_);
lean_inc_ref(v___x_1922_);
v___x_1923_ = lean_array_push(v___x_1922_, v_a_1911_);
v___x_1924_ = l_Array_append___redArg(v_params_1881_, v___x_1923_);
lean_dec_ref(v___x_1923_);
v___x_1925_ = l_Array_append___redArg(v___x_1924_, v___x_1898_);
lean_dec_ref(v___x_1898_);
v___x_1926_ = lean_array_push(v___x_1922_, v_a_1913_);
v___x_1927_ = l_Array_append___redArg(v___x_1925_, v___x_1926_);
lean_dec_ref(v___x_1926_);
v___x_1928_ = l_Array_append___redArg(v___x_1927_, v_a_1916_);
lean_dec(v_a_1916_);
v___x_1929_ = l_Lean_mkAppN(v___x_1921_, v___x_1928_);
lean_dec_ref(v___x_1928_);
v___x_1930_ = 0;
v___x_1931_ = 1;
v___x_1932_ = 1;
v___x_1933_ = l_Lean_Meta_mkLambdaFVars(v___x_1917_, v___x_1929_, v___x_1930_, v___x_1931_, v___x_1930_, v___x_1931_, v___x_1932_, v___y_1888_, v___y_1889_, v___y_1890_, v___y_1891_);
lean_dec_ref(v___x_1917_);
return v___x_1933_;
}
else
{
lean_object* v_a_1934_; lean_object* v___x_1936_; uint8_t v_isShared_1937_; uint8_t v_isSharedCheck_1941_; 
lean_dec(v_a_1913_);
lean_dec(v_a_1911_);
lean_dec_ref(v___x_1898_);
lean_dec_ref(v_xs_1885_);
lean_dec(v_levelParams_1884_);
lean_dec_ref(v_params_1881_);
lean_dec(v___x_1879_);
v_a_1934_ = lean_ctor_get(v___x_1915_, 0);
v_isSharedCheck_1941_ = !lean_is_exclusive(v___x_1915_);
if (v_isSharedCheck_1941_ == 0)
{
v___x_1936_ = v___x_1915_;
v_isShared_1937_ = v_isSharedCheck_1941_;
goto v_resetjp_1935_;
}
else
{
lean_inc(v_a_1934_);
lean_dec(v___x_1915_);
v___x_1936_ = lean_box(0);
v_isShared_1937_ = v_isSharedCheck_1941_;
goto v_resetjp_1935_;
}
v_resetjp_1935_:
{
lean_object* v___x_1939_; 
if (v_isShared_1937_ == 0)
{
v___x_1939_ = v___x_1936_;
goto v_reusejp_1938_;
}
else
{
lean_object* v_reuseFailAlloc_1940_; 
v_reuseFailAlloc_1940_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1940_, 0, v_a_1934_);
v___x_1939_ = v_reuseFailAlloc_1940_;
goto v_reusejp_1938_;
}
v_reusejp_1938_:
{
return v___x_1939_;
}
}
}
}
else
{
lean_dec(v_a_1911_);
lean_dec_ref(v___x_1905_);
lean_dec_ref(v___x_1898_);
lean_dec_ref(v_constMotive_1886_);
lean_dec_ref(v_xs_1885_);
lean_dec(v_levelParams_1884_);
lean_dec_ref(v_compFieldVars_1883_);
lean_dec(v_ctors_1882_);
lean_dec_ref(v_params_1881_);
lean_dec(v___x_1879_);
return v___x_1912_;
}
}
else
{
lean_dec_ref(v___x_1908_);
lean_dec_ref(v___x_1905_);
lean_dec_ref(v___x_1898_);
lean_dec_ref(v_constMotive_1886_);
lean_dec_ref(v_xs_1885_);
lean_dec(v_levelParams_1884_);
lean_dec_ref(v_compFieldVars_1883_);
lean_dec(v_ctors_1882_);
lean_dec_ref(v_params_1881_);
lean_dec(v___x_1879_);
return v___x_1910_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_ComputedFields_overrideCasesOn___lam__2___boxed(lean_object* v_numIndices_1946_, lean_object* v___x_1947_, lean_object* v___x_1948_, lean_object* v_lparams_1949_, lean_object* v_params_1950_, lean_object* v_ctors_1951_, lean_object* v_compFieldVars_1952_, lean_object* v_levelParams_1953_, lean_object* v_xs_1954_, lean_object* v_constMotive_1955_, lean_object* v___y_1956_, lean_object* v___y_1957_, lean_object* v___y_1958_, lean_object* v___y_1959_, lean_object* v___y_1960_, lean_object* v___y_1961_){
_start:
{
lean_object* v_res_1962_; 
v_res_1962_ = l_Lean_Elab_ComputedFields_overrideCasesOn___lam__2(v_numIndices_1946_, v___x_1947_, v___x_1948_, v_lparams_1949_, v_params_1950_, v_ctors_1951_, v_compFieldVars_1952_, v_levelParams_1953_, v_xs_1954_, v_constMotive_1955_, v___y_1956_, v___y_1957_, v___y_1958_, v___y_1959_, v___y_1960_);
lean_dec(v___y_1960_);
lean_dec_ref(v___y_1959_);
lean_dec(v___y_1958_);
lean_dec_ref(v___y_1957_);
lean_dec_ref(v___y_1956_);
lean_dec_ref(v___x_1947_);
lean_dec(v_numIndices_1946_);
return v_res_1962_;
}
}
static lean_object* _init_l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_setEnv___at___00Lean_setImplementedBy___at___00Lean_Elab_ComputedFields_overrideCasesOn_spec__6_spec__8_spec__9_spec__10___redArg___closed__0(void){
_start:
{
lean_object* v___x_1963_; lean_object* v___x_1964_; 
v___x_1963_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Elab_ComputedFields_0__Lean_Elab_ComputedFields_initFn_00___x40_Lean_Elab_ComputedFields_4242877025____hygCtx___hyg_2__spec__0_spec__0___closed__0, &l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Elab_ComputedFields_0__Lean_Elab_ComputedFields_initFn_00___x40_Lean_Elab_ComputedFields_4242877025____hygCtx___hyg_2__spec__0_spec__0___closed__0_once, _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Elab_ComputedFields_0__Lean_Elab_ComputedFields_initFn_00___x40_Lean_Elab_ComputedFields_4242877025____hygCtx___hyg_2__spec__0_spec__0___closed__0);
v___x_1964_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1964_, 0, v___x_1963_);
return v___x_1964_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_setEnv___at___00Lean_setImplementedBy___at___00Lean_Elab_ComputedFields_overrideCasesOn_spec__6_spec__8_spec__9_spec__10___redArg(){
_start:
{
lean_object* v___x_1966_; 
v___x_1966_ = lean_obj_once(&l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_setEnv___at___00Lean_setImplementedBy___at___00Lean_Elab_ComputedFields_overrideCasesOn_spec__6_spec__8_spec__9_spec__10___redArg___closed__0, &l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_setEnv___at___00Lean_setImplementedBy___at___00Lean_Elab_ComputedFields_overrideCasesOn_spec__6_spec__8_spec__9_spec__10___redArg___closed__0_once, _init_l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_setEnv___at___00Lean_setImplementedBy___at___00Lean_Elab_ComputedFields_overrideCasesOn_spec__6_spec__8_spec__9_spec__10___redArg___closed__0);
return v___x_1966_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_setEnv___at___00Lean_setImplementedBy___at___00Lean_Elab_ComputedFields_overrideCasesOn_spec__6_spec__8_spec__9_spec__10___redArg___boxed(lean_object* v___dummy_1967_){
_start:
{
lean_object* v_res_1968_; 
v_res_1968_ = l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_setEnv___at___00Lean_setImplementedBy___at___00Lean_Elab_ComputedFields_overrideCasesOn_spec__6_spec__8_spec__9_spec__10___redArg();
return v_res_1968_;
}
}
static lean_object* _init_l_Lean_PersistentHashMap_empty___at___00Lean_setEnv___at___00Lean_setImplementedBy___at___00Lean_Elab_ComputedFields_overrideCasesOn_spec__6_spec__8_spec__10___redArg___closed__0(void){
_start:
{
lean_object* v___x_1969_; lean_object* v___x_1970_; 
v___x_1969_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Elab_ComputedFields_0__Lean_Elab_ComputedFields_initFn_00___x40_Lean_Elab_ComputedFields_4242877025____hygCtx___hyg_2__spec__0_spec__0___closed__0, &l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Elab_ComputedFields_0__Lean_Elab_ComputedFields_initFn_00___x40_Lean_Elab_ComputedFields_4242877025____hygCtx___hyg_2__spec__0_spec__0___closed__0_once, _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Elab_ComputedFields_0__Lean_Elab_ComputedFields_initFn_00___x40_Lean_Elab_ComputedFields_4242877025____hygCtx___hyg_2__spec__0_spec__0___closed__0);
v___x_1970_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1970_, 0, v___x_1969_);
return v___x_1970_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_setEnv___at___00Lean_setImplementedBy___at___00Lean_Elab_ComputedFields_overrideCasesOn_spec__6_spec__8_spec__10___redArg(){
_start:
{
lean_object* v___x_1972_; 
v___x_1972_ = lean_obj_once(&l_Lean_PersistentHashMap_empty___at___00Lean_setEnv___at___00Lean_setImplementedBy___at___00Lean_Elab_ComputedFields_overrideCasesOn_spec__6_spec__8_spec__10___redArg___closed__0, &l_Lean_PersistentHashMap_empty___at___00Lean_setEnv___at___00Lean_setImplementedBy___at___00Lean_Elab_ComputedFields_overrideCasesOn_spec__6_spec__8_spec__10___redArg___closed__0_once, _init_l_Lean_PersistentHashMap_empty___at___00Lean_setEnv___at___00Lean_setImplementedBy___at___00Lean_Elab_ComputedFields_overrideCasesOn_spec__6_spec__8_spec__10___redArg___closed__0);
return v___x_1972_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_setEnv___at___00Lean_setImplementedBy___at___00Lean_Elab_ComputedFields_overrideCasesOn_spec__6_spec__8_spec__10___redArg___boxed(lean_object* v___dummy_1973_){
_start:
{
lean_object* v_res_1974_; 
v_res_1974_ = l_Lean_PersistentHashMap_empty___at___00Lean_setEnv___at___00Lean_setImplementedBy___at___00Lean_Elab_ComputedFields_overrideCasesOn_spec__6_spec__8_spec__10___redArg();
return v_res_1974_;
}
}
static lean_object* _init_l_Lean_setEnv___at___00Lean_setImplementedBy___at___00Lean_Elab_ComputedFields_overrideCasesOn_spec__6_spec__8___redArg___closed__0(void){
_start:
{
lean_object* v___x_1975_; lean_object* v___x_1976_; 
v___x_1975_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Elab_ComputedFields_0__Lean_Elab_ComputedFields_initFn_00___x40_Lean_Elab_ComputedFields_4242877025____hygCtx___hyg_2__spec__0_spec__0___closed__0, &l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Elab_ComputedFields_0__Lean_Elab_ComputedFields_initFn_00___x40_Lean_Elab_ComputedFields_4242877025____hygCtx___hyg_2__spec__0_spec__0___closed__0_once, _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Elab_ComputedFields_0__Lean_Elab_ComputedFields_initFn_00___x40_Lean_Elab_ComputedFields_4242877025____hygCtx___hyg_2__spec__0_spec__0___closed__0);
v___x_1976_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1976_, 0, v___x_1975_);
return v___x_1976_;
}
}
static lean_object* _init_l_Lean_setEnv___at___00Lean_setImplementedBy___at___00Lean_Elab_ComputedFields_overrideCasesOn_spec__6_spec__8___redArg___closed__1(void){
_start:
{
lean_object* v___x_1977_; lean_object* v___x_1978_; 
v___x_1977_ = lean_obj_once(&l_Lean_setEnv___at___00Lean_setImplementedBy___at___00Lean_Elab_ComputedFields_overrideCasesOn_spec__6_spec__8___redArg___closed__0, &l_Lean_setEnv___at___00Lean_setImplementedBy___at___00Lean_Elab_ComputedFields_overrideCasesOn_spec__6_spec__8___redArg___closed__0_once, _init_l_Lean_setEnv___at___00Lean_setImplementedBy___at___00Lean_Elab_ComputedFields_overrideCasesOn_spec__6_spec__8___redArg___closed__0);
v___x_1978_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1978_, 0, v___x_1977_);
lean_ctor_set(v___x_1978_, 1, v___x_1977_);
return v___x_1978_;
}
}
static lean_object* _init_l_Lean_setEnv___at___00Lean_setImplementedBy___at___00Lean_Elab_ComputedFields_overrideCasesOn_spec__6_spec__8___redArg___closed__2(void){
_start:
{
lean_object* v___x_1979_; 
v___x_1979_ = l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_setEnv___at___00Lean_setImplementedBy___at___00Lean_Elab_ComputedFields_overrideCasesOn_spec__6_spec__8_spec__9_spec__10___redArg();
return v___x_1979_;
}
}
static lean_object* _init_l_Lean_setEnv___at___00Lean_setImplementedBy___at___00Lean_Elab_ComputedFields_overrideCasesOn_spec__6_spec__8___redArg___closed__3(void){
_start:
{
lean_object* v___x_1980_; lean_object* v___x_1981_; 
v___x_1980_ = lean_obj_once(&l_Lean_setEnv___at___00Lean_setImplementedBy___at___00Lean_Elab_ComputedFields_overrideCasesOn_spec__6_spec__8___redArg___closed__0, &l_Lean_setEnv___at___00Lean_setImplementedBy___at___00Lean_Elab_ComputedFields_overrideCasesOn_spec__6_spec__8___redArg___closed__0_once, _init_l_Lean_setEnv___at___00Lean_setImplementedBy___at___00Lean_Elab_ComputedFields_overrideCasesOn_spec__6_spec__8___redArg___closed__0);
v___x_1981_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1981_, 0, v___x_1980_);
lean_ctor_set(v___x_1981_, 1, v___x_1980_);
return v___x_1981_;
}
}
static lean_object* _init_l_Lean_setEnv___at___00Lean_setImplementedBy___at___00Lean_Elab_ComputedFields_overrideCasesOn_spec__6_spec__8___redArg___closed__4(void){
_start:
{
lean_object* v___x_1982_; lean_object* v___x_1983_; lean_object* v___x_1984_; 
v___x_1982_ = lean_unsigned_to_nat(0u);
v___x_1983_ = lean_obj_once(&l_Lean_setEnv___at___00Lean_setImplementedBy___at___00Lean_Elab_ComputedFields_overrideCasesOn_spec__6_spec__8___redArg___closed__0, &l_Lean_setEnv___at___00Lean_setImplementedBy___at___00Lean_Elab_ComputedFields_overrideCasesOn_spec__6_spec__8___redArg___closed__0_once, _init_l_Lean_setEnv___at___00Lean_setImplementedBy___at___00Lean_Elab_ComputedFields_overrideCasesOn_spec__6_spec__8___redArg___closed__0);
v___x_1984_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_1984_, 0, v___x_1983_);
lean_ctor_set(v___x_1984_, 1, v___x_1983_);
lean_ctor_set(v___x_1984_, 2, v___x_1982_);
return v___x_1984_;
}
}
static lean_object* _init_l_Lean_setEnv___at___00Lean_setImplementedBy___at___00Lean_Elab_ComputedFields_overrideCasesOn_spec__6_spec__8___redArg___closed__5(void){
_start:
{
lean_object* v___x_1985_; 
v___x_1985_ = l_Lean_PersistentHashMap_empty___at___00Lean_setEnv___at___00Lean_setImplementedBy___at___00Lean_Elab_ComputedFields_overrideCasesOn_spec__6_spec__8_spec__10___redArg();
return v___x_1985_;
}
}
static lean_object* _init_l_Lean_setEnv___at___00Lean_setImplementedBy___at___00Lean_Elab_ComputedFields_overrideCasesOn_spec__6_spec__8___redArg___closed__6(void){
_start:
{
lean_object* v___x_1986_; lean_object* v___x_1987_; 
v___x_1986_ = lean_obj_once(&l_Lean_setEnv___at___00Lean_setImplementedBy___at___00Lean_Elab_ComputedFields_overrideCasesOn_spec__6_spec__8___redArg___closed__5, &l_Lean_setEnv___at___00Lean_setImplementedBy___at___00Lean_Elab_ComputedFields_overrideCasesOn_spec__6_spec__8___redArg___closed__5_once, _init_l_Lean_setEnv___at___00Lean_setImplementedBy___at___00Lean_Elab_ComputedFields_overrideCasesOn_spec__6_spec__8___redArg___closed__5);
v___x_1987_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1987_, 0, v___x_1986_);
lean_ctor_set(v___x_1987_, 1, v___x_1986_);
return v___x_1987_;
}
}
static lean_object* _init_l_Lean_setEnv___at___00Lean_setImplementedBy___at___00Lean_Elab_ComputedFields_overrideCasesOn_spec__6_spec__8___redArg___closed__7(void){
_start:
{
lean_object* v___x_1988_; lean_object* v___x_1989_; lean_object* v___x_1990_; lean_object* v___x_1991_; lean_object* v___x_1992_; lean_object* v___x_1993_; lean_object* v___x_1994_; 
v___x_1988_ = lean_obj_once(&l_Lean_setEnv___at___00Lean_setImplementedBy___at___00Lean_Elab_ComputedFields_overrideCasesOn_spec__6_spec__8___redArg___closed__5, &l_Lean_setEnv___at___00Lean_setImplementedBy___at___00Lean_Elab_ComputedFields_overrideCasesOn_spec__6_spec__8___redArg___closed__5_once, _init_l_Lean_setEnv___at___00Lean_setImplementedBy___at___00Lean_Elab_ComputedFields_overrideCasesOn_spec__6_spec__8___redArg___closed__5);
v___x_1989_ = lean_obj_once(&l_Lean_setEnv___at___00Lean_setImplementedBy___at___00Lean_Elab_ComputedFields_overrideCasesOn_spec__6_spec__8___redArg___closed__6, &l_Lean_setEnv___at___00Lean_setImplementedBy___at___00Lean_Elab_ComputedFields_overrideCasesOn_spec__6_spec__8___redArg___closed__6_once, _init_l_Lean_setEnv___at___00Lean_setImplementedBy___at___00Lean_Elab_ComputedFields_overrideCasesOn_spec__6_spec__8___redArg___closed__6);
v___x_1990_ = lean_obj_once(&l_Lean_setEnv___at___00Lean_setImplementedBy___at___00Lean_Elab_ComputedFields_overrideCasesOn_spec__6_spec__8___redArg___closed__4, &l_Lean_setEnv___at___00Lean_setImplementedBy___at___00Lean_Elab_ComputedFields_overrideCasesOn_spec__6_spec__8___redArg___closed__4_once, _init_l_Lean_setEnv___at___00Lean_setImplementedBy___at___00Lean_Elab_ComputedFields_overrideCasesOn_spec__6_spec__8___redArg___closed__4);
v___x_1991_ = lean_obj_once(&l_Lean_setEnv___at___00Lean_setImplementedBy___at___00Lean_Elab_ComputedFields_overrideCasesOn_spec__6_spec__8___redArg___closed__3, &l_Lean_setEnv___at___00Lean_setImplementedBy___at___00Lean_Elab_ComputedFields_overrideCasesOn_spec__6_spec__8___redArg___closed__3_once, _init_l_Lean_setEnv___at___00Lean_setImplementedBy___at___00Lean_Elab_ComputedFields_overrideCasesOn_spec__6_spec__8___redArg___closed__3);
v___x_1992_ = lean_obj_once(&l_Lean_setEnv___at___00Lean_setImplementedBy___at___00Lean_Elab_ComputedFields_overrideCasesOn_spec__6_spec__8___redArg___closed__0, &l_Lean_setEnv___at___00Lean_setImplementedBy___at___00Lean_Elab_ComputedFields_overrideCasesOn_spec__6_spec__8___redArg___closed__0_once, _init_l_Lean_setEnv___at___00Lean_setImplementedBy___at___00Lean_Elab_ComputedFields_overrideCasesOn_spec__6_spec__8___redArg___closed__0);
v___x_1993_ = lean_obj_once(&l_Lean_setEnv___at___00Lean_setImplementedBy___at___00Lean_Elab_ComputedFields_overrideCasesOn_spec__6_spec__8___redArg___closed__2, &l_Lean_setEnv___at___00Lean_setImplementedBy___at___00Lean_Elab_ComputedFields_overrideCasesOn_spec__6_spec__8___redArg___closed__2_once, _init_l_Lean_setEnv___at___00Lean_setImplementedBy___at___00Lean_Elab_ComputedFields_overrideCasesOn_spec__6_spec__8___redArg___closed__2);
v___x_1994_ = lean_alloc_ctor(0, 9, 0);
lean_ctor_set(v___x_1994_, 0, v___x_1993_);
lean_ctor_set(v___x_1994_, 1, v___x_1992_);
lean_ctor_set(v___x_1994_, 2, v___x_1991_);
lean_ctor_set(v___x_1994_, 3, v___x_1992_);
lean_ctor_set(v___x_1994_, 4, v___x_1992_);
lean_ctor_set(v___x_1994_, 5, v___x_1992_);
lean_ctor_set(v___x_1994_, 6, v___x_1990_);
lean_ctor_set(v___x_1994_, 7, v___x_1989_);
lean_ctor_set(v___x_1994_, 8, v___x_1988_);
return v___x_1994_;
}
}
LEAN_EXPORT lean_object* l_Lean_setEnv___at___00Lean_setImplementedBy___at___00Lean_Elab_ComputedFields_overrideCasesOn_spec__6_spec__8___redArg(lean_object* v_env_1995_, lean_object* v___y_1996_, lean_object* v___y_1997_){
_start:
{
lean_object* v___x_1999_; lean_object* v_nextMacroScope_2000_; lean_object* v_ngen_2001_; lean_object* v_auxDeclNGen_2002_; lean_object* v_traceState_2003_; lean_object* v_recordedDeps_2004_; lean_object* v_messages_2005_; lean_object* v_infoState_2006_; lean_object* v_snapshotTasks_2007_; lean_object* v___x_2009_; uint8_t v_isShared_2010_; uint8_t v_isSharedCheck_2033_; 
v___x_1999_ = lean_st_ref_take(v___y_1997_);
v_nextMacroScope_2000_ = lean_ctor_get(v___x_1999_, 1);
v_ngen_2001_ = lean_ctor_get(v___x_1999_, 2);
v_auxDeclNGen_2002_ = lean_ctor_get(v___x_1999_, 3);
v_traceState_2003_ = lean_ctor_get(v___x_1999_, 4);
v_recordedDeps_2004_ = lean_ctor_get(v___x_1999_, 6);
v_messages_2005_ = lean_ctor_get(v___x_1999_, 7);
v_infoState_2006_ = lean_ctor_get(v___x_1999_, 8);
v_snapshotTasks_2007_ = lean_ctor_get(v___x_1999_, 9);
v_isSharedCheck_2033_ = !lean_is_exclusive(v___x_1999_);
if (v_isSharedCheck_2033_ == 0)
{
lean_object* v_unused_2034_; lean_object* v_unused_2035_; 
v_unused_2034_ = lean_ctor_get(v___x_1999_, 5);
lean_dec(v_unused_2034_);
v_unused_2035_ = lean_ctor_get(v___x_1999_, 0);
lean_dec(v_unused_2035_);
v___x_2009_ = v___x_1999_;
v_isShared_2010_ = v_isSharedCheck_2033_;
goto v_resetjp_2008_;
}
else
{
lean_inc(v_snapshotTasks_2007_);
lean_inc(v_infoState_2006_);
lean_inc(v_messages_2005_);
lean_inc(v_recordedDeps_2004_);
lean_inc(v_traceState_2003_);
lean_inc(v_auxDeclNGen_2002_);
lean_inc(v_ngen_2001_);
lean_inc(v_nextMacroScope_2000_);
lean_dec(v___x_1999_);
v___x_2009_ = lean_box(0);
v_isShared_2010_ = v_isSharedCheck_2033_;
goto v_resetjp_2008_;
}
v_resetjp_2008_:
{
lean_object* v___x_2011_; lean_object* v___x_2013_; 
v___x_2011_ = lean_obj_once(&l_Lean_setEnv___at___00Lean_setImplementedBy___at___00Lean_Elab_ComputedFields_overrideCasesOn_spec__6_spec__8___redArg___closed__1, &l_Lean_setEnv___at___00Lean_setImplementedBy___at___00Lean_Elab_ComputedFields_overrideCasesOn_spec__6_spec__8___redArg___closed__1_once, _init_l_Lean_setEnv___at___00Lean_setImplementedBy___at___00Lean_Elab_ComputedFields_overrideCasesOn_spec__6_spec__8___redArg___closed__1);
if (v_isShared_2010_ == 0)
{
lean_ctor_set(v___x_2009_, 5, v___x_2011_);
lean_ctor_set(v___x_2009_, 0, v_env_1995_);
v___x_2013_ = v___x_2009_;
goto v_reusejp_2012_;
}
else
{
lean_object* v_reuseFailAlloc_2032_; 
v_reuseFailAlloc_2032_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_2032_, 0, v_env_1995_);
lean_ctor_set(v_reuseFailAlloc_2032_, 1, v_nextMacroScope_2000_);
lean_ctor_set(v_reuseFailAlloc_2032_, 2, v_ngen_2001_);
lean_ctor_set(v_reuseFailAlloc_2032_, 3, v_auxDeclNGen_2002_);
lean_ctor_set(v_reuseFailAlloc_2032_, 4, v_traceState_2003_);
lean_ctor_set(v_reuseFailAlloc_2032_, 5, v___x_2011_);
lean_ctor_set(v_reuseFailAlloc_2032_, 6, v_recordedDeps_2004_);
lean_ctor_set(v_reuseFailAlloc_2032_, 7, v_messages_2005_);
lean_ctor_set(v_reuseFailAlloc_2032_, 8, v_infoState_2006_);
lean_ctor_set(v_reuseFailAlloc_2032_, 9, v_snapshotTasks_2007_);
v___x_2013_ = v_reuseFailAlloc_2032_;
goto v_reusejp_2012_;
}
v_reusejp_2012_:
{
lean_object* v___x_2014_; lean_object* v___x_2015_; lean_object* v_mctx_2016_; lean_object* v_zetaDeltaFVarIds_2017_; lean_object* v_postponed_2018_; lean_object* v_diag_2019_; lean_object* v___x_2021_; uint8_t v_isShared_2022_; uint8_t v_isSharedCheck_2030_; 
v___x_2014_ = lean_st_ref_put(v___y_1997_, v___x_2013_);
v___x_2015_ = lean_st_ref_take(v___y_1996_);
v_mctx_2016_ = lean_ctor_get(v___x_2015_, 0);
v_zetaDeltaFVarIds_2017_ = lean_ctor_get(v___x_2015_, 2);
v_postponed_2018_ = lean_ctor_get(v___x_2015_, 3);
v_diag_2019_ = lean_ctor_get(v___x_2015_, 4);
v_isSharedCheck_2030_ = !lean_is_exclusive(v___x_2015_);
if (v_isSharedCheck_2030_ == 0)
{
lean_object* v_unused_2031_; 
v_unused_2031_ = lean_ctor_get(v___x_2015_, 1);
lean_dec(v_unused_2031_);
v___x_2021_ = v___x_2015_;
v_isShared_2022_ = v_isSharedCheck_2030_;
goto v_resetjp_2020_;
}
else
{
lean_inc(v_diag_2019_);
lean_inc(v_postponed_2018_);
lean_inc(v_zetaDeltaFVarIds_2017_);
lean_inc(v_mctx_2016_);
lean_dec(v___x_2015_);
v___x_2021_ = lean_box(0);
v_isShared_2022_ = v_isSharedCheck_2030_;
goto v_resetjp_2020_;
}
v_resetjp_2020_:
{
lean_object* v___x_2023_; lean_object* v___x_2024_; lean_object* v___x_2026_; 
v___x_2023_ = lean_box(0);
v___x_2024_ = lean_obj_once(&l_Lean_setEnv___at___00Lean_setImplementedBy___at___00Lean_Elab_ComputedFields_overrideCasesOn_spec__6_spec__8___redArg___closed__7, &l_Lean_setEnv___at___00Lean_setImplementedBy___at___00Lean_Elab_ComputedFields_overrideCasesOn_spec__6_spec__8___redArg___closed__7_once, _init_l_Lean_setEnv___at___00Lean_setImplementedBy___at___00Lean_Elab_ComputedFields_overrideCasesOn_spec__6_spec__8___redArg___closed__7);
if (v_isShared_2022_ == 0)
{
lean_ctor_set(v___x_2021_, 1, v___x_2024_);
v___x_2026_ = v___x_2021_;
goto v_reusejp_2025_;
}
else
{
lean_object* v_reuseFailAlloc_2029_; 
v_reuseFailAlloc_2029_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2029_, 0, v_mctx_2016_);
lean_ctor_set(v_reuseFailAlloc_2029_, 1, v___x_2024_);
lean_ctor_set(v_reuseFailAlloc_2029_, 2, v_zetaDeltaFVarIds_2017_);
lean_ctor_set(v_reuseFailAlloc_2029_, 3, v_postponed_2018_);
lean_ctor_set(v_reuseFailAlloc_2029_, 4, v_diag_2019_);
v___x_2026_ = v_reuseFailAlloc_2029_;
goto v_reusejp_2025_;
}
v_reusejp_2025_:
{
lean_object* v___x_2027_; lean_object* v___x_2028_; 
v___x_2027_ = lean_st_ref_put(v___y_1996_, v___x_2026_);
v___x_2028_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2028_, 0, v___x_2023_);
return v___x_2028_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_setEnv___at___00Lean_setImplementedBy___at___00Lean_Elab_ComputedFields_overrideCasesOn_spec__6_spec__8___redArg___boxed(lean_object* v_env_2036_, lean_object* v___y_2037_, lean_object* v___y_2038_, lean_object* v___y_2039_){
_start:
{
lean_object* v_res_2040_; 
v_res_2040_ = l_Lean_setEnv___at___00Lean_setImplementedBy___at___00Lean_Elab_ComputedFields_overrideCasesOn_spec__6_spec__8___redArg(v_env_2036_, v___y_2037_, v___y_2038_);
lean_dec(v___y_2038_);
lean_dec(v___y_2037_);
return v_res_2040_;
}
}
LEAN_EXPORT lean_object* l_Lean_setImplementedBy___at___00Lean_Elab_ComputedFields_overrideCasesOn_spec__6(lean_object* v_declName_2041_, lean_object* v_impName_2042_, lean_object* v___y_2043_, lean_object* v___y_2044_, lean_object* v___y_2045_, lean_object* v___y_2046_, lean_object* v___y_2047_){
_start:
{
lean_object* v___x_2049_; lean_object* v_env_2050_; lean_object* v___x_2051_; 
v___x_2049_ = lean_st_ref_get(v___y_2047_);
v_env_2050_ = lean_ctor_get(v___x_2049_, 0);
lean_inc_ref(v_env_2050_);
lean_dec(v___x_2049_);
v___x_2051_ = l_Lean_Compiler_setImplementedBy(v_env_2050_, v_declName_2041_, v_impName_2042_);
if (lean_obj_tag(v___x_2051_) == 0)
{
lean_object* v_a_2052_; lean_object* v___x_2054_; uint8_t v_isShared_2055_; uint8_t v_isSharedCheck_2061_; 
v_a_2052_ = lean_ctor_get(v___x_2051_, 0);
v_isSharedCheck_2061_ = !lean_is_exclusive(v___x_2051_);
if (v_isSharedCheck_2061_ == 0)
{
v___x_2054_ = v___x_2051_;
v_isShared_2055_ = v_isSharedCheck_2061_;
goto v_resetjp_2053_;
}
else
{
lean_inc(v_a_2052_);
lean_dec(v___x_2051_);
v___x_2054_ = lean_box(0);
v_isShared_2055_ = v_isSharedCheck_2061_;
goto v_resetjp_2053_;
}
v_resetjp_2053_:
{
lean_object* v___x_2057_; 
if (v_isShared_2055_ == 0)
{
lean_ctor_set_tag(v___x_2054_, 3);
v___x_2057_ = v___x_2054_;
goto v_reusejp_2056_;
}
else
{
lean_object* v_reuseFailAlloc_2060_; 
v_reuseFailAlloc_2060_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2060_, 0, v_a_2052_);
v___x_2057_ = v_reuseFailAlloc_2060_;
goto v_reusejp_2056_;
}
v_reusejp_2056_:
{
lean_object* v___x_2058_; lean_object* v___x_2059_; 
v___x_2058_ = l_Lean_MessageData_ofFormat(v___x_2057_);
v___x_2059_ = l_Lean_throwError___at___00Lean_Elab_ComputedFields_validateComputedFields_spec__1___redArg(v___x_2058_, v___y_2044_, v___y_2045_, v___y_2046_, v___y_2047_);
return v___x_2059_;
}
}
}
else
{
lean_object* v_a_2062_; lean_object* v___x_2063_; 
v_a_2062_ = lean_ctor_get(v___x_2051_, 0);
lean_inc(v_a_2062_);
lean_dec_ref_known(v___x_2051_, 1);
v___x_2063_ = l_Lean_setEnv___at___00Lean_setImplementedBy___at___00Lean_Elab_ComputedFields_overrideCasesOn_spec__6_spec__8___redArg(v_a_2062_, v___y_2045_, v___y_2047_);
return v___x_2063_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_setImplementedBy___at___00Lean_Elab_ComputedFields_overrideCasesOn_spec__6___boxed(lean_object* v_declName_2064_, lean_object* v_impName_2065_, lean_object* v___y_2066_, lean_object* v___y_2067_, lean_object* v___y_2068_, lean_object* v___y_2069_, lean_object* v___y_2070_, lean_object* v___y_2071_){
_start:
{
lean_object* v_res_2072_; 
v_res_2072_ = l_Lean_setImplementedBy___at___00Lean_Elab_ComputedFields_overrideCasesOn_spec__6(v_declName_2064_, v_impName_2065_, v___y_2066_, v___y_2067_, v___y_2068_, v___y_2069_, v___y_2070_);
lean_dec(v___y_2070_);
lean_dec_ref(v___y_2069_);
lean_dec(v___y_2068_);
lean_dec_ref(v___y_2067_);
lean_dec_ref(v___y_2066_);
return v_res_2072_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00Lean_getConstInfoDefn___at___00Lean_Elab_ComputedFields_overrideCasesOn_spec__0_spec__0(lean_object* v_msg_2073_, lean_object* v___y_2074_, lean_object* v___y_2075_, lean_object* v___y_2076_, lean_object* v___y_2077_, lean_object* v___y_2078_){
_start:
{
lean_object* v___x_2080_; lean_object* v___x_2081_; lean_object* v_toApplicative_2082_; lean_object* v___x_2084_; uint8_t v_isShared_2085_; uint8_t v_isSharedCheck_2144_; 
v___x_2080_ = lean_obj_once(&l_panic___at___00Lean_getConstInfoCtor___at___00Lean_Elab_ComputedFields_isScalarField_spec__0_spec__0___closed__0, &l_panic___at___00Lean_getConstInfoCtor___at___00Lean_Elab_ComputedFields_isScalarField_spec__0_spec__0___closed__0_once, _init_l_panic___at___00Lean_getConstInfoCtor___at___00Lean_Elab_ComputedFields_isScalarField_spec__0_spec__0___closed__0);
v___x_2081_ = l_StateRefT_x27_instMonad___redArg(v___x_2080_);
v_toApplicative_2082_ = lean_ctor_get(v___x_2081_, 0);
v_isSharedCheck_2144_ = !lean_is_exclusive(v___x_2081_);
if (v_isSharedCheck_2144_ == 0)
{
lean_object* v_unused_2145_; 
v_unused_2145_ = lean_ctor_get(v___x_2081_, 1);
lean_dec(v_unused_2145_);
v___x_2084_ = v___x_2081_;
v_isShared_2085_ = v_isSharedCheck_2144_;
goto v_resetjp_2083_;
}
else
{
lean_inc(v_toApplicative_2082_);
lean_dec(v___x_2081_);
v___x_2084_ = lean_box(0);
v_isShared_2085_ = v_isSharedCheck_2144_;
goto v_resetjp_2083_;
}
v_resetjp_2083_:
{
lean_object* v_toFunctor_2086_; lean_object* v_toSeq_2087_; lean_object* v_toSeqLeft_2088_; lean_object* v_toSeqRight_2089_; lean_object* v___x_2091_; uint8_t v_isShared_2092_; uint8_t v_isSharedCheck_2142_; 
v_toFunctor_2086_ = lean_ctor_get(v_toApplicative_2082_, 0);
v_toSeq_2087_ = lean_ctor_get(v_toApplicative_2082_, 2);
v_toSeqLeft_2088_ = lean_ctor_get(v_toApplicative_2082_, 3);
v_toSeqRight_2089_ = lean_ctor_get(v_toApplicative_2082_, 4);
v_isSharedCheck_2142_ = !lean_is_exclusive(v_toApplicative_2082_);
if (v_isSharedCheck_2142_ == 0)
{
lean_object* v_unused_2143_; 
v_unused_2143_ = lean_ctor_get(v_toApplicative_2082_, 1);
lean_dec(v_unused_2143_);
v___x_2091_ = v_toApplicative_2082_;
v_isShared_2092_ = v_isSharedCheck_2142_;
goto v_resetjp_2090_;
}
else
{
lean_inc(v_toSeqRight_2089_);
lean_inc(v_toSeqLeft_2088_);
lean_inc(v_toSeq_2087_);
lean_inc(v_toFunctor_2086_);
lean_dec(v_toApplicative_2082_);
v___x_2091_ = lean_box(0);
v_isShared_2092_ = v_isSharedCheck_2142_;
goto v_resetjp_2090_;
}
v_resetjp_2090_:
{
lean_object* v___f_2093_; lean_object* v___f_2094_; lean_object* v___f_2095_; lean_object* v___f_2096_; lean_object* v___x_2097_; lean_object* v___f_2098_; lean_object* v___f_2099_; lean_object* v___f_2100_; lean_object* v___x_2102_; 
v___f_2093_ = ((lean_object*)(l_panic___at___00Lean_getConstInfoCtor___at___00Lean_Elab_ComputedFields_isScalarField_spec__0_spec__0___closed__1));
v___f_2094_ = ((lean_object*)(l_panic___at___00Lean_getConstInfoCtor___at___00Lean_Elab_ComputedFields_isScalarField_spec__0_spec__0___closed__2));
lean_inc_ref(v_toFunctor_2086_);
v___f_2095_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__0), 6, 1);
lean_closure_set(v___f_2095_, 0, v_toFunctor_2086_);
v___f_2096_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_2096_, 0, v_toFunctor_2086_);
v___x_2097_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2097_, 0, v___f_2095_);
lean_ctor_set(v___x_2097_, 1, v___f_2096_);
v___f_2098_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_2098_, 0, v_toSeqRight_2089_);
v___f_2099_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__3), 6, 1);
lean_closure_set(v___f_2099_, 0, v_toSeqLeft_2088_);
v___f_2100_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__4), 6, 1);
lean_closure_set(v___f_2100_, 0, v_toSeq_2087_);
if (v_isShared_2092_ == 0)
{
lean_ctor_set(v___x_2091_, 4, v___f_2098_);
lean_ctor_set(v___x_2091_, 3, v___f_2099_);
lean_ctor_set(v___x_2091_, 2, v___f_2100_);
lean_ctor_set(v___x_2091_, 1, v___f_2093_);
lean_ctor_set(v___x_2091_, 0, v___x_2097_);
v___x_2102_ = v___x_2091_;
goto v_reusejp_2101_;
}
else
{
lean_object* v_reuseFailAlloc_2141_; 
v_reuseFailAlloc_2141_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2141_, 0, v___x_2097_);
lean_ctor_set(v_reuseFailAlloc_2141_, 1, v___f_2093_);
lean_ctor_set(v_reuseFailAlloc_2141_, 2, v___f_2100_);
lean_ctor_set(v_reuseFailAlloc_2141_, 3, v___f_2099_);
lean_ctor_set(v_reuseFailAlloc_2141_, 4, v___f_2098_);
v___x_2102_ = v_reuseFailAlloc_2141_;
goto v_reusejp_2101_;
}
v_reusejp_2101_:
{
lean_object* v___x_2104_; 
if (v_isShared_2085_ == 0)
{
lean_ctor_set(v___x_2084_, 1, v___f_2094_);
lean_ctor_set(v___x_2084_, 0, v___x_2102_);
v___x_2104_ = v___x_2084_;
goto v_reusejp_2103_;
}
else
{
lean_object* v_reuseFailAlloc_2140_; 
v_reuseFailAlloc_2140_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2140_, 0, v___x_2102_);
lean_ctor_set(v_reuseFailAlloc_2140_, 1, v___f_2094_);
v___x_2104_ = v_reuseFailAlloc_2140_;
goto v_reusejp_2103_;
}
v_reusejp_2103_:
{
lean_object* v___x_2105_; lean_object* v_toApplicative_2106_; lean_object* v___x_2108_; uint8_t v_isShared_2109_; uint8_t v_isSharedCheck_2138_; 
v___x_2105_ = l_StateRefT_x27_instMonad___redArg(v___x_2104_);
v_toApplicative_2106_ = lean_ctor_get(v___x_2105_, 0);
v_isSharedCheck_2138_ = !lean_is_exclusive(v___x_2105_);
if (v_isSharedCheck_2138_ == 0)
{
lean_object* v_unused_2139_; 
v_unused_2139_ = lean_ctor_get(v___x_2105_, 1);
lean_dec(v_unused_2139_);
v___x_2108_ = v___x_2105_;
v_isShared_2109_ = v_isSharedCheck_2138_;
goto v_resetjp_2107_;
}
else
{
lean_inc(v_toApplicative_2106_);
lean_dec(v___x_2105_);
v___x_2108_ = lean_box(0);
v_isShared_2109_ = v_isSharedCheck_2138_;
goto v_resetjp_2107_;
}
v_resetjp_2107_:
{
lean_object* v_toFunctor_2110_; lean_object* v_toSeq_2111_; lean_object* v_toSeqLeft_2112_; lean_object* v_toSeqRight_2113_; lean_object* v___x_2115_; uint8_t v_isShared_2116_; uint8_t v_isSharedCheck_2136_; 
v_toFunctor_2110_ = lean_ctor_get(v_toApplicative_2106_, 0);
v_toSeq_2111_ = lean_ctor_get(v_toApplicative_2106_, 2);
v_toSeqLeft_2112_ = lean_ctor_get(v_toApplicative_2106_, 3);
v_toSeqRight_2113_ = lean_ctor_get(v_toApplicative_2106_, 4);
v_isSharedCheck_2136_ = !lean_is_exclusive(v_toApplicative_2106_);
if (v_isSharedCheck_2136_ == 0)
{
lean_object* v_unused_2137_; 
v_unused_2137_ = lean_ctor_get(v_toApplicative_2106_, 1);
lean_dec(v_unused_2137_);
v___x_2115_ = v_toApplicative_2106_;
v_isShared_2116_ = v_isSharedCheck_2136_;
goto v_resetjp_2114_;
}
else
{
lean_inc(v_toSeqRight_2113_);
lean_inc(v_toSeqLeft_2112_);
lean_inc(v_toSeq_2111_);
lean_inc(v_toFunctor_2110_);
lean_dec(v_toApplicative_2106_);
v___x_2115_ = lean_box(0);
v_isShared_2116_ = v_isSharedCheck_2136_;
goto v_resetjp_2114_;
}
v_resetjp_2114_:
{
lean_object* v___f_2117_; lean_object* v___f_2118_; lean_object* v___f_2119_; lean_object* v___f_2120_; lean_object* v___x_2121_; lean_object* v___f_2122_; lean_object* v___f_2123_; lean_object* v___f_2124_; lean_object* v___x_2126_; 
v___f_2117_ = ((lean_object*)(l_panic___at___00Lean_getConstInfoCtor___at___00Lean_Elab_ComputedFields_getComputedFieldValue_spec__2_spec__4___closed__0));
v___f_2118_ = ((lean_object*)(l_panic___at___00Lean_getConstInfoCtor___at___00Lean_Elab_ComputedFields_getComputedFieldValue_spec__2_spec__4___closed__1));
lean_inc_ref(v_toFunctor_2110_);
v___f_2119_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__0), 6, 1);
lean_closure_set(v___f_2119_, 0, v_toFunctor_2110_);
v___f_2120_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_2120_, 0, v_toFunctor_2110_);
v___x_2121_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2121_, 0, v___f_2119_);
lean_ctor_set(v___x_2121_, 1, v___f_2120_);
v___f_2122_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_2122_, 0, v_toSeqRight_2113_);
v___f_2123_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__3), 6, 1);
lean_closure_set(v___f_2123_, 0, v_toSeqLeft_2112_);
v___f_2124_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__4), 6, 1);
lean_closure_set(v___f_2124_, 0, v_toSeq_2111_);
if (v_isShared_2116_ == 0)
{
lean_ctor_set(v___x_2115_, 4, v___f_2122_);
lean_ctor_set(v___x_2115_, 3, v___f_2123_);
lean_ctor_set(v___x_2115_, 2, v___f_2124_);
lean_ctor_set(v___x_2115_, 1, v___f_2117_);
lean_ctor_set(v___x_2115_, 0, v___x_2121_);
v___x_2126_ = v___x_2115_;
goto v_reusejp_2125_;
}
else
{
lean_object* v_reuseFailAlloc_2135_; 
v_reuseFailAlloc_2135_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2135_, 0, v___x_2121_);
lean_ctor_set(v_reuseFailAlloc_2135_, 1, v___f_2117_);
lean_ctor_set(v_reuseFailAlloc_2135_, 2, v___f_2124_);
lean_ctor_set(v_reuseFailAlloc_2135_, 3, v___f_2123_);
lean_ctor_set(v_reuseFailAlloc_2135_, 4, v___f_2122_);
v___x_2126_ = v_reuseFailAlloc_2135_;
goto v_reusejp_2125_;
}
v_reusejp_2125_:
{
lean_object* v___x_2128_; 
if (v_isShared_2109_ == 0)
{
lean_ctor_set(v___x_2108_, 1, v___f_2118_);
lean_ctor_set(v___x_2108_, 0, v___x_2126_);
v___x_2128_ = v___x_2108_;
goto v_reusejp_2127_;
}
else
{
lean_object* v_reuseFailAlloc_2134_; 
v_reuseFailAlloc_2134_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2134_, 0, v___x_2126_);
lean_ctor_set(v_reuseFailAlloc_2134_, 1, v___f_2118_);
v___x_2128_ = v_reuseFailAlloc_2134_;
goto v_reusejp_2127_;
}
v_reusejp_2127_:
{
lean_object* v___x_2129_; lean_object* v___x_2130_; lean_object* v___x_2131_; lean_object* v___x_11075__overap_2132_; lean_object* v___x_2133_; 
v___x_2129_ = l_ReaderT_instMonad___redArg(v___x_2128_);
v___x_2130_ = lean_box(0);
v___x_2131_ = l_instInhabitedOfMonad___redArg(v___x_2129_, v___x_2130_);
v___x_11075__overap_2132_ = lean_panic_fn_borrowed(v___x_2131_, v_msg_2073_);
lean_dec(v___x_2131_);
lean_inc(v___y_2078_);
lean_inc_ref(v___y_2077_);
lean_inc(v___y_2076_);
lean_inc_ref(v___y_2075_);
lean_inc_ref(v___y_2074_);
v___x_2133_ = lean_apply_6(v___x_11075__overap_2132_, v___y_2074_, v___y_2075_, v___y_2076_, v___y_2077_, v___y_2078_, lean_box(0));
return v___x_2133_;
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
LEAN_EXPORT lean_object* l_panic___at___00Lean_getConstInfoDefn___at___00Lean_Elab_ComputedFields_overrideCasesOn_spec__0_spec__0___boxed(lean_object* v_msg_2146_, lean_object* v___y_2147_, lean_object* v___y_2148_, lean_object* v___y_2149_, lean_object* v___y_2150_, lean_object* v___y_2151_, lean_object* v___y_2152_){
_start:
{
lean_object* v_res_2153_; 
v_res_2153_ = l_panic___at___00Lean_getConstInfoDefn___at___00Lean_Elab_ComputedFields_overrideCasesOn_spec__0_spec__0(v_msg_2146_, v___y_2147_, v___y_2148_, v___y_2149_, v___y_2150_, v___y_2151_);
lean_dec(v___y_2151_);
lean_dec_ref(v___y_2150_);
lean_dec(v___y_2149_);
lean_dec_ref(v___y_2148_);
lean_dec_ref(v___y_2147_);
return v_res_2153_;
}
}
static lean_object* _init_l_Lean_getConstInfoDefn___at___00Lean_Elab_ComputedFields_overrideCasesOn_spec__0___closed__1(void){
_start:
{
lean_object* v___x_2155_; lean_object* v___x_2156_; 
v___x_2155_ = ((lean_object*)(l_Lean_getConstInfoDefn___at___00Lean_Elab_ComputedFields_overrideCasesOn_spec__0___closed__0));
v___x_2156_ = l_Lean_stringToMessageData(v___x_2155_);
return v___x_2156_;
}
}
static lean_object* _init_l_Lean_getConstInfoDefn___at___00Lean_Elab_ComputedFields_overrideCasesOn_spec__0___closed__3(void){
_start:
{
lean_object* v___x_2158_; lean_object* v___x_2159_; lean_object* v___x_2160_; lean_object* v___x_2161_; lean_object* v___x_2162_; lean_object* v___x_2163_; 
v___x_2158_ = ((lean_object*)(l_Lean_getConstInfoCtor___at___00Lean_Elab_ComputedFields_isScalarField_spec__0___closed__6));
v___x_2159_ = lean_unsigned_to_nat(11u);
v___x_2160_ = lean_unsigned_to_nat(115u);
v___x_2161_ = ((lean_object*)(l_Lean_getConstInfoDefn___at___00Lean_Elab_ComputedFields_overrideCasesOn_spec__0___closed__2));
v___x_2162_ = ((lean_object*)(l_Lean_getConstInfoCtor___at___00Lean_Elab_ComputedFields_isScalarField_spec__0___closed__4));
v___x_2163_ = l_mkPanicMessageWithDecl(v___x_2162_, v___x_2161_, v___x_2160_, v___x_2159_, v___x_2158_);
return v___x_2163_;
}
}
LEAN_EXPORT lean_object* l_Lean_getConstInfoDefn___at___00Lean_Elab_ComputedFields_overrideCasesOn_spec__0(lean_object* v_constName_2164_, lean_object* v___y_2165_, lean_object* v___y_2166_, lean_object* v___y_2167_, lean_object* v___y_2168_, lean_object* v___y_2169_){
_start:
{
lean_object* v___x_2179_; lean_object* v_env_2180_; uint8_t v___x_2181_; lean_object* v___x_2182_; 
v___x_2179_ = lean_st_ref_get(v___y_2169_);
v_env_2180_ = lean_ctor_get(v___x_2179_, 0);
lean_inc_ref(v_env_2180_);
lean_dec(v___x_2179_);
v___x_2181_ = 0;
v___x_2182_ = l_Lean_Environment_findAsync_x3f(v_env_2180_, v_constName_2164_, v___x_2181_);
lean_dec_ref(v_env_2180_);
if (lean_obj_tag(v___x_2182_) == 1)
{
lean_object* v_val_2183_; uint8_t v_kind_2184_; 
v_val_2183_ = lean_ctor_get(v___x_2182_, 0);
lean_inc(v_val_2183_);
lean_dec_ref_known(v___x_2182_, 1);
v_kind_2184_ = lean_ctor_get_uint8(v_val_2183_, sizeof(void*)*3);
if (v_kind_2184_ == 0)
{
lean_object* v___x_2185_; 
v___x_2185_ = l_Lean_AsyncConstantInfo_toConstantInfo(v_val_2183_);
if (lean_obj_tag(v___x_2185_) == 1)
{
lean_object* v_val_2186_; lean_object* v___x_2188_; uint8_t v_isShared_2189_; uint8_t v_isSharedCheck_2193_; 
lean_dec(v_constName_2164_);
v_val_2186_ = lean_ctor_get(v___x_2185_, 0);
v_isSharedCheck_2193_ = !lean_is_exclusive(v___x_2185_);
if (v_isSharedCheck_2193_ == 0)
{
v___x_2188_ = v___x_2185_;
v_isShared_2189_ = v_isSharedCheck_2193_;
goto v_resetjp_2187_;
}
else
{
lean_inc(v_val_2186_);
lean_dec(v___x_2185_);
v___x_2188_ = lean_box(0);
v_isShared_2189_ = v_isSharedCheck_2193_;
goto v_resetjp_2187_;
}
v_resetjp_2187_:
{
lean_object* v___x_2191_; 
if (v_isShared_2189_ == 0)
{
lean_ctor_set_tag(v___x_2188_, 0);
v___x_2191_ = v___x_2188_;
goto v_reusejp_2190_;
}
else
{
lean_object* v_reuseFailAlloc_2192_; 
v_reuseFailAlloc_2192_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2192_, 0, v_val_2186_);
v___x_2191_ = v_reuseFailAlloc_2192_;
goto v_reusejp_2190_;
}
v_reusejp_2190_:
{
return v___x_2191_;
}
}
}
else
{
lean_object* v___x_2194_; lean_object* v___x_2195_; 
lean_dec_ref(v___x_2185_);
v___x_2194_ = lean_obj_once(&l_Lean_getConstInfoDefn___at___00Lean_Elab_ComputedFields_overrideCasesOn_spec__0___closed__3, &l_Lean_getConstInfoDefn___at___00Lean_Elab_ComputedFields_overrideCasesOn_spec__0___closed__3_once, _init_l_Lean_getConstInfoDefn___at___00Lean_Elab_ComputedFields_overrideCasesOn_spec__0___closed__3);
v___x_2195_ = l_panic___at___00Lean_getConstInfoDefn___at___00Lean_Elab_ComputedFields_overrideCasesOn_spec__0_spec__0(v___x_2194_, v___y_2165_, v___y_2166_, v___y_2167_, v___y_2168_, v___y_2169_);
if (lean_obj_tag(v___x_2195_) == 0)
{
lean_object* v_a_2196_; lean_object* v___x_2198_; uint8_t v_isShared_2199_; uint8_t v_isSharedCheck_2204_; 
v_a_2196_ = lean_ctor_get(v___x_2195_, 0);
v_isSharedCheck_2204_ = !lean_is_exclusive(v___x_2195_);
if (v_isSharedCheck_2204_ == 0)
{
v___x_2198_ = v___x_2195_;
v_isShared_2199_ = v_isSharedCheck_2204_;
goto v_resetjp_2197_;
}
else
{
lean_inc(v_a_2196_);
lean_dec(v___x_2195_);
v___x_2198_ = lean_box(0);
v_isShared_2199_ = v_isSharedCheck_2204_;
goto v_resetjp_2197_;
}
v_resetjp_2197_:
{
if (lean_obj_tag(v_a_2196_) == 0)
{
lean_del_object(v___x_2198_);
goto v___jp_2171_;
}
else
{
lean_object* v_val_2200_; lean_object* v___x_2202_; 
lean_dec(v_constName_2164_);
v_val_2200_ = lean_ctor_get(v_a_2196_, 0);
lean_inc(v_val_2200_);
lean_dec_ref_known(v_a_2196_, 1);
if (v_isShared_2199_ == 0)
{
lean_ctor_set(v___x_2198_, 0, v_val_2200_);
v___x_2202_ = v___x_2198_;
goto v_reusejp_2201_;
}
else
{
lean_object* v_reuseFailAlloc_2203_; 
v_reuseFailAlloc_2203_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2203_, 0, v_val_2200_);
v___x_2202_ = v_reuseFailAlloc_2203_;
goto v_reusejp_2201_;
}
v_reusejp_2201_:
{
return v___x_2202_;
}
}
}
}
else
{
lean_object* v_a_2205_; lean_object* v___x_2207_; uint8_t v_isShared_2208_; uint8_t v_isSharedCheck_2212_; 
lean_dec(v_constName_2164_);
v_a_2205_ = lean_ctor_get(v___x_2195_, 0);
v_isSharedCheck_2212_ = !lean_is_exclusive(v___x_2195_);
if (v_isSharedCheck_2212_ == 0)
{
v___x_2207_ = v___x_2195_;
v_isShared_2208_ = v_isSharedCheck_2212_;
goto v_resetjp_2206_;
}
else
{
lean_inc(v_a_2205_);
lean_dec(v___x_2195_);
v___x_2207_ = lean_box(0);
v_isShared_2208_ = v_isSharedCheck_2212_;
goto v_resetjp_2206_;
}
v_resetjp_2206_:
{
lean_object* v___x_2210_; 
if (v_isShared_2208_ == 0)
{
v___x_2210_ = v___x_2207_;
goto v_reusejp_2209_;
}
else
{
lean_object* v_reuseFailAlloc_2211_; 
v_reuseFailAlloc_2211_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2211_, 0, v_a_2205_);
v___x_2210_ = v_reuseFailAlloc_2211_;
goto v_reusejp_2209_;
}
v_reusejp_2209_:
{
return v___x_2210_;
}
}
}
}
}
else
{
lean_dec(v_val_2183_);
goto v___jp_2171_;
}
}
else
{
lean_dec(v___x_2182_);
goto v___jp_2171_;
}
v___jp_2171_:
{
lean_object* v___x_2172_; uint8_t v___x_2173_; lean_object* v___x_2174_; lean_object* v___x_2175_; lean_object* v___x_2176_; lean_object* v___x_2177_; lean_object* v___x_2178_; 
v___x_2172_ = lean_obj_once(&l_Lean_getConstInfoCtor___at___00Lean_Elab_ComputedFields_isScalarField_spec__0___closed__1, &l_Lean_getConstInfoCtor___at___00Lean_Elab_ComputedFields_isScalarField_spec__0___closed__1_once, _init_l_Lean_getConstInfoCtor___at___00Lean_Elab_ComputedFields_isScalarField_spec__0___closed__1);
v___x_2173_ = 0;
v___x_2174_ = l_Lean_MessageData_ofConstName(v_constName_2164_, v___x_2173_);
v___x_2175_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_2175_, 0, v___x_2172_);
lean_ctor_set(v___x_2175_, 1, v___x_2174_);
v___x_2176_ = lean_obj_once(&l_Lean_getConstInfoDefn___at___00Lean_Elab_ComputedFields_overrideCasesOn_spec__0___closed__1, &l_Lean_getConstInfoDefn___at___00Lean_Elab_ComputedFields_overrideCasesOn_spec__0___closed__1_once, _init_l_Lean_getConstInfoDefn___at___00Lean_Elab_ComputedFields_overrideCasesOn_spec__0___closed__1);
v___x_2177_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_2177_, 0, v___x_2175_);
lean_ctor_set(v___x_2177_, 1, v___x_2176_);
v___x_2178_ = l_Lean_throwError___at___00Lean_Elab_ComputedFields_validateComputedFields_spec__1___redArg(v___x_2177_, v___y_2166_, v___y_2167_, v___y_2168_, v___y_2169_);
return v___x_2178_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_getConstInfoDefn___at___00Lean_Elab_ComputedFields_overrideCasesOn_spec__0___boxed(lean_object* v_constName_2213_, lean_object* v___y_2214_, lean_object* v___y_2215_, lean_object* v___y_2216_, lean_object* v___y_2217_, lean_object* v___y_2218_, lean_object* v___y_2219_){
_start:
{
lean_object* v_res_2220_; 
v_res_2220_ = l_Lean_getConstInfoDefn___at___00Lean_Elab_ComputedFields_overrideCasesOn_spec__0(v_constName_2213_, v___y_2214_, v___y_2215_, v___y_2216_, v___y_2217_, v___y_2218_);
lean_dec(v___y_2218_);
lean_dec_ref(v___y_2217_);
lean_dec(v___y_2216_);
lean_dec_ref(v___y_2215_);
lean_dec_ref(v___y_2214_);
return v_res_2220_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_ComputedFields_overrideCasesOn(lean_object* v_a_2224_, lean_object* v_a_2225_, lean_object* v_a_2226_, lean_object* v_a_2227_, lean_object* v_a_2228_){
_start:
{
lean_object* v_toInductiveVal_2230_; lean_object* v_toConstantVal_2231_; lean_object* v_lparams_2232_; lean_object* v_params_2233_; lean_object* v_compFieldVars_2234_; lean_object* v_numIndices_2235_; lean_object* v_ctors_2236_; lean_object* v_name_2237_; lean_object* v___x_2238_; lean_object* v___x_2239_; lean_object* v___x_2240_; 
v_toInductiveVal_2230_ = lean_ctor_get(v_a_2224_, 0);
v_toConstantVal_2231_ = lean_ctor_get(v_toInductiveVal_2230_, 0);
v_lparams_2232_ = lean_ctor_get(v_a_2224_, 1);
v_params_2233_ = lean_ctor_get(v_a_2224_, 2);
v_compFieldVars_2234_ = lean_ctor_get(v_a_2224_, 4);
v_numIndices_2235_ = lean_ctor_get(v_toInductiveVal_2230_, 2);
v_ctors_2236_ = lean_ctor_get(v_toInductiveVal_2230_, 4);
v_name_2237_ = lean_ctor_get(v_toConstantVal_2231_, 0);
v___x_2238_ = l_Lean_instInhabitedExpr;
lean_inc(v_name_2237_);
v___x_2239_ = l_Lean_mkCasesOnName(v_name_2237_);
lean_inc(v___x_2239_);
v___x_2240_ = l_Lean_getConstInfoDefn___at___00Lean_Elab_ComputedFields_overrideCasesOn_spec__0(v___x_2239_, v_a_2224_, v_a_2225_, v_a_2226_, v_a_2227_, v_a_2228_);
if (lean_obj_tag(v___x_2240_) == 0)
{
lean_object* v_a_2241_; lean_object* v___x_2242_; lean_object* v___x_2243_; lean_object* v___x_2244_; 
v_a_2241_ = lean_ctor_get(v___x_2240_, 0);
lean_inc(v_a_2241_);
lean_dec_ref_known(v___x_2240_, 1);
v___x_2242_ = ((lean_object*)(l_List_mapM_loop___at___00Lean_Elab_ComputedFields_mkImplType_spec__1___closed__1));
lean_inc(v_name_2237_);
v___x_2243_ = l_Lean_Name_append(v_name_2237_, v___x_2242_);
lean_inc(v___x_2243_);
v___x_2244_ = l_Lean_mkCasesOn(v___x_2243_, v_a_2225_, v_a_2226_, v_a_2227_, v_a_2228_);
if (lean_obj_tag(v___x_2244_) == 0)
{
lean_object* v___x_2246_; uint8_t v_isShared_2247_; uint8_t v_isSharedCheck_2304_; 
v_isSharedCheck_2304_ = !lean_is_exclusive(v___x_2244_);
if (v_isSharedCheck_2304_ == 0)
{
lean_object* v_unused_2305_; 
v_unused_2305_ = lean_ctor_get(v___x_2244_, 0);
lean_dec(v_unused_2305_);
v___x_2246_ = v___x_2244_;
v_isShared_2247_ = v_isSharedCheck_2304_;
goto v_resetjp_2245_;
}
else
{
lean_dec(v___x_2244_);
v___x_2246_ = lean_box(0);
v_isShared_2247_ = v_isSharedCheck_2304_;
goto v_resetjp_2245_;
}
v_resetjp_2245_:
{
lean_object* v_toConstantVal_2248_; lean_object* v___x_2250_; uint8_t v_isShared_2251_; uint8_t v_isSharedCheck_2300_; 
v_toConstantVal_2248_ = lean_ctor_get(v_a_2241_, 0);
v_isSharedCheck_2300_ = !lean_is_exclusive(v_a_2241_);
if (v_isSharedCheck_2300_ == 0)
{
lean_object* v_unused_2301_; lean_object* v_unused_2302_; lean_object* v_unused_2303_; 
v_unused_2301_ = lean_ctor_get(v_a_2241_, 3);
lean_dec(v_unused_2301_);
v_unused_2302_ = lean_ctor_get(v_a_2241_, 2);
lean_dec(v_unused_2302_);
v_unused_2303_ = lean_ctor_get(v_a_2241_, 1);
lean_dec(v_unused_2303_);
v___x_2250_ = v_a_2241_;
v_isShared_2251_ = v_isSharedCheck_2300_;
goto v_resetjp_2249_;
}
else
{
lean_inc(v_toConstantVal_2248_);
lean_dec(v_a_2241_);
v___x_2250_ = lean_box(0);
v_isShared_2251_ = v_isSharedCheck_2300_;
goto v_resetjp_2249_;
}
v_resetjp_2249_:
{
lean_object* v_levelParams_2252_; lean_object* v_type_2253_; lean_object* v___x_2255_; uint8_t v_isShared_2256_; uint8_t v_isSharedCheck_2298_; 
v_levelParams_2252_ = lean_ctor_get(v_toConstantVal_2248_, 1);
v_type_2253_ = lean_ctor_get(v_toConstantVal_2248_, 2);
v_isSharedCheck_2298_ = !lean_is_exclusive(v_toConstantVal_2248_);
if (v_isSharedCheck_2298_ == 0)
{
lean_object* v_unused_2299_; 
v_unused_2299_ = lean_ctor_get(v_toConstantVal_2248_, 0);
lean_dec(v_unused_2299_);
v___x_2255_ = v_toConstantVal_2248_;
v_isShared_2256_ = v_isSharedCheck_2298_;
goto v_resetjp_2254_;
}
else
{
lean_inc(v_type_2253_);
lean_inc(v_levelParams_2252_);
lean_dec(v_toConstantVal_2248_);
v___x_2255_ = lean_box(0);
v_isShared_2256_ = v_isSharedCheck_2298_;
goto v_resetjp_2254_;
}
v_resetjp_2254_:
{
lean_object* v___f_2257_; lean_object* v___x_2258_; 
lean_inc(v_levelParams_2252_);
lean_inc_ref(v_compFieldVars_2234_);
lean_inc(v_ctors_2236_);
lean_inc_ref(v_params_2233_);
lean_inc(v_lparams_2232_);
lean_inc(v_numIndices_2235_);
v___f_2257_ = lean_alloc_closure((void*)(l_Lean_Elab_ComputedFields_overrideCasesOn___lam__2___boxed), 16, 8);
lean_closure_set(v___f_2257_, 0, v_numIndices_2235_);
lean_closure_set(v___f_2257_, 1, v___x_2238_);
lean_closure_set(v___f_2257_, 2, v___x_2243_);
lean_closure_set(v___f_2257_, 3, v_lparams_2232_);
lean_closure_set(v___f_2257_, 4, v_params_2233_);
lean_closure_set(v___f_2257_, 5, v_ctors_2236_);
lean_closure_set(v___f_2257_, 6, v_compFieldVars_2234_);
lean_closure_set(v___f_2257_, 7, v_levelParams_2252_);
lean_inc_ref(v_type_2253_);
v___x_2258_ = l_Lean_Meta_instantiateForall(v_type_2253_, v_params_2233_, v_a_2225_, v_a_2226_, v_a_2227_, v_a_2228_);
if (lean_obj_tag(v___x_2258_) == 0)
{
lean_object* v_a_2259_; uint8_t v___x_2260_; lean_object* v___x_2261_; 
v_a_2259_ = lean_ctor_get(v___x_2258_, 0);
lean_inc(v_a_2259_);
lean_dec_ref_known(v___x_2258_, 1);
v___x_2260_ = 0;
v___x_2261_ = l_Lean_Meta_forallTelescope___at___00Lean_Elab_ComputedFields_mkImplType_spec__0___redArg(v_a_2259_, v___f_2257_, v___x_2260_, v_a_2224_, v_a_2225_, v_a_2226_, v_a_2227_, v_a_2228_);
if (lean_obj_tag(v___x_2261_) == 0)
{
lean_object* v_a_2262_; lean_object* v___x_2263_; lean_object* v___x_2264_; lean_object* v___x_2266_; 
v_a_2262_ = lean_ctor_get(v___x_2261_, 0);
lean_inc(v_a_2262_);
lean_dec_ref_known(v___x_2261_, 1);
v___x_2263_ = ((lean_object*)(l_Lean_Elab_ComputedFields_overrideCasesOn___closed__1));
lean_inc(v___x_2239_);
v___x_2264_ = l_Lean_Name_append(v___x_2239_, v___x_2263_);
lean_inc(v___x_2264_);
if (v_isShared_2256_ == 0)
{
lean_ctor_set(v___x_2255_, 0, v___x_2264_);
v___x_2266_ = v___x_2255_;
goto v_reusejp_2265_;
}
else
{
lean_object* v_reuseFailAlloc_2281_; 
v_reuseFailAlloc_2281_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_2281_, 0, v___x_2264_);
lean_ctor_set(v_reuseFailAlloc_2281_, 1, v_levelParams_2252_);
lean_ctor_set(v_reuseFailAlloc_2281_, 2, v_type_2253_);
v___x_2266_ = v_reuseFailAlloc_2281_;
goto v_reusejp_2265_;
}
v_reusejp_2265_:
{
lean_object* v___x_2267_; uint8_t v___x_2268_; lean_object* v___x_2269_; lean_object* v___x_2270_; lean_object* v___x_2272_; 
v___x_2267_ = lean_box(0);
v___x_2268_ = 0;
v___x_2269_ = lean_box(0);
lean_inc(v___x_2264_);
v___x_2270_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2270_, 0, v___x_2264_);
lean_ctor_set(v___x_2270_, 1, v___x_2269_);
if (v_isShared_2251_ == 0)
{
lean_ctor_set(v___x_2250_, 3, v___x_2270_);
lean_ctor_set(v___x_2250_, 2, v___x_2267_);
lean_ctor_set(v___x_2250_, 1, v_a_2262_);
lean_ctor_set(v___x_2250_, 0, v___x_2266_);
v___x_2272_ = v___x_2250_;
goto v_reusejp_2271_;
}
else
{
lean_object* v_reuseFailAlloc_2280_; 
v_reuseFailAlloc_2280_ = lean_alloc_ctor(0, 4, 1);
lean_ctor_set(v_reuseFailAlloc_2280_, 0, v___x_2266_);
lean_ctor_set(v_reuseFailAlloc_2280_, 1, v_a_2262_);
lean_ctor_set(v_reuseFailAlloc_2280_, 2, v___x_2267_);
lean_ctor_set(v_reuseFailAlloc_2280_, 3, v___x_2270_);
v___x_2272_ = v_reuseFailAlloc_2280_;
goto v_reusejp_2271_;
}
v_reusejp_2271_:
{
lean_object* v___x_2274_; 
lean_ctor_set_uint8(v___x_2272_, sizeof(void*)*4, v___x_2268_);
if (v_isShared_2247_ == 0)
{
lean_ctor_set_tag(v___x_2246_, 1);
lean_ctor_set(v___x_2246_, 0, v___x_2272_);
v___x_2274_ = v___x_2246_;
goto v_reusejp_2273_;
}
else
{
lean_object* v_reuseFailAlloc_2279_; 
v_reuseFailAlloc_2279_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2279_, 0, v___x_2272_);
v___x_2274_ = v_reuseFailAlloc_2279_;
goto v_reusejp_2273_;
}
v_reusejp_2273_:
{
lean_object* v___x_2275_; 
v___x_2275_ = l_Lean_addDecl(v___x_2274_, v___x_2260_, v_a_2227_, v_a_2228_);
if (lean_obj_tag(v___x_2275_) == 0)
{
uint8_t v___x_2276_; lean_object* v___x_2277_; 
lean_dec_ref_known(v___x_2275_, 1);
v___x_2276_ = 0;
lean_inc(v___x_2264_);
v___x_2277_ = l_Lean_Meta_setInlineAttribute(v___x_2264_, v___x_2276_, v_a_2225_, v_a_2226_, v_a_2227_, v_a_2228_);
if (lean_obj_tag(v___x_2277_) == 0)
{
lean_object* v___x_2278_; 
lean_dec_ref_known(v___x_2277_, 1);
v___x_2278_ = l_Lean_setImplementedBy___at___00Lean_Elab_ComputedFields_overrideCasesOn_spec__6(v___x_2239_, v___x_2264_, v_a_2224_, v_a_2225_, v_a_2226_, v_a_2227_, v_a_2228_);
return v___x_2278_;
}
else
{
lean_dec(v___x_2264_);
lean_dec(v___x_2239_);
return v___x_2277_;
}
}
else
{
lean_dec(v___x_2264_);
lean_dec(v___x_2239_);
return v___x_2275_;
}
}
}
}
}
else
{
lean_object* v_a_2282_; lean_object* v___x_2284_; uint8_t v_isShared_2285_; uint8_t v_isSharedCheck_2289_; 
lean_del_object(v___x_2255_);
lean_dec_ref(v_type_2253_);
lean_dec(v_levelParams_2252_);
lean_del_object(v___x_2250_);
lean_del_object(v___x_2246_);
lean_dec(v___x_2239_);
v_a_2282_ = lean_ctor_get(v___x_2261_, 0);
v_isSharedCheck_2289_ = !lean_is_exclusive(v___x_2261_);
if (v_isSharedCheck_2289_ == 0)
{
v___x_2284_ = v___x_2261_;
v_isShared_2285_ = v_isSharedCheck_2289_;
goto v_resetjp_2283_;
}
else
{
lean_inc(v_a_2282_);
lean_dec(v___x_2261_);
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
else
{
lean_object* v_a_2290_; lean_object* v___x_2292_; uint8_t v_isShared_2293_; uint8_t v_isSharedCheck_2297_; 
lean_dec_ref(v___f_2257_);
lean_del_object(v___x_2255_);
lean_dec_ref(v_type_2253_);
lean_dec(v_levelParams_2252_);
lean_del_object(v___x_2250_);
lean_del_object(v___x_2246_);
lean_dec(v___x_2239_);
v_a_2290_ = lean_ctor_get(v___x_2258_, 0);
v_isSharedCheck_2297_ = !lean_is_exclusive(v___x_2258_);
if (v_isSharedCheck_2297_ == 0)
{
v___x_2292_ = v___x_2258_;
v_isShared_2293_ = v_isSharedCheck_2297_;
goto v_resetjp_2291_;
}
else
{
lean_inc(v_a_2290_);
lean_dec(v___x_2258_);
v___x_2292_ = lean_box(0);
v_isShared_2293_ = v_isSharedCheck_2297_;
goto v_resetjp_2291_;
}
v_resetjp_2291_:
{
lean_object* v___x_2295_; 
if (v_isShared_2293_ == 0)
{
v___x_2295_ = v___x_2292_;
goto v_reusejp_2294_;
}
else
{
lean_object* v_reuseFailAlloc_2296_; 
v_reuseFailAlloc_2296_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2296_, 0, v_a_2290_);
v___x_2295_ = v_reuseFailAlloc_2296_;
goto v_reusejp_2294_;
}
v_reusejp_2294_:
{
return v___x_2295_;
}
}
}
}
}
}
}
else
{
lean_dec(v___x_2243_);
lean_dec(v_a_2241_);
lean_dec(v___x_2239_);
return v___x_2244_;
}
}
else
{
lean_object* v_a_2306_; lean_object* v___x_2308_; uint8_t v_isShared_2309_; uint8_t v_isSharedCheck_2313_; 
lean_dec(v___x_2239_);
v_a_2306_ = lean_ctor_get(v___x_2240_, 0);
v_isSharedCheck_2313_ = !lean_is_exclusive(v___x_2240_);
if (v_isSharedCheck_2313_ == 0)
{
v___x_2308_ = v___x_2240_;
v_isShared_2309_ = v_isSharedCheck_2313_;
goto v_resetjp_2307_;
}
else
{
lean_inc(v_a_2306_);
lean_dec(v___x_2240_);
v___x_2308_ = lean_box(0);
v_isShared_2309_ = v_isSharedCheck_2313_;
goto v_resetjp_2307_;
}
v_resetjp_2307_:
{
lean_object* v___x_2311_; 
if (v_isShared_2309_ == 0)
{
v___x_2311_ = v___x_2308_;
goto v_reusejp_2310_;
}
else
{
lean_object* v_reuseFailAlloc_2312_; 
v_reuseFailAlloc_2312_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2312_, 0, v_a_2306_);
v___x_2311_ = v_reuseFailAlloc_2312_;
goto v_reusejp_2310_;
}
v_reusejp_2310_:
{
return v___x_2311_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_ComputedFields_overrideCasesOn___boxed(lean_object* v_a_2314_, lean_object* v_a_2315_, lean_object* v_a_2316_, lean_object* v_a_2317_, lean_object* v_a_2318_, lean_object* v_a_2319_){
_start:
{
lean_object* v_res_2320_; 
v_res_2320_ = l_Lean_Elab_ComputedFields_overrideCasesOn(v_a_2314_, v_a_2315_, v_a_2316_, v_a_2317_, v_a_2318_);
lean_dec(v_a_2318_);
lean_dec_ref(v_a_2317_);
lean_dec(v_a_2316_);
lean_dec_ref(v_a_2315_);
lean_dec_ref(v_a_2314_);
return v_res_2320_;
}
}
LEAN_EXPORT lean_object* l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00Lean_Elab_ComputedFields_overrideCasesOn_spec__1(lean_object* v_inst_2321_, lean_object* v_R_2322_, lean_object* v_a_2323_, lean_object* v_b_2324_){
_start:
{
lean_object* v___x_2325_; 
v___x_2325_ = l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00Lean_Elab_ComputedFields_overrideCasesOn_spec__1___redArg(v_a_2323_, v_b_2324_);
return v___x_2325_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00Lean_Elab_ComputedFields_overrideCasesOn_spec__3_spec__4(lean_object* v_00_u03b1_2326_, lean_object* v_name_2327_, uint8_t v_bi_2328_, lean_object* v_type_2329_, lean_object* v_k_2330_, uint8_t v_kind_2331_, lean_object* v___y_2332_, lean_object* v___y_2333_, lean_object* v___y_2334_, lean_object* v___y_2335_, lean_object* v___y_2336_){
_start:
{
lean_object* v___x_2338_; 
v___x_2338_ = l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00Lean_Elab_ComputedFields_overrideCasesOn_spec__3_spec__4___redArg(v_name_2327_, v_bi_2328_, v_type_2329_, v_k_2330_, v_kind_2331_, v___y_2332_, v___y_2333_, v___y_2334_, v___y_2335_, v___y_2336_);
return v___x_2338_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00Lean_Elab_ComputedFields_overrideCasesOn_spec__3_spec__4___boxed(lean_object* v_00_u03b1_2339_, lean_object* v_name_2340_, lean_object* v_bi_2341_, lean_object* v_type_2342_, lean_object* v_k_2343_, lean_object* v_kind_2344_, lean_object* v___y_2345_, lean_object* v___y_2346_, lean_object* v___y_2347_, lean_object* v___y_2348_, lean_object* v___y_2349_, lean_object* v___y_2350_){
_start:
{
uint8_t v_bi_boxed_2351_; uint8_t v_kind_boxed_2352_; lean_object* v_res_2353_; 
v_bi_boxed_2351_ = lean_unbox(v_bi_2341_);
v_kind_boxed_2352_ = lean_unbox(v_kind_2344_);
v_res_2353_ = l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00Lean_Elab_ComputedFields_overrideCasesOn_spec__3_spec__4(v_00_u03b1_2339_, v_name_2340_, v_bi_boxed_2351_, v_type_2342_, v_k_2343_, v_kind_boxed_2352_, v___y_2345_, v___y_2346_, v___y_2347_, v___y_2348_, v___y_2349_);
lean_dec(v___y_2349_);
lean_dec_ref(v___y_2348_);
lean_dec(v___y_2347_);
lean_dec_ref(v___y_2346_);
lean_dec_ref(v___y_2345_);
return v_res_2353_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDeclD___at___00Lean_Elab_ComputedFields_overrideCasesOn_spec__3(lean_object* v_00_u03b1_2354_, lean_object* v_name_2355_, lean_object* v_type_2356_, lean_object* v_k_2357_, lean_object* v___y_2358_, lean_object* v___y_2359_, lean_object* v___y_2360_, lean_object* v___y_2361_, lean_object* v___y_2362_){
_start:
{
lean_object* v___x_2364_; 
v___x_2364_ = l_Lean_Meta_withLocalDeclD___at___00Lean_Elab_ComputedFields_overrideCasesOn_spec__3___redArg(v_name_2355_, v_type_2356_, v_k_2357_, v___y_2358_, v___y_2359_, v___y_2360_, v___y_2361_, v___y_2362_);
return v___x_2364_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDeclD___at___00Lean_Elab_ComputedFields_overrideCasesOn_spec__3___boxed(lean_object* v_00_u03b1_2365_, lean_object* v_name_2366_, lean_object* v_type_2367_, lean_object* v_k_2368_, lean_object* v___y_2369_, lean_object* v___y_2370_, lean_object* v___y_2371_, lean_object* v___y_2372_, lean_object* v___y_2373_, lean_object* v___y_2374_){
_start:
{
lean_object* v_res_2375_; 
v_res_2375_ = l_Lean_Meta_withLocalDeclD___at___00Lean_Elab_ComputedFields_overrideCasesOn_spec__3(v_00_u03b1_2365_, v_name_2366_, v_type_2367_, v_k_2368_, v___y_2369_, v___y_2370_, v___y_2371_, v___y_2372_, v___y_2373_);
lean_dec(v___y_2373_);
lean_dec_ref(v___y_2372_);
lean_dec(v___y_2371_);
lean_dec_ref(v___y_2370_);
lean_dec_ref(v___y_2369_);
return v_res_2375_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_setEnv___at___00Lean_setImplementedBy___at___00Lean_Elab_ComputedFields_overrideCasesOn_spec__6_spec__8_spec__10(lean_object* v_00_u03b2_2376_){
_start:
{
lean_object* v___x_2377_; 
v___x_2377_ = lean_obj_once(&l_Lean_setEnv___at___00Lean_setImplementedBy___at___00Lean_Elab_ComputedFields_overrideCasesOn_spec__6_spec__8___redArg___closed__5, &l_Lean_setEnv___at___00Lean_setImplementedBy___at___00Lean_Elab_ComputedFields_overrideCasesOn_spec__6_spec__8___redArg___closed__5_once, _init_l_Lean_setEnv___at___00Lean_setImplementedBy___at___00Lean_Elab_ComputedFields_overrideCasesOn_spec__6_spec__8___redArg___closed__5);
return v___x_2377_;
}
}
LEAN_EXPORT lean_object* l_Lean_setEnv___at___00Lean_setImplementedBy___at___00Lean_Elab_ComputedFields_overrideCasesOn_spec__6_spec__8(lean_object* v_env_2378_, lean_object* v___y_2379_, lean_object* v___y_2380_, lean_object* v___y_2381_, lean_object* v___y_2382_, lean_object* v___y_2383_){
_start:
{
lean_object* v___x_2385_; 
v___x_2385_ = l_Lean_setEnv___at___00Lean_setImplementedBy___at___00Lean_Elab_ComputedFields_overrideCasesOn_spec__6_spec__8___redArg(v_env_2378_, v___y_2381_, v___y_2383_);
return v___x_2385_;
}
}
LEAN_EXPORT lean_object* l_Lean_setEnv___at___00Lean_setImplementedBy___at___00Lean_Elab_ComputedFields_overrideCasesOn_spec__6_spec__8___boxed(lean_object* v_env_2386_, lean_object* v___y_2387_, lean_object* v___y_2388_, lean_object* v___y_2389_, lean_object* v___y_2390_, lean_object* v___y_2391_, lean_object* v___y_2392_){
_start:
{
lean_object* v_res_2393_; 
v_res_2393_ = l_Lean_setEnv___at___00Lean_setImplementedBy___at___00Lean_Elab_ComputedFields_overrideCasesOn_spec__6_spec__8(v_env_2386_, v___y_2387_, v___y_2388_, v___y_2389_, v___y_2390_, v___y_2391_);
lean_dec(v___y_2391_);
lean_dec_ref(v___y_2390_);
lean_dec(v___y_2389_);
lean_dec_ref(v___y_2388_);
lean_dec_ref(v___y_2387_);
return v_res_2393_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_setEnv___at___00Lean_setImplementedBy___at___00Lean_Elab_ComputedFields_overrideCasesOn_spec__6_spec__8_spec__9_spec__10(lean_object* v_00_u03b2_2394_){
_start:
{
lean_object* v___x_2395_; 
v___x_2395_ = lean_obj_once(&l_Lean_setEnv___at___00Lean_setImplementedBy___at___00Lean_Elab_ComputedFields_overrideCasesOn_spec__6_spec__8___redArg___closed__2, &l_Lean_setEnv___at___00Lean_setImplementedBy___at___00Lean_Elab_ComputedFields_overrideCasesOn_spec__6_spec__8___redArg___closed__2_once, _init_l_Lean_setEnv___at___00Lean_setImplementedBy___at___00Lean_Elab_ComputedFields_overrideCasesOn_spec__6_spec__8___redArg___closed__2);
return v___x_2395_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedBudgetedCache_default___at___00Lean_setEnv___at___00Lean_setImplementedBy___at___00Lean_Elab_ComputedFields_overrideCasesOn_spec__6_spec__8_spec__9___redArg(){
_start:
{
lean_object* v___x_2397_; 
v___x_2397_ = lean_obj_once(&l_Lean_setEnv___at___00Lean_setImplementedBy___at___00Lean_Elab_ComputedFields_overrideCasesOn_spec__6_spec__8___redArg___closed__2, &l_Lean_setEnv___at___00Lean_setImplementedBy___at___00Lean_Elab_ComputedFields_overrideCasesOn_spec__6_spec__8___redArg___closed__2_once, _init_l_Lean_setEnv___at___00Lean_setImplementedBy___at___00Lean_Elab_ComputedFields_overrideCasesOn_spec__6_spec__8___redArg___closed__2);
return v___x_2397_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedBudgetedCache_default___at___00Lean_setEnv___at___00Lean_setImplementedBy___at___00Lean_Elab_ComputedFields_overrideCasesOn_spec__6_spec__8_spec__9___redArg___boxed(lean_object* v___dummy_2398_){
_start:
{
lean_object* v_res_2399_; 
v_res_2399_ = l_Lean_instInhabitedBudgetedCache_default___at___00Lean_setEnv___at___00Lean_setImplementedBy___at___00Lean_Elab_ComputedFields_overrideCasesOn_spec__6_spec__8_spec__9___redArg();
return v_res_2399_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedBudgetedCache_default___at___00Lean_setEnv___at___00Lean_setImplementedBy___at___00Lean_Elab_ComputedFields_overrideCasesOn_spec__6_spec__8_spec__9(lean_object* v_00_u03b2_2400_){
_start:
{
lean_object* v___x_2401_; 
v___x_2401_ = lean_obj_once(&l_Lean_setEnv___at___00Lean_setImplementedBy___at___00Lean_Elab_ComputedFields_overrideCasesOn_spec__6_spec__8___redArg___closed__2, &l_Lean_setEnv___at___00Lean_setImplementedBy___at___00Lean_Elab_ComputedFields_overrideCasesOn_spec__6_spec__8___redArg___closed__2_once, _init_l_Lean_setEnv___at___00Lean_setImplementedBy___at___00Lean_Elab_ComputedFields_overrideCasesOn_spec__6_spec__8___redArg___closed__2);
return v___x_2401_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_ComputedFields_overrideConstructors_spec__0___redArg(lean_object* v___x_2402_, size_t v_sz_2403_, size_t v_i_2404_, lean_object* v_bs_2405_, lean_object* v___y_2406_, lean_object* v___y_2407_, lean_object* v___y_2408_, lean_object* v___y_2409_){
_start:
{
uint8_t v___x_2411_; 
v___x_2411_ = lean_usize_dec_lt(v_i_2404_, v_sz_2403_);
if (v___x_2411_ == 0)
{
lean_object* v___x_2412_; 
lean_dec_ref(v___x_2402_);
v___x_2412_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2412_, 0, v_bs_2405_);
return v___x_2412_;
}
else
{
lean_object* v_v_2413_; lean_object* v___x_2414_; lean_object* v_bs_x27_2415_; lean_object* v___x_2416_; 
v_v_2413_ = lean_array_uget(v_bs_2405_, v_i_2404_);
v___x_2414_ = lean_unsigned_to_nat(0u);
v_bs_x27_2415_ = lean_array_uset(v_bs_2405_, v_i_2404_, v___x_2414_);
lean_inc_ref(v___x_2402_);
v___x_2416_ = l_Lean_Elab_ComputedFields_getComputedFieldValue(v_v_2413_, v___x_2402_, v___y_2406_, v___y_2407_, v___y_2408_, v___y_2409_);
if (lean_obj_tag(v___x_2416_) == 0)
{
lean_object* v_a_2417_; size_t v___x_2418_; size_t v___x_2419_; lean_object* v___x_2420_; 
v_a_2417_ = lean_ctor_get(v___x_2416_, 0);
lean_inc(v_a_2417_);
lean_dec_ref_known(v___x_2416_, 1);
v___x_2418_ = ((size_t)1ULL);
v___x_2419_ = lean_usize_add(v_i_2404_, v___x_2418_);
v___x_2420_ = lean_array_uset(v_bs_x27_2415_, v_i_2404_, v_a_2417_);
v_i_2404_ = v___x_2419_;
v_bs_2405_ = v___x_2420_;
goto _start;
}
else
{
lean_object* v_a_2422_; lean_object* v___x_2424_; uint8_t v_isShared_2425_; uint8_t v_isSharedCheck_2429_; 
lean_dec_ref(v_bs_x27_2415_);
lean_dec_ref(v___x_2402_);
v_a_2422_ = lean_ctor_get(v___x_2416_, 0);
v_isSharedCheck_2429_ = !lean_is_exclusive(v___x_2416_);
if (v_isSharedCheck_2429_ == 0)
{
v___x_2424_ = v___x_2416_;
v_isShared_2425_ = v_isSharedCheck_2429_;
goto v_resetjp_2423_;
}
else
{
lean_inc(v_a_2422_);
lean_dec(v___x_2416_);
v___x_2424_ = lean_box(0);
v_isShared_2425_ = v_isSharedCheck_2429_;
goto v_resetjp_2423_;
}
v_resetjp_2423_:
{
lean_object* v___x_2427_; 
if (v_isShared_2425_ == 0)
{
v___x_2427_ = v___x_2424_;
goto v_reusejp_2426_;
}
else
{
lean_object* v_reuseFailAlloc_2428_; 
v_reuseFailAlloc_2428_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2428_, 0, v_a_2422_);
v___x_2427_ = v_reuseFailAlloc_2428_;
goto v_reusejp_2426_;
}
v_reusejp_2426_:
{
return v___x_2427_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_ComputedFields_overrideConstructors_spec__0___redArg___boxed(lean_object* v___x_2430_, lean_object* v_sz_2431_, lean_object* v_i_2432_, lean_object* v_bs_2433_, lean_object* v___y_2434_, lean_object* v___y_2435_, lean_object* v___y_2436_, lean_object* v___y_2437_, lean_object* v___y_2438_){
_start:
{
size_t v_sz_boxed_2439_; size_t v_i_boxed_2440_; lean_object* v_res_2441_; 
v_sz_boxed_2439_ = lean_unbox_usize(v_sz_2431_);
lean_dec(v_sz_2431_);
v_i_boxed_2440_ = lean_unbox_usize(v_i_2432_);
lean_dec(v_i_2432_);
v_res_2441_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_ComputedFields_overrideConstructors_spec__0___redArg(v___x_2430_, v_sz_boxed_2439_, v_i_boxed_2440_, v_bs_2433_, v___y_2434_, v___y_2435_, v___y_2436_, v___y_2437_);
lean_dec(v___y_2437_);
lean_dec_ref(v___y_2436_);
lean_dec(v___y_2435_);
lean_dec_ref(v___y_2434_);
return v_res_2441_;
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00Lean_Elab_ComputedFields_overrideConstructors_spec__2___redArg___lam__0(lean_object* v_head_2442_, lean_object* v_compFields_2443_, lean_object* v___x_2444_, lean_object* v___y_2445_, lean_object* v___y_2446_, lean_object* v___y_2447_, lean_object* v___y_2448_, lean_object* v___y_2449_){
_start:
{
lean_object* v___x_2451_; 
v___x_2451_ = l_Lean_Elab_ComputedFields_isScalarField(v_head_2442_, v___y_2448_, v___y_2449_);
if (lean_obj_tag(v___x_2451_) == 0)
{
lean_object* v_a_2452_; lean_object* v___x_2454_; uint8_t v_isShared_2455_; uint8_t v_isSharedCheck_2464_; 
v_a_2452_ = lean_ctor_get(v___x_2451_, 0);
v_isSharedCheck_2464_ = !lean_is_exclusive(v___x_2451_);
if (v_isSharedCheck_2464_ == 0)
{
v___x_2454_ = v___x_2451_;
v_isShared_2455_ = v_isSharedCheck_2464_;
goto v_resetjp_2453_;
}
else
{
lean_inc(v_a_2452_);
lean_dec(v___x_2451_);
v___x_2454_ = lean_box(0);
v_isShared_2455_ = v_isSharedCheck_2464_;
goto v_resetjp_2453_;
}
v_resetjp_2453_:
{
uint8_t v___x_2456_; 
v___x_2456_ = lean_unbox(v_a_2452_);
lean_dec(v_a_2452_);
if (v___x_2456_ == 0)
{
size_t v_sz_2457_; size_t v___x_2458_; lean_object* v___x_2459_; 
lean_del_object(v___x_2454_);
v_sz_2457_ = lean_array_size(v_compFields_2443_);
v___x_2458_ = ((size_t)0ULL);
v___x_2459_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_ComputedFields_overrideConstructors_spec__0___redArg(v___x_2444_, v_sz_2457_, v___x_2458_, v_compFields_2443_, v___y_2446_, v___y_2447_, v___y_2448_, v___y_2449_);
return v___x_2459_;
}
else
{
lean_object* v___x_2460_; lean_object* v___x_2462_; 
lean_dec_ref(v___x_2444_);
lean_dec_ref(v_compFields_2443_);
v___x_2460_ = ((lean_object*)(l_Lean_Elab_ComputedFields_getComputedFieldValue___closed__4));
if (v_isShared_2455_ == 0)
{
lean_ctor_set(v___x_2454_, 0, v___x_2460_);
v___x_2462_ = v___x_2454_;
goto v_reusejp_2461_;
}
else
{
lean_object* v_reuseFailAlloc_2463_; 
v_reuseFailAlloc_2463_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2463_, 0, v___x_2460_);
v___x_2462_ = v_reuseFailAlloc_2463_;
goto v_reusejp_2461_;
}
v_reusejp_2461_:
{
return v___x_2462_;
}
}
}
}
else
{
lean_object* v_a_2465_; lean_object* v___x_2467_; uint8_t v_isShared_2468_; uint8_t v_isSharedCheck_2472_; 
lean_dec_ref(v___x_2444_);
lean_dec_ref(v_compFields_2443_);
v_a_2465_ = lean_ctor_get(v___x_2451_, 0);
v_isSharedCheck_2472_ = !lean_is_exclusive(v___x_2451_);
if (v_isSharedCheck_2472_ == 0)
{
v___x_2467_ = v___x_2451_;
v_isShared_2468_ = v_isSharedCheck_2472_;
goto v_resetjp_2466_;
}
else
{
lean_inc(v_a_2465_);
lean_dec(v___x_2451_);
v___x_2467_ = lean_box(0);
v_isShared_2468_ = v_isSharedCheck_2472_;
goto v_resetjp_2466_;
}
v_resetjp_2466_:
{
lean_object* v___x_2470_; 
if (v_isShared_2468_ == 0)
{
v___x_2470_ = v___x_2467_;
goto v_reusejp_2469_;
}
else
{
lean_object* v_reuseFailAlloc_2471_; 
v_reuseFailAlloc_2471_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2471_, 0, v_a_2465_);
v___x_2470_ = v_reuseFailAlloc_2471_;
goto v_reusejp_2469_;
}
v_reusejp_2469_:
{
return v___x_2470_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00Lean_Elab_ComputedFields_overrideConstructors_spec__2___redArg___lam__0___boxed(lean_object* v_head_2473_, lean_object* v_compFields_2474_, lean_object* v___x_2475_, lean_object* v___y_2476_, lean_object* v___y_2477_, lean_object* v___y_2478_, lean_object* v___y_2479_, lean_object* v___y_2480_, lean_object* v___y_2481_){
_start:
{
lean_object* v_res_2482_; 
v_res_2482_ = l_List_forIn_x27_loop___at___00Lean_Elab_ComputedFields_overrideConstructors_spec__2___redArg___lam__0(v_head_2473_, v_compFields_2474_, v___x_2475_, v___y_2476_, v___y_2477_, v___y_2478_, v___y_2479_, v___y_2480_);
lean_dec(v___y_2480_);
lean_dec_ref(v___y_2479_);
lean_dec(v___y_2478_);
lean_dec_ref(v___y_2477_);
lean_dec_ref(v___y_2476_);
return v_res_2482_;
}
}
LEAN_EXPORT lean_object* l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Elab_ComputedFields_overrideConstructors_spec__1_spec__1___redArg___lam__0(lean_object* v___y_2483_, uint8_t v_isExporting_2484_, lean_object* v___x_2485_, lean_object* v___y_2486_, lean_object* v___x_2487_, lean_object* v_a_x3f_2488_){
_start:
{
lean_object* v___x_2490_; lean_object* v_env_2491_; lean_object* v_nextMacroScope_2492_; lean_object* v_ngen_2493_; lean_object* v_auxDeclNGen_2494_; lean_object* v_traceState_2495_; lean_object* v_recordedDeps_2496_; lean_object* v_messages_2497_; lean_object* v_infoState_2498_; lean_object* v_snapshotTasks_2499_; lean_object* v___x_2501_; uint8_t v_isShared_2502_; uint8_t v_isSharedCheck_2524_; 
v___x_2490_ = lean_st_ref_take(v___y_2483_);
v_env_2491_ = lean_ctor_get(v___x_2490_, 0);
v_nextMacroScope_2492_ = lean_ctor_get(v___x_2490_, 1);
v_ngen_2493_ = lean_ctor_get(v___x_2490_, 2);
v_auxDeclNGen_2494_ = lean_ctor_get(v___x_2490_, 3);
v_traceState_2495_ = lean_ctor_get(v___x_2490_, 4);
v_recordedDeps_2496_ = lean_ctor_get(v___x_2490_, 6);
v_messages_2497_ = lean_ctor_get(v___x_2490_, 7);
v_infoState_2498_ = lean_ctor_get(v___x_2490_, 8);
v_snapshotTasks_2499_ = lean_ctor_get(v___x_2490_, 9);
v_isSharedCheck_2524_ = !lean_is_exclusive(v___x_2490_);
if (v_isSharedCheck_2524_ == 0)
{
lean_object* v_unused_2525_; 
v_unused_2525_ = lean_ctor_get(v___x_2490_, 5);
lean_dec(v_unused_2525_);
v___x_2501_ = v___x_2490_;
v_isShared_2502_ = v_isSharedCheck_2524_;
goto v_resetjp_2500_;
}
else
{
lean_inc(v_snapshotTasks_2499_);
lean_inc(v_infoState_2498_);
lean_inc(v_messages_2497_);
lean_inc(v_recordedDeps_2496_);
lean_inc(v_traceState_2495_);
lean_inc(v_auxDeclNGen_2494_);
lean_inc(v_ngen_2493_);
lean_inc(v_nextMacroScope_2492_);
lean_inc(v_env_2491_);
lean_dec(v___x_2490_);
v___x_2501_ = lean_box(0);
v_isShared_2502_ = v_isSharedCheck_2524_;
goto v_resetjp_2500_;
}
v_resetjp_2500_:
{
lean_object* v___x_2503_; lean_object* v___x_2505_; 
v___x_2503_ = l_Lean_Environment_setExporting(v_env_2491_, v_isExporting_2484_);
if (v_isShared_2502_ == 0)
{
lean_ctor_set(v___x_2501_, 5, v___x_2485_);
lean_ctor_set(v___x_2501_, 0, v___x_2503_);
v___x_2505_ = v___x_2501_;
goto v_reusejp_2504_;
}
else
{
lean_object* v_reuseFailAlloc_2523_; 
v_reuseFailAlloc_2523_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_2523_, 0, v___x_2503_);
lean_ctor_set(v_reuseFailAlloc_2523_, 1, v_nextMacroScope_2492_);
lean_ctor_set(v_reuseFailAlloc_2523_, 2, v_ngen_2493_);
lean_ctor_set(v_reuseFailAlloc_2523_, 3, v_auxDeclNGen_2494_);
lean_ctor_set(v_reuseFailAlloc_2523_, 4, v_traceState_2495_);
lean_ctor_set(v_reuseFailAlloc_2523_, 5, v___x_2485_);
lean_ctor_set(v_reuseFailAlloc_2523_, 6, v_recordedDeps_2496_);
lean_ctor_set(v_reuseFailAlloc_2523_, 7, v_messages_2497_);
lean_ctor_set(v_reuseFailAlloc_2523_, 8, v_infoState_2498_);
lean_ctor_set(v_reuseFailAlloc_2523_, 9, v_snapshotTasks_2499_);
v___x_2505_ = v_reuseFailAlloc_2523_;
goto v_reusejp_2504_;
}
v_reusejp_2504_:
{
lean_object* v___x_2506_; lean_object* v___x_2507_; lean_object* v_mctx_2508_; lean_object* v_zetaDeltaFVarIds_2509_; lean_object* v_postponed_2510_; lean_object* v_diag_2511_; lean_object* v___x_2513_; uint8_t v_isShared_2514_; uint8_t v_isSharedCheck_2521_; 
v___x_2506_ = lean_st_ref_put(v___y_2483_, v___x_2505_);
v___x_2507_ = lean_st_ref_take(v___y_2486_);
v_mctx_2508_ = lean_ctor_get(v___x_2507_, 0);
v_zetaDeltaFVarIds_2509_ = lean_ctor_get(v___x_2507_, 2);
v_postponed_2510_ = lean_ctor_get(v___x_2507_, 3);
v_diag_2511_ = lean_ctor_get(v___x_2507_, 4);
v_isSharedCheck_2521_ = !lean_is_exclusive(v___x_2507_);
if (v_isSharedCheck_2521_ == 0)
{
lean_object* v_unused_2522_; 
v_unused_2522_ = lean_ctor_get(v___x_2507_, 1);
lean_dec(v_unused_2522_);
v___x_2513_ = v___x_2507_;
v_isShared_2514_ = v_isSharedCheck_2521_;
goto v_resetjp_2512_;
}
else
{
lean_inc(v_diag_2511_);
lean_inc(v_postponed_2510_);
lean_inc(v_zetaDeltaFVarIds_2509_);
lean_inc(v_mctx_2508_);
lean_dec(v___x_2507_);
v___x_2513_ = lean_box(0);
v_isShared_2514_ = v_isSharedCheck_2521_;
goto v_resetjp_2512_;
}
v_resetjp_2512_:
{
lean_object* v___x_2515_; lean_object* v___x_2517_; 
v___x_2515_ = lean_box(0);
if (v_isShared_2514_ == 0)
{
lean_ctor_set(v___x_2513_, 1, v___x_2487_);
v___x_2517_ = v___x_2513_;
goto v_reusejp_2516_;
}
else
{
lean_object* v_reuseFailAlloc_2520_; 
v_reuseFailAlloc_2520_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2520_, 0, v_mctx_2508_);
lean_ctor_set(v_reuseFailAlloc_2520_, 1, v___x_2487_);
lean_ctor_set(v_reuseFailAlloc_2520_, 2, v_zetaDeltaFVarIds_2509_);
lean_ctor_set(v_reuseFailAlloc_2520_, 3, v_postponed_2510_);
lean_ctor_set(v_reuseFailAlloc_2520_, 4, v_diag_2511_);
v___x_2517_ = v_reuseFailAlloc_2520_;
goto v_reusejp_2516_;
}
v_reusejp_2516_:
{
lean_object* v___x_2518_; lean_object* v___x_2519_; 
v___x_2518_ = lean_st_ref_put(v___y_2486_, v___x_2517_);
v___x_2519_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2519_, 0, v___x_2515_);
return v___x_2519_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Elab_ComputedFields_overrideConstructors_spec__1_spec__1___redArg___lam__0___boxed(lean_object* v___y_2526_, lean_object* v_isExporting_2527_, lean_object* v___x_2528_, lean_object* v___y_2529_, lean_object* v___x_2530_, lean_object* v_a_x3f_2531_, lean_object* v___y_2532_){
_start:
{
uint8_t v_isExporting_boxed_2533_; lean_object* v_res_2534_; 
v_isExporting_boxed_2533_ = lean_unbox(v_isExporting_2527_);
v_res_2534_ = l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Elab_ComputedFields_overrideConstructors_spec__1_spec__1___redArg___lam__0(v___y_2526_, v_isExporting_boxed_2533_, v___x_2528_, v___y_2529_, v___x_2530_, v_a_x3f_2531_);
lean_dec(v_a_x3f_2531_);
lean_dec(v___y_2529_);
lean_dec(v___y_2526_);
return v_res_2534_;
}
}
LEAN_EXPORT lean_object* l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Elab_ComputedFields_overrideConstructors_spec__1_spec__1___redArg(lean_object* v_x_2535_, uint8_t v_isExporting_2536_, lean_object* v___y_2537_, lean_object* v___y_2538_, lean_object* v___y_2539_, lean_object* v___y_2540_, lean_object* v___y_2541_){
_start:
{
lean_object* v___x_2543_; lean_object* v_env_2544_; lean_object* v___x_2545_; uint8_t v_isModule_2546_; 
v___x_2543_ = lean_st_ref_get(v___y_2541_);
v_env_2544_ = lean_ctor_get(v___x_2543_, 0);
lean_inc_ref(v_env_2544_);
lean_dec(v___x_2543_);
v___x_2545_ = l_Lean_Environment_header(v_env_2544_);
v_isModule_2546_ = lean_ctor_get_uint8(v___x_2545_, sizeof(void*)*8 + 4);
lean_dec_ref(v___x_2545_);
if (v_isModule_2546_ == 0)
{
lean_object* v___x_2547_; 
lean_dec_ref(v_env_2544_);
lean_inc(v___y_2541_);
lean_inc_ref(v___y_2540_);
lean_inc(v___y_2539_);
lean_inc_ref(v___y_2538_);
lean_inc_ref(v___y_2537_);
v___x_2547_ = lean_apply_6(v_x_2535_, v___y_2537_, v___y_2538_, v___y_2539_, v___y_2540_, v___y_2541_, lean_box(0));
return v___x_2547_;
}
else
{
uint8_t v_isExporting_2548_; 
v_isExporting_2548_ = lean_ctor_get_uint8(v_env_2544_, sizeof(void*)*13);
lean_dec_ref(v_env_2544_);
if (v_isExporting_2536_ == 0)
{
if (v_isExporting_2548_ == 0)
{
lean_object* v___x_2615_; 
lean_inc(v___y_2541_);
lean_inc_ref(v___y_2540_);
lean_inc(v___y_2539_);
lean_inc_ref(v___y_2538_);
lean_inc_ref(v___y_2537_);
v___x_2615_ = lean_apply_6(v_x_2535_, v___y_2537_, v___y_2538_, v___y_2539_, v___y_2540_, v___y_2541_, lean_box(0));
return v___x_2615_;
}
else
{
goto v___jp_2549_;
}
}
else
{
if (v_isExporting_2548_ == 0)
{
goto v___jp_2549_;
}
else
{
lean_object* v___x_2616_; 
lean_inc(v___y_2541_);
lean_inc_ref(v___y_2540_);
lean_inc(v___y_2539_);
lean_inc_ref(v___y_2538_);
lean_inc_ref(v___y_2537_);
v___x_2616_ = lean_apply_6(v_x_2535_, v___y_2537_, v___y_2538_, v___y_2539_, v___y_2540_, v___y_2541_, lean_box(0));
return v___x_2616_;
}
}
v___jp_2549_:
{
lean_object* v___x_2550_; lean_object* v_env_2551_; lean_object* v_nextMacroScope_2552_; lean_object* v_ngen_2553_; lean_object* v_auxDeclNGen_2554_; lean_object* v_traceState_2555_; lean_object* v_recordedDeps_2556_; lean_object* v_messages_2557_; lean_object* v_infoState_2558_; lean_object* v_snapshotTasks_2559_; lean_object* v___x_2561_; uint8_t v_isShared_2562_; uint8_t v_isSharedCheck_2613_; 
v___x_2550_ = lean_st_ref_take(v___y_2541_);
v_env_2551_ = lean_ctor_get(v___x_2550_, 0);
v_nextMacroScope_2552_ = lean_ctor_get(v___x_2550_, 1);
v_ngen_2553_ = lean_ctor_get(v___x_2550_, 2);
v_auxDeclNGen_2554_ = lean_ctor_get(v___x_2550_, 3);
v_traceState_2555_ = lean_ctor_get(v___x_2550_, 4);
v_recordedDeps_2556_ = lean_ctor_get(v___x_2550_, 6);
v_messages_2557_ = lean_ctor_get(v___x_2550_, 7);
v_infoState_2558_ = lean_ctor_get(v___x_2550_, 8);
v_snapshotTasks_2559_ = lean_ctor_get(v___x_2550_, 9);
v_isSharedCheck_2613_ = !lean_is_exclusive(v___x_2550_);
if (v_isSharedCheck_2613_ == 0)
{
lean_object* v_unused_2614_; 
v_unused_2614_ = lean_ctor_get(v___x_2550_, 5);
lean_dec(v_unused_2614_);
v___x_2561_ = v___x_2550_;
v_isShared_2562_ = v_isSharedCheck_2613_;
goto v_resetjp_2560_;
}
else
{
lean_inc(v_snapshotTasks_2559_);
lean_inc(v_infoState_2558_);
lean_inc(v_messages_2557_);
lean_inc(v_recordedDeps_2556_);
lean_inc(v_traceState_2555_);
lean_inc(v_auxDeclNGen_2554_);
lean_inc(v_ngen_2553_);
lean_inc(v_nextMacroScope_2552_);
lean_inc(v_env_2551_);
lean_dec(v___x_2550_);
v___x_2561_ = lean_box(0);
v_isShared_2562_ = v_isSharedCheck_2613_;
goto v_resetjp_2560_;
}
v_resetjp_2560_:
{
lean_object* v___x_2563_; lean_object* v___x_2564_; lean_object* v___x_2566_; 
v___x_2563_ = l_Lean_Environment_setExporting(v_env_2551_, v_isExporting_2536_);
v___x_2564_ = lean_obj_once(&l_Lean_setEnv___at___00Lean_setImplementedBy___at___00Lean_Elab_ComputedFields_overrideCasesOn_spec__6_spec__8___redArg___closed__1, &l_Lean_setEnv___at___00Lean_setImplementedBy___at___00Lean_Elab_ComputedFields_overrideCasesOn_spec__6_spec__8___redArg___closed__1_once, _init_l_Lean_setEnv___at___00Lean_setImplementedBy___at___00Lean_Elab_ComputedFields_overrideCasesOn_spec__6_spec__8___redArg___closed__1);
if (v_isShared_2562_ == 0)
{
lean_ctor_set(v___x_2561_, 5, v___x_2564_);
lean_ctor_set(v___x_2561_, 0, v___x_2563_);
v___x_2566_ = v___x_2561_;
goto v_reusejp_2565_;
}
else
{
lean_object* v_reuseFailAlloc_2612_; 
v_reuseFailAlloc_2612_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_2612_, 0, v___x_2563_);
lean_ctor_set(v_reuseFailAlloc_2612_, 1, v_nextMacroScope_2552_);
lean_ctor_set(v_reuseFailAlloc_2612_, 2, v_ngen_2553_);
lean_ctor_set(v_reuseFailAlloc_2612_, 3, v_auxDeclNGen_2554_);
lean_ctor_set(v_reuseFailAlloc_2612_, 4, v_traceState_2555_);
lean_ctor_set(v_reuseFailAlloc_2612_, 5, v___x_2564_);
lean_ctor_set(v_reuseFailAlloc_2612_, 6, v_recordedDeps_2556_);
lean_ctor_set(v_reuseFailAlloc_2612_, 7, v_messages_2557_);
lean_ctor_set(v_reuseFailAlloc_2612_, 8, v_infoState_2558_);
lean_ctor_set(v_reuseFailAlloc_2612_, 9, v_snapshotTasks_2559_);
v___x_2566_ = v_reuseFailAlloc_2612_;
goto v_reusejp_2565_;
}
v_reusejp_2565_:
{
lean_object* v___x_2567_; lean_object* v___x_2568_; lean_object* v_mctx_2569_; lean_object* v_zetaDeltaFVarIds_2570_; lean_object* v_postponed_2571_; lean_object* v_diag_2572_; lean_object* v___x_2574_; uint8_t v_isShared_2575_; uint8_t v_isSharedCheck_2610_; 
v___x_2567_ = lean_st_ref_put(v___y_2541_, v___x_2566_);
v___x_2568_ = lean_st_ref_take(v___y_2539_);
v_mctx_2569_ = lean_ctor_get(v___x_2568_, 0);
v_zetaDeltaFVarIds_2570_ = lean_ctor_get(v___x_2568_, 2);
v_postponed_2571_ = lean_ctor_get(v___x_2568_, 3);
v_diag_2572_ = lean_ctor_get(v___x_2568_, 4);
v_isSharedCheck_2610_ = !lean_is_exclusive(v___x_2568_);
if (v_isSharedCheck_2610_ == 0)
{
lean_object* v_unused_2611_; 
v_unused_2611_ = lean_ctor_get(v___x_2568_, 1);
lean_dec(v_unused_2611_);
v___x_2574_ = v___x_2568_;
v_isShared_2575_ = v_isSharedCheck_2610_;
goto v_resetjp_2573_;
}
else
{
lean_inc(v_diag_2572_);
lean_inc(v_postponed_2571_);
lean_inc(v_zetaDeltaFVarIds_2570_);
lean_inc(v_mctx_2569_);
lean_dec(v___x_2568_);
v___x_2574_ = lean_box(0);
v_isShared_2575_ = v_isSharedCheck_2610_;
goto v_resetjp_2573_;
}
v_resetjp_2573_:
{
lean_object* v___x_2576_; lean_object* v___x_2578_; 
v___x_2576_ = lean_obj_once(&l_Lean_setEnv___at___00Lean_setImplementedBy___at___00Lean_Elab_ComputedFields_overrideCasesOn_spec__6_spec__8___redArg___closed__7, &l_Lean_setEnv___at___00Lean_setImplementedBy___at___00Lean_Elab_ComputedFields_overrideCasesOn_spec__6_spec__8___redArg___closed__7_once, _init_l_Lean_setEnv___at___00Lean_setImplementedBy___at___00Lean_Elab_ComputedFields_overrideCasesOn_spec__6_spec__8___redArg___closed__7);
if (v_isShared_2575_ == 0)
{
lean_ctor_set(v___x_2574_, 1, v___x_2576_);
v___x_2578_ = v___x_2574_;
goto v_reusejp_2577_;
}
else
{
lean_object* v_reuseFailAlloc_2609_; 
v_reuseFailAlloc_2609_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2609_, 0, v_mctx_2569_);
lean_ctor_set(v_reuseFailAlloc_2609_, 1, v___x_2576_);
lean_ctor_set(v_reuseFailAlloc_2609_, 2, v_zetaDeltaFVarIds_2570_);
lean_ctor_set(v_reuseFailAlloc_2609_, 3, v_postponed_2571_);
lean_ctor_set(v_reuseFailAlloc_2609_, 4, v_diag_2572_);
v___x_2578_ = v_reuseFailAlloc_2609_;
goto v_reusejp_2577_;
}
v_reusejp_2577_:
{
lean_object* v___x_2579_; lean_object* v_r_2580_; 
v___x_2579_ = lean_st_ref_put(v___y_2539_, v___x_2578_);
lean_inc(v___y_2541_);
lean_inc_ref(v___y_2540_);
lean_inc(v___y_2539_);
lean_inc_ref(v___y_2538_);
lean_inc_ref(v___y_2537_);
v_r_2580_ = lean_apply_6(v_x_2535_, v___y_2537_, v___y_2538_, v___y_2539_, v___y_2540_, v___y_2541_, lean_box(0));
if (lean_obj_tag(v_r_2580_) == 0)
{
lean_object* v_a_2581_; lean_object* v___x_2583_; uint8_t v_isShared_2584_; uint8_t v_isSharedCheck_2597_; 
v_a_2581_ = lean_ctor_get(v_r_2580_, 0);
v_isSharedCheck_2597_ = !lean_is_exclusive(v_r_2580_);
if (v_isSharedCheck_2597_ == 0)
{
v___x_2583_ = v_r_2580_;
v_isShared_2584_ = v_isSharedCheck_2597_;
goto v_resetjp_2582_;
}
else
{
lean_inc(v_a_2581_);
lean_dec(v_r_2580_);
v___x_2583_ = lean_box(0);
v_isShared_2584_ = v_isSharedCheck_2597_;
goto v_resetjp_2582_;
}
v_resetjp_2582_:
{
lean_object* v___x_2586_; 
lean_inc(v_a_2581_);
if (v_isShared_2584_ == 0)
{
lean_ctor_set_tag(v___x_2583_, 1);
v___x_2586_ = v___x_2583_;
goto v_reusejp_2585_;
}
else
{
lean_object* v_reuseFailAlloc_2596_; 
v_reuseFailAlloc_2596_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2596_, 0, v_a_2581_);
v___x_2586_ = v_reuseFailAlloc_2596_;
goto v_reusejp_2585_;
}
v_reusejp_2585_:
{
lean_object* v___x_2587_; lean_object* v___x_2589_; uint8_t v_isShared_2590_; uint8_t v_isSharedCheck_2594_; 
v___x_2587_ = l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Elab_ComputedFields_overrideConstructors_spec__1_spec__1___redArg___lam__0(v___y_2541_, v_isExporting_2548_, v___x_2564_, v___y_2539_, v___x_2576_, v___x_2586_);
lean_dec_ref(v___x_2586_);
v_isSharedCheck_2594_ = !lean_is_exclusive(v___x_2587_);
if (v_isSharedCheck_2594_ == 0)
{
lean_object* v_unused_2595_; 
v_unused_2595_ = lean_ctor_get(v___x_2587_, 0);
lean_dec(v_unused_2595_);
v___x_2589_ = v___x_2587_;
v_isShared_2590_ = v_isSharedCheck_2594_;
goto v_resetjp_2588_;
}
else
{
lean_dec(v___x_2587_);
v___x_2589_ = lean_box(0);
v_isShared_2590_ = v_isSharedCheck_2594_;
goto v_resetjp_2588_;
}
v_resetjp_2588_:
{
lean_object* v___x_2592_; 
if (v_isShared_2590_ == 0)
{
lean_ctor_set(v___x_2589_, 0, v_a_2581_);
v___x_2592_ = v___x_2589_;
goto v_reusejp_2591_;
}
else
{
lean_object* v_reuseFailAlloc_2593_; 
v_reuseFailAlloc_2593_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2593_, 0, v_a_2581_);
v___x_2592_ = v_reuseFailAlloc_2593_;
goto v_reusejp_2591_;
}
v_reusejp_2591_:
{
return v___x_2592_;
}
}
}
}
}
else
{
lean_object* v_a_2598_; lean_object* v___x_2599_; lean_object* v___x_2600_; lean_object* v___x_2602_; uint8_t v_isShared_2603_; uint8_t v_isSharedCheck_2607_; 
v_a_2598_ = lean_ctor_get(v_r_2580_, 0);
lean_inc(v_a_2598_);
lean_dec_ref_known(v_r_2580_, 1);
v___x_2599_ = lean_box(0);
v___x_2600_ = l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Elab_ComputedFields_overrideConstructors_spec__1_spec__1___redArg___lam__0(v___y_2541_, v_isExporting_2548_, v___x_2564_, v___y_2539_, v___x_2576_, v___x_2599_);
v_isSharedCheck_2607_ = !lean_is_exclusive(v___x_2600_);
if (v_isSharedCheck_2607_ == 0)
{
lean_object* v_unused_2608_; 
v_unused_2608_ = lean_ctor_get(v___x_2600_, 0);
lean_dec(v_unused_2608_);
v___x_2602_ = v___x_2600_;
v_isShared_2603_ = v_isSharedCheck_2607_;
goto v_resetjp_2601_;
}
else
{
lean_dec(v___x_2600_);
v___x_2602_ = lean_box(0);
v_isShared_2603_ = v_isSharedCheck_2607_;
goto v_resetjp_2601_;
}
v_resetjp_2601_:
{
lean_object* v___x_2605_; 
if (v_isShared_2603_ == 0)
{
lean_ctor_set_tag(v___x_2602_, 1);
lean_ctor_set(v___x_2602_, 0, v_a_2598_);
v___x_2605_ = v___x_2602_;
goto v_reusejp_2604_;
}
else
{
lean_object* v_reuseFailAlloc_2606_; 
v_reuseFailAlloc_2606_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2606_, 0, v_a_2598_);
v___x_2605_ = v_reuseFailAlloc_2606_;
goto v_reusejp_2604_;
}
v_reusejp_2604_:
{
return v___x_2605_;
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
LEAN_EXPORT lean_object* l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Elab_ComputedFields_overrideConstructors_spec__1_spec__1___redArg___boxed(lean_object* v_x_2617_, lean_object* v_isExporting_2618_, lean_object* v___y_2619_, lean_object* v___y_2620_, lean_object* v___y_2621_, lean_object* v___y_2622_, lean_object* v___y_2623_, lean_object* v___y_2624_){
_start:
{
uint8_t v_isExporting_boxed_2625_; lean_object* v_res_2626_; 
v_isExporting_boxed_2625_ = lean_unbox(v_isExporting_2618_);
v_res_2626_ = l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Elab_ComputedFields_overrideConstructors_spec__1_spec__1___redArg(v_x_2617_, v_isExporting_boxed_2625_, v___y_2619_, v___y_2620_, v___y_2621_, v___y_2622_, v___y_2623_);
lean_dec(v___y_2623_);
lean_dec_ref(v___y_2622_);
lean_dec(v___y_2621_);
lean_dec_ref(v___y_2620_);
lean_dec_ref(v___y_2619_);
return v_res_2626_;
}
}
LEAN_EXPORT lean_object* l_Lean_withoutExporting___at___00Lean_Elab_ComputedFields_overrideConstructors_spec__1___redArg(lean_object* v_x_2627_, uint8_t v_when_2628_, lean_object* v___y_2629_, lean_object* v___y_2630_, lean_object* v___y_2631_, lean_object* v___y_2632_, lean_object* v___y_2633_){
_start:
{
if (v_when_2628_ == 0)
{
lean_object* v___x_2635_; 
lean_inc(v___y_2633_);
lean_inc_ref(v___y_2632_);
lean_inc(v___y_2631_);
lean_inc_ref(v___y_2630_);
lean_inc_ref(v___y_2629_);
v___x_2635_ = lean_apply_6(v_x_2627_, v___y_2629_, v___y_2630_, v___y_2631_, v___y_2632_, v___y_2633_, lean_box(0));
return v___x_2635_;
}
else
{
uint8_t v___x_2636_; lean_object* v___x_2637_; 
v___x_2636_ = 0;
v___x_2637_ = l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Elab_ComputedFields_overrideConstructors_spec__1_spec__1___redArg(v_x_2627_, v___x_2636_, v___y_2629_, v___y_2630_, v___y_2631_, v___y_2632_, v___y_2633_);
return v___x_2637_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_withoutExporting___at___00Lean_Elab_ComputedFields_overrideConstructors_spec__1___redArg___boxed(lean_object* v_x_2638_, lean_object* v_when_2639_, lean_object* v___y_2640_, lean_object* v___y_2641_, lean_object* v___y_2642_, lean_object* v___y_2643_, lean_object* v___y_2644_, lean_object* v___y_2645_){
_start:
{
uint8_t v_when_boxed_2646_; lean_object* v_res_2647_; 
v_when_boxed_2646_ = lean_unbox(v_when_2639_);
v_res_2647_ = l_Lean_withoutExporting___at___00Lean_Elab_ComputedFields_overrideConstructors_spec__1___redArg(v_x_2638_, v_when_boxed_2646_, v___y_2640_, v___y_2641_, v___y_2642_, v___y_2643_, v___y_2644_);
lean_dec(v___y_2644_);
lean_dec_ref(v___y_2643_);
lean_dec(v___y_2642_);
lean_dec_ref(v___y_2641_);
lean_dec_ref(v___y_2640_);
return v_res_2647_;
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00Lean_Elab_ComputedFields_overrideConstructors_spec__2___redArg___lam__1(lean_object* v_params_2648_, lean_object* v___x_2649_, lean_object* v_head_2650_, lean_object* v_compFields_2651_, lean_object* v_lparams_2652_, lean_object* v_levelParams_2653_, lean_object* v___x_2654_, lean_object* v_fields_2655_, lean_object* v_retTy_2656_, lean_object* v___y_2657_, lean_object* v___y_2658_, lean_object* v___y_2659_, lean_object* v___y_2660_, lean_object* v___y_2661_){
_start:
{
lean_object* v___x_2663_; lean_object* v___x_2664_; lean_object* v___f_2665_; uint8_t v___x_2666_; lean_object* v___x_2667_; 
lean_inc_ref(v_params_2648_);
v___x_2663_ = l_Array_append___redArg(v_params_2648_, v_fields_2655_);
lean_inc_ref(v___x_2649_);
v___x_2664_ = l_Lean_mkAppN(v___x_2649_, v___x_2663_);
lean_inc(v_head_2650_);
v___f_2665_ = lean_alloc_closure((void*)(l_List_forIn_x27_loop___at___00Lean_Elab_ComputedFields_overrideConstructors_spec__2___redArg___lam__0___boxed), 9, 3);
lean_closure_set(v___f_2665_, 0, v_head_2650_);
lean_closure_set(v___f_2665_, 1, v_compFields_2651_);
lean_closure_set(v___f_2665_, 2, v___x_2664_);
v___x_2666_ = 1;
v___x_2667_ = l_Lean_withoutExporting___at___00Lean_Elab_ComputedFields_overrideConstructors_spec__1___redArg(v___f_2665_, v___x_2666_, v___y_2657_, v___y_2658_, v___y_2659_, v___y_2660_, v___y_2661_);
if (lean_obj_tag(v___x_2667_) == 0)
{
lean_object* v_a_2668_; lean_object* v___x_2669_; 
v_a_2668_ = lean_ctor_get(v___x_2667_, 0);
lean_inc(v_a_2668_);
lean_dec_ref_known(v___x_2667_, 1);
v___x_2669_ = lean_infer_type(v___x_2649_, v___y_2658_, v___y_2659_, v___y_2660_, v___y_2661_);
if (lean_obj_tag(v___x_2669_) == 0)
{
lean_object* v_a_2670_; lean_object* v___x_2671_; lean_object* v___x_2672_; lean_object* v___x_2673_; lean_object* v___x_2674_; lean_object* v___x_2675_; lean_object* v___x_2676_; lean_object* v___x_2677_; 
v_a_2670_ = lean_ctor_get(v___x_2669_, 0);
lean_inc(v_a_2670_);
lean_dec_ref_known(v___x_2669_, 1);
v___x_2671_ = ((lean_object*)(l_List_mapM_loop___at___00Lean_Elab_ComputedFields_mkImplType_spec__1___closed__1));
lean_inc(v_head_2650_);
v___x_2672_ = l_Lean_Name_append(v_head_2650_, v___x_2671_);
v___x_2673_ = l_Lean_mkConst(v___x_2672_, v_lparams_2652_);
v___x_2674_ = l_Array_append___redArg(v_params_2648_, v_a_2668_);
lean_dec(v_a_2668_);
v___x_2675_ = l_Array_append___redArg(v___x_2674_, v_fields_2655_);
v___x_2676_ = l_Lean_mkAppN(v___x_2673_, v___x_2675_);
lean_dec_ref(v___x_2675_);
v___x_2677_ = l_Lean_Elab_ComputedFields_mkUnsafeCastTo(v_retTy_2656_, v___x_2676_, v___y_2658_, v___y_2659_, v___y_2660_, v___y_2661_);
if (lean_obj_tag(v___x_2677_) == 0)
{
lean_object* v_a_2678_; uint8_t v___x_2679_; uint8_t v___x_2680_; lean_object* v___x_2681_; 
v_a_2678_ = lean_ctor_get(v___x_2677_, 0);
lean_inc(v_a_2678_);
lean_dec_ref_known(v___x_2677_, 1);
v___x_2679_ = 0;
v___x_2680_ = 1;
v___x_2681_ = l_Lean_Meta_mkLambdaFVars(v___x_2663_, v_a_2678_, v___x_2679_, v___x_2666_, v___x_2679_, v___x_2666_, v___x_2680_, v___y_2658_, v___y_2659_, v___y_2660_, v___y_2661_);
lean_dec_ref(v___x_2663_);
if (lean_obj_tag(v___x_2681_) == 0)
{
lean_object* v_a_2682_; lean_object* v___x_2683_; lean_object* v___x_2684_; lean_object* v___x_2685_; lean_object* v___x_2686_; uint8_t v___x_2687_; lean_object* v___x_2688_; lean_object* v___x_2689_; lean_object* v___x_2690_; lean_object* v___x_2691_; lean_object* v___x_2692_; 
v_a_2682_ = lean_ctor_get(v___x_2681_, 0);
lean_inc(v_a_2682_);
lean_dec_ref_known(v___x_2681_, 1);
v___x_2683_ = ((lean_object*)(l_Lean_Elab_ComputedFields_overrideCasesOn___closed__1));
lean_inc(v_head_2650_);
v___x_2684_ = l_Lean_Name_append(v_head_2650_, v___x_2683_);
lean_inc_n(v___x_2684_, 2);
v___x_2685_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_2685_, 0, v___x_2684_);
lean_ctor_set(v___x_2685_, 1, v_levelParams_2653_);
lean_ctor_set(v___x_2685_, 2, v_a_2670_);
v___x_2686_ = lean_box(0);
v___x_2687_ = 0;
v___x_2688_ = lean_box(0);
v___x_2689_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2689_, 0, v___x_2684_);
lean_ctor_set(v___x_2689_, 1, v___x_2688_);
v___x_2690_ = lean_alloc_ctor(0, 4, 1);
lean_ctor_set(v___x_2690_, 0, v___x_2685_);
lean_ctor_set(v___x_2690_, 1, v_a_2682_);
lean_ctor_set(v___x_2690_, 2, v___x_2686_);
lean_ctor_set(v___x_2690_, 3, v___x_2689_);
lean_ctor_set_uint8(v___x_2690_, sizeof(void*)*4, v___x_2687_);
v___x_2691_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2691_, 0, v___x_2690_);
v___x_2692_ = l_Lean_addDecl(v___x_2691_, v___x_2679_, v___y_2660_, v___y_2661_);
if (lean_obj_tag(v___x_2692_) == 0)
{
lean_object* v___x_2693_; 
lean_dec_ref_known(v___x_2692_, 1);
lean_inc(v___x_2684_);
lean_inc(v_head_2650_);
v___x_2693_ = l_Lean_setImplementedBy___at___00Lean_Elab_ComputedFields_overrideCasesOn_spec__6(v_head_2650_, v___x_2684_, v___y_2657_, v___y_2658_, v___y_2659_, v___y_2660_, v___y_2661_);
if (lean_obj_tag(v___x_2693_) == 0)
{
lean_object* v___x_2694_; 
lean_dec_ref_known(v___x_2693_, 1);
v___x_2694_ = l_Lean_Elab_ComputedFields_isScalarField(v_head_2650_, v___y_2660_, v___y_2661_);
if (lean_obj_tag(v___x_2694_) == 0)
{
lean_object* v_a_2695_; lean_object* v___x_2697_; uint8_t v_isShared_2698_; uint8_t v_isSharedCheck_2705_; 
v_a_2695_ = lean_ctor_get(v___x_2694_, 0);
v_isSharedCheck_2705_ = !lean_is_exclusive(v___x_2694_);
if (v_isSharedCheck_2705_ == 0)
{
v___x_2697_ = v___x_2694_;
v_isShared_2698_ = v_isSharedCheck_2705_;
goto v_resetjp_2696_;
}
else
{
lean_inc(v_a_2695_);
lean_dec(v___x_2694_);
v___x_2697_ = lean_box(0);
v_isShared_2698_ = v_isSharedCheck_2705_;
goto v_resetjp_2696_;
}
v_resetjp_2696_:
{
uint8_t v___x_2699_; 
v___x_2699_ = lean_unbox(v_a_2695_);
lean_dec(v_a_2695_);
if (v___x_2699_ == 0)
{
lean_object* v___x_2701_; 
lean_dec(v___x_2684_);
if (v_isShared_2698_ == 0)
{
lean_ctor_set(v___x_2697_, 0, v___x_2654_);
v___x_2701_ = v___x_2697_;
goto v_reusejp_2700_;
}
else
{
lean_object* v_reuseFailAlloc_2702_; 
v_reuseFailAlloc_2702_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2702_, 0, v___x_2654_);
v___x_2701_ = v_reuseFailAlloc_2702_;
goto v_reusejp_2700_;
}
v_reusejp_2700_:
{
return v___x_2701_;
}
}
else
{
uint8_t v___x_2703_; lean_object* v___x_2704_; 
lean_del_object(v___x_2697_);
v___x_2703_ = 0;
v___x_2704_ = l_Lean_Meta_setInlineAttribute(v___x_2684_, v___x_2703_, v___y_2658_, v___y_2659_, v___y_2660_, v___y_2661_);
return v___x_2704_;
}
}
}
else
{
lean_object* v_a_2706_; lean_object* v___x_2708_; uint8_t v_isShared_2709_; uint8_t v_isSharedCheck_2713_; 
lean_dec(v___x_2684_);
v_a_2706_ = lean_ctor_get(v___x_2694_, 0);
v_isSharedCheck_2713_ = !lean_is_exclusive(v___x_2694_);
if (v_isSharedCheck_2713_ == 0)
{
v___x_2708_ = v___x_2694_;
v_isShared_2709_ = v_isSharedCheck_2713_;
goto v_resetjp_2707_;
}
else
{
lean_inc(v_a_2706_);
lean_dec(v___x_2694_);
v___x_2708_ = lean_box(0);
v_isShared_2709_ = v_isSharedCheck_2713_;
goto v_resetjp_2707_;
}
v_resetjp_2707_:
{
lean_object* v___x_2711_; 
if (v_isShared_2709_ == 0)
{
v___x_2711_ = v___x_2708_;
goto v_reusejp_2710_;
}
else
{
lean_object* v_reuseFailAlloc_2712_; 
v_reuseFailAlloc_2712_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2712_, 0, v_a_2706_);
v___x_2711_ = v_reuseFailAlloc_2712_;
goto v_reusejp_2710_;
}
v_reusejp_2710_:
{
return v___x_2711_;
}
}
}
}
else
{
lean_dec(v___x_2684_);
lean_dec(v_head_2650_);
return v___x_2693_;
}
}
else
{
lean_dec(v___x_2684_);
lean_dec(v_head_2650_);
return v___x_2692_;
}
}
else
{
lean_object* v_a_2714_; lean_object* v___x_2716_; uint8_t v_isShared_2717_; uint8_t v_isSharedCheck_2721_; 
lean_dec(v_a_2670_);
lean_dec(v_levelParams_2653_);
lean_dec(v_head_2650_);
v_a_2714_ = lean_ctor_get(v___x_2681_, 0);
v_isSharedCheck_2721_ = !lean_is_exclusive(v___x_2681_);
if (v_isSharedCheck_2721_ == 0)
{
v___x_2716_ = v___x_2681_;
v_isShared_2717_ = v_isSharedCheck_2721_;
goto v_resetjp_2715_;
}
else
{
lean_inc(v_a_2714_);
lean_dec(v___x_2681_);
v___x_2716_ = lean_box(0);
v_isShared_2717_ = v_isSharedCheck_2721_;
goto v_resetjp_2715_;
}
v_resetjp_2715_:
{
lean_object* v___x_2719_; 
if (v_isShared_2717_ == 0)
{
v___x_2719_ = v___x_2716_;
goto v_reusejp_2718_;
}
else
{
lean_object* v_reuseFailAlloc_2720_; 
v_reuseFailAlloc_2720_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2720_, 0, v_a_2714_);
v___x_2719_ = v_reuseFailAlloc_2720_;
goto v_reusejp_2718_;
}
v_reusejp_2718_:
{
return v___x_2719_;
}
}
}
}
else
{
lean_object* v_a_2722_; lean_object* v___x_2724_; uint8_t v_isShared_2725_; uint8_t v_isSharedCheck_2729_; 
lean_dec(v_a_2670_);
lean_dec_ref(v___x_2663_);
lean_dec(v_levelParams_2653_);
lean_dec(v_head_2650_);
v_a_2722_ = lean_ctor_get(v___x_2677_, 0);
v_isSharedCheck_2729_ = !lean_is_exclusive(v___x_2677_);
if (v_isSharedCheck_2729_ == 0)
{
v___x_2724_ = v___x_2677_;
v_isShared_2725_ = v_isSharedCheck_2729_;
goto v_resetjp_2723_;
}
else
{
lean_inc(v_a_2722_);
lean_dec(v___x_2677_);
v___x_2724_ = lean_box(0);
v_isShared_2725_ = v_isSharedCheck_2729_;
goto v_resetjp_2723_;
}
v_resetjp_2723_:
{
lean_object* v___x_2727_; 
if (v_isShared_2725_ == 0)
{
v___x_2727_ = v___x_2724_;
goto v_reusejp_2726_;
}
else
{
lean_object* v_reuseFailAlloc_2728_; 
v_reuseFailAlloc_2728_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2728_, 0, v_a_2722_);
v___x_2727_ = v_reuseFailAlloc_2728_;
goto v_reusejp_2726_;
}
v_reusejp_2726_:
{
return v___x_2727_;
}
}
}
}
else
{
lean_object* v_a_2730_; lean_object* v___x_2732_; uint8_t v_isShared_2733_; uint8_t v_isSharedCheck_2737_; 
lean_dec(v_a_2668_);
lean_dec_ref(v___x_2663_);
lean_dec_ref(v_retTy_2656_);
lean_dec(v_levelParams_2653_);
lean_dec(v_lparams_2652_);
lean_dec(v_head_2650_);
lean_dec_ref(v_params_2648_);
v_a_2730_ = lean_ctor_get(v___x_2669_, 0);
v_isSharedCheck_2737_ = !lean_is_exclusive(v___x_2669_);
if (v_isSharedCheck_2737_ == 0)
{
v___x_2732_ = v___x_2669_;
v_isShared_2733_ = v_isSharedCheck_2737_;
goto v_resetjp_2731_;
}
else
{
lean_inc(v_a_2730_);
lean_dec(v___x_2669_);
v___x_2732_ = lean_box(0);
v_isShared_2733_ = v_isSharedCheck_2737_;
goto v_resetjp_2731_;
}
v_resetjp_2731_:
{
lean_object* v___x_2735_; 
if (v_isShared_2733_ == 0)
{
v___x_2735_ = v___x_2732_;
goto v_reusejp_2734_;
}
else
{
lean_object* v_reuseFailAlloc_2736_; 
v_reuseFailAlloc_2736_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2736_, 0, v_a_2730_);
v___x_2735_ = v_reuseFailAlloc_2736_;
goto v_reusejp_2734_;
}
v_reusejp_2734_:
{
return v___x_2735_;
}
}
}
}
else
{
lean_object* v_a_2738_; lean_object* v___x_2740_; uint8_t v_isShared_2741_; uint8_t v_isSharedCheck_2745_; 
lean_dec_ref(v___x_2663_);
lean_dec_ref(v_retTy_2656_);
lean_dec(v_levelParams_2653_);
lean_dec(v_lparams_2652_);
lean_dec(v_head_2650_);
lean_dec_ref(v___x_2649_);
lean_dec_ref(v_params_2648_);
v_a_2738_ = lean_ctor_get(v___x_2667_, 0);
v_isSharedCheck_2745_ = !lean_is_exclusive(v___x_2667_);
if (v_isSharedCheck_2745_ == 0)
{
v___x_2740_ = v___x_2667_;
v_isShared_2741_ = v_isSharedCheck_2745_;
goto v_resetjp_2739_;
}
else
{
lean_inc(v_a_2738_);
lean_dec(v___x_2667_);
v___x_2740_ = lean_box(0);
v_isShared_2741_ = v_isSharedCheck_2745_;
goto v_resetjp_2739_;
}
v_resetjp_2739_:
{
lean_object* v___x_2743_; 
if (v_isShared_2741_ == 0)
{
v___x_2743_ = v___x_2740_;
goto v_reusejp_2742_;
}
else
{
lean_object* v_reuseFailAlloc_2744_; 
v_reuseFailAlloc_2744_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2744_, 0, v_a_2738_);
v___x_2743_ = v_reuseFailAlloc_2744_;
goto v_reusejp_2742_;
}
v_reusejp_2742_:
{
return v___x_2743_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00Lean_Elab_ComputedFields_overrideConstructors_spec__2___redArg___lam__1___boxed(lean_object* v_params_2746_, lean_object* v___x_2747_, lean_object* v_head_2748_, lean_object* v_compFields_2749_, lean_object* v_lparams_2750_, lean_object* v_levelParams_2751_, lean_object* v___x_2752_, lean_object* v_fields_2753_, lean_object* v_retTy_2754_, lean_object* v___y_2755_, lean_object* v___y_2756_, lean_object* v___y_2757_, lean_object* v___y_2758_, lean_object* v___y_2759_, lean_object* v___y_2760_){
_start:
{
lean_object* v_res_2761_; 
v_res_2761_ = l_List_forIn_x27_loop___at___00Lean_Elab_ComputedFields_overrideConstructors_spec__2___redArg___lam__1(v_params_2746_, v___x_2747_, v_head_2748_, v_compFields_2749_, v_lparams_2750_, v_levelParams_2751_, v___x_2752_, v_fields_2753_, v_retTy_2754_, v___y_2755_, v___y_2756_, v___y_2757_, v___y_2758_, v___y_2759_);
lean_dec(v___y_2759_);
lean_dec_ref(v___y_2758_);
lean_dec(v___y_2757_);
lean_dec_ref(v___y_2756_);
lean_dec_ref(v___y_2755_);
lean_dec_ref(v_fields_2753_);
return v_res_2761_;
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00Lean_Elab_ComputedFields_overrideConstructors_spec__2___redArg(lean_object* v_lparams_2762_, lean_object* v_params_2763_, lean_object* v_compFields_2764_, lean_object* v_levelParams_2765_, lean_object* v_as_x27_2766_, lean_object* v_b_2767_, lean_object* v___y_2768_, lean_object* v___y_2769_, lean_object* v___y_2770_, lean_object* v___y_2771_, lean_object* v___y_2772_){
_start:
{
if (lean_obj_tag(v_as_x27_2766_) == 0)
{
lean_object* v___x_2774_; 
lean_dec(v_levelParams_2765_);
lean_dec_ref(v_compFields_2764_);
lean_dec_ref(v_params_2763_);
lean_dec(v_lparams_2762_);
v___x_2774_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2774_, 0, v_b_2767_);
return v___x_2774_;
}
else
{
lean_object* v_head_2775_; lean_object* v_tail_2776_; lean_object* v___x_2777_; lean_object* v___x_2778_; lean_object* v___f_2779_; lean_object* v___x_2780_; lean_object* v___x_2781_; 
v_head_2775_ = lean_ctor_get(v_as_x27_2766_, 0);
v_tail_2776_ = lean_ctor_get(v_as_x27_2766_, 1);
v___x_2777_ = lean_box(0);
lean_inc_n(v_lparams_2762_, 2);
lean_inc_n(v_head_2775_, 2);
v___x_2778_ = l_Lean_mkConst(v_head_2775_, v_lparams_2762_);
lean_inc(v_levelParams_2765_);
lean_inc_ref(v_compFields_2764_);
lean_inc_ref(v___x_2778_);
lean_inc_ref(v_params_2763_);
v___f_2779_ = lean_alloc_closure((void*)(l_List_forIn_x27_loop___at___00Lean_Elab_ComputedFields_overrideConstructors_spec__2___redArg___lam__1___boxed), 15, 7);
lean_closure_set(v___f_2779_, 0, v_params_2763_);
lean_closure_set(v___f_2779_, 1, v___x_2778_);
lean_closure_set(v___f_2779_, 2, v_head_2775_);
lean_closure_set(v___f_2779_, 3, v_compFields_2764_);
lean_closure_set(v___f_2779_, 4, v_lparams_2762_);
lean_closure_set(v___f_2779_, 5, v_levelParams_2765_);
lean_closure_set(v___f_2779_, 6, v___x_2777_);
v___x_2780_ = l_Lean_mkAppN(v___x_2778_, v_params_2763_);
v___x_2781_ = lean_infer_type(v___x_2780_, v___y_2769_, v___y_2770_, v___y_2771_, v___y_2772_);
if (lean_obj_tag(v___x_2781_) == 0)
{
lean_object* v_a_2782_; uint8_t v___x_2783_; lean_object* v___x_2784_; 
v_a_2782_ = lean_ctor_get(v___x_2781_, 0);
lean_inc(v_a_2782_);
lean_dec_ref_known(v___x_2781_, 1);
v___x_2783_ = 0;
v___x_2784_ = l_Lean_Meta_forallTelescope___at___00Lean_Elab_ComputedFields_mkImplType_spec__0___redArg(v_a_2782_, v___f_2779_, v___x_2783_, v___y_2768_, v___y_2769_, v___y_2770_, v___y_2771_, v___y_2772_);
if (lean_obj_tag(v___x_2784_) == 0)
{
lean_dec_ref_known(v___x_2784_, 1);
v_as_x27_2766_ = v_tail_2776_;
v_b_2767_ = v___x_2777_;
goto _start;
}
else
{
lean_dec(v_levelParams_2765_);
lean_dec_ref(v_compFields_2764_);
lean_dec_ref(v_params_2763_);
lean_dec(v_lparams_2762_);
return v___x_2784_;
}
}
else
{
lean_object* v_a_2786_; lean_object* v___x_2788_; uint8_t v_isShared_2789_; uint8_t v_isSharedCheck_2793_; 
lean_dec_ref(v___f_2779_);
lean_dec(v_levelParams_2765_);
lean_dec_ref(v_compFields_2764_);
lean_dec_ref(v_params_2763_);
lean_dec(v_lparams_2762_);
v_a_2786_ = lean_ctor_get(v___x_2781_, 0);
v_isSharedCheck_2793_ = !lean_is_exclusive(v___x_2781_);
if (v_isSharedCheck_2793_ == 0)
{
v___x_2788_ = v___x_2781_;
v_isShared_2789_ = v_isSharedCheck_2793_;
goto v_resetjp_2787_;
}
else
{
lean_inc(v_a_2786_);
lean_dec(v___x_2781_);
v___x_2788_ = lean_box(0);
v_isShared_2789_ = v_isSharedCheck_2793_;
goto v_resetjp_2787_;
}
v_resetjp_2787_:
{
lean_object* v___x_2791_; 
if (v_isShared_2789_ == 0)
{
v___x_2791_ = v___x_2788_;
goto v_reusejp_2790_;
}
else
{
lean_object* v_reuseFailAlloc_2792_; 
v_reuseFailAlloc_2792_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2792_, 0, v_a_2786_);
v___x_2791_ = v_reuseFailAlloc_2792_;
goto v_reusejp_2790_;
}
v_reusejp_2790_:
{
return v___x_2791_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00Lean_Elab_ComputedFields_overrideConstructors_spec__2___redArg___boxed(lean_object* v_lparams_2794_, lean_object* v_params_2795_, lean_object* v_compFields_2796_, lean_object* v_levelParams_2797_, lean_object* v_as_x27_2798_, lean_object* v_b_2799_, lean_object* v___y_2800_, lean_object* v___y_2801_, lean_object* v___y_2802_, lean_object* v___y_2803_, lean_object* v___y_2804_, lean_object* v___y_2805_){
_start:
{
lean_object* v_res_2806_; 
v_res_2806_ = l_List_forIn_x27_loop___at___00Lean_Elab_ComputedFields_overrideConstructors_spec__2___redArg(v_lparams_2794_, v_params_2795_, v_compFields_2796_, v_levelParams_2797_, v_as_x27_2798_, v_b_2799_, v___y_2800_, v___y_2801_, v___y_2802_, v___y_2803_, v___y_2804_);
lean_dec(v___y_2804_);
lean_dec_ref(v___y_2803_);
lean_dec(v___y_2802_);
lean_dec_ref(v___y_2801_);
lean_dec_ref(v___y_2800_);
lean_dec(v_as_x27_2798_);
return v_res_2806_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_ComputedFields_overrideConstructors(lean_object* v_a_2807_, lean_object* v_a_2808_, lean_object* v_a_2809_, lean_object* v_a_2810_, lean_object* v_a_2811_){
_start:
{
lean_object* v_toInductiveVal_2813_; lean_object* v_toConstantVal_2814_; lean_object* v_lparams_2815_; lean_object* v_params_2816_; lean_object* v_compFields_2817_; lean_object* v_ctors_2818_; lean_object* v_levelParams_2819_; lean_object* v___x_2820_; lean_object* v___x_2821_; 
v_toInductiveVal_2813_ = lean_ctor_get(v_a_2807_, 0);
v_toConstantVal_2814_ = lean_ctor_get(v_toInductiveVal_2813_, 0);
v_lparams_2815_ = lean_ctor_get(v_a_2807_, 1);
v_params_2816_ = lean_ctor_get(v_a_2807_, 2);
v_compFields_2817_ = lean_ctor_get(v_a_2807_, 3);
v_ctors_2818_ = lean_ctor_get(v_toInductiveVal_2813_, 4);
v_levelParams_2819_ = lean_ctor_get(v_toConstantVal_2814_, 1);
v___x_2820_ = lean_box(0);
lean_inc(v_levelParams_2819_);
lean_inc_ref(v_compFields_2817_);
lean_inc_ref(v_params_2816_);
lean_inc(v_lparams_2815_);
v___x_2821_ = l_List_forIn_x27_loop___at___00Lean_Elab_ComputedFields_overrideConstructors_spec__2___redArg(v_lparams_2815_, v_params_2816_, v_compFields_2817_, v_levelParams_2819_, v_ctors_2818_, v___x_2820_, v_a_2807_, v_a_2808_, v_a_2809_, v_a_2810_, v_a_2811_);
if (lean_obj_tag(v___x_2821_) == 0)
{
lean_object* v___x_2823_; uint8_t v_isShared_2824_; uint8_t v_isSharedCheck_2828_; 
v_isSharedCheck_2828_ = !lean_is_exclusive(v___x_2821_);
if (v_isSharedCheck_2828_ == 0)
{
lean_object* v_unused_2829_; 
v_unused_2829_ = lean_ctor_get(v___x_2821_, 0);
lean_dec(v_unused_2829_);
v___x_2823_ = v___x_2821_;
v_isShared_2824_ = v_isSharedCheck_2828_;
goto v_resetjp_2822_;
}
else
{
lean_dec(v___x_2821_);
v___x_2823_ = lean_box(0);
v_isShared_2824_ = v_isSharedCheck_2828_;
goto v_resetjp_2822_;
}
v_resetjp_2822_:
{
lean_object* v___x_2826_; 
if (v_isShared_2824_ == 0)
{
lean_ctor_set(v___x_2823_, 0, v___x_2820_);
v___x_2826_ = v___x_2823_;
goto v_reusejp_2825_;
}
else
{
lean_object* v_reuseFailAlloc_2827_; 
v_reuseFailAlloc_2827_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2827_, 0, v___x_2820_);
v___x_2826_ = v_reuseFailAlloc_2827_;
goto v_reusejp_2825_;
}
v_reusejp_2825_:
{
return v___x_2826_;
}
}
}
else
{
return v___x_2821_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_ComputedFields_overrideConstructors___boxed(lean_object* v_a_2830_, lean_object* v_a_2831_, lean_object* v_a_2832_, lean_object* v_a_2833_, lean_object* v_a_2834_, lean_object* v_a_2835_){
_start:
{
lean_object* v_res_2836_; 
v_res_2836_ = l_Lean_Elab_ComputedFields_overrideConstructors(v_a_2830_, v_a_2831_, v_a_2832_, v_a_2833_, v_a_2834_);
lean_dec(v_a_2834_);
lean_dec_ref(v_a_2833_);
lean_dec(v_a_2832_);
lean_dec_ref(v_a_2831_);
lean_dec_ref(v_a_2830_);
return v_res_2836_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_ComputedFields_overrideConstructors_spec__0(lean_object* v___x_2837_, size_t v_sz_2838_, size_t v_i_2839_, lean_object* v_bs_2840_, lean_object* v___y_2841_, lean_object* v___y_2842_, lean_object* v___y_2843_, lean_object* v___y_2844_, lean_object* v___y_2845_){
_start:
{
lean_object* v___x_2847_; 
v___x_2847_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_ComputedFields_overrideConstructors_spec__0___redArg(v___x_2837_, v_sz_2838_, v_i_2839_, v_bs_2840_, v___y_2842_, v___y_2843_, v___y_2844_, v___y_2845_);
return v___x_2847_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_ComputedFields_overrideConstructors_spec__0___boxed(lean_object* v___x_2848_, lean_object* v_sz_2849_, lean_object* v_i_2850_, lean_object* v_bs_2851_, lean_object* v___y_2852_, lean_object* v___y_2853_, lean_object* v___y_2854_, lean_object* v___y_2855_, lean_object* v___y_2856_, lean_object* v___y_2857_){
_start:
{
size_t v_sz_boxed_2858_; size_t v_i_boxed_2859_; lean_object* v_res_2860_; 
v_sz_boxed_2858_ = lean_unbox_usize(v_sz_2849_);
lean_dec(v_sz_2849_);
v_i_boxed_2859_ = lean_unbox_usize(v_i_2850_);
lean_dec(v_i_2850_);
v_res_2860_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_ComputedFields_overrideConstructors_spec__0(v___x_2848_, v_sz_boxed_2858_, v_i_boxed_2859_, v_bs_2851_, v___y_2852_, v___y_2853_, v___y_2854_, v___y_2855_, v___y_2856_);
lean_dec(v___y_2856_);
lean_dec_ref(v___y_2855_);
lean_dec(v___y_2854_);
lean_dec_ref(v___y_2853_);
lean_dec_ref(v___y_2852_);
return v_res_2860_;
}
}
LEAN_EXPORT lean_object* l_Lean_withoutExporting___at___00Lean_Elab_ComputedFields_overrideConstructors_spec__1(lean_object* v_00_u03b1_2861_, lean_object* v_x_2862_, uint8_t v_when_2863_, lean_object* v___y_2864_, lean_object* v___y_2865_, lean_object* v___y_2866_, lean_object* v___y_2867_, lean_object* v___y_2868_){
_start:
{
lean_object* v___x_2870_; 
v___x_2870_ = l_Lean_withoutExporting___at___00Lean_Elab_ComputedFields_overrideConstructors_spec__1___redArg(v_x_2862_, v_when_2863_, v___y_2864_, v___y_2865_, v___y_2866_, v___y_2867_, v___y_2868_);
return v___x_2870_;
}
}
LEAN_EXPORT lean_object* l_Lean_withoutExporting___at___00Lean_Elab_ComputedFields_overrideConstructors_spec__1___boxed(lean_object* v_00_u03b1_2871_, lean_object* v_x_2872_, lean_object* v_when_2873_, lean_object* v___y_2874_, lean_object* v___y_2875_, lean_object* v___y_2876_, lean_object* v___y_2877_, lean_object* v___y_2878_, lean_object* v___y_2879_){
_start:
{
uint8_t v_when_boxed_2880_; lean_object* v_res_2881_; 
v_when_boxed_2880_ = lean_unbox(v_when_2873_);
v_res_2881_ = l_Lean_withoutExporting___at___00Lean_Elab_ComputedFields_overrideConstructors_spec__1(v_00_u03b1_2871_, v_x_2872_, v_when_boxed_2880_, v___y_2874_, v___y_2875_, v___y_2876_, v___y_2877_, v___y_2878_);
lean_dec(v___y_2878_);
lean_dec_ref(v___y_2877_);
lean_dec(v___y_2876_);
lean_dec_ref(v___y_2875_);
lean_dec_ref(v___y_2874_);
return v_res_2881_;
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00Lean_Elab_ComputedFields_overrideConstructors_spec__2(lean_object* v_lparams_2882_, lean_object* v_params_2883_, lean_object* v_compFields_2884_, lean_object* v_levelParams_2885_, lean_object* v_as_2886_, lean_object* v_as_x27_2887_, lean_object* v_b_2888_, lean_object* v_a_2889_, lean_object* v___y_2890_, lean_object* v___y_2891_, lean_object* v___y_2892_, lean_object* v___y_2893_, lean_object* v___y_2894_){
_start:
{
lean_object* v___x_2896_; 
v___x_2896_ = l_List_forIn_x27_loop___at___00Lean_Elab_ComputedFields_overrideConstructors_spec__2___redArg(v_lparams_2882_, v_params_2883_, v_compFields_2884_, v_levelParams_2885_, v_as_x27_2887_, v_b_2888_, v___y_2890_, v___y_2891_, v___y_2892_, v___y_2893_, v___y_2894_);
return v___x_2896_;
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00Lean_Elab_ComputedFields_overrideConstructors_spec__2___boxed(lean_object* v_lparams_2897_, lean_object* v_params_2898_, lean_object* v_compFields_2899_, lean_object* v_levelParams_2900_, lean_object* v_as_2901_, lean_object* v_as_x27_2902_, lean_object* v_b_2903_, lean_object* v_a_2904_, lean_object* v___y_2905_, lean_object* v___y_2906_, lean_object* v___y_2907_, lean_object* v___y_2908_, lean_object* v___y_2909_, lean_object* v___y_2910_){
_start:
{
lean_object* v_res_2911_; 
v_res_2911_ = l_List_forIn_x27_loop___at___00Lean_Elab_ComputedFields_overrideConstructors_spec__2(v_lparams_2897_, v_params_2898_, v_compFields_2899_, v_levelParams_2900_, v_as_2901_, v_as_x27_2902_, v_b_2903_, v_a_2904_, v___y_2905_, v___y_2906_, v___y_2907_, v___y_2908_, v___y_2909_);
lean_dec(v___y_2909_);
lean_dec_ref(v___y_2908_);
lean_dec(v___y_2907_);
lean_dec_ref(v___y_2906_);
lean_dec_ref(v___y_2905_);
lean_dec(v_as_x27_2902_);
lean_dec(v_as_2901_);
return v_res_2911_;
}
}
LEAN_EXPORT lean_object* l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Elab_ComputedFields_overrideConstructors_spec__1_spec__1(lean_object* v_00_u03b1_2912_, lean_object* v_x_2913_, uint8_t v_isExporting_2914_, lean_object* v___y_2915_, lean_object* v___y_2916_, lean_object* v___y_2917_, lean_object* v___y_2918_, lean_object* v___y_2919_){
_start:
{
lean_object* v___x_2921_; 
v___x_2921_ = l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Elab_ComputedFields_overrideConstructors_spec__1_spec__1___redArg(v_x_2913_, v_isExporting_2914_, v___y_2915_, v___y_2916_, v___y_2917_, v___y_2918_, v___y_2919_);
return v___x_2921_;
}
}
LEAN_EXPORT lean_object* l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Elab_ComputedFields_overrideConstructors_spec__1_spec__1___boxed(lean_object* v_00_u03b1_2922_, lean_object* v_x_2923_, lean_object* v_isExporting_2924_, lean_object* v___y_2925_, lean_object* v___y_2926_, lean_object* v___y_2927_, lean_object* v___y_2928_, lean_object* v___y_2929_, lean_object* v___y_2930_){
_start:
{
uint8_t v_isExporting_boxed_2931_; lean_object* v_res_2932_; 
v_isExporting_boxed_2931_ = lean_unbox(v_isExporting_2924_);
v_res_2932_ = l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Elab_ComputedFields_overrideConstructors_spec__1_spec__1(v_00_u03b1_2922_, v_x_2923_, v_isExporting_boxed_2931_, v___y_2925_, v___y_2926_, v___y_2927_, v___y_2928_, v___y_2929_);
lean_dec(v___y_2929_);
lean_dec_ref(v___y_2928_);
lean_dec(v___y_2927_);
lean_dec_ref(v___y_2926_);
lean_dec_ref(v___y_2925_);
return v_res_2932_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_ComputedFields_overrideComputedFields_spec__0___lam__0(lean_object* v_v_2933_, lean_object* v_compFieldVars_2934_, lean_object* v___x_2935_, uint8_t v___x_2936_, lean_object* v_params_2937_, lean_object* v___x_2938_, lean_object* v_a_2939_, uint8_t v___x_2940_, lean_object* v_fields_2941_, lean_object* v_x_2942_, lean_object* v___y_2943_, lean_object* v___y_2944_, lean_object* v___y_2945_, lean_object* v___y_2946_, lean_object* v___y_2947_){
_start:
{
lean_object* v___x_2949_; 
v___x_2949_ = l_Lean_Elab_ComputedFields_isScalarField(v_v_2933_, v___y_2946_, v___y_2947_);
if (lean_obj_tag(v___x_2949_) == 0)
{
lean_object* v_a_2950_; uint8_t v___x_2951_; 
v_a_2950_ = lean_ctor_get(v___x_2949_, 0);
lean_inc(v_a_2950_);
lean_dec_ref_known(v___x_2949_, 1);
v___x_2951_ = lean_unbox(v_a_2950_);
if (v___x_2951_ == 0)
{
lean_object* v___x_2952_; uint8_t v___x_2953_; uint8_t v___x_2954_; uint8_t v___x_2955_; lean_object* v___x_2956_; 
lean_dec(v_a_2939_);
lean_dec_ref(v___x_2938_);
lean_dec_ref(v_params_2937_);
v___x_2952_ = l_Array_append___redArg(v_compFieldVars_2934_, v_fields_2941_);
v___x_2953_ = 1;
v___x_2954_ = lean_unbox(v_a_2950_);
v___x_2955_ = lean_unbox(v_a_2950_);
lean_dec(v_a_2950_);
v___x_2956_ = l_Lean_Meta_mkLambdaFVars(v___x_2952_, v___x_2935_, v___x_2954_, v___x_2936_, v___x_2955_, v___x_2936_, v___x_2953_, v___y_2944_, v___y_2945_, v___y_2946_, v___y_2947_);
lean_dec_ref(v___x_2952_);
return v___x_2956_;
}
else
{
lean_object* v___x_2957_; lean_object* v___x_2958_; lean_object* v___x_2959_; 
lean_dec(v_a_2950_);
lean_dec_ref(v___x_2935_);
lean_dec_ref(v_compFieldVars_2934_);
v___x_2957_ = l_Array_append___redArg(v_params_2937_, v_fields_2941_);
v___x_2958_ = l_Lean_mkAppN(v___x_2938_, v___x_2957_);
lean_dec_ref(v___x_2957_);
v___x_2959_ = l_Lean_Elab_ComputedFields_getComputedFieldValue(v_a_2939_, v___x_2958_, v___y_2944_, v___y_2945_, v___y_2946_, v___y_2947_);
if (lean_obj_tag(v___x_2959_) == 0)
{
lean_object* v_a_2960_; uint8_t v___x_2961_; lean_object* v___x_2962_; 
v_a_2960_ = lean_ctor_get(v___x_2959_, 0);
lean_inc(v_a_2960_);
lean_dec_ref_known(v___x_2959_, 1);
v___x_2961_ = 1;
v___x_2962_ = l_Lean_Meta_mkLambdaFVars(v_fields_2941_, v_a_2960_, v___x_2940_, v___x_2936_, v___x_2940_, v___x_2936_, v___x_2961_, v___y_2944_, v___y_2945_, v___y_2946_, v___y_2947_);
return v___x_2962_;
}
else
{
return v___x_2959_;
}
}
}
else
{
lean_object* v_a_2963_; lean_object* v___x_2965_; uint8_t v_isShared_2966_; uint8_t v_isSharedCheck_2970_; 
lean_dec(v_a_2939_);
lean_dec_ref(v___x_2938_);
lean_dec_ref(v_params_2937_);
lean_dec_ref(v___x_2935_);
lean_dec_ref(v_compFieldVars_2934_);
v_a_2963_ = lean_ctor_get(v___x_2949_, 0);
v_isSharedCheck_2970_ = !lean_is_exclusive(v___x_2949_);
if (v_isSharedCheck_2970_ == 0)
{
v___x_2965_ = v___x_2949_;
v_isShared_2966_ = v_isSharedCheck_2970_;
goto v_resetjp_2964_;
}
else
{
lean_inc(v_a_2963_);
lean_dec(v___x_2949_);
v___x_2965_ = lean_box(0);
v_isShared_2966_ = v_isSharedCheck_2970_;
goto v_resetjp_2964_;
}
v_resetjp_2964_:
{
lean_object* v___x_2968_; 
if (v_isShared_2966_ == 0)
{
v___x_2968_ = v___x_2965_;
goto v_reusejp_2967_;
}
else
{
lean_object* v_reuseFailAlloc_2969_; 
v_reuseFailAlloc_2969_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2969_, 0, v_a_2963_);
v___x_2968_ = v_reuseFailAlloc_2969_;
goto v_reusejp_2967_;
}
v_reusejp_2967_:
{
return v___x_2968_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_ComputedFields_overrideComputedFields_spec__0___lam__0___boxed(lean_object* v_v_2971_, lean_object* v_compFieldVars_2972_, lean_object* v___x_2973_, lean_object* v___x_2974_, lean_object* v_params_2975_, lean_object* v___x_2976_, lean_object* v_a_2977_, lean_object* v___x_2978_, lean_object* v_fields_2979_, lean_object* v_x_2980_, lean_object* v___y_2981_, lean_object* v___y_2982_, lean_object* v___y_2983_, lean_object* v___y_2984_, lean_object* v___y_2985_, lean_object* v___y_2986_){
_start:
{
uint8_t v___x_12736__boxed_2987_; uint8_t v___x_12739__boxed_2988_; lean_object* v_res_2989_; 
v___x_12736__boxed_2987_ = lean_unbox(v___x_2974_);
v___x_12739__boxed_2988_ = lean_unbox(v___x_2978_);
v_res_2989_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_ComputedFields_overrideComputedFields_spec__0___lam__0(v_v_2971_, v_compFieldVars_2972_, v___x_2973_, v___x_12736__boxed_2987_, v_params_2975_, v___x_2976_, v_a_2977_, v___x_12739__boxed_2988_, v_fields_2979_, v_x_2980_, v___y_2981_, v___y_2982_, v___y_2983_, v___y_2984_, v___y_2985_);
lean_dec(v___y_2985_);
lean_dec_ref(v___y_2984_);
lean_dec(v___y_2983_);
lean_dec_ref(v___y_2982_);
lean_dec_ref(v___y_2981_);
lean_dec_ref(v_x_2980_);
lean_dec_ref(v_fields_2979_);
return v_res_2989_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_ComputedFields_overrideComputedFields_spec__0(lean_object* v_lparams_2990_, lean_object* v_compFieldVars_2991_, lean_object* v___x_2992_, lean_object* v___x_2993_, lean_object* v___x_2994_, lean_object* v_params_2995_, lean_object* v_a_2996_, uint8_t v___x_2997_, size_t v_sz_2998_, size_t v_i_2999_, lean_object* v_bs_3000_, lean_object* v___y_3001_, lean_object* v___y_3002_, lean_object* v___y_3003_, lean_object* v___y_3004_, lean_object* v___y_3005_){
_start:
{
uint8_t v___x_3007_; 
v___x_3007_ = lean_usize_dec_lt(v_i_2999_, v_sz_2998_);
if (v___x_3007_ == 0)
{
lean_object* v___x_3008_; 
lean_dec(v_a_2996_);
lean_dec_ref(v_params_2995_);
lean_dec_ref(v___x_2992_);
lean_dec_ref(v_compFieldVars_2991_);
lean_dec(v_lparams_2990_);
v___x_3008_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3008_, 0, v_bs_3000_);
return v___x_3008_;
}
else
{
uint8_t v___x_3009_; lean_object* v_v_3010_; lean_object* v___x_3011_; lean_object* v_bs_x27_3012_; lean_object* v___x_3013_; lean_object* v___x_3014_; lean_object* v___x_3015_; lean_object* v___f_3016_; lean_object* v___x_3017_; lean_object* v___x_3018_; 
v___x_3009_ = lean_nat_dec_lt(v___x_2993_, v___x_2994_);
v_v_3010_ = lean_array_uget(v_bs_3000_, v_i_2999_);
v___x_3011_ = lean_unsigned_to_nat(0u);
v_bs_x27_3012_ = lean_array_uset(v_bs_3000_, v_i_2999_, v___x_3011_);
lean_inc(v_lparams_2990_);
lean_inc(v_v_3010_);
v___x_3013_ = l_Lean_mkConst(v_v_3010_, v_lparams_2990_);
v___x_3014_ = lean_box(v___x_3009_);
v___x_3015_ = lean_box(v___x_2997_);
lean_inc(v_a_2996_);
lean_inc_ref(v___x_3013_);
lean_inc_ref(v_params_2995_);
lean_inc_ref(v___x_2992_);
lean_inc_ref(v_compFieldVars_2991_);
v___f_3016_ = lean_alloc_closure((void*)(l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_ComputedFields_overrideComputedFields_spec__0___lam__0___boxed), 16, 8);
lean_closure_set(v___f_3016_, 0, v_v_3010_);
lean_closure_set(v___f_3016_, 1, v_compFieldVars_2991_);
lean_closure_set(v___f_3016_, 2, v___x_2992_);
lean_closure_set(v___f_3016_, 3, v___x_3014_);
lean_closure_set(v___f_3016_, 4, v_params_2995_);
lean_closure_set(v___f_3016_, 5, v___x_3013_);
lean_closure_set(v___f_3016_, 6, v_a_2996_);
lean_closure_set(v___f_3016_, 7, v___x_3015_);
v___x_3017_ = l_Lean_mkAppN(v___x_3013_, v_params_2995_);
v___x_3018_ = lean_infer_type(v___x_3017_, v___y_3002_, v___y_3003_, v___y_3004_, v___y_3005_);
if (lean_obj_tag(v___x_3018_) == 0)
{
lean_object* v_a_3019_; lean_object* v___x_3020_; 
v_a_3019_ = lean_ctor_get(v___x_3018_, 0);
lean_inc(v_a_3019_);
lean_dec_ref_known(v___x_3018_, 1);
v___x_3020_ = l_Lean_Meta_forallTelescope___at___00Lean_Elab_ComputedFields_mkImplType_spec__0___redArg(v_a_3019_, v___f_3016_, v___x_2997_, v___y_3001_, v___y_3002_, v___y_3003_, v___y_3004_, v___y_3005_);
if (lean_obj_tag(v___x_3020_) == 0)
{
lean_object* v_a_3021_; size_t v___x_3022_; size_t v___x_3023_; lean_object* v___x_3024_; 
v_a_3021_ = lean_ctor_get(v___x_3020_, 0);
lean_inc(v_a_3021_);
lean_dec_ref_known(v___x_3020_, 1);
v___x_3022_ = ((size_t)1ULL);
v___x_3023_ = lean_usize_add(v_i_2999_, v___x_3022_);
v___x_3024_ = lean_array_uset(v_bs_x27_3012_, v_i_2999_, v_a_3021_);
v_i_2999_ = v___x_3023_;
v_bs_3000_ = v___x_3024_;
goto _start;
}
else
{
lean_object* v_a_3026_; lean_object* v___x_3028_; uint8_t v_isShared_3029_; uint8_t v_isSharedCheck_3033_; 
lean_dec_ref(v_bs_x27_3012_);
lean_dec(v_a_2996_);
lean_dec_ref(v_params_2995_);
lean_dec_ref(v___x_2992_);
lean_dec_ref(v_compFieldVars_2991_);
lean_dec(v_lparams_2990_);
v_a_3026_ = lean_ctor_get(v___x_3020_, 0);
v_isSharedCheck_3033_ = !lean_is_exclusive(v___x_3020_);
if (v_isSharedCheck_3033_ == 0)
{
v___x_3028_ = v___x_3020_;
v_isShared_3029_ = v_isSharedCheck_3033_;
goto v_resetjp_3027_;
}
else
{
lean_inc(v_a_3026_);
lean_dec(v___x_3020_);
v___x_3028_ = lean_box(0);
v_isShared_3029_ = v_isSharedCheck_3033_;
goto v_resetjp_3027_;
}
v_resetjp_3027_:
{
lean_object* v___x_3031_; 
if (v_isShared_3029_ == 0)
{
v___x_3031_ = v___x_3028_;
goto v_reusejp_3030_;
}
else
{
lean_object* v_reuseFailAlloc_3032_; 
v_reuseFailAlloc_3032_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3032_, 0, v_a_3026_);
v___x_3031_ = v_reuseFailAlloc_3032_;
goto v_reusejp_3030_;
}
v_reusejp_3030_:
{
return v___x_3031_;
}
}
}
}
else
{
lean_object* v_a_3034_; lean_object* v___x_3036_; uint8_t v_isShared_3037_; uint8_t v_isSharedCheck_3041_; 
lean_dec_ref(v___f_3016_);
lean_dec_ref(v_bs_x27_3012_);
lean_dec(v_a_2996_);
lean_dec_ref(v_params_2995_);
lean_dec_ref(v___x_2992_);
lean_dec_ref(v_compFieldVars_2991_);
lean_dec(v_lparams_2990_);
v_a_3034_ = lean_ctor_get(v___x_3018_, 0);
v_isSharedCheck_3041_ = !lean_is_exclusive(v___x_3018_);
if (v_isSharedCheck_3041_ == 0)
{
v___x_3036_ = v___x_3018_;
v_isShared_3037_ = v_isSharedCheck_3041_;
goto v_resetjp_3035_;
}
else
{
lean_inc(v_a_3034_);
lean_dec(v___x_3018_);
v___x_3036_ = lean_box(0);
v_isShared_3037_ = v_isSharedCheck_3041_;
goto v_resetjp_3035_;
}
v_resetjp_3035_:
{
lean_object* v___x_3039_; 
if (v_isShared_3037_ == 0)
{
v___x_3039_ = v___x_3036_;
goto v_reusejp_3038_;
}
else
{
lean_object* v_reuseFailAlloc_3040_; 
v_reuseFailAlloc_3040_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3040_, 0, v_a_3034_);
v___x_3039_ = v_reuseFailAlloc_3040_;
goto v_reusejp_3038_;
}
v_reusejp_3038_:
{
return v___x_3039_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_ComputedFields_overrideComputedFields_spec__0___boxed(lean_object** _args){
lean_object* v_lparams_3042_ = _args[0];
lean_object* v_compFieldVars_3043_ = _args[1];
lean_object* v___x_3044_ = _args[2];
lean_object* v___x_3045_ = _args[3];
lean_object* v___x_3046_ = _args[4];
lean_object* v_params_3047_ = _args[5];
lean_object* v_a_3048_ = _args[6];
lean_object* v___x_3049_ = _args[7];
lean_object* v_sz_3050_ = _args[8];
lean_object* v_i_3051_ = _args[9];
lean_object* v_bs_3052_ = _args[10];
lean_object* v___y_3053_ = _args[11];
lean_object* v___y_3054_ = _args[12];
lean_object* v___y_3055_ = _args[13];
lean_object* v___y_3056_ = _args[14];
lean_object* v___y_3057_ = _args[15];
lean_object* v___y_3058_ = _args[16];
_start:
{
uint8_t v___x_12824__boxed_3059_; size_t v_sz_boxed_3060_; size_t v_i_boxed_3061_; lean_object* v_res_3062_; 
v___x_12824__boxed_3059_ = lean_unbox(v___x_3049_);
v_sz_boxed_3060_ = lean_unbox_usize(v_sz_3050_);
lean_dec(v_sz_3050_);
v_i_boxed_3061_ = lean_unbox_usize(v_i_3051_);
lean_dec(v_i_3051_);
v_res_3062_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_ComputedFields_overrideComputedFields_spec__0(v_lparams_3042_, v_compFieldVars_3043_, v___x_3044_, v___x_3045_, v___x_3046_, v_params_3047_, v_a_3048_, v___x_12824__boxed_3059_, v_sz_boxed_3060_, v_i_boxed_3061_, v_bs_3052_, v___y_3053_, v___y_3054_, v___y_3055_, v___y_3056_, v___y_3057_);
lean_dec(v___y_3057_);
lean_dec_ref(v___y_3056_);
lean_dec(v___y_3055_);
lean_dec_ref(v___y_3054_);
lean_dec_ref(v___y_3053_);
lean_dec(v___x_3046_);
lean_dec(v___x_3045_);
return v_res_3062_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_ComputedFields_overrideComputedFields_spec__1(size_t v_sz_3063_, size_t v_i_3064_, lean_object* v_bs_3065_){
_start:
{
uint8_t v___x_3066_; 
v___x_3066_ = lean_usize_dec_lt(v_i_3064_, v_sz_3063_);
if (v___x_3066_ == 0)
{
return v_bs_3065_;
}
else
{
lean_object* v_v_3067_; lean_object* v___x_3068_; lean_object* v_bs_x27_3069_; lean_object* v___x_3070_; size_t v___x_3071_; size_t v___x_3072_; lean_object* v___x_3073_; 
v_v_3067_ = lean_array_uget(v_bs_3065_, v_i_3064_);
v___x_3068_ = lean_unsigned_to_nat(0u);
v_bs_x27_3069_ = lean_array_uset(v_bs_3065_, v_i_3064_, v___x_3068_);
v___x_3070_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3070_, 0, v_v_3067_);
v___x_3071_ = ((size_t)1ULL);
v___x_3072_ = lean_usize_add(v_i_3064_, v___x_3071_);
v___x_3073_ = lean_array_uset(v_bs_x27_3069_, v_i_3064_, v___x_3070_);
v_i_3064_ = v___x_3072_;
v_bs_3065_ = v___x_3073_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_ComputedFields_overrideComputedFields_spec__1___boxed(lean_object* v_sz_3075_, lean_object* v_i_3076_, lean_object* v_bs_3077_){
_start:
{
size_t v_sz_boxed_3078_; size_t v_i_boxed_3079_; lean_object* v_res_3080_; 
v_sz_boxed_3078_ = lean_unbox_usize(v_sz_3075_);
lean_dec(v_sz_3075_);
v_i_boxed_3079_ = lean_unbox_usize(v_i_3076_);
lean_dec(v_i_3076_);
v_res_3080_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_ComputedFields_overrideComputedFields_spec__1(v_sz_boxed_3078_, v_i_boxed_3079_, v_bs_3077_);
return v_res_3080_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_ComputedFields_overrideComputedFields_spec__2_spec__2(lean_object* v_ctors_3083_, lean_object* v_lparams_3084_, lean_object* v_compFieldVars_3085_, lean_object* v_params_3086_, lean_object* v_val_3087_, lean_object* v___x_3088_, lean_object* v_indices_3089_, lean_object* v_xImpl_3090_, lean_object* v___x_3091_, lean_object* v_levelParams_3092_, lean_object* v_as_3093_, size_t v_sz_3094_, size_t v_i_3095_, lean_object* v_b_3096_, lean_object* v___y_3097_, lean_object* v___y_3098_, lean_object* v___y_3099_, lean_object* v___y_3100_, lean_object* v___y_3101_){
_start:
{
lean_object* v_a_3104_; uint8_t v___x_3108_; 
v___x_3108_ = lean_usize_dec_lt(v_i_3095_, v_sz_3094_);
if (v___x_3108_ == 0)
{
lean_object* v___x_3109_; 
lean_dec(v_levelParams_3092_);
lean_dec(v___x_3091_);
lean_dec_ref(v_xImpl_3090_);
lean_dec_ref(v_indices_3089_);
lean_dec_ref(v___x_3088_);
lean_dec_ref(v_val_3087_);
lean_dec_ref(v_params_3086_);
lean_dec_ref(v_compFieldVars_3085_);
lean_dec(v_lparams_3084_);
lean_dec(v_ctors_3083_);
v___x_3109_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3109_, 0, v_b_3096_);
return v___x_3109_;
}
else
{
lean_object* v_array_3110_; lean_object* v_start_3111_; lean_object* v_stop_3112_; uint8_t v___x_3113_; 
v_array_3110_ = lean_ctor_get(v_b_3096_, 0);
v_start_3111_ = lean_ctor_get(v_b_3096_, 1);
v_stop_3112_ = lean_ctor_get(v_b_3096_, 2);
v___x_3113_ = lean_nat_dec_lt(v_start_3111_, v_stop_3112_);
if (v___x_3113_ == 0)
{
lean_object* v___x_3114_; 
lean_dec(v_levelParams_3092_);
lean_dec(v___x_3091_);
lean_dec_ref(v_xImpl_3090_);
lean_dec_ref(v_indices_3089_);
lean_dec_ref(v___x_3088_);
lean_dec_ref(v_val_3087_);
lean_dec_ref(v_params_3086_);
lean_dec_ref(v_compFieldVars_3085_);
lean_dec(v_lparams_3084_);
lean_dec(v_ctors_3083_);
v___x_3114_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3114_, 0, v_b_3096_);
return v___x_3114_;
}
else
{
lean_object* v___x_3116_; uint8_t v_isShared_3117_; uint8_t v_isSharedCheck_3297_; 
lean_inc(v_stop_3112_);
lean_inc(v_start_3111_);
lean_inc_ref(v_array_3110_);
v_isSharedCheck_3297_ = !lean_is_exclusive(v_b_3096_);
if (v_isSharedCheck_3297_ == 0)
{
lean_object* v_unused_3298_; lean_object* v_unused_3299_; lean_object* v_unused_3300_; 
v_unused_3298_ = lean_ctor_get(v_b_3096_, 2);
lean_dec(v_unused_3298_);
v_unused_3299_ = lean_ctor_get(v_b_3096_, 1);
lean_dec(v_unused_3299_);
v_unused_3300_ = lean_ctor_get(v_b_3096_, 0);
lean_dec(v_unused_3300_);
v___x_3116_ = v_b_3096_;
v_isShared_3117_ = v_isSharedCheck_3297_;
goto v_resetjp_3115_;
}
else
{
lean_dec(v_b_3096_);
v___x_3116_ = lean_box(0);
v_isShared_3117_ = v_isSharedCheck_3297_;
goto v_resetjp_3115_;
}
v_resetjp_3115_:
{
lean_object* v_a_3118_; lean_object* v___x_3119_; lean_object* v___x_3120_; lean_object* v___x_3121_; lean_object* v___x_3123_; 
v_a_3118_ = lean_array_uget_borrowed(v_as_3093_, v_i_3095_);
v___x_3119_ = lean_array_fget(v_array_3110_, v_start_3111_);
v___x_3120_ = lean_unsigned_to_nat(1u);
v___x_3121_ = lean_nat_add(v_start_3111_, v___x_3120_);
lean_inc(v_stop_3112_);
if (v_isShared_3117_ == 0)
{
lean_ctor_set(v___x_3116_, 1, v___x_3121_);
v___x_3123_ = v___x_3116_;
goto v_reusejp_3122_;
}
else
{
lean_object* v_reuseFailAlloc_3296_; 
v_reuseFailAlloc_3296_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_3296_, 0, v_array_3110_);
lean_ctor_set(v_reuseFailAlloc_3296_, 1, v___x_3121_);
lean_ctor_set(v_reuseFailAlloc_3296_, 2, v_stop_3112_);
v___x_3123_ = v_reuseFailAlloc_3296_;
goto v_reusejp_3122_;
}
v_reusejp_3122_:
{
lean_object* v___x_3124_; lean_object* v_env_3125_; uint8_t v___x_3126_; 
v___x_3124_ = lean_st_ref_get(v___y_3101_);
v_env_3125_ = lean_ctor_get(v___x_3124_, 0);
lean_inc_ref(v_env_3125_);
lean_dec(v___x_3124_);
lean_inc(v_a_3118_);
v___x_3126_ = l_Lean_isExtern(v_env_3125_, v_a_3118_);
lean_dec_ref(v_env_3125_);
if (v___x_3126_ == 0)
{
lean_object* v___x_3127_; size_t v_sz_3128_; size_t v___x_3129_; lean_object* v___x_3130_; lean_object* v___x_3131_; lean_object* v___x_3132_; lean_object* v___x_3133_; lean_object* v___x_3134_; 
lean_inc(v_ctors_3083_);
v___x_3127_ = lean_array_mk(v_ctors_3083_);
v_sz_3128_ = lean_array_size(v___x_3127_);
v___x_3129_ = ((size_t)0ULL);
v___x_3130_ = lean_box(v___x_3126_);
v___x_3131_ = lean_box_usize(v_sz_3128_);
v___x_3132_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_ComputedFields_overrideComputedFields_spec__2_spec__2___boxed__const__1));
lean_inc(v_a_3118_);
lean_inc_ref(v_params_3086_);
lean_inc(v___x_3119_);
lean_inc_ref(v_compFieldVars_3085_);
lean_inc(v_lparams_3084_);
v___x_3133_ = lean_alloc_closure((void*)(l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_ComputedFields_overrideComputedFields_spec__0___boxed), 17, 11);
lean_closure_set(v___x_3133_, 0, v_lparams_3084_);
lean_closure_set(v___x_3133_, 1, v_compFieldVars_3085_);
lean_closure_set(v___x_3133_, 2, v___x_3119_);
lean_closure_set(v___x_3133_, 3, v_start_3111_);
lean_closure_set(v___x_3133_, 4, v_stop_3112_);
lean_closure_set(v___x_3133_, 5, v_params_3086_);
lean_closure_set(v___x_3133_, 6, v_a_3118_);
lean_closure_set(v___x_3133_, 7, v___x_3130_);
lean_closure_set(v___x_3133_, 8, v___x_3131_);
lean_closure_set(v___x_3133_, 9, v___x_3132_);
lean_closure_set(v___x_3133_, 10, v___x_3127_);
v___x_3134_ = l_Lean_withoutExporting___at___00Lean_Elab_ComputedFields_overrideConstructors_spec__1___redArg(v___x_3133_, v___x_3113_, v___y_3097_, v___y_3098_, v___y_3099_, v___y_3100_, v___y_3101_);
if (lean_obj_tag(v___x_3134_) == 0)
{
lean_object* v_a_3135_; lean_object* v___x_3136_; lean_object* v___x_3137_; lean_object* v___y_3139_; lean_object* v___y_3140_; lean_object* v___y_3141_; lean_object* v___y_3142_; lean_object* v___y_3143_; lean_object* v___x_3153_; 
v_a_3135_ = lean_ctor_get(v___x_3134_, 0);
lean_inc(v_a_3135_);
lean_dec_ref_known(v___x_3134_, 1);
v___x_3136_ = ((lean_object*)(l_Lean_Elab_ComputedFields_overrideCasesOn___closed__1));
lean_inc(v_a_3118_);
v___x_3137_ = l_Lean_Name_append(v_a_3118_, v___x_3136_);
lean_inc(v___x_3119_);
v___x_3153_ = lean_infer_type(v___x_3119_, v___y_3098_, v___y_3099_, v___y_3100_, v___y_3101_);
if (lean_obj_tag(v___x_3153_) == 0)
{
lean_object* v_a_3154_; lean_object* v___x_3155_; lean_object* v___x_3156_; lean_object* v___x_3157_; uint8_t v___x_3158_; lean_object* v___x_3159_; 
v_a_3154_ = lean_ctor_get(v___x_3153_, 0);
lean_inc(v_a_3154_);
lean_dec_ref_known(v___x_3153_, 1);
v___x_3155_ = lean_mk_empty_array_with_capacity(v___x_3120_);
lean_inc_ref(v_val_3087_);
lean_inc_ref(v___x_3155_);
v___x_3156_ = lean_array_push(v___x_3155_, v_val_3087_);
lean_inc_ref(v___x_3088_);
v___x_3157_ = l_Array_append___redArg(v___x_3088_, v___x_3156_);
lean_dec_ref(v___x_3156_);
v___x_3158_ = 1;
v___x_3159_ = l_Lean_Meta_mkForallFVars(v___x_3157_, v_a_3154_, v___x_3126_, v___x_3113_, v___x_3113_, v___x_3158_, v___y_3098_, v___y_3099_, v___y_3100_, v___y_3101_);
if (lean_obj_tag(v___x_3159_) == 0)
{
lean_object* v_a_3160_; lean_object* v___x_3161_; 
v_a_3160_ = lean_ctor_get(v___x_3159_, 0);
lean_inc(v_a_3160_);
lean_dec_ref_known(v___x_3159_, 1);
v___x_3161_ = lean_infer_type(v___x_3119_, v___y_3098_, v___y_3099_, v___y_3100_, v___y_3101_);
if (lean_obj_tag(v___x_3161_) == 0)
{
lean_object* v_a_3162_; lean_object* v___x_3163_; lean_object* v___x_3164_; 
v_a_3162_ = lean_ctor_get(v___x_3161_, 0);
lean_inc(v_a_3162_);
lean_dec_ref_known(v___x_3161_, 1);
lean_inc_ref(v_xImpl_3090_);
lean_inc_ref(v_indices_3089_);
v___x_3163_ = lean_array_push(v_indices_3089_, v_xImpl_3090_);
v___x_3164_ = l_Lean_Meta_mkLambdaFVars(v___x_3163_, v_a_3162_, v___x_3126_, v___x_3113_, v___x_3126_, v___x_3113_, v___x_3158_, v___y_3098_, v___y_3099_, v___y_3100_, v___y_3101_);
lean_dec_ref(v___x_3163_);
if (lean_obj_tag(v___x_3164_) == 0)
{
lean_object* v_a_3165_; lean_object* v___x_3166_; 
v_a_3165_ = lean_ctor_get(v___x_3164_, 0);
lean_inc(v_a_3165_);
lean_dec_ref_known(v___x_3164_, 1);
lean_inc_ref(v_xImpl_3090_);
v___x_3166_ = lean_infer_type(v_xImpl_3090_, v___y_3098_, v___y_3099_, v___y_3100_, v___y_3101_);
if (lean_obj_tag(v___x_3166_) == 0)
{
lean_object* v_a_3167_; lean_object* v___x_3168_; 
v_a_3167_ = lean_ctor_get(v___x_3166_, 0);
lean_inc(v_a_3167_);
lean_dec_ref_known(v___x_3166_, 1);
lean_inc_ref(v_val_3087_);
v___x_3168_ = l_Lean_Elab_ComputedFields_mkUnsafeCastTo(v_a_3167_, v_val_3087_, v___y_3098_, v___y_3099_, v___y_3100_, v___y_3101_);
if (lean_obj_tag(v___x_3168_) == 0)
{
lean_object* v_a_3169_; lean_object* v___x_3170_; lean_object* v___x_3171_; lean_object* v___x_3172_; lean_object* v___x_3173_; lean_object* v___x_3174_; lean_object* v___x_3175_; lean_object* v___x_3176_; size_t v_sz_3177_; lean_object* v___x_3178_; lean_object* v___x_3179_; 
v_a_3169_ = lean_ctor_get(v___x_3168_, 0);
lean_inc(v_a_3169_);
lean_dec_ref_known(v___x_3168_, 1);
lean_inc(v___x_3091_);
v___x_3170_ = l_Lean_mkCasesOnName(v___x_3091_);
lean_inc_ref(v___x_3155_);
v___x_3171_ = lean_array_push(v___x_3155_, v_a_3165_);
lean_inc_ref(v_params_3086_);
v___x_3172_ = l_Array_append___redArg(v_params_3086_, v___x_3171_);
lean_dec_ref(v___x_3171_);
v___x_3173_ = l_Array_append___redArg(v___x_3172_, v_indices_3089_);
v___x_3174_ = lean_array_push(v___x_3155_, v_a_3169_);
v___x_3175_ = l_Array_append___redArg(v___x_3173_, v___x_3174_);
lean_dec_ref(v___x_3174_);
v___x_3176_ = l_Array_append___redArg(v___x_3175_, v_a_3135_);
lean_dec(v_a_3135_);
v_sz_3177_ = lean_array_size(v___x_3176_);
v___x_3178_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_ComputedFields_overrideComputedFields_spec__1(v_sz_3177_, v___x_3129_, v___x_3176_);
v___x_3179_ = l_Lean_Meta_mkAppOptM(v___x_3170_, v___x_3178_, v___y_3098_, v___y_3099_, v___y_3100_, v___y_3101_);
if (lean_obj_tag(v___x_3179_) == 0)
{
lean_object* v_a_3180_; lean_object* v___x_3181_; 
v_a_3180_ = lean_ctor_get(v___x_3179_, 0);
lean_inc(v_a_3180_);
lean_dec_ref_known(v___x_3179_, 1);
v___x_3181_ = l_Lean_Meta_mkLambdaFVars(v___x_3157_, v_a_3180_, v___x_3126_, v___x_3113_, v___x_3126_, v___x_3113_, v___x_3158_, v___y_3098_, v___y_3099_, v___y_3100_, v___y_3101_);
lean_dec_ref(v___x_3157_);
if (lean_obj_tag(v___x_3181_) == 0)
{
lean_object* v_a_3182_; lean_object* v___x_3183_; lean_object* v___x_3184_; uint8_t v___x_3185_; lean_object* v___x_3186_; lean_object* v___x_3187_; lean_object* v___x_3188_; lean_object* v___x_3189_; lean_object* v___x_3190_; 
v_a_3182_ = lean_ctor_get(v___x_3181_, 0);
lean_inc(v_a_3182_);
lean_dec_ref_known(v___x_3181_, 1);
lean_inc(v_levelParams_3092_);
lean_inc_n(v___x_3137_, 2);
v___x_3183_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_3183_, 0, v___x_3137_);
lean_ctor_set(v___x_3183_, 1, v_levelParams_3092_);
lean_ctor_set(v___x_3183_, 2, v_a_3160_);
v___x_3184_ = lean_box(0);
v___x_3185_ = 0;
v___x_3186_ = lean_box(0);
v___x_3187_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3187_, 0, v___x_3137_);
lean_ctor_set(v___x_3187_, 1, v___x_3186_);
v___x_3188_ = lean_alloc_ctor(0, 4, 1);
lean_ctor_set(v___x_3188_, 0, v___x_3183_);
lean_ctor_set(v___x_3188_, 1, v_a_3182_);
lean_ctor_set(v___x_3188_, 2, v___x_3184_);
lean_ctor_set(v___x_3188_, 3, v___x_3187_);
lean_ctor_set_uint8(v___x_3188_, sizeof(void*)*4, v___x_3185_);
v___x_3189_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3189_, 0, v___x_3188_);
v___x_3190_ = l_Lean_addDecl(v___x_3189_, v___x_3126_, v___y_3100_, v___y_3101_);
if (lean_obj_tag(v___x_3190_) == 0)
{
lean_object* v___x_3191_; lean_object* v_env_3192_; lean_object* v___x_3193_; 
lean_dec_ref_known(v___x_3190_, 1);
v___x_3191_ = lean_st_ref_get(v___y_3101_);
v_env_3192_ = lean_ctor_get(v___x_3191_, 0);
lean_inc_ref(v_env_3192_);
lean_dec(v___x_3191_);
lean_inc(v_a_3118_);
v___x_3193_ = l_Lean_Compiler_getInlineAttribute_x3f(v_env_3192_, v_a_3118_);
lean_dec_ref(v_env_3192_);
if (lean_obj_tag(v___x_3193_) == 1)
{
lean_object* v_val_3194_; uint8_t v___x_3195_; lean_object* v___x_3196_; 
v_val_3194_ = lean_ctor_get(v___x_3193_, 0);
lean_inc(v_val_3194_);
lean_dec_ref_known(v___x_3193_, 1);
v___x_3195_ = lean_unbox(v_val_3194_);
lean_dec(v_val_3194_);
lean_inc(v___x_3137_);
v___x_3196_ = l_Lean_Meta_setInlineAttribute(v___x_3137_, v___x_3195_, v___y_3098_, v___y_3099_, v___y_3100_, v___y_3101_);
if (lean_obj_tag(v___x_3196_) == 0)
{
lean_dec_ref_known(v___x_3196_, 1);
v___y_3139_ = v___y_3097_;
v___y_3140_ = v___y_3098_;
v___y_3141_ = v___y_3099_;
v___y_3142_ = v___y_3100_;
v___y_3143_ = v___y_3101_;
goto v___jp_3138_;
}
else
{
lean_object* v_a_3197_; lean_object* v___x_3199_; uint8_t v_isShared_3200_; uint8_t v_isSharedCheck_3204_; 
lean_dec(v___x_3137_);
lean_dec_ref(v___x_3123_);
lean_dec(v_levelParams_3092_);
lean_dec(v___x_3091_);
lean_dec_ref(v_xImpl_3090_);
lean_dec_ref(v_indices_3089_);
lean_dec_ref(v___x_3088_);
lean_dec_ref(v_val_3087_);
lean_dec_ref(v_params_3086_);
lean_dec_ref(v_compFieldVars_3085_);
lean_dec(v_lparams_3084_);
lean_dec(v_ctors_3083_);
v_a_3197_ = lean_ctor_get(v___x_3196_, 0);
v_isSharedCheck_3204_ = !lean_is_exclusive(v___x_3196_);
if (v_isSharedCheck_3204_ == 0)
{
v___x_3199_ = v___x_3196_;
v_isShared_3200_ = v_isSharedCheck_3204_;
goto v_resetjp_3198_;
}
else
{
lean_inc(v_a_3197_);
lean_dec(v___x_3196_);
v___x_3199_ = lean_box(0);
v_isShared_3200_ = v_isSharedCheck_3204_;
goto v_resetjp_3198_;
}
v_resetjp_3198_:
{
lean_object* v___x_3202_; 
if (v_isShared_3200_ == 0)
{
v___x_3202_ = v___x_3199_;
goto v_reusejp_3201_;
}
else
{
lean_object* v_reuseFailAlloc_3203_; 
v_reuseFailAlloc_3203_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3203_, 0, v_a_3197_);
v___x_3202_ = v_reuseFailAlloc_3203_;
goto v_reusejp_3201_;
}
v_reusejp_3201_:
{
return v___x_3202_;
}
}
}
}
else
{
lean_dec(v___x_3193_);
v___y_3139_ = v___y_3097_;
v___y_3140_ = v___y_3098_;
v___y_3141_ = v___y_3099_;
v___y_3142_ = v___y_3100_;
v___y_3143_ = v___y_3101_;
goto v___jp_3138_;
}
}
else
{
lean_object* v_a_3205_; lean_object* v___x_3207_; uint8_t v_isShared_3208_; uint8_t v_isSharedCheck_3212_; 
lean_dec(v___x_3137_);
lean_dec_ref(v___x_3123_);
lean_dec(v_levelParams_3092_);
lean_dec(v___x_3091_);
lean_dec_ref(v_xImpl_3090_);
lean_dec_ref(v_indices_3089_);
lean_dec_ref(v___x_3088_);
lean_dec_ref(v_val_3087_);
lean_dec_ref(v_params_3086_);
lean_dec_ref(v_compFieldVars_3085_);
lean_dec(v_lparams_3084_);
lean_dec(v_ctors_3083_);
v_a_3205_ = lean_ctor_get(v___x_3190_, 0);
v_isSharedCheck_3212_ = !lean_is_exclusive(v___x_3190_);
if (v_isSharedCheck_3212_ == 0)
{
v___x_3207_ = v___x_3190_;
v_isShared_3208_ = v_isSharedCheck_3212_;
goto v_resetjp_3206_;
}
else
{
lean_inc(v_a_3205_);
lean_dec(v___x_3190_);
v___x_3207_ = lean_box(0);
v_isShared_3208_ = v_isSharedCheck_3212_;
goto v_resetjp_3206_;
}
v_resetjp_3206_:
{
lean_object* v___x_3210_; 
if (v_isShared_3208_ == 0)
{
v___x_3210_ = v___x_3207_;
goto v_reusejp_3209_;
}
else
{
lean_object* v_reuseFailAlloc_3211_; 
v_reuseFailAlloc_3211_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3211_, 0, v_a_3205_);
v___x_3210_ = v_reuseFailAlloc_3211_;
goto v_reusejp_3209_;
}
v_reusejp_3209_:
{
return v___x_3210_;
}
}
}
}
else
{
lean_object* v_a_3213_; lean_object* v___x_3215_; uint8_t v_isShared_3216_; uint8_t v_isSharedCheck_3220_; 
lean_dec(v_a_3160_);
lean_dec(v___x_3137_);
lean_dec_ref(v___x_3123_);
lean_dec(v_levelParams_3092_);
lean_dec(v___x_3091_);
lean_dec_ref(v_xImpl_3090_);
lean_dec_ref(v_indices_3089_);
lean_dec_ref(v___x_3088_);
lean_dec_ref(v_val_3087_);
lean_dec_ref(v_params_3086_);
lean_dec_ref(v_compFieldVars_3085_);
lean_dec(v_lparams_3084_);
lean_dec(v_ctors_3083_);
v_a_3213_ = lean_ctor_get(v___x_3181_, 0);
v_isSharedCheck_3220_ = !lean_is_exclusive(v___x_3181_);
if (v_isSharedCheck_3220_ == 0)
{
v___x_3215_ = v___x_3181_;
v_isShared_3216_ = v_isSharedCheck_3220_;
goto v_resetjp_3214_;
}
else
{
lean_inc(v_a_3213_);
lean_dec(v___x_3181_);
v___x_3215_ = lean_box(0);
v_isShared_3216_ = v_isSharedCheck_3220_;
goto v_resetjp_3214_;
}
v_resetjp_3214_:
{
lean_object* v___x_3218_; 
if (v_isShared_3216_ == 0)
{
v___x_3218_ = v___x_3215_;
goto v_reusejp_3217_;
}
else
{
lean_object* v_reuseFailAlloc_3219_; 
v_reuseFailAlloc_3219_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3219_, 0, v_a_3213_);
v___x_3218_ = v_reuseFailAlloc_3219_;
goto v_reusejp_3217_;
}
v_reusejp_3217_:
{
return v___x_3218_;
}
}
}
}
else
{
lean_object* v_a_3221_; lean_object* v___x_3223_; uint8_t v_isShared_3224_; uint8_t v_isSharedCheck_3228_; 
lean_dec(v_a_3160_);
lean_dec_ref(v___x_3157_);
lean_dec(v___x_3137_);
lean_dec_ref(v___x_3123_);
lean_dec(v_levelParams_3092_);
lean_dec(v___x_3091_);
lean_dec_ref(v_xImpl_3090_);
lean_dec_ref(v_indices_3089_);
lean_dec_ref(v___x_3088_);
lean_dec_ref(v_val_3087_);
lean_dec_ref(v_params_3086_);
lean_dec_ref(v_compFieldVars_3085_);
lean_dec(v_lparams_3084_);
lean_dec(v_ctors_3083_);
v_a_3221_ = lean_ctor_get(v___x_3179_, 0);
v_isSharedCheck_3228_ = !lean_is_exclusive(v___x_3179_);
if (v_isSharedCheck_3228_ == 0)
{
v___x_3223_ = v___x_3179_;
v_isShared_3224_ = v_isSharedCheck_3228_;
goto v_resetjp_3222_;
}
else
{
lean_inc(v_a_3221_);
lean_dec(v___x_3179_);
v___x_3223_ = lean_box(0);
v_isShared_3224_ = v_isSharedCheck_3228_;
goto v_resetjp_3222_;
}
v_resetjp_3222_:
{
lean_object* v___x_3226_; 
if (v_isShared_3224_ == 0)
{
v___x_3226_ = v___x_3223_;
goto v_reusejp_3225_;
}
else
{
lean_object* v_reuseFailAlloc_3227_; 
v_reuseFailAlloc_3227_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3227_, 0, v_a_3221_);
v___x_3226_ = v_reuseFailAlloc_3227_;
goto v_reusejp_3225_;
}
v_reusejp_3225_:
{
return v___x_3226_;
}
}
}
}
else
{
lean_object* v_a_3229_; lean_object* v___x_3231_; uint8_t v_isShared_3232_; uint8_t v_isSharedCheck_3236_; 
lean_dec(v_a_3165_);
lean_dec(v_a_3160_);
lean_dec_ref(v___x_3157_);
lean_dec_ref(v___x_3155_);
lean_dec(v___x_3137_);
lean_dec(v_a_3135_);
lean_dec_ref(v___x_3123_);
lean_dec(v_levelParams_3092_);
lean_dec(v___x_3091_);
lean_dec_ref(v_xImpl_3090_);
lean_dec_ref(v_indices_3089_);
lean_dec_ref(v___x_3088_);
lean_dec_ref(v_val_3087_);
lean_dec_ref(v_params_3086_);
lean_dec_ref(v_compFieldVars_3085_);
lean_dec(v_lparams_3084_);
lean_dec(v_ctors_3083_);
v_a_3229_ = lean_ctor_get(v___x_3168_, 0);
v_isSharedCheck_3236_ = !lean_is_exclusive(v___x_3168_);
if (v_isSharedCheck_3236_ == 0)
{
v___x_3231_ = v___x_3168_;
v_isShared_3232_ = v_isSharedCheck_3236_;
goto v_resetjp_3230_;
}
else
{
lean_inc(v_a_3229_);
lean_dec(v___x_3168_);
v___x_3231_ = lean_box(0);
v_isShared_3232_ = v_isSharedCheck_3236_;
goto v_resetjp_3230_;
}
v_resetjp_3230_:
{
lean_object* v___x_3234_; 
if (v_isShared_3232_ == 0)
{
v___x_3234_ = v___x_3231_;
goto v_reusejp_3233_;
}
else
{
lean_object* v_reuseFailAlloc_3235_; 
v_reuseFailAlloc_3235_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3235_, 0, v_a_3229_);
v___x_3234_ = v_reuseFailAlloc_3235_;
goto v_reusejp_3233_;
}
v_reusejp_3233_:
{
return v___x_3234_;
}
}
}
}
else
{
lean_object* v_a_3237_; lean_object* v___x_3239_; uint8_t v_isShared_3240_; uint8_t v_isSharedCheck_3244_; 
lean_dec(v_a_3165_);
lean_dec(v_a_3160_);
lean_dec_ref(v___x_3157_);
lean_dec_ref(v___x_3155_);
lean_dec(v___x_3137_);
lean_dec(v_a_3135_);
lean_dec_ref(v___x_3123_);
lean_dec(v_levelParams_3092_);
lean_dec(v___x_3091_);
lean_dec_ref(v_xImpl_3090_);
lean_dec_ref(v_indices_3089_);
lean_dec_ref(v___x_3088_);
lean_dec_ref(v_val_3087_);
lean_dec_ref(v_params_3086_);
lean_dec_ref(v_compFieldVars_3085_);
lean_dec(v_lparams_3084_);
lean_dec(v_ctors_3083_);
v_a_3237_ = lean_ctor_get(v___x_3166_, 0);
v_isSharedCheck_3244_ = !lean_is_exclusive(v___x_3166_);
if (v_isSharedCheck_3244_ == 0)
{
v___x_3239_ = v___x_3166_;
v_isShared_3240_ = v_isSharedCheck_3244_;
goto v_resetjp_3238_;
}
else
{
lean_inc(v_a_3237_);
lean_dec(v___x_3166_);
v___x_3239_ = lean_box(0);
v_isShared_3240_ = v_isSharedCheck_3244_;
goto v_resetjp_3238_;
}
v_resetjp_3238_:
{
lean_object* v___x_3242_; 
if (v_isShared_3240_ == 0)
{
v___x_3242_ = v___x_3239_;
goto v_reusejp_3241_;
}
else
{
lean_object* v_reuseFailAlloc_3243_; 
v_reuseFailAlloc_3243_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3243_, 0, v_a_3237_);
v___x_3242_ = v_reuseFailAlloc_3243_;
goto v_reusejp_3241_;
}
v_reusejp_3241_:
{
return v___x_3242_;
}
}
}
}
else
{
lean_object* v_a_3245_; lean_object* v___x_3247_; uint8_t v_isShared_3248_; uint8_t v_isSharedCheck_3252_; 
lean_dec(v_a_3160_);
lean_dec_ref(v___x_3157_);
lean_dec_ref(v___x_3155_);
lean_dec(v___x_3137_);
lean_dec(v_a_3135_);
lean_dec_ref(v___x_3123_);
lean_dec(v_levelParams_3092_);
lean_dec(v___x_3091_);
lean_dec_ref(v_xImpl_3090_);
lean_dec_ref(v_indices_3089_);
lean_dec_ref(v___x_3088_);
lean_dec_ref(v_val_3087_);
lean_dec_ref(v_params_3086_);
lean_dec_ref(v_compFieldVars_3085_);
lean_dec(v_lparams_3084_);
lean_dec(v_ctors_3083_);
v_a_3245_ = lean_ctor_get(v___x_3164_, 0);
v_isSharedCheck_3252_ = !lean_is_exclusive(v___x_3164_);
if (v_isSharedCheck_3252_ == 0)
{
v___x_3247_ = v___x_3164_;
v_isShared_3248_ = v_isSharedCheck_3252_;
goto v_resetjp_3246_;
}
else
{
lean_inc(v_a_3245_);
lean_dec(v___x_3164_);
v___x_3247_ = lean_box(0);
v_isShared_3248_ = v_isSharedCheck_3252_;
goto v_resetjp_3246_;
}
v_resetjp_3246_:
{
lean_object* v___x_3250_; 
if (v_isShared_3248_ == 0)
{
v___x_3250_ = v___x_3247_;
goto v_reusejp_3249_;
}
else
{
lean_object* v_reuseFailAlloc_3251_; 
v_reuseFailAlloc_3251_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3251_, 0, v_a_3245_);
v___x_3250_ = v_reuseFailAlloc_3251_;
goto v_reusejp_3249_;
}
v_reusejp_3249_:
{
return v___x_3250_;
}
}
}
}
else
{
lean_object* v_a_3253_; lean_object* v___x_3255_; uint8_t v_isShared_3256_; uint8_t v_isSharedCheck_3260_; 
lean_dec(v_a_3160_);
lean_dec_ref(v___x_3157_);
lean_dec_ref(v___x_3155_);
lean_dec(v___x_3137_);
lean_dec(v_a_3135_);
lean_dec_ref(v___x_3123_);
lean_dec(v_levelParams_3092_);
lean_dec(v___x_3091_);
lean_dec_ref(v_xImpl_3090_);
lean_dec_ref(v_indices_3089_);
lean_dec_ref(v___x_3088_);
lean_dec_ref(v_val_3087_);
lean_dec_ref(v_params_3086_);
lean_dec_ref(v_compFieldVars_3085_);
lean_dec(v_lparams_3084_);
lean_dec(v_ctors_3083_);
v_a_3253_ = lean_ctor_get(v___x_3161_, 0);
v_isSharedCheck_3260_ = !lean_is_exclusive(v___x_3161_);
if (v_isSharedCheck_3260_ == 0)
{
v___x_3255_ = v___x_3161_;
v_isShared_3256_ = v_isSharedCheck_3260_;
goto v_resetjp_3254_;
}
else
{
lean_inc(v_a_3253_);
lean_dec(v___x_3161_);
v___x_3255_ = lean_box(0);
v_isShared_3256_ = v_isSharedCheck_3260_;
goto v_resetjp_3254_;
}
v_resetjp_3254_:
{
lean_object* v___x_3258_; 
if (v_isShared_3256_ == 0)
{
v___x_3258_ = v___x_3255_;
goto v_reusejp_3257_;
}
else
{
lean_object* v_reuseFailAlloc_3259_; 
v_reuseFailAlloc_3259_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3259_, 0, v_a_3253_);
v___x_3258_ = v_reuseFailAlloc_3259_;
goto v_reusejp_3257_;
}
v_reusejp_3257_:
{
return v___x_3258_;
}
}
}
}
else
{
lean_object* v_a_3261_; lean_object* v___x_3263_; uint8_t v_isShared_3264_; uint8_t v_isSharedCheck_3268_; 
lean_dec_ref(v___x_3157_);
lean_dec_ref(v___x_3155_);
lean_dec(v___x_3137_);
lean_dec(v_a_3135_);
lean_dec_ref(v___x_3123_);
lean_dec(v___x_3119_);
lean_dec(v_levelParams_3092_);
lean_dec(v___x_3091_);
lean_dec_ref(v_xImpl_3090_);
lean_dec_ref(v_indices_3089_);
lean_dec_ref(v___x_3088_);
lean_dec_ref(v_val_3087_);
lean_dec_ref(v_params_3086_);
lean_dec_ref(v_compFieldVars_3085_);
lean_dec(v_lparams_3084_);
lean_dec(v_ctors_3083_);
v_a_3261_ = lean_ctor_get(v___x_3159_, 0);
v_isSharedCheck_3268_ = !lean_is_exclusive(v___x_3159_);
if (v_isSharedCheck_3268_ == 0)
{
v___x_3263_ = v___x_3159_;
v_isShared_3264_ = v_isSharedCheck_3268_;
goto v_resetjp_3262_;
}
else
{
lean_inc(v_a_3261_);
lean_dec(v___x_3159_);
v___x_3263_ = lean_box(0);
v_isShared_3264_ = v_isSharedCheck_3268_;
goto v_resetjp_3262_;
}
v_resetjp_3262_:
{
lean_object* v___x_3266_; 
if (v_isShared_3264_ == 0)
{
v___x_3266_ = v___x_3263_;
goto v_reusejp_3265_;
}
else
{
lean_object* v_reuseFailAlloc_3267_; 
v_reuseFailAlloc_3267_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3267_, 0, v_a_3261_);
v___x_3266_ = v_reuseFailAlloc_3267_;
goto v_reusejp_3265_;
}
v_reusejp_3265_:
{
return v___x_3266_;
}
}
}
}
else
{
lean_object* v_a_3269_; lean_object* v___x_3271_; uint8_t v_isShared_3272_; uint8_t v_isSharedCheck_3276_; 
lean_dec(v___x_3137_);
lean_dec(v_a_3135_);
lean_dec_ref(v___x_3123_);
lean_dec(v___x_3119_);
lean_dec(v_levelParams_3092_);
lean_dec(v___x_3091_);
lean_dec_ref(v_xImpl_3090_);
lean_dec_ref(v_indices_3089_);
lean_dec_ref(v___x_3088_);
lean_dec_ref(v_val_3087_);
lean_dec_ref(v_params_3086_);
lean_dec_ref(v_compFieldVars_3085_);
lean_dec(v_lparams_3084_);
lean_dec(v_ctors_3083_);
v_a_3269_ = lean_ctor_get(v___x_3153_, 0);
v_isSharedCheck_3276_ = !lean_is_exclusive(v___x_3153_);
if (v_isSharedCheck_3276_ == 0)
{
v___x_3271_ = v___x_3153_;
v_isShared_3272_ = v_isSharedCheck_3276_;
goto v_resetjp_3270_;
}
else
{
lean_inc(v_a_3269_);
lean_dec(v___x_3153_);
v___x_3271_ = lean_box(0);
v_isShared_3272_ = v_isSharedCheck_3276_;
goto v_resetjp_3270_;
}
v_resetjp_3270_:
{
lean_object* v___x_3274_; 
if (v_isShared_3272_ == 0)
{
v___x_3274_ = v___x_3271_;
goto v_reusejp_3273_;
}
else
{
lean_object* v_reuseFailAlloc_3275_; 
v_reuseFailAlloc_3275_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3275_, 0, v_a_3269_);
v___x_3274_ = v_reuseFailAlloc_3275_;
goto v_reusejp_3273_;
}
v_reusejp_3273_:
{
return v___x_3274_;
}
}
}
v___jp_3138_:
{
lean_object* v___x_3144_; 
lean_inc(v_a_3118_);
v___x_3144_ = l_Lean_setImplementedBy___at___00Lean_Elab_ComputedFields_overrideCasesOn_spec__6(v_a_3118_, v___x_3137_, v___y_3139_, v___y_3140_, v___y_3141_, v___y_3142_, v___y_3143_);
if (lean_obj_tag(v___x_3144_) == 0)
{
lean_dec_ref_known(v___x_3144_, 1);
v_a_3104_ = v___x_3123_;
goto v___jp_3103_;
}
else
{
lean_object* v_a_3145_; lean_object* v___x_3147_; uint8_t v_isShared_3148_; uint8_t v_isSharedCheck_3152_; 
lean_dec_ref(v___x_3123_);
lean_dec(v_levelParams_3092_);
lean_dec(v___x_3091_);
lean_dec_ref(v_xImpl_3090_);
lean_dec_ref(v_indices_3089_);
lean_dec_ref(v___x_3088_);
lean_dec_ref(v_val_3087_);
lean_dec_ref(v_params_3086_);
lean_dec_ref(v_compFieldVars_3085_);
lean_dec(v_lparams_3084_);
lean_dec(v_ctors_3083_);
v_a_3145_ = lean_ctor_get(v___x_3144_, 0);
v_isSharedCheck_3152_ = !lean_is_exclusive(v___x_3144_);
if (v_isSharedCheck_3152_ == 0)
{
v___x_3147_ = v___x_3144_;
v_isShared_3148_ = v_isSharedCheck_3152_;
goto v_resetjp_3146_;
}
else
{
lean_inc(v_a_3145_);
lean_dec(v___x_3144_);
v___x_3147_ = lean_box(0);
v_isShared_3148_ = v_isSharedCheck_3152_;
goto v_resetjp_3146_;
}
v_resetjp_3146_:
{
lean_object* v___x_3150_; 
if (v_isShared_3148_ == 0)
{
v___x_3150_ = v___x_3147_;
goto v_reusejp_3149_;
}
else
{
lean_object* v_reuseFailAlloc_3151_; 
v_reuseFailAlloc_3151_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3151_, 0, v_a_3145_);
v___x_3150_ = v_reuseFailAlloc_3151_;
goto v_reusejp_3149_;
}
v_reusejp_3149_:
{
return v___x_3150_;
}
}
}
}
}
else
{
lean_object* v_a_3277_; lean_object* v___x_3279_; uint8_t v_isShared_3280_; uint8_t v_isSharedCheck_3284_; 
lean_dec_ref(v___x_3123_);
lean_dec(v___x_3119_);
lean_dec(v_levelParams_3092_);
lean_dec(v___x_3091_);
lean_dec_ref(v_xImpl_3090_);
lean_dec_ref(v_indices_3089_);
lean_dec_ref(v___x_3088_);
lean_dec_ref(v_val_3087_);
lean_dec_ref(v_params_3086_);
lean_dec_ref(v_compFieldVars_3085_);
lean_dec(v_lparams_3084_);
lean_dec(v_ctors_3083_);
v_a_3277_ = lean_ctor_get(v___x_3134_, 0);
v_isSharedCheck_3284_ = !lean_is_exclusive(v___x_3134_);
if (v_isSharedCheck_3284_ == 0)
{
v___x_3279_ = v___x_3134_;
v_isShared_3280_ = v_isSharedCheck_3284_;
goto v_resetjp_3278_;
}
else
{
lean_inc(v_a_3277_);
lean_dec(v___x_3134_);
v___x_3279_ = lean_box(0);
v_isShared_3280_ = v_isSharedCheck_3284_;
goto v_resetjp_3278_;
}
v_resetjp_3278_:
{
lean_object* v___x_3282_; 
if (v_isShared_3280_ == 0)
{
v___x_3282_ = v___x_3279_;
goto v_reusejp_3281_;
}
else
{
lean_object* v_reuseFailAlloc_3283_; 
v_reuseFailAlloc_3283_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3283_, 0, v_a_3277_);
v___x_3282_ = v_reuseFailAlloc_3283_;
goto v_reusejp_3281_;
}
v_reusejp_3281_:
{
return v___x_3282_;
}
}
}
}
else
{
lean_object* v___x_3285_; lean_object* v___x_3286_; lean_object* v___x_3287_; 
lean_dec(v___x_3119_);
lean_dec(v_stop_3112_);
lean_dec(v_start_3111_);
v___x_3285_ = lean_mk_empty_array_with_capacity(v___x_3120_);
lean_inc(v_a_3118_);
v___x_3286_ = lean_array_push(v___x_3285_, v_a_3118_);
v___x_3287_ = l_Lean_compileDecls(v___x_3286_, v___x_3113_, v___y_3100_, v___y_3101_);
if (lean_obj_tag(v___x_3287_) == 0)
{
lean_dec_ref_known(v___x_3287_, 1);
v_a_3104_ = v___x_3123_;
goto v___jp_3103_;
}
else
{
lean_object* v_a_3288_; lean_object* v___x_3290_; uint8_t v_isShared_3291_; uint8_t v_isSharedCheck_3295_; 
lean_dec_ref(v___x_3123_);
lean_dec(v_levelParams_3092_);
lean_dec(v___x_3091_);
lean_dec_ref(v_xImpl_3090_);
lean_dec_ref(v_indices_3089_);
lean_dec_ref(v___x_3088_);
lean_dec_ref(v_val_3087_);
lean_dec_ref(v_params_3086_);
lean_dec_ref(v_compFieldVars_3085_);
lean_dec(v_lparams_3084_);
lean_dec(v_ctors_3083_);
v_a_3288_ = lean_ctor_get(v___x_3287_, 0);
v_isSharedCheck_3295_ = !lean_is_exclusive(v___x_3287_);
if (v_isSharedCheck_3295_ == 0)
{
v___x_3290_ = v___x_3287_;
v_isShared_3291_ = v_isSharedCheck_3295_;
goto v_resetjp_3289_;
}
else
{
lean_inc(v_a_3288_);
lean_dec(v___x_3287_);
v___x_3290_ = lean_box(0);
v_isShared_3291_ = v_isSharedCheck_3295_;
goto v_resetjp_3289_;
}
v_resetjp_3289_:
{
lean_object* v___x_3293_; 
if (v_isShared_3291_ == 0)
{
v___x_3293_ = v___x_3290_;
goto v_reusejp_3292_;
}
else
{
lean_object* v_reuseFailAlloc_3294_; 
v_reuseFailAlloc_3294_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3294_, 0, v_a_3288_);
v___x_3293_ = v_reuseFailAlloc_3294_;
goto v_reusejp_3292_;
}
v_reusejp_3292_:
{
return v___x_3293_;
}
}
}
}
}
}
}
}
v___jp_3103_:
{
size_t v___x_3105_; size_t v___x_3106_; 
v___x_3105_ = ((size_t)1ULL);
v___x_3106_ = lean_usize_add(v_i_3095_, v___x_3105_);
v_i_3095_ = v___x_3106_;
v_b_3096_ = v_a_3104_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_ComputedFields_overrideComputedFields_spec__2_spec__2___boxed(lean_object** _args){
lean_object* v_ctors_3301_ = _args[0];
lean_object* v_lparams_3302_ = _args[1];
lean_object* v_compFieldVars_3303_ = _args[2];
lean_object* v_params_3304_ = _args[3];
lean_object* v_val_3305_ = _args[4];
lean_object* v___x_3306_ = _args[5];
lean_object* v_indices_3307_ = _args[6];
lean_object* v_xImpl_3308_ = _args[7];
lean_object* v___x_3309_ = _args[8];
lean_object* v_levelParams_3310_ = _args[9];
lean_object* v_as_3311_ = _args[10];
lean_object* v_sz_3312_ = _args[11];
lean_object* v_i_3313_ = _args[12];
lean_object* v_b_3314_ = _args[13];
lean_object* v___y_3315_ = _args[14];
lean_object* v___y_3316_ = _args[15];
lean_object* v___y_3317_ = _args[16];
lean_object* v___y_3318_ = _args[17];
lean_object* v___y_3319_ = _args[18];
lean_object* v___y_3320_ = _args[19];
_start:
{
size_t v_sz_boxed_3321_; size_t v_i_boxed_3322_; lean_object* v_res_3323_; 
v_sz_boxed_3321_ = lean_unbox_usize(v_sz_3312_);
lean_dec(v_sz_3312_);
v_i_boxed_3322_ = lean_unbox_usize(v_i_3313_);
lean_dec(v_i_3313_);
v_res_3323_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_ComputedFields_overrideComputedFields_spec__2_spec__2(v_ctors_3301_, v_lparams_3302_, v_compFieldVars_3303_, v_params_3304_, v_val_3305_, v___x_3306_, v_indices_3307_, v_xImpl_3308_, v___x_3309_, v_levelParams_3310_, v_as_3311_, v_sz_boxed_3321_, v_i_boxed_3322_, v_b_3314_, v___y_3315_, v___y_3316_, v___y_3317_, v___y_3318_, v___y_3319_);
lean_dec(v___y_3319_);
lean_dec_ref(v___y_3318_);
lean_dec(v___y_3317_);
lean_dec_ref(v___y_3316_);
lean_dec_ref(v___y_3315_);
lean_dec_ref(v_as_3311_);
return v_res_3323_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_ComputedFields_overrideComputedFields_spec__2(lean_object* v_lparams_3324_, lean_object* v_compFieldVars_3325_, lean_object* v_params_3326_, lean_object* v_ctors_3327_, lean_object* v_val_3328_, lean_object* v___x_3329_, lean_object* v_indices_3330_, lean_object* v_xImpl_3331_, lean_object* v___x_3332_, lean_object* v_levelParams_3333_, lean_object* v_as_3334_, size_t v_sz_3335_, size_t v_i_3336_, lean_object* v_b_3337_, lean_object* v___y_3338_, lean_object* v___y_3339_, lean_object* v___y_3340_, lean_object* v___y_3341_, lean_object* v___y_3342_){
_start:
{
lean_object* v_a_3345_; uint8_t v___x_3349_; 
v___x_3349_ = lean_usize_dec_lt(v_i_3336_, v_sz_3335_);
if (v___x_3349_ == 0)
{
lean_object* v___x_3350_; 
lean_dec(v_levelParams_3333_);
lean_dec(v___x_3332_);
lean_dec_ref(v_xImpl_3331_);
lean_dec_ref(v_indices_3330_);
lean_dec_ref(v___x_3329_);
lean_dec_ref(v_val_3328_);
lean_dec(v_ctors_3327_);
lean_dec_ref(v_params_3326_);
lean_dec_ref(v_compFieldVars_3325_);
lean_dec(v_lparams_3324_);
v___x_3350_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3350_, 0, v_b_3337_);
return v___x_3350_;
}
else
{
lean_object* v_array_3351_; lean_object* v_start_3352_; lean_object* v_stop_3353_; uint8_t v___x_3354_; 
v_array_3351_ = lean_ctor_get(v_b_3337_, 0);
v_start_3352_ = lean_ctor_get(v_b_3337_, 1);
v_stop_3353_ = lean_ctor_get(v_b_3337_, 2);
v___x_3354_ = lean_nat_dec_lt(v_start_3352_, v_stop_3353_);
if (v___x_3354_ == 0)
{
lean_object* v___x_3355_; 
lean_dec(v_levelParams_3333_);
lean_dec(v___x_3332_);
lean_dec_ref(v_xImpl_3331_);
lean_dec_ref(v_indices_3330_);
lean_dec_ref(v___x_3329_);
lean_dec_ref(v_val_3328_);
lean_dec(v_ctors_3327_);
lean_dec_ref(v_params_3326_);
lean_dec_ref(v_compFieldVars_3325_);
lean_dec(v_lparams_3324_);
v___x_3355_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3355_, 0, v_b_3337_);
return v___x_3355_;
}
else
{
lean_object* v___x_3357_; uint8_t v_isShared_3358_; uint8_t v_isSharedCheck_3538_; 
lean_inc(v_stop_3353_);
lean_inc(v_start_3352_);
lean_inc_ref(v_array_3351_);
v_isSharedCheck_3538_ = !lean_is_exclusive(v_b_3337_);
if (v_isSharedCheck_3538_ == 0)
{
lean_object* v_unused_3539_; lean_object* v_unused_3540_; lean_object* v_unused_3541_; 
v_unused_3539_ = lean_ctor_get(v_b_3337_, 2);
lean_dec(v_unused_3539_);
v_unused_3540_ = lean_ctor_get(v_b_3337_, 1);
lean_dec(v_unused_3540_);
v_unused_3541_ = lean_ctor_get(v_b_3337_, 0);
lean_dec(v_unused_3541_);
v___x_3357_ = v_b_3337_;
v_isShared_3358_ = v_isSharedCheck_3538_;
goto v_resetjp_3356_;
}
else
{
lean_dec(v_b_3337_);
v___x_3357_ = lean_box(0);
v_isShared_3358_ = v_isSharedCheck_3538_;
goto v_resetjp_3356_;
}
v_resetjp_3356_:
{
lean_object* v_a_3359_; lean_object* v___x_3360_; lean_object* v___x_3361_; lean_object* v___x_3362_; lean_object* v___x_3364_; 
v_a_3359_ = lean_array_uget_borrowed(v_as_3334_, v_i_3336_);
v___x_3360_ = lean_array_fget(v_array_3351_, v_start_3352_);
v___x_3361_ = lean_unsigned_to_nat(1u);
v___x_3362_ = lean_nat_add(v_start_3352_, v___x_3361_);
lean_inc(v_stop_3353_);
if (v_isShared_3358_ == 0)
{
lean_ctor_set(v___x_3357_, 1, v___x_3362_);
v___x_3364_ = v___x_3357_;
goto v_reusejp_3363_;
}
else
{
lean_object* v_reuseFailAlloc_3537_; 
v_reuseFailAlloc_3537_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_3537_, 0, v_array_3351_);
lean_ctor_set(v_reuseFailAlloc_3537_, 1, v___x_3362_);
lean_ctor_set(v_reuseFailAlloc_3537_, 2, v_stop_3353_);
v___x_3364_ = v_reuseFailAlloc_3537_;
goto v_reusejp_3363_;
}
v_reusejp_3363_:
{
lean_object* v___x_3365_; lean_object* v_env_3366_; uint8_t v___x_3367_; 
v___x_3365_ = lean_st_ref_get(v___y_3342_);
v_env_3366_ = lean_ctor_get(v___x_3365_, 0);
lean_inc_ref(v_env_3366_);
lean_dec(v___x_3365_);
lean_inc(v_a_3359_);
v___x_3367_ = l_Lean_isExtern(v_env_3366_, v_a_3359_);
lean_dec_ref(v_env_3366_);
if (v___x_3367_ == 0)
{
lean_object* v___x_3368_; size_t v_sz_3369_; size_t v___x_3370_; lean_object* v___x_3371_; lean_object* v___x_3372_; lean_object* v___x_3373_; lean_object* v___x_3374_; lean_object* v___x_3375_; 
lean_inc(v_ctors_3327_);
v___x_3368_ = lean_array_mk(v_ctors_3327_);
v_sz_3369_ = lean_array_size(v___x_3368_);
v___x_3370_ = ((size_t)0ULL);
v___x_3371_ = lean_box(v___x_3367_);
v___x_3372_ = lean_box_usize(v_sz_3369_);
v___x_3373_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_ComputedFields_overrideComputedFields_spec__2_spec__2___boxed__const__1));
lean_inc(v_a_3359_);
lean_inc_ref(v_params_3326_);
lean_inc(v___x_3360_);
lean_inc_ref(v_compFieldVars_3325_);
lean_inc(v_lparams_3324_);
v___x_3374_ = lean_alloc_closure((void*)(l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_ComputedFields_overrideComputedFields_spec__0___boxed), 17, 11);
lean_closure_set(v___x_3374_, 0, v_lparams_3324_);
lean_closure_set(v___x_3374_, 1, v_compFieldVars_3325_);
lean_closure_set(v___x_3374_, 2, v___x_3360_);
lean_closure_set(v___x_3374_, 3, v_start_3352_);
lean_closure_set(v___x_3374_, 4, v_stop_3353_);
lean_closure_set(v___x_3374_, 5, v_params_3326_);
lean_closure_set(v___x_3374_, 6, v_a_3359_);
lean_closure_set(v___x_3374_, 7, v___x_3371_);
lean_closure_set(v___x_3374_, 8, v___x_3372_);
lean_closure_set(v___x_3374_, 9, v___x_3373_);
lean_closure_set(v___x_3374_, 10, v___x_3368_);
v___x_3375_ = l_Lean_withoutExporting___at___00Lean_Elab_ComputedFields_overrideConstructors_spec__1___redArg(v___x_3374_, v___x_3354_, v___y_3338_, v___y_3339_, v___y_3340_, v___y_3341_, v___y_3342_);
if (lean_obj_tag(v___x_3375_) == 0)
{
lean_object* v_a_3376_; lean_object* v___x_3377_; lean_object* v___x_3378_; lean_object* v___y_3380_; lean_object* v___y_3381_; lean_object* v___y_3382_; lean_object* v___y_3383_; lean_object* v___y_3384_; lean_object* v___x_3394_; 
v_a_3376_ = lean_ctor_get(v___x_3375_, 0);
lean_inc(v_a_3376_);
lean_dec_ref_known(v___x_3375_, 1);
v___x_3377_ = ((lean_object*)(l_Lean_Elab_ComputedFields_overrideCasesOn___closed__1));
lean_inc(v_a_3359_);
v___x_3378_ = l_Lean_Name_append(v_a_3359_, v___x_3377_);
lean_inc(v___x_3360_);
v___x_3394_ = lean_infer_type(v___x_3360_, v___y_3339_, v___y_3340_, v___y_3341_, v___y_3342_);
if (lean_obj_tag(v___x_3394_) == 0)
{
lean_object* v_a_3395_; lean_object* v___x_3396_; lean_object* v___x_3397_; lean_object* v___x_3398_; uint8_t v___x_3399_; lean_object* v___x_3400_; 
v_a_3395_ = lean_ctor_get(v___x_3394_, 0);
lean_inc(v_a_3395_);
lean_dec_ref_known(v___x_3394_, 1);
v___x_3396_ = lean_mk_empty_array_with_capacity(v___x_3361_);
lean_inc_ref(v_val_3328_);
lean_inc_ref(v___x_3396_);
v___x_3397_ = lean_array_push(v___x_3396_, v_val_3328_);
lean_inc_ref(v___x_3329_);
v___x_3398_ = l_Array_append___redArg(v___x_3329_, v___x_3397_);
lean_dec_ref(v___x_3397_);
v___x_3399_ = 1;
v___x_3400_ = l_Lean_Meta_mkForallFVars(v___x_3398_, v_a_3395_, v___x_3367_, v___x_3354_, v___x_3354_, v___x_3399_, v___y_3339_, v___y_3340_, v___y_3341_, v___y_3342_);
if (lean_obj_tag(v___x_3400_) == 0)
{
lean_object* v_a_3401_; lean_object* v___x_3402_; 
v_a_3401_ = lean_ctor_get(v___x_3400_, 0);
lean_inc(v_a_3401_);
lean_dec_ref_known(v___x_3400_, 1);
v___x_3402_ = lean_infer_type(v___x_3360_, v___y_3339_, v___y_3340_, v___y_3341_, v___y_3342_);
if (lean_obj_tag(v___x_3402_) == 0)
{
lean_object* v_a_3403_; lean_object* v___x_3404_; lean_object* v___x_3405_; 
v_a_3403_ = lean_ctor_get(v___x_3402_, 0);
lean_inc(v_a_3403_);
lean_dec_ref_known(v___x_3402_, 1);
lean_inc_ref(v_xImpl_3331_);
lean_inc_ref(v_indices_3330_);
v___x_3404_ = lean_array_push(v_indices_3330_, v_xImpl_3331_);
v___x_3405_ = l_Lean_Meta_mkLambdaFVars(v___x_3404_, v_a_3403_, v___x_3367_, v___x_3354_, v___x_3367_, v___x_3354_, v___x_3399_, v___y_3339_, v___y_3340_, v___y_3341_, v___y_3342_);
lean_dec_ref(v___x_3404_);
if (lean_obj_tag(v___x_3405_) == 0)
{
lean_object* v_a_3406_; lean_object* v___x_3407_; 
v_a_3406_ = lean_ctor_get(v___x_3405_, 0);
lean_inc(v_a_3406_);
lean_dec_ref_known(v___x_3405_, 1);
lean_inc_ref(v_xImpl_3331_);
v___x_3407_ = lean_infer_type(v_xImpl_3331_, v___y_3339_, v___y_3340_, v___y_3341_, v___y_3342_);
if (lean_obj_tag(v___x_3407_) == 0)
{
lean_object* v_a_3408_; lean_object* v___x_3409_; 
v_a_3408_ = lean_ctor_get(v___x_3407_, 0);
lean_inc(v_a_3408_);
lean_dec_ref_known(v___x_3407_, 1);
lean_inc_ref(v_val_3328_);
v___x_3409_ = l_Lean_Elab_ComputedFields_mkUnsafeCastTo(v_a_3408_, v_val_3328_, v___y_3339_, v___y_3340_, v___y_3341_, v___y_3342_);
if (lean_obj_tag(v___x_3409_) == 0)
{
lean_object* v_a_3410_; lean_object* v___x_3411_; lean_object* v___x_3412_; lean_object* v___x_3413_; lean_object* v___x_3414_; lean_object* v___x_3415_; lean_object* v___x_3416_; lean_object* v___x_3417_; size_t v_sz_3418_; lean_object* v___x_3419_; lean_object* v___x_3420_; 
v_a_3410_ = lean_ctor_get(v___x_3409_, 0);
lean_inc(v_a_3410_);
lean_dec_ref_known(v___x_3409_, 1);
lean_inc(v___x_3332_);
v___x_3411_ = l_Lean_mkCasesOnName(v___x_3332_);
lean_inc_ref(v___x_3396_);
v___x_3412_ = lean_array_push(v___x_3396_, v_a_3406_);
lean_inc_ref(v_params_3326_);
v___x_3413_ = l_Array_append___redArg(v_params_3326_, v___x_3412_);
lean_dec_ref(v___x_3412_);
v___x_3414_ = l_Array_append___redArg(v___x_3413_, v_indices_3330_);
v___x_3415_ = lean_array_push(v___x_3396_, v_a_3410_);
v___x_3416_ = l_Array_append___redArg(v___x_3414_, v___x_3415_);
lean_dec_ref(v___x_3415_);
v___x_3417_ = l_Array_append___redArg(v___x_3416_, v_a_3376_);
lean_dec(v_a_3376_);
v_sz_3418_ = lean_array_size(v___x_3417_);
v___x_3419_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_ComputedFields_overrideComputedFields_spec__1(v_sz_3418_, v___x_3370_, v___x_3417_);
v___x_3420_ = l_Lean_Meta_mkAppOptM(v___x_3411_, v___x_3419_, v___y_3339_, v___y_3340_, v___y_3341_, v___y_3342_);
if (lean_obj_tag(v___x_3420_) == 0)
{
lean_object* v_a_3421_; lean_object* v___x_3422_; 
v_a_3421_ = lean_ctor_get(v___x_3420_, 0);
lean_inc(v_a_3421_);
lean_dec_ref_known(v___x_3420_, 1);
v___x_3422_ = l_Lean_Meta_mkLambdaFVars(v___x_3398_, v_a_3421_, v___x_3367_, v___x_3354_, v___x_3367_, v___x_3354_, v___x_3399_, v___y_3339_, v___y_3340_, v___y_3341_, v___y_3342_);
lean_dec_ref(v___x_3398_);
if (lean_obj_tag(v___x_3422_) == 0)
{
lean_object* v_a_3423_; lean_object* v___x_3424_; lean_object* v___x_3425_; uint8_t v___x_3426_; lean_object* v___x_3427_; lean_object* v___x_3428_; lean_object* v___x_3429_; lean_object* v___x_3430_; lean_object* v___x_3431_; 
v_a_3423_ = lean_ctor_get(v___x_3422_, 0);
lean_inc(v_a_3423_);
lean_dec_ref_known(v___x_3422_, 1);
lean_inc(v_levelParams_3333_);
lean_inc_n(v___x_3378_, 2);
v___x_3424_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_3424_, 0, v___x_3378_);
lean_ctor_set(v___x_3424_, 1, v_levelParams_3333_);
lean_ctor_set(v___x_3424_, 2, v_a_3401_);
v___x_3425_ = lean_box(0);
v___x_3426_ = 0;
v___x_3427_ = lean_box(0);
v___x_3428_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3428_, 0, v___x_3378_);
lean_ctor_set(v___x_3428_, 1, v___x_3427_);
v___x_3429_ = lean_alloc_ctor(0, 4, 1);
lean_ctor_set(v___x_3429_, 0, v___x_3424_);
lean_ctor_set(v___x_3429_, 1, v_a_3423_);
lean_ctor_set(v___x_3429_, 2, v___x_3425_);
lean_ctor_set(v___x_3429_, 3, v___x_3428_);
lean_ctor_set_uint8(v___x_3429_, sizeof(void*)*4, v___x_3426_);
v___x_3430_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3430_, 0, v___x_3429_);
v___x_3431_ = l_Lean_addDecl(v___x_3430_, v___x_3367_, v___y_3341_, v___y_3342_);
if (lean_obj_tag(v___x_3431_) == 0)
{
lean_object* v___x_3432_; lean_object* v_env_3433_; lean_object* v___x_3434_; 
lean_dec_ref_known(v___x_3431_, 1);
v___x_3432_ = lean_st_ref_get(v___y_3342_);
v_env_3433_ = lean_ctor_get(v___x_3432_, 0);
lean_inc_ref(v_env_3433_);
lean_dec(v___x_3432_);
lean_inc(v_a_3359_);
v___x_3434_ = l_Lean_Compiler_getInlineAttribute_x3f(v_env_3433_, v_a_3359_);
lean_dec_ref(v_env_3433_);
if (lean_obj_tag(v___x_3434_) == 1)
{
lean_object* v_val_3435_; uint8_t v___x_3436_; lean_object* v___x_3437_; 
v_val_3435_ = lean_ctor_get(v___x_3434_, 0);
lean_inc(v_val_3435_);
lean_dec_ref_known(v___x_3434_, 1);
v___x_3436_ = lean_unbox(v_val_3435_);
lean_dec(v_val_3435_);
lean_inc(v___x_3378_);
v___x_3437_ = l_Lean_Meta_setInlineAttribute(v___x_3378_, v___x_3436_, v___y_3339_, v___y_3340_, v___y_3341_, v___y_3342_);
if (lean_obj_tag(v___x_3437_) == 0)
{
lean_dec_ref_known(v___x_3437_, 1);
v___y_3380_ = v___y_3338_;
v___y_3381_ = v___y_3339_;
v___y_3382_ = v___y_3340_;
v___y_3383_ = v___y_3341_;
v___y_3384_ = v___y_3342_;
goto v___jp_3379_;
}
else
{
lean_object* v_a_3438_; lean_object* v___x_3440_; uint8_t v_isShared_3441_; uint8_t v_isSharedCheck_3445_; 
lean_dec(v___x_3378_);
lean_dec_ref(v___x_3364_);
lean_dec(v_levelParams_3333_);
lean_dec(v___x_3332_);
lean_dec_ref(v_xImpl_3331_);
lean_dec_ref(v_indices_3330_);
lean_dec_ref(v___x_3329_);
lean_dec_ref(v_val_3328_);
lean_dec(v_ctors_3327_);
lean_dec_ref(v_params_3326_);
lean_dec_ref(v_compFieldVars_3325_);
lean_dec(v_lparams_3324_);
v_a_3438_ = lean_ctor_get(v___x_3437_, 0);
v_isSharedCheck_3445_ = !lean_is_exclusive(v___x_3437_);
if (v_isSharedCheck_3445_ == 0)
{
v___x_3440_ = v___x_3437_;
v_isShared_3441_ = v_isSharedCheck_3445_;
goto v_resetjp_3439_;
}
else
{
lean_inc(v_a_3438_);
lean_dec(v___x_3437_);
v___x_3440_ = lean_box(0);
v_isShared_3441_ = v_isSharedCheck_3445_;
goto v_resetjp_3439_;
}
v_resetjp_3439_:
{
lean_object* v___x_3443_; 
if (v_isShared_3441_ == 0)
{
v___x_3443_ = v___x_3440_;
goto v_reusejp_3442_;
}
else
{
lean_object* v_reuseFailAlloc_3444_; 
v_reuseFailAlloc_3444_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3444_, 0, v_a_3438_);
v___x_3443_ = v_reuseFailAlloc_3444_;
goto v_reusejp_3442_;
}
v_reusejp_3442_:
{
return v___x_3443_;
}
}
}
}
else
{
lean_dec(v___x_3434_);
v___y_3380_ = v___y_3338_;
v___y_3381_ = v___y_3339_;
v___y_3382_ = v___y_3340_;
v___y_3383_ = v___y_3341_;
v___y_3384_ = v___y_3342_;
goto v___jp_3379_;
}
}
else
{
lean_object* v_a_3446_; lean_object* v___x_3448_; uint8_t v_isShared_3449_; uint8_t v_isSharedCheck_3453_; 
lean_dec(v___x_3378_);
lean_dec_ref(v___x_3364_);
lean_dec(v_levelParams_3333_);
lean_dec(v___x_3332_);
lean_dec_ref(v_xImpl_3331_);
lean_dec_ref(v_indices_3330_);
lean_dec_ref(v___x_3329_);
lean_dec_ref(v_val_3328_);
lean_dec(v_ctors_3327_);
lean_dec_ref(v_params_3326_);
lean_dec_ref(v_compFieldVars_3325_);
lean_dec(v_lparams_3324_);
v_a_3446_ = lean_ctor_get(v___x_3431_, 0);
v_isSharedCheck_3453_ = !lean_is_exclusive(v___x_3431_);
if (v_isSharedCheck_3453_ == 0)
{
v___x_3448_ = v___x_3431_;
v_isShared_3449_ = v_isSharedCheck_3453_;
goto v_resetjp_3447_;
}
else
{
lean_inc(v_a_3446_);
lean_dec(v___x_3431_);
v___x_3448_ = lean_box(0);
v_isShared_3449_ = v_isSharedCheck_3453_;
goto v_resetjp_3447_;
}
v_resetjp_3447_:
{
lean_object* v___x_3451_; 
if (v_isShared_3449_ == 0)
{
v___x_3451_ = v___x_3448_;
goto v_reusejp_3450_;
}
else
{
lean_object* v_reuseFailAlloc_3452_; 
v_reuseFailAlloc_3452_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3452_, 0, v_a_3446_);
v___x_3451_ = v_reuseFailAlloc_3452_;
goto v_reusejp_3450_;
}
v_reusejp_3450_:
{
return v___x_3451_;
}
}
}
}
else
{
lean_object* v_a_3454_; lean_object* v___x_3456_; uint8_t v_isShared_3457_; uint8_t v_isSharedCheck_3461_; 
lean_dec(v_a_3401_);
lean_dec(v___x_3378_);
lean_dec_ref(v___x_3364_);
lean_dec(v_levelParams_3333_);
lean_dec(v___x_3332_);
lean_dec_ref(v_xImpl_3331_);
lean_dec_ref(v_indices_3330_);
lean_dec_ref(v___x_3329_);
lean_dec_ref(v_val_3328_);
lean_dec(v_ctors_3327_);
lean_dec_ref(v_params_3326_);
lean_dec_ref(v_compFieldVars_3325_);
lean_dec(v_lparams_3324_);
v_a_3454_ = lean_ctor_get(v___x_3422_, 0);
v_isSharedCheck_3461_ = !lean_is_exclusive(v___x_3422_);
if (v_isSharedCheck_3461_ == 0)
{
v___x_3456_ = v___x_3422_;
v_isShared_3457_ = v_isSharedCheck_3461_;
goto v_resetjp_3455_;
}
else
{
lean_inc(v_a_3454_);
lean_dec(v___x_3422_);
v___x_3456_ = lean_box(0);
v_isShared_3457_ = v_isSharedCheck_3461_;
goto v_resetjp_3455_;
}
v_resetjp_3455_:
{
lean_object* v___x_3459_; 
if (v_isShared_3457_ == 0)
{
v___x_3459_ = v___x_3456_;
goto v_reusejp_3458_;
}
else
{
lean_object* v_reuseFailAlloc_3460_; 
v_reuseFailAlloc_3460_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3460_, 0, v_a_3454_);
v___x_3459_ = v_reuseFailAlloc_3460_;
goto v_reusejp_3458_;
}
v_reusejp_3458_:
{
return v___x_3459_;
}
}
}
}
else
{
lean_object* v_a_3462_; lean_object* v___x_3464_; uint8_t v_isShared_3465_; uint8_t v_isSharedCheck_3469_; 
lean_dec(v_a_3401_);
lean_dec_ref(v___x_3398_);
lean_dec(v___x_3378_);
lean_dec_ref(v___x_3364_);
lean_dec(v_levelParams_3333_);
lean_dec(v___x_3332_);
lean_dec_ref(v_xImpl_3331_);
lean_dec_ref(v_indices_3330_);
lean_dec_ref(v___x_3329_);
lean_dec_ref(v_val_3328_);
lean_dec(v_ctors_3327_);
lean_dec_ref(v_params_3326_);
lean_dec_ref(v_compFieldVars_3325_);
lean_dec(v_lparams_3324_);
v_a_3462_ = lean_ctor_get(v___x_3420_, 0);
v_isSharedCheck_3469_ = !lean_is_exclusive(v___x_3420_);
if (v_isSharedCheck_3469_ == 0)
{
v___x_3464_ = v___x_3420_;
v_isShared_3465_ = v_isSharedCheck_3469_;
goto v_resetjp_3463_;
}
else
{
lean_inc(v_a_3462_);
lean_dec(v___x_3420_);
v___x_3464_ = lean_box(0);
v_isShared_3465_ = v_isSharedCheck_3469_;
goto v_resetjp_3463_;
}
v_resetjp_3463_:
{
lean_object* v___x_3467_; 
if (v_isShared_3465_ == 0)
{
v___x_3467_ = v___x_3464_;
goto v_reusejp_3466_;
}
else
{
lean_object* v_reuseFailAlloc_3468_; 
v_reuseFailAlloc_3468_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3468_, 0, v_a_3462_);
v___x_3467_ = v_reuseFailAlloc_3468_;
goto v_reusejp_3466_;
}
v_reusejp_3466_:
{
return v___x_3467_;
}
}
}
}
else
{
lean_object* v_a_3470_; lean_object* v___x_3472_; uint8_t v_isShared_3473_; uint8_t v_isSharedCheck_3477_; 
lean_dec(v_a_3406_);
lean_dec(v_a_3401_);
lean_dec_ref(v___x_3398_);
lean_dec_ref(v___x_3396_);
lean_dec(v___x_3378_);
lean_dec(v_a_3376_);
lean_dec_ref(v___x_3364_);
lean_dec(v_levelParams_3333_);
lean_dec(v___x_3332_);
lean_dec_ref(v_xImpl_3331_);
lean_dec_ref(v_indices_3330_);
lean_dec_ref(v___x_3329_);
lean_dec_ref(v_val_3328_);
lean_dec(v_ctors_3327_);
lean_dec_ref(v_params_3326_);
lean_dec_ref(v_compFieldVars_3325_);
lean_dec(v_lparams_3324_);
v_a_3470_ = lean_ctor_get(v___x_3409_, 0);
v_isSharedCheck_3477_ = !lean_is_exclusive(v___x_3409_);
if (v_isSharedCheck_3477_ == 0)
{
v___x_3472_ = v___x_3409_;
v_isShared_3473_ = v_isSharedCheck_3477_;
goto v_resetjp_3471_;
}
else
{
lean_inc(v_a_3470_);
lean_dec(v___x_3409_);
v___x_3472_ = lean_box(0);
v_isShared_3473_ = v_isSharedCheck_3477_;
goto v_resetjp_3471_;
}
v_resetjp_3471_:
{
lean_object* v___x_3475_; 
if (v_isShared_3473_ == 0)
{
v___x_3475_ = v___x_3472_;
goto v_reusejp_3474_;
}
else
{
lean_object* v_reuseFailAlloc_3476_; 
v_reuseFailAlloc_3476_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3476_, 0, v_a_3470_);
v___x_3475_ = v_reuseFailAlloc_3476_;
goto v_reusejp_3474_;
}
v_reusejp_3474_:
{
return v___x_3475_;
}
}
}
}
else
{
lean_object* v_a_3478_; lean_object* v___x_3480_; uint8_t v_isShared_3481_; uint8_t v_isSharedCheck_3485_; 
lean_dec(v_a_3406_);
lean_dec(v_a_3401_);
lean_dec_ref(v___x_3398_);
lean_dec_ref(v___x_3396_);
lean_dec(v___x_3378_);
lean_dec(v_a_3376_);
lean_dec_ref(v___x_3364_);
lean_dec(v_levelParams_3333_);
lean_dec(v___x_3332_);
lean_dec_ref(v_xImpl_3331_);
lean_dec_ref(v_indices_3330_);
lean_dec_ref(v___x_3329_);
lean_dec_ref(v_val_3328_);
lean_dec(v_ctors_3327_);
lean_dec_ref(v_params_3326_);
lean_dec_ref(v_compFieldVars_3325_);
lean_dec(v_lparams_3324_);
v_a_3478_ = lean_ctor_get(v___x_3407_, 0);
v_isSharedCheck_3485_ = !lean_is_exclusive(v___x_3407_);
if (v_isSharedCheck_3485_ == 0)
{
v___x_3480_ = v___x_3407_;
v_isShared_3481_ = v_isSharedCheck_3485_;
goto v_resetjp_3479_;
}
else
{
lean_inc(v_a_3478_);
lean_dec(v___x_3407_);
v___x_3480_ = lean_box(0);
v_isShared_3481_ = v_isSharedCheck_3485_;
goto v_resetjp_3479_;
}
v_resetjp_3479_:
{
lean_object* v___x_3483_; 
if (v_isShared_3481_ == 0)
{
v___x_3483_ = v___x_3480_;
goto v_reusejp_3482_;
}
else
{
lean_object* v_reuseFailAlloc_3484_; 
v_reuseFailAlloc_3484_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3484_, 0, v_a_3478_);
v___x_3483_ = v_reuseFailAlloc_3484_;
goto v_reusejp_3482_;
}
v_reusejp_3482_:
{
return v___x_3483_;
}
}
}
}
else
{
lean_object* v_a_3486_; lean_object* v___x_3488_; uint8_t v_isShared_3489_; uint8_t v_isSharedCheck_3493_; 
lean_dec(v_a_3401_);
lean_dec_ref(v___x_3398_);
lean_dec_ref(v___x_3396_);
lean_dec(v___x_3378_);
lean_dec(v_a_3376_);
lean_dec_ref(v___x_3364_);
lean_dec(v_levelParams_3333_);
lean_dec(v___x_3332_);
lean_dec_ref(v_xImpl_3331_);
lean_dec_ref(v_indices_3330_);
lean_dec_ref(v___x_3329_);
lean_dec_ref(v_val_3328_);
lean_dec(v_ctors_3327_);
lean_dec_ref(v_params_3326_);
lean_dec_ref(v_compFieldVars_3325_);
lean_dec(v_lparams_3324_);
v_a_3486_ = lean_ctor_get(v___x_3405_, 0);
v_isSharedCheck_3493_ = !lean_is_exclusive(v___x_3405_);
if (v_isSharedCheck_3493_ == 0)
{
v___x_3488_ = v___x_3405_;
v_isShared_3489_ = v_isSharedCheck_3493_;
goto v_resetjp_3487_;
}
else
{
lean_inc(v_a_3486_);
lean_dec(v___x_3405_);
v___x_3488_ = lean_box(0);
v_isShared_3489_ = v_isSharedCheck_3493_;
goto v_resetjp_3487_;
}
v_resetjp_3487_:
{
lean_object* v___x_3491_; 
if (v_isShared_3489_ == 0)
{
v___x_3491_ = v___x_3488_;
goto v_reusejp_3490_;
}
else
{
lean_object* v_reuseFailAlloc_3492_; 
v_reuseFailAlloc_3492_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3492_, 0, v_a_3486_);
v___x_3491_ = v_reuseFailAlloc_3492_;
goto v_reusejp_3490_;
}
v_reusejp_3490_:
{
return v___x_3491_;
}
}
}
}
else
{
lean_object* v_a_3494_; lean_object* v___x_3496_; uint8_t v_isShared_3497_; uint8_t v_isSharedCheck_3501_; 
lean_dec(v_a_3401_);
lean_dec_ref(v___x_3398_);
lean_dec_ref(v___x_3396_);
lean_dec(v___x_3378_);
lean_dec(v_a_3376_);
lean_dec_ref(v___x_3364_);
lean_dec(v_levelParams_3333_);
lean_dec(v___x_3332_);
lean_dec_ref(v_xImpl_3331_);
lean_dec_ref(v_indices_3330_);
lean_dec_ref(v___x_3329_);
lean_dec_ref(v_val_3328_);
lean_dec(v_ctors_3327_);
lean_dec_ref(v_params_3326_);
lean_dec_ref(v_compFieldVars_3325_);
lean_dec(v_lparams_3324_);
v_a_3494_ = lean_ctor_get(v___x_3402_, 0);
v_isSharedCheck_3501_ = !lean_is_exclusive(v___x_3402_);
if (v_isSharedCheck_3501_ == 0)
{
v___x_3496_ = v___x_3402_;
v_isShared_3497_ = v_isSharedCheck_3501_;
goto v_resetjp_3495_;
}
else
{
lean_inc(v_a_3494_);
lean_dec(v___x_3402_);
v___x_3496_ = lean_box(0);
v_isShared_3497_ = v_isSharedCheck_3501_;
goto v_resetjp_3495_;
}
v_resetjp_3495_:
{
lean_object* v___x_3499_; 
if (v_isShared_3497_ == 0)
{
v___x_3499_ = v___x_3496_;
goto v_reusejp_3498_;
}
else
{
lean_object* v_reuseFailAlloc_3500_; 
v_reuseFailAlloc_3500_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3500_, 0, v_a_3494_);
v___x_3499_ = v_reuseFailAlloc_3500_;
goto v_reusejp_3498_;
}
v_reusejp_3498_:
{
return v___x_3499_;
}
}
}
}
else
{
lean_object* v_a_3502_; lean_object* v___x_3504_; uint8_t v_isShared_3505_; uint8_t v_isSharedCheck_3509_; 
lean_dec_ref(v___x_3398_);
lean_dec_ref(v___x_3396_);
lean_dec(v___x_3378_);
lean_dec(v_a_3376_);
lean_dec_ref(v___x_3364_);
lean_dec(v___x_3360_);
lean_dec(v_levelParams_3333_);
lean_dec(v___x_3332_);
lean_dec_ref(v_xImpl_3331_);
lean_dec_ref(v_indices_3330_);
lean_dec_ref(v___x_3329_);
lean_dec_ref(v_val_3328_);
lean_dec(v_ctors_3327_);
lean_dec_ref(v_params_3326_);
lean_dec_ref(v_compFieldVars_3325_);
lean_dec(v_lparams_3324_);
v_a_3502_ = lean_ctor_get(v___x_3400_, 0);
v_isSharedCheck_3509_ = !lean_is_exclusive(v___x_3400_);
if (v_isSharedCheck_3509_ == 0)
{
v___x_3504_ = v___x_3400_;
v_isShared_3505_ = v_isSharedCheck_3509_;
goto v_resetjp_3503_;
}
else
{
lean_inc(v_a_3502_);
lean_dec(v___x_3400_);
v___x_3504_ = lean_box(0);
v_isShared_3505_ = v_isSharedCheck_3509_;
goto v_resetjp_3503_;
}
v_resetjp_3503_:
{
lean_object* v___x_3507_; 
if (v_isShared_3505_ == 0)
{
v___x_3507_ = v___x_3504_;
goto v_reusejp_3506_;
}
else
{
lean_object* v_reuseFailAlloc_3508_; 
v_reuseFailAlloc_3508_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3508_, 0, v_a_3502_);
v___x_3507_ = v_reuseFailAlloc_3508_;
goto v_reusejp_3506_;
}
v_reusejp_3506_:
{
return v___x_3507_;
}
}
}
}
else
{
lean_object* v_a_3510_; lean_object* v___x_3512_; uint8_t v_isShared_3513_; uint8_t v_isSharedCheck_3517_; 
lean_dec(v___x_3378_);
lean_dec(v_a_3376_);
lean_dec_ref(v___x_3364_);
lean_dec(v___x_3360_);
lean_dec(v_levelParams_3333_);
lean_dec(v___x_3332_);
lean_dec_ref(v_xImpl_3331_);
lean_dec_ref(v_indices_3330_);
lean_dec_ref(v___x_3329_);
lean_dec_ref(v_val_3328_);
lean_dec(v_ctors_3327_);
lean_dec_ref(v_params_3326_);
lean_dec_ref(v_compFieldVars_3325_);
lean_dec(v_lparams_3324_);
v_a_3510_ = lean_ctor_get(v___x_3394_, 0);
v_isSharedCheck_3517_ = !lean_is_exclusive(v___x_3394_);
if (v_isSharedCheck_3517_ == 0)
{
v___x_3512_ = v___x_3394_;
v_isShared_3513_ = v_isSharedCheck_3517_;
goto v_resetjp_3511_;
}
else
{
lean_inc(v_a_3510_);
lean_dec(v___x_3394_);
v___x_3512_ = lean_box(0);
v_isShared_3513_ = v_isSharedCheck_3517_;
goto v_resetjp_3511_;
}
v_resetjp_3511_:
{
lean_object* v___x_3515_; 
if (v_isShared_3513_ == 0)
{
v___x_3515_ = v___x_3512_;
goto v_reusejp_3514_;
}
else
{
lean_object* v_reuseFailAlloc_3516_; 
v_reuseFailAlloc_3516_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3516_, 0, v_a_3510_);
v___x_3515_ = v_reuseFailAlloc_3516_;
goto v_reusejp_3514_;
}
v_reusejp_3514_:
{
return v___x_3515_;
}
}
}
v___jp_3379_:
{
lean_object* v___x_3385_; 
lean_inc(v_a_3359_);
v___x_3385_ = l_Lean_setImplementedBy___at___00Lean_Elab_ComputedFields_overrideCasesOn_spec__6(v_a_3359_, v___x_3378_, v___y_3380_, v___y_3381_, v___y_3382_, v___y_3383_, v___y_3384_);
if (lean_obj_tag(v___x_3385_) == 0)
{
lean_dec_ref_known(v___x_3385_, 1);
v_a_3345_ = v___x_3364_;
goto v___jp_3344_;
}
else
{
lean_object* v_a_3386_; lean_object* v___x_3388_; uint8_t v_isShared_3389_; uint8_t v_isSharedCheck_3393_; 
lean_dec_ref(v___x_3364_);
lean_dec(v_levelParams_3333_);
lean_dec(v___x_3332_);
lean_dec_ref(v_xImpl_3331_);
lean_dec_ref(v_indices_3330_);
lean_dec_ref(v___x_3329_);
lean_dec_ref(v_val_3328_);
lean_dec(v_ctors_3327_);
lean_dec_ref(v_params_3326_);
lean_dec_ref(v_compFieldVars_3325_);
lean_dec(v_lparams_3324_);
v_a_3386_ = lean_ctor_get(v___x_3385_, 0);
v_isSharedCheck_3393_ = !lean_is_exclusive(v___x_3385_);
if (v_isSharedCheck_3393_ == 0)
{
v___x_3388_ = v___x_3385_;
v_isShared_3389_ = v_isSharedCheck_3393_;
goto v_resetjp_3387_;
}
else
{
lean_inc(v_a_3386_);
lean_dec(v___x_3385_);
v___x_3388_ = lean_box(0);
v_isShared_3389_ = v_isSharedCheck_3393_;
goto v_resetjp_3387_;
}
v_resetjp_3387_:
{
lean_object* v___x_3391_; 
if (v_isShared_3389_ == 0)
{
v___x_3391_ = v___x_3388_;
goto v_reusejp_3390_;
}
else
{
lean_object* v_reuseFailAlloc_3392_; 
v_reuseFailAlloc_3392_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3392_, 0, v_a_3386_);
v___x_3391_ = v_reuseFailAlloc_3392_;
goto v_reusejp_3390_;
}
v_reusejp_3390_:
{
return v___x_3391_;
}
}
}
}
}
else
{
lean_object* v_a_3518_; lean_object* v___x_3520_; uint8_t v_isShared_3521_; uint8_t v_isSharedCheck_3525_; 
lean_dec_ref(v___x_3364_);
lean_dec(v___x_3360_);
lean_dec(v_levelParams_3333_);
lean_dec(v___x_3332_);
lean_dec_ref(v_xImpl_3331_);
lean_dec_ref(v_indices_3330_);
lean_dec_ref(v___x_3329_);
lean_dec_ref(v_val_3328_);
lean_dec(v_ctors_3327_);
lean_dec_ref(v_params_3326_);
lean_dec_ref(v_compFieldVars_3325_);
lean_dec(v_lparams_3324_);
v_a_3518_ = lean_ctor_get(v___x_3375_, 0);
v_isSharedCheck_3525_ = !lean_is_exclusive(v___x_3375_);
if (v_isSharedCheck_3525_ == 0)
{
v___x_3520_ = v___x_3375_;
v_isShared_3521_ = v_isSharedCheck_3525_;
goto v_resetjp_3519_;
}
else
{
lean_inc(v_a_3518_);
lean_dec(v___x_3375_);
v___x_3520_ = lean_box(0);
v_isShared_3521_ = v_isSharedCheck_3525_;
goto v_resetjp_3519_;
}
v_resetjp_3519_:
{
lean_object* v___x_3523_; 
if (v_isShared_3521_ == 0)
{
v___x_3523_ = v___x_3520_;
goto v_reusejp_3522_;
}
else
{
lean_object* v_reuseFailAlloc_3524_; 
v_reuseFailAlloc_3524_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3524_, 0, v_a_3518_);
v___x_3523_ = v_reuseFailAlloc_3524_;
goto v_reusejp_3522_;
}
v_reusejp_3522_:
{
return v___x_3523_;
}
}
}
}
else
{
lean_object* v___x_3526_; lean_object* v___x_3527_; lean_object* v___x_3528_; 
lean_dec(v___x_3360_);
lean_dec(v_stop_3353_);
lean_dec(v_start_3352_);
v___x_3526_ = lean_mk_empty_array_with_capacity(v___x_3361_);
lean_inc(v_a_3359_);
v___x_3527_ = lean_array_push(v___x_3526_, v_a_3359_);
v___x_3528_ = l_Lean_compileDecls(v___x_3527_, v___x_3354_, v___y_3341_, v___y_3342_);
if (lean_obj_tag(v___x_3528_) == 0)
{
lean_dec_ref_known(v___x_3528_, 1);
v_a_3345_ = v___x_3364_;
goto v___jp_3344_;
}
else
{
lean_object* v_a_3529_; lean_object* v___x_3531_; uint8_t v_isShared_3532_; uint8_t v_isSharedCheck_3536_; 
lean_dec_ref(v___x_3364_);
lean_dec(v_levelParams_3333_);
lean_dec(v___x_3332_);
lean_dec_ref(v_xImpl_3331_);
lean_dec_ref(v_indices_3330_);
lean_dec_ref(v___x_3329_);
lean_dec_ref(v_val_3328_);
lean_dec(v_ctors_3327_);
lean_dec_ref(v_params_3326_);
lean_dec_ref(v_compFieldVars_3325_);
lean_dec(v_lparams_3324_);
v_a_3529_ = lean_ctor_get(v___x_3528_, 0);
v_isSharedCheck_3536_ = !lean_is_exclusive(v___x_3528_);
if (v_isSharedCheck_3536_ == 0)
{
v___x_3531_ = v___x_3528_;
v_isShared_3532_ = v_isSharedCheck_3536_;
goto v_resetjp_3530_;
}
else
{
lean_inc(v_a_3529_);
lean_dec(v___x_3528_);
v___x_3531_ = lean_box(0);
v_isShared_3532_ = v_isSharedCheck_3536_;
goto v_resetjp_3530_;
}
v_resetjp_3530_:
{
lean_object* v___x_3534_; 
if (v_isShared_3532_ == 0)
{
v___x_3534_ = v___x_3531_;
goto v_reusejp_3533_;
}
else
{
lean_object* v_reuseFailAlloc_3535_; 
v_reuseFailAlloc_3535_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3535_, 0, v_a_3529_);
v___x_3534_ = v_reuseFailAlloc_3535_;
goto v_reusejp_3533_;
}
v_reusejp_3533_:
{
return v___x_3534_;
}
}
}
}
}
}
}
}
v___jp_3344_:
{
size_t v___x_3346_; size_t v___x_3347_; lean_object* v___x_3348_; 
v___x_3346_ = ((size_t)1ULL);
v___x_3347_ = lean_usize_add(v_i_3336_, v___x_3346_);
v___x_3348_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_ComputedFields_overrideComputedFields_spec__2_spec__2(v_ctors_3327_, v_lparams_3324_, v_compFieldVars_3325_, v_params_3326_, v_val_3328_, v___x_3329_, v_indices_3330_, v_xImpl_3331_, v___x_3332_, v_levelParams_3333_, v_as_3334_, v_sz_3335_, v___x_3347_, v_a_3345_, v___y_3338_, v___y_3339_, v___y_3340_, v___y_3341_, v___y_3342_);
return v___x_3348_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_ComputedFields_overrideComputedFields_spec__2___boxed(lean_object** _args){
lean_object* v_lparams_3542_ = _args[0];
lean_object* v_compFieldVars_3543_ = _args[1];
lean_object* v_params_3544_ = _args[2];
lean_object* v_ctors_3545_ = _args[3];
lean_object* v_val_3546_ = _args[4];
lean_object* v___x_3547_ = _args[5];
lean_object* v_indices_3548_ = _args[6];
lean_object* v_xImpl_3549_ = _args[7];
lean_object* v___x_3550_ = _args[8];
lean_object* v_levelParams_3551_ = _args[9];
lean_object* v_as_3552_ = _args[10];
lean_object* v_sz_3553_ = _args[11];
lean_object* v_i_3554_ = _args[12];
lean_object* v_b_3555_ = _args[13];
lean_object* v___y_3556_ = _args[14];
lean_object* v___y_3557_ = _args[15];
lean_object* v___y_3558_ = _args[16];
lean_object* v___y_3559_ = _args[17];
lean_object* v___y_3560_ = _args[18];
lean_object* v___y_3561_ = _args[19];
_start:
{
size_t v_sz_boxed_3562_; size_t v_i_boxed_3563_; lean_object* v_res_3564_; 
v_sz_boxed_3562_ = lean_unbox_usize(v_sz_3553_);
lean_dec(v_sz_3553_);
v_i_boxed_3563_ = lean_unbox_usize(v_i_3554_);
lean_dec(v_i_3554_);
v_res_3564_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_ComputedFields_overrideComputedFields_spec__2(v_lparams_3542_, v_compFieldVars_3543_, v_params_3544_, v_ctors_3545_, v_val_3546_, v___x_3547_, v_indices_3548_, v_xImpl_3549_, v___x_3550_, v_levelParams_3551_, v_as_3552_, v_sz_boxed_3562_, v_i_boxed_3563_, v_b_3555_, v___y_3556_, v___y_3557_, v___y_3558_, v___y_3559_, v___y_3560_);
lean_dec(v___y_3560_);
lean_dec_ref(v___y_3559_);
lean_dec(v___y_3558_);
lean_dec_ref(v___y_3557_);
lean_dec_ref(v___y_3556_);
lean_dec_ref(v_as_3552_);
return v_res_3564_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_ComputedFields_overrideComputedFields___lam__0(lean_object* v_compFieldVars_3565_, lean_object* v_compFields_3566_, lean_object* v_lparams_3567_, lean_object* v_params_3568_, lean_object* v_ctors_3569_, lean_object* v_val_3570_, lean_object* v___x_3571_, lean_object* v_indices_3572_, lean_object* v___x_3573_, lean_object* v_levelParams_3574_, lean_object* v_xImpl_3575_, lean_object* v___y_3576_, lean_object* v___y_3577_, lean_object* v___y_3578_, lean_object* v___y_3579_, lean_object* v___y_3580_){
_start:
{
lean_object* v___x_3582_; lean_object* v___x_3583_; lean_object* v___x_3584_; size_t v_sz_3585_; size_t v___x_3586_; lean_object* v___x_3587_; 
v___x_3582_ = lean_unsigned_to_nat(0u);
v___x_3583_ = lean_array_get_size(v_compFieldVars_3565_);
lean_inc_ref(v_compFieldVars_3565_);
v___x_3584_ = l_Array_toSubarray___redArg(v_compFieldVars_3565_, v___x_3582_, v___x_3583_);
v_sz_3585_ = lean_array_size(v_compFields_3566_);
v___x_3586_ = ((size_t)0ULL);
v___x_3587_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_ComputedFields_overrideComputedFields_spec__2(v_lparams_3567_, v_compFieldVars_3565_, v_params_3568_, v_ctors_3569_, v_val_3570_, v___x_3571_, v_indices_3572_, v_xImpl_3575_, v___x_3573_, v_levelParams_3574_, v_compFields_3566_, v_sz_3585_, v___x_3586_, v___x_3584_, v___y_3576_, v___y_3577_, v___y_3578_, v___y_3579_, v___y_3580_);
if (lean_obj_tag(v___x_3587_) == 0)
{
lean_object* v___x_3589_; uint8_t v_isShared_3590_; uint8_t v_isSharedCheck_3595_; 
v_isSharedCheck_3595_ = !lean_is_exclusive(v___x_3587_);
if (v_isSharedCheck_3595_ == 0)
{
lean_object* v_unused_3596_; 
v_unused_3596_ = lean_ctor_get(v___x_3587_, 0);
lean_dec(v_unused_3596_);
v___x_3589_ = v___x_3587_;
v_isShared_3590_ = v_isSharedCheck_3595_;
goto v_resetjp_3588_;
}
else
{
lean_dec(v___x_3587_);
v___x_3589_ = lean_box(0);
v_isShared_3590_ = v_isSharedCheck_3595_;
goto v_resetjp_3588_;
}
v_resetjp_3588_:
{
lean_object* v___x_3591_; lean_object* v___x_3593_; 
v___x_3591_ = lean_box(0);
if (v_isShared_3590_ == 0)
{
lean_ctor_set(v___x_3589_, 0, v___x_3591_);
v___x_3593_ = v___x_3589_;
goto v_reusejp_3592_;
}
else
{
lean_object* v_reuseFailAlloc_3594_; 
v_reuseFailAlloc_3594_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3594_, 0, v___x_3591_);
v___x_3593_ = v_reuseFailAlloc_3594_;
goto v_reusejp_3592_;
}
v_reusejp_3592_:
{
return v___x_3593_;
}
}
}
else
{
lean_object* v_a_3597_; lean_object* v___x_3599_; uint8_t v_isShared_3600_; uint8_t v_isSharedCheck_3604_; 
v_a_3597_ = lean_ctor_get(v___x_3587_, 0);
v_isSharedCheck_3604_ = !lean_is_exclusive(v___x_3587_);
if (v_isSharedCheck_3604_ == 0)
{
v___x_3599_ = v___x_3587_;
v_isShared_3600_ = v_isSharedCheck_3604_;
goto v_resetjp_3598_;
}
else
{
lean_inc(v_a_3597_);
lean_dec(v___x_3587_);
v___x_3599_ = lean_box(0);
v_isShared_3600_ = v_isSharedCheck_3604_;
goto v_resetjp_3598_;
}
v_resetjp_3598_:
{
lean_object* v___x_3602_; 
if (v_isShared_3600_ == 0)
{
v___x_3602_ = v___x_3599_;
goto v_reusejp_3601_;
}
else
{
lean_object* v_reuseFailAlloc_3603_; 
v_reuseFailAlloc_3603_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3603_, 0, v_a_3597_);
v___x_3602_ = v_reuseFailAlloc_3603_;
goto v_reusejp_3601_;
}
v_reusejp_3601_:
{
return v___x_3602_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_ComputedFields_overrideComputedFields___lam__0___boxed(lean_object** _args){
lean_object* v_compFieldVars_3605_ = _args[0];
lean_object* v_compFields_3606_ = _args[1];
lean_object* v_lparams_3607_ = _args[2];
lean_object* v_params_3608_ = _args[3];
lean_object* v_ctors_3609_ = _args[4];
lean_object* v_val_3610_ = _args[5];
lean_object* v___x_3611_ = _args[6];
lean_object* v_indices_3612_ = _args[7];
lean_object* v___x_3613_ = _args[8];
lean_object* v_levelParams_3614_ = _args[9];
lean_object* v_xImpl_3615_ = _args[10];
lean_object* v___y_3616_ = _args[11];
lean_object* v___y_3617_ = _args[12];
lean_object* v___y_3618_ = _args[13];
lean_object* v___y_3619_ = _args[14];
lean_object* v___y_3620_ = _args[15];
lean_object* v___y_3621_ = _args[16];
_start:
{
lean_object* v_res_3622_; 
v_res_3622_ = l_Lean_Elab_ComputedFields_overrideComputedFields___lam__0(v_compFieldVars_3605_, v_compFields_3606_, v_lparams_3607_, v_params_3608_, v_ctors_3609_, v_val_3610_, v___x_3611_, v_indices_3612_, v___x_3613_, v_levelParams_3614_, v_xImpl_3615_, v___y_3616_, v___y_3617_, v___y_3618_, v___y_3619_, v___y_3620_);
lean_dec(v___y_3620_);
lean_dec_ref(v___y_3619_);
lean_dec(v___y_3618_);
lean_dec_ref(v___y_3617_);
lean_dec_ref(v___y_3616_);
lean_dec_ref(v_compFields_3606_);
return v_res_3622_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_ComputedFields_overrideComputedFields(lean_object* v_a_3626_, lean_object* v_a_3627_, lean_object* v_a_3628_, lean_object* v_a_3629_, lean_object* v_a_3630_){
_start:
{
lean_object* v_toInductiveVal_3632_; lean_object* v_toConstantVal_3633_; lean_object* v_lparams_3634_; lean_object* v_params_3635_; lean_object* v_compFields_3636_; lean_object* v_compFieldVars_3637_; lean_object* v_indices_3638_; lean_object* v_val_3639_; lean_object* v_ctors_3640_; lean_object* v_name_3641_; lean_object* v_levelParams_3642_; lean_object* v___x_3643_; lean_object* v___x_3644_; lean_object* v___x_3645_; lean_object* v___x_3646_; lean_object* v___x_3647_; lean_object* v___f_3648_; lean_object* v___x_3649_; lean_object* v___x_3650_; 
v_toInductiveVal_3632_ = lean_ctor_get(v_a_3626_, 0);
v_toConstantVal_3633_ = lean_ctor_get(v_toInductiveVal_3632_, 0);
v_lparams_3634_ = lean_ctor_get(v_a_3626_, 1);
v_params_3635_ = lean_ctor_get(v_a_3626_, 2);
v_compFields_3636_ = lean_ctor_get(v_a_3626_, 3);
v_compFieldVars_3637_ = lean_ctor_get(v_a_3626_, 4);
v_indices_3638_ = lean_ctor_get(v_a_3626_, 5);
v_val_3639_ = lean_ctor_get(v_a_3626_, 6);
v_ctors_3640_ = lean_ctor_get(v_toInductiveVal_3632_, 4);
v_name_3641_ = lean_ctor_get(v_toConstantVal_3633_, 0);
v_levelParams_3642_ = lean_ctor_get(v_toConstantVal_3633_, 1);
v___x_3643_ = ((lean_object*)(l_Lean_Elab_ComputedFields_overrideComputedFields___closed__1));
v___x_3644_ = ((lean_object*)(l_List_mapM_loop___at___00Lean_Elab_ComputedFields_mkImplType_spec__1___closed__1));
lean_inc(v_name_3641_);
v___x_3645_ = l_Lean_Name_append(v_name_3641_, v___x_3644_);
lean_inc_n(v_lparams_3634_, 2);
lean_inc(v___x_3645_);
v___x_3646_ = l_Lean_mkConst(v___x_3645_, v_lparams_3634_);
lean_inc_ref_n(v_params_3635_, 2);
v___x_3647_ = l_Array_append___redArg(v_params_3635_, v_indices_3638_);
lean_inc(v_levelParams_3642_);
lean_inc_ref(v_indices_3638_);
lean_inc_ref(v___x_3647_);
lean_inc_ref(v_val_3639_);
lean_inc(v_ctors_3640_);
lean_inc_ref(v_compFields_3636_);
lean_inc_ref(v_compFieldVars_3637_);
v___f_3648_ = lean_alloc_closure((void*)(l_Lean_Elab_ComputedFields_overrideComputedFields___lam__0___boxed), 17, 10);
lean_closure_set(v___f_3648_, 0, v_compFieldVars_3637_);
lean_closure_set(v___f_3648_, 1, v_compFields_3636_);
lean_closure_set(v___f_3648_, 2, v_lparams_3634_);
lean_closure_set(v___f_3648_, 3, v_params_3635_);
lean_closure_set(v___f_3648_, 4, v_ctors_3640_);
lean_closure_set(v___f_3648_, 5, v_val_3639_);
lean_closure_set(v___f_3648_, 6, v___x_3647_);
lean_closure_set(v___f_3648_, 7, v_indices_3638_);
lean_closure_set(v___f_3648_, 8, v___x_3645_);
lean_closure_set(v___f_3648_, 9, v_levelParams_3642_);
v___x_3649_ = l_Lean_mkAppN(v___x_3646_, v___x_3647_);
lean_dec_ref(v___x_3647_);
v___x_3650_ = l_Lean_Meta_withLocalDeclD___at___00Lean_Elab_ComputedFields_overrideCasesOn_spec__3___redArg(v___x_3643_, v___x_3649_, v___f_3648_, v_a_3626_, v_a_3627_, v_a_3628_, v_a_3629_, v_a_3630_);
return v___x_3650_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_ComputedFields_overrideComputedFields___boxed(lean_object* v_a_3651_, lean_object* v_a_3652_, lean_object* v_a_3653_, lean_object* v_a_3654_, lean_object* v_a_3655_, lean_object* v_a_3656_){
_start:
{
lean_object* v_res_3657_; 
v_res_3657_ = l_Lean_Elab_ComputedFields_overrideComputedFields(v_a_3651_, v_a_3652_, v_a_3653_, v_a_3654_, v_a_3655_);
lean_dec(v_a_3655_);
lean_dec_ref(v_a_3654_);
lean_dec(v_a_3653_);
lean_dec_ref(v_a_3652_);
lean_dec_ref(v_a_3651_);
return v_res_3657_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_forallTelescope___at___00Lean_Elab_ComputedFields_mkComputedFieldOverrides_spec__3___redArg___lam__0(lean_object* v_k_3658_, lean_object* v_b_3659_, lean_object* v_c_3660_, lean_object* v___y_3661_, lean_object* v___y_3662_, lean_object* v___y_3663_, lean_object* v___y_3664_){
_start:
{
lean_object* v___x_3666_; 
lean_inc(v___y_3664_);
lean_inc_ref(v___y_3663_);
lean_inc(v___y_3662_);
lean_inc_ref(v___y_3661_);
v___x_3666_ = lean_apply_7(v_k_3658_, v_b_3659_, v_c_3660_, v___y_3661_, v___y_3662_, v___y_3663_, v___y_3664_, lean_box(0));
return v___x_3666_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_forallTelescope___at___00Lean_Elab_ComputedFields_mkComputedFieldOverrides_spec__3___redArg___lam__0___boxed(lean_object* v_k_3667_, lean_object* v_b_3668_, lean_object* v_c_3669_, lean_object* v___y_3670_, lean_object* v___y_3671_, lean_object* v___y_3672_, lean_object* v___y_3673_, lean_object* v___y_3674_){
_start:
{
lean_object* v_res_3675_; 
v_res_3675_ = l_Lean_Meta_forallTelescope___at___00Lean_Elab_ComputedFields_mkComputedFieldOverrides_spec__3___redArg___lam__0(v_k_3667_, v_b_3668_, v_c_3669_, v___y_3670_, v___y_3671_, v___y_3672_, v___y_3673_);
lean_dec(v___y_3673_);
lean_dec_ref(v___y_3672_);
lean_dec(v___y_3671_);
lean_dec_ref(v___y_3670_);
return v_res_3675_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_forallTelescope___at___00Lean_Elab_ComputedFields_mkComputedFieldOverrides_spec__3___redArg(lean_object* v_type_3676_, lean_object* v_k_3677_, uint8_t v_cleanupAnnotations_3678_, lean_object* v___y_3679_, lean_object* v___y_3680_, lean_object* v___y_3681_, lean_object* v___y_3682_){
_start:
{
lean_object* v___f_3684_; uint8_t v___x_3685_; lean_object* v___x_3686_; lean_object* v___x_3687_; 
v___f_3684_ = lean_alloc_closure((void*)(l_Lean_Meta_forallTelescope___at___00Lean_Elab_ComputedFields_mkComputedFieldOverrides_spec__3___redArg___lam__0___boxed), 8, 1);
lean_closure_set(v___f_3684_, 0, v_k_3677_);
v___x_3685_ = 0;
v___x_3686_ = lean_box(0);
v___x_3687_ = l___private_Lean_Meta_Basic_0__Lean_Meta_forallTelescopeReducingAuxAux(lean_box(0), v___x_3685_, v___x_3686_, v_type_3676_, v___f_3684_, v_cleanupAnnotations_3678_, v___x_3685_, v___y_3679_, v___y_3680_, v___y_3681_, v___y_3682_);
if (lean_obj_tag(v___x_3687_) == 0)
{
lean_object* v_a_3688_; lean_object* v___x_3690_; uint8_t v_isShared_3691_; uint8_t v_isSharedCheck_3695_; 
v_a_3688_ = lean_ctor_get(v___x_3687_, 0);
v_isSharedCheck_3695_ = !lean_is_exclusive(v___x_3687_);
if (v_isSharedCheck_3695_ == 0)
{
v___x_3690_ = v___x_3687_;
v_isShared_3691_ = v_isSharedCheck_3695_;
goto v_resetjp_3689_;
}
else
{
lean_inc(v_a_3688_);
lean_dec(v___x_3687_);
v___x_3690_ = lean_box(0);
v_isShared_3691_ = v_isSharedCheck_3695_;
goto v_resetjp_3689_;
}
v_resetjp_3689_:
{
lean_object* v___x_3693_; 
if (v_isShared_3691_ == 0)
{
v___x_3693_ = v___x_3690_;
goto v_reusejp_3692_;
}
else
{
lean_object* v_reuseFailAlloc_3694_; 
v_reuseFailAlloc_3694_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3694_, 0, v_a_3688_);
v___x_3693_ = v_reuseFailAlloc_3694_;
goto v_reusejp_3692_;
}
v_reusejp_3692_:
{
return v___x_3693_;
}
}
}
else
{
lean_object* v_a_3696_; lean_object* v___x_3698_; uint8_t v_isShared_3699_; uint8_t v_isSharedCheck_3703_; 
v_a_3696_ = lean_ctor_get(v___x_3687_, 0);
v_isSharedCheck_3703_ = !lean_is_exclusive(v___x_3687_);
if (v_isSharedCheck_3703_ == 0)
{
v___x_3698_ = v___x_3687_;
v_isShared_3699_ = v_isSharedCheck_3703_;
goto v_resetjp_3697_;
}
else
{
lean_inc(v_a_3696_);
lean_dec(v___x_3687_);
v___x_3698_ = lean_box(0);
v_isShared_3699_ = v_isSharedCheck_3703_;
goto v_resetjp_3697_;
}
v_resetjp_3697_:
{
lean_object* v___x_3701_; 
if (v_isShared_3699_ == 0)
{
v___x_3701_ = v___x_3698_;
goto v_reusejp_3700_;
}
else
{
lean_object* v_reuseFailAlloc_3702_; 
v_reuseFailAlloc_3702_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3702_, 0, v_a_3696_);
v___x_3701_ = v_reuseFailAlloc_3702_;
goto v_reusejp_3700_;
}
v_reusejp_3700_:
{
return v___x_3701_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_forallTelescope___at___00Lean_Elab_ComputedFields_mkComputedFieldOverrides_spec__3___redArg___boxed(lean_object* v_type_3704_, lean_object* v_k_3705_, lean_object* v_cleanupAnnotations_3706_, lean_object* v___y_3707_, lean_object* v___y_3708_, lean_object* v___y_3709_, lean_object* v___y_3710_, lean_object* v___y_3711_){
_start:
{
uint8_t v_cleanupAnnotations_boxed_3712_; lean_object* v_res_3713_; 
v_cleanupAnnotations_boxed_3712_ = lean_unbox(v_cleanupAnnotations_3706_);
v_res_3713_ = l_Lean_Meta_forallTelescope___at___00Lean_Elab_ComputedFields_mkComputedFieldOverrides_spec__3___redArg(v_type_3704_, v_k_3705_, v_cleanupAnnotations_boxed_3712_, v___y_3707_, v___y_3708_, v___y_3709_, v___y_3710_);
lean_dec(v___y_3710_);
lean_dec_ref(v___y_3709_);
lean_dec(v___y_3708_);
lean_dec_ref(v___y_3707_);
return v_res_3713_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_forallTelescope___at___00Lean_Elab_ComputedFields_mkComputedFieldOverrides_spec__3(lean_object* v_00_u03b1_3714_, lean_object* v_type_3715_, lean_object* v_k_3716_, uint8_t v_cleanupAnnotations_3717_, lean_object* v___y_3718_, lean_object* v___y_3719_, lean_object* v___y_3720_, lean_object* v___y_3721_){
_start:
{
lean_object* v___x_3723_; 
v___x_3723_ = l_Lean_Meta_forallTelescope___at___00Lean_Elab_ComputedFields_mkComputedFieldOverrides_spec__3___redArg(v_type_3715_, v_k_3716_, v_cleanupAnnotations_3717_, v___y_3718_, v___y_3719_, v___y_3720_, v___y_3721_);
return v___x_3723_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_forallTelescope___at___00Lean_Elab_ComputedFields_mkComputedFieldOverrides_spec__3___boxed(lean_object* v_00_u03b1_3724_, lean_object* v_type_3725_, lean_object* v_k_3726_, lean_object* v_cleanupAnnotations_3727_, lean_object* v___y_3728_, lean_object* v___y_3729_, lean_object* v___y_3730_, lean_object* v___y_3731_, lean_object* v___y_3732_){
_start:
{
uint8_t v_cleanupAnnotations_boxed_3733_; lean_object* v_res_3734_; 
v_cleanupAnnotations_boxed_3733_ = lean_unbox(v_cleanupAnnotations_3727_);
v_res_3734_ = l_Lean_Meta_forallTelescope___at___00Lean_Elab_ComputedFields_mkComputedFieldOverrides_spec__3(v_00_u03b1_3724_, v_type_3725_, v_k_3726_, v_cleanupAnnotations_boxed_3733_, v___y_3728_, v___y_3729_, v___y_3730_, v___y_3731_);
lean_dec(v___y_3731_);
lean_dec_ref(v___y_3730_);
lean_dec(v___y_3729_);
lean_dec_ref(v___y_3728_);
return v_res_3734_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_ComputedFields_mkComputedFieldOverrides___lam__0(lean_object* v_a_3735_, lean_object* v___x_3736_, lean_object* v___x_3737_, lean_object* v_compFields_3738_, lean_object* v___x_3739_, lean_object* v_val_3740_, lean_object* v_compFieldVars_3741_, lean_object* v___y_3742_, lean_object* v___y_3743_, lean_object* v___y_3744_, lean_object* v___y_3745_){
_start:
{
lean_object* v___x_3747_; lean_object* v___x_3748_; 
v___x_3747_ = lean_alloc_ctor(0, 7, 0);
lean_ctor_set(v___x_3747_, 0, v_a_3735_);
lean_ctor_set(v___x_3747_, 1, v___x_3736_);
lean_ctor_set(v___x_3747_, 2, v___x_3737_);
lean_ctor_set(v___x_3747_, 3, v_compFields_3738_);
lean_ctor_set(v___x_3747_, 4, v_compFieldVars_3741_);
lean_ctor_set(v___x_3747_, 5, v___x_3739_);
lean_ctor_set(v___x_3747_, 6, v_val_3740_);
v___x_3748_ = l_Lean_Elab_ComputedFields_validateComputedFields(v___x_3747_, v___y_3742_, v___y_3743_, v___y_3744_, v___y_3745_);
if (lean_obj_tag(v___x_3748_) == 0)
{
lean_object* v___x_3749_; 
lean_dec_ref_known(v___x_3748_, 1);
v___x_3749_ = l_Lean_Elab_ComputedFields_mkImplType(v___x_3747_, v___y_3742_, v___y_3743_, v___y_3744_, v___y_3745_);
if (lean_obj_tag(v___x_3749_) == 0)
{
lean_object* v_a_3750_; lean_object* v___x_3751_; lean_object* v___x_3752_; lean_object* v___x_3753_; uint8_t v___x_3754_; lean_object* v___x_3755_; 
v_a_3750_ = lean_ctor_get(v___x_3749_, 0);
lean_inc(v_a_3750_);
lean_dec_ref_known(v___x_3749_, 1);
v___x_3751_ = lean_unsigned_to_nat(1u);
v___x_3752_ = lean_mk_empty_array_with_capacity(v___x_3751_);
v___x_3753_ = lean_array_push(v___x_3752_, v_a_3750_);
v___x_3754_ = 1;
v___x_3755_ = l_Lean_compileDecls(v___x_3753_, v___x_3754_, v___y_3744_, v___y_3745_);
if (lean_obj_tag(v___x_3755_) == 0)
{
lean_object* v___x_3756_; 
lean_dec_ref_known(v___x_3755_, 1);
v___x_3756_ = l_Lean_Elab_ComputedFields_overrideCasesOn(v___x_3747_, v___y_3742_, v___y_3743_, v___y_3744_, v___y_3745_);
if (lean_obj_tag(v___x_3756_) == 0)
{
lean_object* v___x_3757_; 
lean_dec_ref_known(v___x_3756_, 1);
v___x_3757_ = l_Lean_Elab_ComputedFields_overrideConstructors(v___x_3747_, v___y_3742_, v___y_3743_, v___y_3744_, v___y_3745_);
if (lean_obj_tag(v___x_3757_) == 0)
{
lean_object* v___x_3758_; 
lean_dec_ref_known(v___x_3757_, 1);
v___x_3758_ = l_Lean_Elab_ComputedFields_overrideComputedFields(v___x_3747_, v___y_3742_, v___y_3743_, v___y_3744_, v___y_3745_);
lean_dec_ref_known(v___x_3747_, 7);
return v___x_3758_;
}
else
{
lean_dec_ref_known(v___x_3747_, 7);
return v___x_3757_;
}
}
else
{
lean_dec_ref_known(v___x_3747_, 7);
return v___x_3756_;
}
}
else
{
lean_dec_ref_known(v___x_3747_, 7);
return v___x_3755_;
}
}
else
{
lean_object* v_a_3759_; lean_object* v___x_3761_; uint8_t v_isShared_3762_; uint8_t v_isSharedCheck_3766_; 
lean_dec_ref_known(v___x_3747_, 7);
v_a_3759_ = lean_ctor_get(v___x_3749_, 0);
v_isSharedCheck_3766_ = !lean_is_exclusive(v___x_3749_);
if (v_isSharedCheck_3766_ == 0)
{
v___x_3761_ = v___x_3749_;
v_isShared_3762_ = v_isSharedCheck_3766_;
goto v_resetjp_3760_;
}
else
{
lean_inc(v_a_3759_);
lean_dec(v___x_3749_);
v___x_3761_ = lean_box(0);
v_isShared_3762_ = v_isSharedCheck_3766_;
goto v_resetjp_3760_;
}
v_resetjp_3760_:
{
lean_object* v___x_3764_; 
if (v_isShared_3762_ == 0)
{
v___x_3764_ = v___x_3761_;
goto v_reusejp_3763_;
}
else
{
lean_object* v_reuseFailAlloc_3765_; 
v_reuseFailAlloc_3765_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3765_, 0, v_a_3759_);
v___x_3764_ = v_reuseFailAlloc_3765_;
goto v_reusejp_3763_;
}
v_reusejp_3763_:
{
return v___x_3764_;
}
}
}
}
else
{
lean_dec_ref_known(v___x_3747_, 7);
return v___x_3748_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_ComputedFields_mkComputedFieldOverrides___lam__0___boxed(lean_object* v_a_3767_, lean_object* v___x_3768_, lean_object* v___x_3769_, lean_object* v_compFields_3770_, lean_object* v___x_3771_, lean_object* v_val_3772_, lean_object* v_compFieldVars_3773_, lean_object* v___y_3774_, lean_object* v___y_3775_, lean_object* v___y_3776_, lean_object* v___y_3777_, lean_object* v___y_3778_){
_start:
{
lean_object* v_res_3779_; 
v_res_3779_ = l_Lean_Elab_ComputedFields_mkComputedFieldOverrides___lam__0(v_a_3767_, v___x_3768_, v___x_3769_, v_compFields_3770_, v___x_3771_, v_val_3772_, v_compFieldVars_3773_, v___y_3774_, v___y_3775_, v___y_3776_, v___y_3777_);
lean_dec(v___y_3777_);
lean_dec_ref(v___y_3776_);
lean_dec(v___y_3775_);
lean_dec_ref(v___y_3774_);
return v_res_3779_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_ComputedFields_mkComputedFieldOverrides_spec__0___lam__0(lean_object* v___x_3780_, lean_object* v___x_3781_, lean_object* v_val_3782_, lean_object* v_v_3783_, lean_object* v_x_3784_, lean_object* v___y_3785_, lean_object* v___y_3786_, lean_object* v___y_3787_, lean_object* v___y_3788_){
_start:
{
lean_object* v___x_3790_; lean_object* v___x_3791_; lean_object* v___x_3792_; lean_object* v___x_3793_; lean_object* v___x_3794_; lean_object* v___x_3795_; 
v___x_3790_ = l_Array_append___redArg(v___x_3780_, v___x_3781_);
v___x_3791_ = lean_unsigned_to_nat(1u);
v___x_3792_ = lean_mk_empty_array_with_capacity(v___x_3791_);
v___x_3793_ = lean_array_push(v___x_3792_, v_val_3782_);
v___x_3794_ = l_Array_append___redArg(v___x_3790_, v___x_3793_);
lean_dec_ref(v___x_3793_);
v___x_3795_ = l_Lean_Meta_mkAppM(v_v_3783_, v___x_3794_, v___y_3785_, v___y_3786_, v___y_3787_, v___y_3788_);
if (lean_obj_tag(v___x_3795_) == 0)
{
lean_object* v_a_3796_; lean_object* v___x_3797_; 
v_a_3796_ = lean_ctor_get(v___x_3795_, 0);
lean_inc(v_a_3796_);
lean_dec_ref_known(v___x_3795_, 1);
v___x_3797_ = lean_infer_type(v_a_3796_, v___y_3785_, v___y_3786_, v___y_3787_, v___y_3788_);
return v___x_3797_;
}
else
{
return v___x_3795_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_ComputedFields_mkComputedFieldOverrides_spec__0___lam__0___boxed(lean_object* v___x_3798_, lean_object* v___x_3799_, lean_object* v_val_3800_, lean_object* v_v_3801_, lean_object* v_x_3802_, lean_object* v___y_3803_, lean_object* v___y_3804_, lean_object* v___y_3805_, lean_object* v___y_3806_, lean_object* v___y_3807_){
_start:
{
lean_object* v_res_3808_; 
v_res_3808_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_ComputedFields_mkComputedFieldOverrides_spec__0___lam__0(v___x_3798_, v___x_3799_, v_val_3800_, v_v_3801_, v_x_3802_, v___y_3803_, v___y_3804_, v___y_3805_, v___y_3806_);
lean_dec(v___y_3806_);
lean_dec_ref(v___y_3805_);
lean_dec(v___y_3804_);
lean_dec_ref(v___y_3803_);
lean_dec_ref(v_x_3802_);
lean_dec_ref(v___x_3799_);
return v_res_3808_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_ComputedFields_mkComputedFieldOverrides_spec__0(lean_object* v___x_3809_, lean_object* v___x_3810_, lean_object* v_val_3811_, size_t v_sz_3812_, size_t v_i_3813_, lean_object* v_bs_3814_){
_start:
{
uint8_t v___x_3815_; 
v___x_3815_ = lean_usize_dec_lt(v_i_3813_, v_sz_3812_);
if (v___x_3815_ == 0)
{
lean_dec_ref(v_val_3811_);
lean_dec_ref(v___x_3810_);
lean_dec_ref(v___x_3809_);
return v_bs_3814_;
}
else
{
lean_object* v_v_3816_; lean_object* v___f_3817_; lean_object* v___x_3818_; lean_object* v_bs_x27_3819_; lean_object* v___x_3820_; lean_object* v___x_3821_; lean_object* v___x_3822_; size_t v___x_3823_; size_t v___x_3824_; lean_object* v___x_3825_; 
v_v_3816_ = lean_array_uget(v_bs_3814_, v_i_3813_);
lean_inc(v_v_3816_);
lean_inc_ref(v_val_3811_);
lean_inc_ref(v___x_3810_);
lean_inc_ref(v___x_3809_);
v___f_3817_ = lean_alloc_closure((void*)(l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_ComputedFields_mkComputedFieldOverrides_spec__0___lam__0___boxed), 10, 4);
lean_closure_set(v___f_3817_, 0, v___x_3809_);
lean_closure_set(v___f_3817_, 1, v___x_3810_);
lean_closure_set(v___f_3817_, 2, v_val_3811_);
lean_closure_set(v___f_3817_, 3, v_v_3816_);
v___x_3818_ = lean_unsigned_to_nat(0u);
v_bs_x27_3819_ = lean_array_uset(v_bs_3814_, v_i_3813_, v___x_3818_);
v___x_3820_ = lean_box(0);
v___x_3821_ = l_Lean_Name_updatePrefix(v_v_3816_, v___x_3820_);
v___x_3822_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3822_, 0, v___x_3821_);
lean_ctor_set(v___x_3822_, 1, v___f_3817_);
v___x_3823_ = ((size_t)1ULL);
v___x_3824_ = lean_usize_add(v_i_3813_, v___x_3823_);
v___x_3825_ = lean_array_uset(v_bs_x27_3819_, v_i_3813_, v___x_3822_);
v_i_3813_ = v___x_3824_;
v_bs_3814_ = v___x_3825_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_ComputedFields_mkComputedFieldOverrides_spec__0___boxed(lean_object* v___x_3827_, lean_object* v___x_3828_, lean_object* v_val_3829_, lean_object* v_sz_3830_, lean_object* v_i_3831_, lean_object* v_bs_3832_){
_start:
{
size_t v_sz_boxed_3833_; size_t v_i_boxed_3834_; lean_object* v_res_3835_; 
v_sz_boxed_3833_ = lean_unbox_usize(v_sz_3830_);
lean_dec(v_sz_3830_);
v_i_boxed_3834_ = lean_unbox_usize(v_i_3831_);
lean_dec(v_i_3831_);
v_res_3835_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_ComputedFields_mkComputedFieldOverrides_spec__0(v___x_3827_, v___x_3828_, v_val_3829_, v_sz_boxed_3833_, v_i_boxed_3834_, v_bs_3832_);
return v_res_3835_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_withLocalDeclsD___at___00Lean_Elab_ComputedFields_mkComputedFieldOverrides_spec__1_spec__1(size_t v_sz_3836_, size_t v_i_3837_, lean_object* v_bs_3838_){
_start:
{
uint8_t v___x_3839_; 
v___x_3839_ = lean_usize_dec_lt(v_i_3837_, v_sz_3836_);
if (v___x_3839_ == 0)
{
return v_bs_3838_;
}
else
{
lean_object* v_v_3840_; lean_object* v_fst_3841_; lean_object* v_snd_3842_; lean_object* v___x_3844_; uint8_t v_isShared_3845_; uint8_t v_isSharedCheck_3858_; 
v_v_3840_ = lean_array_uget(v_bs_3838_, v_i_3837_);
v_fst_3841_ = lean_ctor_get(v_v_3840_, 0);
v_snd_3842_ = lean_ctor_get(v_v_3840_, 1);
v_isSharedCheck_3858_ = !lean_is_exclusive(v_v_3840_);
if (v_isSharedCheck_3858_ == 0)
{
v___x_3844_ = v_v_3840_;
v_isShared_3845_ = v_isSharedCheck_3858_;
goto v_resetjp_3843_;
}
else
{
lean_inc(v_snd_3842_);
lean_inc(v_fst_3841_);
lean_dec(v_v_3840_);
v___x_3844_ = lean_box(0);
v_isShared_3845_ = v_isSharedCheck_3858_;
goto v_resetjp_3843_;
}
v_resetjp_3843_:
{
lean_object* v___x_3846_; lean_object* v_bs_x27_3847_; uint8_t v___x_3848_; lean_object* v___x_3849_; lean_object* v___x_3851_; 
v___x_3846_ = lean_unsigned_to_nat(0u);
v_bs_x27_3847_ = lean_array_uset(v_bs_3838_, v_i_3837_, v___x_3846_);
v___x_3848_ = 0;
v___x_3849_ = lean_box(v___x_3848_);
if (v_isShared_3845_ == 0)
{
lean_ctor_set(v___x_3844_, 0, v___x_3849_);
v___x_3851_ = v___x_3844_;
goto v_reusejp_3850_;
}
else
{
lean_object* v_reuseFailAlloc_3857_; 
v_reuseFailAlloc_3857_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3857_, 0, v___x_3849_);
lean_ctor_set(v_reuseFailAlloc_3857_, 1, v_snd_3842_);
v___x_3851_ = v_reuseFailAlloc_3857_;
goto v_reusejp_3850_;
}
v_reusejp_3850_:
{
lean_object* v___x_3852_; size_t v___x_3853_; size_t v___x_3854_; lean_object* v___x_3855_; 
v___x_3852_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3852_, 0, v_fst_3841_);
lean_ctor_set(v___x_3852_, 1, v___x_3851_);
v___x_3853_ = ((size_t)1ULL);
v___x_3854_ = lean_usize_add(v_i_3837_, v___x_3853_);
v___x_3855_ = lean_array_uset(v_bs_x27_3847_, v_i_3837_, v___x_3852_);
v_i_3837_ = v___x_3854_;
v_bs_3838_ = v___x_3855_;
goto _start;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_withLocalDeclsD___at___00Lean_Elab_ComputedFields_mkComputedFieldOverrides_spec__1_spec__1___boxed(lean_object* v_sz_3859_, lean_object* v_i_3860_, lean_object* v_bs_3861_){
_start:
{
size_t v_sz_boxed_3862_; size_t v_i_boxed_3863_; lean_object* v_res_3864_; 
v_sz_boxed_3862_ = lean_unbox_usize(v_sz_3859_);
lean_dec(v_sz_3859_);
v_i_boxed_3863_ = lean_unbox_usize(v_i_3860_);
lean_dec(v_i_3860_);
v_res_3864_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_withLocalDeclsD___at___00Lean_Elab_ComputedFields_mkComputedFieldOverrides_spec__1_spec__1(v_sz_boxed_3862_, v_i_boxed_3863_, v_bs_3861_);
return v_res_3864_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalDecls_loop___at___00Lean_Meta_withLocalDecls___at___00Lean_Meta_withLocalDeclsD___at___00Lean_Elab_ComputedFields_mkComputedFieldOverrides_spec__1_spec__2_spec__4___lam__0(lean_object* v___x_3865_, lean_object* v___x_3866_, lean_object* v_a_3867_, lean_object* v___y_3868_, lean_object* v___y_3869_, lean_object* v___y_3870_, lean_object* v___y_3871_){
_start:
{
lean_object* v___x_3368__overap_3873_; lean_object* v___x_3874_; 
v___x_3368__overap_3873_ = l_instInhabitedOfMonad___redArg(v___x_3865_, v___x_3866_);
lean_inc(v___y_3871_);
lean_inc_ref(v___y_3870_);
lean_inc(v___y_3869_);
lean_inc_ref(v___y_3868_);
v___x_3874_ = lean_apply_5(v___x_3368__overap_3873_, v___y_3868_, v___y_3869_, v___y_3870_, v___y_3871_, lean_box(0));
return v___x_3874_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalDecls_loop___at___00Lean_Meta_withLocalDecls___at___00Lean_Meta_withLocalDeclsD___at___00Lean_Elab_ComputedFields_mkComputedFieldOverrides_spec__1_spec__2_spec__4___lam__0___boxed(lean_object* v___x_3875_, lean_object* v___x_3876_, lean_object* v_a_3877_, lean_object* v___y_3878_, lean_object* v___y_3879_, lean_object* v___y_3880_, lean_object* v___y_3881_, lean_object* v___y_3882_){
_start:
{
lean_object* v_res_3883_; 
v_res_3883_ = l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalDecls_loop___at___00Lean_Meta_withLocalDecls___at___00Lean_Meta_withLocalDeclsD___at___00Lean_Elab_ComputedFields_mkComputedFieldOverrides_spec__1_spec__2_spec__4___lam__0(v___x_3875_, v___x_3876_, v_a_3877_, v___y_3878_, v___y_3879_, v___y_3880_, v___y_3881_);
lean_dec(v___y_3881_);
lean_dec_ref(v___y_3880_);
lean_dec(v___y_3879_);
lean_dec_ref(v___y_3878_);
lean_dec_ref(v_a_3877_);
return v_res_3883_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00Lean_Elab_ComputedFields_mkComputedFieldOverrides_spec__2_spec__4___at___00__private_Lean_Meta_Basic_0__Lean_Meta_withLocalDecls_loop___at___00Lean_Meta_withLocalDecls___at___00Lean_Meta_withLocalDeclsD___at___00Lean_Elab_ComputedFields_mkComputedFieldOverrides_spec__1_spec__2_spec__4_spec__8___lam__0___boxed(lean_object* v_acc_3884_, lean_object* v_declInfos_3885_, lean_object* v_k_3886_, lean_object* v_kind_3887_, lean_object* v_b_3888_, lean_object* v___y_3889_, lean_object* v___y_3890_, lean_object* v___y_3891_, lean_object* v___y_3892_, lean_object* v___y_3893_){
_start:
{
uint8_t v_kind_boxed_3894_; lean_object* v_res_3895_; 
v_kind_boxed_3894_ = lean_unbox(v_kind_3887_);
v_res_3895_ = l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00Lean_Elab_ComputedFields_mkComputedFieldOverrides_spec__2_spec__4___at___00__private_Lean_Meta_Basic_0__Lean_Meta_withLocalDecls_loop___at___00Lean_Meta_withLocalDecls___at___00Lean_Meta_withLocalDeclsD___at___00Lean_Elab_ComputedFields_mkComputedFieldOverrides_spec__1_spec__2_spec__4_spec__8___lam__0(v_acc_3884_, v_declInfos_3885_, v_k_3886_, v_kind_boxed_3894_, v_b_3888_, v___y_3889_, v___y_3890_, v___y_3891_, v___y_3892_);
lean_dec(v___y_3892_);
lean_dec_ref(v___y_3891_);
lean_dec(v___y_3890_);
lean_dec_ref(v___y_3889_);
return v_res_3895_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00Lean_Elab_ComputedFields_mkComputedFieldOverrides_spec__2_spec__4___at___00__private_Lean_Meta_Basic_0__Lean_Meta_withLocalDecls_loop___at___00Lean_Meta_withLocalDecls___at___00Lean_Meta_withLocalDeclsD___at___00Lean_Elab_ComputedFields_mkComputedFieldOverrides_spec__1_spec__2_spec__4_spec__8(lean_object* v_acc_3896_, lean_object* v_declInfos_3897_, lean_object* v_k_3898_, uint8_t v_kind_3899_, lean_object* v_name_3900_, uint8_t v_bi_3901_, lean_object* v_type_3902_, uint8_t v_kind_3903_, lean_object* v___y_3904_, lean_object* v___y_3905_, lean_object* v___y_3906_, lean_object* v___y_3907_){
_start:
{
lean_object* v___x_3909_; lean_object* v___f_3910_; lean_object* v___x_3911_; 
v___x_3909_ = lean_box(v_kind_3899_);
v___f_3910_ = lean_alloc_closure((void*)(l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00Lean_Elab_ComputedFields_mkComputedFieldOverrides_spec__2_spec__4___at___00__private_Lean_Meta_Basic_0__Lean_Meta_withLocalDecls_loop___at___00Lean_Meta_withLocalDecls___at___00Lean_Meta_withLocalDeclsD___at___00Lean_Elab_ComputedFields_mkComputedFieldOverrides_spec__1_spec__2_spec__4_spec__8___lam__0___boxed), 10, 4);
lean_closure_set(v___f_3910_, 0, v_acc_3896_);
lean_closure_set(v___f_3910_, 1, v_declInfos_3897_);
lean_closure_set(v___f_3910_, 2, v_k_3898_);
lean_closure_set(v___f_3910_, 3, v___x_3909_);
v___x_3911_ = l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalDeclImp(lean_box(0), v_name_3900_, v_bi_3901_, v_type_3902_, v___f_3910_, v_kind_3903_, v___y_3904_, v___y_3905_, v___y_3906_, v___y_3907_);
if (lean_obj_tag(v___x_3911_) == 0)
{
lean_object* v_a_3912_; lean_object* v___x_3914_; uint8_t v_isShared_3915_; uint8_t v_isSharedCheck_3919_; 
v_a_3912_ = lean_ctor_get(v___x_3911_, 0);
v_isSharedCheck_3919_ = !lean_is_exclusive(v___x_3911_);
if (v_isSharedCheck_3919_ == 0)
{
v___x_3914_ = v___x_3911_;
v_isShared_3915_ = v_isSharedCheck_3919_;
goto v_resetjp_3913_;
}
else
{
lean_inc(v_a_3912_);
lean_dec(v___x_3911_);
v___x_3914_ = lean_box(0);
v_isShared_3915_ = v_isSharedCheck_3919_;
goto v_resetjp_3913_;
}
v_resetjp_3913_:
{
lean_object* v___x_3917_; 
if (v_isShared_3915_ == 0)
{
v___x_3917_ = v___x_3914_;
goto v_reusejp_3916_;
}
else
{
lean_object* v_reuseFailAlloc_3918_; 
v_reuseFailAlloc_3918_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3918_, 0, v_a_3912_);
v___x_3917_ = v_reuseFailAlloc_3918_;
goto v_reusejp_3916_;
}
v_reusejp_3916_:
{
return v___x_3917_;
}
}
}
else
{
lean_object* v_a_3920_; lean_object* v___x_3922_; uint8_t v_isShared_3923_; uint8_t v_isSharedCheck_3927_; 
v_a_3920_ = lean_ctor_get(v___x_3911_, 0);
v_isSharedCheck_3927_ = !lean_is_exclusive(v___x_3911_);
if (v_isSharedCheck_3927_ == 0)
{
v___x_3922_ = v___x_3911_;
v_isShared_3923_ = v_isSharedCheck_3927_;
goto v_resetjp_3921_;
}
else
{
lean_inc(v_a_3920_);
lean_dec(v___x_3911_);
v___x_3922_ = lean_box(0);
v_isShared_3923_ = v_isSharedCheck_3927_;
goto v_resetjp_3921_;
}
v_resetjp_3921_:
{
lean_object* v___x_3925_; 
if (v_isShared_3923_ == 0)
{
v___x_3925_ = v___x_3922_;
goto v_reusejp_3924_;
}
else
{
lean_object* v_reuseFailAlloc_3926_; 
v_reuseFailAlloc_3926_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3926_, 0, v_a_3920_);
v___x_3925_ = v_reuseFailAlloc_3926_;
goto v_reusejp_3924_;
}
v_reusejp_3924_:
{
return v___x_3925_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalDecls_loop___at___00Lean_Meta_withLocalDecls___at___00Lean_Meta_withLocalDeclsD___at___00Lean_Elab_ComputedFields_mkComputedFieldOverrides_spec__1_spec__2_spec__4(lean_object* v_declInfos_3928_, lean_object* v_k_3929_, uint8_t v_kind_3930_, lean_object* v_acc_3931_, lean_object* v___y_3932_, lean_object* v___y_3933_, lean_object* v___y_3934_, lean_object* v___y_3935_){
_start:
{
lean_object* v___x_3937_; lean_object* v___x_3938_; lean_object* v_toApplicative_3939_; lean_object* v___x_3941_; uint8_t v_isShared_3942_; uint8_t v_isSharedCheck_4025_; 
v___x_3937_ = lean_obj_once(&l_panic___at___00Lean_getConstInfoCtor___at___00Lean_Elab_ComputedFields_isScalarField_spec__0_spec__0___closed__0, &l_panic___at___00Lean_getConstInfoCtor___at___00Lean_Elab_ComputedFields_isScalarField_spec__0_spec__0___closed__0_once, _init_l_panic___at___00Lean_getConstInfoCtor___at___00Lean_Elab_ComputedFields_isScalarField_spec__0_spec__0___closed__0);
v___x_3938_ = l_StateRefT_x27_instMonad___redArg(v___x_3937_);
v_toApplicative_3939_ = lean_ctor_get(v___x_3938_, 0);
v_isSharedCheck_4025_ = !lean_is_exclusive(v___x_3938_);
if (v_isSharedCheck_4025_ == 0)
{
lean_object* v_unused_4026_; 
v_unused_4026_ = lean_ctor_get(v___x_3938_, 1);
lean_dec(v_unused_4026_);
v___x_3941_ = v___x_3938_;
v_isShared_3942_ = v_isSharedCheck_4025_;
goto v_resetjp_3940_;
}
else
{
lean_inc(v_toApplicative_3939_);
lean_dec(v___x_3938_);
v___x_3941_ = lean_box(0);
v_isShared_3942_ = v_isSharedCheck_4025_;
goto v_resetjp_3940_;
}
v_resetjp_3940_:
{
lean_object* v_toFunctor_3943_; lean_object* v_toSeq_3944_; lean_object* v_toSeqLeft_3945_; lean_object* v_toSeqRight_3946_; lean_object* v___x_3948_; uint8_t v_isShared_3949_; uint8_t v_isSharedCheck_4023_; 
v_toFunctor_3943_ = lean_ctor_get(v_toApplicative_3939_, 0);
v_toSeq_3944_ = lean_ctor_get(v_toApplicative_3939_, 2);
v_toSeqLeft_3945_ = lean_ctor_get(v_toApplicative_3939_, 3);
v_toSeqRight_3946_ = lean_ctor_get(v_toApplicative_3939_, 4);
v_isSharedCheck_4023_ = !lean_is_exclusive(v_toApplicative_3939_);
if (v_isSharedCheck_4023_ == 0)
{
lean_object* v_unused_4024_; 
v_unused_4024_ = lean_ctor_get(v_toApplicative_3939_, 1);
lean_dec(v_unused_4024_);
v___x_3948_ = v_toApplicative_3939_;
v_isShared_3949_ = v_isSharedCheck_4023_;
goto v_resetjp_3947_;
}
else
{
lean_inc(v_toSeqRight_3946_);
lean_inc(v_toSeqLeft_3945_);
lean_inc(v_toSeq_3944_);
lean_inc(v_toFunctor_3943_);
lean_dec(v_toApplicative_3939_);
v___x_3948_ = lean_box(0);
v_isShared_3949_ = v_isSharedCheck_4023_;
goto v_resetjp_3947_;
}
v_resetjp_3947_:
{
lean_object* v___f_3950_; lean_object* v___f_3951_; lean_object* v___f_3952_; lean_object* v___f_3953_; lean_object* v___x_3954_; lean_object* v___f_3955_; lean_object* v___f_3956_; lean_object* v___f_3957_; lean_object* v___x_3959_; 
v___f_3950_ = ((lean_object*)(l_panic___at___00Lean_getConstInfoCtor___at___00Lean_Elab_ComputedFields_isScalarField_spec__0_spec__0___closed__1));
v___f_3951_ = ((lean_object*)(l_panic___at___00Lean_getConstInfoCtor___at___00Lean_Elab_ComputedFields_isScalarField_spec__0_spec__0___closed__2));
lean_inc_ref(v_toFunctor_3943_);
v___f_3952_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__0), 6, 1);
lean_closure_set(v___f_3952_, 0, v_toFunctor_3943_);
v___f_3953_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_3953_, 0, v_toFunctor_3943_);
v___x_3954_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3954_, 0, v___f_3952_);
lean_ctor_set(v___x_3954_, 1, v___f_3953_);
v___f_3955_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_3955_, 0, v_toSeqRight_3946_);
v___f_3956_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__3), 6, 1);
lean_closure_set(v___f_3956_, 0, v_toSeqLeft_3945_);
v___f_3957_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__4), 6, 1);
lean_closure_set(v___f_3957_, 0, v_toSeq_3944_);
if (v_isShared_3949_ == 0)
{
lean_ctor_set(v___x_3948_, 4, v___f_3955_);
lean_ctor_set(v___x_3948_, 3, v___f_3956_);
lean_ctor_set(v___x_3948_, 2, v___f_3957_);
lean_ctor_set(v___x_3948_, 1, v___f_3950_);
lean_ctor_set(v___x_3948_, 0, v___x_3954_);
v___x_3959_ = v___x_3948_;
goto v_reusejp_3958_;
}
else
{
lean_object* v_reuseFailAlloc_4022_; 
v_reuseFailAlloc_4022_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_4022_, 0, v___x_3954_);
lean_ctor_set(v_reuseFailAlloc_4022_, 1, v___f_3950_);
lean_ctor_set(v_reuseFailAlloc_4022_, 2, v___f_3957_);
lean_ctor_set(v_reuseFailAlloc_4022_, 3, v___f_3956_);
lean_ctor_set(v_reuseFailAlloc_4022_, 4, v___f_3955_);
v___x_3959_ = v_reuseFailAlloc_4022_;
goto v_reusejp_3958_;
}
v_reusejp_3958_:
{
lean_object* v___x_3961_; 
if (v_isShared_3942_ == 0)
{
lean_ctor_set(v___x_3941_, 1, v___f_3951_);
lean_ctor_set(v___x_3941_, 0, v___x_3959_);
v___x_3961_ = v___x_3941_;
goto v_reusejp_3960_;
}
else
{
lean_object* v_reuseFailAlloc_4021_; 
v_reuseFailAlloc_4021_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4021_, 0, v___x_3959_);
lean_ctor_set(v_reuseFailAlloc_4021_, 1, v___f_3951_);
v___x_3961_ = v_reuseFailAlloc_4021_;
goto v_reusejp_3960_;
}
v_reusejp_3960_:
{
lean_object* v___x_3962_; lean_object* v_toApplicative_3963_; lean_object* v___x_3965_; uint8_t v_isShared_3966_; uint8_t v_isSharedCheck_4019_; 
v___x_3962_ = l_StateRefT_x27_instMonad___redArg(v___x_3961_);
v_toApplicative_3963_ = lean_ctor_get(v___x_3962_, 0);
v_isSharedCheck_4019_ = !lean_is_exclusive(v___x_3962_);
if (v_isSharedCheck_4019_ == 0)
{
lean_object* v_unused_4020_; 
v_unused_4020_ = lean_ctor_get(v___x_3962_, 1);
lean_dec(v_unused_4020_);
v___x_3965_ = v___x_3962_;
v_isShared_3966_ = v_isSharedCheck_4019_;
goto v_resetjp_3964_;
}
else
{
lean_inc(v_toApplicative_3963_);
lean_dec(v___x_3962_);
v___x_3965_ = lean_box(0);
v_isShared_3966_ = v_isSharedCheck_4019_;
goto v_resetjp_3964_;
}
v_resetjp_3964_:
{
lean_object* v_toFunctor_3967_; lean_object* v_toSeq_3968_; lean_object* v_toSeqLeft_3969_; lean_object* v_toSeqRight_3970_; lean_object* v___x_3972_; uint8_t v_isShared_3973_; uint8_t v_isSharedCheck_4017_; 
v_toFunctor_3967_ = lean_ctor_get(v_toApplicative_3963_, 0);
v_toSeq_3968_ = lean_ctor_get(v_toApplicative_3963_, 2);
v_toSeqLeft_3969_ = lean_ctor_get(v_toApplicative_3963_, 3);
v_toSeqRight_3970_ = lean_ctor_get(v_toApplicative_3963_, 4);
v_isSharedCheck_4017_ = !lean_is_exclusive(v_toApplicative_3963_);
if (v_isSharedCheck_4017_ == 0)
{
lean_object* v_unused_4018_; 
v_unused_4018_ = lean_ctor_get(v_toApplicative_3963_, 1);
lean_dec(v_unused_4018_);
v___x_3972_ = v_toApplicative_3963_;
v_isShared_3973_ = v_isSharedCheck_4017_;
goto v_resetjp_3971_;
}
else
{
lean_inc(v_toSeqRight_3970_);
lean_inc(v_toSeqLeft_3969_);
lean_inc(v_toSeq_3968_);
lean_inc(v_toFunctor_3967_);
lean_dec(v_toApplicative_3963_);
v___x_3972_ = lean_box(0);
v_isShared_3973_ = v_isSharedCheck_4017_;
goto v_resetjp_3971_;
}
v_resetjp_3971_:
{
lean_object* v___f_3974_; lean_object* v___f_3975_; lean_object* v___f_3976_; lean_object* v___f_3977_; lean_object* v___x_3978_; lean_object* v___f_3979_; lean_object* v___f_3980_; lean_object* v___f_3981_; lean_object* v___x_3983_; 
v___f_3974_ = ((lean_object*)(l_panic___at___00Lean_getConstInfoCtor___at___00Lean_Elab_ComputedFields_getComputedFieldValue_spec__2_spec__4___closed__0));
v___f_3975_ = ((lean_object*)(l_panic___at___00Lean_getConstInfoCtor___at___00Lean_Elab_ComputedFields_getComputedFieldValue_spec__2_spec__4___closed__1));
lean_inc_ref(v_toFunctor_3967_);
v___f_3976_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__0), 6, 1);
lean_closure_set(v___f_3976_, 0, v_toFunctor_3967_);
v___f_3977_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_3977_, 0, v_toFunctor_3967_);
v___x_3978_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3978_, 0, v___f_3976_);
lean_ctor_set(v___x_3978_, 1, v___f_3977_);
v___f_3979_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_3979_, 0, v_toSeqRight_3970_);
v___f_3980_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__3), 6, 1);
lean_closure_set(v___f_3980_, 0, v_toSeqLeft_3969_);
v___f_3981_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__4), 6, 1);
lean_closure_set(v___f_3981_, 0, v_toSeq_3968_);
if (v_isShared_3973_ == 0)
{
lean_ctor_set(v___x_3972_, 4, v___f_3979_);
lean_ctor_set(v___x_3972_, 3, v___f_3980_);
lean_ctor_set(v___x_3972_, 2, v___f_3981_);
lean_ctor_set(v___x_3972_, 1, v___f_3974_);
lean_ctor_set(v___x_3972_, 0, v___x_3978_);
v___x_3983_ = v___x_3972_;
goto v_reusejp_3982_;
}
else
{
lean_object* v_reuseFailAlloc_4016_; 
v_reuseFailAlloc_4016_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_4016_, 0, v___x_3978_);
lean_ctor_set(v_reuseFailAlloc_4016_, 1, v___f_3974_);
lean_ctor_set(v_reuseFailAlloc_4016_, 2, v___f_3981_);
lean_ctor_set(v_reuseFailAlloc_4016_, 3, v___f_3980_);
lean_ctor_set(v_reuseFailAlloc_4016_, 4, v___f_3979_);
v___x_3983_ = v_reuseFailAlloc_4016_;
goto v_reusejp_3982_;
}
v_reusejp_3982_:
{
lean_object* v___x_3985_; 
if (v_isShared_3966_ == 0)
{
lean_ctor_set(v___x_3965_, 1, v___f_3975_);
lean_ctor_set(v___x_3965_, 0, v___x_3983_);
v___x_3985_ = v___x_3965_;
goto v_reusejp_3984_;
}
else
{
lean_object* v_reuseFailAlloc_4015_; 
v_reuseFailAlloc_4015_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4015_, 0, v___x_3983_);
lean_ctor_set(v_reuseFailAlloc_4015_, 1, v___f_3975_);
v___x_3985_ = v_reuseFailAlloc_4015_;
goto v_reusejp_3984_;
}
v_reusejp_3984_:
{
lean_object* v___x_3986_; lean_object* v___x_3987_; uint8_t v___x_3988_; 
v___x_3986_ = lean_array_get_size(v_acc_3931_);
v___x_3987_ = lean_array_get_size(v_declInfos_3928_);
v___x_3988_ = lean_nat_dec_lt(v___x_3986_, v___x_3987_);
if (v___x_3988_ == 0)
{
lean_object* v___x_3989_; 
lean_dec_ref(v___x_3985_);
lean_dec_ref(v_declInfos_3928_);
lean_inc(v___y_3935_);
lean_inc_ref(v___y_3934_);
lean_inc(v___y_3933_);
lean_inc_ref(v___y_3932_);
v___x_3989_ = lean_apply_6(v_k_3929_, v_acc_3931_, v___y_3932_, v___y_3933_, v___y_3934_, v___y_3935_, lean_box(0));
return v___x_3989_;
}
else
{
lean_object* v___x_3990_; uint8_t v___x_3991_; lean_object* v___x_3992_; lean_object* v___f_3993_; lean_object* v___f_3994_; lean_object* v___x_3995_; lean_object* v___x_3996_; lean_object* v___x_3997_; lean_object* v___x_3998_; lean_object* v_snd_3999_; lean_object* v_fst_4000_; lean_object* v_fst_4001_; lean_object* v_snd_4002_; lean_object* v___x_4003_; 
v___x_3990_ = lean_box(0);
v___x_3991_ = 0;
v___x_3992_ = l_Lean_instInhabitedExpr;
v___f_3993_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalDecls_loop___at___00Lean_Meta_withLocalDecls___at___00Lean_Meta_withLocalDeclsD___at___00Lean_Elab_ComputedFields_mkComputedFieldOverrides_spec__1_spec__2_spec__4___lam__0___boxed), 8, 2);
lean_closure_set(v___f_3993_, 0, v___x_3985_);
lean_closure_set(v___f_3993_, 1, v___x_3992_);
v___f_3994_ = lean_alloc_closure((void*)(l_Pi_instInhabited___redArg___lam__0), 2, 1);
lean_closure_set(v___f_3994_, 0, v___f_3993_);
v___x_3995_ = lean_box(v___x_3991_);
v___x_3996_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3996_, 0, v___x_3995_);
lean_ctor_set(v___x_3996_, 1, v___f_3994_);
v___x_3997_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3997_, 0, v___x_3990_);
lean_ctor_set(v___x_3997_, 1, v___x_3996_);
v___x_3998_ = lean_array_get(v___x_3997_, v_declInfos_3928_, v___x_3986_);
lean_dec_ref_known(v___x_3997_, 2);
v_snd_3999_ = lean_ctor_get(v___x_3998_, 1);
lean_inc(v_snd_3999_);
v_fst_4000_ = lean_ctor_get(v___x_3998_, 0);
lean_inc(v_fst_4000_);
lean_dec(v___x_3998_);
v_fst_4001_ = lean_ctor_get(v_snd_3999_, 0);
lean_inc(v_fst_4001_);
v_snd_4002_ = lean_ctor_get(v_snd_3999_, 1);
lean_inc(v_snd_4002_);
lean_dec(v_snd_3999_);
lean_inc(v___y_3935_);
lean_inc_ref(v___y_3934_);
lean_inc(v___y_3933_);
lean_inc_ref(v___y_3932_);
lean_inc_ref(v_acc_3931_);
v___x_4003_ = lean_apply_6(v_snd_4002_, v_acc_3931_, v___y_3932_, v___y_3933_, v___y_3934_, v___y_3935_, lean_box(0));
if (lean_obj_tag(v___x_4003_) == 0)
{
lean_object* v_a_4004_; uint8_t v___x_4005_; lean_object* v___x_4006_; 
v_a_4004_ = lean_ctor_get(v___x_4003_, 0);
lean_inc(v_a_4004_);
lean_dec_ref_known(v___x_4003_, 1);
v___x_4005_ = lean_unbox(v_fst_4001_);
lean_dec(v_fst_4001_);
v___x_4006_ = l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00Lean_Elab_ComputedFields_mkComputedFieldOverrides_spec__2_spec__4___at___00__private_Lean_Meta_Basic_0__Lean_Meta_withLocalDecls_loop___at___00Lean_Meta_withLocalDecls___at___00Lean_Meta_withLocalDeclsD___at___00Lean_Elab_ComputedFields_mkComputedFieldOverrides_spec__1_spec__2_spec__4_spec__8(v_acc_3931_, v_declInfos_3928_, v_k_3929_, v_kind_3930_, v_fst_4000_, v___x_4005_, v_a_4004_, v_kind_3930_, v___y_3932_, v___y_3933_, v___y_3934_, v___y_3935_);
return v___x_4006_;
}
else
{
lean_object* v_a_4007_; lean_object* v___x_4009_; uint8_t v_isShared_4010_; uint8_t v_isSharedCheck_4014_; 
lean_dec(v_fst_4001_);
lean_dec(v_fst_4000_);
lean_dec_ref(v_acc_3931_);
lean_dec_ref(v_k_3929_);
lean_dec_ref(v_declInfos_3928_);
v_a_4007_ = lean_ctor_get(v___x_4003_, 0);
v_isSharedCheck_4014_ = !lean_is_exclusive(v___x_4003_);
if (v_isSharedCheck_4014_ == 0)
{
v___x_4009_ = v___x_4003_;
v_isShared_4010_ = v_isSharedCheck_4014_;
goto v_resetjp_4008_;
}
else
{
lean_inc(v_a_4007_);
lean_dec(v___x_4003_);
v___x_4009_ = lean_box(0);
v_isShared_4010_ = v_isSharedCheck_4014_;
goto v_resetjp_4008_;
}
v_resetjp_4008_:
{
lean_object* v___x_4012_; 
if (v_isShared_4010_ == 0)
{
v___x_4012_ = v___x_4009_;
goto v_reusejp_4011_;
}
else
{
lean_object* v_reuseFailAlloc_4013_; 
v_reuseFailAlloc_4013_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4013_, 0, v_a_4007_);
v___x_4012_ = v_reuseFailAlloc_4013_;
goto v_reusejp_4011_;
}
v_reusejp_4011_:
{
return v___x_4012_;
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
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00Lean_Elab_ComputedFields_mkComputedFieldOverrides_spec__2_spec__4___at___00__private_Lean_Meta_Basic_0__Lean_Meta_withLocalDecls_loop___at___00Lean_Meta_withLocalDecls___at___00Lean_Meta_withLocalDeclsD___at___00Lean_Elab_ComputedFields_mkComputedFieldOverrides_spec__1_spec__2_spec__4_spec__8___lam__0(lean_object* v_acc_4027_, lean_object* v_declInfos_4028_, lean_object* v_k_4029_, uint8_t v_kind_4030_, lean_object* v_b_4031_, lean_object* v___y_4032_, lean_object* v___y_4033_, lean_object* v___y_4034_, lean_object* v___y_4035_){
_start:
{
lean_object* v___x_4037_; lean_object* v___x_4038_; 
v___x_4037_ = lean_array_push(v_acc_4027_, v_b_4031_);
v___x_4038_ = l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalDecls_loop___at___00Lean_Meta_withLocalDecls___at___00Lean_Meta_withLocalDeclsD___at___00Lean_Elab_ComputedFields_mkComputedFieldOverrides_spec__1_spec__2_spec__4(v_declInfos_4028_, v_k_4029_, v_kind_4030_, v___x_4037_, v___y_4032_, v___y_4033_, v___y_4034_, v___y_4035_);
return v___x_4038_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00Lean_Elab_ComputedFields_mkComputedFieldOverrides_spec__2_spec__4___at___00__private_Lean_Meta_Basic_0__Lean_Meta_withLocalDecls_loop___at___00Lean_Meta_withLocalDecls___at___00Lean_Meta_withLocalDeclsD___at___00Lean_Elab_ComputedFields_mkComputedFieldOverrides_spec__1_spec__2_spec__4_spec__8___boxed(lean_object* v_acc_4039_, lean_object* v_declInfos_4040_, lean_object* v_k_4041_, lean_object* v_kind_4042_, lean_object* v_name_4043_, lean_object* v_bi_4044_, lean_object* v_type_4045_, lean_object* v_kind_4046_, lean_object* v___y_4047_, lean_object* v___y_4048_, lean_object* v___y_4049_, lean_object* v___y_4050_, lean_object* v___y_4051_){
_start:
{
uint8_t v_kind_boxed_4052_; uint8_t v_bi_boxed_4053_; uint8_t v_kind_boxed_4054_; lean_object* v_res_4055_; 
v_kind_boxed_4052_ = lean_unbox(v_kind_4042_);
v_bi_boxed_4053_ = lean_unbox(v_bi_4044_);
v_kind_boxed_4054_ = lean_unbox(v_kind_4046_);
v_res_4055_ = l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00Lean_Elab_ComputedFields_mkComputedFieldOverrides_spec__2_spec__4___at___00__private_Lean_Meta_Basic_0__Lean_Meta_withLocalDecls_loop___at___00Lean_Meta_withLocalDecls___at___00Lean_Meta_withLocalDeclsD___at___00Lean_Elab_ComputedFields_mkComputedFieldOverrides_spec__1_spec__2_spec__4_spec__8(v_acc_4039_, v_declInfos_4040_, v_k_4041_, v_kind_boxed_4052_, v_name_4043_, v_bi_boxed_4053_, v_type_4045_, v_kind_boxed_4054_, v___y_4047_, v___y_4048_, v___y_4049_, v___y_4050_);
lean_dec(v___y_4050_);
lean_dec_ref(v___y_4049_);
lean_dec(v___y_4048_);
lean_dec_ref(v___y_4047_);
return v_res_4055_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalDecls_loop___at___00Lean_Meta_withLocalDecls___at___00Lean_Meta_withLocalDeclsD___at___00Lean_Elab_ComputedFields_mkComputedFieldOverrides_spec__1_spec__2_spec__4___boxed(lean_object* v_declInfos_4056_, lean_object* v_k_4057_, lean_object* v_kind_4058_, lean_object* v_acc_4059_, lean_object* v___y_4060_, lean_object* v___y_4061_, lean_object* v___y_4062_, lean_object* v___y_4063_, lean_object* v___y_4064_){
_start:
{
uint8_t v_kind_boxed_4065_; lean_object* v_res_4066_; 
v_kind_boxed_4065_ = lean_unbox(v_kind_4058_);
v_res_4066_ = l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalDecls_loop___at___00Lean_Meta_withLocalDecls___at___00Lean_Meta_withLocalDeclsD___at___00Lean_Elab_ComputedFields_mkComputedFieldOverrides_spec__1_spec__2_spec__4(v_declInfos_4056_, v_k_4057_, v_kind_boxed_4065_, v_acc_4059_, v___y_4060_, v___y_4061_, v___y_4062_, v___y_4063_);
lean_dec(v___y_4063_);
lean_dec_ref(v___y_4062_);
lean_dec(v___y_4061_);
lean_dec_ref(v___y_4060_);
return v_res_4066_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecls___at___00Lean_Meta_withLocalDeclsD___at___00Lean_Elab_ComputedFields_mkComputedFieldOverrides_spec__1_spec__2(lean_object* v_declInfos_4067_, lean_object* v_k_4068_, uint8_t v_kind_4069_, lean_object* v___y_4070_, lean_object* v___y_4071_, lean_object* v___y_4072_, lean_object* v___y_4073_){
_start:
{
lean_object* v___x_4075_; lean_object* v___x_4076_; 
v___x_4075_ = ((lean_object*)(l_Lean_Elab_ComputedFields_getComputedFieldValue___closed__4));
v___x_4076_ = l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalDecls_loop___at___00Lean_Meta_withLocalDecls___at___00Lean_Meta_withLocalDeclsD___at___00Lean_Elab_ComputedFields_mkComputedFieldOverrides_spec__1_spec__2_spec__4(v_declInfos_4067_, v_k_4068_, v_kind_4069_, v___x_4075_, v___y_4070_, v___y_4071_, v___y_4072_, v___y_4073_);
return v___x_4076_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecls___at___00Lean_Meta_withLocalDeclsD___at___00Lean_Elab_ComputedFields_mkComputedFieldOverrides_spec__1_spec__2___boxed(lean_object* v_declInfos_4077_, lean_object* v_k_4078_, lean_object* v_kind_4079_, lean_object* v___y_4080_, lean_object* v___y_4081_, lean_object* v___y_4082_, lean_object* v___y_4083_, lean_object* v___y_4084_){
_start:
{
uint8_t v_kind_boxed_4085_; lean_object* v_res_4086_; 
v_kind_boxed_4085_ = lean_unbox(v_kind_4079_);
v_res_4086_ = l_Lean_Meta_withLocalDecls___at___00Lean_Meta_withLocalDeclsD___at___00Lean_Elab_ComputedFields_mkComputedFieldOverrides_spec__1_spec__2(v_declInfos_4077_, v_k_4078_, v_kind_boxed_4085_, v___y_4080_, v___y_4081_, v___y_4082_, v___y_4083_);
lean_dec(v___y_4083_);
lean_dec_ref(v___y_4082_);
lean_dec(v___y_4081_);
lean_dec_ref(v___y_4080_);
return v_res_4086_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDeclsD___at___00Lean_Elab_ComputedFields_mkComputedFieldOverrides_spec__1(lean_object* v_declInfos_4087_, lean_object* v_k_4088_, uint8_t v_kind_4089_, lean_object* v___y_4090_, lean_object* v___y_4091_, lean_object* v___y_4092_, lean_object* v___y_4093_){
_start:
{
size_t v_sz_4095_; size_t v___x_4096_; lean_object* v___x_4097_; lean_object* v___x_4098_; 
v_sz_4095_ = lean_array_size(v_declInfos_4087_);
v___x_4096_ = ((size_t)0ULL);
v___x_4097_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_withLocalDeclsD___at___00Lean_Elab_ComputedFields_mkComputedFieldOverrides_spec__1_spec__1(v_sz_4095_, v___x_4096_, v_declInfos_4087_);
v___x_4098_ = l_Lean_Meta_withLocalDecls___at___00Lean_Meta_withLocalDeclsD___at___00Lean_Elab_ComputedFields_mkComputedFieldOverrides_spec__1_spec__2(v___x_4097_, v_k_4088_, v_kind_4089_, v___y_4090_, v___y_4091_, v___y_4092_, v___y_4093_);
return v___x_4098_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDeclsD___at___00Lean_Elab_ComputedFields_mkComputedFieldOverrides_spec__1___boxed(lean_object* v_declInfos_4099_, lean_object* v_k_4100_, lean_object* v_kind_4101_, lean_object* v___y_4102_, lean_object* v___y_4103_, lean_object* v___y_4104_, lean_object* v___y_4105_, lean_object* v___y_4106_){
_start:
{
uint8_t v_kind_boxed_4107_; lean_object* v_res_4108_; 
v_kind_boxed_4107_ = lean_unbox(v_kind_4101_);
v_res_4108_ = l_Lean_Meta_withLocalDeclsD___at___00Lean_Elab_ComputedFields_mkComputedFieldOverrides_spec__1(v_declInfos_4099_, v_k_4100_, v_kind_boxed_4107_, v___y_4102_, v___y_4103_, v___y_4104_, v___y_4105_);
lean_dec(v___y_4105_);
lean_dec_ref(v___y_4104_);
lean_dec(v___y_4103_);
lean_dec_ref(v___y_4102_);
return v_res_4108_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_ComputedFields_mkComputedFieldOverrides___lam__1(lean_object* v_paramsIndices_4109_, lean_object* v_numParams_4110_, lean_object* v_a_4111_, lean_object* v___x_4112_, lean_object* v_compFields_4113_, lean_object* v_val_4114_, lean_object* v___y_4115_, lean_object* v___y_4116_, lean_object* v___y_4117_, lean_object* v___y_4118_){
_start:
{
lean_object* v___x_4120_; lean_object* v___x_4121_; lean_object* v___x_4122_; lean_object* v___x_4123_; lean_object* v_lower_4125_; lean_object* v_upper_4126_; lean_object* v___x_4135_; uint8_t v___x_4136_; 
v___x_4120_ = lean_unsigned_to_nat(0u);
lean_inc(v_numParams_4110_);
lean_inc_ref(v_paramsIndices_4109_);
v___x_4121_ = l_Array_toSubarray___redArg(v_paramsIndices_4109_, v___x_4120_, v_numParams_4110_);
v___x_4122_ = ((lean_object*)(l_Lean_Elab_ComputedFields_getComputedFieldValue___closed__4));
v___x_4123_ = l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00Lean_Elab_ComputedFields_overrideCasesOn_spec__1___redArg(v___x_4121_, v___x_4122_);
v___x_4135_ = lean_array_get_size(v_paramsIndices_4109_);
v___x_4136_ = lean_nat_dec_le(v_numParams_4110_, v___x_4120_);
if (v___x_4136_ == 0)
{
v_lower_4125_ = v_numParams_4110_;
v_upper_4126_ = v___x_4135_;
goto v___jp_4124_;
}
else
{
lean_dec(v_numParams_4110_);
v_lower_4125_ = v___x_4120_;
v_upper_4126_ = v___x_4135_;
goto v___jp_4124_;
}
v___jp_4124_:
{
lean_object* v___x_4127_; lean_object* v___x_4128_; lean_object* v___f_4129_; size_t v_sz_4130_; size_t v___x_4131_; lean_object* v___x_4132_; uint8_t v___x_4133_; lean_object* v___x_4134_; 
v___x_4127_ = l_Array_toSubarray___redArg(v_paramsIndices_4109_, v_lower_4125_, v_upper_4126_);
v___x_4128_ = l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00Lean_Elab_ComputedFields_overrideCasesOn_spec__1___redArg(v___x_4127_, v___x_4122_);
lean_inc_ref(v_val_4114_);
lean_inc_ref(v___x_4128_);
lean_inc_ref(v_compFields_4113_);
lean_inc_ref(v___x_4123_);
v___f_4129_ = lean_alloc_closure((void*)(l_Lean_Elab_ComputedFields_mkComputedFieldOverrides___lam__0___boxed), 12, 6);
lean_closure_set(v___f_4129_, 0, v_a_4111_);
lean_closure_set(v___f_4129_, 1, v___x_4112_);
lean_closure_set(v___f_4129_, 2, v___x_4123_);
lean_closure_set(v___f_4129_, 3, v_compFields_4113_);
lean_closure_set(v___f_4129_, 4, v___x_4128_);
lean_closure_set(v___f_4129_, 5, v_val_4114_);
v_sz_4130_ = lean_array_size(v_compFields_4113_);
v___x_4131_ = ((size_t)0ULL);
v___x_4132_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_ComputedFields_mkComputedFieldOverrides_spec__0(v___x_4123_, v___x_4128_, v_val_4114_, v_sz_4130_, v___x_4131_, v_compFields_4113_);
v___x_4133_ = 0;
v___x_4134_ = l_Lean_Meta_withLocalDeclsD___at___00Lean_Elab_ComputedFields_mkComputedFieldOverrides_spec__1(v___x_4132_, v___f_4129_, v___x_4133_, v___y_4115_, v___y_4116_, v___y_4117_, v___y_4118_);
return v___x_4134_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_ComputedFields_mkComputedFieldOverrides___lam__1___boxed(lean_object* v_paramsIndices_4137_, lean_object* v_numParams_4138_, lean_object* v_a_4139_, lean_object* v___x_4140_, lean_object* v_compFields_4141_, lean_object* v_val_4142_, lean_object* v___y_4143_, lean_object* v___y_4144_, lean_object* v___y_4145_, lean_object* v___y_4146_, lean_object* v___y_4147_){
_start:
{
lean_object* v_res_4148_; 
v_res_4148_ = l_Lean_Elab_ComputedFields_mkComputedFieldOverrides___lam__1(v_paramsIndices_4137_, v_numParams_4138_, v_a_4139_, v___x_4140_, v_compFields_4141_, v_val_4142_, v___y_4143_, v___y_4144_, v___y_4145_, v___y_4146_);
lean_dec(v___y_4146_);
lean_dec_ref(v___y_4145_);
lean_dec(v___y_4144_);
lean_dec_ref(v___y_4143_);
return v_res_4148_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00Lean_Elab_ComputedFields_mkComputedFieldOverrides_spec__2_spec__4___redArg___lam__0(lean_object* v_k_4149_, lean_object* v_b_4150_, lean_object* v___y_4151_, lean_object* v___y_4152_, lean_object* v___y_4153_, lean_object* v___y_4154_){
_start:
{
lean_object* v___x_4156_; 
lean_inc(v___y_4154_);
lean_inc_ref(v___y_4153_);
lean_inc(v___y_4152_);
lean_inc_ref(v___y_4151_);
v___x_4156_ = lean_apply_6(v_k_4149_, v_b_4150_, v___y_4151_, v___y_4152_, v___y_4153_, v___y_4154_, lean_box(0));
return v___x_4156_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00Lean_Elab_ComputedFields_mkComputedFieldOverrides_spec__2_spec__4___redArg___lam__0___boxed(lean_object* v_k_4157_, lean_object* v_b_4158_, lean_object* v___y_4159_, lean_object* v___y_4160_, lean_object* v___y_4161_, lean_object* v___y_4162_, lean_object* v___y_4163_){
_start:
{
lean_object* v_res_4164_; 
v_res_4164_ = l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00Lean_Elab_ComputedFields_mkComputedFieldOverrides_spec__2_spec__4___redArg___lam__0(v_k_4157_, v_b_4158_, v___y_4159_, v___y_4160_, v___y_4161_, v___y_4162_);
lean_dec(v___y_4162_);
lean_dec_ref(v___y_4161_);
lean_dec(v___y_4160_);
lean_dec_ref(v___y_4159_);
return v_res_4164_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00Lean_Elab_ComputedFields_mkComputedFieldOverrides_spec__2_spec__4___redArg(lean_object* v_name_4165_, uint8_t v_bi_4166_, lean_object* v_type_4167_, lean_object* v_k_4168_, uint8_t v_kind_4169_, lean_object* v___y_4170_, lean_object* v___y_4171_, lean_object* v___y_4172_, lean_object* v___y_4173_){
_start:
{
lean_object* v___f_4175_; lean_object* v___x_4176_; 
v___f_4175_ = lean_alloc_closure((void*)(l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00Lean_Elab_ComputedFields_mkComputedFieldOverrides_spec__2_spec__4___redArg___lam__0___boxed), 7, 1);
lean_closure_set(v___f_4175_, 0, v_k_4168_);
v___x_4176_ = l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalDeclImp(lean_box(0), v_name_4165_, v_bi_4166_, v_type_4167_, v___f_4175_, v_kind_4169_, v___y_4170_, v___y_4171_, v___y_4172_, v___y_4173_);
if (lean_obj_tag(v___x_4176_) == 0)
{
lean_object* v_a_4177_; lean_object* v___x_4179_; uint8_t v_isShared_4180_; uint8_t v_isSharedCheck_4184_; 
v_a_4177_ = lean_ctor_get(v___x_4176_, 0);
v_isSharedCheck_4184_ = !lean_is_exclusive(v___x_4176_);
if (v_isSharedCheck_4184_ == 0)
{
v___x_4179_ = v___x_4176_;
v_isShared_4180_ = v_isSharedCheck_4184_;
goto v_resetjp_4178_;
}
else
{
lean_inc(v_a_4177_);
lean_dec(v___x_4176_);
v___x_4179_ = lean_box(0);
v_isShared_4180_ = v_isSharedCheck_4184_;
goto v_resetjp_4178_;
}
v_resetjp_4178_:
{
lean_object* v___x_4182_; 
if (v_isShared_4180_ == 0)
{
v___x_4182_ = v___x_4179_;
goto v_reusejp_4181_;
}
else
{
lean_object* v_reuseFailAlloc_4183_; 
v_reuseFailAlloc_4183_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4183_, 0, v_a_4177_);
v___x_4182_ = v_reuseFailAlloc_4183_;
goto v_reusejp_4181_;
}
v_reusejp_4181_:
{
return v___x_4182_;
}
}
}
else
{
lean_object* v_a_4185_; lean_object* v___x_4187_; uint8_t v_isShared_4188_; uint8_t v_isSharedCheck_4192_; 
v_a_4185_ = lean_ctor_get(v___x_4176_, 0);
v_isSharedCheck_4192_ = !lean_is_exclusive(v___x_4176_);
if (v_isSharedCheck_4192_ == 0)
{
v___x_4187_ = v___x_4176_;
v_isShared_4188_ = v_isSharedCheck_4192_;
goto v_resetjp_4186_;
}
else
{
lean_inc(v_a_4185_);
lean_dec(v___x_4176_);
v___x_4187_ = lean_box(0);
v_isShared_4188_ = v_isSharedCheck_4192_;
goto v_resetjp_4186_;
}
v_resetjp_4186_:
{
lean_object* v___x_4190_; 
if (v_isShared_4188_ == 0)
{
v___x_4190_ = v___x_4187_;
goto v_reusejp_4189_;
}
else
{
lean_object* v_reuseFailAlloc_4191_; 
v_reuseFailAlloc_4191_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4191_, 0, v_a_4185_);
v___x_4190_ = v_reuseFailAlloc_4191_;
goto v_reusejp_4189_;
}
v_reusejp_4189_:
{
return v___x_4190_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00Lean_Elab_ComputedFields_mkComputedFieldOverrides_spec__2_spec__4___redArg___boxed(lean_object* v_name_4193_, lean_object* v_bi_4194_, lean_object* v_type_4195_, lean_object* v_k_4196_, lean_object* v_kind_4197_, lean_object* v___y_4198_, lean_object* v___y_4199_, lean_object* v___y_4200_, lean_object* v___y_4201_, lean_object* v___y_4202_){
_start:
{
uint8_t v_bi_boxed_4203_; uint8_t v_kind_boxed_4204_; lean_object* v_res_4205_; 
v_bi_boxed_4203_ = lean_unbox(v_bi_4194_);
v_kind_boxed_4204_ = lean_unbox(v_kind_4197_);
v_res_4205_ = l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00Lean_Elab_ComputedFields_mkComputedFieldOverrides_spec__2_spec__4___redArg(v_name_4193_, v_bi_boxed_4203_, v_type_4195_, v_k_4196_, v_kind_boxed_4204_, v___y_4198_, v___y_4199_, v___y_4200_, v___y_4201_);
lean_dec(v___y_4201_);
lean_dec_ref(v___y_4200_);
lean_dec(v___y_4199_);
lean_dec_ref(v___y_4198_);
return v_res_4205_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDeclD___at___00Lean_Elab_ComputedFields_mkComputedFieldOverrides_spec__2___redArg(lean_object* v_name_4206_, lean_object* v_type_4207_, lean_object* v_k_4208_, lean_object* v___y_4209_, lean_object* v___y_4210_, lean_object* v___y_4211_, lean_object* v___y_4212_){
_start:
{
uint8_t v___x_4214_; uint8_t v___x_4215_; lean_object* v___x_4216_; 
v___x_4214_ = 0;
v___x_4215_ = 0;
v___x_4216_ = l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00Lean_Elab_ComputedFields_mkComputedFieldOverrides_spec__2_spec__4___redArg(v_name_4206_, v___x_4214_, v_type_4207_, v_k_4208_, v___x_4215_, v___y_4209_, v___y_4210_, v___y_4211_, v___y_4212_);
return v___x_4216_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDeclD___at___00Lean_Elab_ComputedFields_mkComputedFieldOverrides_spec__2___redArg___boxed(lean_object* v_name_4217_, lean_object* v_type_4218_, lean_object* v_k_4219_, lean_object* v___y_4220_, lean_object* v___y_4221_, lean_object* v___y_4222_, lean_object* v___y_4223_, lean_object* v___y_4224_){
_start:
{
lean_object* v_res_4225_; 
v_res_4225_ = l_Lean_Meta_withLocalDeclD___at___00Lean_Elab_ComputedFields_mkComputedFieldOverrides_spec__2___redArg(v_name_4217_, v_type_4218_, v_k_4219_, v___y_4220_, v___y_4221_, v___y_4222_, v___y_4223_);
lean_dec(v___y_4223_);
lean_dec_ref(v___y_4222_);
lean_dec(v___y_4221_);
lean_dec_ref(v___y_4220_);
return v_res_4225_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_ComputedFields_mkComputedFieldOverrides___lam__2(lean_object* v_numParams_4226_, lean_object* v_a_4227_, lean_object* v___x_4228_, lean_object* v_compFields_4229_, lean_object* v_name_4230_, lean_object* v_paramsIndices_4231_, lean_object* v_x_4232_, lean_object* v___y_4233_, lean_object* v___y_4234_, lean_object* v___y_4235_, lean_object* v___y_4236_){
_start:
{
lean_object* v___f_4238_; lean_object* v___x_4239_; lean_object* v___x_4240_; lean_object* v___x_4241_; lean_object* v___x_4242_; 
lean_inc(v___x_4228_);
lean_inc_ref(v_paramsIndices_4231_);
v___f_4238_ = lean_alloc_closure((void*)(l_Lean_Elab_ComputedFields_mkComputedFieldOverrides___lam__1___boxed), 11, 5);
lean_closure_set(v___f_4238_, 0, v_paramsIndices_4231_);
lean_closure_set(v___f_4238_, 1, v_numParams_4226_);
lean_closure_set(v___f_4238_, 2, v_a_4227_);
lean_closure_set(v___f_4238_, 3, v___x_4228_);
lean_closure_set(v___f_4238_, 4, v_compFields_4229_);
v___x_4239_ = ((lean_object*)(l_Lean_Elab_ComputedFields_overrideComputedFields___closed__1));
v___x_4240_ = l_Lean_mkConst(v_name_4230_, v___x_4228_);
v___x_4241_ = l_Lean_mkAppN(v___x_4240_, v_paramsIndices_4231_);
lean_dec_ref(v_paramsIndices_4231_);
v___x_4242_ = l_Lean_Meta_withLocalDeclD___at___00Lean_Elab_ComputedFields_mkComputedFieldOverrides_spec__2___redArg(v___x_4239_, v___x_4241_, v___f_4238_, v___y_4233_, v___y_4234_, v___y_4235_, v___y_4236_);
return v___x_4242_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_ComputedFields_mkComputedFieldOverrides___lam__2___boxed(lean_object* v_numParams_4243_, lean_object* v_a_4244_, lean_object* v___x_4245_, lean_object* v_compFields_4246_, lean_object* v_name_4247_, lean_object* v_paramsIndices_4248_, lean_object* v_x_4249_, lean_object* v___y_4250_, lean_object* v___y_4251_, lean_object* v___y_4252_, lean_object* v___y_4253_, lean_object* v___y_4254_){
_start:
{
lean_object* v_res_4255_; 
v_res_4255_ = l_Lean_Elab_ComputedFields_mkComputedFieldOverrides___lam__2(v_numParams_4243_, v_a_4244_, v___x_4245_, v_compFields_4246_, v_name_4247_, v_paramsIndices_4248_, v_x_4249_, v___y_4250_, v___y_4251_, v___y_4252_, v___y_4253_);
lean_dec(v___y_4253_);
lean_dec_ref(v___y_4252_);
lean_dec(v___y_4251_);
lean_dec_ref(v___y_4250_);
lean_dec_ref(v_x_4249_);
return v_res_4255_;
}
}
static lean_object* _init_l_Lean_Elab_ComputedFields_mkComputedFieldOverrides___closed__1(void){
_start:
{
lean_object* v___x_4257_; lean_object* v___x_4258_; 
v___x_4257_ = ((lean_object*)(l_Lean_Elab_ComputedFields_mkComputedFieldOverrides___closed__0));
v___x_4258_ = l_Lean_stringToMessageData(v___x_4257_);
return v___x_4258_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_ComputedFields_mkComputedFieldOverrides(lean_object* v_declName_4259_, lean_object* v_compFields_4260_, lean_object* v_a_4261_, lean_object* v_a_4262_, lean_object* v_a_4263_, lean_object* v_a_4264_){
_start:
{
lean_object* v___x_4266_; 
v___x_4266_ = l_Lean_getConstInfoInduct___at___00Lean_Elab_ComputedFields_getComputedFieldValue_spec__3(v_declName_4259_, v_a_4261_, v_a_4262_, v_a_4263_, v_a_4264_);
if (lean_obj_tag(v___x_4266_) == 0)
{
lean_object* v_a_4267_; lean_object* v_toConstantVal_4268_; lean_object* v_numParams_4269_; lean_object* v_ctors_4270_; lean_object* v___y_4272_; lean_object* v___y_4273_; lean_object* v___y_4274_; lean_object* v___y_4275_; lean_object* v___x_4284_; lean_object* v___x_4285_; uint8_t v___x_4286_; 
v_a_4267_ = lean_ctor_get(v___x_4266_, 0);
lean_inc(v_a_4267_);
lean_dec_ref_known(v___x_4266_, 1);
v_toConstantVal_4268_ = lean_ctor_get(v_a_4267_, 0);
v_numParams_4269_ = lean_ctor_get(v_a_4267_, 1);
lean_inc(v_numParams_4269_);
v_ctors_4270_ = lean_ctor_get(v_a_4267_, 4);
v___x_4284_ = l_List_lengthTR___redArg(v_ctors_4270_);
v___x_4285_ = lean_unsigned_to_nat(2u);
v___x_4286_ = lean_nat_dec_lt(v___x_4284_, v___x_4285_);
lean_dec(v___x_4284_);
if (v___x_4286_ == 0)
{
v___y_4272_ = v_a_4261_;
v___y_4273_ = v_a_4262_;
v___y_4274_ = v_a_4263_;
v___y_4275_ = v_a_4264_;
goto v___jp_4271_;
}
else
{
lean_object* v___x_4287_; lean_object* v___x_4288_; 
lean_dec(v_numParams_4269_);
lean_dec(v_a_4267_);
lean_dec_ref(v_compFields_4260_);
v___x_4287_ = lean_obj_once(&l_Lean_Elab_ComputedFields_mkComputedFieldOverrides___closed__1, &l_Lean_Elab_ComputedFields_mkComputedFieldOverrides___closed__1_once, _init_l_Lean_Elab_ComputedFields_mkComputedFieldOverrides___closed__1);
v___x_4288_ = l_Lean_throwError___at___00Lean_Elab_ComputedFields_getComputedFieldValue_spec__1___redArg(v___x_4287_, v_a_4261_, v_a_4262_, v_a_4263_, v_a_4264_);
return v___x_4288_;
}
v___jp_4271_:
{
lean_object* v_name_4276_; lean_object* v_levelParams_4277_; lean_object* v_type_4278_; lean_object* v___x_4279_; lean_object* v___x_4280_; lean_object* v___f_4281_; uint8_t v___x_4282_; lean_object* v___x_4283_; 
v_name_4276_ = lean_ctor_get(v_toConstantVal_4268_, 0);
lean_inc(v_name_4276_);
v_levelParams_4277_ = lean_ctor_get(v_toConstantVal_4268_, 1);
v_type_4278_ = lean_ctor_get(v_toConstantVal_4268_, 2);
lean_inc_ref(v_type_4278_);
v___x_4279_ = lean_box(0);
lean_inc(v_levelParams_4277_);
v___x_4280_ = l_List_mapTR_loop___at___00Lean_Elab_ComputedFields_overrideCasesOn_spec__5(v_levelParams_4277_, v___x_4279_);
v___f_4281_ = lean_alloc_closure((void*)(l_Lean_Elab_ComputedFields_mkComputedFieldOverrides___lam__2___boxed), 12, 5);
lean_closure_set(v___f_4281_, 0, v_numParams_4269_);
lean_closure_set(v___f_4281_, 1, v_a_4267_);
lean_closure_set(v___f_4281_, 2, v___x_4280_);
lean_closure_set(v___f_4281_, 3, v_compFields_4260_);
lean_closure_set(v___f_4281_, 4, v_name_4276_);
v___x_4282_ = 0;
v___x_4283_ = l_Lean_Meta_forallTelescope___at___00Lean_Elab_ComputedFields_mkComputedFieldOverrides_spec__3___redArg(v_type_4278_, v___f_4281_, v___x_4282_, v___y_4272_, v___y_4273_, v___y_4274_, v___y_4275_);
return v___x_4283_;
}
}
else
{
lean_object* v_a_4289_; lean_object* v___x_4291_; uint8_t v_isShared_4292_; uint8_t v_isSharedCheck_4296_; 
lean_dec_ref(v_compFields_4260_);
v_a_4289_ = lean_ctor_get(v___x_4266_, 0);
v_isSharedCheck_4296_ = !lean_is_exclusive(v___x_4266_);
if (v_isSharedCheck_4296_ == 0)
{
v___x_4291_ = v___x_4266_;
v_isShared_4292_ = v_isSharedCheck_4296_;
goto v_resetjp_4290_;
}
else
{
lean_inc(v_a_4289_);
lean_dec(v___x_4266_);
v___x_4291_ = lean_box(0);
v_isShared_4292_ = v_isSharedCheck_4296_;
goto v_resetjp_4290_;
}
v_resetjp_4290_:
{
lean_object* v___x_4294_; 
if (v_isShared_4292_ == 0)
{
v___x_4294_ = v___x_4291_;
goto v_reusejp_4293_;
}
else
{
lean_object* v_reuseFailAlloc_4295_; 
v_reuseFailAlloc_4295_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4295_, 0, v_a_4289_);
v___x_4294_ = v_reuseFailAlloc_4295_;
goto v_reusejp_4293_;
}
v_reusejp_4293_:
{
return v___x_4294_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_ComputedFields_mkComputedFieldOverrides___boxed(lean_object* v_declName_4297_, lean_object* v_compFields_4298_, lean_object* v_a_4299_, lean_object* v_a_4300_, lean_object* v_a_4301_, lean_object* v_a_4302_, lean_object* v_a_4303_){
_start:
{
lean_object* v_res_4304_; 
v_res_4304_ = l_Lean_Elab_ComputedFields_mkComputedFieldOverrides(v_declName_4297_, v_compFields_4298_, v_a_4299_, v_a_4300_, v_a_4301_, v_a_4302_);
lean_dec(v_a_4302_);
lean_dec_ref(v_a_4301_);
lean_dec(v_a_4300_);
lean_dec_ref(v_a_4299_);
return v_res_4304_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00Lean_Elab_ComputedFields_mkComputedFieldOverrides_spec__2_spec__4(lean_object* v_00_u03b1_4305_, lean_object* v_name_4306_, uint8_t v_bi_4307_, lean_object* v_type_4308_, lean_object* v_k_4309_, uint8_t v_kind_4310_, lean_object* v___y_4311_, lean_object* v___y_4312_, lean_object* v___y_4313_, lean_object* v___y_4314_){
_start:
{
lean_object* v___x_4316_; 
v___x_4316_ = l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00Lean_Elab_ComputedFields_mkComputedFieldOverrides_spec__2_spec__4___redArg(v_name_4306_, v_bi_4307_, v_type_4308_, v_k_4309_, v_kind_4310_, v___y_4311_, v___y_4312_, v___y_4313_, v___y_4314_);
return v___x_4316_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00Lean_Elab_ComputedFields_mkComputedFieldOverrides_spec__2_spec__4___boxed(lean_object* v_00_u03b1_4317_, lean_object* v_name_4318_, lean_object* v_bi_4319_, lean_object* v_type_4320_, lean_object* v_k_4321_, lean_object* v_kind_4322_, lean_object* v___y_4323_, lean_object* v___y_4324_, lean_object* v___y_4325_, lean_object* v___y_4326_, lean_object* v___y_4327_){
_start:
{
uint8_t v_bi_boxed_4328_; uint8_t v_kind_boxed_4329_; lean_object* v_res_4330_; 
v_bi_boxed_4328_ = lean_unbox(v_bi_4319_);
v_kind_boxed_4329_ = lean_unbox(v_kind_4322_);
v_res_4330_ = l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00Lean_Elab_ComputedFields_mkComputedFieldOverrides_spec__2_spec__4(v_00_u03b1_4317_, v_name_4318_, v_bi_boxed_4328_, v_type_4320_, v_k_4321_, v_kind_boxed_4329_, v___y_4323_, v___y_4324_, v___y_4325_, v___y_4326_);
lean_dec(v___y_4326_);
lean_dec_ref(v___y_4325_);
lean_dec(v___y_4324_);
lean_dec_ref(v___y_4323_);
return v_res_4330_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDeclD___at___00Lean_Elab_ComputedFields_mkComputedFieldOverrides_spec__2(lean_object* v_00_u03b1_4331_, lean_object* v_name_4332_, lean_object* v_type_4333_, lean_object* v_k_4334_, lean_object* v___y_4335_, lean_object* v___y_4336_, lean_object* v___y_4337_, lean_object* v___y_4338_){
_start:
{
lean_object* v___x_4340_; 
v___x_4340_ = l_Lean_Meta_withLocalDeclD___at___00Lean_Elab_ComputedFields_mkComputedFieldOverrides_spec__2___redArg(v_name_4332_, v_type_4333_, v_k_4334_, v___y_4335_, v___y_4336_, v___y_4337_, v___y_4338_);
return v___x_4340_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDeclD___at___00Lean_Elab_ComputedFields_mkComputedFieldOverrides_spec__2___boxed(lean_object* v_00_u03b1_4341_, lean_object* v_name_4342_, lean_object* v_type_4343_, lean_object* v_k_4344_, lean_object* v___y_4345_, lean_object* v___y_4346_, lean_object* v___y_4347_, lean_object* v___y_4348_, lean_object* v___y_4349_){
_start:
{
lean_object* v_res_4350_; 
v_res_4350_ = l_Lean_Meta_withLocalDeclD___at___00Lean_Elab_ComputedFields_mkComputedFieldOverrides_spec__2(v_00_u03b1_4341_, v_name_4342_, v_type_4343_, v_k_4344_, v___y_4345_, v___y_4346_, v___y_4347_, v___y_4348_);
lean_dec(v___y_4348_);
lean_dec_ref(v___y_4347_);
lean_dec(v___y_4346_);
lean_dec_ref(v___y_4345_);
return v_res_4350_;
}
}
LEAN_EXPORT lean_object* l_Lean_TagAttribute_setTag___at___00Lean_Elab_ComputedFields_setComputedFields_spec__2___lam__0(lean_object* v_addEntryFn_4351_, lean_object* v_decl_4352_, lean_object* v_s_4353_){
_start:
{
lean_object* v_importedEntries_4354_; lean_object* v_state_4355_; lean_object* v___x_4357_; uint8_t v_isShared_4358_; uint8_t v_isSharedCheck_4363_; 
v_importedEntries_4354_ = lean_ctor_get(v_s_4353_, 0);
v_state_4355_ = lean_ctor_get(v_s_4353_, 1);
v_isSharedCheck_4363_ = !lean_is_exclusive(v_s_4353_);
if (v_isSharedCheck_4363_ == 0)
{
v___x_4357_ = v_s_4353_;
v_isShared_4358_ = v_isSharedCheck_4363_;
goto v_resetjp_4356_;
}
else
{
lean_inc(v_state_4355_);
lean_inc(v_importedEntries_4354_);
lean_dec(v_s_4353_);
v___x_4357_ = lean_box(0);
v_isShared_4358_ = v_isSharedCheck_4363_;
goto v_resetjp_4356_;
}
v_resetjp_4356_:
{
lean_object* v_state_4359_; lean_object* v___x_4361_; 
v_state_4359_ = lean_apply_2(v_addEntryFn_4351_, v_state_4355_, v_decl_4352_);
if (v_isShared_4358_ == 0)
{
lean_ctor_set(v___x_4357_, 1, v_state_4359_);
v___x_4361_ = v___x_4357_;
goto v_reusejp_4360_;
}
else
{
lean_object* v_reuseFailAlloc_4362_; 
v_reuseFailAlloc_4362_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4362_, 0, v_importedEntries_4354_);
lean_ctor_set(v_reuseFailAlloc_4362_, 1, v_state_4359_);
v___x_4361_ = v_reuseFailAlloc_4362_;
goto v_reusejp_4360_;
}
v_reusejp_4360_:
{
return v___x_4361_;
}
}
}
}
static lean_object* _init_l_Lean_throwAttrDeclInImportedModule___at___00Lean_TagAttribute_setTag___at___00Lean_Elab_ComputedFields_setComputedFields_spec__2_spec__3___redArg___closed__1(void){
_start:
{
lean_object* v___x_4365_; lean_object* v___x_4366_; 
v___x_4365_ = ((lean_object*)(l_Lean_throwAttrDeclInImportedModule___at___00Lean_TagAttribute_setTag___at___00Lean_Elab_ComputedFields_setComputedFields_spec__2_spec__3___redArg___closed__0));
v___x_4366_ = l_Lean_stringToMessageData(v___x_4365_);
return v___x_4366_;
}
}
static lean_object* _init_l_Lean_throwAttrDeclInImportedModule___at___00Lean_TagAttribute_setTag___at___00Lean_Elab_ComputedFields_setComputedFields_spec__2_spec__3___redArg___closed__3(void){
_start:
{
lean_object* v___x_4368_; lean_object* v___x_4369_; 
v___x_4368_ = ((lean_object*)(l_Lean_throwAttrDeclInImportedModule___at___00Lean_TagAttribute_setTag___at___00Lean_Elab_ComputedFields_setComputedFields_spec__2_spec__3___redArg___closed__2));
v___x_4369_ = l_Lean_stringToMessageData(v___x_4368_);
return v___x_4369_;
}
}
static lean_object* _init_l_Lean_throwAttrDeclInImportedModule___at___00Lean_TagAttribute_setTag___at___00Lean_Elab_ComputedFields_setComputedFields_spec__2_spec__3___redArg___closed__5(void){
_start:
{
lean_object* v___x_4371_; lean_object* v___x_4372_; 
v___x_4371_ = ((lean_object*)(l_Lean_throwAttrDeclInImportedModule___at___00Lean_TagAttribute_setTag___at___00Lean_Elab_ComputedFields_setComputedFields_spec__2_spec__3___redArg___closed__4));
v___x_4372_ = l_Lean_stringToMessageData(v___x_4371_);
return v___x_4372_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwAttrDeclInImportedModule___at___00Lean_TagAttribute_setTag___at___00Lean_Elab_ComputedFields_setComputedFields_spec__2_spec__3___redArg(lean_object* v_attrName_4373_, lean_object* v_declName_4374_, lean_object* v___y_4375_, lean_object* v___y_4376_, lean_object* v___y_4377_, lean_object* v___y_4378_){
_start:
{
lean_object* v___x_4380_; lean_object* v___x_4381_; lean_object* v___x_4382_; lean_object* v___x_4383_; lean_object* v___x_4384_; uint8_t v___x_4385_; lean_object* v___x_4386_; lean_object* v___x_4387_; lean_object* v___x_4388_; lean_object* v___x_4389_; lean_object* v___x_4390_; 
v___x_4380_ = lean_obj_once(&l_Lean_throwAttrDeclInImportedModule___at___00Lean_TagAttribute_setTag___at___00Lean_Elab_ComputedFields_setComputedFields_spec__2_spec__3___redArg___closed__1, &l_Lean_throwAttrDeclInImportedModule___at___00Lean_TagAttribute_setTag___at___00Lean_Elab_ComputedFields_setComputedFields_spec__2_spec__3___redArg___closed__1_once, _init_l_Lean_throwAttrDeclInImportedModule___at___00Lean_TagAttribute_setTag___at___00Lean_Elab_ComputedFields_setComputedFields_spec__2_spec__3___redArg___closed__1);
v___x_4381_ = l_Lean_MessageData_ofName(v_attrName_4373_);
v___x_4382_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_4382_, 0, v___x_4380_);
lean_ctor_set(v___x_4382_, 1, v___x_4381_);
v___x_4383_ = lean_obj_once(&l_Lean_throwAttrDeclInImportedModule___at___00Lean_TagAttribute_setTag___at___00Lean_Elab_ComputedFields_setComputedFields_spec__2_spec__3___redArg___closed__3, &l_Lean_throwAttrDeclInImportedModule___at___00Lean_TagAttribute_setTag___at___00Lean_Elab_ComputedFields_setComputedFields_spec__2_spec__3___redArg___closed__3_once, _init_l_Lean_throwAttrDeclInImportedModule___at___00Lean_TagAttribute_setTag___at___00Lean_Elab_ComputedFields_setComputedFields_spec__2_spec__3___redArg___closed__3);
v___x_4384_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_4384_, 0, v___x_4382_);
lean_ctor_set(v___x_4384_, 1, v___x_4383_);
v___x_4385_ = 0;
v___x_4386_ = l_Lean_MessageData_ofConstName(v_declName_4374_, v___x_4385_);
v___x_4387_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_4387_, 0, v___x_4384_);
lean_ctor_set(v___x_4387_, 1, v___x_4386_);
v___x_4388_ = lean_obj_once(&l_Lean_throwAttrDeclInImportedModule___at___00Lean_TagAttribute_setTag___at___00Lean_Elab_ComputedFields_setComputedFields_spec__2_spec__3___redArg___closed__5, &l_Lean_throwAttrDeclInImportedModule___at___00Lean_TagAttribute_setTag___at___00Lean_Elab_ComputedFields_setComputedFields_spec__2_spec__3___redArg___closed__5_once, _init_l_Lean_throwAttrDeclInImportedModule___at___00Lean_TagAttribute_setTag___at___00Lean_Elab_ComputedFields_setComputedFields_spec__2_spec__3___redArg___closed__5);
v___x_4389_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_4389_, 0, v___x_4387_);
lean_ctor_set(v___x_4389_, 1, v___x_4388_);
v___x_4390_ = l_Lean_throwError___at___00Lean_Elab_ComputedFields_getComputedFieldValue_spec__1___redArg(v___x_4389_, v___y_4375_, v___y_4376_, v___y_4377_, v___y_4378_);
return v___x_4390_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwAttrDeclInImportedModule___at___00Lean_TagAttribute_setTag___at___00Lean_Elab_ComputedFields_setComputedFields_spec__2_spec__3___redArg___boxed(lean_object* v_attrName_4391_, lean_object* v_declName_4392_, lean_object* v___y_4393_, lean_object* v___y_4394_, lean_object* v___y_4395_, lean_object* v___y_4396_, lean_object* v___y_4397_){
_start:
{
lean_object* v_res_4398_; 
v_res_4398_ = l_Lean_throwAttrDeclInImportedModule___at___00Lean_TagAttribute_setTag___at___00Lean_Elab_ComputedFields_setComputedFields_spec__2_spec__3___redArg(v_attrName_4391_, v_declName_4392_, v___y_4393_, v___y_4394_, v___y_4395_, v___y_4396_);
lean_dec(v___y_4396_);
lean_dec_ref(v___y_4395_);
lean_dec(v___y_4394_);
lean_dec_ref(v___y_4393_);
return v_res_4398_;
}
}
static lean_object* _init_l_Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00Lean_Elab_ComputedFields_setComputedFields_spec__2_spec__2___redArg___closed__1(void){
_start:
{
lean_object* v___x_4400_; lean_object* v___x_4401_; 
v___x_4400_ = ((lean_object*)(l_Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00Lean_Elab_ComputedFields_setComputedFields_spec__2_spec__2___redArg___closed__0));
v___x_4401_ = l_Lean_stringToMessageData(v___x_4400_);
return v___x_4401_;
}
}
static lean_object* _init_l_Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00Lean_Elab_ComputedFields_setComputedFields_spec__2_spec__2___redArg___closed__3(void){
_start:
{
lean_object* v___x_4403_; lean_object* v___x_4404_; 
v___x_4403_ = ((lean_object*)(l_Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00Lean_Elab_ComputedFields_setComputedFields_spec__2_spec__2___redArg___closed__2));
v___x_4404_ = l_Lean_stringToMessageData(v___x_4403_);
return v___x_4404_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00Lean_Elab_ComputedFields_setComputedFields_spec__2_spec__2___redArg(lean_object* v_attrName_4405_, lean_object* v_declName_4406_, lean_object* v_asyncPrefix_x3f_4407_, lean_object* v___y_4408_, lean_object* v___y_4409_, lean_object* v___y_4410_, lean_object* v___y_4411_){
_start:
{
lean_object* v___y_4414_; 
if (lean_obj_tag(v_asyncPrefix_x3f_4407_) == 0)
{
lean_object* v___x_4427_; 
v___x_4427_ = l_Lean_MessageData_nil;
v___y_4414_ = v___x_4427_;
goto v___jp_4413_;
}
else
{
lean_object* v_val_4428_; lean_object* v___x_4429_; lean_object* v___x_4430_; lean_object* v___x_4431_; lean_object* v___x_4432_; lean_object* v___x_4433_; 
v_val_4428_ = lean_ctor_get(v_asyncPrefix_x3f_4407_, 0);
lean_inc(v_val_4428_);
lean_dec_ref_known(v_asyncPrefix_x3f_4407_, 1);
v___x_4429_ = lean_obj_once(&l_Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00Lean_Elab_ComputedFields_setComputedFields_spec__2_spec__2___redArg___closed__3, &l_Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00Lean_Elab_ComputedFields_setComputedFields_spec__2_spec__2___redArg___closed__3_once, _init_l_Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00Lean_Elab_ComputedFields_setComputedFields_spec__2_spec__2___redArg___closed__3);
v___x_4430_ = l_Lean_MessageData_ofName(v_val_4428_);
v___x_4431_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_4431_, 0, v___x_4429_);
lean_ctor_set(v___x_4431_, 1, v___x_4430_);
v___x_4432_ = lean_obj_once(&l_Lean_getConstInfoCtor___at___00Lean_Elab_ComputedFields_isScalarField_spec__0___closed__1, &l_Lean_getConstInfoCtor___at___00Lean_Elab_ComputedFields_isScalarField_spec__0___closed__1_once, _init_l_Lean_getConstInfoCtor___at___00Lean_Elab_ComputedFields_isScalarField_spec__0___closed__1);
v___x_4433_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_4433_, 0, v___x_4431_);
lean_ctor_set(v___x_4433_, 1, v___x_4432_);
v___y_4414_ = v___x_4433_;
goto v___jp_4413_;
}
v___jp_4413_:
{
lean_object* v___x_4415_; lean_object* v___x_4416_; lean_object* v___x_4417_; lean_object* v___x_4418_; lean_object* v___x_4419_; uint8_t v___x_4420_; lean_object* v___x_4421_; lean_object* v___x_4422_; lean_object* v___x_4423_; lean_object* v___x_4424_; lean_object* v___x_4425_; lean_object* v___x_4426_; 
v___x_4415_ = lean_obj_once(&l_Lean_throwAttrDeclInImportedModule___at___00Lean_TagAttribute_setTag___at___00Lean_Elab_ComputedFields_setComputedFields_spec__2_spec__3___redArg___closed__1, &l_Lean_throwAttrDeclInImportedModule___at___00Lean_TagAttribute_setTag___at___00Lean_Elab_ComputedFields_setComputedFields_spec__2_spec__3___redArg___closed__1_once, _init_l_Lean_throwAttrDeclInImportedModule___at___00Lean_TagAttribute_setTag___at___00Lean_Elab_ComputedFields_setComputedFields_spec__2_spec__3___redArg___closed__1);
v___x_4416_ = l_Lean_MessageData_ofName(v_attrName_4405_);
v___x_4417_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_4417_, 0, v___x_4415_);
lean_ctor_set(v___x_4417_, 1, v___x_4416_);
v___x_4418_ = lean_obj_once(&l_Lean_throwAttrDeclInImportedModule___at___00Lean_TagAttribute_setTag___at___00Lean_Elab_ComputedFields_setComputedFields_spec__2_spec__3___redArg___closed__3, &l_Lean_throwAttrDeclInImportedModule___at___00Lean_TagAttribute_setTag___at___00Lean_Elab_ComputedFields_setComputedFields_spec__2_spec__3___redArg___closed__3_once, _init_l_Lean_throwAttrDeclInImportedModule___at___00Lean_TagAttribute_setTag___at___00Lean_Elab_ComputedFields_setComputedFields_spec__2_spec__3___redArg___closed__3);
v___x_4419_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_4419_, 0, v___x_4417_);
lean_ctor_set(v___x_4419_, 1, v___x_4418_);
v___x_4420_ = 0;
v___x_4421_ = l_Lean_MessageData_ofConstName(v_declName_4406_, v___x_4420_);
v___x_4422_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_4422_, 0, v___x_4419_);
lean_ctor_set(v___x_4422_, 1, v___x_4421_);
v___x_4423_ = lean_obj_once(&l_Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00Lean_Elab_ComputedFields_setComputedFields_spec__2_spec__2___redArg___closed__1, &l_Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00Lean_Elab_ComputedFields_setComputedFields_spec__2_spec__2___redArg___closed__1_once, _init_l_Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00Lean_Elab_ComputedFields_setComputedFields_spec__2_spec__2___redArg___closed__1);
v___x_4424_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_4424_, 0, v___x_4422_);
lean_ctor_set(v___x_4424_, 1, v___x_4423_);
v___x_4425_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_4425_, 0, v___x_4424_);
lean_ctor_set(v___x_4425_, 1, v___y_4414_);
v___x_4426_ = l_Lean_throwError___at___00Lean_Elab_ComputedFields_getComputedFieldValue_spec__1___redArg(v___x_4425_, v___y_4408_, v___y_4409_, v___y_4410_, v___y_4411_);
return v___x_4426_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00Lean_Elab_ComputedFields_setComputedFields_spec__2_spec__2___redArg___boxed(lean_object* v_attrName_4434_, lean_object* v_declName_4435_, lean_object* v_asyncPrefix_x3f_4436_, lean_object* v___y_4437_, lean_object* v___y_4438_, lean_object* v___y_4439_, lean_object* v___y_4440_, lean_object* v___y_4441_){
_start:
{
lean_object* v_res_4442_; 
v_res_4442_ = l_Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00Lean_Elab_ComputedFields_setComputedFields_spec__2_spec__2___redArg(v_attrName_4434_, v_declName_4435_, v_asyncPrefix_x3f_4436_, v___y_4437_, v___y_4438_, v___y_4439_, v___y_4440_);
lean_dec(v___y_4440_);
lean_dec_ref(v___y_4439_);
lean_dec(v___y_4438_);
lean_dec_ref(v___y_4437_);
return v_res_4442_;
}
}
LEAN_EXPORT lean_object* l_Lean_TagAttribute_setTag___at___00Lean_Elab_ComputedFields_setComputedFields_spec__2(lean_object* v_attr_4443_, lean_object* v_decl_4444_, lean_object* v___y_4445_, lean_object* v___y_4446_, lean_object* v___y_4447_, lean_object* v___y_4448_){
_start:
{
lean_object* v___y_4451_; lean_object* v___y_4452_; lean_object* v___y_4453_; lean_object* v___y_4454_; lean_object* v___y_4455_; lean_object* v___y_4456_; lean_object* v___y_4457_; lean_object* v___y_4458_; lean_object* v___y_4459_; lean_object* v___y_4460_; lean_object* v___y_4461_; lean_object* v___y_4483_; lean_object* v___y_4484_; lean_object* v___x_4505_; lean_object* v_env_4506_; lean_object* v___y_4508_; lean_object* v___y_4509_; lean_object* v___y_4510_; lean_object* v___y_4511_; lean_object* v___x_4521_; 
v___x_4505_ = lean_st_ref_get(v___y_4448_);
v_env_4506_ = lean_ctor_get(v___x_4505_, 0);
lean_inc_ref(v_env_4506_);
lean_dec(v___x_4505_);
v___x_4521_ = l_Lean_Environment_getModuleIdxFor_x3f(v_env_4506_, v_decl_4444_);
if (lean_obj_tag(v___x_4521_) == 0)
{
v___y_4508_ = v___y_4445_;
v___y_4509_ = v___y_4446_;
v___y_4510_ = v___y_4447_;
v___y_4511_ = v___y_4448_;
goto v___jp_4507_;
}
else
{
lean_object* v_attr_4522_; lean_object* v_toAttributeImplCore_4523_; lean_object* v_name_4524_; lean_object* v___x_4525_; 
lean_dec_ref_known(v___x_4521_, 1);
lean_dec_ref(v_env_4506_);
v_attr_4522_ = lean_ctor_get(v_attr_4443_, 0);
lean_inc_ref(v_attr_4522_);
lean_dec_ref(v_attr_4443_);
v_toAttributeImplCore_4523_ = lean_ctor_get(v_attr_4522_, 0);
lean_inc_ref(v_toAttributeImplCore_4523_);
lean_dec_ref(v_attr_4522_);
v_name_4524_ = lean_ctor_get(v_toAttributeImplCore_4523_, 1);
lean_inc(v_name_4524_);
lean_dec_ref(v_toAttributeImplCore_4523_);
v___x_4525_ = l_Lean_throwAttrDeclInImportedModule___at___00Lean_TagAttribute_setTag___at___00Lean_Elab_ComputedFields_setComputedFields_spec__2_spec__3___redArg(v_name_4524_, v_decl_4444_, v___y_4445_, v___y_4446_, v___y_4447_, v___y_4448_);
return v___x_4525_;
}
v___jp_4450_:
{
lean_object* v___x_4462_; lean_object* v___x_4463_; lean_object* v___x_4464_; lean_object* v___x_4465_; lean_object* v_mctx_4466_; lean_object* v_zetaDeltaFVarIds_4467_; lean_object* v_postponed_4468_; lean_object* v_diag_4469_; lean_object* v___x_4471_; uint8_t v_isShared_4472_; uint8_t v_isSharedCheck_4480_; 
v___x_4462_ = lean_obj_once(&l_Lean_setEnv___at___00Lean_setImplementedBy___at___00Lean_Elab_ComputedFields_overrideCasesOn_spec__6_spec__8___redArg___closed__1, &l_Lean_setEnv___at___00Lean_setImplementedBy___at___00Lean_Elab_ComputedFields_overrideCasesOn_spec__6_spec__8___redArg___closed__1_once, _init_l_Lean_setEnv___at___00Lean_setImplementedBy___at___00Lean_Elab_ComputedFields_overrideCasesOn_spec__6_spec__8___redArg___closed__1);
v___x_4463_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v___x_4463_, 0, v___y_4461_);
lean_ctor_set(v___x_4463_, 1, v___y_4452_);
lean_ctor_set(v___x_4463_, 2, v___y_4460_);
lean_ctor_set(v___x_4463_, 3, v___y_4458_);
lean_ctor_set(v___x_4463_, 4, v___y_4455_);
lean_ctor_set(v___x_4463_, 5, v___x_4462_);
lean_ctor_set(v___x_4463_, 6, v___y_4454_);
lean_ctor_set(v___x_4463_, 7, v___y_4453_);
lean_ctor_set(v___x_4463_, 8, v___y_4457_);
lean_ctor_set(v___x_4463_, 9, v___y_4451_);
v___x_4464_ = lean_st_ref_put(v___y_4459_, v___x_4463_);
v___x_4465_ = lean_st_ref_take(v___y_4456_);
v_mctx_4466_ = lean_ctor_get(v___x_4465_, 0);
v_zetaDeltaFVarIds_4467_ = lean_ctor_get(v___x_4465_, 2);
v_postponed_4468_ = lean_ctor_get(v___x_4465_, 3);
v_diag_4469_ = lean_ctor_get(v___x_4465_, 4);
v_isSharedCheck_4480_ = !lean_is_exclusive(v___x_4465_);
if (v_isSharedCheck_4480_ == 0)
{
lean_object* v_unused_4481_; 
v_unused_4481_ = lean_ctor_get(v___x_4465_, 1);
lean_dec(v_unused_4481_);
v___x_4471_ = v___x_4465_;
v_isShared_4472_ = v_isSharedCheck_4480_;
goto v_resetjp_4470_;
}
else
{
lean_inc(v_diag_4469_);
lean_inc(v_postponed_4468_);
lean_inc(v_zetaDeltaFVarIds_4467_);
lean_inc(v_mctx_4466_);
lean_dec(v___x_4465_);
v___x_4471_ = lean_box(0);
v_isShared_4472_ = v_isSharedCheck_4480_;
goto v_resetjp_4470_;
}
v_resetjp_4470_:
{
lean_object* v___x_4473_; lean_object* v___x_4474_; lean_object* v___x_4476_; 
v___x_4473_ = lean_box(0);
v___x_4474_ = lean_obj_once(&l_Lean_setEnv___at___00Lean_setImplementedBy___at___00Lean_Elab_ComputedFields_overrideCasesOn_spec__6_spec__8___redArg___closed__7, &l_Lean_setEnv___at___00Lean_setImplementedBy___at___00Lean_Elab_ComputedFields_overrideCasesOn_spec__6_spec__8___redArg___closed__7_once, _init_l_Lean_setEnv___at___00Lean_setImplementedBy___at___00Lean_Elab_ComputedFields_overrideCasesOn_spec__6_spec__8___redArg___closed__7);
if (v_isShared_4472_ == 0)
{
lean_ctor_set(v___x_4471_, 1, v___x_4474_);
v___x_4476_ = v___x_4471_;
goto v_reusejp_4475_;
}
else
{
lean_object* v_reuseFailAlloc_4479_; 
v_reuseFailAlloc_4479_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_4479_, 0, v_mctx_4466_);
lean_ctor_set(v_reuseFailAlloc_4479_, 1, v___x_4474_);
lean_ctor_set(v_reuseFailAlloc_4479_, 2, v_zetaDeltaFVarIds_4467_);
lean_ctor_set(v_reuseFailAlloc_4479_, 3, v_postponed_4468_);
lean_ctor_set(v_reuseFailAlloc_4479_, 4, v_diag_4469_);
v___x_4476_ = v_reuseFailAlloc_4479_;
goto v_reusejp_4475_;
}
v_reusejp_4475_:
{
lean_object* v___x_4477_; lean_object* v___x_4478_; 
v___x_4477_ = lean_st_ref_put(v___y_4456_, v___x_4476_);
v___x_4478_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4478_, 0, v___x_4473_);
return v___x_4478_;
}
}
}
v___jp_4482_:
{
lean_object* v___x_4485_; lean_object* v_ext_4486_; lean_object* v_toEnvExtension_4487_; lean_object* v_env_4488_; lean_object* v_nextMacroScope_4489_; lean_object* v_ngen_4490_; lean_object* v_auxDeclNGen_4491_; lean_object* v_traceState_4492_; lean_object* v_recordedDeps_4493_; lean_object* v_messages_4494_; lean_object* v_infoState_4495_; lean_object* v_snapshotTasks_4496_; lean_object* v_addEntryFn_4497_; lean_object* v_asyncMode_4498_; uint8_t v_logWrites_4499_; lean_object* v___f_4500_; uint8_t v___x_4501_; 
v___x_4485_ = lean_st_ref_take(v___y_4484_);
v_ext_4486_ = lean_ctor_get(v_attr_4443_, 1);
lean_inc_ref(v_ext_4486_);
lean_dec_ref(v_attr_4443_);
v_toEnvExtension_4487_ = lean_ctor_get(v_ext_4486_, 0);
lean_inc_ref(v_toEnvExtension_4487_);
v_env_4488_ = lean_ctor_get(v___x_4485_, 0);
lean_inc_ref(v_env_4488_);
v_nextMacroScope_4489_ = lean_ctor_get(v___x_4485_, 1);
lean_inc(v_nextMacroScope_4489_);
v_ngen_4490_ = lean_ctor_get(v___x_4485_, 2);
lean_inc_ref(v_ngen_4490_);
v_auxDeclNGen_4491_ = lean_ctor_get(v___x_4485_, 3);
lean_inc_ref(v_auxDeclNGen_4491_);
v_traceState_4492_ = lean_ctor_get(v___x_4485_, 4);
lean_inc_ref(v_traceState_4492_);
v_recordedDeps_4493_ = lean_ctor_get(v___x_4485_, 6);
lean_inc_ref(v_recordedDeps_4493_);
v_messages_4494_ = lean_ctor_get(v___x_4485_, 7);
lean_inc_ref(v_messages_4494_);
v_infoState_4495_ = lean_ctor_get(v___x_4485_, 8);
lean_inc_ref(v_infoState_4495_);
v_snapshotTasks_4496_ = lean_ctor_get(v___x_4485_, 9);
lean_inc_ref(v_snapshotTasks_4496_);
lean_dec(v___x_4485_);
v_addEntryFn_4497_ = lean_ctor_get(v_ext_4486_, 3);
lean_inc(v_addEntryFn_4497_);
lean_dec_ref(v_ext_4486_);
v_asyncMode_4498_ = lean_ctor_get(v_toEnvExtension_4487_, 2);
lean_inc(v_asyncMode_4498_);
v_logWrites_4499_ = lean_ctor_get_uint8(v_toEnvExtension_4487_, sizeof(void*)*6);
lean_inc(v_decl_4444_);
v___f_4500_ = lean_alloc_closure((void*)(l_Lean_TagAttribute_setTag___at___00Lean_Elab_ComputedFields_setComputedFields_spec__2___lam__0), 3, 2);
lean_closure_set(v___f_4500_, 0, v_addEntryFn_4497_);
lean_closure_set(v___f_4500_, 1, v_decl_4444_);
v___x_4501_ = 1;
if (v_logWrites_4499_ == 0)
{
lean_object* v___x_4502_; 
v___x_4502_ = l___private_Lean_Environment_0__Lean_EnvExtension_modifyStateCore(lean_box(0), v_toEnvExtension_4487_, v_env_4488_, v___f_4500_, v_asyncMode_4498_, v_decl_4444_, v___x_4501_);
lean_dec(v_asyncMode_4498_);
v___y_4451_ = v_snapshotTasks_4496_;
v___y_4452_ = v_nextMacroScope_4489_;
v___y_4453_ = v_messages_4494_;
v___y_4454_ = v_recordedDeps_4493_;
v___y_4455_ = v_traceState_4492_;
v___y_4456_ = v___y_4483_;
v___y_4457_ = v_infoState_4495_;
v___y_4458_ = v_auxDeclNGen_4491_;
v___y_4459_ = v___y_4484_;
v___y_4460_ = v_ngen_4490_;
v___y_4461_ = v___x_4502_;
goto v___jp_4450_;
}
else
{
lean_object* v___x_4503_; lean_object* v___x_4504_; 
lean_inc_ref(v_toEnvExtension_4487_);
v___x_4503_ = l___private_Lean_Environment_0__Lean_EnvExtension_panicUnloggedWrite(lean_box(0), v_toEnvExtension_4487_, v_env_4488_);
lean_dec_ref(v_env_4488_);
v___x_4504_ = l___private_Lean_Environment_0__Lean_EnvExtension_modifyStateCore(lean_box(0), v_toEnvExtension_4487_, v___x_4503_, v___f_4500_, v_asyncMode_4498_, v_decl_4444_, v___x_4501_);
lean_dec(v_asyncMode_4498_);
v___y_4451_ = v_snapshotTasks_4496_;
v___y_4452_ = v_nextMacroScope_4489_;
v___y_4453_ = v_messages_4494_;
v___y_4454_ = v_recordedDeps_4493_;
v___y_4455_ = v_traceState_4492_;
v___y_4456_ = v___y_4483_;
v___y_4457_ = v_infoState_4495_;
v___y_4458_ = v_auxDeclNGen_4491_;
v___y_4459_ = v___y_4484_;
v___y_4460_ = v_ngen_4490_;
v___y_4461_ = v___x_4504_;
goto v___jp_4450_;
}
}
v___jp_4507_:
{
lean_object* v_ext_4512_; lean_object* v_toEnvExtension_4513_; lean_object* v_attr_4514_; lean_object* v_asyncMode_4515_; uint8_t v___x_4516_; 
v_ext_4512_ = lean_ctor_get(v_attr_4443_, 1);
v_toEnvExtension_4513_ = lean_ctor_get(v_ext_4512_, 0);
v_attr_4514_ = lean_ctor_get(v_attr_4443_, 0);
v_asyncMode_4515_ = lean_ctor_get(v_toEnvExtension_4513_, 2);
lean_inc(v_decl_4444_);
lean_inc_ref(v_env_4506_);
v___x_4516_ = l_Lean_EnvExtension_asyncMayModify___redArg(v_env_4506_, v_decl_4444_, v_asyncMode_4515_);
if (v___x_4516_ == 0)
{
lean_object* v_toAttributeImplCore_4517_; lean_object* v_name_4518_; lean_object* v___x_4519_; lean_object* v___x_4520_; 
lean_inc_ref(v_attr_4514_);
lean_dec_ref(v_attr_4443_);
v_toAttributeImplCore_4517_ = lean_ctor_get(v_attr_4514_, 0);
lean_inc_ref(v_toAttributeImplCore_4517_);
lean_dec_ref(v_attr_4514_);
v_name_4518_ = lean_ctor_get(v_toAttributeImplCore_4517_, 1);
lean_inc(v_name_4518_);
lean_dec_ref(v_toAttributeImplCore_4517_);
v___x_4519_ = l_Lean_Environment_asyncPrefix_x3f(v_env_4506_);
v___x_4520_ = l_Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00Lean_Elab_ComputedFields_setComputedFields_spec__2_spec__2___redArg(v_name_4518_, v_decl_4444_, v___x_4519_, v___y_4508_, v___y_4509_, v___y_4510_, v___y_4511_);
return v___x_4520_;
}
else
{
lean_dec_ref(v_env_4506_);
v___y_4483_ = v___y_4509_;
v___y_4484_ = v___y_4511_;
goto v___jp_4482_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_TagAttribute_setTag___at___00Lean_Elab_ComputedFields_setComputedFields_spec__2___boxed(lean_object* v_attr_4526_, lean_object* v_decl_4527_, lean_object* v___y_4528_, lean_object* v___y_4529_, lean_object* v___y_4530_, lean_object* v___y_4531_, lean_object* v___y_4532_){
_start:
{
lean_object* v_res_4533_; 
v_res_4533_ = l_Lean_TagAttribute_setTag___at___00Lean_Elab_ComputedFields_setComputedFields_spec__2(v_attr_4526_, v_decl_4527_, v___y_4528_, v___y_4529_, v___y_4530_, v___y_4531_);
lean_dec(v___y_4531_);
lean_dec_ref(v___y_4530_);
lean_dec(v___y_4529_);
lean_dec_ref(v___y_4528_);
return v_res_4533_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_ComputedFields_setComputedFields_spec__8(lean_object* v_as_4534_, size_t v_sz_4535_, size_t v_i_4536_, lean_object* v_b_4537_, lean_object* v___y_4538_, lean_object* v___y_4539_, lean_object* v___y_4540_, lean_object* v___y_4541_){
_start:
{
uint8_t v___x_4543_; 
v___x_4543_ = lean_usize_dec_lt(v_i_4536_, v_sz_4535_);
if (v___x_4543_ == 0)
{
lean_object* v___x_4544_; 
v___x_4544_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4544_, 0, v_b_4537_);
return v___x_4544_;
}
else
{
lean_object* v___x_4545_; lean_object* v_a_4546_; lean_object* v___x_4547_; lean_object* v___x_4548_; 
v___x_4545_ = lean_box(0);
v_a_4546_ = lean_array_uget_borrowed(v_as_4534_, v_i_4536_);
v___x_4547_ = l_Lean_Compiler_nospecializeAttr;
lean_inc(v_a_4546_);
v___x_4548_ = l_Lean_TagAttribute_setTag___at___00Lean_Elab_ComputedFields_setComputedFields_spec__2(v___x_4547_, v_a_4546_, v___y_4538_, v___y_4539_, v___y_4540_, v___y_4541_);
if (lean_obj_tag(v___x_4548_) == 0)
{
size_t v___x_4549_; size_t v___x_4550_; 
lean_dec_ref_known(v___x_4548_, 1);
v___x_4549_ = ((size_t)1ULL);
v___x_4550_ = lean_usize_add(v_i_4536_, v___x_4549_);
v_i_4536_ = v___x_4550_;
v_b_4537_ = v___x_4545_;
goto _start;
}
else
{
return v___x_4548_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_ComputedFields_setComputedFields_spec__8___boxed(lean_object* v_as_4552_, lean_object* v_sz_4553_, lean_object* v_i_4554_, lean_object* v_b_4555_, lean_object* v___y_4556_, lean_object* v___y_4557_, lean_object* v___y_4558_, lean_object* v___y_4559_, lean_object* v___y_4560_){
_start:
{
size_t v_sz_boxed_4561_; size_t v_i_boxed_4562_; lean_object* v_res_4563_; 
v_sz_boxed_4561_ = lean_unbox_usize(v_sz_4553_);
lean_dec(v_sz_4553_);
v_i_boxed_4562_ = lean_unbox_usize(v_i_4554_);
lean_dec(v_i_4554_);
v_res_4563_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_ComputedFields_setComputedFields_spec__8(v_as_4552_, v_sz_boxed_4561_, v_i_boxed_4562_, v_b_4555_, v___y_4556_, v___y_4557_, v___y_4558_, v___y_4559_);
lean_dec(v___y_4559_);
lean_dec_ref(v___y_4558_);
lean_dec(v___y_4557_);
lean_dec_ref(v___y_4556_);
lean_dec_ref(v_as_4552_);
return v_res_4563_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_ComputedFields_setComputedFields_spec__6(size_t v_sz_4564_, size_t v_i_4565_, lean_object* v_bs_4566_){
_start:
{
uint8_t v___x_4567_; 
v___x_4567_ = lean_usize_dec_lt(v_i_4565_, v_sz_4564_);
if (v___x_4567_ == 0)
{
return v_bs_4566_;
}
else
{
lean_object* v_v_4568_; lean_object* v_fst_4569_; lean_object* v___x_4570_; lean_object* v_bs_x27_4571_; lean_object* v___x_4572_; lean_object* v___x_4573_; lean_object* v___x_4574_; size_t v___x_4575_; size_t v___x_4576_; lean_object* v___x_4577_; 
v_v_4568_ = lean_array_uget_borrowed(v_bs_4566_, v_i_4565_);
v_fst_4569_ = lean_ctor_get(v_v_4568_, 0);
lean_inc(v_fst_4569_);
v___x_4570_ = lean_unsigned_to_nat(0u);
v_bs_x27_4571_ = lean_array_uset(v_bs_4566_, v_i_4565_, v___x_4570_);
v___x_4572_ = l_Lean_mkCasesOnName(v_fst_4569_);
v___x_4573_ = ((lean_object*)(l_Lean_Elab_ComputedFields_overrideCasesOn___closed__1));
v___x_4574_ = l_Lean_Name_append(v___x_4572_, v___x_4573_);
v___x_4575_ = ((size_t)1ULL);
v___x_4576_ = lean_usize_add(v_i_4565_, v___x_4575_);
v___x_4577_ = lean_array_uset(v_bs_x27_4571_, v_i_4565_, v___x_4574_);
v_i_4565_ = v___x_4576_;
v_bs_4566_ = v___x_4577_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_ComputedFields_setComputedFields_spec__6___boxed(lean_object* v_sz_4579_, lean_object* v_i_4580_, lean_object* v_bs_4581_){
_start:
{
size_t v_sz_boxed_4582_; size_t v_i_boxed_4583_; lean_object* v_res_4584_; 
v_sz_boxed_4582_ = lean_unbox_usize(v_sz_4579_);
lean_dec(v_sz_4579_);
v_i_boxed_4583_ = lean_unbox_usize(v_i_4580_);
lean_dec(v_i_4580_);
v_res_4584_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_ComputedFields_setComputedFields_spec__6(v_sz_boxed_4582_, v_i_boxed_4583_, v_bs_4581_);
return v_res_4584_;
}
}
LEAN_EXPORT uint8_t l_Lean_Option_get___at___00Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00Lean_Elab_ComputedFields_setComputedFields_spec__3_spec__5_spec__6_spec__12(lean_object* v_opts_4585_, lean_object* v_opt_4586_){
_start:
{
lean_object* v_name_4587_; lean_object* v_defValue_4588_; lean_object* v_map_4589_; lean_object* v___x_4590_; 
v_name_4587_ = lean_ctor_get(v_opt_4586_, 0);
v_defValue_4588_ = lean_ctor_get(v_opt_4586_, 1);
v_map_4589_ = lean_ctor_get(v_opts_4585_, 0);
v___x_4590_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(v_map_4589_, v_name_4587_);
if (lean_obj_tag(v___x_4590_) == 0)
{
uint8_t v___x_4591_; 
v___x_4591_ = lean_unbox(v_defValue_4588_);
return v___x_4591_;
}
else
{
lean_object* v_val_4592_; 
v_val_4592_ = lean_ctor_get(v___x_4590_, 0);
lean_inc(v_val_4592_);
lean_dec_ref_known(v___x_4590_, 1);
if (lean_obj_tag(v_val_4592_) == 1)
{
uint8_t v_v_4593_; 
v_v_4593_ = lean_ctor_get_uint8(v_val_4592_, 0);
lean_dec_ref_known(v_val_4592_, 0);
return v_v_4593_;
}
else
{
uint8_t v___x_4594_; 
lean_dec(v_val_4592_);
v___x_4594_ = lean_unbox(v_defValue_4588_);
return v___x_4594_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00Lean_Elab_ComputedFields_setComputedFields_spec__3_spec__5_spec__6_spec__12___boxed(lean_object* v_opts_4595_, lean_object* v_opt_4596_){
_start:
{
uint8_t v_res_4597_; lean_object* v_r_4598_; 
v_res_4597_ = l_Lean_Option_get___at___00Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00Lean_Elab_ComputedFields_setComputedFields_spec__3_spec__5_spec__6_spec__12(v_opts_4595_, v_opt_4596_);
lean_dec_ref(v_opt_4596_);
lean_dec_ref(v_opts_4595_);
v_r_4598_ = lean_box(v_res_4597_);
return v_r_4598_;
}
}
LEAN_EXPORT uint8_t l_Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00Lean_Elab_ComputedFields_setComputedFields_spec__3_spec__5_spec__6___lam__0(uint8_t v_suppressElabErrors_4606_, lean_object* v_x_4607_){
_start:
{
if (lean_obj_tag(v_x_4607_) == 1)
{
lean_object* v_pre_4608_; 
v_pre_4608_ = lean_ctor_get(v_x_4607_, 0);
switch(lean_obj_tag(v_pre_4608_))
{
case 1:
{
lean_object* v_pre_4609_; 
v_pre_4609_ = lean_ctor_get(v_pre_4608_, 0);
switch(lean_obj_tag(v_pre_4609_))
{
case 0:
{
lean_object* v_str_4610_; lean_object* v_str_4611_; lean_object* v___x_4612_; uint8_t v___x_4613_; 
v_str_4610_ = lean_ctor_get(v_x_4607_, 1);
v_str_4611_ = lean_ctor_get(v_pre_4608_, 1);
v___x_4612_ = ((lean_object*)(l___private_Lean_Elab_ComputedFields_0__Lean_Elab_ComputedFields_initFn___closed__5_00___x40_Lean_Elab_ComputedFields_4242877025____hygCtx___hyg_2_));
v___x_4613_ = lean_string_dec_eq(v_str_4611_, v___x_4612_);
if (v___x_4613_ == 0)
{
lean_object* v___x_4614_; uint8_t v___x_4615_; 
v___x_4614_ = ((lean_object*)(l_Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00Lean_Elab_ComputedFields_setComputedFields_spec__3_spec__5_spec__6___lam__0___closed__0));
v___x_4615_ = lean_string_dec_eq(v_str_4611_, v___x_4614_);
if (v___x_4615_ == 0)
{
return v___x_4615_;
}
else
{
lean_object* v___x_4616_; uint8_t v___x_4617_; 
v___x_4616_ = ((lean_object*)(l_Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00Lean_Elab_ComputedFields_setComputedFields_spec__3_spec__5_spec__6___lam__0___closed__1));
v___x_4617_ = lean_string_dec_eq(v_str_4610_, v___x_4616_);
if (v___x_4617_ == 0)
{
return v___x_4617_;
}
else
{
return v_suppressElabErrors_4606_;
}
}
}
else
{
lean_object* v___x_4618_; uint8_t v___x_4619_; 
v___x_4618_ = ((lean_object*)(l_Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00Lean_Elab_ComputedFields_setComputedFields_spec__3_spec__5_spec__6___lam__0___closed__2));
v___x_4619_ = lean_string_dec_eq(v_str_4610_, v___x_4618_);
if (v___x_4619_ == 0)
{
return v___x_4619_;
}
else
{
return v_suppressElabErrors_4606_;
}
}
}
case 1:
{
lean_object* v_pre_4620_; 
v_pre_4620_ = lean_ctor_get(v_pre_4609_, 0);
if (lean_obj_tag(v_pre_4620_) == 0)
{
lean_object* v_str_4621_; lean_object* v_str_4622_; lean_object* v_str_4623_; lean_object* v___x_4624_; uint8_t v___x_4625_; 
v_str_4621_ = lean_ctor_get(v_x_4607_, 1);
v_str_4622_ = lean_ctor_get(v_pre_4608_, 1);
v_str_4623_ = lean_ctor_get(v_pre_4609_, 1);
v___x_4624_ = ((lean_object*)(l_Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00Lean_Elab_ComputedFields_setComputedFields_spec__3_spec__5_spec__6___lam__0___closed__3));
v___x_4625_ = lean_string_dec_eq(v_str_4623_, v___x_4624_);
if (v___x_4625_ == 0)
{
return v___x_4625_;
}
else
{
lean_object* v___x_4626_; uint8_t v___x_4627_; 
v___x_4626_ = ((lean_object*)(l_Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00Lean_Elab_ComputedFields_setComputedFields_spec__3_spec__5_spec__6___lam__0___closed__4));
v___x_4627_ = lean_string_dec_eq(v_str_4622_, v___x_4626_);
if (v___x_4627_ == 0)
{
return v___x_4627_;
}
else
{
lean_object* v___x_4628_; uint8_t v___x_4629_; 
v___x_4628_ = ((lean_object*)(l_Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00Lean_Elab_ComputedFields_setComputedFields_spec__3_spec__5_spec__6___lam__0___closed__5));
v___x_4629_ = lean_string_dec_eq(v_str_4621_, v___x_4628_);
if (v___x_4629_ == 0)
{
return v___x_4629_;
}
else
{
return v_suppressElabErrors_4606_;
}
}
}
}
else
{
uint8_t v___x_4630_; 
v___x_4630_ = 0;
return v___x_4630_;
}
}
default: 
{
uint8_t v___x_4631_; 
v___x_4631_ = 0;
return v___x_4631_;
}
}
}
case 0:
{
lean_object* v_str_4632_; lean_object* v___x_4633_; uint8_t v___x_4634_; 
v_str_4632_ = lean_ctor_get(v_x_4607_, 1);
v___x_4633_ = ((lean_object*)(l_Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00Lean_Elab_ComputedFields_setComputedFields_spec__3_spec__5_spec__6___lam__0___closed__6));
v___x_4634_ = lean_string_dec_eq(v_str_4632_, v___x_4633_);
if (v___x_4634_ == 0)
{
return v___x_4634_;
}
else
{
return v_suppressElabErrors_4606_;
}
}
default: 
{
uint8_t v___x_4635_; 
v___x_4635_ = 0;
return v___x_4635_;
}
}
}
else
{
uint8_t v___x_4636_; 
v___x_4636_ = 0;
return v___x_4636_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00Lean_Elab_ComputedFields_setComputedFields_spec__3_spec__5_spec__6___lam__0___boxed(lean_object* v_suppressElabErrors_4637_, lean_object* v_x_4638_){
_start:
{
uint8_t v_suppressElabErrors_boxed_4639_; uint8_t v_res_4640_; lean_object* v_r_4641_; 
v_suppressElabErrors_boxed_4639_ = lean_unbox(v_suppressElabErrors_4637_);
v_res_4640_ = l_Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00Lean_Elab_ComputedFields_setComputedFields_spec__3_spec__5_spec__6___lam__0(v_suppressElabErrors_boxed_4639_, v_x_4638_);
lean_dec(v_x_4638_);
v_r_4641_ = lean_box(v_res_4640_);
return v_r_4641_;
}
}
LEAN_EXPORT lean_object* l_Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00Lean_Elab_ComputedFields_setComputedFields_spec__3_spec__5_spec__6(lean_object* v_ref_4643_, lean_object* v_msgData_4644_, uint8_t v_severity_4645_, uint8_t v_isSilent_4646_, lean_object* v___y_4647_, lean_object* v___y_4648_, lean_object* v___y_4649_, lean_object* v___y_4650_){
_start:
{
uint8_t v___y_4653_; lean_object* v___y_4654_; lean_object* v___y_4655_; lean_object* v___y_4656_; lean_object* v___y_4657_; lean_object* v___y_4658_; uint8_t v___y_4659_; lean_object* v_toCold_4660_; lean_object* v___y_4661_; lean_object* v___y_4690_; lean_object* v___y_4691_; uint8_t v___y_4692_; lean_object* v___y_4693_; uint8_t v___y_4694_; lean_object* v___y_4695_; uint8_t v___y_4696_; lean_object* v___y_4697_; lean_object* v___y_4717_; uint8_t v___y_4718_; lean_object* v___y_4719_; uint8_t v___y_4720_; lean_object* v___y_4721_; uint8_t v___y_4722_; lean_object* v___y_4723_; uint8_t v___y_4727_; uint8_t v___y_4728_; uint8_t v___x_4738_; uint8_t v___y_4740_; uint8_t v___x_4746_; 
v___x_4738_ = 2;
v___x_4746_ = l_Lean_instBEqMessageSeverity_beq(v_severity_4645_, v___x_4738_);
if (v___x_4746_ == 0)
{
v___y_4740_ = v___x_4746_;
goto v___jp_4739_;
}
else
{
uint8_t v___x_4747_; 
lean_inc_ref(v_msgData_4644_);
v___x_4747_ = l_Lean_MessageData_hasSyntheticSorry(v_msgData_4644_);
if (v___x_4747_ == 0)
{
v___y_4740_ = v___x_4747_;
goto v___jp_4739_;
}
else
{
lean_object* v___x_4748_; lean_object* v___x_4749_; 
lean_dec_ref(v_msgData_4644_);
v___x_4748_ = lean_box(0);
v___x_4749_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4749_, 0, v___x_4748_);
return v___x_4749_;
}
}
v___jp_4652_:
{
lean_object* v_currNamespace_4662_; lean_object* v_openDecls_4663_; lean_object* v___x_4664_; lean_object* v___x_4665_; lean_object* v___x_4666_; lean_object* v___x_4667_; lean_object* v_env_4668_; lean_object* v_nextMacroScope_4669_; lean_object* v_ngen_4670_; lean_object* v_auxDeclNGen_4671_; lean_object* v_traceState_4672_; lean_object* v_cache_4673_; lean_object* v_recordedDeps_4674_; lean_object* v_messages_4675_; lean_object* v_infoState_4676_; lean_object* v_snapshotTasks_4677_; lean_object* v___x_4679_; uint8_t v_isShared_4680_; uint8_t v_isSharedCheck_4688_; 
v_currNamespace_4662_ = lean_ctor_get(v_toCold_4660_, 4);
v_openDecls_4663_ = lean_ctor_get(v_toCold_4660_, 5);
lean_inc(v_openDecls_4663_);
lean_inc(v_currNamespace_4662_);
v___x_4664_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4664_, 0, v_currNamespace_4662_);
lean_ctor_set(v___x_4664_, 1, v_openDecls_4663_);
v___x_4665_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_4665_, 0, v___x_4664_);
lean_ctor_set(v___x_4665_, 1, v___y_4657_);
lean_inc_ref(v___y_4655_);
lean_inc_ref(v___y_4656_);
v___x_4666_ = lean_alloc_ctor(0, 5, 3);
lean_ctor_set(v___x_4666_, 0, v___y_4656_);
lean_ctor_set(v___x_4666_, 1, v___y_4654_);
lean_ctor_set(v___x_4666_, 2, v___y_4658_);
lean_ctor_set(v___x_4666_, 3, v___y_4655_);
lean_ctor_set(v___x_4666_, 4, v___x_4665_);
lean_ctor_set_uint8(v___x_4666_, sizeof(void*)*5, v___y_4659_);
lean_ctor_set_uint8(v___x_4666_, sizeof(void*)*5 + 1, v___y_4653_);
lean_ctor_set_uint8(v___x_4666_, sizeof(void*)*5 + 2, v_isSilent_4646_);
v___x_4667_ = lean_st_ref_take(v___y_4661_);
v_env_4668_ = lean_ctor_get(v___x_4667_, 0);
v_nextMacroScope_4669_ = lean_ctor_get(v___x_4667_, 1);
v_ngen_4670_ = lean_ctor_get(v___x_4667_, 2);
v_auxDeclNGen_4671_ = lean_ctor_get(v___x_4667_, 3);
v_traceState_4672_ = lean_ctor_get(v___x_4667_, 4);
v_cache_4673_ = lean_ctor_get(v___x_4667_, 5);
v_recordedDeps_4674_ = lean_ctor_get(v___x_4667_, 6);
v_messages_4675_ = lean_ctor_get(v___x_4667_, 7);
v_infoState_4676_ = lean_ctor_get(v___x_4667_, 8);
v_snapshotTasks_4677_ = lean_ctor_get(v___x_4667_, 9);
v_isSharedCheck_4688_ = !lean_is_exclusive(v___x_4667_);
if (v_isSharedCheck_4688_ == 0)
{
v___x_4679_ = v___x_4667_;
v_isShared_4680_ = v_isSharedCheck_4688_;
goto v_resetjp_4678_;
}
else
{
lean_inc(v_snapshotTasks_4677_);
lean_inc(v_infoState_4676_);
lean_inc(v_messages_4675_);
lean_inc(v_recordedDeps_4674_);
lean_inc(v_cache_4673_);
lean_inc(v_traceState_4672_);
lean_inc(v_auxDeclNGen_4671_);
lean_inc(v_ngen_4670_);
lean_inc(v_nextMacroScope_4669_);
lean_inc(v_env_4668_);
lean_dec(v___x_4667_);
v___x_4679_ = lean_box(0);
v_isShared_4680_ = v_isSharedCheck_4688_;
goto v_resetjp_4678_;
}
v_resetjp_4678_:
{
lean_object* v___x_4681_; lean_object* v___x_4682_; lean_object* v___x_4684_; 
v___x_4681_ = lean_box(0);
v___x_4682_ = l_Lean_MessageLog_add(v___x_4666_, v_messages_4675_);
if (v_isShared_4680_ == 0)
{
lean_ctor_set(v___x_4679_, 7, v___x_4682_);
v___x_4684_ = v___x_4679_;
goto v_reusejp_4683_;
}
else
{
lean_object* v_reuseFailAlloc_4687_; 
v_reuseFailAlloc_4687_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_4687_, 0, v_env_4668_);
lean_ctor_set(v_reuseFailAlloc_4687_, 1, v_nextMacroScope_4669_);
lean_ctor_set(v_reuseFailAlloc_4687_, 2, v_ngen_4670_);
lean_ctor_set(v_reuseFailAlloc_4687_, 3, v_auxDeclNGen_4671_);
lean_ctor_set(v_reuseFailAlloc_4687_, 4, v_traceState_4672_);
lean_ctor_set(v_reuseFailAlloc_4687_, 5, v_cache_4673_);
lean_ctor_set(v_reuseFailAlloc_4687_, 6, v_recordedDeps_4674_);
lean_ctor_set(v_reuseFailAlloc_4687_, 7, v___x_4682_);
lean_ctor_set(v_reuseFailAlloc_4687_, 8, v_infoState_4676_);
lean_ctor_set(v_reuseFailAlloc_4687_, 9, v_snapshotTasks_4677_);
v___x_4684_ = v_reuseFailAlloc_4687_;
goto v_reusejp_4683_;
}
v_reusejp_4683_:
{
lean_object* v___x_4685_; lean_object* v___x_4686_; 
v___x_4685_ = lean_st_ref_put(v___y_4661_, v___x_4684_);
v___x_4686_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4686_, 0, v___x_4681_);
return v___x_4686_;
}
}
}
v___jp_4689_:
{
lean_object* v_fileName_4698_; lean_object* v_fileMap_4699_; lean_object* v___x_4700_; lean_object* v___x_4701_; lean_object* v_a_4702_; lean_object* v___x_4704_; uint8_t v_isShared_4705_; uint8_t v_isSharedCheck_4715_; 
v_fileName_4698_ = lean_ctor_get(v___y_4693_, 0);
v_fileMap_4699_ = lean_ctor_get(v___y_4693_, 1);
v___x_4700_ = l___private_Lean_Log_0__Lean_MessageData_appendDescriptionWidgetIfNamed(v_msgData_4644_);
v___x_4701_ = l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_Elab_ComputedFields_getComputedFieldValue_spec__1_spec__2(v___x_4700_, v___y_4647_, v___y_4648_, v___y_4649_, v___y_4650_);
v_a_4702_ = lean_ctor_get(v___x_4701_, 0);
v_isSharedCheck_4715_ = !lean_is_exclusive(v___x_4701_);
if (v_isSharedCheck_4715_ == 0)
{
v___x_4704_ = v___x_4701_;
v_isShared_4705_ = v_isSharedCheck_4715_;
goto v_resetjp_4703_;
}
else
{
lean_inc(v_a_4702_);
lean_dec(v___x_4701_);
v___x_4704_ = lean_box(0);
v_isShared_4705_ = v_isSharedCheck_4715_;
goto v_resetjp_4703_;
}
v_resetjp_4703_:
{
lean_object* v___x_4706_; lean_object* v___x_4707_; lean_object* v___x_4708_; lean_object* v___x_4709_; 
lean_inc_ref_n(v_fileMap_4699_, 2);
v___x_4706_ = l_Lean_FileMap_toPosition(v_fileMap_4699_, v___y_4695_);
lean_dec(v___y_4695_);
v___x_4707_ = l_Lean_FileMap_toPosition(v_fileMap_4699_, v___y_4697_);
lean_dec(v___y_4697_);
v___x_4708_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4708_, 0, v___x_4707_);
v___x_4709_ = ((lean_object*)(l_Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00Lean_Elab_ComputedFields_setComputedFields_spec__3_spec__5_spec__6___closed__0));
if (v___y_4694_ == 0)
{
lean_del_object(v___x_4704_);
lean_dec_ref(v___y_4691_);
v___y_4653_ = v___y_4692_;
v___y_4654_ = v___x_4706_;
v___y_4655_ = v___x_4709_;
v___y_4656_ = v_fileName_4698_;
v___y_4657_ = v_a_4702_;
v___y_4658_ = v___x_4708_;
v___y_4659_ = v___y_4696_;
v_toCold_4660_ = v___y_4690_;
v___y_4661_ = v___y_4650_;
goto v___jp_4652_;
}
else
{
uint8_t v___x_4710_; 
lean_inc(v_a_4702_);
v___x_4710_ = l_Lean_MessageData_hasTag(v___y_4691_, v_a_4702_);
if (v___x_4710_ == 0)
{
lean_object* v___x_4711_; lean_object* v___x_4713_; 
lean_dec_ref_known(v___x_4708_, 1);
lean_dec_ref(v___x_4706_);
lean_dec(v_a_4702_);
v___x_4711_ = lean_box(0);
if (v_isShared_4705_ == 0)
{
lean_ctor_set(v___x_4704_, 0, v___x_4711_);
v___x_4713_ = v___x_4704_;
goto v_reusejp_4712_;
}
else
{
lean_object* v_reuseFailAlloc_4714_; 
v_reuseFailAlloc_4714_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4714_, 0, v___x_4711_);
v___x_4713_ = v_reuseFailAlloc_4714_;
goto v_reusejp_4712_;
}
v_reusejp_4712_:
{
return v___x_4713_;
}
}
else
{
lean_del_object(v___x_4704_);
v___y_4653_ = v___y_4692_;
v___y_4654_ = v___x_4706_;
v___y_4655_ = v___x_4709_;
v___y_4656_ = v_fileName_4698_;
v___y_4657_ = v_a_4702_;
v___y_4658_ = v___x_4708_;
v___y_4659_ = v___y_4696_;
v_toCold_4660_ = v___y_4690_;
v___y_4661_ = v___y_4650_;
goto v___jp_4652_;
}
}
}
}
v___jp_4716_:
{
lean_object* v___x_4724_; 
v___x_4724_ = l_Lean_Syntax_getTailPos_x3f(v___y_4721_, v___y_4722_);
lean_dec(v___y_4721_);
if (lean_obj_tag(v___x_4724_) == 0)
{
lean_inc(v___y_4723_);
v___y_4690_ = v___y_4717_;
v___y_4691_ = v___y_4719_;
v___y_4692_ = v___y_4720_;
v___y_4693_ = v___y_4717_;
v___y_4694_ = v___y_4718_;
v___y_4695_ = v___y_4723_;
v___y_4696_ = v___y_4722_;
v___y_4697_ = v___y_4723_;
goto v___jp_4689_;
}
else
{
lean_object* v_val_4725_; 
v_val_4725_ = lean_ctor_get(v___x_4724_, 0);
lean_inc(v_val_4725_);
lean_dec_ref_known(v___x_4724_, 1);
v___y_4690_ = v___y_4717_;
v___y_4691_ = v___y_4719_;
v___y_4692_ = v___y_4720_;
v___y_4693_ = v___y_4717_;
v___y_4694_ = v___y_4718_;
v___y_4695_ = v___y_4723_;
v___y_4696_ = v___y_4722_;
v___y_4697_ = v_val_4725_;
goto v___jp_4689_;
}
}
v___jp_4726_:
{
lean_object* v_toCold_4729_; lean_object* v_ref_4730_; uint8_t v_suppressElabErrors_4731_; lean_object* v___x_4732_; lean_object* v___f_4733_; lean_object* v_ref_4734_; lean_object* v___x_4735_; 
v_toCold_4729_ = lean_ctor_get(v___y_4649_, 0);
v_ref_4730_ = lean_ctor_get(v___y_4649_, 2);
v_suppressElabErrors_4731_ = lean_ctor_get_uint8(v___y_4649_, sizeof(void*)*3 + 2);
v___x_4732_ = lean_box(v_suppressElabErrors_4731_);
v___f_4733_ = lean_alloc_closure((void*)(l_Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00Lean_Elab_ComputedFields_setComputedFields_spec__3_spec__5_spec__6___lam__0___boxed), 2, 1);
lean_closure_set(v___f_4733_, 0, v___x_4732_);
v_ref_4734_ = l_Lean_replaceRef(v_ref_4643_, v_ref_4730_);
v___x_4735_ = l_Lean_Syntax_getPos_x3f(v_ref_4734_, v___y_4727_);
if (lean_obj_tag(v___x_4735_) == 0)
{
lean_object* v___x_4736_; 
v___x_4736_ = lean_unsigned_to_nat(0u);
v___y_4717_ = v_toCold_4729_;
v___y_4718_ = v_suppressElabErrors_4731_;
v___y_4719_ = v___f_4733_;
v___y_4720_ = v___y_4728_;
v___y_4721_ = v_ref_4734_;
v___y_4722_ = v___y_4727_;
v___y_4723_ = v___x_4736_;
goto v___jp_4716_;
}
else
{
lean_object* v_val_4737_; 
v_val_4737_ = lean_ctor_get(v___x_4735_, 0);
lean_inc(v_val_4737_);
lean_dec_ref_known(v___x_4735_, 1);
v___y_4717_ = v_toCold_4729_;
v___y_4718_ = v_suppressElabErrors_4731_;
v___y_4719_ = v___f_4733_;
v___y_4720_ = v___y_4728_;
v___y_4721_ = v_ref_4734_;
v___y_4722_ = v___y_4727_;
v___y_4723_ = v_val_4737_;
goto v___jp_4716_;
}
}
v___jp_4739_:
{
uint8_t v___x_4741_; uint8_t v___x_4742_; 
v___x_4741_ = 1;
v___x_4742_ = l_Lean_instBEqMessageSeverity_beq(v_severity_4645_, v___x_4741_);
if (v___x_4742_ == 0)
{
v___y_4727_ = v___y_4740_;
v___y_4728_ = v_severity_4645_;
goto v___jp_4726_;
}
else
{
lean_object* v___x_4743_; lean_object* v___x_4744_; uint8_t v___x_4745_; 
v___x_4743_ = l_Lean_Core_instMonadOptionsCoreM_checkedOptions(v___y_4649_);
v___x_4744_ = l_Lean_warningAsError;
v___x_4745_ = l_Lean_Option_get___at___00Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00Lean_Elab_ComputedFields_setComputedFields_spec__3_spec__5_spec__6_spec__12(v___x_4743_, v___x_4744_);
lean_dec_ref(v___x_4743_);
if (v___x_4745_ == 0)
{
v___y_4727_ = v___y_4740_;
v___y_4728_ = v_severity_4645_;
goto v___jp_4726_;
}
else
{
v___y_4727_ = v___y_4740_;
v___y_4728_ = v___x_4738_;
goto v___jp_4726_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00Lean_Elab_ComputedFields_setComputedFields_spec__3_spec__5_spec__6___boxed(lean_object* v_ref_4750_, lean_object* v_msgData_4751_, lean_object* v_severity_4752_, lean_object* v_isSilent_4753_, lean_object* v___y_4754_, lean_object* v___y_4755_, lean_object* v___y_4756_, lean_object* v___y_4757_, lean_object* v___y_4758_){
_start:
{
uint8_t v_severity_boxed_4759_; uint8_t v_isSilent_boxed_4760_; lean_object* v_res_4761_; 
v_severity_boxed_4759_ = lean_unbox(v_severity_4752_);
v_isSilent_boxed_4760_ = lean_unbox(v_isSilent_4753_);
v_res_4761_ = l_Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00Lean_Elab_ComputedFields_setComputedFields_spec__3_spec__5_spec__6(v_ref_4750_, v_msgData_4751_, v_severity_boxed_4759_, v_isSilent_boxed_4760_, v___y_4754_, v___y_4755_, v___y_4756_, v___y_4757_);
lean_dec(v___y_4757_);
lean_dec_ref(v___y_4756_);
lean_dec(v___y_4755_);
lean_dec_ref(v___y_4754_);
lean_dec(v_ref_4750_);
return v_res_4761_;
}
}
LEAN_EXPORT lean_object* l_Lean_log___at___00Lean_logError___at___00Lean_Elab_ComputedFields_setComputedFields_spec__3_spec__5(lean_object* v_msgData_4762_, uint8_t v_severity_4763_, uint8_t v_isSilent_4764_, lean_object* v___y_4765_, lean_object* v___y_4766_, lean_object* v___y_4767_, lean_object* v___y_4768_){
_start:
{
lean_object* v_ref_4770_; lean_object* v___x_4771_; 
v_ref_4770_ = lean_ctor_get(v___y_4767_, 2);
v___x_4771_ = l_Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00Lean_Elab_ComputedFields_setComputedFields_spec__3_spec__5_spec__6(v_ref_4770_, v_msgData_4762_, v_severity_4763_, v_isSilent_4764_, v___y_4765_, v___y_4766_, v___y_4767_, v___y_4768_);
return v___x_4771_;
}
}
LEAN_EXPORT lean_object* l_Lean_log___at___00Lean_logError___at___00Lean_Elab_ComputedFields_setComputedFields_spec__3_spec__5___boxed(lean_object* v_msgData_4772_, lean_object* v_severity_4773_, lean_object* v_isSilent_4774_, lean_object* v___y_4775_, lean_object* v___y_4776_, lean_object* v___y_4777_, lean_object* v___y_4778_, lean_object* v___y_4779_){
_start:
{
uint8_t v_severity_boxed_4780_; uint8_t v_isSilent_boxed_4781_; lean_object* v_res_4782_; 
v_severity_boxed_4780_ = lean_unbox(v_severity_4773_);
v_isSilent_boxed_4781_ = lean_unbox(v_isSilent_4774_);
v_res_4782_ = l_Lean_log___at___00Lean_logError___at___00Lean_Elab_ComputedFields_setComputedFields_spec__3_spec__5(v_msgData_4772_, v_severity_boxed_4780_, v_isSilent_boxed_4781_, v___y_4775_, v___y_4776_, v___y_4777_, v___y_4778_);
lean_dec(v___y_4778_);
lean_dec_ref(v___y_4777_);
lean_dec(v___y_4776_);
lean_dec_ref(v___y_4775_);
return v_res_4782_;
}
}
LEAN_EXPORT lean_object* l_Lean_logError___at___00Lean_Elab_ComputedFields_setComputedFields_spec__3(lean_object* v_msgData_4783_, lean_object* v___y_4784_, lean_object* v___y_4785_, lean_object* v___y_4786_, lean_object* v___y_4787_){
_start:
{
uint8_t v___x_4789_; uint8_t v___x_4790_; lean_object* v___x_4791_; 
v___x_4789_ = 2;
v___x_4790_ = 0;
v___x_4791_ = l_Lean_log___at___00Lean_logError___at___00Lean_Elab_ComputedFields_setComputedFields_spec__3_spec__5(v_msgData_4783_, v___x_4789_, v___x_4790_, v___y_4784_, v___y_4785_, v___y_4786_, v___y_4787_);
return v___x_4791_;
}
}
LEAN_EXPORT lean_object* l_Lean_logError___at___00Lean_Elab_ComputedFields_setComputedFields_spec__3___boxed(lean_object* v_msgData_4792_, lean_object* v___y_4793_, lean_object* v___y_4794_, lean_object* v___y_4795_, lean_object* v___y_4796_, lean_object* v___y_4797_){
_start:
{
lean_object* v_res_4798_; 
v_res_4798_ = l_Lean_logError___at___00Lean_Elab_ComputedFields_setComputedFields_spec__3(v_msgData_4792_, v___y_4793_, v___y_4794_, v___y_4795_, v___y_4796_);
lean_dec(v___y_4796_);
lean_dec_ref(v___y_4795_);
lean_dec(v___y_4794_);
lean_dec_ref(v___y_4793_);
return v_res_4798_;
}
}
static lean_object* _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_ComputedFields_setComputedFields_spec__4___closed__1(void){
_start:
{
lean_object* v___x_4800_; lean_object* v___x_4801_; 
v___x_4800_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_ComputedFields_setComputedFields_spec__4___closed__0));
v___x_4801_ = l_Lean_stringToMessageData(v___x_4800_);
return v___x_4801_;
}
}
static lean_object* _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_ComputedFields_setComputedFields_spec__4___closed__3(void){
_start:
{
lean_object* v___x_4803_; lean_object* v___x_4804_; 
v___x_4803_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_ComputedFields_setComputedFields_spec__4___closed__2));
v___x_4804_ = l_Lean_stringToMessageData(v___x_4803_);
return v___x_4804_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_ComputedFields_setComputedFields_spec__4(lean_object* v_as_4805_, size_t v_sz_4806_, size_t v_i_4807_, lean_object* v_b_4808_, lean_object* v___y_4809_, lean_object* v___y_4810_, lean_object* v___y_4811_, lean_object* v___y_4812_){
_start:
{
lean_object* v_a_4815_; uint8_t v___x_4819_; 
v___x_4819_ = lean_usize_dec_lt(v_i_4807_, v_sz_4806_);
if (v___x_4819_ == 0)
{
lean_object* v___x_4820_; 
v___x_4820_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4820_, 0, v_b_4808_);
return v___x_4820_;
}
else
{
lean_object* v___x_4821_; lean_object* v_a_4822_; lean_object* v___x_4823_; lean_object* v_env_4824_; lean_object* v___x_4825_; uint8_t v___x_4826_; 
v___x_4821_ = lean_box(0);
v_a_4822_ = lean_array_uget_borrowed(v_as_4805_, v_i_4807_);
v___x_4823_ = lean_st_ref_get(v___y_4812_);
v_env_4824_ = lean_ctor_get(v___x_4823_, 0);
lean_inc_ref(v_env_4824_);
lean_dec(v___x_4823_);
v___x_4825_ = l_Lean_Elab_ComputedFields_computedFieldAttr;
lean_inc(v_a_4822_);
v___x_4826_ = l_Lean_TagAttribute_hasTag(v___x_4825_, v_env_4824_, v_a_4822_);
lean_dec_ref(v_env_4824_);
if (v___x_4826_ == 0)
{
lean_object* v___x_4827_; lean_object* v___x_4828_; lean_object* v___x_4829_; lean_object* v___x_4830_; lean_object* v___x_4831_; lean_object* v___x_4832_; 
v___x_4827_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_ComputedFields_setComputedFields_spec__4___closed__1, &l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_ComputedFields_setComputedFields_spec__4___closed__1_once, _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_ComputedFields_setComputedFields_spec__4___closed__1);
lean_inc(v_a_4822_);
v___x_4828_ = l_Lean_MessageData_ofName(v_a_4822_);
v___x_4829_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_4829_, 0, v___x_4827_);
lean_ctor_set(v___x_4829_, 1, v___x_4828_);
v___x_4830_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_ComputedFields_setComputedFields_spec__4___closed__3, &l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_ComputedFields_setComputedFields_spec__4___closed__3_once, _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_ComputedFields_setComputedFields_spec__4___closed__3);
v___x_4831_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_4831_, 0, v___x_4829_);
lean_ctor_set(v___x_4831_, 1, v___x_4830_);
v___x_4832_ = l_Lean_logError___at___00Lean_Elab_ComputedFields_setComputedFields_spec__3(v___x_4831_, v___y_4809_, v___y_4810_, v___y_4811_, v___y_4812_);
if (lean_obj_tag(v___x_4832_) == 0)
{
lean_dec_ref_known(v___x_4832_, 1);
v_a_4815_ = v___x_4821_;
goto v___jp_4814_;
}
else
{
return v___x_4832_;
}
}
else
{
v_a_4815_ = v___x_4821_;
goto v___jp_4814_;
}
}
v___jp_4814_:
{
size_t v___x_4816_; size_t v___x_4817_; 
v___x_4816_ = ((size_t)1ULL);
v___x_4817_ = lean_usize_add(v_i_4807_, v___x_4816_);
v_i_4807_ = v___x_4817_;
v_b_4808_ = v_a_4815_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_ComputedFields_setComputedFields_spec__4___boxed(lean_object* v_as_4833_, lean_object* v_sz_4834_, lean_object* v_i_4835_, lean_object* v_b_4836_, lean_object* v___y_4837_, lean_object* v___y_4838_, lean_object* v___y_4839_, lean_object* v___y_4840_, lean_object* v___y_4841_){
_start:
{
size_t v_sz_boxed_4842_; size_t v_i_boxed_4843_; lean_object* v_res_4844_; 
v_sz_boxed_4842_ = lean_unbox_usize(v_sz_4834_);
lean_dec(v_sz_4834_);
v_i_boxed_4843_ = lean_unbox_usize(v_i_4835_);
lean_dec(v_i_4835_);
v_res_4844_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_ComputedFields_setComputedFields_spec__4(v_as_4833_, v_sz_boxed_4842_, v_i_boxed_4843_, v_b_4836_, v___y_4837_, v___y_4838_, v___y_4839_, v___y_4840_);
lean_dec(v___y_4840_);
lean_dec_ref(v___y_4839_);
lean_dec(v___y_4838_);
lean_dec_ref(v___y_4837_);
lean_dec_ref(v_as_4833_);
return v_res_4844_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_ComputedFields_setComputedFields_spec__5(lean_object* v_as_4845_, size_t v_sz_4846_, size_t v_i_4847_, lean_object* v_b_4848_, lean_object* v___y_4849_, lean_object* v___y_4850_, lean_object* v___y_4851_, lean_object* v___y_4852_){
_start:
{
uint8_t v___x_4854_; 
v___x_4854_ = lean_usize_dec_lt(v_i_4847_, v_sz_4846_);
if (v___x_4854_ == 0)
{
lean_object* v___x_4855_; 
v___x_4855_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4855_, 0, v_b_4848_);
return v___x_4855_;
}
else
{
lean_object* v_a_4856_; lean_object* v_fst_4857_; lean_object* v_snd_4858_; lean_object* v___x_4859_; size_t v_sz_4860_; size_t v___x_4861_; lean_object* v___x_4862_; 
v_a_4856_ = lean_array_uget_borrowed(v_as_4845_, v_i_4847_);
v_fst_4857_ = lean_ctor_get(v_a_4856_, 0);
v_snd_4858_ = lean_ctor_get(v_a_4856_, 1);
v___x_4859_ = lean_box(0);
v_sz_4860_ = lean_array_size(v_snd_4858_);
v___x_4861_ = ((size_t)0ULL);
v___x_4862_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_ComputedFields_setComputedFields_spec__4(v_snd_4858_, v_sz_4860_, v___x_4861_, v___x_4859_, v___y_4849_, v___y_4850_, v___y_4851_, v___y_4852_);
if (lean_obj_tag(v___x_4862_) == 0)
{
lean_object* v___x_4863_; 
lean_dec_ref_known(v___x_4862_, 1);
lean_inc(v_snd_4858_);
lean_inc(v_fst_4857_);
v___x_4863_ = l_Lean_Elab_ComputedFields_mkComputedFieldOverrides(v_fst_4857_, v_snd_4858_, v___y_4849_, v___y_4850_, v___y_4851_, v___y_4852_);
if (lean_obj_tag(v___x_4863_) == 0)
{
size_t v___x_4864_; size_t v___x_4865_; 
lean_dec_ref_known(v___x_4863_, 1);
v___x_4864_ = ((size_t)1ULL);
v___x_4865_ = lean_usize_add(v_i_4847_, v___x_4864_);
v_i_4847_ = v___x_4865_;
v_b_4848_ = v___x_4859_;
goto _start;
}
else
{
return v___x_4863_;
}
}
else
{
return v___x_4862_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_ComputedFields_setComputedFields_spec__5___boxed(lean_object* v_as_4867_, lean_object* v_sz_4868_, lean_object* v_i_4869_, lean_object* v_b_4870_, lean_object* v___y_4871_, lean_object* v___y_4872_, lean_object* v___y_4873_, lean_object* v___y_4874_, lean_object* v___y_4875_){
_start:
{
size_t v_sz_boxed_4876_; size_t v_i_boxed_4877_; lean_object* v_res_4878_; 
v_sz_boxed_4876_ = lean_unbox_usize(v_sz_4868_);
lean_dec(v_sz_4868_);
v_i_boxed_4877_ = lean_unbox_usize(v_i_4869_);
lean_dec(v_i_4869_);
v_res_4878_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_ComputedFields_setComputedFields_spec__5(v_as_4867_, v_sz_boxed_4876_, v_i_boxed_4877_, v_b_4870_, v___y_4871_, v___y_4872_, v___y_4873_, v___y_4874_);
lean_dec(v___y_4874_);
lean_dec_ref(v___y_4873_);
lean_dec(v___y_4872_);
lean_dec_ref(v___y_4871_);
lean_dec_ref(v_as_4867_);
return v_res_4878_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_ComputedFields_setComputedFields_spec__1___redArg(lean_object* v_as_4879_, size_t v_sz_4880_, size_t v_i_4881_, lean_object* v_b_4882_, lean_object* v___y_4883_){
_start:
{
lean_object* v_a_4886_; uint8_t v___x_4890_; 
v___x_4890_ = lean_usize_dec_lt(v_i_4881_, v_sz_4880_);
if (v___x_4890_ == 0)
{
lean_object* v___x_4891_; 
v___x_4891_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4891_, 0, v_b_4882_);
return v___x_4891_;
}
else
{
lean_object* v_a_4892_; lean_object* v___x_4893_; lean_object* v_env_4894_; uint8_t v___x_4895_; 
v_a_4892_ = lean_array_uget_borrowed(v_as_4879_, v_i_4881_);
v___x_4893_ = lean_st_ref_get(v___y_4883_);
v_env_4894_ = lean_ctor_get(v___x_4893_, 0);
lean_inc_ref(v_env_4894_);
lean_dec(v___x_4893_);
lean_inc(v_a_4892_);
v___x_4895_ = l_Lean_isExtern(v_env_4894_, v_a_4892_);
lean_dec_ref(v_env_4894_);
if (v___x_4895_ == 0)
{
lean_object* v___x_4896_; lean_object* v___x_4897_; lean_object* v___x_4898_; 
v___x_4896_ = ((lean_object*)(l_Lean_Elab_ComputedFields_overrideCasesOn___closed__1));
lean_inc(v_a_4892_);
v___x_4897_ = l_Lean_Name_append(v_a_4892_, v___x_4896_);
v___x_4898_ = lean_array_push(v_b_4882_, v___x_4897_);
v_a_4886_ = v___x_4898_;
goto v___jp_4885_;
}
else
{
v_a_4886_ = v_b_4882_;
goto v___jp_4885_;
}
}
v___jp_4885_:
{
size_t v___x_4887_; size_t v___x_4888_; 
v___x_4887_ = ((size_t)1ULL);
v___x_4888_ = lean_usize_add(v_i_4881_, v___x_4887_);
v_i_4881_ = v___x_4888_;
v_b_4882_ = v_a_4886_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_ComputedFields_setComputedFields_spec__1___redArg___boxed(lean_object* v_as_4899_, lean_object* v_sz_4900_, lean_object* v_i_4901_, lean_object* v_b_4902_, lean_object* v___y_4903_, lean_object* v___y_4904_){
_start:
{
size_t v_sz_boxed_4905_; size_t v_i_boxed_4906_; lean_object* v_res_4907_; 
v_sz_boxed_4905_ = lean_unbox_usize(v_sz_4900_);
lean_dec(v_sz_4900_);
v_i_boxed_4906_ = lean_unbox_usize(v_i_4901_);
lean_dec(v_i_4901_);
v_res_4907_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_ComputedFields_setComputedFields_spec__1___redArg(v_as_4899_, v_sz_boxed_4905_, v_i_boxed_4906_, v_b_4902_, v___y_4903_);
lean_dec(v___y_4903_);
lean_dec_ref(v_as_4899_);
return v_res_4907_;
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00Lean_Elab_ComputedFields_setComputedFields_spec__0___redArg(lean_object* v_as_x27_4908_, lean_object* v_b_4909_){
_start:
{
if (lean_obj_tag(v_as_x27_4908_) == 0)
{
lean_object* v___x_4911_; 
v___x_4911_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4911_, 0, v_b_4909_);
return v___x_4911_;
}
else
{
lean_object* v_head_4912_; lean_object* v_tail_4913_; lean_object* v___x_4914_; lean_object* v___x_4915_; lean_object* v___x_4916_; 
v_head_4912_ = lean_ctor_get(v_as_x27_4908_, 0);
v_tail_4913_ = lean_ctor_get(v_as_x27_4908_, 1);
v___x_4914_ = ((lean_object*)(l_Lean_Elab_ComputedFields_overrideCasesOn___closed__1));
lean_inc(v_head_4912_);
v___x_4915_ = l_Lean_Name_append(v_head_4912_, v___x_4914_);
v___x_4916_ = lean_array_push(v_b_4909_, v___x_4915_);
v_as_x27_4908_ = v_tail_4913_;
v_b_4909_ = v___x_4916_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00Lean_Elab_ComputedFields_setComputedFields_spec__0___redArg___boxed(lean_object* v_as_x27_4918_, lean_object* v_b_4919_, lean_object* v___y_4920_){
_start:
{
lean_object* v_res_4921_; 
v_res_4921_ = l_List_forIn_x27_loop___at___00Lean_Elab_ComputedFields_setComputedFields_spec__0___redArg(v_as_x27_4918_, v_b_4919_);
lean_dec(v_as_x27_4918_);
return v_res_4921_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_ComputedFields_setComputedFields_spec__7(lean_object* v_as_4922_, size_t v_sz_4923_, size_t v_i_4924_, lean_object* v_b_4925_, lean_object* v___y_4926_, lean_object* v___y_4927_, lean_object* v___y_4928_, lean_object* v___y_4929_){
_start:
{
uint8_t v___x_4931_; 
v___x_4931_ = lean_usize_dec_lt(v_i_4924_, v_sz_4923_);
if (v___x_4931_ == 0)
{
lean_object* v___x_4932_; 
v___x_4932_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4932_, 0, v_b_4925_);
return v___x_4932_;
}
else
{
lean_object* v_a_4933_; lean_object* v_fst_4934_; lean_object* v_snd_4935_; lean_object* v___x_4936_; 
v_a_4933_ = lean_array_uget_borrowed(v_as_4922_, v_i_4924_);
v_fst_4934_ = lean_ctor_get(v_a_4933_, 0);
v_snd_4935_ = lean_ctor_get(v_a_4933_, 1);
lean_inc(v_fst_4934_);
v___x_4936_ = l_Lean_getConstInfoInduct___at___00Lean_Elab_ComputedFields_getComputedFieldValue_spec__3(v_fst_4934_, v___y_4926_, v___y_4927_, v___y_4928_, v___y_4929_);
if (lean_obj_tag(v___x_4936_) == 0)
{
lean_object* v_a_4937_; lean_object* v_ctors_4938_; lean_object* v___x_4939_; 
v_a_4937_ = lean_ctor_get(v___x_4936_, 0);
lean_inc(v_a_4937_);
lean_dec_ref_known(v___x_4936_, 1);
v_ctors_4938_ = lean_ctor_get(v_a_4937_, 4);
lean_inc(v_ctors_4938_);
lean_dec(v_a_4937_);
v___x_4939_ = l_List_forIn_x27_loop___at___00Lean_Elab_ComputedFields_setComputedFields_spec__0___redArg(v_ctors_4938_, v_b_4925_);
lean_dec(v_ctors_4938_);
if (lean_obj_tag(v___x_4939_) == 0)
{
lean_object* v_a_4940_; size_t v_sz_4941_; size_t v___x_4942_; lean_object* v___x_4943_; 
v_a_4940_ = lean_ctor_get(v___x_4939_, 0);
lean_inc(v_a_4940_);
lean_dec_ref_known(v___x_4939_, 1);
v_sz_4941_ = lean_array_size(v_snd_4935_);
v___x_4942_ = ((size_t)0ULL);
v___x_4943_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_ComputedFields_setComputedFields_spec__1___redArg(v_snd_4935_, v_sz_4941_, v___x_4942_, v_a_4940_, v___y_4929_);
if (lean_obj_tag(v___x_4943_) == 0)
{
lean_object* v_a_4944_; size_t v___x_4945_; size_t v___x_4946_; 
v_a_4944_ = lean_ctor_get(v___x_4943_, 0);
lean_inc(v_a_4944_);
lean_dec_ref_known(v___x_4943_, 1);
v___x_4945_ = ((size_t)1ULL);
v___x_4946_ = lean_usize_add(v_i_4924_, v___x_4945_);
v_i_4924_ = v___x_4946_;
v_b_4925_ = v_a_4944_;
goto _start;
}
else
{
return v___x_4943_;
}
}
else
{
return v___x_4939_;
}
}
else
{
lean_object* v_a_4948_; lean_object* v___x_4950_; uint8_t v_isShared_4951_; uint8_t v_isSharedCheck_4955_; 
lean_dec_ref(v_b_4925_);
v_a_4948_ = lean_ctor_get(v___x_4936_, 0);
v_isSharedCheck_4955_ = !lean_is_exclusive(v___x_4936_);
if (v_isSharedCheck_4955_ == 0)
{
v___x_4950_ = v___x_4936_;
v_isShared_4951_ = v_isSharedCheck_4955_;
goto v_resetjp_4949_;
}
else
{
lean_inc(v_a_4948_);
lean_dec(v___x_4936_);
v___x_4950_ = lean_box(0);
v_isShared_4951_ = v_isSharedCheck_4955_;
goto v_resetjp_4949_;
}
v_resetjp_4949_:
{
lean_object* v___x_4953_; 
if (v_isShared_4951_ == 0)
{
v___x_4953_ = v___x_4950_;
goto v_reusejp_4952_;
}
else
{
lean_object* v_reuseFailAlloc_4954_; 
v_reuseFailAlloc_4954_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4954_, 0, v_a_4948_);
v___x_4953_ = v_reuseFailAlloc_4954_;
goto v_reusejp_4952_;
}
v_reusejp_4952_:
{
return v___x_4953_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_ComputedFields_setComputedFields_spec__7___boxed(lean_object* v_as_4956_, lean_object* v_sz_4957_, lean_object* v_i_4958_, lean_object* v_b_4959_, lean_object* v___y_4960_, lean_object* v___y_4961_, lean_object* v___y_4962_, lean_object* v___y_4963_, lean_object* v___y_4964_){
_start:
{
size_t v_sz_boxed_4965_; size_t v_i_boxed_4966_; lean_object* v_res_4967_; 
v_sz_boxed_4965_ = lean_unbox_usize(v_sz_4957_);
lean_dec(v_sz_4957_);
v_i_boxed_4966_ = lean_unbox_usize(v_i_4958_);
lean_dec(v_i_4958_);
v_res_4967_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_ComputedFields_setComputedFields_spec__7(v_as_4956_, v_sz_boxed_4965_, v_i_boxed_4966_, v_b_4959_, v___y_4960_, v___y_4961_, v___y_4962_, v___y_4963_);
lean_dec(v___y_4963_);
lean_dec_ref(v___y_4962_);
lean_dec(v___y_4961_);
lean_dec_ref(v___y_4960_);
lean_dec_ref(v_as_4956_);
return v_res_4967_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_ComputedFields_setComputedFields(lean_object* v_computedFields_4970_, lean_object* v_a_4971_, lean_object* v_a_4972_, lean_object* v_a_4973_, lean_object* v_a_4974_){
_start:
{
lean_object* v___x_4976_; size_t v_sz_4977_; size_t v___x_4978_; lean_object* v___x_4979_; 
v___x_4976_ = lean_box(0);
v_sz_4977_ = lean_array_size(v_computedFields_4970_);
v___x_4978_ = ((size_t)0ULL);
v___x_4979_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_ComputedFields_setComputedFields_spec__5(v_computedFields_4970_, v_sz_4977_, v___x_4978_, v___x_4976_, v_a_4971_, v_a_4972_, v_a_4973_, v_a_4974_);
if (lean_obj_tag(v___x_4979_) == 0)
{
lean_object* v___x_4980_; lean_object* v___x_4981_; lean_object* v___x_4982_; 
lean_dec_ref_known(v___x_4979_, 1);
lean_inc_ref(v_computedFields_4970_);
v___x_4980_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_ComputedFields_setComputedFields_spec__6(v_sz_4977_, v___x_4978_, v_computedFields_4970_);
v___x_4981_ = ((lean_object*)(l_Lean_Elab_ComputedFields_setComputedFields___closed__0));
v___x_4982_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_ComputedFields_setComputedFields_spec__7(v_computedFields_4970_, v_sz_4977_, v___x_4978_, v___x_4981_, v_a_4971_, v_a_4972_, v_a_4973_, v_a_4974_);
lean_dec_ref(v_computedFields_4970_);
if (lean_obj_tag(v___x_4982_) == 0)
{
lean_object* v_a_4983_; lean_object* v___x_4984_; size_t v_sz_4985_; lean_object* v___x_4986_; 
v_a_4983_ = lean_ctor_get(v___x_4982_, 0);
lean_inc(v_a_4983_);
lean_dec_ref_known(v___x_4982_, 1);
lean_inc_ref(v___x_4980_);
v___x_4984_ = l_Array_append___redArg(v___x_4980_, v_a_4983_);
v_sz_4985_ = lean_array_size(v___x_4984_);
v___x_4986_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_ComputedFields_setComputedFields_spec__8(v___x_4984_, v_sz_4985_, v___x_4978_, v___x_4976_, v_a_4971_, v_a_4972_, v_a_4973_, v_a_4974_);
lean_dec_ref(v___x_4984_);
if (lean_obj_tag(v___x_4986_) == 0)
{
uint8_t v___x_4987_; lean_object* v___x_4988_; 
lean_dec_ref_known(v___x_4986_, 1);
v___x_4987_ = 1;
v___x_4988_ = l_Lean_compileDecls(v___x_4980_, v___x_4987_, v_a_4973_, v_a_4974_);
if (lean_obj_tag(v___x_4988_) == 0)
{
lean_object* v___x_4989_; 
lean_dec_ref_known(v___x_4988_, 1);
v___x_4989_ = l_Lean_compileDecls(v_a_4983_, v___x_4987_, v_a_4973_, v_a_4974_);
return v___x_4989_;
}
else
{
lean_dec(v_a_4983_);
return v___x_4988_;
}
}
else
{
lean_dec(v_a_4983_);
lean_dec_ref(v___x_4980_);
return v___x_4986_;
}
}
else
{
lean_object* v_a_4990_; lean_object* v___x_4992_; uint8_t v_isShared_4993_; uint8_t v_isSharedCheck_4997_; 
lean_dec_ref(v___x_4980_);
v_a_4990_ = lean_ctor_get(v___x_4982_, 0);
v_isSharedCheck_4997_ = !lean_is_exclusive(v___x_4982_);
if (v_isSharedCheck_4997_ == 0)
{
v___x_4992_ = v___x_4982_;
v_isShared_4993_ = v_isSharedCheck_4997_;
goto v_resetjp_4991_;
}
else
{
lean_inc(v_a_4990_);
lean_dec(v___x_4982_);
v___x_4992_ = lean_box(0);
v_isShared_4993_ = v_isSharedCheck_4997_;
goto v_resetjp_4991_;
}
v_resetjp_4991_:
{
lean_object* v___x_4995_; 
if (v_isShared_4993_ == 0)
{
v___x_4995_ = v___x_4992_;
goto v_reusejp_4994_;
}
else
{
lean_object* v_reuseFailAlloc_4996_; 
v_reuseFailAlloc_4996_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4996_, 0, v_a_4990_);
v___x_4995_ = v_reuseFailAlloc_4996_;
goto v_reusejp_4994_;
}
v_reusejp_4994_:
{
return v___x_4995_;
}
}
}
}
else
{
lean_dec_ref(v_computedFields_4970_);
return v___x_4979_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_ComputedFields_setComputedFields___boxed(lean_object* v_computedFields_4998_, lean_object* v_a_4999_, lean_object* v_a_5000_, lean_object* v_a_5001_, lean_object* v_a_5002_, lean_object* v_a_5003_){
_start:
{
lean_object* v_res_5004_; 
v_res_5004_ = l_Lean_Elab_ComputedFields_setComputedFields(v_computedFields_4998_, v_a_4999_, v_a_5000_, v_a_5001_, v_a_5002_);
lean_dec(v_a_5002_);
lean_dec_ref(v_a_5001_);
lean_dec(v_a_5000_);
lean_dec_ref(v_a_4999_);
return v_res_5004_;
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00Lean_Elab_ComputedFields_setComputedFields_spec__0(lean_object* v_as_5005_, lean_object* v_as_x27_5006_, lean_object* v_b_5007_, lean_object* v_a_5008_, lean_object* v___y_5009_, lean_object* v___y_5010_, lean_object* v___y_5011_, lean_object* v___y_5012_){
_start:
{
lean_object* v___x_5014_; 
v___x_5014_ = l_List_forIn_x27_loop___at___00Lean_Elab_ComputedFields_setComputedFields_spec__0___redArg(v_as_x27_5006_, v_b_5007_);
return v___x_5014_;
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00Lean_Elab_ComputedFields_setComputedFields_spec__0___boxed(lean_object* v_as_5015_, lean_object* v_as_x27_5016_, lean_object* v_b_5017_, lean_object* v_a_5018_, lean_object* v___y_5019_, lean_object* v___y_5020_, lean_object* v___y_5021_, lean_object* v___y_5022_, lean_object* v___y_5023_){
_start:
{
lean_object* v_res_5024_; 
v_res_5024_ = l_List_forIn_x27_loop___at___00Lean_Elab_ComputedFields_setComputedFields_spec__0(v_as_5015_, v_as_x27_5016_, v_b_5017_, v_a_5018_, v___y_5019_, v___y_5020_, v___y_5021_, v___y_5022_);
lean_dec(v___y_5022_);
lean_dec_ref(v___y_5021_);
lean_dec(v___y_5020_);
lean_dec_ref(v___y_5019_);
lean_dec(v_as_x27_5016_);
lean_dec(v_as_5015_);
return v_res_5024_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_ComputedFields_setComputedFields_spec__1(lean_object* v_as_5025_, size_t v_sz_5026_, size_t v_i_5027_, lean_object* v_b_5028_, lean_object* v___y_5029_, lean_object* v___y_5030_, lean_object* v___y_5031_, lean_object* v___y_5032_){
_start:
{
lean_object* v___x_5034_; 
v___x_5034_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_ComputedFields_setComputedFields_spec__1___redArg(v_as_5025_, v_sz_5026_, v_i_5027_, v_b_5028_, v___y_5032_);
return v___x_5034_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_ComputedFields_setComputedFields_spec__1___boxed(lean_object* v_as_5035_, lean_object* v_sz_5036_, lean_object* v_i_5037_, lean_object* v_b_5038_, lean_object* v___y_5039_, lean_object* v___y_5040_, lean_object* v___y_5041_, lean_object* v___y_5042_, lean_object* v___y_5043_){
_start:
{
size_t v_sz_boxed_5044_; size_t v_i_boxed_5045_; lean_object* v_res_5046_; 
v_sz_boxed_5044_ = lean_unbox_usize(v_sz_5036_);
lean_dec(v_sz_5036_);
v_i_boxed_5045_ = lean_unbox_usize(v_i_5037_);
lean_dec(v_i_5037_);
v_res_5046_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_ComputedFields_setComputedFields_spec__1(v_as_5035_, v_sz_boxed_5044_, v_i_boxed_5045_, v_b_5038_, v___y_5039_, v___y_5040_, v___y_5041_, v___y_5042_);
lean_dec(v___y_5042_);
lean_dec_ref(v___y_5041_);
lean_dec(v___y_5040_);
lean_dec_ref(v___y_5039_);
lean_dec_ref(v_as_5035_);
return v_res_5046_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00Lean_Elab_ComputedFields_setComputedFields_spec__2_spec__2(lean_object* v_00_u03b1_5047_, lean_object* v_attrName_5048_, lean_object* v_declName_5049_, lean_object* v_asyncPrefix_x3f_5050_, lean_object* v___y_5051_, lean_object* v___y_5052_, lean_object* v___y_5053_, lean_object* v___y_5054_){
_start:
{
lean_object* v___x_5056_; 
v___x_5056_ = l_Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00Lean_Elab_ComputedFields_setComputedFields_spec__2_spec__2___redArg(v_attrName_5048_, v_declName_5049_, v_asyncPrefix_x3f_5050_, v___y_5051_, v___y_5052_, v___y_5053_, v___y_5054_);
return v___x_5056_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00Lean_Elab_ComputedFields_setComputedFields_spec__2_spec__2___boxed(lean_object* v_00_u03b1_5057_, lean_object* v_attrName_5058_, lean_object* v_declName_5059_, lean_object* v_asyncPrefix_x3f_5060_, lean_object* v___y_5061_, lean_object* v___y_5062_, lean_object* v___y_5063_, lean_object* v___y_5064_, lean_object* v___y_5065_){
_start:
{
lean_object* v_res_5066_; 
v_res_5066_ = l_Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00Lean_Elab_ComputedFields_setComputedFields_spec__2_spec__2(v_00_u03b1_5057_, v_attrName_5058_, v_declName_5059_, v_asyncPrefix_x3f_5060_, v___y_5061_, v___y_5062_, v___y_5063_, v___y_5064_);
lean_dec(v___y_5064_);
lean_dec_ref(v___y_5063_);
lean_dec(v___y_5062_);
lean_dec_ref(v___y_5061_);
return v_res_5066_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwAttrDeclInImportedModule___at___00Lean_TagAttribute_setTag___at___00Lean_Elab_ComputedFields_setComputedFields_spec__2_spec__3(lean_object* v_00_u03b1_5067_, lean_object* v_attrName_5068_, lean_object* v_declName_5069_, lean_object* v___y_5070_, lean_object* v___y_5071_, lean_object* v___y_5072_, lean_object* v___y_5073_){
_start:
{
lean_object* v___x_5075_; 
v___x_5075_ = l_Lean_throwAttrDeclInImportedModule___at___00Lean_TagAttribute_setTag___at___00Lean_Elab_ComputedFields_setComputedFields_spec__2_spec__3___redArg(v_attrName_5068_, v_declName_5069_, v___y_5070_, v___y_5071_, v___y_5072_, v___y_5073_);
return v___x_5075_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwAttrDeclInImportedModule___at___00Lean_TagAttribute_setTag___at___00Lean_Elab_ComputedFields_setComputedFields_spec__2_spec__3___boxed(lean_object* v_00_u03b1_5076_, lean_object* v_attrName_5077_, lean_object* v_declName_5078_, lean_object* v___y_5079_, lean_object* v___y_5080_, lean_object* v___y_5081_, lean_object* v___y_5082_, lean_object* v___y_5083_){
_start:
{
lean_object* v_res_5084_; 
v_res_5084_ = l_Lean_throwAttrDeclInImportedModule___at___00Lean_TagAttribute_setTag___at___00Lean_Elab_ComputedFields_setComputedFields_spec__2_spec__3(v_00_u03b1_5076_, v_attrName_5077_, v_declName_5078_, v___y_5079_, v___y_5080_, v___y_5081_, v___y_5082_);
lean_dec(v___y_5082_);
lean_dec_ref(v___y_5081_);
lean_dec(v___y_5080_);
lean_dec_ref(v___y_5079_);
return v_res_5084_;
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
res = l___private_Lean_Elab_ComputedFields_0__Lean_Elab_ComputedFields_initFn_00___x40_Lean_Elab_ComputedFields_4242877025____hygCtx___hyg_2_();
if (lean_io_result_is_error(res)) return res;
l_Lean_Elab_ComputedFields_computedFieldAttr = lean_io_result_get_value(res);
lean_mark_persistent(l_Lean_Elab_ComputedFields_computedFieldAttr);
lean_dec_ref(res);
res = l___private_Lean_Elab_ComputedFields_0__Lean_Elab_ComputedFields_computedFieldAttr___regBuiltin_Lean_Elab_ComputedFields_computedFieldAttr_docString__1();
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Elab_ComputedFields_0__Lean_Elab_ComputedFields_computedFieldAttr___regBuiltin_Lean_Elab_ComputedFields_computedFieldAttr_declRange__3();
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
