// Lean compiler output
// Module: Lean.Meta.Structure
// Imports: public import Lean.AddDecl public import Lean.Meta.AppBuilder import Lean.Structure import Lean.Meta.Transform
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
uint8_t l_Lean_ExprStructEq_beq(lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr1(lean_object*);
lean_object* l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalDeclImp(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_array_push(lean_object*, lean_object*);
size_t lean_array_size(lean_object*);
size_t lean_usize_add(size_t, size_t);
uint8_t lean_usize_dec_lt(size_t, size_t);
lean_object* lean_array_uget_borrowed(lean_object*, size_t);
lean_object* l_Lean_Expr_fvarId_x21(lean_object*);
lean_object* l_Lean_FVarId_getDecl___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_LocalDecl_binderInfo(lean_object*);
uint8_t l_Lean_BinderInfo_isInstImplicit(uint8_t);
lean_object* l_Lean_LocalContext_setBinderInfo(lean_object*, lean_object*, uint8_t);
lean_object* l_Lean_LocalDecl_type(lean_object*);
uint8_t l_Lean_Expr_isOutParam(lean_object*);
lean_object* lean_array_get_size(lean_object*);
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
lean_object* lean_array_fget_borrowed(lean_object*, lean_object*);
lean_object* lean_st_ref_take(lean_object*);
lean_object* l_Lean_addProjectionFnInfo(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t);
lean_object* l_Lean_PersistentHashMap_mkEmptyEntriesArray___redArg();
lean_object* lean_st_ref_put(lean_object*, lean_object*);
lean_object* l_Lean_Expr_const___override(lean_object*, lean_object*);
lean_object* l_Lean_mkAppN(lean_object*, lean_object*);
lean_object* l_Lean_Expr_app___override(lean_object*, lean_object*);
lean_object* l_Lean_Expr_bindingBody_x21(lean_object*);
lean_object* lean_expr_instantiate1(lean_object*, lean_object*);
lean_object* l_Lean_addDecl(lean_object*, uint8_t, lean_object*, lean_object*);
lean_object* l_Lean_LocalContext_mkForall(lean_object*, lean_object*, lean_object*, uint8_t, uint8_t);
lean_object* l_Lean_Expr_inferImplicit(lean_object*, lean_object*, uint8_t);
lean_object* l_Lean_Expr_updateForallBinderInfos(lean_object*, lean_object*);
lean_object* l_Lean_Expr_proj___override(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_LocalContext_mkLambda(lean_object*, lean_object*, lean_object*, uint8_t, uint8_t);
lean_object* l_Lean_replaceRef(lean_object*, lean_object*);
lean_object* lean_st_ref_get(lean_object*);
uint8_t l_Lean_Environment_hasUnsafe(lean_object*, lean_object*);
lean_object* l___private_Lean_ReducibilityAttrs_0__Lean_setReducibilityStatusCore(lean_object*, lean_object*, uint8_t, uint8_t, lean_object*);
lean_object* l_Lean_Expr_bindingDomain_x21(lean_object*);
lean_object* lean_expr_consume_type_annotations(lean_object*);
lean_object* l_Lean_Meta_isProp(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_stringToMessageData(lean_object*);
lean_object* l_Lean_MessageData_ofName(lean_object*);
lean_object* l_Lean_MessageData_ofConstName(lean_object*, uint8_t);
lean_object* l_Lean_indentExpr(lean_object*);
lean_object* l_Lean_Environment_setRecordingDeps(lean_object*, uint8_t);
lean_object* l_List_lengthTR___redArg(lean_object*);
uint8_t lean_nat_dec_le(lean_object*, lean_object*);
uint8_t l_Lean_Expr_isForall(lean_object*);
uint8_t l_Lean_isPrivateName(lean_object*);
lean_object* l_Lean_Environment_header(lean_object*);
lean_object* l_Lean_Environment_setExporting(lean_object*, uint8_t);
lean_object* lean_nat_add(lean_object*, lean_object*);
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
lean_object* lean_expr_instantiate_rev(lean_object*, lean_object*);
lean_object* l_ST_Prim_Ref_get___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
uint64_t l_Lean_ExprStructEq_hash(lean_object*);
uint64_t lean_uint64_shift_right(uint64_t, uint64_t);
uint64_t lean_uint64_xor(uint64_t, uint64_t);
size_t lean_uint64_to_usize(uint64_t);
size_t lean_usize_of_nat(lean_object*);
size_t lean_usize_sub(size_t, size_t);
size_t lean_usize_land(size_t, size_t);
lean_object* l_Lean_Core_checkSystem(lean_object*, lean_object*, lean_object*);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
lean_object* l_Lean_Meta_mkLambdaFVars(lean_object*, lean_object*, uint8_t, uint8_t, uint8_t, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l___private_Lean_Meta_Basic_0__Lean_Meta_withLetDeclImp(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_mkLetFVars(lean_object*, lean_object*, uint8_t, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Expr_sort___override(lean_object*);
lean_object* l_Lean_Expr_getAppNumArgs(lean_object*);
lean_object* lean_mk_array(lean_object*, lean_object*);
lean_object* lean_nat_sub(lean_object*, lean_object*);
lean_object* lean_array_uget(lean_object*, size_t);
lean_object* lean_array_uset(lean_object*, size_t, lean_object*);
lean_object* l_Lean_Meta_getFunInfoNArgs(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_array_fset(lean_object*, lean_object*, lean_object*);
lean_object* lean_array_set(lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_Expr_isConst(lean_object*);
size_t lean_ptr_addr(lean_object*);
uint8_t lean_usize_dec_eq(size_t, size_t);
lean_object* l_Lean_Expr_mdata___override(lean_object*, lean_object*);
extern lean_object* l_Lean_maxRecDepthErrorMessage;
lean_object* l_Lean_MessageData_ofFormat(lean_object*);
lean_object* l_Lean_Name_mkStr2(lean_object*, lean_object*);
lean_object* lean_nat_mul(lean_object*, lean_object*);
lean_object* lean_nat_div(lean_object*, lean_object*);
lean_object* lean_array_propagate_mark(lean_object*, lean_object*);
lean_object* lean_array_fget(lean_object*, lean_object*);
lean_object* l_Lean_Meta_mkForallFVars(lean_object*, lean_object*, uint8_t, uint8_t, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_isDefEq___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_inferType___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*);
lean_object* l___private_Lean_Meta_Basic_0__Lean_Meta_withNewMCtxDepthImp(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
extern lean_object* l_Lean_NameSet_empty;
lean_object* l_Lean_NameSet_insert(lean_object*, lean_object*);
lean_object* l_Lean_Expr_cleanupAnnotations(lean_object*);
uint8_t l_Lean_Expr_isApp(lean_object*);
lean_object* l_Lean_Expr_appFnCleanup___redArg(lean_object*);
uint8_t l_Lean_Expr_isConstOf(lean_object*, lean_object*);
lean_object* l_Lean_ConstantInfo_levelParams(lean_object*);
lean_object* l_mkPanicMessageWithDecl(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_panic___redArg(lean_object*, lean_object*);
lean_object* l_Lean_Core_instantiateValueLevelParams(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*);
lean_object* l_Lean_Meta_isExprDefEqGuarded(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_ST_Prim_mkRef___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_getConstInfo___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_instInhabitedOfMonad___redArg(lean_object*, lean_object*);
lean_object* l_Lean_Meta_mkFreshLevelMVarsFor___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Expr_getAppFn(lean_object*);
extern lean_object* l_Lean_instInhabitedExpr;
lean_object* l_Lean_Environment_findAsync_x3f(lean_object*, lean_object*, uint8_t);
lean_object* l_Lean_AsyncConstantInfo_toConstantInfo(lean_object*);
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
lean_object* lean_panic_fn_borrowed(lean_object*, lean_object*);
lean_object* l___private_Lean_Expr_0__Lean_Expr_getAppArgsAux(lean_object*, lean_object*, lean_object*);
lean_object* l_Array_extract___redArg(lean_object*, lean_object*, lean_object*);
lean_object* lean_array_get_borrowed(lean_object*, lean_object*, lean_object*);
lean_object* lean_infer_type(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_whnf(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Array_toSubarray___redArg(lean_object*, lean_object*, lean_object*);
uint8_t lean_name_eq(lean_object*, lean_object*);
uint8_t lean_expr_eqv(lean_object*, lean_object*);
lean_object* l_Lean_Environment_getProjectionFnInfo_x3f(lean_object*, lean_object*);
lean_object* l_Lean_Expr_appArg_x21(lean_object*);
lean_object* l_Lean_Expr_appFn_x21(lean_object*);
uint8_t l_Lean_Expr_hasMVar(lean_object*);
lean_object* l_Lean_instantiateMVarsCore(lean_object*, lean_object*);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
lean_object* l_Lean_isInductiveCore_x3f(lean_object*, lean_object*);
lean_object* l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalContextImp(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_isStructure(lean_object*, lean_object*);
lean_object* l_List_head_x21___redArg(lean_object*, lean_object*);
lean_object* l_Lean_Meta_isPropFormerType(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_List_reverse___redArg(lean_object*);
lean_object* l_Lean_mkLevelParam(lean_object*);
lean_object* l___private_Lean_Meta_Basic_0__Lean_Meta_forallTelescopeReducingAux(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_InductiveVal_numCtors(lean_object*);
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_Meta_getStructureName_spec__0_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_Meta_getStructureName_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Meta_getStructureName_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Meta_getStructureName_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Meta_getStructureName___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "`"};
static const lean_object* l_Lean_Meta_getStructureName___closed__0 = (const lean_object*)&l_Lean_Meta_getStructureName___closed__0_value;
static lean_once_cell_t l_Lean_Meta_getStructureName___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_getStructureName___closed__1;
static const lean_string_object l_Lean_Meta_getStructureName___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 21, .m_capacity = 21, .m_length = 20, .m_data = "` is not a structure"};
static const lean_object* l_Lean_Meta_getStructureName___closed__2 = (const lean_object*)&l_Lean_Meta_getStructureName___closed__2_value;
static lean_once_cell_t l_Lean_Meta_getStructureName___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_getStructureName___closed__3;
static const lean_string_object l_Lean_Meta_getStructureName___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 19, .m_capacity = 19, .m_length = 18, .m_data = "expected structure"};
static const lean_object* l_Lean_Meta_getStructureName___closed__4 = (const lean_object*)&l_Lean_Meta_getStructureName___closed__4_value;
static lean_once_cell_t l_Lean_Meta_getStructureName___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_getStructureName___closed__5;
LEAN_EXPORT lean_object* l_Lean_Meta_getStructureName(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_getStructureName___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Meta_getStructureName_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Meta_getStructureName_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_PersistentHashMap_empty___at___00Lean_Meta_mkProjections_spec__5___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_Meta_mkProjections_spec__5___redArg___closed__0;
static lean_once_cell_t l_Lean_PersistentHashMap_empty___at___00Lean_Meta_mkProjections_spec__5___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_Meta_mkProjections_spec__5___redArg___closed__1;
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_Meta_mkProjections_spec__5___redArg();
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_Meta_mkProjections_spec__5___redArg___boxed(lean_object*);
static lean_once_cell_t l_Lean_PersistentHashMap_empty___at___00Lean_Meta_mkProjections_spec__5___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_Meta_mkProjections_spec__5___closed__0;
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_Meta_mkProjections_spec__5(lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkDefinitionValInferringUnsafe___at___00Lean_Meta_mkProjections_spec__6___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkDefinitionValInferringUnsafe___at___00Lean_Meta_mkProjections_spec__6___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkDefinitionValInferringUnsafe___at___00Lean_Meta_mkProjections_spec__6(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkDefinitionValInferringUnsafe___at___00Lean_Meta_mkProjections_spec__6___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00Lean_Meta_mkProjections_spec__11___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00Lean_Meta_mkProjections_spec__11___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00Lean_Meta_mkProjections_spec__11___redArg(lean_object*, uint8_t, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00Lean_Meta_mkProjections_spec__11___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00Lean_Meta_mkProjections_spec__11(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00Lean_Meta_mkProjections_spec__11___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_forallBoundedTelescope___at___00Lean_Meta_mkProjections_spec__12___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_forallBoundedTelescope___at___00Lean_Meta_mkProjections_spec__12___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_forallBoundedTelescope___at___00Lean_Meta_mkProjections_spec__12___redArg(lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_forallBoundedTelescope___at___00Lean_Meta_mkProjections_spec__12___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_forallBoundedTelescope___at___00Lean_Meta_mkProjections_spec__12(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_forallBoundedTelescope___at___00Lean_Meta_mkProjections_spec__12___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLCtx___at___00Lean_Meta_mkProjections_spec__13___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLCtx___at___00Lean_Meta_mkProjections_spec__13___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLCtx___at___00Lean_Meta_mkProjections_spec__13(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLCtx___at___00Lean_Meta_mkProjections_spec__13___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_mkProjections_spec__9_spec__12___redArg___lam__0(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_mkProjections_spec__9_spec__12___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_Meta_mkProjections_spec__4_spec__5___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_Meta_mkProjections_spec__4_spec__5___redArg___closed__0;
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_Meta_mkProjections_spec__4_spec__5___redArg();
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_Meta_mkProjections_spec__4_spec__5___redArg___boxed(lean_object*);
static lean_once_cell_t l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_mkProjections_spec__9_spec__12___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_mkProjections_spec__9_spec__12___redArg___closed__0;
static lean_once_cell_t l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_mkProjections_spec__9_spec__12___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_mkProjections_spec__9_spec__12___redArg___closed__1;
static lean_once_cell_t l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_mkProjections_spec__9_spec__12___redArg___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_mkProjections_spec__9_spec__12___redArg___closed__2;
static lean_once_cell_t l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_mkProjections_spec__9_spec__12___redArg___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_mkProjections_spec__9_spec__12___redArg___closed__3;
static lean_once_cell_t l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_mkProjections_spec__9_spec__12___redArg___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_mkProjections_spec__9_spec__12___redArg___closed__4;
static lean_once_cell_t l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_mkProjections_spec__9_spec__12___redArg___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_mkProjections_spec__9_spec__12___redArg___closed__5;
static lean_once_cell_t l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_mkProjections_spec__9_spec__12___redArg___closed__6_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_mkProjections_spec__9_spec__12___redArg___closed__6;
LEAN_EXPORT lean_object* l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_mkProjections_spec__9_spec__12___redArg(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_mkProjections_spec__9_spec__12___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_withoutExporting___at___00Lean_Meta_mkProjections_spec__9___redArg(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_withoutExporting___at___00Lean_Meta_mkProjections_spec__9___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwErrorAt___at___00Lean_Meta_mkProjections_spec__8___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwErrorAt___at___00Lean_Meta_mkProjections_spec__8___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00Lean_Meta_mkProjections_spec__7_spec__9___redArg(lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00Lean_Meta_mkProjections_spec__7_spec__9___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_setReducibleAttribute___at___00Lean_Meta_mkProjections_spec__7(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_setReducibleAttribute___at___00Lean_Meta_mkProjections_spec__7___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_mkProjections_spec__10___redArg___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 32, .m_capacity = 32, .m_length = 31, .m_data = "failed to generate projection `"};
static const lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_mkProjections_spec__10___redArg___lam__0___closed__0 = (const lean_object*)&l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_mkProjections_spec__10___redArg___lam__0___closed__0_value;
static lean_once_cell_t l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_mkProjections_spec__10___redArg___lam__0___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_mkProjections_spec__10___redArg___lam__0___closed__1;
static const lean_string_object l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_mkProjections_spec__10___redArg___lam__0___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 31, .m_capacity = 31, .m_length = 30, .m_data = "` for the 'Prop'-valued type `"};
static const lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_mkProjections_spec__10___redArg___lam__0___closed__2 = (const lean_object*)&l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_mkProjections_spec__10___redArg___lam__0___closed__2_value;
static lean_once_cell_t l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_mkProjections_spec__10___redArg___lam__0___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_mkProjections_spec__10___redArg___lam__0___closed__3;
static const lean_string_object l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_mkProjections_spec__10___redArg___lam__0___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 42, .m_capacity = 42, .m_length = 41, .m_data = "`, field must be a proof, but it has type"};
static const lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_mkProjections_spec__10___redArg___lam__0___closed__4 = (const lean_object*)&l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_mkProjections_spec__10___redArg___lam__0___closed__4_value;
static lean_once_cell_t l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_mkProjections_spec__10___redArg___lam__0___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_mkProjections_spec__10___redArg___lam__0___closed__5;
static const lean_string_object l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_mkProjections_spec__10___redArg___lam__0___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "` for `"};
static const lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_mkProjections_spec__10___redArg___lam__0___closed__6 = (const lean_object*)&l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_mkProjections_spec__10___redArg___lam__0___closed__6_value;
static lean_once_cell_t l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_mkProjections_spec__10___redArg___lam__0___closed__7_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_mkProjections_spec__10___redArg___lam__0___closed__7;
static const lean_string_object l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_mkProjections_spec__10___redArg___lam__0___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 42, .m_capacity = 42, .m_length = 41, .m_data = "`, too many structure parameter overrides"};
static const lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_mkProjections_spec__10___redArg___lam__0___closed__8 = (const lean_object*)&l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_mkProjections_spec__10___redArg___lam__0___closed__8_value;
static lean_once_cell_t l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_mkProjections_spec__10___redArg___lam__0___closed__9_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_mkProjections_spec__10___redArg___lam__0___closed__9;
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_mkProjections_spec__10___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_mkProjections_spec__10___redArg___lam__0___boxed(lean_object**);
static const lean_string_object l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_mkProjections_spec__10___redArg___lam__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 33, .m_capacity = 33, .m_length = 32, .m_data = "`, not enough constructor fields"};
static const lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_mkProjections_spec__10___redArg___lam__1___closed__0 = (const lean_object*)&l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_mkProjections_spec__10___redArg___lam__1___closed__0_value;
static lean_once_cell_t l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_mkProjections_spec__10___redArg___lam__1___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_mkProjections_spec__10___redArg___lam__1___closed__1;
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_mkProjections_spec__10___redArg___lam__1(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_mkProjections_spec__10___redArg___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_mkProjections_spec__10___redArg(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_mkProjections_spec__10___redArg___boxed(lean_object**);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_mkProjections_spec__3___redArg(uint8_t, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_mkProjections_spec__3___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_mkProjections___lam__0(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_mkProjections___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Meta_mkProjections___lam__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "self"};
static const lean_object* l_Lean_Meta_mkProjections___lam__1___closed__0 = (const lean_object*)&l_Lean_Meta_mkProjections___lam__1___closed__0_value;
static const lean_ctor_object l_Lean_Meta_mkProjections___lam__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_mkProjections___lam__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(120, 226, 111, 209, 39, 160, 197, 219)}};
static const lean_object* l_Lean_Meta_mkProjections___lam__1___closed__1 = (const lean_object*)&l_Lean_Meta_mkProjections___lam__1___closed__1_value;
static const lean_string_object l_Lean_Meta_mkProjections___lam__1___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 32, .m_capacity = 32, .m_length = 31, .m_data = "projection generation failed, `"};
static const lean_object* l_Lean_Meta_mkProjections___lam__1___closed__2 = (const lean_object*)&l_Lean_Meta_mkProjections___lam__1___closed__2_value;
static lean_once_cell_t l_Lean_Meta_mkProjections___lam__1___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_mkProjections___lam__1___closed__3;
static const lean_string_object l_Lean_Meta_mkProjections___lam__1___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 38, .m_capacity = 38, .m_length = 37, .m_data = "` is an ill-formed inductive datatype"};
static const lean_object* l_Lean_Meta_mkProjections___lam__1___closed__4 = (const lean_object*)&l_Lean_Meta_mkProjections___lam__1___closed__4_value;
static lean_once_cell_t l_Lean_Meta_mkProjections___lam__1___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_mkProjections___lam__1___closed__5;
LEAN_EXPORT lean_object* l_Lean_Meta_mkProjections___lam__1(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_mkProjections___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00Lean_Meta_mkProjections_spec__2(lean_object*, lean_object*);
static lean_once_cell_t l_panic___at___00Lean_getConstInfoCtor___at___00Lean_Meta_mkProjections_spec__1_spec__1___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_panic___at___00Lean_getConstInfoCtor___at___00Lean_Meta_mkProjections_spec__1_spec__1___closed__0;
static const lean_closure_object l_panic___at___00Lean_getConstInfoCtor___at___00Lean_Meta_mkProjections_spec__1_spec__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Core_instMonadCoreM___lam__0___boxed, .m_arity = 5, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_panic___at___00Lean_getConstInfoCtor___at___00Lean_Meta_mkProjections_spec__1_spec__1___closed__1 = (const lean_object*)&l_panic___at___00Lean_getConstInfoCtor___at___00Lean_Meta_mkProjections_spec__1_spec__1___closed__1_value;
static const lean_closure_object l_panic___at___00Lean_getConstInfoCtor___at___00Lean_Meta_mkProjections_spec__1_spec__1___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Core_instMonadCoreM___lam__1___boxed, .m_arity = 7, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_panic___at___00Lean_getConstInfoCtor___at___00Lean_Meta_mkProjections_spec__1_spec__1___closed__2 = (const lean_object*)&l_panic___at___00Lean_getConstInfoCtor___at___00Lean_Meta_mkProjections_spec__1_spec__1___closed__2_value;
static const lean_closure_object l_panic___at___00Lean_getConstInfoCtor___at___00Lean_Meta_mkProjections_spec__1_spec__1___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Meta_instMonadMetaM___lam__0___boxed, .m_arity = 7, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_panic___at___00Lean_getConstInfoCtor___at___00Lean_Meta_mkProjections_spec__1_spec__1___closed__3 = (const lean_object*)&l_panic___at___00Lean_getConstInfoCtor___at___00Lean_Meta_mkProjections_spec__1_spec__1___closed__3_value;
static const lean_closure_object l_panic___at___00Lean_getConstInfoCtor___at___00Lean_Meta_mkProjections_spec__1_spec__1___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Meta_instMonadMetaM___lam__1___boxed, .m_arity = 9, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_panic___at___00Lean_getConstInfoCtor___at___00Lean_Meta_mkProjections_spec__1_spec__1___closed__4 = (const lean_object*)&l_panic___at___00Lean_getConstInfoCtor___at___00Lean_Meta_mkProjections_spec__1_spec__1___closed__4_value;
LEAN_EXPORT lean_object* l_panic___at___00Lean_getConstInfoCtor___at___00Lean_Meta_mkProjections_spec__1_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_panic___at___00Lean_getConstInfoCtor___at___00Lean_Meta_mkProjections_spec__1_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_getConstInfoCtor___at___00Lean_Meta_mkProjections_spec__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 23, .m_capacity = 23, .m_length = 22, .m_data = "` is not a constructor"};
static const lean_object* l_Lean_getConstInfoCtor___at___00Lean_Meta_mkProjections_spec__1___closed__0 = (const lean_object*)&l_Lean_getConstInfoCtor___at___00Lean_Meta_mkProjections_spec__1___closed__0_value;
static lean_once_cell_t l_Lean_getConstInfoCtor___at___00Lean_Meta_mkProjections_spec__1___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_getConstInfoCtor___at___00Lean_Meta_mkProjections_spec__1___closed__1;
static const lean_string_object l_Lean_getConstInfoCtor___at___00Lean_Meta_mkProjections_spec__1___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 13, .m_data = "Lean.MonadEnv"};
static const lean_object* l_Lean_getConstInfoCtor___at___00Lean_Meta_mkProjections_spec__1___closed__2 = (const lean_object*)&l_Lean_getConstInfoCtor___at___00Lean_Meta_mkProjections_spec__1___closed__2_value;
static const lean_string_object l_Lean_getConstInfoCtor___at___00Lean_Meta_mkProjections_spec__1___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 13, .m_capacity = 13, .m_length = 12, .m_data = "Lean.isCtor\?"};
static const lean_object* l_Lean_getConstInfoCtor___at___00Lean_Meta_mkProjections_spec__1___closed__3 = (const lean_object*)&l_Lean_getConstInfoCtor___at___00Lean_Meta_mkProjections_spec__1___closed__3_value;
static const lean_string_object l_Lean_getConstInfoCtor___at___00Lean_Meta_mkProjections_spec__1___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 34, .m_capacity = 34, .m_length = 33, .m_data = "unreachable code has been reached"};
static const lean_object* l_Lean_getConstInfoCtor___at___00Lean_Meta_mkProjections_spec__1___closed__4 = (const lean_object*)&l_Lean_getConstInfoCtor___at___00Lean_Meta_mkProjections_spec__1___closed__4_value;
static lean_once_cell_t l_Lean_getConstInfoCtor___at___00Lean_Meta_mkProjections_spec__1___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_getConstInfoCtor___at___00Lean_Meta_mkProjections_spec__1___closed__5;
LEAN_EXPORT lean_object* l_Lean_getConstInfoCtor___at___00Lean_Meta_mkProjections_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_getConstInfoCtor___at___00Lean_Meta_mkProjections_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_getConstInfoInduct___at___00Lean_Meta_mkProjections_spec__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 27, .m_capacity = 27, .m_length = 26, .m_data = "` is not an inductive type"};
static const lean_object* l_Lean_getConstInfoInduct___at___00Lean_Meta_mkProjections_spec__0___closed__0 = (const lean_object*)&l_Lean_getConstInfoInduct___at___00Lean_Meta_mkProjections_spec__0___closed__0_value;
static lean_once_cell_t l_Lean_getConstInfoInduct___at___00Lean_Meta_mkProjections_spec__0___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_getConstInfoInduct___at___00Lean_Meta_mkProjections_spec__0___closed__1;
LEAN_EXPORT lean_object* l_Lean_getConstInfoInduct___at___00Lean_Meta_mkProjections_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_getConstInfoInduct___at___00Lean_Meta_mkProjections_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Meta_mkProjections___lam__2___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 34, .m_capacity = 34, .m_length = 33, .m_data = "cannot generate projections for `"};
static const lean_object* l_Lean_Meta_mkProjections___lam__2___closed__0 = (const lean_object*)&l_Lean_Meta_mkProjections___lam__2___closed__0_value;
static lean_once_cell_t l_Lean_Meta_mkProjections___lam__2___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_mkProjections___lam__2___closed__1;
static const lean_string_object l_Lean_Meta_mkProjections___lam__2___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 41, .m_capacity = 41, .m_length = 40, .m_data = "`, does not have exactly one constructor"};
static const lean_object* l_Lean_Meta_mkProjections___lam__2___closed__2 = (const lean_object*)&l_Lean_Meta_mkProjections___lam__2___closed__2_value;
static lean_once_cell_t l_Lean_Meta_mkProjections___lam__2___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_mkProjections___lam__2___closed__3;
LEAN_EXPORT lean_object* l_Lean_Meta_mkProjections___lam__2(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_mkProjections___lam__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_Meta_mkProjections___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_mkProjections___closed__0;
static lean_once_cell_t l_Lean_Meta_mkProjections___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_mkProjections___closed__1;
static lean_once_cell_t l_Lean_Meta_mkProjections___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_mkProjections___closed__2;
static lean_once_cell_t l_Lean_Meta_mkProjections___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_mkProjections___closed__3;
static const lean_array_object l_Lean_Meta_mkProjections___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_Meta_mkProjections___closed__4 = (const lean_object*)&l_Lean_Meta_mkProjections___closed__4_value;
LEAN_EXPORT lean_object* l_Lean_Meta_mkProjections(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_mkProjections___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_mkProjections_spec__3(uint8_t, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_mkProjections_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_Meta_mkProjections_spec__4_spec__5(lean_object*);
LEAN_EXPORT lean_object* l_Lean_instInhabitedBudgetedCache_default___at___00Lean_Meta_mkProjections_spec__4___redArg();
LEAN_EXPORT lean_object* l_Lean_instInhabitedBudgetedCache_default___at___00Lean_Meta_mkProjections_spec__4___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_instInhabitedBudgetedCache_default___at___00Lean_Meta_mkProjections_spec__4(lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwErrorAt___at___00Lean_Meta_mkProjections_spec__8(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwErrorAt___at___00Lean_Meta_mkProjections_spec__8___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_withoutExporting___at___00Lean_Meta_mkProjections_spec__9(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_withoutExporting___at___00Lean_Meta_mkProjections_spec__9___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_mkProjections_spec__10(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_mkProjections_spec__10___boxed(lean_object**);
LEAN_EXPORT lean_object* l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00Lean_Meta_mkProjections_spec__7_spec__9(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00Lean_Meta_mkProjections_spec__7_spec__9___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_mkProjections_spec__9_spec__12(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_mkProjections_spec__9_spec__12___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withNewMCtxDepth___at___00__private_Lean_Meta_Structure_0__Lean_Meta_etaStruct_x3f_sameParams_spec__1___redArg(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withNewMCtxDepth___at___00__private_Lean_Meta_Structure_0__Lean_Meta_etaStruct_x3f_sameParams_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withNewMCtxDepth___at___00__private_Lean_Meta_Structure_0__Lean_Meta_etaStruct_x3f_sameParams_spec__1(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withNewMCtxDepth___at___00__private_Lean_Meta_Structure_0__Lean_Meta_etaStruct_x3f_sameParams_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Structure_0__Lean_Meta_etaStruct_x3f_sameParams_spec__0(lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Structure_0__Lean_Meta_etaStruct_x3f_sameParams_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Structure_0__Lean_Meta_etaStruct_x3f_sameParams___lam__0(uint8_t, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Structure_0__Lean_Meta_etaStruct_x3f_sameParams___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Structure_0__Lean_Meta_etaStruct_x3f_sameParams(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Structure_0__Lean_Meta_etaStruct_x3f_sameParams___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_getProjectionFnInfo_x3f___at___00__private_Lean_Meta_Structure_0__Lean_Meta_etaStruct_x3f_getProjectedExpr_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_getProjectionFnInfo_x3f___at___00__private_Lean_Meta_Structure_0__Lean_Meta_etaStruct_x3f_getProjectedExpr_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_getProjectionFnInfo_x3f___at___00__private_Lean_Meta_Structure_0__Lean_Meta_etaStruct_x3f_getProjectedExpr_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_getProjectionFnInfo_x3f___at___00__private_Lean_Meta_Structure_0__Lean_Meta_etaStruct_x3f_getProjectedExpr_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l___private_Lean_Meta_Structure_0__Lean_Meta_etaStruct_x3f_getProjectedExpr___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Structure_0__Lean_Meta_etaStruct_x3f_getProjectedExpr___closed__0;
LEAN_EXPORT lean_object* l___private_Lean_Meta_Structure_0__Lean_Meta_etaStruct_x3f_getProjectedExpr(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Structure_0__Lean_Meta_etaStruct_x3f_getProjectedExpr___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_isCtor_x3f___at___00Lean_Meta_etaStruct_x3f_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_isCtor_x3f___at___00Lean_Meta_etaStruct_x3f_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_ctor_object l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_etaStruct_x3f_spec__1___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_etaStruct_x3f_spec__1___redArg___closed__0 = (const lean_object*)&l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_etaStruct_x3f_spec__1___redArg___closed__0_value;
static const lean_ctor_object l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_etaStruct_x3f_spec__1___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_etaStruct_x3f_spec__1___redArg___closed__1 = (const lean_object*)&l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_etaStruct_x3f_spec__1___redArg___closed__1_value;
static const lean_ctor_object l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_etaStruct_x3f_spec__1___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)&l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_etaStruct_x3f_spec__1___redArg___closed__1_value),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_etaStruct_x3f_spec__1___redArg___closed__2 = (const lean_object*)&l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_etaStruct_x3f_spec__1___redArg___closed__2_value;
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_etaStruct_x3f_spec__1___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_etaStruct_x3f_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_etaStruct_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_etaStruct_x3f___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_etaStruct_x3f_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_etaStruct_x3f_spec__1___boxed(lean_object**);
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00Lean_Meta_etaStructReduce_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00Lean_Meta_etaStructReduce_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00Lean_Meta_etaStructReduce_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00Lean_Meta_etaStructReduce_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_ctor_object l_Lean_Meta_etaStructReduce___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 2}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l_Lean_Meta_etaStructReduce___lam__0___closed__0 = (const lean_object*)&l_Lean_Meta_etaStructReduce___lam__0___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_Meta_etaStructReduce___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_etaStructReduce___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_etaStructReduce___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_etaStructReduce___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1_spec__1_spec__11_spec__18___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1_spec__1_spec__11_spec__17_spec__18_spec__19___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1_spec__1_spec__11_spec__17_spec__18___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1_spec__1_spec__11_spec__17___redArg(lean_object*);
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1_spec__1_spec__11_spec__16___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1_spec__1_spec__11_spec__16___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1_spec__1_spec__11___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1_spec__1___lam__2(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1_spec__1___lam__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1_spec__1___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1_spec__1___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1_spec__1_spec__5_spec__6___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1_spec__1_spec__5_spec__6___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1_spec__1_spec__5___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1_spec__1_spec__5___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitForall___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1_spec__1_spec__6_spec__8___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitForall___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1_spec__1_spec__6_spec__8___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitForall___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1_spec__1_spec__6_spec__8___redArg(lean_object*, uint8_t, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitForall___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1_spec__1_spec__6_spec__8___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1_spec__1_spec__4___redArg___lam__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1_spec__1_spec__4___redArg___lam__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLetDecl___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLet___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1_spec__1_spec__8_spec__11___redArg(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLetDecl___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLet___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1_spec__1_spec__8_spec__11___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1_spec__1_spec__10_spec__14___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "runtime"};
static const lean_object* l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1_spec__1_spec__10_spec__14___redArg___closed__0 = (const lean_object*)&l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1_spec__1_spec__10_spec__14___redArg___closed__0_value;
static const lean_string_object l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1_spec__1_spec__10_spec__14___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "maxRecDepth"};
static const lean_object* l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1_spec__1_spec__10_spec__14___redArg___closed__1 = (const lean_object*)&l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1_spec__1_spec__10_spec__14___redArg___closed__1_value;
static const lean_ctor_object l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1_spec__1_spec__10_spec__14___redArg___closed__2_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1_spec__1_spec__10_spec__14___redArg___closed__0_value),LEAN_SCALAR_PTR_LITERAL(2, 128, 123, 132, 117, 90, 116, 101)}};
static const lean_ctor_object l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1_spec__1_spec__10_spec__14___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1_spec__1_spec__10_spec__14___redArg___closed__2_value_aux_0),((lean_object*)&l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1_spec__1_spec__10_spec__14___redArg___closed__1_value),LEAN_SCALAR_PTR_LITERAL(88, 230, 219, 180, 63, 89, 202, 3)}};
static const lean_object* l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1_spec__1_spec__10_spec__14___redArg___closed__2 = (const lean_object*)&l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1_spec__1_spec__10_spec__14___redArg___closed__2_value;
static lean_once_cell_t l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1_spec__1_spec__10_spec__14___redArg___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1_spec__1_spec__10_spec__14___redArg___closed__3;
static lean_once_cell_t l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1_spec__1_spec__10_spec__14___redArg___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1_spec__1_spec__10_spec__14___redArg___closed__4;
static lean_once_cell_t l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1_spec__1_spec__10_spec__14___redArg___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1_spec__1_spec__10_spec__14___redArg___closed__5;
LEAN_EXPORT lean_object* l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1_spec__1_spec__10_spec__14___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1_spec__1_spec__10_spec__14___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1_spec__1_spec__10___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1_spec__1_spec__10___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitForall___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1_spec__1_spec__6___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1_spec__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "transform"};
static const lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1_spec__1___closed__0 = (const lean_object*)&l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1_spec__1___closed__0_value;
static const lean_array_object l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1_spec__1___lam__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1_spec__1___lam__1___closed__0 = (const lean_object*)&l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1_spec__1___lam__1___closed__0_value;
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLambda___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1_spec__1_spec__7___lam__0(lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLambda___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1_spec__1_spec__7___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitPost___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1_spec__1_spec__3(lean_object*, lean_object*, uint8_t, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLambda___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1_spec__1_spec__7(lean_object*, lean_object*, uint8_t, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLet___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1_spec__1_spec__8___lam__0(lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLet___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1_spec__1_spec__8___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLet___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1_spec__1_spec__8(lean_object*, lean_object*, uint8_t, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1_spec__1_spec__2(lean_object*, lean_object*, uint8_t, uint8_t, uint8_t, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1_spec__1_spec__4___redArg___lam__0(lean_object*, lean_object*, uint8_t, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1_spec__1_spec__4___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1_spec__1_spec__4___redArg(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_withAppAux___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1_spec__1_spec__9(uint8_t, lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1_spec__1___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1_spec__1___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1_spec__1(lean_object*, lean_object*, uint8_t, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitForall___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1_spec__1_spec__6(lean_object*, lean_object*, uint8_t, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitForall___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1_spec__1_spec__6___lam__0(lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitPost___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1_spec__1_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1_spec__1_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitForall___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1_spec__1_spec__6___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLambda___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1_spec__1_spec__7___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLet___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1_spec__1_spec__8___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1_spec__1_spec__4___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_withAppAux___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1_spec__1_spec__9___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1___closed__0;
static lean_once_cell_t l_Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1___closed__1;
static lean_once_cell_t l_Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1___closed__2;
LEAN_EXPORT lean_object* l_Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1(lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Lean_Meta_etaStructReduce___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Meta_etaStructReduce___lam__0___boxed, .m_arity = 6, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Meta_etaStructReduce___closed__0 = (const lean_object*)&l_Lean_Meta_etaStructReduce___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_Meta_etaStructReduce(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_etaStructReduce___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1_spec__1_spec__4(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1_spec__1_spec__4___boxed(lean_object**);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1_spec__1_spec__5(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1_spec__1_spec__5___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitForall___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1_spec__1_spec__6_spec__8(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitForall___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1_spec__1_spec__6_spec__8___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLetDecl___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLet___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1_spec__1_spec__8_spec__11(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLetDecl___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLet___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1_spec__1_spec__8_spec__11___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1_spec__1_spec__10_spec__14(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1_spec__1_spec__10_spec__14___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1_spec__1_spec__10(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1_spec__1_spec__10___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1_spec__1_spec__11(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1_spec__1_spec__5_spec__6(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1_spec__1_spec__5_spec__6___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1_spec__1_spec__11_spec__16(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1_spec__1_spec__11_spec__16___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1_spec__1_spec__11_spec__17(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1_spec__1_spec__11_spec__18(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1_spec__1_spec__11_spec__17_spec__18(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1_spec__1_spec__11_spec__17_spec__18_spec__19(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Structure_0__Lean_Meta_instantiateStructDefaultValueFn_x3f_go_x3f___redArg___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Structure_0__Lean_Meta_instantiateStructDefaultValueFn_x3f_go_x3f___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Structure_0__Lean_Meta_instantiateStructDefaultValueFn_x3f_go_x3f___redArg___lam__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Meta_Structure_0__Lean_Meta_instantiateStructDefaultValueFn_x3f_go_x3f___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "id"};
static const lean_object* l___private_Lean_Meta_Structure_0__Lean_Meta_instantiateStructDefaultValueFn_x3f_go_x3f___redArg___closed__0 = (const lean_object*)&l___private_Lean_Meta_Structure_0__Lean_Meta_instantiateStructDefaultValueFn_x3f_go_x3f___redArg___closed__0_value;
static const lean_ctor_object l___private_Lean_Meta_Structure_0__Lean_Meta_instantiateStructDefaultValueFn_x3f_go_x3f___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Structure_0__Lean_Meta_instantiateStructDefaultValueFn_x3f_go_x3f___redArg___closed__0_value),LEAN_SCALAR_PTR_LITERAL(223, 78, 141, 85, 50, 255, 216, 83)}};
static const lean_object* l___private_Lean_Meta_Structure_0__Lean_Meta_instantiateStructDefaultValueFn_x3f_go_x3f___redArg___closed__1 = (const lean_object*)&l___private_Lean_Meta_Structure_0__Lean_Meta_instantiateStructDefaultValueFn_x3f_go_x3f___redArg___closed__1_value;
LEAN_EXPORT lean_object* l___private_Lean_Meta_Structure_0__Lean_Meta_instantiateStructDefaultValueFn_x3f_go_x3f___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Structure_0__Lean_Meta_instantiateStructDefaultValueFn_x3f_go_x3f___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Structure_0__Lean_Meta_instantiateStructDefaultValueFn_x3f_go_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_instantiateStructDefaultValueFn_x3f___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_instantiateStructDefaultValueFn_x3f___redArg___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_instantiateStructDefaultValueFn_x3f___redArg___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_ctor_object l_Lean_Meta_instantiateStructDefaultValueFn_x3f___redArg___lam__2___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l_Lean_Meta_instantiateStructDefaultValueFn_x3f___redArg___lam__2___closed__0 = (const lean_object*)&l_Lean_Meta_instantiateStructDefaultValueFn_x3f___redArg___lam__2___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_Meta_instantiateStructDefaultValueFn_x3f___redArg___lam__2(lean_object*, lean_object*, lean_object*, uint8_t);
LEAN_EXPORT lean_object* l_Lean_Meta_instantiateStructDefaultValueFn_x3f___redArg___lam__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_instantiateStructDefaultValueFn_x3f___redArg___lam__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_instantiateStructDefaultValueFn_x3f___redArg___lam__4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_instantiateStructDefaultValueFn_x3f___redArg___lam__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_instantiateStructDefaultValueFn_x3f___redArg___lam__5(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_instantiateStructDefaultValueFn_x3f___redArg___lam__6(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_instantiateStructDefaultValueFn_x3f___redArg___lam__6___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Meta_instantiateStructDefaultValueFn_x3f___redArg___lam__7___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 20, .m_capacity = 20, .m_length = 19, .m_data = "Lean.Meta.Structure"};
static const lean_object* l_Lean_Meta_instantiateStructDefaultValueFn_x3f___redArg___lam__7___closed__0 = (const lean_object*)&l_Lean_Meta_instantiateStructDefaultValueFn_x3f___redArg___lam__7___closed__0_value;
static const lean_string_object l_Lean_Meta_instantiateStructDefaultValueFn_x3f___redArg___lam__7___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 43, .m_capacity = 43, .m_length = 42, .m_data = "Lean.Meta.instantiateStructDefaultValueFn\?"};
static const lean_object* l_Lean_Meta_instantiateStructDefaultValueFn_x3f___redArg___lam__7___closed__1 = (const lean_object*)&l_Lean_Meta_instantiateStructDefaultValueFn_x3f___redArg___lam__7___closed__1_value;
static const lean_string_object l_Lean_Meta_instantiateStructDefaultValueFn_x3f___redArg___lam__7___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 62, .m_capacity = 62, .m_length = 61, .m_data = "assertion violation: us.length == cinfo.levelParams.length\n  "};
static const lean_object* l_Lean_Meta_instantiateStructDefaultValueFn_x3f___redArg___lam__7___closed__2 = (const lean_object*)&l_Lean_Meta_instantiateStructDefaultValueFn_x3f___redArg___lam__7___closed__2_value;
static lean_once_cell_t l_Lean_Meta_instantiateStructDefaultValueFn_x3f___redArg___lam__7___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_instantiateStructDefaultValueFn_x3f___redArg___lam__7___closed__3;
LEAN_EXPORT lean_object* l_Lean_Meta_instantiateStructDefaultValueFn_x3f___redArg___lam__7(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_instantiateStructDefaultValueFn_x3f___redArg___lam__7___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_instantiateStructDefaultValueFn_x3f___redArg___lam__8(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_instantiateStructDefaultValueFn_x3f___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_instantiateStructDefaultValueFn_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_instantiateStructDefaultValueFn_x3f___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_Meta_getStructureName_spec__0_spec__0(lean_object* v_msgData_1_, lean_object* v___y_2_, lean_object* v___y_3_, lean_object* v___y_4_, lean_object* v___y_5_){
_start:
{
lean_object* v___x_7_; lean_object* v_env_8_; uint8_t v___x_9_; lean_object* v_env_10_; lean_object* v___x_11_; lean_object* v_toCold_12_; lean_object* v_mctx_13_; lean_object* v_lctx_14_; lean_object* v_options_15_; lean_object* v___x_16_; lean_object* v___x_17_; lean_object* v___x_18_; 
v___x_7_ = lean_st_ref_get(v___y_5_);
v_env_8_ = lean_ctor_get(v___x_7_, 0);
lean_inc_ref(v_env_8_);
lean_dec(v___x_7_);
v___x_9_ = 0;
v_env_10_ = l_Lean_Environment_setRecordingDeps(v_env_8_, v___x_9_);
v___x_11_ = lean_st_ref_get(v___y_3_);
v_toCold_12_ = lean_ctor_get(v___y_4_, 0);
v_mctx_13_ = lean_ctor_get(v___x_11_, 0);
lean_inc_ref(v_mctx_13_);
lean_dec(v___x_11_);
v_lctx_14_ = lean_ctor_get(v___y_2_, 2);
v_options_15_ = lean_ctor_get(v_toCold_12_, 2);
lean_inc_ref(v_options_15_);
lean_inc_ref(v_lctx_14_);
v___x_16_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_16_, 0, v_env_10_);
lean_ctor_set(v___x_16_, 1, v_mctx_13_);
lean_ctor_set(v___x_16_, 2, v_lctx_14_);
lean_ctor_set(v___x_16_, 3, v_options_15_);
v___x_17_ = lean_alloc_ctor(3, 2, 0);
lean_ctor_set(v___x_17_, 0, v___x_16_);
lean_ctor_set(v___x_17_, 1, v_msgData_1_);
v___x_18_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_18_, 0, v___x_17_);
return v___x_18_;
}
}
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_Meta_getStructureName_spec__0_spec__0___boxed(lean_object* v_msgData_19_, lean_object* v___y_20_, lean_object* v___y_21_, lean_object* v___y_22_, lean_object* v___y_23_, lean_object* v___y_24_){
_start:
{
lean_object* v_res_25_; 
v_res_25_ = l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_Meta_getStructureName_spec__0_spec__0(v_msgData_19_, v___y_20_, v___y_21_, v___y_22_, v___y_23_);
lean_dec(v___y_23_);
lean_dec_ref(v___y_22_);
lean_dec(v___y_21_);
lean_dec_ref(v___y_20_);
return v_res_25_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Meta_getStructureName_spec__0___redArg(lean_object* v_msg_26_, lean_object* v___y_27_, lean_object* v___y_28_, lean_object* v___y_29_, lean_object* v___y_30_){
_start:
{
lean_object* v_ref_32_; lean_object* v___x_33_; lean_object* v_a_34_; lean_object* v___x_36_; uint8_t v_isShared_37_; uint8_t v_isSharedCheck_42_; 
v_ref_32_ = lean_ctor_get(v___y_29_, 2);
v___x_33_ = l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_Meta_getStructureName_spec__0_spec__0(v_msg_26_, v___y_27_, v___y_28_, v___y_29_, v___y_30_);
v_a_34_ = lean_ctor_get(v___x_33_, 0);
v_isSharedCheck_42_ = !lean_is_exclusive(v___x_33_);
if (v_isSharedCheck_42_ == 0)
{
v___x_36_ = v___x_33_;
v_isShared_37_ = v_isSharedCheck_42_;
goto v_resetjp_35_;
}
else
{
lean_inc(v_a_34_);
lean_dec(v___x_33_);
v___x_36_ = lean_box(0);
v_isShared_37_ = v_isSharedCheck_42_;
goto v_resetjp_35_;
}
v_resetjp_35_:
{
lean_object* v___x_38_; lean_object* v___x_40_; 
lean_inc(v_ref_32_);
v___x_38_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_38_, 0, v_ref_32_);
lean_ctor_set(v___x_38_, 1, v_a_34_);
if (v_isShared_37_ == 0)
{
lean_ctor_set_tag(v___x_36_, 1);
lean_ctor_set(v___x_36_, 0, v___x_38_);
v___x_40_ = v___x_36_;
goto v_reusejp_39_;
}
else
{
lean_object* v_reuseFailAlloc_41_; 
v_reuseFailAlloc_41_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_41_, 0, v___x_38_);
v___x_40_ = v_reuseFailAlloc_41_;
goto v_reusejp_39_;
}
v_reusejp_39_:
{
return v___x_40_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Meta_getStructureName_spec__0___redArg___boxed(lean_object* v_msg_43_, lean_object* v___y_44_, lean_object* v___y_45_, lean_object* v___y_46_, lean_object* v___y_47_, lean_object* v___y_48_){
_start:
{
lean_object* v_res_49_; 
v_res_49_ = l_Lean_throwError___at___00Lean_Meta_getStructureName_spec__0___redArg(v_msg_43_, v___y_44_, v___y_45_, v___y_46_, v___y_47_);
lean_dec(v___y_47_);
lean_dec_ref(v___y_46_);
lean_dec(v___y_45_);
lean_dec_ref(v___y_44_);
return v_res_49_;
}
}
static lean_object* _init_l_Lean_Meta_getStructureName___closed__1(void){
_start:
{
lean_object* v___x_51_; lean_object* v___x_52_; 
v___x_51_ = ((lean_object*)(l_Lean_Meta_getStructureName___closed__0));
v___x_52_ = l_Lean_stringToMessageData(v___x_51_);
return v___x_52_;
}
}
static lean_object* _init_l_Lean_Meta_getStructureName___closed__3(void){
_start:
{
lean_object* v___x_54_; lean_object* v___x_55_; 
v___x_54_ = ((lean_object*)(l_Lean_Meta_getStructureName___closed__2));
v___x_55_ = l_Lean_stringToMessageData(v___x_54_);
return v___x_55_;
}
}
static lean_object* _init_l_Lean_Meta_getStructureName___closed__5(void){
_start:
{
lean_object* v___x_57_; lean_object* v___x_58_; 
v___x_57_ = ((lean_object*)(l_Lean_Meta_getStructureName___closed__4));
v___x_58_ = l_Lean_stringToMessageData(v___x_57_);
return v___x_58_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_getStructureName(lean_object* v_struct_59_, lean_object* v_a_60_, lean_object* v_a_61_, lean_object* v_a_62_, lean_object* v_a_63_){
_start:
{
lean_object* v___x_65_; 
v___x_65_ = l_Lean_Expr_getAppFn(v_struct_59_);
if (lean_obj_tag(v___x_65_) == 4)
{
lean_object* v_declName_66_; lean_object* v___x_67_; lean_object* v_env_68_; uint8_t v___x_69_; 
v_declName_66_ = lean_ctor_get(v___x_65_, 0);
lean_inc_n(v_declName_66_, 2);
lean_dec_ref_known(v___x_65_, 2);
v___x_67_ = lean_st_ref_get(v_a_63_);
v_env_68_ = lean_ctor_get(v___x_67_, 0);
lean_inc_ref(v_env_68_);
lean_dec(v___x_67_);
v___x_69_ = l_Lean_isStructure(v_env_68_, v_declName_66_);
if (v___x_69_ == 0)
{
lean_object* v___x_70_; lean_object* v___x_71_; lean_object* v___x_72_; lean_object* v___x_73_; lean_object* v___x_74_; lean_object* v___x_75_; lean_object* v_a_76_; lean_object* v___x_78_; uint8_t v_isShared_79_; uint8_t v_isSharedCheck_83_; 
v___x_70_ = lean_obj_once(&l_Lean_Meta_getStructureName___closed__1, &l_Lean_Meta_getStructureName___closed__1_once, _init_l_Lean_Meta_getStructureName___closed__1);
v___x_71_ = l_Lean_MessageData_ofConstName(v_declName_66_, v___x_69_);
v___x_72_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_72_, 0, v___x_70_);
lean_ctor_set(v___x_72_, 1, v___x_71_);
v___x_73_ = lean_obj_once(&l_Lean_Meta_getStructureName___closed__3, &l_Lean_Meta_getStructureName___closed__3_once, _init_l_Lean_Meta_getStructureName___closed__3);
v___x_74_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_74_, 0, v___x_72_);
lean_ctor_set(v___x_74_, 1, v___x_73_);
v___x_75_ = l_Lean_throwError___at___00Lean_Meta_getStructureName_spec__0___redArg(v___x_74_, v_a_60_, v_a_61_, v_a_62_, v_a_63_);
v_a_76_ = lean_ctor_get(v___x_75_, 0);
v_isSharedCheck_83_ = !lean_is_exclusive(v___x_75_);
if (v_isSharedCheck_83_ == 0)
{
v___x_78_ = v___x_75_;
v_isShared_79_ = v_isSharedCheck_83_;
goto v_resetjp_77_;
}
else
{
lean_inc(v_a_76_);
lean_dec(v___x_75_);
v___x_78_ = lean_box(0);
v_isShared_79_ = v_isSharedCheck_83_;
goto v_resetjp_77_;
}
v_resetjp_77_:
{
lean_object* v___x_81_; 
if (v_isShared_79_ == 0)
{
v___x_81_ = v___x_78_;
goto v_reusejp_80_;
}
else
{
lean_object* v_reuseFailAlloc_82_; 
v_reuseFailAlloc_82_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_82_, 0, v_a_76_);
v___x_81_ = v_reuseFailAlloc_82_;
goto v_reusejp_80_;
}
v_reusejp_80_:
{
return v___x_81_;
}
}
}
else
{
lean_object* v___x_84_; 
v___x_84_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_84_, 0, v_declName_66_);
return v___x_84_;
}
}
else
{
lean_object* v___x_85_; lean_object* v___x_86_; 
lean_dec_ref(v___x_65_);
v___x_85_ = lean_obj_once(&l_Lean_Meta_getStructureName___closed__5, &l_Lean_Meta_getStructureName___closed__5_once, _init_l_Lean_Meta_getStructureName___closed__5);
v___x_86_ = l_Lean_throwError___at___00Lean_Meta_getStructureName_spec__0___redArg(v___x_85_, v_a_60_, v_a_61_, v_a_62_, v_a_63_);
return v___x_86_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_getStructureName___boxed(lean_object* v_struct_87_, lean_object* v_a_88_, lean_object* v_a_89_, lean_object* v_a_90_, lean_object* v_a_91_, lean_object* v_a_92_){
_start:
{
lean_object* v_res_93_; 
v_res_93_ = l_Lean_Meta_getStructureName(v_struct_87_, v_a_88_, v_a_89_, v_a_90_, v_a_91_);
lean_dec(v_a_91_);
lean_dec_ref(v_a_90_);
lean_dec(v_a_89_);
lean_dec_ref(v_a_88_);
lean_dec_ref(v_struct_87_);
return v_res_93_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Meta_getStructureName_spec__0(lean_object* v_00_u03b1_94_, lean_object* v_msg_95_, lean_object* v___y_96_, lean_object* v___y_97_, lean_object* v___y_98_, lean_object* v___y_99_){
_start:
{
lean_object* v___x_101_; 
v___x_101_ = l_Lean_throwError___at___00Lean_Meta_getStructureName_spec__0___redArg(v_msg_95_, v___y_96_, v___y_97_, v___y_98_, v___y_99_);
return v___x_101_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Meta_getStructureName_spec__0___boxed(lean_object* v_00_u03b1_102_, lean_object* v_msg_103_, lean_object* v___y_104_, lean_object* v___y_105_, lean_object* v___y_106_, lean_object* v___y_107_, lean_object* v___y_108_){
_start:
{
lean_object* v_res_109_; 
v_res_109_ = l_Lean_throwError___at___00Lean_Meta_getStructureName_spec__0(v_00_u03b1_102_, v_msg_103_, v___y_104_, v___y_105_, v___y_106_, v___y_107_);
lean_dec(v___y_107_);
lean_dec_ref(v___y_106_);
lean_dec(v___y_105_);
lean_dec_ref(v___y_104_);
return v_res_109_;
}
}
static lean_object* _init_l_Lean_PersistentHashMap_empty___at___00Lean_Meta_mkProjections_spec__5___redArg___closed__0(void){
_start:
{
lean_object* v___x_110_; 
v___x_110_ = l_Lean_PersistentHashMap_mkEmptyEntriesArray___redArg();
return v___x_110_;
}
}
static lean_object* _init_l_Lean_PersistentHashMap_empty___at___00Lean_Meta_mkProjections_spec__5___redArg___closed__1(void){
_start:
{
lean_object* v___x_111_; lean_object* v___x_112_; 
v___x_111_ = lean_obj_once(&l_Lean_PersistentHashMap_empty___at___00Lean_Meta_mkProjections_spec__5___redArg___closed__0, &l_Lean_PersistentHashMap_empty___at___00Lean_Meta_mkProjections_spec__5___redArg___closed__0_once, _init_l_Lean_PersistentHashMap_empty___at___00Lean_Meta_mkProjections_spec__5___redArg___closed__0);
v___x_112_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_112_, 0, v___x_111_);
return v___x_112_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_Meta_mkProjections_spec__5___redArg(){
_start:
{
lean_object* v___x_114_; 
v___x_114_ = lean_obj_once(&l_Lean_PersistentHashMap_empty___at___00Lean_Meta_mkProjections_spec__5___redArg___closed__1, &l_Lean_PersistentHashMap_empty___at___00Lean_Meta_mkProjections_spec__5___redArg___closed__1_once, _init_l_Lean_PersistentHashMap_empty___at___00Lean_Meta_mkProjections_spec__5___redArg___closed__1);
return v___x_114_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_Meta_mkProjections_spec__5___redArg___boxed(lean_object* v___dummy_115_){
_start:
{
lean_object* v_res_116_; 
v_res_116_ = l_Lean_PersistentHashMap_empty___at___00Lean_Meta_mkProjections_spec__5___redArg();
return v_res_116_;
}
}
static lean_object* _init_l_Lean_PersistentHashMap_empty___at___00Lean_Meta_mkProjections_spec__5___closed__0(void){
_start:
{
lean_object* v___x_117_; 
v___x_117_ = l_Lean_PersistentHashMap_empty___at___00Lean_Meta_mkProjections_spec__5___redArg();
return v___x_117_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_Meta_mkProjections_spec__5(lean_object* v_00_u03b2_118_){
_start:
{
lean_object* v___x_119_; 
v___x_119_ = lean_obj_once(&l_Lean_PersistentHashMap_empty___at___00Lean_Meta_mkProjections_spec__5___closed__0, &l_Lean_PersistentHashMap_empty___at___00Lean_Meta_mkProjections_spec__5___closed__0_once, _init_l_Lean_PersistentHashMap_empty___at___00Lean_Meta_mkProjections_spec__5___closed__0);
return v___x_119_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkDefinitionValInferringUnsafe___at___00Lean_Meta_mkProjections_spec__6___redArg(lean_object* v_name_120_, lean_object* v_levelParams_121_, lean_object* v_type_122_, lean_object* v_value_123_, lean_object* v_hints_124_, lean_object* v___y_125_){
_start:
{
lean_object* v___x_127_; uint8_t v___y_129_; lean_object* v_env_137_; uint8_t v___x_138_; 
v___x_127_ = lean_st_ref_get(v___y_125_);
v_env_137_ = lean_ctor_get(v___x_127_, 0);
lean_inc_ref_n(v_env_137_, 2);
lean_dec(v___x_127_);
v___x_138_ = l_Lean_Environment_hasUnsafe(v_env_137_, v_type_122_);
if (v___x_138_ == 0)
{
uint8_t v___x_139_; 
v___x_139_ = l_Lean_Environment_hasUnsafe(v_env_137_, v_value_123_);
if (v___x_139_ == 0)
{
uint8_t v___x_140_; 
v___x_140_ = 1;
v___y_129_ = v___x_140_;
goto v___jp_128_;
}
else
{
goto v___jp_135_;
}
}
else
{
lean_dec_ref(v_env_137_);
goto v___jp_135_;
}
v___jp_128_:
{
lean_object* v___x_130_; lean_object* v___x_131_; lean_object* v___x_132_; lean_object* v___x_133_; lean_object* v___x_134_; 
lean_inc(v_name_120_);
v___x_130_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_130_, 0, v_name_120_);
lean_ctor_set(v___x_130_, 1, v_levelParams_121_);
lean_ctor_set(v___x_130_, 2, v_type_122_);
v___x_131_ = lean_box(0);
v___x_132_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_132_, 0, v_name_120_);
lean_ctor_set(v___x_132_, 1, v___x_131_);
v___x_133_ = lean_alloc_ctor(0, 4, 1);
lean_ctor_set(v___x_133_, 0, v___x_130_);
lean_ctor_set(v___x_133_, 1, v_value_123_);
lean_ctor_set(v___x_133_, 2, v_hints_124_);
lean_ctor_set(v___x_133_, 3, v___x_132_);
lean_ctor_set_uint8(v___x_133_, sizeof(void*)*4, v___y_129_);
v___x_134_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_134_, 0, v___x_133_);
return v___x_134_;
}
v___jp_135_:
{
uint8_t v___x_136_; 
v___x_136_ = 0;
v___y_129_ = v___x_136_;
goto v___jp_128_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_mkDefinitionValInferringUnsafe___at___00Lean_Meta_mkProjections_spec__6___redArg___boxed(lean_object* v_name_141_, lean_object* v_levelParams_142_, lean_object* v_type_143_, lean_object* v_value_144_, lean_object* v_hints_145_, lean_object* v___y_146_, lean_object* v___y_147_){
_start:
{
lean_object* v_res_148_; 
v_res_148_ = l_Lean_mkDefinitionValInferringUnsafe___at___00Lean_Meta_mkProjections_spec__6___redArg(v_name_141_, v_levelParams_142_, v_type_143_, v_value_144_, v_hints_145_, v___y_146_);
lean_dec(v___y_146_);
return v_res_148_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkDefinitionValInferringUnsafe___at___00Lean_Meta_mkProjections_spec__6(lean_object* v_name_149_, lean_object* v_levelParams_150_, lean_object* v_type_151_, lean_object* v_value_152_, lean_object* v_hints_153_, lean_object* v___y_154_, lean_object* v___y_155_, lean_object* v___y_156_, lean_object* v___y_157_){
_start:
{
lean_object* v___x_159_; 
v___x_159_ = l_Lean_mkDefinitionValInferringUnsafe___at___00Lean_Meta_mkProjections_spec__6___redArg(v_name_149_, v_levelParams_150_, v_type_151_, v_value_152_, v_hints_153_, v___y_157_);
return v___x_159_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkDefinitionValInferringUnsafe___at___00Lean_Meta_mkProjections_spec__6___boxed(lean_object* v_name_160_, lean_object* v_levelParams_161_, lean_object* v_type_162_, lean_object* v_value_163_, lean_object* v_hints_164_, lean_object* v___y_165_, lean_object* v___y_166_, lean_object* v___y_167_, lean_object* v___y_168_, lean_object* v___y_169_){
_start:
{
lean_object* v_res_170_; 
v_res_170_ = l_Lean_mkDefinitionValInferringUnsafe___at___00Lean_Meta_mkProjections_spec__6(v_name_160_, v_levelParams_161_, v_type_162_, v_value_163_, v_hints_164_, v___y_165_, v___y_166_, v___y_167_, v___y_168_);
lean_dec(v___y_168_);
lean_dec_ref(v___y_167_);
lean_dec(v___y_166_);
lean_dec_ref(v___y_165_);
return v_res_170_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00Lean_Meta_mkProjections_spec__11___redArg___lam__0(lean_object* v_k_171_, lean_object* v_b_172_, lean_object* v___y_173_, lean_object* v___y_174_, lean_object* v___y_175_, lean_object* v___y_176_){
_start:
{
lean_object* v___x_178_; 
lean_inc(v___y_176_);
lean_inc_ref(v___y_175_);
lean_inc(v___y_174_);
lean_inc_ref(v___y_173_);
v___x_178_ = lean_apply_6(v_k_171_, v_b_172_, v___y_173_, v___y_174_, v___y_175_, v___y_176_, lean_box(0));
return v___x_178_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00Lean_Meta_mkProjections_spec__11___redArg___lam__0___boxed(lean_object* v_k_179_, lean_object* v_b_180_, lean_object* v___y_181_, lean_object* v___y_182_, lean_object* v___y_183_, lean_object* v___y_184_, lean_object* v___y_185_){
_start:
{
lean_object* v_res_186_; 
v_res_186_ = l_Lean_Meta_withLocalDecl___at___00Lean_Meta_mkProjections_spec__11___redArg___lam__0(v_k_179_, v_b_180_, v___y_181_, v___y_182_, v___y_183_, v___y_184_);
lean_dec(v___y_184_);
lean_dec_ref(v___y_183_);
lean_dec(v___y_182_);
lean_dec_ref(v___y_181_);
return v_res_186_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00Lean_Meta_mkProjections_spec__11___redArg(lean_object* v_name_187_, uint8_t v_bi_188_, lean_object* v_type_189_, lean_object* v_k_190_, uint8_t v_kind_191_, lean_object* v___y_192_, lean_object* v___y_193_, lean_object* v___y_194_, lean_object* v___y_195_){
_start:
{
lean_object* v___f_197_; lean_object* v___x_198_; 
v___f_197_ = lean_alloc_closure((void*)(l_Lean_Meta_withLocalDecl___at___00Lean_Meta_mkProjections_spec__11___redArg___lam__0___boxed), 7, 1);
lean_closure_set(v___f_197_, 0, v_k_190_);
v___x_198_ = l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalDeclImp(lean_box(0), v_name_187_, v_bi_188_, v_type_189_, v___f_197_, v_kind_191_, v___y_192_, v___y_193_, v___y_194_, v___y_195_);
if (lean_obj_tag(v___x_198_) == 0)
{
lean_object* v_a_199_; lean_object* v___x_201_; uint8_t v_isShared_202_; uint8_t v_isSharedCheck_206_; 
v_a_199_ = lean_ctor_get(v___x_198_, 0);
v_isSharedCheck_206_ = !lean_is_exclusive(v___x_198_);
if (v_isSharedCheck_206_ == 0)
{
v___x_201_ = v___x_198_;
v_isShared_202_ = v_isSharedCheck_206_;
goto v_resetjp_200_;
}
else
{
lean_inc(v_a_199_);
lean_dec(v___x_198_);
v___x_201_ = lean_box(0);
v_isShared_202_ = v_isSharedCheck_206_;
goto v_resetjp_200_;
}
v_resetjp_200_:
{
lean_object* v___x_204_; 
if (v_isShared_202_ == 0)
{
v___x_204_ = v___x_201_;
goto v_reusejp_203_;
}
else
{
lean_object* v_reuseFailAlloc_205_; 
v_reuseFailAlloc_205_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_205_, 0, v_a_199_);
v___x_204_ = v_reuseFailAlloc_205_;
goto v_reusejp_203_;
}
v_reusejp_203_:
{
return v___x_204_;
}
}
}
else
{
lean_object* v_a_207_; lean_object* v___x_209_; uint8_t v_isShared_210_; uint8_t v_isSharedCheck_214_; 
v_a_207_ = lean_ctor_get(v___x_198_, 0);
v_isSharedCheck_214_ = !lean_is_exclusive(v___x_198_);
if (v_isSharedCheck_214_ == 0)
{
v___x_209_ = v___x_198_;
v_isShared_210_ = v_isSharedCheck_214_;
goto v_resetjp_208_;
}
else
{
lean_inc(v_a_207_);
lean_dec(v___x_198_);
v___x_209_ = lean_box(0);
v_isShared_210_ = v_isSharedCheck_214_;
goto v_resetjp_208_;
}
v_resetjp_208_:
{
lean_object* v___x_212_; 
if (v_isShared_210_ == 0)
{
v___x_212_ = v___x_209_;
goto v_reusejp_211_;
}
else
{
lean_object* v_reuseFailAlloc_213_; 
v_reuseFailAlloc_213_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_213_, 0, v_a_207_);
v___x_212_ = v_reuseFailAlloc_213_;
goto v_reusejp_211_;
}
v_reusejp_211_:
{
return v___x_212_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00Lean_Meta_mkProjections_spec__11___redArg___boxed(lean_object* v_name_215_, lean_object* v_bi_216_, lean_object* v_type_217_, lean_object* v_k_218_, lean_object* v_kind_219_, lean_object* v___y_220_, lean_object* v___y_221_, lean_object* v___y_222_, lean_object* v___y_223_, lean_object* v___y_224_){
_start:
{
uint8_t v_bi_boxed_225_; uint8_t v_kind_boxed_226_; lean_object* v_res_227_; 
v_bi_boxed_225_ = lean_unbox(v_bi_216_);
v_kind_boxed_226_ = lean_unbox(v_kind_219_);
v_res_227_ = l_Lean_Meta_withLocalDecl___at___00Lean_Meta_mkProjections_spec__11___redArg(v_name_215_, v_bi_boxed_225_, v_type_217_, v_k_218_, v_kind_boxed_226_, v___y_220_, v___y_221_, v___y_222_, v___y_223_);
lean_dec(v___y_223_);
lean_dec_ref(v___y_222_);
lean_dec(v___y_221_);
lean_dec_ref(v___y_220_);
return v_res_227_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00Lean_Meta_mkProjections_spec__11(lean_object* v_00_u03b1_228_, lean_object* v_name_229_, uint8_t v_bi_230_, lean_object* v_type_231_, lean_object* v_k_232_, uint8_t v_kind_233_, lean_object* v___y_234_, lean_object* v___y_235_, lean_object* v___y_236_, lean_object* v___y_237_){
_start:
{
lean_object* v___x_239_; 
v___x_239_ = l_Lean_Meta_withLocalDecl___at___00Lean_Meta_mkProjections_spec__11___redArg(v_name_229_, v_bi_230_, v_type_231_, v_k_232_, v_kind_233_, v___y_234_, v___y_235_, v___y_236_, v___y_237_);
return v___x_239_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00Lean_Meta_mkProjections_spec__11___boxed(lean_object* v_00_u03b1_240_, lean_object* v_name_241_, lean_object* v_bi_242_, lean_object* v_type_243_, lean_object* v_k_244_, lean_object* v_kind_245_, lean_object* v___y_246_, lean_object* v___y_247_, lean_object* v___y_248_, lean_object* v___y_249_, lean_object* v___y_250_){
_start:
{
uint8_t v_bi_boxed_251_; uint8_t v_kind_boxed_252_; lean_object* v_res_253_; 
v_bi_boxed_251_ = lean_unbox(v_bi_242_);
v_kind_boxed_252_ = lean_unbox(v_kind_245_);
v_res_253_ = l_Lean_Meta_withLocalDecl___at___00Lean_Meta_mkProjections_spec__11(v_00_u03b1_240_, v_name_241_, v_bi_boxed_251_, v_type_243_, v_k_244_, v_kind_boxed_252_, v___y_246_, v___y_247_, v___y_248_, v___y_249_);
lean_dec(v___y_249_);
lean_dec_ref(v___y_248_);
lean_dec(v___y_247_);
lean_dec_ref(v___y_246_);
return v_res_253_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_forallBoundedTelescope___at___00Lean_Meta_mkProjections_spec__12___redArg___lam__0(lean_object* v_k_254_, lean_object* v_b_255_, lean_object* v_c_256_, lean_object* v___y_257_, lean_object* v___y_258_, lean_object* v___y_259_, lean_object* v___y_260_){
_start:
{
lean_object* v___x_262_; 
lean_inc(v___y_260_);
lean_inc_ref(v___y_259_);
lean_inc(v___y_258_);
lean_inc_ref(v___y_257_);
v___x_262_ = lean_apply_7(v_k_254_, v_b_255_, v_c_256_, v___y_257_, v___y_258_, v___y_259_, v___y_260_, lean_box(0));
return v___x_262_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_forallBoundedTelescope___at___00Lean_Meta_mkProjections_spec__12___redArg___lam__0___boxed(lean_object* v_k_263_, lean_object* v_b_264_, lean_object* v_c_265_, lean_object* v___y_266_, lean_object* v___y_267_, lean_object* v___y_268_, lean_object* v___y_269_, lean_object* v___y_270_){
_start:
{
lean_object* v_res_271_; 
v_res_271_ = l_Lean_Meta_forallBoundedTelescope___at___00Lean_Meta_mkProjections_spec__12___redArg___lam__0(v_k_263_, v_b_264_, v_c_265_, v___y_266_, v___y_267_, v___y_268_, v___y_269_);
lean_dec(v___y_269_);
lean_dec_ref(v___y_268_);
lean_dec(v___y_267_);
lean_dec_ref(v___y_266_);
return v_res_271_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_forallBoundedTelescope___at___00Lean_Meta_mkProjections_spec__12___redArg(lean_object* v_type_272_, lean_object* v_maxFVars_x3f_273_, lean_object* v_k_274_, uint8_t v_cleanupAnnotations_275_, uint8_t v_whnfType_276_, lean_object* v___y_277_, lean_object* v___y_278_, lean_object* v___y_279_, lean_object* v___y_280_){
_start:
{
lean_object* v___f_282_; lean_object* v___x_283_; 
v___f_282_ = lean_alloc_closure((void*)(l_Lean_Meta_forallBoundedTelescope___at___00Lean_Meta_mkProjections_spec__12___redArg___lam__0___boxed), 8, 1);
lean_closure_set(v___f_282_, 0, v_k_274_);
v___x_283_ = l___private_Lean_Meta_Basic_0__Lean_Meta_forallTelescopeReducingAux(lean_box(0), v_type_272_, v_maxFVars_x3f_273_, v___f_282_, v_cleanupAnnotations_275_, v_whnfType_276_, v___y_277_, v___y_278_, v___y_279_, v___y_280_);
if (lean_obj_tag(v___x_283_) == 0)
{
lean_object* v_a_284_; lean_object* v___x_286_; uint8_t v_isShared_287_; uint8_t v_isSharedCheck_291_; 
v_a_284_ = lean_ctor_get(v___x_283_, 0);
v_isSharedCheck_291_ = !lean_is_exclusive(v___x_283_);
if (v_isSharedCheck_291_ == 0)
{
v___x_286_ = v___x_283_;
v_isShared_287_ = v_isSharedCheck_291_;
goto v_resetjp_285_;
}
else
{
lean_inc(v_a_284_);
lean_dec(v___x_283_);
v___x_286_ = lean_box(0);
v_isShared_287_ = v_isSharedCheck_291_;
goto v_resetjp_285_;
}
v_resetjp_285_:
{
lean_object* v___x_289_; 
if (v_isShared_287_ == 0)
{
v___x_289_ = v___x_286_;
goto v_reusejp_288_;
}
else
{
lean_object* v_reuseFailAlloc_290_; 
v_reuseFailAlloc_290_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_290_, 0, v_a_284_);
v___x_289_ = v_reuseFailAlloc_290_;
goto v_reusejp_288_;
}
v_reusejp_288_:
{
return v___x_289_;
}
}
}
else
{
lean_object* v_a_292_; lean_object* v___x_294_; uint8_t v_isShared_295_; uint8_t v_isSharedCheck_299_; 
v_a_292_ = lean_ctor_get(v___x_283_, 0);
v_isSharedCheck_299_ = !lean_is_exclusive(v___x_283_);
if (v_isSharedCheck_299_ == 0)
{
v___x_294_ = v___x_283_;
v_isShared_295_ = v_isSharedCheck_299_;
goto v_resetjp_293_;
}
else
{
lean_inc(v_a_292_);
lean_dec(v___x_283_);
v___x_294_ = lean_box(0);
v_isShared_295_ = v_isSharedCheck_299_;
goto v_resetjp_293_;
}
v_resetjp_293_:
{
lean_object* v___x_297_; 
if (v_isShared_295_ == 0)
{
v___x_297_ = v___x_294_;
goto v_reusejp_296_;
}
else
{
lean_object* v_reuseFailAlloc_298_; 
v_reuseFailAlloc_298_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_298_, 0, v_a_292_);
v___x_297_ = v_reuseFailAlloc_298_;
goto v_reusejp_296_;
}
v_reusejp_296_:
{
return v___x_297_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_forallBoundedTelescope___at___00Lean_Meta_mkProjections_spec__12___redArg___boxed(lean_object* v_type_300_, lean_object* v_maxFVars_x3f_301_, lean_object* v_k_302_, lean_object* v_cleanupAnnotations_303_, lean_object* v_whnfType_304_, lean_object* v___y_305_, lean_object* v___y_306_, lean_object* v___y_307_, lean_object* v___y_308_, lean_object* v___y_309_){
_start:
{
uint8_t v_cleanupAnnotations_boxed_310_; uint8_t v_whnfType_boxed_311_; lean_object* v_res_312_; 
v_cleanupAnnotations_boxed_310_ = lean_unbox(v_cleanupAnnotations_303_);
v_whnfType_boxed_311_ = lean_unbox(v_whnfType_304_);
v_res_312_ = l_Lean_Meta_forallBoundedTelescope___at___00Lean_Meta_mkProjections_spec__12___redArg(v_type_300_, v_maxFVars_x3f_301_, v_k_302_, v_cleanupAnnotations_boxed_310_, v_whnfType_boxed_311_, v___y_305_, v___y_306_, v___y_307_, v___y_308_);
lean_dec(v___y_308_);
lean_dec_ref(v___y_307_);
lean_dec(v___y_306_);
lean_dec_ref(v___y_305_);
return v_res_312_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_forallBoundedTelescope___at___00Lean_Meta_mkProjections_spec__12(lean_object* v_00_u03b1_313_, lean_object* v_type_314_, lean_object* v_maxFVars_x3f_315_, lean_object* v_k_316_, uint8_t v_cleanupAnnotations_317_, uint8_t v_whnfType_318_, lean_object* v___y_319_, lean_object* v___y_320_, lean_object* v___y_321_, lean_object* v___y_322_){
_start:
{
lean_object* v___x_324_; 
v___x_324_ = l_Lean_Meta_forallBoundedTelescope___at___00Lean_Meta_mkProjections_spec__12___redArg(v_type_314_, v_maxFVars_x3f_315_, v_k_316_, v_cleanupAnnotations_317_, v_whnfType_318_, v___y_319_, v___y_320_, v___y_321_, v___y_322_);
return v___x_324_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_forallBoundedTelescope___at___00Lean_Meta_mkProjections_spec__12___boxed(lean_object* v_00_u03b1_325_, lean_object* v_type_326_, lean_object* v_maxFVars_x3f_327_, lean_object* v_k_328_, lean_object* v_cleanupAnnotations_329_, lean_object* v_whnfType_330_, lean_object* v___y_331_, lean_object* v___y_332_, lean_object* v___y_333_, lean_object* v___y_334_, lean_object* v___y_335_){
_start:
{
uint8_t v_cleanupAnnotations_boxed_336_; uint8_t v_whnfType_boxed_337_; lean_object* v_res_338_; 
v_cleanupAnnotations_boxed_336_ = lean_unbox(v_cleanupAnnotations_329_);
v_whnfType_boxed_337_ = lean_unbox(v_whnfType_330_);
v_res_338_ = l_Lean_Meta_forallBoundedTelescope___at___00Lean_Meta_mkProjections_spec__12(v_00_u03b1_325_, v_type_326_, v_maxFVars_x3f_327_, v_k_328_, v_cleanupAnnotations_boxed_336_, v_whnfType_boxed_337_, v___y_331_, v___y_332_, v___y_333_, v___y_334_);
lean_dec(v___y_334_);
lean_dec_ref(v___y_333_);
lean_dec(v___y_332_);
lean_dec_ref(v___y_331_);
return v_res_338_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLCtx___at___00Lean_Meta_mkProjections_spec__13___redArg(lean_object* v_lctx_339_, lean_object* v_localInsts_340_, lean_object* v_x_341_, lean_object* v___y_342_, lean_object* v___y_343_, lean_object* v___y_344_, lean_object* v___y_345_){
_start:
{
lean_object* v___x_347_; 
v___x_347_ = l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalContextImp(lean_box(0), v_lctx_339_, v_localInsts_340_, v_x_341_, v___y_342_, v___y_343_, v___y_344_, v___y_345_);
if (lean_obj_tag(v___x_347_) == 0)
{
lean_object* v_a_348_; lean_object* v___x_350_; uint8_t v_isShared_351_; uint8_t v_isSharedCheck_355_; 
v_a_348_ = lean_ctor_get(v___x_347_, 0);
v_isSharedCheck_355_ = !lean_is_exclusive(v___x_347_);
if (v_isSharedCheck_355_ == 0)
{
v___x_350_ = v___x_347_;
v_isShared_351_ = v_isSharedCheck_355_;
goto v_resetjp_349_;
}
else
{
lean_inc(v_a_348_);
lean_dec(v___x_347_);
v___x_350_ = lean_box(0);
v_isShared_351_ = v_isSharedCheck_355_;
goto v_resetjp_349_;
}
v_resetjp_349_:
{
lean_object* v___x_353_; 
if (v_isShared_351_ == 0)
{
v___x_353_ = v___x_350_;
goto v_reusejp_352_;
}
else
{
lean_object* v_reuseFailAlloc_354_; 
v_reuseFailAlloc_354_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_354_, 0, v_a_348_);
v___x_353_ = v_reuseFailAlloc_354_;
goto v_reusejp_352_;
}
v_reusejp_352_:
{
return v___x_353_;
}
}
}
else
{
lean_object* v_a_356_; lean_object* v___x_358_; uint8_t v_isShared_359_; uint8_t v_isSharedCheck_363_; 
v_a_356_ = lean_ctor_get(v___x_347_, 0);
v_isSharedCheck_363_ = !lean_is_exclusive(v___x_347_);
if (v_isSharedCheck_363_ == 0)
{
v___x_358_ = v___x_347_;
v_isShared_359_ = v_isSharedCheck_363_;
goto v_resetjp_357_;
}
else
{
lean_inc(v_a_356_);
lean_dec(v___x_347_);
v___x_358_ = lean_box(0);
v_isShared_359_ = v_isSharedCheck_363_;
goto v_resetjp_357_;
}
v_resetjp_357_:
{
lean_object* v___x_361_; 
if (v_isShared_359_ == 0)
{
v___x_361_ = v___x_358_;
goto v_reusejp_360_;
}
else
{
lean_object* v_reuseFailAlloc_362_; 
v_reuseFailAlloc_362_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_362_, 0, v_a_356_);
v___x_361_ = v_reuseFailAlloc_362_;
goto v_reusejp_360_;
}
v_reusejp_360_:
{
return v___x_361_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLCtx___at___00Lean_Meta_mkProjections_spec__13___redArg___boxed(lean_object* v_lctx_364_, lean_object* v_localInsts_365_, lean_object* v_x_366_, lean_object* v___y_367_, lean_object* v___y_368_, lean_object* v___y_369_, lean_object* v___y_370_, lean_object* v___y_371_){
_start:
{
lean_object* v_res_372_; 
v_res_372_ = l_Lean_Meta_withLCtx___at___00Lean_Meta_mkProjections_spec__13___redArg(v_lctx_364_, v_localInsts_365_, v_x_366_, v___y_367_, v___y_368_, v___y_369_, v___y_370_);
lean_dec(v___y_370_);
lean_dec_ref(v___y_369_);
lean_dec(v___y_368_);
lean_dec_ref(v___y_367_);
return v_res_372_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLCtx___at___00Lean_Meta_mkProjections_spec__13(lean_object* v_00_u03b1_373_, lean_object* v_lctx_374_, lean_object* v_localInsts_375_, lean_object* v_x_376_, lean_object* v___y_377_, lean_object* v___y_378_, lean_object* v___y_379_, lean_object* v___y_380_){
_start:
{
lean_object* v___x_382_; 
v___x_382_ = l_Lean_Meta_withLCtx___at___00Lean_Meta_mkProjections_spec__13___redArg(v_lctx_374_, v_localInsts_375_, v_x_376_, v___y_377_, v___y_378_, v___y_379_, v___y_380_);
return v___x_382_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLCtx___at___00Lean_Meta_mkProjections_spec__13___boxed(lean_object* v_00_u03b1_383_, lean_object* v_lctx_384_, lean_object* v_localInsts_385_, lean_object* v_x_386_, lean_object* v___y_387_, lean_object* v___y_388_, lean_object* v___y_389_, lean_object* v___y_390_, lean_object* v___y_391_){
_start:
{
lean_object* v_res_392_; 
v_res_392_ = l_Lean_Meta_withLCtx___at___00Lean_Meta_mkProjections_spec__13(v_00_u03b1_383_, v_lctx_384_, v_localInsts_385_, v_x_386_, v___y_387_, v___y_388_, v___y_389_, v___y_390_);
lean_dec(v___y_390_);
lean_dec_ref(v___y_389_);
lean_dec(v___y_388_);
lean_dec_ref(v___y_387_);
return v_res_392_;
}
}
LEAN_EXPORT lean_object* l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_mkProjections_spec__9_spec__12___redArg___lam__0(lean_object* v___y_393_, uint8_t v_isExporting_394_, lean_object* v___x_395_, lean_object* v___y_396_, lean_object* v___x_397_, lean_object* v_a_x3f_398_){
_start:
{
lean_object* v___x_400_; lean_object* v_env_401_; lean_object* v_nextMacroScope_402_; lean_object* v_ngen_403_; lean_object* v_auxDeclNGen_404_; lean_object* v_traceState_405_; lean_object* v_recordedDeps_406_; lean_object* v_messages_407_; lean_object* v_infoState_408_; lean_object* v_snapshotTasks_409_; lean_object* v___x_411_; uint8_t v_isShared_412_; uint8_t v_isSharedCheck_434_; 
v___x_400_ = lean_st_ref_take(v___y_393_);
v_env_401_ = lean_ctor_get(v___x_400_, 0);
v_nextMacroScope_402_ = lean_ctor_get(v___x_400_, 1);
v_ngen_403_ = lean_ctor_get(v___x_400_, 2);
v_auxDeclNGen_404_ = lean_ctor_get(v___x_400_, 3);
v_traceState_405_ = lean_ctor_get(v___x_400_, 4);
v_recordedDeps_406_ = lean_ctor_get(v___x_400_, 6);
v_messages_407_ = lean_ctor_get(v___x_400_, 7);
v_infoState_408_ = lean_ctor_get(v___x_400_, 8);
v_snapshotTasks_409_ = lean_ctor_get(v___x_400_, 9);
v_isSharedCheck_434_ = !lean_is_exclusive(v___x_400_);
if (v_isSharedCheck_434_ == 0)
{
lean_object* v_unused_435_; 
v_unused_435_ = lean_ctor_get(v___x_400_, 5);
lean_dec(v_unused_435_);
v___x_411_ = v___x_400_;
v_isShared_412_ = v_isSharedCheck_434_;
goto v_resetjp_410_;
}
else
{
lean_inc(v_snapshotTasks_409_);
lean_inc(v_infoState_408_);
lean_inc(v_messages_407_);
lean_inc(v_recordedDeps_406_);
lean_inc(v_traceState_405_);
lean_inc(v_auxDeclNGen_404_);
lean_inc(v_ngen_403_);
lean_inc(v_nextMacroScope_402_);
lean_inc(v_env_401_);
lean_dec(v___x_400_);
v___x_411_ = lean_box(0);
v_isShared_412_ = v_isSharedCheck_434_;
goto v_resetjp_410_;
}
v_resetjp_410_:
{
lean_object* v___x_413_; lean_object* v___x_415_; 
v___x_413_ = l_Lean_Environment_setExporting(v_env_401_, v_isExporting_394_);
if (v_isShared_412_ == 0)
{
lean_ctor_set(v___x_411_, 5, v___x_395_);
lean_ctor_set(v___x_411_, 0, v___x_413_);
v___x_415_ = v___x_411_;
goto v_reusejp_414_;
}
else
{
lean_object* v_reuseFailAlloc_433_; 
v_reuseFailAlloc_433_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_433_, 0, v___x_413_);
lean_ctor_set(v_reuseFailAlloc_433_, 1, v_nextMacroScope_402_);
lean_ctor_set(v_reuseFailAlloc_433_, 2, v_ngen_403_);
lean_ctor_set(v_reuseFailAlloc_433_, 3, v_auxDeclNGen_404_);
lean_ctor_set(v_reuseFailAlloc_433_, 4, v_traceState_405_);
lean_ctor_set(v_reuseFailAlloc_433_, 5, v___x_395_);
lean_ctor_set(v_reuseFailAlloc_433_, 6, v_recordedDeps_406_);
lean_ctor_set(v_reuseFailAlloc_433_, 7, v_messages_407_);
lean_ctor_set(v_reuseFailAlloc_433_, 8, v_infoState_408_);
lean_ctor_set(v_reuseFailAlloc_433_, 9, v_snapshotTasks_409_);
v___x_415_ = v_reuseFailAlloc_433_;
goto v_reusejp_414_;
}
v_reusejp_414_:
{
lean_object* v___x_416_; lean_object* v___x_417_; lean_object* v_mctx_418_; lean_object* v_zetaDeltaFVarIds_419_; lean_object* v_postponed_420_; lean_object* v_diag_421_; lean_object* v___x_423_; uint8_t v_isShared_424_; uint8_t v_isSharedCheck_431_; 
v___x_416_ = lean_st_ref_put(v___y_393_, v___x_415_);
v___x_417_ = lean_st_ref_take(v___y_396_);
v_mctx_418_ = lean_ctor_get(v___x_417_, 0);
v_zetaDeltaFVarIds_419_ = lean_ctor_get(v___x_417_, 2);
v_postponed_420_ = lean_ctor_get(v___x_417_, 3);
v_diag_421_ = lean_ctor_get(v___x_417_, 4);
v_isSharedCheck_431_ = !lean_is_exclusive(v___x_417_);
if (v_isSharedCheck_431_ == 0)
{
lean_object* v_unused_432_; 
v_unused_432_ = lean_ctor_get(v___x_417_, 1);
lean_dec(v_unused_432_);
v___x_423_ = v___x_417_;
v_isShared_424_ = v_isSharedCheck_431_;
goto v_resetjp_422_;
}
else
{
lean_inc(v_diag_421_);
lean_inc(v_postponed_420_);
lean_inc(v_zetaDeltaFVarIds_419_);
lean_inc(v_mctx_418_);
lean_dec(v___x_417_);
v___x_423_ = lean_box(0);
v_isShared_424_ = v_isSharedCheck_431_;
goto v_resetjp_422_;
}
v_resetjp_422_:
{
lean_object* v___x_425_; lean_object* v___x_427_; 
v___x_425_ = lean_box(0);
if (v_isShared_424_ == 0)
{
lean_ctor_set(v___x_423_, 1, v___x_397_);
v___x_427_ = v___x_423_;
goto v_reusejp_426_;
}
else
{
lean_object* v_reuseFailAlloc_430_; 
v_reuseFailAlloc_430_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_430_, 0, v_mctx_418_);
lean_ctor_set(v_reuseFailAlloc_430_, 1, v___x_397_);
lean_ctor_set(v_reuseFailAlloc_430_, 2, v_zetaDeltaFVarIds_419_);
lean_ctor_set(v_reuseFailAlloc_430_, 3, v_postponed_420_);
lean_ctor_set(v_reuseFailAlloc_430_, 4, v_diag_421_);
v___x_427_ = v_reuseFailAlloc_430_;
goto v_reusejp_426_;
}
v_reusejp_426_:
{
lean_object* v___x_428_; lean_object* v___x_429_; 
v___x_428_ = lean_st_ref_put(v___y_396_, v___x_427_);
v___x_429_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_429_, 0, v___x_425_);
return v___x_429_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_mkProjections_spec__9_spec__12___redArg___lam__0___boxed(lean_object* v___y_436_, lean_object* v_isExporting_437_, lean_object* v___x_438_, lean_object* v___y_439_, lean_object* v___x_440_, lean_object* v_a_x3f_441_, lean_object* v___y_442_){
_start:
{
uint8_t v_isExporting_boxed_443_; lean_object* v_res_444_; 
v_isExporting_boxed_443_ = lean_unbox(v_isExporting_437_);
v_res_444_ = l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_mkProjections_spec__9_spec__12___redArg___lam__0(v___y_436_, v_isExporting_boxed_443_, v___x_438_, v___y_439_, v___x_440_, v_a_x3f_441_);
lean_dec(v_a_x3f_441_);
lean_dec(v___y_439_);
lean_dec(v___y_436_);
return v_res_444_;
}
}
static lean_object* _init_l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_Meta_mkProjections_spec__4_spec__5___redArg___closed__0(void){
_start:
{
lean_object* v___x_445_; lean_object* v___x_446_; 
v___x_445_ = lean_obj_once(&l_Lean_PersistentHashMap_empty___at___00Lean_Meta_mkProjections_spec__5___redArg___closed__0, &l_Lean_PersistentHashMap_empty___at___00Lean_Meta_mkProjections_spec__5___redArg___closed__0_once, _init_l_Lean_PersistentHashMap_empty___at___00Lean_Meta_mkProjections_spec__5___redArg___closed__0);
v___x_446_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_446_, 0, v___x_445_);
return v___x_446_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_Meta_mkProjections_spec__4_spec__5___redArg(){
_start:
{
lean_object* v___x_448_; 
v___x_448_ = lean_obj_once(&l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_Meta_mkProjections_spec__4_spec__5___redArg___closed__0, &l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_Meta_mkProjections_spec__4_spec__5___redArg___closed__0_once, _init_l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_Meta_mkProjections_spec__4_spec__5___redArg___closed__0);
return v___x_448_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_Meta_mkProjections_spec__4_spec__5___redArg___boxed(lean_object* v___dummy_449_){
_start:
{
lean_object* v_res_450_; 
v_res_450_ = l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_Meta_mkProjections_spec__4_spec__5___redArg();
return v_res_450_;
}
}
static lean_object* _init_l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_mkProjections_spec__9_spec__12___redArg___closed__0(void){
_start:
{
lean_object* v___x_451_; lean_object* v___x_452_; 
v___x_451_ = lean_obj_once(&l_Lean_PersistentHashMap_empty___at___00Lean_Meta_mkProjections_spec__5___redArg___closed__0, &l_Lean_PersistentHashMap_empty___at___00Lean_Meta_mkProjections_spec__5___redArg___closed__0_once, _init_l_Lean_PersistentHashMap_empty___at___00Lean_Meta_mkProjections_spec__5___redArg___closed__0);
v___x_452_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_452_, 0, v___x_451_);
return v___x_452_;
}
}
static lean_object* _init_l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_mkProjections_spec__9_spec__12___redArg___closed__1(void){
_start:
{
lean_object* v___x_453_; lean_object* v___x_454_; 
v___x_453_ = lean_obj_once(&l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_mkProjections_spec__9_spec__12___redArg___closed__0, &l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_mkProjections_spec__9_spec__12___redArg___closed__0_once, _init_l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_mkProjections_spec__9_spec__12___redArg___closed__0);
v___x_454_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_454_, 0, v___x_453_);
lean_ctor_set(v___x_454_, 1, v___x_453_);
return v___x_454_;
}
}
static lean_object* _init_l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_mkProjections_spec__9_spec__12___redArg___closed__2(void){
_start:
{
lean_object* v___x_455_; 
v___x_455_ = l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_Meta_mkProjections_spec__4_spec__5___redArg();
return v___x_455_;
}
}
static lean_object* _init_l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_mkProjections_spec__9_spec__12___redArg___closed__3(void){
_start:
{
lean_object* v___x_456_; lean_object* v___x_457_; 
v___x_456_ = lean_obj_once(&l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_mkProjections_spec__9_spec__12___redArg___closed__0, &l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_mkProjections_spec__9_spec__12___redArg___closed__0_once, _init_l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_mkProjections_spec__9_spec__12___redArg___closed__0);
v___x_457_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_457_, 0, v___x_456_);
lean_ctor_set(v___x_457_, 1, v___x_456_);
return v___x_457_;
}
}
static lean_object* _init_l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_mkProjections_spec__9_spec__12___redArg___closed__4(void){
_start:
{
lean_object* v___x_458_; lean_object* v___x_459_; lean_object* v___x_460_; 
v___x_458_ = lean_unsigned_to_nat(0u);
v___x_459_ = lean_obj_once(&l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_mkProjections_spec__9_spec__12___redArg___closed__0, &l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_mkProjections_spec__9_spec__12___redArg___closed__0_once, _init_l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_mkProjections_spec__9_spec__12___redArg___closed__0);
v___x_460_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_460_, 0, v___x_459_);
lean_ctor_set(v___x_460_, 1, v___x_459_);
lean_ctor_set(v___x_460_, 2, v___x_458_);
return v___x_460_;
}
}
static lean_object* _init_l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_mkProjections_spec__9_spec__12___redArg___closed__5(void){
_start:
{
lean_object* v___x_461_; lean_object* v___x_462_; 
v___x_461_ = lean_obj_once(&l_Lean_PersistentHashMap_empty___at___00Lean_Meta_mkProjections_spec__5___closed__0, &l_Lean_PersistentHashMap_empty___at___00Lean_Meta_mkProjections_spec__5___closed__0_once, _init_l_Lean_PersistentHashMap_empty___at___00Lean_Meta_mkProjections_spec__5___closed__0);
v___x_462_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_462_, 0, v___x_461_);
lean_ctor_set(v___x_462_, 1, v___x_461_);
return v___x_462_;
}
}
static lean_object* _init_l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_mkProjections_spec__9_spec__12___redArg___closed__6(void){
_start:
{
lean_object* v___x_463_; lean_object* v___x_464_; lean_object* v___x_465_; lean_object* v___x_466_; lean_object* v___x_467_; lean_object* v___x_468_; lean_object* v___x_469_; 
v___x_463_ = lean_obj_once(&l_Lean_PersistentHashMap_empty___at___00Lean_Meta_mkProjections_spec__5___closed__0, &l_Lean_PersistentHashMap_empty___at___00Lean_Meta_mkProjections_spec__5___closed__0_once, _init_l_Lean_PersistentHashMap_empty___at___00Lean_Meta_mkProjections_spec__5___closed__0);
v___x_464_ = lean_obj_once(&l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_mkProjections_spec__9_spec__12___redArg___closed__5, &l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_mkProjections_spec__9_spec__12___redArg___closed__5_once, _init_l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_mkProjections_spec__9_spec__12___redArg___closed__5);
v___x_465_ = lean_obj_once(&l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_mkProjections_spec__9_spec__12___redArg___closed__4, &l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_mkProjections_spec__9_spec__12___redArg___closed__4_once, _init_l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_mkProjections_spec__9_spec__12___redArg___closed__4);
v___x_466_ = lean_obj_once(&l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_mkProjections_spec__9_spec__12___redArg___closed__3, &l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_mkProjections_spec__9_spec__12___redArg___closed__3_once, _init_l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_mkProjections_spec__9_spec__12___redArg___closed__3);
v___x_467_ = lean_obj_once(&l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_mkProjections_spec__9_spec__12___redArg___closed__0, &l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_mkProjections_spec__9_spec__12___redArg___closed__0_once, _init_l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_mkProjections_spec__9_spec__12___redArg___closed__0);
v___x_468_ = lean_obj_once(&l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_mkProjections_spec__9_spec__12___redArg___closed__2, &l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_mkProjections_spec__9_spec__12___redArg___closed__2_once, _init_l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_mkProjections_spec__9_spec__12___redArg___closed__2);
v___x_469_ = lean_alloc_ctor(0, 9, 0);
lean_ctor_set(v___x_469_, 0, v___x_468_);
lean_ctor_set(v___x_469_, 1, v___x_467_);
lean_ctor_set(v___x_469_, 2, v___x_466_);
lean_ctor_set(v___x_469_, 3, v___x_467_);
lean_ctor_set(v___x_469_, 4, v___x_467_);
lean_ctor_set(v___x_469_, 5, v___x_467_);
lean_ctor_set(v___x_469_, 6, v___x_465_);
lean_ctor_set(v___x_469_, 7, v___x_464_);
lean_ctor_set(v___x_469_, 8, v___x_463_);
return v___x_469_;
}
}
LEAN_EXPORT lean_object* l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_mkProjections_spec__9_spec__12___redArg(lean_object* v_x_470_, uint8_t v_isExporting_471_, lean_object* v___y_472_, lean_object* v___y_473_, lean_object* v___y_474_, lean_object* v___y_475_){
_start:
{
lean_object* v___x_477_; lean_object* v_env_478_; lean_object* v___x_479_; uint8_t v_isModule_480_; 
v___x_477_ = lean_st_ref_get(v___y_475_);
v_env_478_ = lean_ctor_get(v___x_477_, 0);
lean_inc_ref(v_env_478_);
lean_dec(v___x_477_);
v___x_479_ = l_Lean_Environment_header(v_env_478_);
v_isModule_480_ = lean_ctor_get_uint8(v___x_479_, sizeof(void*)*8 + 4);
lean_dec_ref(v___x_479_);
if (v_isModule_480_ == 0)
{
lean_object* v___x_481_; 
lean_dec_ref(v_env_478_);
lean_inc(v___y_475_);
lean_inc_ref(v___y_474_);
lean_inc(v___y_473_);
lean_inc_ref(v___y_472_);
v___x_481_ = lean_apply_5(v_x_470_, v___y_472_, v___y_473_, v___y_474_, v___y_475_, lean_box(0));
return v___x_481_;
}
else
{
uint8_t v_isExporting_482_; 
v_isExporting_482_ = lean_ctor_get_uint8(v_env_478_, sizeof(void*)*13);
lean_dec_ref(v_env_478_);
if (v_isExporting_471_ == 0)
{
if (v_isExporting_482_ == 0)
{
lean_object* v___x_549_; 
lean_inc(v___y_475_);
lean_inc_ref(v___y_474_);
lean_inc(v___y_473_);
lean_inc_ref(v___y_472_);
v___x_549_ = lean_apply_5(v_x_470_, v___y_472_, v___y_473_, v___y_474_, v___y_475_, lean_box(0));
return v___x_549_;
}
else
{
goto v___jp_483_;
}
}
else
{
if (v_isExporting_482_ == 0)
{
goto v___jp_483_;
}
else
{
lean_object* v___x_550_; 
lean_inc(v___y_475_);
lean_inc_ref(v___y_474_);
lean_inc(v___y_473_);
lean_inc_ref(v___y_472_);
v___x_550_ = lean_apply_5(v_x_470_, v___y_472_, v___y_473_, v___y_474_, v___y_475_, lean_box(0));
return v___x_550_;
}
}
v___jp_483_:
{
lean_object* v___x_484_; lean_object* v_env_485_; lean_object* v_nextMacroScope_486_; lean_object* v_ngen_487_; lean_object* v_auxDeclNGen_488_; lean_object* v_traceState_489_; lean_object* v_recordedDeps_490_; lean_object* v_messages_491_; lean_object* v_infoState_492_; lean_object* v_snapshotTasks_493_; lean_object* v___x_495_; uint8_t v_isShared_496_; uint8_t v_isSharedCheck_547_; 
v___x_484_ = lean_st_ref_take(v___y_475_);
v_env_485_ = lean_ctor_get(v___x_484_, 0);
v_nextMacroScope_486_ = lean_ctor_get(v___x_484_, 1);
v_ngen_487_ = lean_ctor_get(v___x_484_, 2);
v_auxDeclNGen_488_ = lean_ctor_get(v___x_484_, 3);
v_traceState_489_ = lean_ctor_get(v___x_484_, 4);
v_recordedDeps_490_ = lean_ctor_get(v___x_484_, 6);
v_messages_491_ = lean_ctor_get(v___x_484_, 7);
v_infoState_492_ = lean_ctor_get(v___x_484_, 8);
v_snapshotTasks_493_ = lean_ctor_get(v___x_484_, 9);
v_isSharedCheck_547_ = !lean_is_exclusive(v___x_484_);
if (v_isSharedCheck_547_ == 0)
{
lean_object* v_unused_548_; 
v_unused_548_ = lean_ctor_get(v___x_484_, 5);
lean_dec(v_unused_548_);
v___x_495_ = v___x_484_;
v_isShared_496_ = v_isSharedCheck_547_;
goto v_resetjp_494_;
}
else
{
lean_inc(v_snapshotTasks_493_);
lean_inc(v_infoState_492_);
lean_inc(v_messages_491_);
lean_inc(v_recordedDeps_490_);
lean_inc(v_traceState_489_);
lean_inc(v_auxDeclNGen_488_);
lean_inc(v_ngen_487_);
lean_inc(v_nextMacroScope_486_);
lean_inc(v_env_485_);
lean_dec(v___x_484_);
v___x_495_ = lean_box(0);
v_isShared_496_ = v_isSharedCheck_547_;
goto v_resetjp_494_;
}
v_resetjp_494_:
{
lean_object* v___x_497_; lean_object* v___x_498_; lean_object* v___x_500_; 
v___x_497_ = l_Lean_Environment_setExporting(v_env_485_, v_isExporting_471_);
v___x_498_ = lean_obj_once(&l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_mkProjections_spec__9_spec__12___redArg___closed__1, &l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_mkProjections_spec__9_spec__12___redArg___closed__1_once, _init_l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_mkProjections_spec__9_spec__12___redArg___closed__1);
if (v_isShared_496_ == 0)
{
lean_ctor_set(v___x_495_, 5, v___x_498_);
lean_ctor_set(v___x_495_, 0, v___x_497_);
v___x_500_ = v___x_495_;
goto v_reusejp_499_;
}
else
{
lean_object* v_reuseFailAlloc_546_; 
v_reuseFailAlloc_546_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_546_, 0, v___x_497_);
lean_ctor_set(v_reuseFailAlloc_546_, 1, v_nextMacroScope_486_);
lean_ctor_set(v_reuseFailAlloc_546_, 2, v_ngen_487_);
lean_ctor_set(v_reuseFailAlloc_546_, 3, v_auxDeclNGen_488_);
lean_ctor_set(v_reuseFailAlloc_546_, 4, v_traceState_489_);
lean_ctor_set(v_reuseFailAlloc_546_, 5, v___x_498_);
lean_ctor_set(v_reuseFailAlloc_546_, 6, v_recordedDeps_490_);
lean_ctor_set(v_reuseFailAlloc_546_, 7, v_messages_491_);
lean_ctor_set(v_reuseFailAlloc_546_, 8, v_infoState_492_);
lean_ctor_set(v_reuseFailAlloc_546_, 9, v_snapshotTasks_493_);
v___x_500_ = v_reuseFailAlloc_546_;
goto v_reusejp_499_;
}
v_reusejp_499_:
{
lean_object* v___x_501_; lean_object* v___x_502_; lean_object* v_mctx_503_; lean_object* v_zetaDeltaFVarIds_504_; lean_object* v_postponed_505_; lean_object* v_diag_506_; lean_object* v___x_508_; uint8_t v_isShared_509_; uint8_t v_isSharedCheck_544_; 
v___x_501_ = lean_st_ref_put(v___y_475_, v___x_500_);
v___x_502_ = lean_st_ref_take(v___y_473_);
v_mctx_503_ = lean_ctor_get(v___x_502_, 0);
v_zetaDeltaFVarIds_504_ = lean_ctor_get(v___x_502_, 2);
v_postponed_505_ = lean_ctor_get(v___x_502_, 3);
v_diag_506_ = lean_ctor_get(v___x_502_, 4);
v_isSharedCheck_544_ = !lean_is_exclusive(v___x_502_);
if (v_isSharedCheck_544_ == 0)
{
lean_object* v_unused_545_; 
v_unused_545_ = lean_ctor_get(v___x_502_, 1);
lean_dec(v_unused_545_);
v___x_508_ = v___x_502_;
v_isShared_509_ = v_isSharedCheck_544_;
goto v_resetjp_507_;
}
else
{
lean_inc(v_diag_506_);
lean_inc(v_postponed_505_);
lean_inc(v_zetaDeltaFVarIds_504_);
lean_inc(v_mctx_503_);
lean_dec(v___x_502_);
v___x_508_ = lean_box(0);
v_isShared_509_ = v_isSharedCheck_544_;
goto v_resetjp_507_;
}
v_resetjp_507_:
{
lean_object* v___x_510_; lean_object* v___x_512_; 
v___x_510_ = lean_obj_once(&l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_mkProjections_spec__9_spec__12___redArg___closed__6, &l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_mkProjections_spec__9_spec__12___redArg___closed__6_once, _init_l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_mkProjections_spec__9_spec__12___redArg___closed__6);
if (v_isShared_509_ == 0)
{
lean_ctor_set(v___x_508_, 1, v___x_510_);
v___x_512_ = v___x_508_;
goto v_reusejp_511_;
}
else
{
lean_object* v_reuseFailAlloc_543_; 
v_reuseFailAlloc_543_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_543_, 0, v_mctx_503_);
lean_ctor_set(v_reuseFailAlloc_543_, 1, v___x_510_);
lean_ctor_set(v_reuseFailAlloc_543_, 2, v_zetaDeltaFVarIds_504_);
lean_ctor_set(v_reuseFailAlloc_543_, 3, v_postponed_505_);
lean_ctor_set(v_reuseFailAlloc_543_, 4, v_diag_506_);
v___x_512_ = v_reuseFailAlloc_543_;
goto v_reusejp_511_;
}
v_reusejp_511_:
{
lean_object* v___x_513_; lean_object* v_r_514_; 
v___x_513_ = lean_st_ref_put(v___y_473_, v___x_512_);
lean_inc(v___y_475_);
lean_inc_ref(v___y_474_);
lean_inc(v___y_473_);
lean_inc_ref(v___y_472_);
v_r_514_ = lean_apply_5(v_x_470_, v___y_472_, v___y_473_, v___y_474_, v___y_475_, lean_box(0));
if (lean_obj_tag(v_r_514_) == 0)
{
lean_object* v_a_515_; lean_object* v___x_517_; uint8_t v_isShared_518_; uint8_t v_isSharedCheck_531_; 
v_a_515_ = lean_ctor_get(v_r_514_, 0);
v_isSharedCheck_531_ = !lean_is_exclusive(v_r_514_);
if (v_isSharedCheck_531_ == 0)
{
v___x_517_ = v_r_514_;
v_isShared_518_ = v_isSharedCheck_531_;
goto v_resetjp_516_;
}
else
{
lean_inc(v_a_515_);
lean_dec(v_r_514_);
v___x_517_ = lean_box(0);
v_isShared_518_ = v_isSharedCheck_531_;
goto v_resetjp_516_;
}
v_resetjp_516_:
{
lean_object* v___x_520_; 
lean_inc(v_a_515_);
if (v_isShared_518_ == 0)
{
lean_ctor_set_tag(v___x_517_, 1);
v___x_520_ = v___x_517_;
goto v_reusejp_519_;
}
else
{
lean_object* v_reuseFailAlloc_530_; 
v_reuseFailAlloc_530_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_530_, 0, v_a_515_);
v___x_520_ = v_reuseFailAlloc_530_;
goto v_reusejp_519_;
}
v_reusejp_519_:
{
lean_object* v___x_521_; lean_object* v___x_523_; uint8_t v_isShared_524_; uint8_t v_isSharedCheck_528_; 
v___x_521_ = l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_mkProjections_spec__9_spec__12___redArg___lam__0(v___y_475_, v_isExporting_482_, v___x_498_, v___y_473_, v___x_510_, v___x_520_);
lean_dec_ref(v___x_520_);
v_isSharedCheck_528_ = !lean_is_exclusive(v___x_521_);
if (v_isSharedCheck_528_ == 0)
{
lean_object* v_unused_529_; 
v_unused_529_ = lean_ctor_get(v___x_521_, 0);
lean_dec(v_unused_529_);
v___x_523_ = v___x_521_;
v_isShared_524_ = v_isSharedCheck_528_;
goto v_resetjp_522_;
}
else
{
lean_dec(v___x_521_);
v___x_523_ = lean_box(0);
v_isShared_524_ = v_isSharedCheck_528_;
goto v_resetjp_522_;
}
v_resetjp_522_:
{
lean_object* v___x_526_; 
if (v_isShared_524_ == 0)
{
lean_ctor_set(v___x_523_, 0, v_a_515_);
v___x_526_ = v___x_523_;
goto v_reusejp_525_;
}
else
{
lean_object* v_reuseFailAlloc_527_; 
v_reuseFailAlloc_527_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_527_, 0, v_a_515_);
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
}
else
{
lean_object* v_a_532_; lean_object* v___x_533_; lean_object* v___x_534_; lean_object* v___x_536_; uint8_t v_isShared_537_; uint8_t v_isSharedCheck_541_; 
v_a_532_ = lean_ctor_get(v_r_514_, 0);
lean_inc(v_a_532_);
lean_dec_ref_known(v_r_514_, 1);
v___x_533_ = lean_box(0);
v___x_534_ = l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_mkProjections_spec__9_spec__12___redArg___lam__0(v___y_475_, v_isExporting_482_, v___x_498_, v___y_473_, v___x_510_, v___x_533_);
v_isSharedCheck_541_ = !lean_is_exclusive(v___x_534_);
if (v_isSharedCheck_541_ == 0)
{
lean_object* v_unused_542_; 
v_unused_542_ = lean_ctor_get(v___x_534_, 0);
lean_dec(v_unused_542_);
v___x_536_ = v___x_534_;
v_isShared_537_ = v_isSharedCheck_541_;
goto v_resetjp_535_;
}
else
{
lean_dec(v___x_534_);
v___x_536_ = lean_box(0);
v_isShared_537_ = v_isSharedCheck_541_;
goto v_resetjp_535_;
}
v_resetjp_535_:
{
lean_object* v___x_539_; 
if (v_isShared_537_ == 0)
{
lean_ctor_set_tag(v___x_536_, 1);
lean_ctor_set(v___x_536_, 0, v_a_532_);
v___x_539_ = v___x_536_;
goto v_reusejp_538_;
}
else
{
lean_object* v_reuseFailAlloc_540_; 
v_reuseFailAlloc_540_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_540_, 0, v_a_532_);
v___x_539_ = v_reuseFailAlloc_540_;
goto v_reusejp_538_;
}
v_reusejp_538_:
{
return v___x_539_;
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
LEAN_EXPORT lean_object* l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_mkProjections_spec__9_spec__12___redArg___boxed(lean_object* v_x_551_, lean_object* v_isExporting_552_, lean_object* v___y_553_, lean_object* v___y_554_, lean_object* v___y_555_, lean_object* v___y_556_, lean_object* v___y_557_){
_start:
{
uint8_t v_isExporting_boxed_558_; lean_object* v_res_559_; 
v_isExporting_boxed_558_ = lean_unbox(v_isExporting_552_);
v_res_559_ = l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_mkProjections_spec__9_spec__12___redArg(v_x_551_, v_isExporting_boxed_558_, v___y_553_, v___y_554_, v___y_555_, v___y_556_);
lean_dec(v___y_556_);
lean_dec_ref(v___y_555_);
lean_dec(v___y_554_);
lean_dec_ref(v___y_553_);
return v_res_559_;
}
}
LEAN_EXPORT lean_object* l_Lean_withoutExporting___at___00Lean_Meta_mkProjections_spec__9___redArg(lean_object* v_x_560_, uint8_t v_when_561_, lean_object* v___y_562_, lean_object* v___y_563_, lean_object* v___y_564_, lean_object* v___y_565_){
_start:
{
if (v_when_561_ == 0)
{
lean_object* v___x_567_; 
lean_inc(v___y_565_);
lean_inc_ref(v___y_564_);
lean_inc(v___y_563_);
lean_inc_ref(v___y_562_);
v___x_567_ = lean_apply_5(v_x_560_, v___y_562_, v___y_563_, v___y_564_, v___y_565_, lean_box(0));
return v___x_567_;
}
else
{
uint8_t v___x_568_; lean_object* v___x_569_; 
v___x_568_ = 0;
v___x_569_ = l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_mkProjections_spec__9_spec__12___redArg(v_x_560_, v___x_568_, v___y_562_, v___y_563_, v___y_564_, v___y_565_);
return v___x_569_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_withoutExporting___at___00Lean_Meta_mkProjections_spec__9___redArg___boxed(lean_object* v_x_570_, lean_object* v_when_571_, lean_object* v___y_572_, lean_object* v___y_573_, lean_object* v___y_574_, lean_object* v___y_575_, lean_object* v___y_576_){
_start:
{
uint8_t v_when_boxed_577_; lean_object* v_res_578_; 
v_when_boxed_577_ = lean_unbox(v_when_571_);
v_res_578_ = l_Lean_withoutExporting___at___00Lean_Meta_mkProjections_spec__9___redArg(v_x_570_, v_when_boxed_577_, v___y_572_, v___y_573_, v___y_574_, v___y_575_);
lean_dec(v___y_575_);
lean_dec_ref(v___y_574_);
lean_dec(v___y_573_);
lean_dec_ref(v___y_572_);
return v_res_578_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwErrorAt___at___00Lean_Meta_mkProjections_spec__8___redArg(lean_object* v_ref_579_, lean_object* v_msg_580_, lean_object* v___y_581_, lean_object* v___y_582_, lean_object* v___y_583_, lean_object* v___y_584_){
_start:
{
lean_object* v_toCold_586_; lean_object* v_currRecDepth_587_; lean_object* v_ref_588_; uint16_t v_optionFlags_589_; uint8_t v_suppressElabErrors_590_; uint8_t v_checkDeprecated_591_; uint8_t v_isRecordingDeps_592_; lean_object* v_ref_593_; lean_object* v___x_594_; lean_object* v___x_595_; 
v_toCold_586_ = lean_ctor_get(v___y_583_, 0);
v_currRecDepth_587_ = lean_ctor_get(v___y_583_, 1);
v_ref_588_ = lean_ctor_get(v___y_583_, 2);
v_optionFlags_589_ = lean_ctor_get_uint16(v___y_583_, sizeof(void*)*3);
v_suppressElabErrors_590_ = lean_ctor_get_uint8(v___y_583_, sizeof(void*)*3 + 2);
v_checkDeprecated_591_ = lean_ctor_get_uint8(v___y_583_, sizeof(void*)*3 + 3);
v_isRecordingDeps_592_ = lean_ctor_get_uint8(v___y_583_, sizeof(void*)*3 + 4);
v_ref_593_ = l_Lean_replaceRef(v_ref_579_, v_ref_588_);
lean_inc(v_currRecDepth_587_);
lean_inc_ref(v_toCold_586_);
v___x_594_ = lean_alloc_ctor(0, 3, 5);
lean_ctor_set(v___x_594_, 0, v_toCold_586_);
lean_ctor_set(v___x_594_, 1, v_currRecDepth_587_);
lean_ctor_set(v___x_594_, 2, v_ref_593_);
lean_ctor_set_uint16(v___x_594_, sizeof(void*)*3, v_optionFlags_589_);
lean_ctor_set_uint8(v___x_594_, sizeof(void*)*3 + 2, v_suppressElabErrors_590_);
lean_ctor_set_uint8(v___x_594_, sizeof(void*)*3 + 3, v_checkDeprecated_591_);
lean_ctor_set_uint8(v___x_594_, sizeof(void*)*3 + 4, v_isRecordingDeps_592_);
v___x_595_ = l_Lean_throwError___at___00Lean_Meta_getStructureName_spec__0___redArg(v_msg_580_, v___y_581_, v___y_582_, v___x_594_, v___y_584_);
lean_dec_ref_known(v___x_594_, 3);
return v___x_595_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwErrorAt___at___00Lean_Meta_mkProjections_spec__8___redArg___boxed(lean_object* v_ref_596_, lean_object* v_msg_597_, lean_object* v___y_598_, lean_object* v___y_599_, lean_object* v___y_600_, lean_object* v___y_601_, lean_object* v___y_602_){
_start:
{
lean_object* v_res_603_; 
v_res_603_ = l_Lean_throwErrorAt___at___00Lean_Meta_mkProjections_spec__8___redArg(v_ref_596_, v_msg_597_, v___y_598_, v___y_599_, v___y_600_, v___y_601_);
lean_dec(v___y_601_);
lean_dec_ref(v___y_600_);
lean_dec(v___y_599_);
lean_dec_ref(v___y_598_);
lean_dec(v_ref_596_);
return v_res_603_;
}
}
LEAN_EXPORT lean_object* l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00Lean_Meta_mkProjections_spec__7_spec__9___redArg(lean_object* v_declName_604_, uint8_t v_s_605_, lean_object* v___y_606_, lean_object* v___y_607_){
_start:
{
lean_object* v___x_609_; lean_object* v_env_610_; lean_object* v_nextMacroScope_611_; lean_object* v_ngen_612_; lean_object* v_auxDeclNGen_613_; lean_object* v_traceState_614_; lean_object* v_recordedDeps_615_; lean_object* v_messages_616_; lean_object* v_infoState_617_; lean_object* v_snapshotTasks_618_; lean_object* v___x_620_; uint8_t v_isShared_621_; uint8_t v_isSharedCheck_647_; 
v___x_609_ = lean_st_ref_take(v___y_607_);
v_env_610_ = lean_ctor_get(v___x_609_, 0);
v_nextMacroScope_611_ = lean_ctor_get(v___x_609_, 1);
v_ngen_612_ = lean_ctor_get(v___x_609_, 2);
v_auxDeclNGen_613_ = lean_ctor_get(v___x_609_, 3);
v_traceState_614_ = lean_ctor_get(v___x_609_, 4);
v_recordedDeps_615_ = lean_ctor_get(v___x_609_, 6);
v_messages_616_ = lean_ctor_get(v___x_609_, 7);
v_infoState_617_ = lean_ctor_get(v___x_609_, 8);
v_snapshotTasks_618_ = lean_ctor_get(v___x_609_, 9);
v_isSharedCheck_647_ = !lean_is_exclusive(v___x_609_);
if (v_isSharedCheck_647_ == 0)
{
lean_object* v_unused_648_; 
v_unused_648_ = lean_ctor_get(v___x_609_, 5);
lean_dec(v_unused_648_);
v___x_620_ = v___x_609_;
v_isShared_621_ = v_isSharedCheck_647_;
goto v_resetjp_619_;
}
else
{
lean_inc(v_snapshotTasks_618_);
lean_inc(v_infoState_617_);
lean_inc(v_messages_616_);
lean_inc(v_recordedDeps_615_);
lean_inc(v_traceState_614_);
lean_inc(v_auxDeclNGen_613_);
lean_inc(v_ngen_612_);
lean_inc(v_nextMacroScope_611_);
lean_inc(v_env_610_);
lean_dec(v___x_609_);
v___x_620_ = lean_box(0);
v_isShared_621_ = v_isSharedCheck_647_;
goto v_resetjp_619_;
}
v_resetjp_619_:
{
uint8_t v___x_622_; lean_object* v___x_623_; lean_object* v___x_624_; lean_object* v___x_625_; lean_object* v___x_627_; 
v___x_622_ = 0;
v___x_623_ = lean_box(0);
v___x_624_ = l___private_Lean_ReducibilityAttrs_0__Lean_setReducibilityStatusCore(v_env_610_, v_declName_604_, v_s_605_, v___x_622_, v___x_623_);
v___x_625_ = lean_obj_once(&l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_mkProjections_spec__9_spec__12___redArg___closed__1, &l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_mkProjections_spec__9_spec__12___redArg___closed__1_once, _init_l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_mkProjections_spec__9_spec__12___redArg___closed__1);
if (v_isShared_621_ == 0)
{
lean_ctor_set(v___x_620_, 5, v___x_625_);
lean_ctor_set(v___x_620_, 0, v___x_624_);
v___x_627_ = v___x_620_;
goto v_reusejp_626_;
}
else
{
lean_object* v_reuseFailAlloc_646_; 
v_reuseFailAlloc_646_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_646_, 0, v___x_624_);
lean_ctor_set(v_reuseFailAlloc_646_, 1, v_nextMacroScope_611_);
lean_ctor_set(v_reuseFailAlloc_646_, 2, v_ngen_612_);
lean_ctor_set(v_reuseFailAlloc_646_, 3, v_auxDeclNGen_613_);
lean_ctor_set(v_reuseFailAlloc_646_, 4, v_traceState_614_);
lean_ctor_set(v_reuseFailAlloc_646_, 5, v___x_625_);
lean_ctor_set(v_reuseFailAlloc_646_, 6, v_recordedDeps_615_);
lean_ctor_set(v_reuseFailAlloc_646_, 7, v_messages_616_);
lean_ctor_set(v_reuseFailAlloc_646_, 8, v_infoState_617_);
lean_ctor_set(v_reuseFailAlloc_646_, 9, v_snapshotTasks_618_);
v___x_627_ = v_reuseFailAlloc_646_;
goto v_reusejp_626_;
}
v_reusejp_626_:
{
lean_object* v___x_628_; lean_object* v___x_629_; lean_object* v_mctx_630_; lean_object* v_zetaDeltaFVarIds_631_; lean_object* v_postponed_632_; lean_object* v_diag_633_; lean_object* v___x_635_; uint8_t v_isShared_636_; uint8_t v_isSharedCheck_644_; 
v___x_628_ = lean_st_ref_put(v___y_607_, v___x_627_);
v___x_629_ = lean_st_ref_take(v___y_606_);
v_mctx_630_ = lean_ctor_get(v___x_629_, 0);
v_zetaDeltaFVarIds_631_ = lean_ctor_get(v___x_629_, 2);
v_postponed_632_ = lean_ctor_get(v___x_629_, 3);
v_diag_633_ = lean_ctor_get(v___x_629_, 4);
v_isSharedCheck_644_ = !lean_is_exclusive(v___x_629_);
if (v_isSharedCheck_644_ == 0)
{
lean_object* v_unused_645_; 
v_unused_645_ = lean_ctor_get(v___x_629_, 1);
lean_dec(v_unused_645_);
v___x_635_ = v___x_629_;
v_isShared_636_ = v_isSharedCheck_644_;
goto v_resetjp_634_;
}
else
{
lean_inc(v_diag_633_);
lean_inc(v_postponed_632_);
lean_inc(v_zetaDeltaFVarIds_631_);
lean_inc(v_mctx_630_);
lean_dec(v___x_629_);
v___x_635_ = lean_box(0);
v_isShared_636_ = v_isSharedCheck_644_;
goto v_resetjp_634_;
}
v_resetjp_634_:
{
lean_object* v___x_637_; lean_object* v___x_638_; lean_object* v___x_640_; 
v___x_637_ = lean_box(0);
v___x_638_ = lean_obj_once(&l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_mkProjections_spec__9_spec__12___redArg___closed__6, &l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_mkProjections_spec__9_spec__12___redArg___closed__6_once, _init_l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_mkProjections_spec__9_spec__12___redArg___closed__6);
if (v_isShared_636_ == 0)
{
lean_ctor_set(v___x_635_, 1, v___x_638_);
v___x_640_ = v___x_635_;
goto v_reusejp_639_;
}
else
{
lean_object* v_reuseFailAlloc_643_; 
v_reuseFailAlloc_643_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_643_, 0, v_mctx_630_);
lean_ctor_set(v_reuseFailAlloc_643_, 1, v___x_638_);
lean_ctor_set(v_reuseFailAlloc_643_, 2, v_zetaDeltaFVarIds_631_);
lean_ctor_set(v_reuseFailAlloc_643_, 3, v_postponed_632_);
lean_ctor_set(v_reuseFailAlloc_643_, 4, v_diag_633_);
v___x_640_ = v_reuseFailAlloc_643_;
goto v_reusejp_639_;
}
v_reusejp_639_:
{
lean_object* v___x_641_; lean_object* v___x_642_; 
v___x_641_ = lean_st_ref_put(v___y_606_, v___x_640_);
v___x_642_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_642_, 0, v___x_637_);
return v___x_642_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00Lean_Meta_mkProjections_spec__7_spec__9___redArg___boxed(lean_object* v_declName_649_, lean_object* v_s_650_, lean_object* v___y_651_, lean_object* v___y_652_, lean_object* v___y_653_){
_start:
{
uint8_t v_s_boxed_654_; lean_object* v_res_655_; 
v_s_boxed_654_ = lean_unbox(v_s_650_);
v_res_655_ = l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00Lean_Meta_mkProjections_spec__7_spec__9___redArg(v_declName_649_, v_s_boxed_654_, v___y_651_, v___y_652_);
lean_dec(v___y_652_);
lean_dec(v___y_651_);
return v_res_655_;
}
}
LEAN_EXPORT lean_object* l_Lean_setReducibleAttribute___at___00Lean_Meta_mkProjections_spec__7(lean_object* v_declName_656_, lean_object* v___y_657_, lean_object* v___y_658_, lean_object* v___y_659_, lean_object* v___y_660_){
_start:
{
uint8_t v___x_662_; lean_object* v___x_663_; 
v___x_662_ = 0;
v___x_663_ = l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00Lean_Meta_mkProjections_spec__7_spec__9___redArg(v_declName_656_, v___x_662_, v___y_658_, v___y_660_);
return v___x_663_;
}
}
LEAN_EXPORT lean_object* l_Lean_setReducibleAttribute___at___00Lean_Meta_mkProjections_spec__7___boxed(lean_object* v_declName_664_, lean_object* v___y_665_, lean_object* v___y_666_, lean_object* v___y_667_, lean_object* v___y_668_, lean_object* v___y_669_){
_start:
{
lean_object* v_res_670_; 
v_res_670_ = l_Lean_setReducibleAttribute___at___00Lean_Meta_mkProjections_spec__7(v_declName_664_, v___y_665_, v___y_666_, v___y_667_, v___y_668_);
lean_dec(v___y_668_);
lean_dec_ref(v___y_667_);
lean_dec(v___y_666_);
lean_dec_ref(v___y_665_);
return v_res_670_;
}
}
static lean_object* _init_l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_mkProjections_spec__10___redArg___lam__0___closed__1(void){
_start:
{
lean_object* v___x_672_; lean_object* v___x_673_; 
v___x_672_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_mkProjections_spec__10___redArg___lam__0___closed__0));
v___x_673_ = l_Lean_stringToMessageData(v___x_672_);
return v___x_673_;
}
}
static lean_object* _init_l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_mkProjections_spec__10___redArg___lam__0___closed__3(void){
_start:
{
lean_object* v___x_675_; lean_object* v___x_676_; 
v___x_675_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_mkProjections_spec__10___redArg___lam__0___closed__2));
v___x_676_ = l_Lean_stringToMessageData(v___x_675_);
return v___x_676_;
}
}
static lean_object* _init_l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_mkProjections_spec__10___redArg___lam__0___closed__5(void){
_start:
{
lean_object* v___x_678_; lean_object* v___x_679_; 
v___x_678_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_mkProjections_spec__10___redArg___lam__0___closed__4));
v___x_679_ = l_Lean_stringToMessageData(v___x_678_);
return v___x_679_;
}
}
static lean_object* _init_l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_mkProjections_spec__10___redArg___lam__0___closed__7(void){
_start:
{
lean_object* v___x_681_; lean_object* v___x_682_; 
v___x_681_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_mkProjections_spec__10___redArg___lam__0___closed__6));
v___x_682_ = l_Lean_stringToMessageData(v___x_681_);
return v___x_682_;
}
}
static lean_object* _init_l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_mkProjections_spec__10___redArg___lam__0___closed__9(void){
_start:
{
lean_object* v___x_684_; lean_object* v___x_685_; 
v___x_684_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_mkProjections_spec__10___redArg___lam__0___closed__8));
v___x_685_ = l_Lean_stringToMessageData(v___x_684_);
return v___x_685_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_mkProjections_spec__10___redArg___lam__0(lean_object* v___x_686_, lean_object* v_projName_687_, lean_object* v___x_688_, lean_object* v_a_689_, uint8_t v_instImplicit_690_, lean_object* v___x_691_, lean_object* v_params_692_, lean_object* v_self_693_, lean_object* v_b_694_, uint8_t v___x_695_, lean_object* v_a_696_, lean_object* v___x_697_, lean_object* v_paramInfoOverrides_698_, lean_object* v_n_699_, lean_object* v_ref_700_, lean_object* v___x_701_, uint8_t v_a_702_, lean_object* v_____r_703_, lean_object* v___y_704_, lean_object* v___y_705_, lean_object* v___y_706_, lean_object* v___y_707_){
_start:
{
lean_object* v___y_710_; lean_object* v___y_711_; lean_object* v___y_756_; lean_object* v___y_757_; lean_object* v___y_758_; lean_object* v___y_768_; lean_object* v___y_769_; lean_object* v___y_770_; lean_object* v___y_771_; lean_object* v___y_772_; uint8_t v___y_773_; lean_object* v___y_780_; uint8_t v___y_781_; lean_object* v___y_782_; lean_object* v___y_783_; lean_object* v___y_784_; lean_object* v___y_785_; lean_object* v___x_872_; lean_object* v___x_873_; uint8_t v___x_874_; 
v___x_872_ = l_List_lengthTR___redArg(v_paramInfoOverrides_698_);
v___x_873_ = lean_array_get_size(v_params_692_);
v___x_874_ = lean_nat_dec_le(v___x_872_, v___x_873_);
lean_dec(v___x_872_);
if (v___x_874_ == 0)
{
lean_object* v___x_875_; lean_object* v___x_876_; lean_object* v___x_877_; lean_object* v___x_878_; lean_object* v___x_879_; lean_object* v___x_880_; lean_object* v___x_881_; lean_object* v___x_882_; lean_object* v___x_883_; lean_object* v___x_884_; 
v___x_875_ = lean_obj_once(&l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_mkProjections_spec__10___redArg___lam__0___closed__1, &l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_mkProjections_spec__10___redArg___lam__0___closed__1_once, _init_l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_mkProjections_spec__10___redArg___lam__0___closed__1);
lean_inc(v_projName_687_);
v___x_876_ = l_Lean_MessageData_ofName(v_projName_687_);
v___x_877_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_877_, 0, v___x_875_);
lean_ctor_set(v___x_877_, 1, v___x_876_);
v___x_878_ = lean_obj_once(&l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_mkProjections_spec__10___redArg___lam__0___closed__7, &l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_mkProjections_spec__10___redArg___lam__0___closed__7_once, _init_l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_mkProjections_spec__10___redArg___lam__0___closed__7);
v___x_879_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_879_, 0, v___x_877_);
lean_ctor_set(v___x_879_, 1, v___x_878_);
lean_inc(v_n_699_);
v___x_880_ = l_Lean_MessageData_ofConstName(v_n_699_, v___x_874_);
v___x_881_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_881_, 0, v___x_879_);
lean_ctor_set(v___x_881_, 1, v___x_880_);
v___x_882_ = lean_obj_once(&l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_mkProjections_spec__10___redArg___lam__0___closed__9, &l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_mkProjections_spec__10___redArg___lam__0___closed__9_once, _init_l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_mkProjections_spec__10___redArg___lam__0___closed__9);
v___x_883_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_883_, 0, v___x_881_);
lean_ctor_set(v___x_883_, 1, v___x_882_);
v___x_884_ = l_Lean_throwErrorAt___at___00Lean_Meta_mkProjections_spec__8___redArg(v_ref_700_, v___x_883_, v___y_704_, v___y_705_, v___y_706_, v___y_707_);
if (lean_obj_tag(v___x_884_) == 0)
{
lean_dec_ref_known(v___x_884_, 1);
goto v___jp_833_;
}
else
{
lean_object* v_a_885_; lean_object* v___x_887_; uint8_t v_isShared_888_; uint8_t v_isSharedCheck_892_; 
lean_dec(v___x_701_);
lean_dec(v_n_699_);
lean_dec_ref(v_self_693_);
lean_dec(v___x_691_);
lean_dec(v_a_689_);
lean_dec(v___x_688_);
lean_dec(v_projName_687_);
lean_dec_ref(v___x_686_);
v_a_885_ = lean_ctor_get(v___x_884_, 0);
v_isSharedCheck_892_ = !lean_is_exclusive(v___x_884_);
if (v_isSharedCheck_892_ == 0)
{
v___x_887_ = v___x_884_;
v_isShared_888_ = v_isSharedCheck_892_;
goto v_resetjp_886_;
}
else
{
lean_inc(v_a_885_);
lean_dec(v___x_884_);
v___x_887_ = lean_box(0);
v_isShared_888_ = v_isSharedCheck_892_;
goto v_resetjp_886_;
}
v_resetjp_886_:
{
lean_object* v___x_890_; 
if (v_isShared_888_ == 0)
{
v___x_890_ = v___x_887_;
goto v_reusejp_889_;
}
else
{
lean_object* v_reuseFailAlloc_891_; 
v_reuseFailAlloc_891_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_891_, 0, v_a_885_);
v___x_890_ = v_reuseFailAlloc_891_;
goto v_reusejp_889_;
}
v_reusejp_889_:
{
return v___x_890_;
}
}
}
}
else
{
goto v___jp_833_;
}
v___jp_709_:
{
lean_object* v___x_712_; lean_object* v_env_713_; lean_object* v_nextMacroScope_714_; lean_object* v_ngen_715_; lean_object* v_auxDeclNGen_716_; lean_object* v_traceState_717_; lean_object* v_recordedDeps_718_; lean_object* v_messages_719_; lean_object* v_infoState_720_; lean_object* v_snapshotTasks_721_; lean_object* v___x_723_; uint8_t v_isShared_724_; uint8_t v_isSharedCheck_753_; 
v___x_712_ = lean_st_ref_take(v___y_711_);
v_env_713_ = lean_ctor_get(v___x_712_, 0);
v_nextMacroScope_714_ = lean_ctor_get(v___x_712_, 1);
v_ngen_715_ = lean_ctor_get(v___x_712_, 2);
v_auxDeclNGen_716_ = lean_ctor_get(v___x_712_, 3);
v_traceState_717_ = lean_ctor_get(v___x_712_, 4);
v_recordedDeps_718_ = lean_ctor_get(v___x_712_, 6);
v_messages_719_ = lean_ctor_get(v___x_712_, 7);
v_infoState_720_ = lean_ctor_get(v___x_712_, 8);
v_snapshotTasks_721_ = lean_ctor_get(v___x_712_, 9);
v_isSharedCheck_753_ = !lean_is_exclusive(v___x_712_);
if (v_isSharedCheck_753_ == 0)
{
lean_object* v_unused_754_; 
v_unused_754_ = lean_ctor_get(v___x_712_, 5);
lean_dec(v_unused_754_);
v___x_723_ = v___x_712_;
v_isShared_724_ = v_isSharedCheck_753_;
goto v_resetjp_722_;
}
else
{
lean_inc(v_snapshotTasks_721_);
lean_inc(v_infoState_720_);
lean_inc(v_messages_719_);
lean_inc(v_recordedDeps_718_);
lean_inc(v_traceState_717_);
lean_inc(v_auxDeclNGen_716_);
lean_inc(v_ngen_715_);
lean_inc(v_nextMacroScope_714_);
lean_inc(v_env_713_);
lean_dec(v___x_712_);
v___x_723_ = lean_box(0);
v_isShared_724_ = v_isSharedCheck_753_;
goto v_resetjp_722_;
}
v_resetjp_722_:
{
lean_object* v_name_725_; lean_object* v___x_726_; lean_object* v___x_727_; lean_object* v___x_729_; 
v_name_725_ = lean_ctor_get(v___x_686_, 0);
lean_inc(v_name_725_);
lean_dec_ref(v___x_686_);
lean_inc(v_projName_687_);
v___x_726_ = l_Lean_addProjectionFnInfo(v_env_713_, v_projName_687_, v_name_725_, v___x_688_, v_a_689_, v_instImplicit_690_);
v___x_727_ = lean_obj_once(&l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_mkProjections_spec__9_spec__12___redArg___closed__1, &l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_mkProjections_spec__9_spec__12___redArg___closed__1_once, _init_l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_mkProjections_spec__9_spec__12___redArg___closed__1);
if (v_isShared_724_ == 0)
{
lean_ctor_set(v___x_723_, 5, v___x_727_);
lean_ctor_set(v___x_723_, 0, v___x_726_);
v___x_729_ = v___x_723_;
goto v_reusejp_728_;
}
else
{
lean_object* v_reuseFailAlloc_752_; 
v_reuseFailAlloc_752_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_752_, 0, v___x_726_);
lean_ctor_set(v_reuseFailAlloc_752_, 1, v_nextMacroScope_714_);
lean_ctor_set(v_reuseFailAlloc_752_, 2, v_ngen_715_);
lean_ctor_set(v_reuseFailAlloc_752_, 3, v_auxDeclNGen_716_);
lean_ctor_set(v_reuseFailAlloc_752_, 4, v_traceState_717_);
lean_ctor_set(v_reuseFailAlloc_752_, 5, v___x_727_);
lean_ctor_set(v_reuseFailAlloc_752_, 6, v_recordedDeps_718_);
lean_ctor_set(v_reuseFailAlloc_752_, 7, v_messages_719_);
lean_ctor_set(v_reuseFailAlloc_752_, 8, v_infoState_720_);
lean_ctor_set(v_reuseFailAlloc_752_, 9, v_snapshotTasks_721_);
v___x_729_ = v_reuseFailAlloc_752_;
goto v_reusejp_728_;
}
v_reusejp_728_:
{
lean_object* v___x_730_; lean_object* v___x_731_; lean_object* v_mctx_732_; lean_object* v_zetaDeltaFVarIds_733_; lean_object* v_postponed_734_; lean_object* v_diag_735_; lean_object* v___x_737_; uint8_t v_isShared_738_; uint8_t v_isSharedCheck_750_; 
v___x_730_ = lean_st_ref_put(v___y_711_, v___x_729_);
v___x_731_ = lean_st_ref_take(v___y_710_);
v_mctx_732_ = lean_ctor_get(v___x_731_, 0);
v_zetaDeltaFVarIds_733_ = lean_ctor_get(v___x_731_, 2);
v_postponed_734_ = lean_ctor_get(v___x_731_, 3);
v_diag_735_ = lean_ctor_get(v___x_731_, 4);
v_isSharedCheck_750_ = !lean_is_exclusive(v___x_731_);
if (v_isSharedCheck_750_ == 0)
{
lean_object* v_unused_751_; 
v_unused_751_ = lean_ctor_get(v___x_731_, 1);
lean_dec(v_unused_751_);
v___x_737_ = v___x_731_;
v_isShared_738_ = v_isSharedCheck_750_;
goto v_resetjp_736_;
}
else
{
lean_inc(v_diag_735_);
lean_inc(v_postponed_734_);
lean_inc(v_zetaDeltaFVarIds_733_);
lean_inc(v_mctx_732_);
lean_dec(v___x_731_);
v___x_737_ = lean_box(0);
v_isShared_738_ = v_isSharedCheck_750_;
goto v_resetjp_736_;
}
v_resetjp_736_:
{
lean_object* v___x_739_; lean_object* v___x_741_; 
v___x_739_ = lean_obj_once(&l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_mkProjections_spec__9_spec__12___redArg___closed__6, &l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_mkProjections_spec__9_spec__12___redArg___closed__6_once, _init_l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_mkProjections_spec__9_spec__12___redArg___closed__6);
if (v_isShared_738_ == 0)
{
lean_ctor_set(v___x_737_, 1, v___x_739_);
v___x_741_ = v___x_737_;
goto v_reusejp_740_;
}
else
{
lean_object* v_reuseFailAlloc_749_; 
v_reuseFailAlloc_749_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_749_, 0, v_mctx_732_);
lean_ctor_set(v_reuseFailAlloc_749_, 1, v___x_739_);
lean_ctor_set(v_reuseFailAlloc_749_, 2, v_zetaDeltaFVarIds_733_);
lean_ctor_set(v_reuseFailAlloc_749_, 3, v_postponed_734_);
lean_ctor_set(v_reuseFailAlloc_749_, 4, v_diag_735_);
v___x_741_ = v_reuseFailAlloc_749_;
goto v_reusejp_740_;
}
v_reusejp_740_:
{
lean_object* v___x_742_; lean_object* v___x_743_; lean_object* v___x_744_; lean_object* v___x_745_; lean_object* v___x_746_; lean_object* v___x_747_; lean_object* v___x_748_; 
v___x_742_ = lean_st_ref_put(v___y_710_, v___x_741_);
v___x_743_ = l_Lean_Expr_const___override(v_projName_687_, v___x_691_);
v___x_744_ = l_Lean_mkAppN(v___x_743_, v_params_692_);
v___x_745_ = l_Lean_Expr_app___override(v___x_744_, v_self_693_);
v___x_746_ = l_Lean_Expr_bindingBody_x21(v_b_694_);
v___x_747_ = lean_expr_instantiate1(v___x_746_, v___x_745_);
lean_dec_ref(v___x_745_);
lean_dec_ref(v___x_746_);
v___x_748_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_748_, 0, v___x_747_);
return v___x_748_;
}
}
}
}
}
v___jp_755_:
{
if (lean_obj_tag(v___y_758_) == 0)
{
lean_dec_ref_known(v___y_758_, 1);
v___y_710_ = v___y_757_;
v___y_711_ = v___y_756_;
goto v___jp_709_;
}
else
{
lean_object* v_a_759_; lean_object* v___x_761_; uint8_t v_isShared_762_; uint8_t v_isSharedCheck_766_; 
lean_dec_ref(v_self_693_);
lean_dec(v___x_691_);
lean_dec(v_a_689_);
lean_dec(v___x_688_);
lean_dec(v_projName_687_);
lean_dec_ref(v___x_686_);
v_a_759_ = lean_ctor_get(v___y_758_, 0);
v_isSharedCheck_766_ = !lean_is_exclusive(v___y_758_);
if (v_isSharedCheck_766_ == 0)
{
v___x_761_ = v___y_758_;
v_isShared_762_ = v_isSharedCheck_766_;
goto v_resetjp_760_;
}
else
{
lean_inc(v_a_759_);
lean_dec(v___y_758_);
v___x_761_ = lean_box(0);
v_isShared_762_ = v_isSharedCheck_766_;
goto v_resetjp_760_;
}
v_resetjp_760_:
{
lean_object* v___x_764_; 
if (v_isShared_762_ == 0)
{
v___x_764_ = v___x_761_;
goto v_reusejp_763_;
}
else
{
lean_object* v_reuseFailAlloc_765_; 
v_reuseFailAlloc_765_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_765_, 0, v_a_759_);
v___x_764_ = v_reuseFailAlloc_765_;
goto v_reusejp_763_;
}
v_reusejp_763_:
{
return v___x_764_;
}
}
}
}
v___jp_767_:
{
lean_object* v___x_774_; lean_object* v___x_775_; lean_object* v___x_776_; lean_object* v___x_777_; lean_object* v___x_778_; 
v___x_774_ = lean_box(0);
lean_inc(v_projName_687_);
v___x_775_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_775_, 0, v_projName_687_);
lean_ctor_set(v___x_775_, 1, v___x_774_);
v___x_776_ = lean_alloc_ctor(0, 3, 1);
lean_ctor_set(v___x_776_, 0, v___y_772_);
lean_ctor_set(v___x_776_, 1, v___y_771_);
lean_ctor_set(v___x_776_, 2, v___x_775_);
lean_ctor_set_uint8(v___x_776_, sizeof(void*)*3, v___x_695_);
v___x_777_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_777_, 0, v___x_776_);
v___x_778_ = l_Lean_addDecl(v___x_777_, v___y_773_, v___y_768_, v___y_770_);
lean_dec_ref(v___y_768_);
v___y_756_ = v___y_770_;
v___y_757_ = v___y_769_;
v___y_758_ = v___x_778_;
goto v___jp_755_;
}
v___jp_779_:
{
uint8_t v___x_786_; lean_object* v___x_787_; lean_object* v_toCold_788_; lean_object* v_currRecDepth_789_; lean_object* v_ref_790_; uint16_t v_optionFlags_791_; uint8_t v_suppressElabErrors_792_; uint8_t v_checkDeprecated_793_; uint8_t v_isRecordingDeps_794_; lean_object* v___x_795_; lean_object* v___x_796_; lean_object* v___x_797_; lean_object* v___x_798_; lean_object* v_ref_799_; lean_object* v___x_800_; 
v___x_786_ = 0;
v___x_787_ = l_Lean_LocalContext_mkForall(v_a_696_, v___x_697_, v___y_780_, v___x_695_, v___x_786_);
lean_dec_ref(v___y_780_);
v_toCold_788_ = lean_ctor_get(v___y_784_, 0);
v_currRecDepth_789_ = lean_ctor_get(v___y_784_, 1);
v_ref_790_ = lean_ctor_get(v___y_784_, 2);
v_optionFlags_791_ = lean_ctor_get_uint16(v___y_784_, sizeof(void*)*3);
v_suppressElabErrors_792_ = lean_ctor_get_uint8(v___y_784_, sizeof(void*)*3 + 2);
v_checkDeprecated_793_ = lean_ctor_get_uint8(v___y_784_, sizeof(void*)*3 + 3);
v_isRecordingDeps_794_ = lean_ctor_get_uint8(v___y_784_, sizeof(void*)*3 + 4);
v___x_795_ = l_Lean_Expr_inferImplicit(v___x_787_, v___x_688_, v___x_695_);
v___x_796_ = l_Lean_Expr_updateForallBinderInfos(v___x_795_, v_paramInfoOverrides_698_);
lean_inc_ref(v_self_693_);
lean_inc(v_a_689_);
v___x_797_ = l_Lean_Expr_proj___override(v_n_699_, v_a_689_, v_self_693_);
v___x_798_ = l_Lean_LocalContext_mkLambda(v_a_696_, v___x_697_, v___x_797_, v___x_695_, v___x_786_);
lean_dec_ref(v___x_797_);
v_ref_799_ = l_Lean_replaceRef(v_ref_700_, v_ref_790_);
lean_inc(v_currRecDepth_789_);
lean_inc_ref(v_toCold_788_);
v___x_800_ = lean_alloc_ctor(0, 3, 5);
lean_ctor_set(v___x_800_, 0, v_toCold_788_);
lean_ctor_set(v___x_800_, 1, v_currRecDepth_789_);
lean_ctor_set(v___x_800_, 2, v_ref_799_);
lean_ctor_set_uint16(v___x_800_, sizeof(void*)*3, v_optionFlags_791_);
lean_ctor_set_uint8(v___x_800_, sizeof(void*)*3 + 2, v_suppressElabErrors_792_);
lean_ctor_set_uint8(v___x_800_, sizeof(void*)*3 + 3, v_checkDeprecated_793_);
lean_ctor_set_uint8(v___x_800_, sizeof(void*)*3 + 4, v_isRecordingDeps_794_);
if (v___y_781_ == 0)
{
lean_object* v___x_801_; lean_object* v___x_802_; 
v___x_801_ = lean_box(1);
lean_inc(v_projName_687_);
v___x_802_ = l_Lean_mkDefinitionValInferringUnsafe___at___00Lean_Meta_mkProjections_spec__6___redArg(v_projName_687_, v___x_701_, v___x_796_, v___x_798_, v___x_801_, v___y_785_);
if (lean_obj_tag(v___x_802_) == 0)
{
lean_object* v_a_803_; lean_object* v___x_804_; lean_object* v___x_805_; 
v_a_803_ = lean_ctor_get(v___x_802_, 0);
lean_inc(v_a_803_);
lean_dec_ref_known(v___x_802_, 1);
v___x_804_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_804_, 0, v_a_803_);
v___x_805_ = l_Lean_addDecl(v___x_804_, v___x_786_, v___x_800_, v___y_785_);
if (lean_obj_tag(v___x_805_) == 0)
{
lean_dec_ref_known(v___x_805_, 1);
if (v_instImplicit_690_ == 0)
{
lean_object* v___x_806_; 
lean_inc(v_projName_687_);
v___x_806_ = l_Lean_setReducibleAttribute___at___00Lean_Meta_mkProjections_spec__7(v_projName_687_, v___y_782_, v___y_783_, v___x_800_, v___y_785_);
lean_dec_ref_known(v___x_800_, 3);
v___y_756_ = v___y_785_;
v___y_757_ = v___y_783_;
v___y_758_ = v___x_806_;
goto v___jp_755_;
}
else
{
lean_dec_ref_known(v___x_800_, 3);
v___y_710_ = v___y_783_;
v___y_711_ = v___y_785_;
goto v___jp_709_;
}
}
else
{
lean_object* v_a_807_; lean_object* v___x_809_; uint8_t v_isShared_810_; uint8_t v_isSharedCheck_814_; 
lean_dec_ref_known(v___x_800_, 3);
lean_dec_ref(v_self_693_);
lean_dec(v___x_691_);
lean_dec(v_a_689_);
lean_dec(v___x_688_);
lean_dec(v_projName_687_);
lean_dec_ref(v___x_686_);
v_a_807_ = lean_ctor_get(v___x_805_, 0);
v_isSharedCheck_814_ = !lean_is_exclusive(v___x_805_);
if (v_isSharedCheck_814_ == 0)
{
v___x_809_ = v___x_805_;
v_isShared_810_ = v_isSharedCheck_814_;
goto v_resetjp_808_;
}
else
{
lean_inc(v_a_807_);
lean_dec(v___x_805_);
v___x_809_ = lean_box(0);
v_isShared_810_ = v_isSharedCheck_814_;
goto v_resetjp_808_;
}
v_resetjp_808_:
{
lean_object* v___x_812_; 
if (v_isShared_810_ == 0)
{
v___x_812_ = v___x_809_;
goto v_reusejp_811_;
}
else
{
lean_object* v_reuseFailAlloc_813_; 
v_reuseFailAlloc_813_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_813_, 0, v_a_807_);
v___x_812_ = v_reuseFailAlloc_813_;
goto v_reusejp_811_;
}
v_reusejp_811_:
{
return v___x_812_;
}
}
}
}
else
{
lean_object* v_a_815_; lean_object* v___x_817_; uint8_t v_isShared_818_; uint8_t v_isSharedCheck_822_; 
lean_dec_ref_known(v___x_800_, 3);
lean_dec_ref(v_self_693_);
lean_dec(v___x_691_);
lean_dec(v_a_689_);
lean_dec(v___x_688_);
lean_dec(v_projName_687_);
lean_dec_ref(v___x_686_);
v_a_815_ = lean_ctor_get(v___x_802_, 0);
v_isSharedCheck_822_ = !lean_is_exclusive(v___x_802_);
if (v_isSharedCheck_822_ == 0)
{
v___x_817_ = v___x_802_;
v_isShared_818_ = v_isSharedCheck_822_;
goto v_resetjp_816_;
}
else
{
lean_inc(v_a_815_);
lean_dec(v___x_802_);
v___x_817_ = lean_box(0);
v_isShared_818_ = v_isSharedCheck_822_;
goto v_resetjp_816_;
}
v_resetjp_816_:
{
lean_object* v___x_820_; 
if (v_isShared_818_ == 0)
{
v___x_820_ = v___x_817_;
goto v_reusejp_819_;
}
else
{
lean_object* v_reuseFailAlloc_821_; 
v_reuseFailAlloc_821_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_821_, 0, v_a_815_);
v___x_820_ = v_reuseFailAlloc_821_;
goto v_reusejp_819_;
}
v_reusejp_819_:
{
return v___x_820_;
}
}
}
}
else
{
lean_object* v___x_823_; lean_object* v___x_824_; lean_object* v_env_825_; uint8_t v___x_826_; 
lean_inc_ref(v___x_796_);
lean_inc(v_projName_687_);
v___x_823_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_823_, 0, v_projName_687_);
lean_ctor_set(v___x_823_, 1, v___x_701_);
lean_ctor_set(v___x_823_, 2, v___x_796_);
v___x_824_ = lean_st_ref_get(v___y_785_);
v_env_825_ = lean_ctor_get(v___x_824_, 0);
lean_inc_ref_n(v_env_825_, 2);
lean_dec(v___x_824_);
v___x_826_ = l_Lean_Environment_hasUnsafe(v_env_825_, v___x_796_);
lean_dec_ref(v___x_796_);
if (v___x_826_ == 0)
{
uint8_t v___x_827_; 
v___x_827_ = l_Lean_Environment_hasUnsafe(v_env_825_, v___x_798_);
if (v___x_827_ == 0)
{
lean_object* v___x_828_; lean_object* v___x_829_; lean_object* v___x_830_; lean_object* v___x_831_; lean_object* v___x_832_; 
v___x_828_ = lean_box(0);
lean_inc(v_projName_687_);
v___x_829_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_829_, 0, v_projName_687_);
lean_ctor_set(v___x_829_, 1, v___x_828_);
v___x_830_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_830_, 0, v___x_823_);
lean_ctor_set(v___x_830_, 1, v___x_798_);
lean_ctor_set(v___x_830_, 2, v___x_829_);
v___x_831_ = lean_alloc_ctor(2, 1, 0);
lean_ctor_set(v___x_831_, 0, v___x_830_);
v___x_832_ = l_Lean_addDecl(v___x_831_, v___x_786_, v___x_800_, v___y_785_);
lean_dec_ref_known(v___x_800_, 3);
v___y_756_ = v___y_785_;
v___y_757_ = v___y_783_;
v___y_758_ = v___x_832_;
goto v___jp_755_;
}
else
{
v___y_768_ = v___x_800_;
v___y_769_ = v___y_783_;
v___y_770_ = v___y_785_;
v___y_771_ = v___x_798_;
v___y_772_ = v___x_823_;
v___y_773_ = v___x_786_;
goto v___jp_767_;
}
}
else
{
lean_dec_ref(v_env_825_);
v___y_768_ = v___x_800_;
v___y_769_ = v___y_783_;
v___y_770_ = v___y_785_;
v___y_771_ = v___x_798_;
v___y_772_ = v___x_823_;
v___y_773_ = v___x_786_;
goto v___jp_767_;
}
}
}
v___jp_833_:
{
lean_object* v___x_834_; lean_object* v___x_835_; lean_object* v___x_836_; 
v___x_834_ = l_Lean_Expr_bindingDomain_x21(v_b_694_);
v___x_835_ = lean_expr_consume_type_annotations(v___x_834_);
lean_inc_ref(v___x_835_);
v___x_836_ = l_Lean_Meta_isProp(v___x_835_, v___y_704_, v___y_705_, v___y_706_, v___y_707_);
if (lean_obj_tag(v___x_836_) == 0)
{
if (v_a_702_ == 0)
{
lean_object* v_a_837_; uint8_t v___x_838_; 
v_a_837_ = lean_ctor_get(v___x_836_, 0);
lean_inc(v_a_837_);
lean_dec_ref_known(v___x_836_, 1);
v___x_838_ = lean_unbox(v_a_837_);
lean_dec(v_a_837_);
v___y_780_ = v___x_835_;
v___y_781_ = v___x_838_;
v___y_782_ = v___y_704_;
v___y_783_ = v___y_705_;
v___y_784_ = v___y_706_;
v___y_785_ = v___y_707_;
goto v___jp_779_;
}
else
{
lean_object* v_a_839_; uint8_t v___x_840_; 
v_a_839_ = lean_ctor_get(v___x_836_, 0);
lean_inc(v_a_839_);
lean_dec_ref_known(v___x_836_, 1);
v___x_840_ = lean_unbox(v_a_839_);
if (v___x_840_ == 0)
{
lean_object* v___x_841_; lean_object* v___x_842_; lean_object* v___x_843_; lean_object* v___x_844_; lean_object* v___x_845_; uint8_t v___x_846_; lean_object* v___x_847_; lean_object* v___x_848_; lean_object* v___x_849_; lean_object* v___x_850_; lean_object* v___x_851_; lean_object* v___x_852_; lean_object* v___x_853_; 
v___x_841_ = lean_obj_once(&l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_mkProjections_spec__10___redArg___lam__0___closed__1, &l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_mkProjections_spec__10___redArg___lam__0___closed__1_once, _init_l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_mkProjections_spec__10___redArg___lam__0___closed__1);
lean_inc(v_projName_687_);
v___x_842_ = l_Lean_MessageData_ofName(v_projName_687_);
v___x_843_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_843_, 0, v___x_841_);
lean_ctor_set(v___x_843_, 1, v___x_842_);
v___x_844_ = lean_obj_once(&l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_mkProjections_spec__10___redArg___lam__0___closed__3, &l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_mkProjections_spec__10___redArg___lam__0___closed__3_once, _init_l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_mkProjections_spec__10___redArg___lam__0___closed__3);
v___x_845_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_845_, 0, v___x_843_);
lean_ctor_set(v___x_845_, 1, v___x_844_);
v___x_846_ = lean_unbox(v_a_839_);
lean_inc(v_n_699_);
v___x_847_ = l_Lean_MessageData_ofConstName(v_n_699_, v___x_846_);
v___x_848_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_848_, 0, v___x_845_);
lean_ctor_set(v___x_848_, 1, v___x_847_);
v___x_849_ = lean_obj_once(&l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_mkProjections_spec__10___redArg___lam__0___closed__5, &l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_mkProjections_spec__10___redArg___lam__0___closed__5_once, _init_l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_mkProjections_spec__10___redArg___lam__0___closed__5);
v___x_850_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_850_, 0, v___x_848_);
lean_ctor_set(v___x_850_, 1, v___x_849_);
lean_inc_ref(v___x_835_);
v___x_851_ = l_Lean_indentExpr(v___x_835_);
v___x_852_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_852_, 0, v___x_850_);
lean_ctor_set(v___x_852_, 1, v___x_851_);
v___x_853_ = l_Lean_throwErrorAt___at___00Lean_Meta_mkProjections_spec__8___redArg(v_ref_700_, v___x_852_, v___y_704_, v___y_705_, v___y_706_, v___y_707_);
if (lean_obj_tag(v___x_853_) == 0)
{
uint8_t v___x_854_; 
lean_dec_ref_known(v___x_853_, 1);
v___x_854_ = lean_unbox(v_a_839_);
lean_dec(v_a_839_);
v___y_780_ = v___x_835_;
v___y_781_ = v___x_854_;
v___y_782_ = v___y_704_;
v___y_783_ = v___y_705_;
v___y_784_ = v___y_706_;
v___y_785_ = v___y_707_;
goto v___jp_779_;
}
else
{
lean_object* v_a_855_; lean_object* v___x_857_; uint8_t v_isShared_858_; uint8_t v_isSharedCheck_862_; 
lean_dec(v_a_839_);
lean_dec_ref(v___x_835_);
lean_dec(v___x_701_);
lean_dec(v_n_699_);
lean_dec_ref(v_self_693_);
lean_dec(v___x_691_);
lean_dec(v_a_689_);
lean_dec(v___x_688_);
lean_dec(v_projName_687_);
lean_dec_ref(v___x_686_);
v_a_855_ = lean_ctor_get(v___x_853_, 0);
v_isSharedCheck_862_ = !lean_is_exclusive(v___x_853_);
if (v_isSharedCheck_862_ == 0)
{
v___x_857_ = v___x_853_;
v_isShared_858_ = v_isSharedCheck_862_;
goto v_resetjp_856_;
}
else
{
lean_inc(v_a_855_);
lean_dec(v___x_853_);
v___x_857_ = lean_box(0);
v_isShared_858_ = v_isSharedCheck_862_;
goto v_resetjp_856_;
}
v_resetjp_856_:
{
lean_object* v___x_860_; 
if (v_isShared_858_ == 0)
{
v___x_860_ = v___x_857_;
goto v_reusejp_859_;
}
else
{
lean_object* v_reuseFailAlloc_861_; 
v_reuseFailAlloc_861_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_861_, 0, v_a_855_);
v___x_860_ = v_reuseFailAlloc_861_;
goto v_reusejp_859_;
}
v_reusejp_859_:
{
return v___x_860_;
}
}
}
}
else
{
uint8_t v___x_863_; 
v___x_863_ = lean_unbox(v_a_839_);
lean_dec(v_a_839_);
v___y_780_ = v___x_835_;
v___y_781_ = v___x_863_;
v___y_782_ = v___y_704_;
v___y_783_ = v___y_705_;
v___y_784_ = v___y_706_;
v___y_785_ = v___y_707_;
goto v___jp_779_;
}
}
}
else
{
lean_object* v_a_864_; lean_object* v___x_866_; uint8_t v_isShared_867_; uint8_t v_isSharedCheck_871_; 
lean_dec_ref(v___x_835_);
lean_dec(v___x_701_);
lean_dec(v_n_699_);
lean_dec_ref(v_self_693_);
lean_dec(v___x_691_);
lean_dec(v_a_689_);
lean_dec(v___x_688_);
lean_dec(v_projName_687_);
lean_dec_ref(v___x_686_);
v_a_864_ = lean_ctor_get(v___x_836_, 0);
v_isSharedCheck_871_ = !lean_is_exclusive(v___x_836_);
if (v_isSharedCheck_871_ == 0)
{
v___x_866_ = v___x_836_;
v_isShared_867_ = v_isSharedCheck_871_;
goto v_resetjp_865_;
}
else
{
lean_inc(v_a_864_);
lean_dec(v___x_836_);
v___x_866_ = lean_box(0);
v_isShared_867_ = v_isSharedCheck_871_;
goto v_resetjp_865_;
}
v_resetjp_865_:
{
lean_object* v___x_869_; 
if (v_isShared_867_ == 0)
{
v___x_869_ = v___x_866_;
goto v_reusejp_868_;
}
else
{
lean_object* v_reuseFailAlloc_870_; 
v_reuseFailAlloc_870_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_870_, 0, v_a_864_);
v___x_869_ = v_reuseFailAlloc_870_;
goto v_reusejp_868_;
}
v_reusejp_868_:
{
return v___x_869_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_mkProjections_spec__10___redArg___lam__0___boxed(lean_object** _args){
lean_object* v___x_893_ = _args[0];
lean_object* v_projName_894_ = _args[1];
lean_object* v___x_895_ = _args[2];
lean_object* v_a_896_ = _args[3];
lean_object* v_instImplicit_897_ = _args[4];
lean_object* v___x_898_ = _args[5];
lean_object* v_params_899_ = _args[6];
lean_object* v_self_900_ = _args[7];
lean_object* v_b_901_ = _args[8];
lean_object* v___x_902_ = _args[9];
lean_object* v_a_903_ = _args[10];
lean_object* v___x_904_ = _args[11];
lean_object* v_paramInfoOverrides_905_ = _args[12];
lean_object* v_n_906_ = _args[13];
lean_object* v_ref_907_ = _args[14];
lean_object* v___x_908_ = _args[15];
lean_object* v_a_909_ = _args[16];
lean_object* v_____r_910_ = _args[17];
lean_object* v___y_911_ = _args[18];
lean_object* v___y_912_ = _args[19];
lean_object* v___y_913_ = _args[20];
lean_object* v___y_914_ = _args[21];
lean_object* v___y_915_ = _args[22];
_start:
{
uint8_t v_instImplicit_boxed_916_; uint8_t v___x_18631__boxed_917_; uint8_t v_a_18637__boxed_918_; lean_object* v_res_919_; 
v_instImplicit_boxed_916_ = lean_unbox(v_instImplicit_897_);
v___x_18631__boxed_917_ = lean_unbox(v___x_902_);
v_a_18637__boxed_918_ = lean_unbox(v_a_909_);
v_res_919_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_mkProjections_spec__10___redArg___lam__0(v___x_893_, v_projName_894_, v___x_895_, v_a_896_, v_instImplicit_boxed_916_, v___x_898_, v_params_899_, v_self_900_, v_b_901_, v___x_18631__boxed_917_, v_a_903_, v___x_904_, v_paramInfoOverrides_905_, v_n_906_, v_ref_907_, v___x_908_, v_a_18637__boxed_918_, v_____r_910_, v___y_911_, v___y_912_, v___y_913_, v___y_914_);
lean_dec(v___y_914_);
lean_dec_ref(v___y_913_);
lean_dec(v___y_912_);
lean_dec_ref(v___y_911_);
lean_dec(v_ref_907_);
lean_dec(v_paramInfoOverrides_905_);
lean_dec_ref(v___x_904_);
lean_dec_ref(v_a_903_);
lean_dec_ref(v_b_901_);
lean_dec_ref(v_params_899_);
return v_res_919_;
}
}
static lean_object* _init_l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_mkProjections_spec__10___redArg___lam__1___closed__1(void){
_start:
{
lean_object* v___x_921_; lean_object* v___x_922_; 
v___x_921_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_mkProjections_spec__10___redArg___lam__1___closed__0));
v___x_922_ = l_Lean_stringToMessageData(v___x_921_);
return v___x_922_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_mkProjections_spec__10___redArg___lam__1(uint8_t v___x_923_, lean_object* v_projName_924_, lean_object* v_n_925_, lean_object* v_ref_926_, lean_object* v___f_927_, lean_object* v___y_928_, lean_object* v___y_929_, lean_object* v___y_930_, lean_object* v___y_931_){
_start:
{
if (v___x_923_ == 0)
{
lean_object* v___x_933_; lean_object* v___x_934_; lean_object* v___x_935_; lean_object* v___x_936_; lean_object* v___x_937_; lean_object* v___x_938_; lean_object* v___x_939_; lean_object* v___x_940_; lean_object* v___x_941_; lean_object* v___x_942_; 
v___x_933_ = lean_obj_once(&l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_mkProjections_spec__10___redArg___lam__0___closed__1, &l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_mkProjections_spec__10___redArg___lam__0___closed__1_once, _init_l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_mkProjections_spec__10___redArg___lam__0___closed__1);
v___x_934_ = l_Lean_MessageData_ofName(v_projName_924_);
v___x_935_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_935_, 0, v___x_933_);
lean_ctor_set(v___x_935_, 1, v___x_934_);
v___x_936_ = lean_obj_once(&l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_mkProjections_spec__10___redArg___lam__0___closed__7, &l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_mkProjections_spec__10___redArg___lam__0___closed__7_once, _init_l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_mkProjections_spec__10___redArg___lam__0___closed__7);
v___x_937_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_937_, 0, v___x_935_);
lean_ctor_set(v___x_937_, 1, v___x_936_);
v___x_938_ = l_Lean_MessageData_ofConstName(v_n_925_, v___x_923_);
v___x_939_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_939_, 0, v___x_937_);
lean_ctor_set(v___x_939_, 1, v___x_938_);
v___x_940_ = lean_obj_once(&l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_mkProjections_spec__10___redArg___lam__1___closed__1, &l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_mkProjections_spec__10___redArg___lam__1___closed__1_once, _init_l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_mkProjections_spec__10___redArg___lam__1___closed__1);
v___x_941_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_941_, 0, v___x_939_);
lean_ctor_set(v___x_941_, 1, v___x_940_);
v___x_942_ = l_Lean_throwErrorAt___at___00Lean_Meta_mkProjections_spec__8___redArg(v_ref_926_, v___x_941_, v___y_928_, v___y_929_, v___y_930_, v___y_931_);
if (lean_obj_tag(v___x_942_) == 0)
{
lean_object* v_a_943_; lean_object* v___x_944_; 
v_a_943_ = lean_ctor_get(v___x_942_, 0);
lean_inc(v_a_943_);
lean_dec_ref_known(v___x_942_, 1);
lean_inc(v___y_931_);
lean_inc_ref(v___y_930_);
lean_inc(v___y_929_);
lean_inc_ref(v___y_928_);
v___x_944_ = lean_apply_6(v___f_927_, v_a_943_, v___y_928_, v___y_929_, v___y_930_, v___y_931_, lean_box(0));
return v___x_944_;
}
else
{
lean_object* v_a_945_; lean_object* v___x_947_; uint8_t v_isShared_948_; uint8_t v_isSharedCheck_952_; 
lean_dec_ref(v___f_927_);
v_a_945_ = lean_ctor_get(v___x_942_, 0);
v_isSharedCheck_952_ = !lean_is_exclusive(v___x_942_);
if (v_isSharedCheck_952_ == 0)
{
v___x_947_ = v___x_942_;
v_isShared_948_ = v_isSharedCheck_952_;
goto v_resetjp_946_;
}
else
{
lean_inc(v_a_945_);
lean_dec(v___x_942_);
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
lean_object* v___x_953_; lean_object* v___x_954_; 
lean_dec(v_n_925_);
lean_dec(v_projName_924_);
v___x_953_ = lean_box(0);
lean_inc(v___y_931_);
lean_inc_ref(v___y_930_);
lean_inc(v___y_929_);
lean_inc_ref(v___y_928_);
v___x_954_ = lean_apply_6(v___f_927_, v___x_953_, v___y_928_, v___y_929_, v___y_930_, v___y_931_, lean_box(0));
return v___x_954_;
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_mkProjections_spec__10___redArg___lam__1___boxed(lean_object* v___x_955_, lean_object* v_projName_956_, lean_object* v_n_957_, lean_object* v_ref_958_, lean_object* v___f_959_, lean_object* v___y_960_, lean_object* v___y_961_, lean_object* v___y_962_, lean_object* v___y_963_, lean_object* v___y_964_){
_start:
{
uint8_t v___x_19030__boxed_965_; lean_object* v_res_966_; 
v___x_19030__boxed_965_ = lean_unbox(v___x_955_);
v_res_966_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_mkProjections_spec__10___redArg___lam__1(v___x_19030__boxed_965_, v_projName_956_, v_n_957_, v_ref_958_, v___f_959_, v___y_960_, v___y_961_, v___y_962_, v___y_963_);
lean_dec(v___y_963_);
lean_dec_ref(v___y_962_);
lean_dec(v___y_961_);
lean_dec_ref(v___y_960_);
lean_dec(v_ref_958_);
return v_res_966_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_mkProjections_spec__10___redArg(lean_object* v_upperBound_967_, lean_object* v_projDecls_968_, lean_object* v___x_969_, lean_object* v___x_970_, uint8_t v_instImplicit_971_, lean_object* v___x_972_, lean_object* v_params_973_, lean_object* v_self_974_, lean_object* v_a_975_, lean_object* v___x_976_, lean_object* v_n_977_, lean_object* v___x_978_, uint8_t v_a_979_, lean_object* v_a_980_, lean_object* v_b_981_, lean_object* v___y_982_, lean_object* v___y_983_, lean_object* v___y_984_, lean_object* v___y_985_){
_start:
{
uint8_t v___x_987_; 
v___x_987_ = lean_nat_dec_lt(v_a_980_, v_upperBound_967_);
if (v___x_987_ == 0)
{
lean_object* v___x_988_; 
lean_dec(v_a_980_);
lean_dec(v___x_978_);
lean_dec(v_n_977_);
lean_dec_ref(v___x_976_);
lean_dec_ref(v_a_975_);
lean_dec_ref(v_self_974_);
lean_dec_ref(v_params_973_);
lean_dec(v___x_972_);
lean_dec(v___x_970_);
lean_dec_ref(v___x_969_);
v___x_988_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_988_, 0, v_b_981_);
return v___x_988_;
}
else
{
lean_object* v___x_989_; lean_object* v_ref_990_; lean_object* v_projName_991_; lean_object* v_paramInfoOverrides_992_; lean_object* v___x_993_; lean_object* v___x_994_; lean_object* v___x_995_; lean_object* v___f_996_; uint8_t v___x_997_; lean_object* v___x_998_; lean_object* v___y_999_; uint8_t v___x_1000_; lean_object* v___x_1001_; 
v___x_989_ = lean_array_fget_borrowed(v_projDecls_968_, v_a_980_);
v_ref_990_ = lean_ctor_get(v___x_989_, 0);
v_projName_991_ = lean_ctor_get(v___x_989_, 1);
v_paramInfoOverrides_992_ = lean_ctor_get(v___x_989_, 2);
v___x_993_ = lean_box(v_instImplicit_971_);
v___x_994_ = lean_box(v___x_987_);
v___x_995_ = lean_box(v_a_979_);
lean_inc(v___x_978_);
lean_inc_n(v_ref_990_, 2);
lean_inc_n(v_n_977_, 2);
lean_inc(v_paramInfoOverrides_992_);
lean_inc_ref(v___x_976_);
lean_inc_ref(v_a_975_);
lean_inc_ref(v_b_981_);
lean_inc_ref(v_self_974_);
lean_inc_ref(v_params_973_);
lean_inc(v___x_972_);
lean_inc(v_a_980_);
lean_inc(v___x_970_);
lean_inc_n(v_projName_991_, 2);
lean_inc_ref(v___x_969_);
v___f_996_ = lean_alloc_closure((void*)(l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_mkProjections_spec__10___redArg___lam__0___boxed), 23, 17);
lean_closure_set(v___f_996_, 0, v___x_969_);
lean_closure_set(v___f_996_, 1, v_projName_991_);
lean_closure_set(v___f_996_, 2, v___x_970_);
lean_closure_set(v___f_996_, 3, v_a_980_);
lean_closure_set(v___f_996_, 4, v___x_993_);
lean_closure_set(v___f_996_, 5, v___x_972_);
lean_closure_set(v___f_996_, 6, v_params_973_);
lean_closure_set(v___f_996_, 7, v_self_974_);
lean_closure_set(v___f_996_, 8, v_b_981_);
lean_closure_set(v___f_996_, 9, v___x_994_);
lean_closure_set(v___f_996_, 10, v_a_975_);
lean_closure_set(v___f_996_, 11, v___x_976_);
lean_closure_set(v___f_996_, 12, v_paramInfoOverrides_992_);
lean_closure_set(v___f_996_, 13, v_n_977_);
lean_closure_set(v___f_996_, 14, v_ref_990_);
lean_closure_set(v___f_996_, 15, v___x_978_);
lean_closure_set(v___f_996_, 16, v___x_995_);
v___x_997_ = l_Lean_Expr_isForall(v_b_981_);
lean_dec_ref(v_b_981_);
v___x_998_ = lean_box(v___x_997_);
v___y_999_ = lean_alloc_closure((void*)(l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_mkProjections_spec__10___redArg___lam__1___boxed), 10, 5);
lean_closure_set(v___y_999_, 0, v___x_998_);
lean_closure_set(v___y_999_, 1, v_projName_991_);
lean_closure_set(v___y_999_, 2, v_n_977_);
lean_closure_set(v___y_999_, 3, v_ref_990_);
lean_closure_set(v___y_999_, 4, v___f_996_);
v___x_1000_ = l_Lean_isPrivateName(v_projName_991_);
v___x_1001_ = l_Lean_withoutExporting___at___00Lean_Meta_mkProjections_spec__9___redArg(v___y_999_, v___x_1000_, v___y_982_, v___y_983_, v___y_984_, v___y_985_);
if (lean_obj_tag(v___x_1001_) == 0)
{
lean_object* v_a_1002_; lean_object* v___x_1003_; lean_object* v___x_1004_; 
v_a_1002_ = lean_ctor_get(v___x_1001_, 0);
lean_inc(v_a_1002_);
lean_dec_ref_known(v___x_1001_, 1);
v___x_1003_ = lean_unsigned_to_nat(1u);
v___x_1004_ = lean_nat_add(v_a_980_, v___x_1003_);
lean_dec(v_a_980_);
v_a_980_ = v___x_1004_;
v_b_981_ = v_a_1002_;
goto _start;
}
else
{
lean_dec(v_a_980_);
lean_dec(v___x_978_);
lean_dec(v_n_977_);
lean_dec_ref(v___x_976_);
lean_dec_ref(v_a_975_);
lean_dec_ref(v_self_974_);
lean_dec_ref(v_params_973_);
lean_dec(v___x_972_);
lean_dec(v___x_970_);
lean_dec_ref(v___x_969_);
return v___x_1001_;
}
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_mkProjections_spec__10___redArg___boxed(lean_object** _args){
lean_object* v_upperBound_1006_ = _args[0];
lean_object* v_projDecls_1007_ = _args[1];
lean_object* v___x_1008_ = _args[2];
lean_object* v___x_1009_ = _args[3];
lean_object* v_instImplicit_1010_ = _args[4];
lean_object* v___x_1011_ = _args[5];
lean_object* v_params_1012_ = _args[6];
lean_object* v_self_1013_ = _args[7];
lean_object* v_a_1014_ = _args[8];
lean_object* v___x_1015_ = _args[9];
lean_object* v_n_1016_ = _args[10];
lean_object* v___x_1017_ = _args[11];
lean_object* v_a_1018_ = _args[12];
lean_object* v_a_1019_ = _args[13];
lean_object* v_b_1020_ = _args[14];
lean_object* v___y_1021_ = _args[15];
lean_object* v___y_1022_ = _args[16];
lean_object* v___y_1023_ = _args[17];
lean_object* v___y_1024_ = _args[18];
lean_object* v___y_1025_ = _args[19];
_start:
{
uint8_t v_instImplicit_boxed_1026_; uint8_t v_a_19111__boxed_1027_; lean_object* v_res_1028_; 
v_instImplicit_boxed_1026_ = lean_unbox(v_instImplicit_1010_);
v_a_19111__boxed_1027_ = lean_unbox(v_a_1018_);
v_res_1028_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_mkProjections_spec__10___redArg(v_upperBound_1006_, v_projDecls_1007_, v___x_1008_, v___x_1009_, v_instImplicit_boxed_1026_, v___x_1011_, v_params_1012_, v_self_1013_, v_a_1014_, v___x_1015_, v_n_1016_, v___x_1017_, v_a_19111__boxed_1027_, v_a_1019_, v_b_1020_, v___y_1021_, v___y_1022_, v___y_1023_, v___y_1024_);
lean_dec(v___y_1024_);
lean_dec_ref(v___y_1023_);
lean_dec(v___y_1022_);
lean_dec_ref(v___y_1021_);
lean_dec_ref(v_projDecls_1007_);
lean_dec(v_upperBound_1006_);
return v_res_1028_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_mkProjections_spec__3___redArg(uint8_t v_instImplicit_1029_, lean_object* v_as_1030_, size_t v_sz_1031_, size_t v_i_1032_, lean_object* v_b_1033_, lean_object* v___y_1034_, lean_object* v___y_1035_, lean_object* v___y_1036_){
_start:
{
lean_object* v_a_1039_; uint8_t v___x_1043_; 
v___x_1043_ = lean_usize_dec_lt(v_i_1032_, v_sz_1031_);
if (v___x_1043_ == 0)
{
lean_object* v___x_1044_; 
v___x_1044_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1044_, 0, v_b_1033_);
return v___x_1044_;
}
else
{
lean_object* v_a_1045_; lean_object* v___x_1046_; lean_object* v___x_1047_; 
v_a_1045_ = lean_array_uget_borrowed(v_as_1030_, v_i_1032_);
v___x_1046_ = l_Lean_Expr_fvarId_x21(v_a_1045_);
lean_inc(v___x_1046_);
v___x_1047_ = l_Lean_FVarId_getDecl___redArg(v___x_1046_, v___y_1034_, v___y_1035_, v___y_1036_);
if (lean_obj_tag(v___x_1047_) == 0)
{
lean_object* v_a_1048_; uint8_t v___x_1049_; uint8_t v___x_1050_; 
v_a_1048_ = lean_ctor_get(v___x_1047_, 0);
lean_inc(v_a_1048_);
lean_dec_ref_known(v___x_1047_, 1);
v___x_1049_ = l_Lean_LocalDecl_binderInfo(v_a_1048_);
v___x_1050_ = l_Lean_BinderInfo_isInstImplicit(v___x_1049_);
if (v___x_1050_ == 0)
{
lean_object* v___x_1054_; uint8_t v___x_1055_; 
v___x_1054_ = l_Lean_LocalDecl_type(v_a_1048_);
lean_dec(v_a_1048_);
v___x_1055_ = l_Lean_Expr_isOutParam(v___x_1054_);
lean_dec_ref(v___x_1054_);
if (v___x_1055_ == 0)
{
uint8_t v___x_1056_; lean_object* v___x_1057_; 
v___x_1056_ = 0;
v___x_1057_ = l_Lean_LocalContext_setBinderInfo(v_b_1033_, v___x_1046_, v___x_1056_);
lean_dec(v___x_1046_);
v_a_1039_ = v___x_1057_;
goto v___jp_1038_;
}
else
{
goto v___jp_1051_;
}
}
else
{
lean_dec(v_a_1048_);
goto v___jp_1051_;
}
v___jp_1051_:
{
if (v___x_1050_ == 0)
{
lean_dec(v___x_1046_);
v_a_1039_ = v_b_1033_;
goto v___jp_1038_;
}
else
{
if (v_instImplicit_1029_ == 0)
{
lean_dec(v___x_1046_);
v_a_1039_ = v_b_1033_;
goto v___jp_1038_;
}
else
{
uint8_t v___x_1052_; lean_object* v___x_1053_; 
v___x_1052_ = 1;
v___x_1053_ = l_Lean_LocalContext_setBinderInfo(v_b_1033_, v___x_1046_, v___x_1052_);
lean_dec(v___x_1046_);
v_a_1039_ = v___x_1053_;
goto v___jp_1038_;
}
}
}
}
else
{
lean_object* v_a_1058_; lean_object* v___x_1060_; uint8_t v_isShared_1061_; uint8_t v_isSharedCheck_1065_; 
lean_dec(v___x_1046_);
lean_dec_ref(v_b_1033_);
v_a_1058_ = lean_ctor_get(v___x_1047_, 0);
v_isSharedCheck_1065_ = !lean_is_exclusive(v___x_1047_);
if (v_isSharedCheck_1065_ == 0)
{
v___x_1060_ = v___x_1047_;
v_isShared_1061_ = v_isSharedCheck_1065_;
goto v_resetjp_1059_;
}
else
{
lean_inc(v_a_1058_);
lean_dec(v___x_1047_);
v___x_1060_ = lean_box(0);
v_isShared_1061_ = v_isSharedCheck_1065_;
goto v_resetjp_1059_;
}
v_resetjp_1059_:
{
lean_object* v___x_1063_; 
if (v_isShared_1061_ == 0)
{
v___x_1063_ = v___x_1060_;
goto v_reusejp_1062_;
}
else
{
lean_object* v_reuseFailAlloc_1064_; 
v_reuseFailAlloc_1064_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1064_, 0, v_a_1058_);
v___x_1063_ = v_reuseFailAlloc_1064_;
goto v_reusejp_1062_;
}
v_reusejp_1062_:
{
return v___x_1063_;
}
}
}
}
v___jp_1038_:
{
size_t v___x_1040_; size_t v___x_1041_; 
v___x_1040_ = ((size_t)1ULL);
v___x_1041_ = lean_usize_add(v_i_1032_, v___x_1040_);
v_i_1032_ = v___x_1041_;
v_b_1033_ = v_a_1039_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_mkProjections_spec__3___redArg___boxed(lean_object* v_instImplicit_1066_, lean_object* v_as_1067_, lean_object* v_sz_1068_, lean_object* v_i_1069_, lean_object* v_b_1070_, lean_object* v___y_1071_, lean_object* v___y_1072_, lean_object* v___y_1073_, lean_object* v___y_1074_){
_start:
{
uint8_t v_instImplicit_boxed_1075_; size_t v_sz_boxed_1076_; size_t v_i_boxed_1077_; lean_object* v_res_1078_; 
v_instImplicit_boxed_1075_ = lean_unbox(v_instImplicit_1066_);
v_sz_boxed_1076_ = lean_unbox_usize(v_sz_1068_);
lean_dec(v_sz_1068_);
v_i_boxed_1077_ = lean_unbox_usize(v_i_1069_);
lean_dec(v_i_1069_);
v_res_1078_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_mkProjections_spec__3___redArg(v_instImplicit_boxed_1075_, v_as_1067_, v_sz_boxed_1076_, v_i_boxed_1077_, v_b_1070_, v___y_1071_, v___y_1072_, v___y_1073_);
lean_dec(v___y_1073_);
lean_dec_ref(v___y_1072_);
lean_dec_ref(v___y_1071_);
lean_dec_ref(v_as_1067_);
return v_res_1078_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_mkProjections___lam__0(lean_object* v_params_1079_, uint8_t v_instImplicit_1080_, lean_object* v_projDecls_1081_, lean_object* v_toConstantVal_1082_, lean_object* v_numParams_1083_, lean_object* v___x_1084_, lean_object* v_n_1085_, lean_object* v_levelParams_1086_, uint8_t v_a_1087_, lean_object* v_ctorType_1088_, lean_object* v_self_1089_, lean_object* v___y_1090_, lean_object* v___y_1091_, lean_object* v___y_1092_, lean_object* v___y_1093_){
_start:
{
lean_object* v_lctx_1095_; lean_object* v___x_1096_; size_t v_sz_1097_; size_t v___x_1098_; lean_object* v___x_1099_; 
v_lctx_1095_ = lean_ctor_get(v___y_1090_, 2);
lean_inc_ref(v_self_1089_);
lean_inc_ref(v_params_1079_);
v___x_1096_ = lean_array_push(v_params_1079_, v_self_1089_);
v_sz_1097_ = lean_array_size(v_params_1079_);
v___x_1098_ = ((size_t)0ULL);
lean_inc_ref(v_lctx_1095_);
v___x_1099_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_mkProjections_spec__3___redArg(v_instImplicit_1080_, v_params_1079_, v_sz_1097_, v___x_1098_, v_lctx_1095_, v___y_1090_, v___y_1092_, v___y_1093_);
if (lean_obj_tag(v___x_1099_) == 0)
{
lean_object* v_a_1100_; lean_object* v___x_1101_; lean_object* v___x_1102_; lean_object* v___x_1103_; 
v_a_1100_ = lean_ctor_get(v___x_1099_, 0);
lean_inc(v_a_1100_);
lean_dec_ref_known(v___x_1099_, 1);
v___x_1101_ = lean_array_get_size(v_projDecls_1081_);
v___x_1102_ = lean_unsigned_to_nat(0u);
v___x_1103_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_mkProjections_spec__10___redArg(v___x_1101_, v_projDecls_1081_, v_toConstantVal_1082_, v_numParams_1083_, v_instImplicit_1080_, v___x_1084_, v_params_1079_, v_self_1089_, v_a_1100_, v___x_1096_, v_n_1085_, v_levelParams_1086_, v_a_1087_, v___x_1102_, v_ctorType_1088_, v___y_1090_, v___y_1091_, v___y_1092_, v___y_1093_);
if (lean_obj_tag(v___x_1103_) == 0)
{
lean_object* v___x_1105_; uint8_t v_isShared_1106_; uint8_t v_isSharedCheck_1111_; 
v_isSharedCheck_1111_ = !lean_is_exclusive(v___x_1103_);
if (v_isSharedCheck_1111_ == 0)
{
lean_object* v_unused_1112_; 
v_unused_1112_ = lean_ctor_get(v___x_1103_, 0);
lean_dec(v_unused_1112_);
v___x_1105_ = v___x_1103_;
v_isShared_1106_ = v_isSharedCheck_1111_;
goto v_resetjp_1104_;
}
else
{
lean_dec(v___x_1103_);
v___x_1105_ = lean_box(0);
v_isShared_1106_ = v_isSharedCheck_1111_;
goto v_resetjp_1104_;
}
v_resetjp_1104_:
{
lean_object* v___x_1107_; lean_object* v___x_1109_; 
v___x_1107_ = lean_box(0);
if (v_isShared_1106_ == 0)
{
lean_ctor_set(v___x_1105_, 0, v___x_1107_);
v___x_1109_ = v___x_1105_;
goto v_reusejp_1108_;
}
else
{
lean_object* v_reuseFailAlloc_1110_; 
v_reuseFailAlloc_1110_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1110_, 0, v___x_1107_);
v___x_1109_ = v_reuseFailAlloc_1110_;
goto v_reusejp_1108_;
}
v_reusejp_1108_:
{
return v___x_1109_;
}
}
}
else
{
lean_object* v_a_1113_; lean_object* v___x_1115_; uint8_t v_isShared_1116_; uint8_t v_isSharedCheck_1120_; 
v_a_1113_ = lean_ctor_get(v___x_1103_, 0);
v_isSharedCheck_1120_ = !lean_is_exclusive(v___x_1103_);
if (v_isSharedCheck_1120_ == 0)
{
v___x_1115_ = v___x_1103_;
v_isShared_1116_ = v_isSharedCheck_1120_;
goto v_resetjp_1114_;
}
else
{
lean_inc(v_a_1113_);
lean_dec(v___x_1103_);
v___x_1115_ = lean_box(0);
v_isShared_1116_ = v_isSharedCheck_1120_;
goto v_resetjp_1114_;
}
v_resetjp_1114_:
{
lean_object* v___x_1118_; 
if (v_isShared_1116_ == 0)
{
v___x_1118_ = v___x_1115_;
goto v_reusejp_1117_;
}
else
{
lean_object* v_reuseFailAlloc_1119_; 
v_reuseFailAlloc_1119_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1119_, 0, v_a_1113_);
v___x_1118_ = v_reuseFailAlloc_1119_;
goto v_reusejp_1117_;
}
v_reusejp_1117_:
{
return v___x_1118_;
}
}
}
}
else
{
lean_object* v_a_1121_; lean_object* v___x_1123_; uint8_t v_isShared_1124_; uint8_t v_isSharedCheck_1128_; 
lean_dec_ref(v___x_1096_);
lean_dec_ref(v_self_1089_);
lean_dec_ref(v_ctorType_1088_);
lean_dec(v_levelParams_1086_);
lean_dec(v_n_1085_);
lean_dec(v___x_1084_);
lean_dec(v_numParams_1083_);
lean_dec_ref(v_toConstantVal_1082_);
lean_dec_ref(v_params_1079_);
v_a_1121_ = lean_ctor_get(v___x_1099_, 0);
v_isSharedCheck_1128_ = !lean_is_exclusive(v___x_1099_);
if (v_isSharedCheck_1128_ == 0)
{
v___x_1123_ = v___x_1099_;
v_isShared_1124_ = v_isSharedCheck_1128_;
goto v_resetjp_1122_;
}
else
{
lean_inc(v_a_1121_);
lean_dec(v___x_1099_);
v___x_1123_ = lean_box(0);
v_isShared_1124_ = v_isSharedCheck_1128_;
goto v_resetjp_1122_;
}
v_resetjp_1122_:
{
lean_object* v___x_1126_; 
if (v_isShared_1124_ == 0)
{
v___x_1126_ = v___x_1123_;
goto v_reusejp_1125_;
}
else
{
lean_object* v_reuseFailAlloc_1127_; 
v_reuseFailAlloc_1127_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1127_, 0, v_a_1121_);
v___x_1126_ = v_reuseFailAlloc_1127_;
goto v_reusejp_1125_;
}
v_reusejp_1125_:
{
return v___x_1126_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_mkProjections___lam__0___boxed(lean_object* v_params_1129_, lean_object* v_instImplicit_1130_, lean_object* v_projDecls_1131_, lean_object* v_toConstantVal_1132_, lean_object* v_numParams_1133_, lean_object* v___x_1134_, lean_object* v_n_1135_, lean_object* v_levelParams_1136_, lean_object* v_a_1137_, lean_object* v_ctorType_1138_, lean_object* v_self_1139_, lean_object* v___y_1140_, lean_object* v___y_1141_, lean_object* v___y_1142_, lean_object* v___y_1143_, lean_object* v___y_1144_){
_start:
{
uint8_t v_instImplicit_boxed_1145_; uint8_t v_a_19249__boxed_1146_; lean_object* v_res_1147_; 
v_instImplicit_boxed_1145_ = lean_unbox(v_instImplicit_1130_);
v_a_19249__boxed_1146_ = lean_unbox(v_a_1137_);
v_res_1147_ = l_Lean_Meta_mkProjections___lam__0(v_params_1129_, v_instImplicit_boxed_1145_, v_projDecls_1131_, v_toConstantVal_1132_, v_numParams_1133_, v___x_1134_, v_n_1135_, v_levelParams_1136_, v_a_19249__boxed_1146_, v_ctorType_1138_, v_self_1139_, v___y_1140_, v___y_1141_, v___y_1142_, v___y_1143_);
lean_dec(v___y_1143_);
lean_dec_ref(v___y_1142_);
lean_dec(v___y_1141_);
lean_dec_ref(v___y_1140_);
lean_dec_ref(v_projDecls_1131_);
return v_res_1147_;
}
}
static lean_object* _init_l_Lean_Meta_mkProjections___lam__1___closed__3(void){
_start:
{
lean_object* v___x_1152_; lean_object* v___x_1153_; 
v___x_1152_ = ((lean_object*)(l_Lean_Meta_mkProjections___lam__1___closed__2));
v___x_1153_ = l_Lean_stringToMessageData(v___x_1152_);
return v___x_1153_;
}
}
static lean_object* _init_l_Lean_Meta_mkProjections___lam__1___closed__5(void){
_start:
{
lean_object* v___x_1155_; lean_object* v___x_1156_; 
v___x_1155_ = ((lean_object*)(l_Lean_Meta_mkProjections___lam__1___closed__4));
v___x_1156_ = l_Lean_stringToMessageData(v___x_1155_);
return v___x_1156_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_mkProjections___lam__1(uint8_t v_instImplicit_1157_, lean_object* v_projDecls_1158_, lean_object* v_toConstantVal_1159_, lean_object* v_numParams_1160_, lean_object* v___x_1161_, lean_object* v_n_1162_, lean_object* v_levelParams_1163_, uint8_t v_a_1164_, lean_object* v_params_1165_, lean_object* v_ctorType_1166_, lean_object* v___y_1167_, lean_object* v___y_1168_, lean_object* v___y_1169_, lean_object* v___y_1170_){
_start:
{
lean_object* v___y_1173_; lean_object* v___y_1174_; lean_object* v___y_1175_; lean_object* v___y_1176_; lean_object* v___y_1177_; lean_object* v___y_1178_; uint8_t v___y_1179_; lean_object* v___x_1183_; lean_object* v___x_1184_; lean_object* v___f_1185_; lean_object* v___x_1191_; uint8_t v___x_1192_; 
v___x_1183_ = lean_box(v_instImplicit_1157_);
v___x_1184_ = lean_box(v_a_1164_);
lean_inc(v_n_1162_);
lean_inc(v___x_1161_);
lean_inc(v_numParams_1160_);
lean_inc_ref(v_params_1165_);
v___f_1185_ = lean_alloc_closure((void*)(l_Lean_Meta_mkProjections___lam__0___boxed), 16, 10);
lean_closure_set(v___f_1185_, 0, v_params_1165_);
lean_closure_set(v___f_1185_, 1, v___x_1183_);
lean_closure_set(v___f_1185_, 2, v_projDecls_1158_);
lean_closure_set(v___f_1185_, 3, v_toConstantVal_1159_);
lean_closure_set(v___f_1185_, 4, v_numParams_1160_);
lean_closure_set(v___f_1185_, 5, v___x_1161_);
lean_closure_set(v___f_1185_, 6, v_n_1162_);
lean_closure_set(v___f_1185_, 7, v_levelParams_1163_);
lean_closure_set(v___f_1185_, 8, v___x_1184_);
lean_closure_set(v___f_1185_, 9, v_ctorType_1166_);
v___x_1191_ = lean_array_get_size(v_params_1165_);
v___x_1192_ = lean_nat_dec_eq(v___x_1191_, v_numParams_1160_);
lean_dec(v_numParams_1160_);
if (v___x_1192_ == 0)
{
lean_object* v___x_1193_; lean_object* v___x_1194_; lean_object* v___x_1195_; lean_object* v___x_1196_; lean_object* v___x_1197_; lean_object* v___x_1198_; 
lean_dec_ref(v___f_1185_);
lean_dec_ref(v_params_1165_);
lean_dec(v___x_1161_);
v___x_1193_ = lean_obj_once(&l_Lean_Meta_mkProjections___lam__1___closed__3, &l_Lean_Meta_mkProjections___lam__1___closed__3_once, _init_l_Lean_Meta_mkProjections___lam__1___closed__3);
v___x_1194_ = l_Lean_MessageData_ofConstName(v_n_1162_, v___x_1192_);
v___x_1195_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_1195_, 0, v___x_1193_);
lean_ctor_set(v___x_1195_, 1, v___x_1194_);
v___x_1196_ = lean_obj_once(&l_Lean_Meta_mkProjections___lam__1___closed__5, &l_Lean_Meta_mkProjections___lam__1___closed__5_once, _init_l_Lean_Meta_mkProjections___lam__1___closed__5);
v___x_1197_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_1197_, 0, v___x_1195_);
lean_ctor_set(v___x_1197_, 1, v___x_1196_);
v___x_1198_ = l_Lean_throwError___at___00Lean_Meta_getStructureName_spec__0___redArg(v___x_1197_, v___y_1167_, v___y_1168_, v___y_1169_, v___y_1170_);
return v___x_1198_;
}
else
{
goto v___jp_1186_;
}
v___jp_1172_:
{
lean_object* v___x_1180_; uint8_t v___x_1181_; lean_object* v___x_1182_; 
v___x_1180_ = ((lean_object*)(l_Lean_Meta_mkProjections___lam__1___closed__1));
v___x_1181_ = 0;
v___x_1182_ = l_Lean_Meta_withLocalDecl___at___00Lean_Meta_mkProjections_spec__11___redArg(v___x_1180_, v___y_1179_, v___y_1178_, v___y_1176_, v___x_1181_, v___y_1173_, v___y_1177_, v___y_1175_, v___y_1174_);
return v___x_1182_;
}
v___jp_1186_:
{
lean_object* v___x_1187_; lean_object* v___x_1188_; 
v___x_1187_ = l_Lean_Expr_const___override(v_n_1162_, v___x_1161_);
v___x_1188_ = l_Lean_mkAppN(v___x_1187_, v_params_1165_);
lean_dec_ref(v_params_1165_);
if (v_instImplicit_1157_ == 0)
{
uint8_t v___x_1189_; 
v___x_1189_ = 0;
v___y_1173_ = v___y_1167_;
v___y_1174_ = v___y_1170_;
v___y_1175_ = v___y_1169_;
v___y_1176_ = v___f_1185_;
v___y_1177_ = v___y_1168_;
v___y_1178_ = v___x_1188_;
v___y_1179_ = v___x_1189_;
goto v___jp_1172_;
}
else
{
uint8_t v___x_1190_; 
v___x_1190_ = 3;
v___y_1173_ = v___y_1167_;
v___y_1174_ = v___y_1170_;
v___y_1175_ = v___y_1169_;
v___y_1176_ = v___f_1185_;
v___y_1177_ = v___y_1168_;
v___y_1178_ = v___x_1188_;
v___y_1179_ = v___x_1190_;
goto v___jp_1172_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_mkProjections___lam__1___boxed(lean_object* v_instImplicit_1199_, lean_object* v_projDecls_1200_, lean_object* v_toConstantVal_1201_, lean_object* v_numParams_1202_, lean_object* v___x_1203_, lean_object* v_n_1204_, lean_object* v_levelParams_1205_, lean_object* v_a_1206_, lean_object* v_params_1207_, lean_object* v_ctorType_1208_, lean_object* v___y_1209_, lean_object* v___y_1210_, lean_object* v___y_1211_, lean_object* v___y_1212_, lean_object* v___y_1213_){
_start:
{
uint8_t v_instImplicit_boxed_1214_; uint8_t v_a_19353__boxed_1215_; lean_object* v_res_1216_; 
v_instImplicit_boxed_1214_ = lean_unbox(v_instImplicit_1199_);
v_a_19353__boxed_1215_ = lean_unbox(v_a_1206_);
v_res_1216_ = l_Lean_Meta_mkProjections___lam__1(v_instImplicit_boxed_1214_, v_projDecls_1200_, v_toConstantVal_1201_, v_numParams_1202_, v___x_1203_, v_n_1204_, v_levelParams_1205_, v_a_19353__boxed_1215_, v_params_1207_, v_ctorType_1208_, v___y_1209_, v___y_1210_, v___y_1211_, v___y_1212_);
lean_dec(v___y_1212_);
lean_dec_ref(v___y_1211_);
lean_dec(v___y_1210_);
lean_dec_ref(v___y_1209_);
return v_res_1216_;
}
}
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00Lean_Meta_mkProjections_spec__2(lean_object* v_a_1217_, lean_object* v_a_1218_){
_start:
{
if (lean_obj_tag(v_a_1217_) == 0)
{
lean_object* v___x_1219_; 
v___x_1219_ = l_List_reverse___redArg(v_a_1218_);
return v___x_1219_;
}
else
{
lean_object* v_head_1220_; lean_object* v_tail_1221_; lean_object* v___x_1223_; uint8_t v_isShared_1224_; uint8_t v_isSharedCheck_1230_; 
v_head_1220_ = lean_ctor_get(v_a_1217_, 0);
v_tail_1221_ = lean_ctor_get(v_a_1217_, 1);
v_isSharedCheck_1230_ = !lean_is_exclusive(v_a_1217_);
if (v_isSharedCheck_1230_ == 0)
{
v___x_1223_ = v_a_1217_;
v_isShared_1224_ = v_isSharedCheck_1230_;
goto v_resetjp_1222_;
}
else
{
lean_inc(v_tail_1221_);
lean_inc(v_head_1220_);
lean_dec(v_a_1217_);
v___x_1223_ = lean_box(0);
v_isShared_1224_ = v_isSharedCheck_1230_;
goto v_resetjp_1222_;
}
v_resetjp_1222_:
{
lean_object* v___x_1225_; lean_object* v___x_1227_; 
v___x_1225_ = l_Lean_mkLevelParam(v_head_1220_);
if (v_isShared_1224_ == 0)
{
lean_ctor_set(v___x_1223_, 1, v_a_1218_);
lean_ctor_set(v___x_1223_, 0, v___x_1225_);
v___x_1227_ = v___x_1223_;
goto v_reusejp_1226_;
}
else
{
lean_object* v_reuseFailAlloc_1229_; 
v_reuseFailAlloc_1229_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1229_, 0, v___x_1225_);
lean_ctor_set(v_reuseFailAlloc_1229_, 1, v_a_1218_);
v___x_1227_ = v_reuseFailAlloc_1229_;
goto v_reusejp_1226_;
}
v_reusejp_1226_:
{
v_a_1217_ = v_tail_1221_;
v_a_1218_ = v___x_1227_;
goto _start;
}
}
}
}
}
static lean_object* _init_l_panic___at___00Lean_getConstInfoCtor___at___00Lean_Meta_mkProjections_spec__1_spec__1___closed__0(void){
_start:
{
lean_object* v___x_1231_; 
v___x_1231_ = l_instMonadEIO___redArg();
return v___x_1231_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00Lean_getConstInfoCtor___at___00Lean_Meta_mkProjections_spec__1_spec__1(lean_object* v_msg_1236_, lean_object* v___y_1237_, lean_object* v___y_1238_, lean_object* v___y_1239_, lean_object* v___y_1240_){
_start:
{
lean_object* v___x_1242_; lean_object* v___x_1243_; lean_object* v_toApplicative_1244_; lean_object* v___x_1246_; uint8_t v_isShared_1247_; uint8_t v_isSharedCheck_1305_; 
v___x_1242_ = lean_obj_once(&l_panic___at___00Lean_getConstInfoCtor___at___00Lean_Meta_mkProjections_spec__1_spec__1___closed__0, &l_panic___at___00Lean_getConstInfoCtor___at___00Lean_Meta_mkProjections_spec__1_spec__1___closed__0_once, _init_l_panic___at___00Lean_getConstInfoCtor___at___00Lean_Meta_mkProjections_spec__1_spec__1___closed__0);
v___x_1243_ = l_StateRefT_x27_instMonad___redArg(v___x_1242_);
v_toApplicative_1244_ = lean_ctor_get(v___x_1243_, 0);
v_isSharedCheck_1305_ = !lean_is_exclusive(v___x_1243_);
if (v_isSharedCheck_1305_ == 0)
{
lean_object* v_unused_1306_; 
v_unused_1306_ = lean_ctor_get(v___x_1243_, 1);
lean_dec(v_unused_1306_);
v___x_1246_ = v___x_1243_;
v_isShared_1247_ = v_isSharedCheck_1305_;
goto v_resetjp_1245_;
}
else
{
lean_inc(v_toApplicative_1244_);
lean_dec(v___x_1243_);
v___x_1246_ = lean_box(0);
v_isShared_1247_ = v_isSharedCheck_1305_;
goto v_resetjp_1245_;
}
v_resetjp_1245_:
{
lean_object* v_toFunctor_1248_; lean_object* v_toSeq_1249_; lean_object* v_toSeqLeft_1250_; lean_object* v_toSeqRight_1251_; lean_object* v___x_1253_; uint8_t v_isShared_1254_; uint8_t v_isSharedCheck_1303_; 
v_toFunctor_1248_ = lean_ctor_get(v_toApplicative_1244_, 0);
v_toSeq_1249_ = lean_ctor_get(v_toApplicative_1244_, 2);
v_toSeqLeft_1250_ = lean_ctor_get(v_toApplicative_1244_, 3);
v_toSeqRight_1251_ = lean_ctor_get(v_toApplicative_1244_, 4);
v_isSharedCheck_1303_ = !lean_is_exclusive(v_toApplicative_1244_);
if (v_isSharedCheck_1303_ == 0)
{
lean_object* v_unused_1304_; 
v_unused_1304_ = lean_ctor_get(v_toApplicative_1244_, 1);
lean_dec(v_unused_1304_);
v___x_1253_ = v_toApplicative_1244_;
v_isShared_1254_ = v_isSharedCheck_1303_;
goto v_resetjp_1252_;
}
else
{
lean_inc(v_toSeqRight_1251_);
lean_inc(v_toSeqLeft_1250_);
lean_inc(v_toSeq_1249_);
lean_inc(v_toFunctor_1248_);
lean_dec(v_toApplicative_1244_);
v___x_1253_ = lean_box(0);
v_isShared_1254_ = v_isSharedCheck_1303_;
goto v_resetjp_1252_;
}
v_resetjp_1252_:
{
lean_object* v___f_1255_; lean_object* v___f_1256_; lean_object* v___f_1257_; lean_object* v___f_1258_; lean_object* v___x_1259_; lean_object* v___f_1260_; lean_object* v___f_1261_; lean_object* v___f_1262_; lean_object* v___x_1264_; 
v___f_1255_ = ((lean_object*)(l_panic___at___00Lean_getConstInfoCtor___at___00Lean_Meta_mkProjections_spec__1_spec__1___closed__1));
v___f_1256_ = ((lean_object*)(l_panic___at___00Lean_getConstInfoCtor___at___00Lean_Meta_mkProjections_spec__1_spec__1___closed__2));
lean_inc_ref(v_toFunctor_1248_);
v___f_1257_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__0), 6, 1);
lean_closure_set(v___f_1257_, 0, v_toFunctor_1248_);
v___f_1258_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_1258_, 0, v_toFunctor_1248_);
v___x_1259_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1259_, 0, v___f_1257_);
lean_ctor_set(v___x_1259_, 1, v___f_1258_);
v___f_1260_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_1260_, 0, v_toSeqRight_1251_);
v___f_1261_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__3), 6, 1);
lean_closure_set(v___f_1261_, 0, v_toSeqLeft_1250_);
v___f_1262_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__4), 6, 1);
lean_closure_set(v___f_1262_, 0, v_toSeq_1249_);
if (v_isShared_1254_ == 0)
{
lean_ctor_set(v___x_1253_, 4, v___f_1260_);
lean_ctor_set(v___x_1253_, 3, v___f_1261_);
lean_ctor_set(v___x_1253_, 2, v___f_1262_);
lean_ctor_set(v___x_1253_, 1, v___f_1255_);
lean_ctor_set(v___x_1253_, 0, v___x_1259_);
v___x_1264_ = v___x_1253_;
goto v_reusejp_1263_;
}
else
{
lean_object* v_reuseFailAlloc_1302_; 
v_reuseFailAlloc_1302_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1302_, 0, v___x_1259_);
lean_ctor_set(v_reuseFailAlloc_1302_, 1, v___f_1255_);
lean_ctor_set(v_reuseFailAlloc_1302_, 2, v___f_1262_);
lean_ctor_set(v_reuseFailAlloc_1302_, 3, v___f_1261_);
lean_ctor_set(v_reuseFailAlloc_1302_, 4, v___f_1260_);
v___x_1264_ = v_reuseFailAlloc_1302_;
goto v_reusejp_1263_;
}
v_reusejp_1263_:
{
lean_object* v___x_1266_; 
if (v_isShared_1247_ == 0)
{
lean_ctor_set(v___x_1246_, 1, v___f_1256_);
lean_ctor_set(v___x_1246_, 0, v___x_1264_);
v___x_1266_ = v___x_1246_;
goto v_reusejp_1265_;
}
else
{
lean_object* v_reuseFailAlloc_1301_; 
v_reuseFailAlloc_1301_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1301_, 0, v___x_1264_);
lean_ctor_set(v_reuseFailAlloc_1301_, 1, v___f_1256_);
v___x_1266_ = v_reuseFailAlloc_1301_;
goto v_reusejp_1265_;
}
v_reusejp_1265_:
{
lean_object* v___x_1267_; lean_object* v_toApplicative_1268_; lean_object* v___x_1270_; uint8_t v_isShared_1271_; uint8_t v_isSharedCheck_1299_; 
v___x_1267_ = l_StateRefT_x27_instMonad___redArg(v___x_1266_);
v_toApplicative_1268_ = lean_ctor_get(v___x_1267_, 0);
v_isSharedCheck_1299_ = !lean_is_exclusive(v___x_1267_);
if (v_isSharedCheck_1299_ == 0)
{
lean_object* v_unused_1300_; 
v_unused_1300_ = lean_ctor_get(v___x_1267_, 1);
lean_dec(v_unused_1300_);
v___x_1270_ = v___x_1267_;
v_isShared_1271_ = v_isSharedCheck_1299_;
goto v_resetjp_1269_;
}
else
{
lean_inc(v_toApplicative_1268_);
lean_dec(v___x_1267_);
v___x_1270_ = lean_box(0);
v_isShared_1271_ = v_isSharedCheck_1299_;
goto v_resetjp_1269_;
}
v_resetjp_1269_:
{
lean_object* v_toFunctor_1272_; lean_object* v_toSeq_1273_; lean_object* v_toSeqLeft_1274_; lean_object* v_toSeqRight_1275_; lean_object* v___x_1277_; uint8_t v_isShared_1278_; uint8_t v_isSharedCheck_1297_; 
v_toFunctor_1272_ = lean_ctor_get(v_toApplicative_1268_, 0);
v_toSeq_1273_ = lean_ctor_get(v_toApplicative_1268_, 2);
v_toSeqLeft_1274_ = lean_ctor_get(v_toApplicative_1268_, 3);
v_toSeqRight_1275_ = lean_ctor_get(v_toApplicative_1268_, 4);
v_isSharedCheck_1297_ = !lean_is_exclusive(v_toApplicative_1268_);
if (v_isSharedCheck_1297_ == 0)
{
lean_object* v_unused_1298_; 
v_unused_1298_ = lean_ctor_get(v_toApplicative_1268_, 1);
lean_dec(v_unused_1298_);
v___x_1277_ = v_toApplicative_1268_;
v_isShared_1278_ = v_isSharedCheck_1297_;
goto v_resetjp_1276_;
}
else
{
lean_inc(v_toSeqRight_1275_);
lean_inc(v_toSeqLeft_1274_);
lean_inc(v_toSeq_1273_);
lean_inc(v_toFunctor_1272_);
lean_dec(v_toApplicative_1268_);
v___x_1277_ = lean_box(0);
v_isShared_1278_ = v_isSharedCheck_1297_;
goto v_resetjp_1276_;
}
v_resetjp_1276_:
{
lean_object* v___f_1279_; lean_object* v___f_1280_; lean_object* v___f_1281_; lean_object* v___f_1282_; lean_object* v___x_1283_; lean_object* v___f_1284_; lean_object* v___f_1285_; lean_object* v___f_1286_; lean_object* v___x_1288_; 
v___f_1279_ = ((lean_object*)(l_panic___at___00Lean_getConstInfoCtor___at___00Lean_Meta_mkProjections_spec__1_spec__1___closed__3));
v___f_1280_ = ((lean_object*)(l_panic___at___00Lean_getConstInfoCtor___at___00Lean_Meta_mkProjections_spec__1_spec__1___closed__4));
lean_inc_ref(v_toFunctor_1272_);
v___f_1281_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__0), 6, 1);
lean_closure_set(v___f_1281_, 0, v_toFunctor_1272_);
v___f_1282_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_1282_, 0, v_toFunctor_1272_);
v___x_1283_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1283_, 0, v___f_1281_);
lean_ctor_set(v___x_1283_, 1, v___f_1282_);
v___f_1284_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_1284_, 0, v_toSeqRight_1275_);
v___f_1285_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__3), 6, 1);
lean_closure_set(v___f_1285_, 0, v_toSeqLeft_1274_);
v___f_1286_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__4), 6, 1);
lean_closure_set(v___f_1286_, 0, v_toSeq_1273_);
if (v_isShared_1278_ == 0)
{
lean_ctor_set(v___x_1277_, 4, v___f_1284_);
lean_ctor_set(v___x_1277_, 3, v___f_1285_);
lean_ctor_set(v___x_1277_, 2, v___f_1286_);
lean_ctor_set(v___x_1277_, 1, v___f_1279_);
lean_ctor_set(v___x_1277_, 0, v___x_1283_);
v___x_1288_ = v___x_1277_;
goto v_reusejp_1287_;
}
else
{
lean_object* v_reuseFailAlloc_1296_; 
v_reuseFailAlloc_1296_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1296_, 0, v___x_1283_);
lean_ctor_set(v_reuseFailAlloc_1296_, 1, v___f_1279_);
lean_ctor_set(v_reuseFailAlloc_1296_, 2, v___f_1286_);
lean_ctor_set(v_reuseFailAlloc_1296_, 3, v___f_1285_);
lean_ctor_set(v_reuseFailAlloc_1296_, 4, v___f_1284_);
v___x_1288_ = v_reuseFailAlloc_1296_;
goto v_reusejp_1287_;
}
v_reusejp_1287_:
{
lean_object* v___x_1290_; 
if (v_isShared_1271_ == 0)
{
lean_ctor_set(v___x_1270_, 1, v___f_1280_);
lean_ctor_set(v___x_1270_, 0, v___x_1288_);
v___x_1290_ = v___x_1270_;
goto v_reusejp_1289_;
}
else
{
lean_object* v_reuseFailAlloc_1295_; 
v_reuseFailAlloc_1295_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1295_, 0, v___x_1288_);
lean_ctor_set(v_reuseFailAlloc_1295_, 1, v___f_1280_);
v___x_1290_ = v_reuseFailAlloc_1295_;
goto v_reusejp_1289_;
}
v_reusejp_1289_:
{
lean_object* v___x_1291_; lean_object* v___x_1292_; lean_object* v___x_13669__overap_1293_; lean_object* v___x_1294_; 
v___x_1291_ = lean_box(0);
v___x_1292_ = l_instInhabitedOfMonad___redArg(v___x_1290_, v___x_1291_);
v___x_13669__overap_1293_ = lean_panic_fn_borrowed(v___x_1292_, v_msg_1236_);
lean_dec(v___x_1292_);
lean_inc(v___y_1240_);
lean_inc_ref(v___y_1239_);
lean_inc(v___y_1238_);
lean_inc_ref(v___y_1237_);
v___x_1294_ = lean_apply_5(v___x_13669__overap_1293_, v___y_1237_, v___y_1238_, v___y_1239_, v___y_1240_, lean_box(0));
return v___x_1294_;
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
LEAN_EXPORT lean_object* l_panic___at___00Lean_getConstInfoCtor___at___00Lean_Meta_mkProjections_spec__1_spec__1___boxed(lean_object* v_msg_1307_, lean_object* v___y_1308_, lean_object* v___y_1309_, lean_object* v___y_1310_, lean_object* v___y_1311_, lean_object* v___y_1312_){
_start:
{
lean_object* v_res_1313_; 
v_res_1313_ = l_panic___at___00Lean_getConstInfoCtor___at___00Lean_Meta_mkProjections_spec__1_spec__1(v_msg_1307_, v___y_1308_, v___y_1309_, v___y_1310_, v___y_1311_);
lean_dec(v___y_1311_);
lean_dec_ref(v___y_1310_);
lean_dec(v___y_1309_);
lean_dec_ref(v___y_1308_);
return v_res_1313_;
}
}
static lean_object* _init_l_Lean_getConstInfoCtor___at___00Lean_Meta_mkProjections_spec__1___closed__1(void){
_start:
{
lean_object* v___x_1315_; lean_object* v___x_1316_; 
v___x_1315_ = ((lean_object*)(l_Lean_getConstInfoCtor___at___00Lean_Meta_mkProjections_spec__1___closed__0));
v___x_1316_ = l_Lean_stringToMessageData(v___x_1315_);
return v___x_1316_;
}
}
static lean_object* _init_l_Lean_getConstInfoCtor___at___00Lean_Meta_mkProjections_spec__1___closed__5(void){
_start:
{
lean_object* v___x_1320_; lean_object* v___x_1321_; lean_object* v___x_1322_; lean_object* v___x_1323_; lean_object* v___x_1324_; lean_object* v___x_1325_; 
v___x_1320_ = ((lean_object*)(l_Lean_getConstInfoCtor___at___00Lean_Meta_mkProjections_spec__1___closed__4));
v___x_1321_ = lean_unsigned_to_nat(11u);
v___x_1322_ = lean_unsigned_to_nat(122u);
v___x_1323_ = ((lean_object*)(l_Lean_getConstInfoCtor___at___00Lean_Meta_mkProjections_spec__1___closed__3));
v___x_1324_ = ((lean_object*)(l_Lean_getConstInfoCtor___at___00Lean_Meta_mkProjections_spec__1___closed__2));
v___x_1325_ = l_mkPanicMessageWithDecl(v___x_1324_, v___x_1323_, v___x_1322_, v___x_1321_, v___x_1320_);
return v___x_1325_;
}
}
LEAN_EXPORT lean_object* l_Lean_getConstInfoCtor___at___00Lean_Meta_mkProjections_spec__1(lean_object* v_constName_1326_, lean_object* v___y_1327_, lean_object* v___y_1328_, lean_object* v___y_1329_, lean_object* v___y_1330_){
_start:
{
lean_object* v___x_1340_; lean_object* v_env_1341_; uint8_t v___x_1342_; lean_object* v___x_1343_; 
v___x_1340_ = lean_st_ref_get(v___y_1330_);
v_env_1341_ = lean_ctor_get(v___x_1340_, 0);
lean_inc_ref(v_env_1341_);
lean_dec(v___x_1340_);
v___x_1342_ = 0;
lean_inc(v_constName_1326_);
v___x_1343_ = l_Lean_Environment_findAsync_x3f(v_env_1341_, v_constName_1326_, v___x_1342_);
if (lean_obj_tag(v___x_1343_) == 1)
{
lean_object* v_val_1344_; uint8_t v_kind_1345_; 
v_val_1344_ = lean_ctor_get(v___x_1343_, 0);
lean_inc(v_val_1344_);
lean_dec_ref_known(v___x_1343_, 1);
v_kind_1345_ = lean_ctor_get_uint8(v_val_1344_, sizeof(void*)*3);
if (v_kind_1345_ == 6)
{
lean_object* v___x_1346_; 
v___x_1346_ = l_Lean_AsyncConstantInfo_toConstantInfo(v_val_1344_);
if (lean_obj_tag(v___x_1346_) == 6)
{
lean_object* v_val_1347_; lean_object* v___x_1349_; uint8_t v_isShared_1350_; uint8_t v_isSharedCheck_1354_; 
lean_dec(v_constName_1326_);
v_val_1347_ = lean_ctor_get(v___x_1346_, 0);
v_isSharedCheck_1354_ = !lean_is_exclusive(v___x_1346_);
if (v_isSharedCheck_1354_ == 0)
{
v___x_1349_ = v___x_1346_;
v_isShared_1350_ = v_isSharedCheck_1354_;
goto v_resetjp_1348_;
}
else
{
lean_inc(v_val_1347_);
lean_dec(v___x_1346_);
v___x_1349_ = lean_box(0);
v_isShared_1350_ = v_isSharedCheck_1354_;
goto v_resetjp_1348_;
}
v_resetjp_1348_:
{
lean_object* v___x_1352_; 
if (v_isShared_1350_ == 0)
{
lean_ctor_set_tag(v___x_1349_, 0);
v___x_1352_ = v___x_1349_;
goto v_reusejp_1351_;
}
else
{
lean_object* v_reuseFailAlloc_1353_; 
v_reuseFailAlloc_1353_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1353_, 0, v_val_1347_);
v___x_1352_ = v_reuseFailAlloc_1353_;
goto v_reusejp_1351_;
}
v_reusejp_1351_:
{
return v___x_1352_;
}
}
}
else
{
lean_object* v___x_1355_; lean_object* v___x_1356_; 
lean_dec_ref(v___x_1346_);
v___x_1355_ = lean_obj_once(&l_Lean_getConstInfoCtor___at___00Lean_Meta_mkProjections_spec__1___closed__5, &l_Lean_getConstInfoCtor___at___00Lean_Meta_mkProjections_spec__1___closed__5_once, _init_l_Lean_getConstInfoCtor___at___00Lean_Meta_mkProjections_spec__1___closed__5);
v___x_1356_ = l_panic___at___00Lean_getConstInfoCtor___at___00Lean_Meta_mkProjections_spec__1_spec__1(v___x_1355_, v___y_1327_, v___y_1328_, v___y_1329_, v___y_1330_);
if (lean_obj_tag(v___x_1356_) == 0)
{
lean_object* v_a_1357_; lean_object* v___x_1359_; uint8_t v_isShared_1360_; uint8_t v_isSharedCheck_1365_; 
v_a_1357_ = lean_ctor_get(v___x_1356_, 0);
v_isSharedCheck_1365_ = !lean_is_exclusive(v___x_1356_);
if (v_isSharedCheck_1365_ == 0)
{
v___x_1359_ = v___x_1356_;
v_isShared_1360_ = v_isSharedCheck_1365_;
goto v_resetjp_1358_;
}
else
{
lean_inc(v_a_1357_);
lean_dec(v___x_1356_);
v___x_1359_ = lean_box(0);
v_isShared_1360_ = v_isSharedCheck_1365_;
goto v_resetjp_1358_;
}
v_resetjp_1358_:
{
if (lean_obj_tag(v_a_1357_) == 0)
{
lean_del_object(v___x_1359_);
goto v___jp_1332_;
}
else
{
lean_object* v_val_1361_; lean_object* v___x_1363_; 
lean_dec(v_constName_1326_);
v_val_1361_ = lean_ctor_get(v_a_1357_, 0);
lean_inc(v_val_1361_);
lean_dec_ref_known(v_a_1357_, 1);
if (v_isShared_1360_ == 0)
{
lean_ctor_set(v___x_1359_, 0, v_val_1361_);
v___x_1363_ = v___x_1359_;
goto v_reusejp_1362_;
}
else
{
lean_object* v_reuseFailAlloc_1364_; 
v_reuseFailAlloc_1364_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1364_, 0, v_val_1361_);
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
else
{
lean_object* v_a_1366_; lean_object* v___x_1368_; uint8_t v_isShared_1369_; uint8_t v_isSharedCheck_1373_; 
lean_dec(v_constName_1326_);
v_a_1366_ = lean_ctor_get(v___x_1356_, 0);
v_isSharedCheck_1373_ = !lean_is_exclusive(v___x_1356_);
if (v_isSharedCheck_1373_ == 0)
{
v___x_1368_ = v___x_1356_;
v_isShared_1369_ = v_isSharedCheck_1373_;
goto v_resetjp_1367_;
}
else
{
lean_inc(v_a_1366_);
lean_dec(v___x_1356_);
v___x_1368_ = lean_box(0);
v_isShared_1369_ = v_isSharedCheck_1373_;
goto v_resetjp_1367_;
}
v_resetjp_1367_:
{
lean_object* v___x_1371_; 
if (v_isShared_1369_ == 0)
{
v___x_1371_ = v___x_1368_;
goto v_reusejp_1370_;
}
else
{
lean_object* v_reuseFailAlloc_1372_; 
v_reuseFailAlloc_1372_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1372_, 0, v_a_1366_);
v___x_1371_ = v_reuseFailAlloc_1372_;
goto v_reusejp_1370_;
}
v_reusejp_1370_:
{
return v___x_1371_;
}
}
}
}
}
else
{
lean_dec(v_val_1344_);
goto v___jp_1332_;
}
}
else
{
lean_dec(v___x_1343_);
goto v___jp_1332_;
}
v___jp_1332_:
{
lean_object* v___x_1333_; uint8_t v___x_1334_; lean_object* v___x_1335_; lean_object* v___x_1336_; lean_object* v___x_1337_; lean_object* v___x_1338_; lean_object* v___x_1339_; 
v___x_1333_ = lean_obj_once(&l_Lean_Meta_getStructureName___closed__1, &l_Lean_Meta_getStructureName___closed__1_once, _init_l_Lean_Meta_getStructureName___closed__1);
v___x_1334_ = 0;
v___x_1335_ = l_Lean_MessageData_ofConstName(v_constName_1326_, v___x_1334_);
v___x_1336_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_1336_, 0, v___x_1333_);
lean_ctor_set(v___x_1336_, 1, v___x_1335_);
v___x_1337_ = lean_obj_once(&l_Lean_getConstInfoCtor___at___00Lean_Meta_mkProjections_spec__1___closed__1, &l_Lean_getConstInfoCtor___at___00Lean_Meta_mkProjections_spec__1___closed__1_once, _init_l_Lean_getConstInfoCtor___at___00Lean_Meta_mkProjections_spec__1___closed__1);
v___x_1338_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_1338_, 0, v___x_1336_);
lean_ctor_set(v___x_1338_, 1, v___x_1337_);
v___x_1339_ = l_Lean_throwError___at___00Lean_Meta_getStructureName_spec__0___redArg(v___x_1338_, v___y_1327_, v___y_1328_, v___y_1329_, v___y_1330_);
return v___x_1339_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_getConstInfoCtor___at___00Lean_Meta_mkProjections_spec__1___boxed(lean_object* v_constName_1374_, lean_object* v___y_1375_, lean_object* v___y_1376_, lean_object* v___y_1377_, lean_object* v___y_1378_, lean_object* v___y_1379_){
_start:
{
lean_object* v_res_1380_; 
v_res_1380_ = l_Lean_getConstInfoCtor___at___00Lean_Meta_mkProjections_spec__1(v_constName_1374_, v___y_1375_, v___y_1376_, v___y_1377_, v___y_1378_);
lean_dec(v___y_1378_);
lean_dec_ref(v___y_1377_);
lean_dec(v___y_1376_);
lean_dec_ref(v___y_1375_);
return v_res_1380_;
}
}
static lean_object* _init_l_Lean_getConstInfoInduct___at___00Lean_Meta_mkProjections_spec__0___closed__1(void){
_start:
{
lean_object* v___x_1382_; lean_object* v___x_1383_; 
v___x_1382_ = ((lean_object*)(l_Lean_getConstInfoInduct___at___00Lean_Meta_mkProjections_spec__0___closed__0));
v___x_1383_ = l_Lean_stringToMessageData(v___x_1382_);
return v___x_1383_;
}
}
LEAN_EXPORT lean_object* l_Lean_getConstInfoInduct___at___00Lean_Meta_mkProjections_spec__0(lean_object* v_constName_1384_, lean_object* v___y_1385_, lean_object* v___y_1386_, lean_object* v___y_1387_, lean_object* v___y_1388_){
_start:
{
lean_object* v___x_1390_; lean_object* v_env_1391_; lean_object* v___x_1392_; 
v___x_1390_ = lean_st_ref_get(v___y_1388_);
v_env_1391_ = lean_ctor_get(v___x_1390_, 0);
lean_inc_ref(v_env_1391_);
lean_dec(v___x_1390_);
lean_inc(v_constName_1384_);
v___x_1392_ = l_Lean_isInductiveCore_x3f(v_env_1391_, v_constName_1384_);
if (lean_obj_tag(v___x_1392_) == 0)
{
lean_object* v___x_1393_; uint8_t v___x_1394_; lean_object* v___x_1395_; lean_object* v___x_1396_; lean_object* v___x_1397_; lean_object* v___x_1398_; lean_object* v___x_1399_; 
v___x_1393_ = lean_obj_once(&l_Lean_Meta_getStructureName___closed__1, &l_Lean_Meta_getStructureName___closed__1_once, _init_l_Lean_Meta_getStructureName___closed__1);
v___x_1394_ = 0;
v___x_1395_ = l_Lean_MessageData_ofConstName(v_constName_1384_, v___x_1394_);
v___x_1396_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_1396_, 0, v___x_1393_);
lean_ctor_set(v___x_1396_, 1, v___x_1395_);
v___x_1397_ = lean_obj_once(&l_Lean_getConstInfoInduct___at___00Lean_Meta_mkProjections_spec__0___closed__1, &l_Lean_getConstInfoInduct___at___00Lean_Meta_mkProjections_spec__0___closed__1_once, _init_l_Lean_getConstInfoInduct___at___00Lean_Meta_mkProjections_spec__0___closed__1);
v___x_1398_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_1398_, 0, v___x_1396_);
lean_ctor_set(v___x_1398_, 1, v___x_1397_);
v___x_1399_ = l_Lean_throwError___at___00Lean_Meta_getStructureName_spec__0___redArg(v___x_1398_, v___y_1385_, v___y_1386_, v___y_1387_, v___y_1388_);
return v___x_1399_;
}
else
{
lean_object* v_val_1400_; lean_object* v___x_1402_; uint8_t v_isShared_1403_; uint8_t v_isSharedCheck_1407_; 
lean_dec(v_constName_1384_);
v_val_1400_ = lean_ctor_get(v___x_1392_, 0);
v_isSharedCheck_1407_ = !lean_is_exclusive(v___x_1392_);
if (v_isSharedCheck_1407_ == 0)
{
v___x_1402_ = v___x_1392_;
v_isShared_1403_ = v_isSharedCheck_1407_;
goto v_resetjp_1401_;
}
else
{
lean_inc(v_val_1400_);
lean_dec(v___x_1392_);
v___x_1402_ = lean_box(0);
v_isShared_1403_ = v_isSharedCheck_1407_;
goto v_resetjp_1401_;
}
v_resetjp_1401_:
{
lean_object* v___x_1405_; 
if (v_isShared_1403_ == 0)
{
lean_ctor_set_tag(v___x_1402_, 0);
v___x_1405_ = v___x_1402_;
goto v_reusejp_1404_;
}
else
{
lean_object* v_reuseFailAlloc_1406_; 
v_reuseFailAlloc_1406_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1406_, 0, v_val_1400_);
v___x_1405_ = v_reuseFailAlloc_1406_;
goto v_reusejp_1404_;
}
v_reusejp_1404_:
{
return v___x_1405_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_getConstInfoInduct___at___00Lean_Meta_mkProjections_spec__0___boxed(lean_object* v_constName_1408_, lean_object* v___y_1409_, lean_object* v___y_1410_, lean_object* v___y_1411_, lean_object* v___y_1412_, lean_object* v___y_1413_){
_start:
{
lean_object* v_res_1414_; 
v_res_1414_ = l_Lean_getConstInfoInduct___at___00Lean_Meta_mkProjections_spec__0(v_constName_1408_, v___y_1409_, v___y_1410_, v___y_1411_, v___y_1412_);
lean_dec(v___y_1412_);
lean_dec_ref(v___y_1411_);
lean_dec(v___y_1410_);
lean_dec_ref(v___y_1409_);
return v_res_1414_;
}
}
static lean_object* _init_l_Lean_Meta_mkProjections___lam__2___closed__1(void){
_start:
{
lean_object* v___x_1416_; lean_object* v___x_1417_; 
v___x_1416_ = ((lean_object*)(l_Lean_Meta_mkProjections___lam__2___closed__0));
v___x_1417_ = l_Lean_stringToMessageData(v___x_1416_);
return v___x_1417_;
}
}
static lean_object* _init_l_Lean_Meta_mkProjections___lam__2___closed__3(void){
_start:
{
lean_object* v___x_1419_; lean_object* v___x_1420_; 
v___x_1419_ = ((lean_object*)(l_Lean_Meta_mkProjections___lam__2___closed__2));
v___x_1420_ = l_Lean_stringToMessageData(v___x_1419_);
return v___x_1420_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_mkProjections___lam__2(lean_object* v_n_1421_, lean_object* v___x_1422_, uint8_t v_instImplicit_1423_, lean_object* v_projDecls_1424_, lean_object* v___y_1425_, lean_object* v___y_1426_, lean_object* v___y_1427_, lean_object* v___y_1428_){
_start:
{
lean_object* v___x_1430_; 
lean_inc(v_n_1421_);
v___x_1430_ = l_Lean_getConstInfoInduct___at___00Lean_Meta_mkProjections_spec__0(v_n_1421_, v___y_1425_, v___y_1426_, v___y_1427_, v___y_1428_);
if (lean_obj_tag(v___x_1430_) == 0)
{
lean_object* v_a_1431_; lean_object* v___y_1433_; lean_object* v___y_1434_; lean_object* v___y_1435_; lean_object* v___y_1436_; lean_object* v___x_1472_; lean_object* v___x_1473_; uint8_t v___x_1474_; 
v_a_1431_ = lean_ctor_get(v___x_1430_, 0);
lean_inc(v_a_1431_);
lean_dec_ref_known(v___x_1430_, 1);
v___x_1472_ = l_Lean_InductiveVal_numCtors(v_a_1431_);
v___x_1473_ = lean_unsigned_to_nat(1u);
v___x_1474_ = lean_nat_dec_eq(v___x_1472_, v___x_1473_);
lean_dec(v___x_1472_);
if (v___x_1474_ == 0)
{
lean_object* v___x_1475_; lean_object* v___x_1476_; lean_object* v___x_1477_; lean_object* v___x_1478_; lean_object* v___x_1479_; lean_object* v___x_1480_; 
lean_dec(v_a_1431_);
lean_dec_ref(v_projDecls_1424_);
v___x_1475_ = lean_obj_once(&l_Lean_Meta_mkProjections___lam__2___closed__1, &l_Lean_Meta_mkProjections___lam__2___closed__1_once, _init_l_Lean_Meta_mkProjections___lam__2___closed__1);
v___x_1476_ = l_Lean_MessageData_ofConstName(v_n_1421_, v___x_1474_);
v___x_1477_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_1477_, 0, v___x_1475_);
lean_ctor_set(v___x_1477_, 1, v___x_1476_);
v___x_1478_ = lean_obj_once(&l_Lean_Meta_mkProjections___lam__2___closed__3, &l_Lean_Meta_mkProjections___lam__2___closed__3_once, _init_l_Lean_Meta_mkProjections___lam__2___closed__3);
v___x_1479_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_1479_, 0, v___x_1477_);
lean_ctor_set(v___x_1479_, 1, v___x_1478_);
v___x_1480_ = l_Lean_throwError___at___00Lean_Meta_getStructureName_spec__0___redArg(v___x_1479_, v___y_1425_, v___y_1426_, v___y_1427_, v___y_1428_);
return v___x_1480_;
}
else
{
v___y_1433_ = v___y_1425_;
v___y_1434_ = v___y_1426_;
v___y_1435_ = v___y_1427_;
v___y_1436_ = v___y_1428_;
goto v___jp_1432_;
}
v___jp_1432_:
{
lean_object* v_toConstantVal_1437_; lean_object* v_numParams_1438_; lean_object* v_ctors_1439_; lean_object* v___x_1440_; lean_object* v___x_1441_; 
v_toConstantVal_1437_ = lean_ctor_get(v_a_1431_, 0);
lean_inc_ref(v_toConstantVal_1437_);
v_numParams_1438_ = lean_ctor_get(v_a_1431_, 1);
lean_inc(v_numParams_1438_);
v_ctors_1439_ = lean_ctor_get(v_a_1431_, 4);
lean_inc(v_ctors_1439_);
lean_dec(v_a_1431_);
v___x_1440_ = l_List_head_x21___redArg(v___x_1422_, v_ctors_1439_);
lean_dec(v_ctors_1439_);
v___x_1441_ = l_Lean_getConstInfoCtor___at___00Lean_Meta_mkProjections_spec__1(v___x_1440_, v___y_1433_, v___y_1434_, v___y_1435_, v___y_1436_);
if (lean_obj_tag(v___x_1441_) == 0)
{
lean_object* v_a_1442_; lean_object* v_levelParams_1443_; lean_object* v_type_1444_; lean_object* v___x_1445_; 
v_a_1442_ = lean_ctor_get(v___x_1441_, 0);
lean_inc(v_a_1442_);
lean_dec_ref_known(v___x_1441_, 1);
v_levelParams_1443_ = lean_ctor_get(v_toConstantVal_1437_, 1);
lean_inc(v_levelParams_1443_);
v_type_1444_ = lean_ctor_get(v_toConstantVal_1437_, 2);
lean_inc_ref(v_type_1444_);
lean_dec_ref(v_toConstantVal_1437_);
v___x_1445_ = l_Lean_Meta_isPropFormerType(v_type_1444_, v___y_1433_, v___y_1434_, v___y_1435_, v___y_1436_);
if (lean_obj_tag(v___x_1445_) == 0)
{
lean_object* v_toConstantVal_1446_; lean_object* v_a_1447_; lean_object* v_type_1448_; lean_object* v___x_1449_; lean_object* v___x_1450_; lean_object* v___x_1451_; lean_object* v___f_1452_; lean_object* v___x_1453_; uint8_t v___x_1454_; lean_object* v___x_1455_; 
v_toConstantVal_1446_ = lean_ctor_get(v_a_1442_, 0);
lean_inc_ref(v_toConstantVal_1446_);
lean_dec(v_a_1442_);
v_a_1447_ = lean_ctor_get(v___x_1445_, 0);
lean_inc(v_a_1447_);
lean_dec_ref_known(v___x_1445_, 1);
v_type_1448_ = lean_ctor_get(v_toConstantVal_1446_, 2);
lean_inc_ref(v_type_1448_);
v___x_1449_ = lean_box(0);
lean_inc(v_levelParams_1443_);
v___x_1450_ = l_List_mapTR_loop___at___00Lean_Meta_mkProjections_spec__2(v_levelParams_1443_, v___x_1449_);
v___x_1451_ = lean_box(v_instImplicit_1423_);
lean_inc(v_numParams_1438_);
v___f_1452_ = lean_alloc_closure((void*)(l_Lean_Meta_mkProjections___lam__1___boxed), 15, 8);
lean_closure_set(v___f_1452_, 0, v___x_1451_);
lean_closure_set(v___f_1452_, 1, v_projDecls_1424_);
lean_closure_set(v___f_1452_, 2, v_toConstantVal_1446_);
lean_closure_set(v___f_1452_, 3, v_numParams_1438_);
lean_closure_set(v___f_1452_, 4, v___x_1450_);
lean_closure_set(v___f_1452_, 5, v_n_1421_);
lean_closure_set(v___f_1452_, 6, v_levelParams_1443_);
lean_closure_set(v___f_1452_, 7, v_a_1447_);
v___x_1453_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1453_, 0, v_numParams_1438_);
v___x_1454_ = 0;
v___x_1455_ = l_Lean_Meta_forallBoundedTelescope___at___00Lean_Meta_mkProjections_spec__12___redArg(v_type_1448_, v___x_1453_, v___f_1452_, v___x_1454_, v___x_1454_, v___y_1433_, v___y_1434_, v___y_1435_, v___y_1436_);
return v___x_1455_;
}
else
{
lean_object* v_a_1456_; lean_object* v___x_1458_; uint8_t v_isShared_1459_; uint8_t v_isSharedCheck_1463_; 
lean_dec(v_levelParams_1443_);
lean_dec(v_a_1442_);
lean_dec(v_numParams_1438_);
lean_dec_ref(v_projDecls_1424_);
lean_dec(v_n_1421_);
v_a_1456_ = lean_ctor_get(v___x_1445_, 0);
v_isSharedCheck_1463_ = !lean_is_exclusive(v___x_1445_);
if (v_isSharedCheck_1463_ == 0)
{
v___x_1458_ = v___x_1445_;
v_isShared_1459_ = v_isSharedCheck_1463_;
goto v_resetjp_1457_;
}
else
{
lean_inc(v_a_1456_);
lean_dec(v___x_1445_);
v___x_1458_ = lean_box(0);
v_isShared_1459_ = v_isSharedCheck_1463_;
goto v_resetjp_1457_;
}
v_resetjp_1457_:
{
lean_object* v___x_1461_; 
if (v_isShared_1459_ == 0)
{
v___x_1461_ = v___x_1458_;
goto v_reusejp_1460_;
}
else
{
lean_object* v_reuseFailAlloc_1462_; 
v_reuseFailAlloc_1462_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1462_, 0, v_a_1456_);
v___x_1461_ = v_reuseFailAlloc_1462_;
goto v_reusejp_1460_;
}
v_reusejp_1460_:
{
return v___x_1461_;
}
}
}
}
else
{
lean_object* v_a_1464_; lean_object* v___x_1466_; uint8_t v_isShared_1467_; uint8_t v_isSharedCheck_1471_; 
lean_dec(v_numParams_1438_);
lean_dec_ref(v_toConstantVal_1437_);
lean_dec_ref(v_projDecls_1424_);
lean_dec(v_n_1421_);
v_a_1464_ = lean_ctor_get(v___x_1441_, 0);
v_isSharedCheck_1471_ = !lean_is_exclusive(v___x_1441_);
if (v_isSharedCheck_1471_ == 0)
{
v___x_1466_ = v___x_1441_;
v_isShared_1467_ = v_isSharedCheck_1471_;
goto v_resetjp_1465_;
}
else
{
lean_inc(v_a_1464_);
lean_dec(v___x_1441_);
v___x_1466_ = lean_box(0);
v_isShared_1467_ = v_isSharedCheck_1471_;
goto v_resetjp_1465_;
}
v_resetjp_1465_:
{
lean_object* v___x_1469_; 
if (v_isShared_1467_ == 0)
{
v___x_1469_ = v___x_1466_;
goto v_reusejp_1468_;
}
else
{
lean_object* v_reuseFailAlloc_1470_; 
v_reuseFailAlloc_1470_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1470_, 0, v_a_1464_);
v___x_1469_ = v_reuseFailAlloc_1470_;
goto v_reusejp_1468_;
}
v_reusejp_1468_:
{
return v___x_1469_;
}
}
}
}
}
else
{
lean_object* v_a_1481_; lean_object* v___x_1483_; uint8_t v_isShared_1484_; uint8_t v_isSharedCheck_1488_; 
lean_dec_ref(v_projDecls_1424_);
lean_dec(v_n_1421_);
v_a_1481_ = lean_ctor_get(v___x_1430_, 0);
v_isSharedCheck_1488_ = !lean_is_exclusive(v___x_1430_);
if (v_isSharedCheck_1488_ == 0)
{
v___x_1483_ = v___x_1430_;
v_isShared_1484_ = v_isSharedCheck_1488_;
goto v_resetjp_1482_;
}
else
{
lean_inc(v_a_1481_);
lean_dec(v___x_1430_);
v___x_1483_ = lean_box(0);
v_isShared_1484_ = v_isSharedCheck_1488_;
goto v_resetjp_1482_;
}
v_resetjp_1482_:
{
lean_object* v___x_1486_; 
if (v_isShared_1484_ == 0)
{
v___x_1486_ = v___x_1483_;
goto v_reusejp_1485_;
}
else
{
lean_object* v_reuseFailAlloc_1487_; 
v_reuseFailAlloc_1487_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1487_, 0, v_a_1481_);
v___x_1486_ = v_reuseFailAlloc_1487_;
goto v_reusejp_1485_;
}
v_reusejp_1485_:
{
return v___x_1486_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_mkProjections___lam__2___boxed(lean_object* v_n_1489_, lean_object* v___x_1490_, lean_object* v_instImplicit_1491_, lean_object* v_projDecls_1492_, lean_object* v___y_1493_, lean_object* v___y_1494_, lean_object* v___y_1495_, lean_object* v___y_1496_, lean_object* v___y_1497_){
_start:
{
uint8_t v_instImplicit_boxed_1498_; lean_object* v_res_1499_; 
v_instImplicit_boxed_1498_ = lean_unbox(v_instImplicit_1491_);
v_res_1499_ = l_Lean_Meta_mkProjections___lam__2(v_n_1489_, v___x_1490_, v_instImplicit_boxed_1498_, v_projDecls_1492_, v___y_1493_, v___y_1494_, v___y_1495_, v___y_1496_);
lean_dec(v___y_1496_);
lean_dec_ref(v___y_1495_);
lean_dec(v___y_1494_);
lean_dec_ref(v___y_1493_);
lean_dec(v___x_1490_);
return v_res_1499_;
}
}
static lean_object* _init_l_Lean_Meta_mkProjections___closed__0(void){
_start:
{
lean_object* v___x_1500_; lean_object* v___x_1501_; 
v___x_1500_ = lean_obj_once(&l_Lean_PersistentHashMap_empty___at___00Lean_Meta_mkProjections_spec__5___redArg___closed__0, &l_Lean_PersistentHashMap_empty___at___00Lean_Meta_mkProjections_spec__5___redArg___closed__0_once, _init_l_Lean_PersistentHashMap_empty___at___00Lean_Meta_mkProjections_spec__5___redArg___closed__0);
v___x_1501_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1501_, 0, v___x_1500_);
return v___x_1501_;
}
}
static lean_object* _init_l_Lean_Meta_mkProjections___closed__1(void){
_start:
{
lean_object* v___x_1502_; lean_object* v___x_1503_; lean_object* v___x_1504_; 
v___x_1502_ = lean_unsigned_to_nat(32u);
v___x_1503_ = lean_mk_empty_array_with_capacity(v___x_1502_);
v___x_1504_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1504_, 0, v___x_1503_);
return v___x_1504_;
}
}
static lean_object* _init_l_Lean_Meta_mkProjections___closed__2(void){
_start:
{
size_t v___x_1505_; lean_object* v___x_1506_; lean_object* v___x_1507_; lean_object* v___x_1508_; lean_object* v___x_1509_; lean_object* v___x_1510_; 
v___x_1505_ = ((size_t)5ULL);
v___x_1506_ = lean_unsigned_to_nat(0u);
v___x_1507_ = lean_unsigned_to_nat(32u);
v___x_1508_ = lean_mk_empty_array_with_capacity(v___x_1507_);
v___x_1509_ = lean_obj_once(&l_Lean_Meta_mkProjections___closed__1, &l_Lean_Meta_mkProjections___closed__1_once, _init_l_Lean_Meta_mkProjections___closed__1);
v___x_1510_ = lean_alloc_ctor(0, 4, sizeof(size_t)*1);
lean_ctor_set(v___x_1510_, 0, v___x_1509_);
lean_ctor_set(v___x_1510_, 1, v___x_1508_);
lean_ctor_set(v___x_1510_, 2, v___x_1506_);
lean_ctor_set(v___x_1510_, 3, v___x_1506_);
lean_ctor_set_usize(v___x_1510_, 4, v___x_1505_);
return v___x_1510_;
}
}
static lean_object* _init_l_Lean_Meta_mkProjections___closed__3(void){
_start:
{
lean_object* v___x_1511_; lean_object* v___x_1512_; lean_object* v___x_1513_; lean_object* v___x_1514_; 
v___x_1511_ = lean_box(1);
v___x_1512_ = lean_obj_once(&l_Lean_Meta_mkProjections___closed__2, &l_Lean_Meta_mkProjections___closed__2_once, _init_l_Lean_Meta_mkProjections___closed__2);
v___x_1513_ = lean_obj_once(&l_Lean_Meta_mkProjections___closed__0, &l_Lean_Meta_mkProjections___closed__0_once, _init_l_Lean_Meta_mkProjections___closed__0);
v___x_1514_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_1514_, 0, v___x_1513_);
lean_ctor_set(v___x_1514_, 1, v___x_1512_);
lean_ctor_set(v___x_1514_, 2, v___x_1511_);
return v___x_1514_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_mkProjections(lean_object* v_n_1517_, lean_object* v_projDecls_1518_, uint8_t v_instImplicit_1519_, lean_object* v_a_1520_, lean_object* v_a_1521_, lean_object* v_a_1522_, lean_object* v_a_1523_){
_start:
{
lean_object* v___x_1525_; lean_object* v___x_1526_; lean_object* v___f_1527_; lean_object* v___x_1528_; lean_object* v___x_1529_; lean_object* v___x_1530_; 
v___x_1525_ = lean_box(0);
v___x_1526_ = lean_box(v_instImplicit_1519_);
v___f_1527_ = lean_alloc_closure((void*)(l_Lean_Meta_mkProjections___lam__2___boxed), 9, 4);
lean_closure_set(v___f_1527_, 0, v_n_1517_);
lean_closure_set(v___f_1527_, 1, v___x_1525_);
lean_closure_set(v___f_1527_, 2, v___x_1526_);
lean_closure_set(v___f_1527_, 3, v_projDecls_1518_);
v___x_1528_ = lean_obj_once(&l_Lean_Meta_mkProjections___closed__3, &l_Lean_Meta_mkProjections___closed__3_once, _init_l_Lean_Meta_mkProjections___closed__3);
v___x_1529_ = ((lean_object*)(l_Lean_Meta_mkProjections___closed__4));
v___x_1530_ = l_Lean_Meta_withLCtx___at___00Lean_Meta_mkProjections_spec__13___redArg(v___x_1528_, v___x_1529_, v___f_1527_, v_a_1520_, v_a_1521_, v_a_1522_, v_a_1523_);
return v___x_1530_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_mkProjections___boxed(lean_object* v_n_1531_, lean_object* v_projDecls_1532_, lean_object* v_instImplicit_1533_, lean_object* v_a_1534_, lean_object* v_a_1535_, lean_object* v_a_1536_, lean_object* v_a_1537_, lean_object* v_a_1538_){
_start:
{
uint8_t v_instImplicit_boxed_1539_; lean_object* v_res_1540_; 
v_instImplicit_boxed_1539_ = lean_unbox(v_instImplicit_1533_);
v_res_1540_ = l_Lean_Meta_mkProjections(v_n_1531_, v_projDecls_1532_, v_instImplicit_boxed_1539_, v_a_1534_, v_a_1535_, v_a_1536_, v_a_1537_);
lean_dec(v_a_1537_);
lean_dec_ref(v_a_1536_);
lean_dec(v_a_1535_);
lean_dec_ref(v_a_1534_);
return v_res_1540_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_mkProjections_spec__3(uint8_t v_instImplicit_1541_, lean_object* v_as_1542_, size_t v_sz_1543_, size_t v_i_1544_, lean_object* v_b_1545_, lean_object* v___y_1546_, lean_object* v___y_1547_, lean_object* v___y_1548_, lean_object* v___y_1549_){
_start:
{
lean_object* v___x_1551_; 
v___x_1551_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_mkProjections_spec__3___redArg(v_instImplicit_1541_, v_as_1542_, v_sz_1543_, v_i_1544_, v_b_1545_, v___y_1546_, v___y_1548_, v___y_1549_);
return v___x_1551_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_mkProjections_spec__3___boxed(lean_object* v_instImplicit_1552_, lean_object* v_as_1553_, lean_object* v_sz_1554_, lean_object* v_i_1555_, lean_object* v_b_1556_, lean_object* v___y_1557_, lean_object* v___y_1558_, lean_object* v___y_1559_, lean_object* v___y_1560_, lean_object* v___y_1561_){
_start:
{
uint8_t v_instImplicit_boxed_1562_; size_t v_sz_boxed_1563_; size_t v_i_boxed_1564_; lean_object* v_res_1565_; 
v_instImplicit_boxed_1562_ = lean_unbox(v_instImplicit_1552_);
v_sz_boxed_1563_ = lean_unbox_usize(v_sz_1554_);
lean_dec(v_sz_1554_);
v_i_boxed_1564_ = lean_unbox_usize(v_i_1555_);
lean_dec(v_i_1555_);
v_res_1565_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_mkProjections_spec__3(v_instImplicit_boxed_1562_, v_as_1553_, v_sz_boxed_1563_, v_i_boxed_1564_, v_b_1556_, v___y_1557_, v___y_1558_, v___y_1559_, v___y_1560_);
lean_dec(v___y_1560_);
lean_dec_ref(v___y_1559_);
lean_dec(v___y_1558_);
lean_dec_ref(v___y_1557_);
lean_dec_ref(v_as_1553_);
return v_res_1565_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_Meta_mkProjections_spec__4_spec__5(lean_object* v_00_u03b2_1566_){
_start:
{
lean_object* v___x_1567_; 
v___x_1567_ = lean_obj_once(&l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_mkProjections_spec__9_spec__12___redArg___closed__2, &l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_mkProjections_spec__9_spec__12___redArg___closed__2_once, _init_l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_mkProjections_spec__9_spec__12___redArg___closed__2);
return v___x_1567_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedBudgetedCache_default___at___00Lean_Meta_mkProjections_spec__4___redArg(){
_start:
{
lean_object* v___x_1569_; 
v___x_1569_ = lean_obj_once(&l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_mkProjections_spec__9_spec__12___redArg___closed__2, &l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_mkProjections_spec__9_spec__12___redArg___closed__2_once, _init_l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_mkProjections_spec__9_spec__12___redArg___closed__2);
return v___x_1569_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedBudgetedCache_default___at___00Lean_Meta_mkProjections_spec__4___redArg___boxed(lean_object* v___dummy_1570_){
_start:
{
lean_object* v_res_1571_; 
v_res_1571_ = l_Lean_instInhabitedBudgetedCache_default___at___00Lean_Meta_mkProjections_spec__4___redArg();
return v_res_1571_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedBudgetedCache_default___at___00Lean_Meta_mkProjections_spec__4(lean_object* v_00_u03b2_1572_){
_start:
{
lean_object* v___x_1573_; 
v___x_1573_ = lean_obj_once(&l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_mkProjections_spec__9_spec__12___redArg___closed__2, &l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_mkProjections_spec__9_spec__12___redArg___closed__2_once, _init_l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_mkProjections_spec__9_spec__12___redArg___closed__2);
return v___x_1573_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwErrorAt___at___00Lean_Meta_mkProjections_spec__8(lean_object* v_00_u03b1_1574_, lean_object* v_ref_1575_, lean_object* v_msg_1576_, lean_object* v___y_1577_, lean_object* v___y_1578_, lean_object* v___y_1579_, lean_object* v___y_1580_){
_start:
{
lean_object* v___x_1582_; 
v___x_1582_ = l_Lean_throwErrorAt___at___00Lean_Meta_mkProjections_spec__8___redArg(v_ref_1575_, v_msg_1576_, v___y_1577_, v___y_1578_, v___y_1579_, v___y_1580_);
return v___x_1582_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwErrorAt___at___00Lean_Meta_mkProjections_spec__8___boxed(lean_object* v_00_u03b1_1583_, lean_object* v_ref_1584_, lean_object* v_msg_1585_, lean_object* v___y_1586_, lean_object* v___y_1587_, lean_object* v___y_1588_, lean_object* v___y_1589_, lean_object* v___y_1590_){
_start:
{
lean_object* v_res_1591_; 
v_res_1591_ = l_Lean_throwErrorAt___at___00Lean_Meta_mkProjections_spec__8(v_00_u03b1_1583_, v_ref_1584_, v_msg_1585_, v___y_1586_, v___y_1587_, v___y_1588_, v___y_1589_);
lean_dec(v___y_1589_);
lean_dec_ref(v___y_1588_);
lean_dec(v___y_1587_);
lean_dec_ref(v___y_1586_);
lean_dec(v_ref_1584_);
return v_res_1591_;
}
}
LEAN_EXPORT lean_object* l_Lean_withoutExporting___at___00Lean_Meta_mkProjections_spec__9(lean_object* v_00_u03b1_1592_, lean_object* v_x_1593_, uint8_t v_when_1594_, lean_object* v___y_1595_, lean_object* v___y_1596_, lean_object* v___y_1597_, lean_object* v___y_1598_){
_start:
{
lean_object* v___x_1600_; 
v___x_1600_ = l_Lean_withoutExporting___at___00Lean_Meta_mkProjections_spec__9___redArg(v_x_1593_, v_when_1594_, v___y_1595_, v___y_1596_, v___y_1597_, v___y_1598_);
return v___x_1600_;
}
}
LEAN_EXPORT lean_object* l_Lean_withoutExporting___at___00Lean_Meta_mkProjections_spec__9___boxed(lean_object* v_00_u03b1_1601_, lean_object* v_x_1602_, lean_object* v_when_1603_, lean_object* v___y_1604_, lean_object* v___y_1605_, lean_object* v___y_1606_, lean_object* v___y_1607_, lean_object* v___y_1608_){
_start:
{
uint8_t v_when_boxed_1609_; lean_object* v_res_1610_; 
v_when_boxed_1609_ = lean_unbox(v_when_1603_);
v_res_1610_ = l_Lean_withoutExporting___at___00Lean_Meta_mkProjections_spec__9(v_00_u03b1_1601_, v_x_1602_, v_when_boxed_1609_, v___y_1604_, v___y_1605_, v___y_1606_, v___y_1607_);
lean_dec(v___y_1607_);
lean_dec_ref(v___y_1606_);
lean_dec(v___y_1605_);
lean_dec_ref(v___y_1604_);
return v_res_1610_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_mkProjections_spec__10(lean_object* v_upperBound_1611_, lean_object* v_projDecls_1612_, lean_object* v___x_1613_, lean_object* v___x_1614_, uint8_t v_instImplicit_1615_, lean_object* v___x_1616_, lean_object* v_params_1617_, lean_object* v_self_1618_, lean_object* v_a_1619_, lean_object* v___x_1620_, lean_object* v_n_1621_, lean_object* v___x_1622_, uint8_t v_a_1623_, lean_object* v_inst_1624_, lean_object* v_R_1625_, lean_object* v_a_1626_, lean_object* v_b_1627_, lean_object* v_c_1628_, lean_object* v___y_1629_, lean_object* v___y_1630_, lean_object* v___y_1631_, lean_object* v___y_1632_){
_start:
{
lean_object* v___x_1634_; 
v___x_1634_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_mkProjections_spec__10___redArg(v_upperBound_1611_, v_projDecls_1612_, v___x_1613_, v___x_1614_, v_instImplicit_1615_, v___x_1616_, v_params_1617_, v_self_1618_, v_a_1619_, v___x_1620_, v_n_1621_, v___x_1622_, v_a_1623_, v_a_1626_, v_b_1627_, v___y_1629_, v___y_1630_, v___y_1631_, v___y_1632_);
return v___x_1634_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_mkProjections_spec__10___boxed(lean_object** _args){
lean_object* v_upperBound_1635_ = _args[0];
lean_object* v_projDecls_1636_ = _args[1];
lean_object* v___x_1637_ = _args[2];
lean_object* v___x_1638_ = _args[3];
lean_object* v_instImplicit_1639_ = _args[4];
lean_object* v___x_1640_ = _args[5];
lean_object* v_params_1641_ = _args[6];
lean_object* v_self_1642_ = _args[7];
lean_object* v_a_1643_ = _args[8];
lean_object* v___x_1644_ = _args[9];
lean_object* v_n_1645_ = _args[10];
lean_object* v___x_1646_ = _args[11];
lean_object* v_a_1647_ = _args[12];
lean_object* v_inst_1648_ = _args[13];
lean_object* v_R_1649_ = _args[14];
lean_object* v_a_1650_ = _args[15];
lean_object* v_b_1651_ = _args[16];
lean_object* v_c_1652_ = _args[17];
lean_object* v___y_1653_ = _args[18];
lean_object* v___y_1654_ = _args[19];
lean_object* v___y_1655_ = _args[20];
lean_object* v___y_1656_ = _args[21];
lean_object* v___y_1657_ = _args[22];
_start:
{
uint8_t v_instImplicit_boxed_1658_; uint8_t v_a_20079__boxed_1659_; lean_object* v_res_1660_; 
v_instImplicit_boxed_1658_ = lean_unbox(v_instImplicit_1639_);
v_a_20079__boxed_1659_ = lean_unbox(v_a_1647_);
v_res_1660_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_mkProjections_spec__10(v_upperBound_1635_, v_projDecls_1636_, v___x_1637_, v___x_1638_, v_instImplicit_boxed_1658_, v___x_1640_, v_params_1641_, v_self_1642_, v_a_1643_, v___x_1644_, v_n_1645_, v___x_1646_, v_a_20079__boxed_1659_, v_inst_1648_, v_R_1649_, v_a_1650_, v_b_1651_, v_c_1652_, v___y_1653_, v___y_1654_, v___y_1655_, v___y_1656_);
lean_dec(v___y_1656_);
lean_dec_ref(v___y_1655_);
lean_dec(v___y_1654_);
lean_dec_ref(v___y_1653_);
lean_dec_ref(v_projDecls_1636_);
lean_dec(v_upperBound_1635_);
return v_res_1660_;
}
}
LEAN_EXPORT lean_object* l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00Lean_Meta_mkProjections_spec__7_spec__9(lean_object* v_declName_1661_, uint8_t v_s_1662_, lean_object* v___y_1663_, lean_object* v___y_1664_, lean_object* v___y_1665_, lean_object* v___y_1666_){
_start:
{
lean_object* v___x_1668_; 
v___x_1668_ = l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00Lean_Meta_mkProjections_spec__7_spec__9___redArg(v_declName_1661_, v_s_1662_, v___y_1664_, v___y_1666_);
return v___x_1668_;
}
}
LEAN_EXPORT lean_object* l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00Lean_Meta_mkProjections_spec__7_spec__9___boxed(lean_object* v_declName_1669_, lean_object* v_s_1670_, lean_object* v___y_1671_, lean_object* v___y_1672_, lean_object* v___y_1673_, lean_object* v___y_1674_, lean_object* v___y_1675_){
_start:
{
uint8_t v_s_boxed_1676_; lean_object* v_res_1677_; 
v_s_boxed_1676_ = lean_unbox(v_s_1670_);
v_res_1677_ = l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00Lean_Meta_mkProjections_spec__7_spec__9(v_declName_1669_, v_s_boxed_1676_, v___y_1671_, v___y_1672_, v___y_1673_, v___y_1674_);
lean_dec(v___y_1674_);
lean_dec_ref(v___y_1673_);
lean_dec(v___y_1672_);
lean_dec_ref(v___y_1671_);
return v_res_1677_;
}
}
LEAN_EXPORT lean_object* l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_mkProjections_spec__9_spec__12(lean_object* v_00_u03b1_1678_, lean_object* v_x_1679_, uint8_t v_isExporting_1680_, lean_object* v___y_1681_, lean_object* v___y_1682_, lean_object* v___y_1683_, lean_object* v___y_1684_){
_start:
{
lean_object* v___x_1686_; 
v___x_1686_ = l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_mkProjections_spec__9_spec__12___redArg(v_x_1679_, v_isExporting_1680_, v___y_1681_, v___y_1682_, v___y_1683_, v___y_1684_);
return v___x_1686_;
}
}
LEAN_EXPORT lean_object* l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_mkProjections_spec__9_spec__12___boxed(lean_object* v_00_u03b1_1687_, lean_object* v_x_1688_, lean_object* v_isExporting_1689_, lean_object* v___y_1690_, lean_object* v___y_1691_, lean_object* v___y_1692_, lean_object* v___y_1693_, lean_object* v___y_1694_){
_start:
{
uint8_t v_isExporting_boxed_1695_; lean_object* v_res_1696_; 
v_isExporting_boxed_1695_ = lean_unbox(v_isExporting_1689_);
v_res_1696_ = l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_mkProjections_spec__9_spec__12(v_00_u03b1_1687_, v_x_1688_, v_isExporting_boxed_1695_, v___y_1690_, v___y_1691_, v___y_1692_, v___y_1693_);
lean_dec(v___y_1693_);
lean_dec_ref(v___y_1692_);
lean_dec(v___y_1691_);
lean_dec_ref(v___y_1690_);
return v_res_1696_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withNewMCtxDepth___at___00__private_Lean_Meta_Structure_0__Lean_Meta_etaStruct_x3f_sameParams_spec__1___redArg(lean_object* v_k_1697_, uint8_t v_allowLevelAssignments_1698_, lean_object* v___y_1699_, lean_object* v___y_1700_, lean_object* v___y_1701_, lean_object* v___y_1702_){
_start:
{
lean_object* v___x_1704_; 
v___x_1704_ = l___private_Lean_Meta_Basic_0__Lean_Meta_withNewMCtxDepthImp(lean_box(0), v_allowLevelAssignments_1698_, v_k_1697_, v___y_1699_, v___y_1700_, v___y_1701_, v___y_1702_);
if (lean_obj_tag(v___x_1704_) == 0)
{
lean_object* v_a_1705_; lean_object* v___x_1707_; uint8_t v_isShared_1708_; uint8_t v_isSharedCheck_1712_; 
v_a_1705_ = lean_ctor_get(v___x_1704_, 0);
v_isSharedCheck_1712_ = !lean_is_exclusive(v___x_1704_);
if (v_isSharedCheck_1712_ == 0)
{
v___x_1707_ = v___x_1704_;
v_isShared_1708_ = v_isSharedCheck_1712_;
goto v_resetjp_1706_;
}
else
{
lean_inc(v_a_1705_);
lean_dec(v___x_1704_);
v___x_1707_ = lean_box(0);
v_isShared_1708_ = v_isSharedCheck_1712_;
goto v_resetjp_1706_;
}
v_resetjp_1706_:
{
lean_object* v___x_1710_; 
if (v_isShared_1708_ == 0)
{
v___x_1710_ = v___x_1707_;
goto v_reusejp_1709_;
}
else
{
lean_object* v_reuseFailAlloc_1711_; 
v_reuseFailAlloc_1711_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1711_, 0, v_a_1705_);
v___x_1710_ = v_reuseFailAlloc_1711_;
goto v_reusejp_1709_;
}
v_reusejp_1709_:
{
return v___x_1710_;
}
}
}
else
{
lean_object* v_a_1713_; lean_object* v___x_1715_; uint8_t v_isShared_1716_; uint8_t v_isSharedCheck_1720_; 
v_a_1713_ = lean_ctor_get(v___x_1704_, 0);
v_isSharedCheck_1720_ = !lean_is_exclusive(v___x_1704_);
if (v_isSharedCheck_1720_ == 0)
{
v___x_1715_ = v___x_1704_;
v_isShared_1716_ = v_isSharedCheck_1720_;
goto v_resetjp_1714_;
}
else
{
lean_inc(v_a_1713_);
lean_dec(v___x_1704_);
v___x_1715_ = lean_box(0);
v_isShared_1716_ = v_isSharedCheck_1720_;
goto v_resetjp_1714_;
}
v_resetjp_1714_:
{
lean_object* v___x_1718_; 
if (v_isShared_1716_ == 0)
{
v___x_1718_ = v___x_1715_;
goto v_reusejp_1717_;
}
else
{
lean_object* v_reuseFailAlloc_1719_; 
v_reuseFailAlloc_1719_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1719_, 0, v_a_1713_);
v___x_1718_ = v_reuseFailAlloc_1719_;
goto v_reusejp_1717_;
}
v_reusejp_1717_:
{
return v___x_1718_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withNewMCtxDepth___at___00__private_Lean_Meta_Structure_0__Lean_Meta_etaStruct_x3f_sameParams_spec__1___redArg___boxed(lean_object* v_k_1721_, lean_object* v_allowLevelAssignments_1722_, lean_object* v___y_1723_, lean_object* v___y_1724_, lean_object* v___y_1725_, lean_object* v___y_1726_, lean_object* v___y_1727_){
_start:
{
uint8_t v_allowLevelAssignments_boxed_1728_; lean_object* v_res_1729_; 
v_allowLevelAssignments_boxed_1728_ = lean_unbox(v_allowLevelAssignments_1722_);
v_res_1729_ = l_Lean_Meta_withNewMCtxDepth___at___00__private_Lean_Meta_Structure_0__Lean_Meta_etaStruct_x3f_sameParams_spec__1___redArg(v_k_1721_, v_allowLevelAssignments_boxed_1728_, v___y_1723_, v___y_1724_, v___y_1725_, v___y_1726_);
lean_dec(v___y_1726_);
lean_dec_ref(v___y_1725_);
lean_dec(v___y_1724_);
lean_dec_ref(v___y_1723_);
return v_res_1729_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withNewMCtxDepth___at___00__private_Lean_Meta_Structure_0__Lean_Meta_etaStruct_x3f_sameParams_spec__1(lean_object* v_00_u03b1_1730_, lean_object* v_k_1731_, uint8_t v_allowLevelAssignments_1732_, lean_object* v___y_1733_, lean_object* v___y_1734_, lean_object* v___y_1735_, lean_object* v___y_1736_){
_start:
{
lean_object* v___x_1738_; 
v___x_1738_ = l_Lean_Meta_withNewMCtxDepth___at___00__private_Lean_Meta_Structure_0__Lean_Meta_etaStruct_x3f_sameParams_spec__1___redArg(v_k_1731_, v_allowLevelAssignments_1732_, v___y_1733_, v___y_1734_, v___y_1735_, v___y_1736_);
return v___x_1738_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withNewMCtxDepth___at___00__private_Lean_Meta_Structure_0__Lean_Meta_etaStruct_x3f_sameParams_spec__1___boxed(lean_object* v_00_u03b1_1739_, lean_object* v_k_1740_, lean_object* v_allowLevelAssignments_1741_, lean_object* v___y_1742_, lean_object* v___y_1743_, lean_object* v___y_1744_, lean_object* v___y_1745_, lean_object* v___y_1746_){
_start:
{
uint8_t v_allowLevelAssignments_boxed_1747_; lean_object* v_res_1748_; 
v_allowLevelAssignments_boxed_1747_ = lean_unbox(v_allowLevelAssignments_1741_);
v_res_1748_ = l_Lean_Meta_withNewMCtxDepth___at___00__private_Lean_Meta_Structure_0__Lean_Meta_etaStruct_x3f_sameParams_spec__1(v_00_u03b1_1739_, v_k_1740_, v_allowLevelAssignments_boxed_1747_, v___y_1742_, v___y_1743_, v___y_1744_, v___y_1745_);
lean_dec(v___y_1745_);
lean_dec_ref(v___y_1744_);
lean_dec(v___y_1743_);
lean_dec_ref(v___y_1742_);
return v_res_1748_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Structure_0__Lean_Meta_etaStruct_x3f_sameParams_spec__0(lean_object* v_as_1749_, size_t v_sz_1750_, size_t v_i_1751_, lean_object* v_b_1752_, lean_object* v___y_1753_, lean_object* v___y_1754_, lean_object* v___y_1755_, lean_object* v___y_1756_){
_start:
{
uint8_t v___x_1758_; 
v___x_1758_ = lean_usize_dec_lt(v_i_1751_, v_sz_1750_);
if (v___x_1758_ == 0)
{
lean_object* v___x_1759_; 
v___x_1759_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1759_, 0, v_b_1752_);
return v___x_1759_;
}
else
{
lean_object* v_snd_1760_; lean_object* v___x_1762_; uint8_t v_isShared_1763_; uint8_t v_isSharedCheck_1815_; 
v_snd_1760_ = lean_ctor_get(v_b_1752_, 1);
v_isSharedCheck_1815_ = !lean_is_exclusive(v_b_1752_);
if (v_isSharedCheck_1815_ == 0)
{
lean_object* v_unused_1816_; 
v_unused_1816_ = lean_ctor_get(v_b_1752_, 0);
lean_dec(v_unused_1816_);
v___x_1762_ = v_b_1752_;
v_isShared_1763_ = v_isSharedCheck_1815_;
goto v_resetjp_1761_;
}
else
{
lean_inc(v_snd_1760_);
lean_dec(v_b_1752_);
v___x_1762_ = lean_box(0);
v_isShared_1763_ = v_isSharedCheck_1815_;
goto v_resetjp_1761_;
}
v_resetjp_1761_:
{
lean_object* v_array_1764_; lean_object* v_start_1765_; lean_object* v_stop_1766_; lean_object* v___x_1767_; uint8_t v___x_1768_; 
v_array_1764_ = lean_ctor_get(v_snd_1760_, 0);
v_start_1765_ = lean_ctor_get(v_snd_1760_, 1);
v_stop_1766_ = lean_ctor_get(v_snd_1760_, 2);
v___x_1767_ = lean_box(0);
v___x_1768_ = lean_nat_dec_lt(v_start_1765_, v_stop_1766_);
if (v___x_1768_ == 0)
{
lean_object* v___x_1770_; 
if (v_isShared_1763_ == 0)
{
lean_ctor_set(v___x_1762_, 0, v___x_1767_);
v___x_1770_ = v___x_1762_;
goto v_reusejp_1769_;
}
else
{
lean_object* v_reuseFailAlloc_1772_; 
v_reuseFailAlloc_1772_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1772_, 0, v___x_1767_);
lean_ctor_set(v_reuseFailAlloc_1772_, 1, v_snd_1760_);
v___x_1770_ = v_reuseFailAlloc_1772_;
goto v_reusejp_1769_;
}
v_reusejp_1769_:
{
lean_object* v___x_1771_; 
v___x_1771_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1771_, 0, v___x_1770_);
return v___x_1771_;
}
}
else
{
lean_object* v___x_1774_; uint8_t v_isShared_1775_; uint8_t v_isSharedCheck_1811_; 
lean_inc(v_stop_1766_);
lean_inc(v_start_1765_);
lean_inc_ref(v_array_1764_);
v_isSharedCheck_1811_ = !lean_is_exclusive(v_snd_1760_);
if (v_isSharedCheck_1811_ == 0)
{
lean_object* v_unused_1812_; lean_object* v_unused_1813_; lean_object* v_unused_1814_; 
v_unused_1812_ = lean_ctor_get(v_snd_1760_, 2);
lean_dec(v_unused_1812_);
v_unused_1813_ = lean_ctor_get(v_snd_1760_, 1);
lean_dec(v_unused_1813_);
v_unused_1814_ = lean_ctor_get(v_snd_1760_, 0);
lean_dec(v_unused_1814_);
v___x_1774_ = v_snd_1760_;
v_isShared_1775_ = v_isSharedCheck_1811_;
goto v_resetjp_1773_;
}
else
{
lean_dec(v_snd_1760_);
v___x_1774_ = lean_box(0);
v_isShared_1775_ = v_isSharedCheck_1811_;
goto v_resetjp_1773_;
}
v_resetjp_1773_:
{
lean_object* v_a_1776_; lean_object* v___x_1777_; lean_object* v___x_1778_; lean_object* v___x_1779_; lean_object* v___x_1781_; 
v_a_1776_ = lean_array_uget_borrowed(v_as_1749_, v_i_1751_);
v___x_1777_ = lean_array_fget(v_array_1764_, v_start_1765_);
v___x_1778_ = lean_unsigned_to_nat(1u);
v___x_1779_ = lean_nat_add(v_start_1765_, v___x_1778_);
lean_dec(v_start_1765_);
if (v_isShared_1775_ == 0)
{
lean_ctor_set(v___x_1774_, 1, v___x_1779_);
v___x_1781_ = v___x_1774_;
goto v_reusejp_1780_;
}
else
{
lean_object* v_reuseFailAlloc_1810_; 
v_reuseFailAlloc_1810_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_1810_, 0, v_array_1764_);
lean_ctor_set(v_reuseFailAlloc_1810_, 1, v___x_1779_);
lean_ctor_set(v_reuseFailAlloc_1810_, 2, v_stop_1766_);
v___x_1781_ = v_reuseFailAlloc_1810_;
goto v_reusejp_1780_;
}
v_reusejp_1780_:
{
lean_object* v___x_1782_; 
lean_inc(v_a_1776_);
v___x_1782_ = l_Lean_Meta_isExprDefEqGuarded(v_a_1776_, v___x_1777_, v___y_1753_, v___y_1754_, v___y_1755_, v___y_1756_);
if (lean_obj_tag(v___x_1782_) == 0)
{
lean_object* v_a_1783_; lean_object* v___x_1785_; uint8_t v_isShared_1786_; uint8_t v_isSharedCheck_1801_; 
v_a_1783_ = lean_ctor_get(v___x_1782_, 0);
v_isSharedCheck_1801_ = !lean_is_exclusive(v___x_1782_);
if (v_isSharedCheck_1801_ == 0)
{
v___x_1785_ = v___x_1782_;
v_isShared_1786_ = v_isSharedCheck_1801_;
goto v_resetjp_1784_;
}
else
{
lean_inc(v_a_1783_);
lean_dec(v___x_1782_);
v___x_1785_ = lean_box(0);
v_isShared_1786_ = v_isSharedCheck_1801_;
goto v_resetjp_1784_;
}
v_resetjp_1784_:
{
uint8_t v___x_1787_; 
v___x_1787_ = lean_unbox(v_a_1783_);
if (v___x_1787_ == 0)
{
lean_object* v___x_1788_; lean_object* v___x_1790_; 
v___x_1788_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1788_, 0, v_a_1783_);
if (v_isShared_1763_ == 0)
{
lean_ctor_set(v___x_1762_, 1, v___x_1781_);
lean_ctor_set(v___x_1762_, 0, v___x_1788_);
v___x_1790_ = v___x_1762_;
goto v_reusejp_1789_;
}
else
{
lean_object* v_reuseFailAlloc_1794_; 
v_reuseFailAlloc_1794_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1794_, 0, v___x_1788_);
lean_ctor_set(v_reuseFailAlloc_1794_, 1, v___x_1781_);
v___x_1790_ = v_reuseFailAlloc_1794_;
goto v_reusejp_1789_;
}
v_reusejp_1789_:
{
lean_object* v___x_1792_; 
if (v_isShared_1786_ == 0)
{
lean_ctor_set(v___x_1785_, 0, v___x_1790_);
v___x_1792_ = v___x_1785_;
goto v_reusejp_1791_;
}
else
{
lean_object* v_reuseFailAlloc_1793_; 
v_reuseFailAlloc_1793_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1793_, 0, v___x_1790_);
v___x_1792_ = v_reuseFailAlloc_1793_;
goto v_reusejp_1791_;
}
v_reusejp_1791_:
{
return v___x_1792_;
}
}
}
else
{
lean_object* v___x_1796_; 
lean_del_object(v___x_1785_);
lean_dec(v_a_1783_);
if (v_isShared_1763_ == 0)
{
lean_ctor_set(v___x_1762_, 1, v___x_1781_);
lean_ctor_set(v___x_1762_, 0, v___x_1767_);
v___x_1796_ = v___x_1762_;
goto v_reusejp_1795_;
}
else
{
lean_object* v_reuseFailAlloc_1800_; 
v_reuseFailAlloc_1800_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1800_, 0, v___x_1767_);
lean_ctor_set(v_reuseFailAlloc_1800_, 1, v___x_1781_);
v___x_1796_ = v_reuseFailAlloc_1800_;
goto v_reusejp_1795_;
}
v_reusejp_1795_:
{
size_t v___x_1797_; size_t v___x_1798_; 
v___x_1797_ = ((size_t)1ULL);
v___x_1798_ = lean_usize_add(v_i_1751_, v___x_1797_);
v_i_1751_ = v___x_1798_;
v_b_1752_ = v___x_1796_;
goto _start;
}
}
}
}
else
{
lean_object* v_a_1802_; lean_object* v___x_1804_; uint8_t v_isShared_1805_; uint8_t v_isSharedCheck_1809_; 
lean_dec_ref(v___x_1781_);
lean_del_object(v___x_1762_);
v_a_1802_ = lean_ctor_get(v___x_1782_, 0);
v_isSharedCheck_1809_ = !lean_is_exclusive(v___x_1782_);
if (v_isSharedCheck_1809_ == 0)
{
v___x_1804_ = v___x_1782_;
v_isShared_1805_ = v_isSharedCheck_1809_;
goto v_resetjp_1803_;
}
else
{
lean_inc(v_a_1802_);
lean_dec(v___x_1782_);
v___x_1804_ = lean_box(0);
v_isShared_1805_ = v_isSharedCheck_1809_;
goto v_resetjp_1803_;
}
v_resetjp_1803_:
{
lean_object* v___x_1807_; 
if (v_isShared_1805_ == 0)
{
v___x_1807_ = v___x_1804_;
goto v_reusejp_1806_;
}
else
{
lean_object* v_reuseFailAlloc_1808_; 
v_reuseFailAlloc_1808_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1808_, 0, v_a_1802_);
v___x_1807_ = v_reuseFailAlloc_1808_;
goto v_reusejp_1806_;
}
v_reusejp_1806_:
{
return v___x_1807_;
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
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Structure_0__Lean_Meta_etaStruct_x3f_sameParams_spec__0___boxed(lean_object* v_as_1817_, lean_object* v_sz_1818_, lean_object* v_i_1819_, lean_object* v_b_1820_, lean_object* v___y_1821_, lean_object* v___y_1822_, lean_object* v___y_1823_, lean_object* v___y_1824_, lean_object* v___y_1825_){
_start:
{
size_t v_sz_boxed_1826_; size_t v_i_boxed_1827_; lean_object* v_res_1828_; 
v_sz_boxed_1826_ = lean_unbox_usize(v_sz_1818_);
lean_dec(v_sz_1818_);
v_i_boxed_1827_ = lean_unbox_usize(v_i_1819_);
lean_dec(v_i_1819_);
v_res_1828_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Structure_0__Lean_Meta_etaStruct_x3f_sameParams_spec__0(v_as_1817_, v_sz_boxed_1826_, v_i_boxed_1827_, v_b_1820_, v___y_1821_, v___y_1822_, v___y_1823_, v___y_1824_);
lean_dec(v___y_1824_);
lean_dec_ref(v___y_1823_);
lean_dec(v___y_1822_);
lean_dec_ref(v___y_1821_);
lean_dec_ref(v_as_1817_);
return v_res_1828_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Structure_0__Lean_Meta_etaStruct_x3f_sameParams___lam__0(uint8_t v___x_1829_, lean_object* v_params2_1830_, lean_object* v___x_1831_, lean_object* v_params1_1832_, uint8_t v___x_1833_, lean_object* v___y_1834_, lean_object* v___y_1835_, lean_object* v___y_1836_, lean_object* v___y_1837_){
_start:
{
if (v___x_1829_ == 0)
{
lean_object* v___x_1839_; lean_object* v___x_1840_; 
lean_dec(v___x_1831_);
lean_dec_ref(v_params2_1830_);
v___x_1839_ = lean_box(v___x_1829_);
v___x_1840_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1840_, 0, v___x_1839_);
return v___x_1840_;
}
else
{
lean_object* v___x_1841_; lean_object* v___x_1842_; lean_object* v___x_1843_; lean_object* v___x_1844_; size_t v_sz_1845_; size_t v___x_1846_; lean_object* v___x_1847_; 
v___x_1841_ = lean_unsigned_to_nat(0u);
v___x_1842_ = l_Array_toSubarray___redArg(v_params2_1830_, v___x_1841_, v___x_1831_);
v___x_1843_ = lean_box(0);
v___x_1844_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1844_, 0, v___x_1843_);
lean_ctor_set(v___x_1844_, 1, v___x_1842_);
v_sz_1845_ = lean_array_size(v_params1_1832_);
v___x_1846_ = ((size_t)0ULL);
v___x_1847_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Structure_0__Lean_Meta_etaStruct_x3f_sameParams_spec__0(v_params1_1832_, v_sz_1845_, v___x_1846_, v___x_1844_, v___y_1834_, v___y_1835_, v___y_1836_, v___y_1837_);
if (lean_obj_tag(v___x_1847_) == 0)
{
lean_object* v_a_1848_; lean_object* v___x_1850_; uint8_t v_isShared_1851_; uint8_t v_isSharedCheck_1861_; 
v_a_1848_ = lean_ctor_get(v___x_1847_, 0);
v_isSharedCheck_1861_ = !lean_is_exclusive(v___x_1847_);
if (v_isSharedCheck_1861_ == 0)
{
v___x_1850_ = v___x_1847_;
v_isShared_1851_ = v_isSharedCheck_1861_;
goto v_resetjp_1849_;
}
else
{
lean_inc(v_a_1848_);
lean_dec(v___x_1847_);
v___x_1850_ = lean_box(0);
v_isShared_1851_ = v_isSharedCheck_1861_;
goto v_resetjp_1849_;
}
v_resetjp_1849_:
{
lean_object* v_fst_1852_; 
v_fst_1852_ = lean_ctor_get(v_a_1848_, 0);
lean_inc(v_fst_1852_);
lean_dec(v_a_1848_);
if (lean_obj_tag(v_fst_1852_) == 0)
{
lean_object* v___x_1853_; lean_object* v___x_1855_; 
v___x_1853_ = lean_box(v___x_1833_);
if (v_isShared_1851_ == 0)
{
lean_ctor_set(v___x_1850_, 0, v___x_1853_);
v___x_1855_ = v___x_1850_;
goto v_reusejp_1854_;
}
else
{
lean_object* v_reuseFailAlloc_1856_; 
v_reuseFailAlloc_1856_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1856_, 0, v___x_1853_);
v___x_1855_ = v_reuseFailAlloc_1856_;
goto v_reusejp_1854_;
}
v_reusejp_1854_:
{
return v___x_1855_;
}
}
else
{
lean_object* v_val_1857_; lean_object* v___x_1859_; 
v_val_1857_ = lean_ctor_get(v_fst_1852_, 0);
lean_inc(v_val_1857_);
lean_dec_ref_known(v_fst_1852_, 1);
if (v_isShared_1851_ == 0)
{
lean_ctor_set(v___x_1850_, 0, v_val_1857_);
v___x_1859_ = v___x_1850_;
goto v_reusejp_1858_;
}
else
{
lean_object* v_reuseFailAlloc_1860_; 
v_reuseFailAlloc_1860_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1860_, 0, v_val_1857_);
v___x_1859_ = v_reuseFailAlloc_1860_;
goto v_reusejp_1858_;
}
v_reusejp_1858_:
{
return v___x_1859_;
}
}
}
}
else
{
lean_object* v_a_1862_; lean_object* v___x_1864_; uint8_t v_isShared_1865_; uint8_t v_isSharedCheck_1869_; 
v_a_1862_ = lean_ctor_get(v___x_1847_, 0);
v_isSharedCheck_1869_ = !lean_is_exclusive(v___x_1847_);
if (v_isSharedCheck_1869_ == 0)
{
v___x_1864_ = v___x_1847_;
v_isShared_1865_ = v_isSharedCheck_1869_;
goto v_resetjp_1863_;
}
else
{
lean_inc(v_a_1862_);
lean_dec(v___x_1847_);
v___x_1864_ = lean_box(0);
v_isShared_1865_ = v_isSharedCheck_1869_;
goto v_resetjp_1863_;
}
v_resetjp_1863_:
{
lean_object* v___x_1867_; 
if (v_isShared_1865_ == 0)
{
v___x_1867_ = v___x_1864_;
goto v_reusejp_1866_;
}
else
{
lean_object* v_reuseFailAlloc_1868_; 
v_reuseFailAlloc_1868_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1868_, 0, v_a_1862_);
v___x_1867_ = v_reuseFailAlloc_1868_;
goto v_reusejp_1866_;
}
v_reusejp_1866_:
{
return v___x_1867_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Structure_0__Lean_Meta_etaStruct_x3f_sameParams___lam__0___boxed(lean_object* v___x_1870_, lean_object* v_params2_1871_, lean_object* v___x_1872_, lean_object* v_params1_1873_, lean_object* v___x_1874_, lean_object* v___y_1875_, lean_object* v___y_1876_, lean_object* v___y_1877_, lean_object* v___y_1878_, lean_object* v___y_1879_){
_start:
{
uint8_t v___x_2006__boxed_1880_; uint8_t v___x_2008__boxed_1881_; lean_object* v_res_1882_; 
v___x_2006__boxed_1880_ = lean_unbox(v___x_1870_);
v___x_2008__boxed_1881_ = lean_unbox(v___x_1874_);
v_res_1882_ = l___private_Lean_Meta_Structure_0__Lean_Meta_etaStruct_x3f_sameParams___lam__0(v___x_2006__boxed_1880_, v_params2_1871_, v___x_1872_, v_params1_1873_, v___x_2008__boxed_1881_, v___y_1875_, v___y_1876_, v___y_1877_, v___y_1878_);
lean_dec(v___y_1878_);
lean_dec_ref(v___y_1877_);
lean_dec(v___y_1876_);
lean_dec_ref(v___y_1875_);
lean_dec_ref(v_params1_1873_);
return v_res_1882_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Structure_0__Lean_Meta_etaStruct_x3f_sameParams(lean_object* v_params1_1883_, lean_object* v_params2_1884_, lean_object* v_a_1885_, lean_object* v_a_1886_, lean_object* v_a_1887_, lean_object* v_a_1888_){
_start:
{
lean_object* v___x_1890_; lean_object* v___x_1891_; uint8_t v___x_1892_; uint8_t v___x_1893_; lean_object* v___x_1894_; lean_object* v___x_1895_; lean_object* v___y_1896_; uint8_t v___x_1897_; lean_object* v___x_1898_; 
v___x_1890_ = lean_array_get_size(v_params1_1883_);
v___x_1891_ = lean_array_get_size(v_params2_1884_);
v___x_1892_ = lean_nat_dec_eq(v___x_1890_, v___x_1891_);
v___x_1893_ = 1;
v___x_1894_ = lean_box(v___x_1892_);
v___x_1895_ = lean_box(v___x_1893_);
v___y_1896_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Structure_0__Lean_Meta_etaStruct_x3f_sameParams___lam__0___boxed), 10, 5);
lean_closure_set(v___y_1896_, 0, v___x_1894_);
lean_closure_set(v___y_1896_, 1, v_params2_1884_);
lean_closure_set(v___y_1896_, 2, v___x_1891_);
lean_closure_set(v___y_1896_, 3, v_params1_1883_);
lean_closure_set(v___y_1896_, 4, v___x_1895_);
v___x_1897_ = 0;
v___x_1898_ = l_Lean_Meta_withNewMCtxDepth___at___00__private_Lean_Meta_Structure_0__Lean_Meta_etaStruct_x3f_sameParams_spec__1___redArg(v___y_1896_, v___x_1897_, v_a_1885_, v_a_1886_, v_a_1887_, v_a_1888_);
return v___x_1898_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Structure_0__Lean_Meta_etaStruct_x3f_sameParams___boxed(lean_object* v_params1_1899_, lean_object* v_params2_1900_, lean_object* v_a_1901_, lean_object* v_a_1902_, lean_object* v_a_1903_, lean_object* v_a_1904_, lean_object* v_a_1905_){
_start:
{
lean_object* v_res_1906_; 
v_res_1906_ = l___private_Lean_Meta_Structure_0__Lean_Meta_etaStruct_x3f_sameParams(v_params1_1899_, v_params2_1900_, v_a_1901_, v_a_1902_, v_a_1903_, v_a_1904_);
lean_dec(v_a_1904_);
lean_dec_ref(v_a_1903_);
lean_dec(v_a_1902_);
lean_dec_ref(v_a_1901_);
return v_res_1906_;
}
}
LEAN_EXPORT lean_object* l_Lean_getProjectionFnInfo_x3f___at___00__private_Lean_Meta_Structure_0__Lean_Meta_etaStruct_x3f_getProjectedExpr_spec__0___redArg(lean_object* v_declName_1907_, lean_object* v___y_1908_){
_start:
{
lean_object* v___x_1910_; lean_object* v_env_1911_; lean_object* v___x_1912_; lean_object* v___x_1913_; 
v___x_1910_ = lean_st_ref_get(v___y_1908_);
v_env_1911_ = lean_ctor_get(v___x_1910_, 0);
lean_inc_ref(v_env_1911_);
lean_dec(v___x_1910_);
v___x_1912_ = l_Lean_Environment_getProjectionFnInfo_x3f(v_env_1911_, v_declName_1907_);
v___x_1913_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1913_, 0, v___x_1912_);
return v___x_1913_;
}
}
LEAN_EXPORT lean_object* l_Lean_getProjectionFnInfo_x3f___at___00__private_Lean_Meta_Structure_0__Lean_Meta_etaStruct_x3f_getProjectedExpr_spec__0___redArg___boxed(lean_object* v_declName_1914_, lean_object* v___y_1915_, lean_object* v___y_1916_){
_start:
{
lean_object* v_res_1917_; 
v_res_1917_ = l_Lean_getProjectionFnInfo_x3f___at___00__private_Lean_Meta_Structure_0__Lean_Meta_etaStruct_x3f_getProjectedExpr_spec__0___redArg(v_declName_1914_, v___y_1915_);
lean_dec(v___y_1915_);
return v_res_1917_;
}
}
LEAN_EXPORT lean_object* l_Lean_getProjectionFnInfo_x3f___at___00__private_Lean_Meta_Structure_0__Lean_Meta_etaStruct_x3f_getProjectedExpr_spec__0(lean_object* v_declName_1918_, lean_object* v___y_1919_, lean_object* v___y_1920_, lean_object* v___y_1921_, lean_object* v___y_1922_){
_start:
{
lean_object* v___x_1924_; 
v___x_1924_ = l_Lean_getProjectionFnInfo_x3f___at___00__private_Lean_Meta_Structure_0__Lean_Meta_etaStruct_x3f_getProjectedExpr_spec__0___redArg(v_declName_1918_, v___y_1922_);
return v___x_1924_;
}
}
LEAN_EXPORT lean_object* l_Lean_getProjectionFnInfo_x3f___at___00__private_Lean_Meta_Structure_0__Lean_Meta_etaStruct_x3f_getProjectedExpr_spec__0___boxed(lean_object* v_declName_1925_, lean_object* v___y_1926_, lean_object* v___y_1927_, lean_object* v___y_1928_, lean_object* v___y_1929_, lean_object* v___y_1930_){
_start:
{
lean_object* v_res_1931_; 
v_res_1931_ = l_Lean_getProjectionFnInfo_x3f___at___00__private_Lean_Meta_Structure_0__Lean_Meta_etaStruct_x3f_getProjectedExpr_spec__0(v_declName_1925_, v___y_1926_, v___y_1927_, v___y_1928_, v___y_1929_);
lean_dec(v___y_1929_);
lean_dec_ref(v___y_1928_);
lean_dec(v___y_1927_);
lean_dec_ref(v___y_1926_);
return v_res_1931_;
}
}
static lean_object* _init_l___private_Lean_Meta_Structure_0__Lean_Meta_etaStruct_x3f_getProjectedExpr___closed__0(void){
_start:
{
lean_object* v___x_1932_; lean_object* v_dummy_1933_; 
v___x_1932_ = lean_box(0);
v_dummy_1933_ = l_Lean_Expr_sort___override(v___x_1932_);
return v_dummy_1933_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Structure_0__Lean_Meta_etaStruct_x3f_getProjectedExpr(lean_object* v_ctor_1934_, lean_object* v_induct_1935_, lean_object* v_params_1936_, lean_object* v_idx_1937_, lean_object* v_e_1938_, lean_object* v_x_x3f_1939_, lean_object* v_a_1940_, lean_object* v_a_1941_, lean_object* v_a_1942_, lean_object* v_a_1943_){
_start:
{
if (lean_obj_tag(v_e_1938_) == 11)
{
lean_object* v_typeName_1951_; lean_object* v_idx_1952_; lean_object* v_struct_1953_; uint8_t v___x_2000_; 
v_typeName_1951_ = lean_ctor_get(v_e_1938_, 0);
v_idx_1952_ = lean_ctor_get(v_e_1938_, 1);
v_struct_1953_ = lean_ctor_get(v_e_1938_, 2);
lean_inc_ref(v_struct_1953_);
v___x_2000_ = lean_nat_dec_eq(v_idx_1952_, v_idx_1937_);
if (v___x_2000_ == 0)
{
lean_dec_ref(v_struct_1953_);
lean_dec_ref_known(v_e_1938_, 3);
lean_dec_ref(v_params_1936_);
goto v___jp_1948_;
}
else
{
uint8_t v___x_2001_; 
v___x_2001_ = lean_name_eq(v_induct_1935_, v_typeName_1951_);
if (v___x_2001_ == 0)
{
lean_dec_ref(v_struct_1953_);
lean_dec_ref_known(v_e_1938_, 3);
lean_dec_ref(v_params_1936_);
goto v___jp_1948_;
}
else
{
if (lean_obj_tag(v_x_x3f_1939_) == 0)
{
goto v___jp_1954_;
}
else
{
lean_object* v_val_2002_; uint8_t v___x_2003_; 
v_val_2002_ = lean_ctor_get(v_x_x3f_1939_, 0);
v___x_2003_ = lean_expr_eqv(v_val_2002_, v_struct_1953_);
if (v___x_2003_ == 0)
{
lean_dec_ref(v_struct_1953_);
lean_dec_ref_known(v_e_1938_, 3);
lean_dec_ref(v_params_1936_);
goto v___jp_1948_;
}
else
{
goto v___jp_1954_;
}
}
}
}
v___jp_1954_:
{
lean_object* v___x_1955_; 
v___x_1955_ = lean_infer_type(v_e_1938_, v_a_1940_, v_a_1941_, v_a_1942_, v_a_1943_);
if (lean_obj_tag(v___x_1955_) == 0)
{
lean_object* v_a_1956_; lean_object* v___x_1957_; 
v_a_1956_ = lean_ctor_get(v___x_1955_, 0);
lean_inc(v_a_1956_);
lean_dec_ref_known(v___x_1955_, 1);
v___x_1957_ = lean_whnf(v_a_1956_, v_a_1940_, v_a_1941_, v_a_1942_, v_a_1943_);
if (lean_obj_tag(v___x_1957_) == 0)
{
lean_object* v_a_1958_; lean_object* v_dummy_1959_; lean_object* v_nargs_1960_; lean_object* v___x_1961_; lean_object* v___x_1962_; lean_object* v___x_1963_; lean_object* v___x_1964_; lean_object* v___x_1965_; 
v_a_1958_ = lean_ctor_get(v___x_1957_, 0);
lean_inc(v_a_1958_);
lean_dec_ref_known(v___x_1957_, 1);
v_dummy_1959_ = lean_obj_once(&l___private_Lean_Meta_Structure_0__Lean_Meta_etaStruct_x3f_getProjectedExpr___closed__0, &l___private_Lean_Meta_Structure_0__Lean_Meta_etaStruct_x3f_getProjectedExpr___closed__0_once, _init_l___private_Lean_Meta_Structure_0__Lean_Meta_etaStruct_x3f_getProjectedExpr___closed__0);
v_nargs_1960_ = l_Lean_Expr_getAppNumArgs(v_a_1958_);
lean_inc(v_nargs_1960_);
v___x_1961_ = lean_mk_array(v_nargs_1960_, v_dummy_1959_);
v___x_1962_ = lean_unsigned_to_nat(1u);
v___x_1963_ = lean_nat_sub(v_nargs_1960_, v___x_1962_);
lean_dec(v_nargs_1960_);
v___x_1964_ = l___private_Lean_Expr_0__Lean_Expr_getAppArgsAux(v_a_1958_, v___x_1961_, v___x_1963_);
v___x_1965_ = l___private_Lean_Meta_Structure_0__Lean_Meta_etaStruct_x3f_sameParams(v_params_1936_, v___x_1964_, v_a_1940_, v_a_1941_, v_a_1942_, v_a_1943_);
if (lean_obj_tag(v___x_1965_) == 0)
{
lean_object* v_a_1966_; lean_object* v___x_1968_; uint8_t v_isShared_1969_; uint8_t v_isSharedCheck_1975_; 
v_a_1966_ = lean_ctor_get(v___x_1965_, 0);
v_isSharedCheck_1975_ = !lean_is_exclusive(v___x_1965_);
if (v_isSharedCheck_1975_ == 0)
{
v___x_1968_ = v___x_1965_;
v_isShared_1969_ = v_isSharedCheck_1975_;
goto v_resetjp_1967_;
}
else
{
lean_inc(v_a_1966_);
lean_dec(v___x_1965_);
v___x_1968_ = lean_box(0);
v_isShared_1969_ = v_isSharedCheck_1975_;
goto v_resetjp_1967_;
}
v_resetjp_1967_:
{
uint8_t v___x_1970_; 
v___x_1970_ = lean_unbox(v_a_1966_);
lean_dec(v_a_1966_);
if (v___x_1970_ == 0)
{
lean_del_object(v___x_1968_);
lean_dec_ref(v_struct_1953_);
goto v___jp_1948_;
}
else
{
lean_object* v___x_1971_; lean_object* v___x_1973_; 
v___x_1971_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1971_, 0, v_struct_1953_);
if (v_isShared_1969_ == 0)
{
lean_ctor_set(v___x_1968_, 0, v___x_1971_);
v___x_1973_ = v___x_1968_;
goto v_reusejp_1972_;
}
else
{
lean_object* v_reuseFailAlloc_1974_; 
v_reuseFailAlloc_1974_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1974_, 0, v___x_1971_);
v___x_1973_ = v_reuseFailAlloc_1974_;
goto v_reusejp_1972_;
}
v_reusejp_1972_:
{
return v___x_1973_;
}
}
}
}
else
{
lean_object* v_a_1976_; lean_object* v___x_1978_; uint8_t v_isShared_1979_; uint8_t v_isSharedCheck_1983_; 
lean_dec_ref(v_struct_1953_);
v_a_1976_ = lean_ctor_get(v___x_1965_, 0);
v_isSharedCheck_1983_ = !lean_is_exclusive(v___x_1965_);
if (v_isSharedCheck_1983_ == 0)
{
v___x_1978_ = v___x_1965_;
v_isShared_1979_ = v_isSharedCheck_1983_;
goto v_resetjp_1977_;
}
else
{
lean_inc(v_a_1976_);
lean_dec(v___x_1965_);
v___x_1978_ = lean_box(0);
v_isShared_1979_ = v_isSharedCheck_1983_;
goto v_resetjp_1977_;
}
v_resetjp_1977_:
{
lean_object* v___x_1981_; 
if (v_isShared_1979_ == 0)
{
v___x_1981_ = v___x_1978_;
goto v_reusejp_1980_;
}
else
{
lean_object* v_reuseFailAlloc_1982_; 
v_reuseFailAlloc_1982_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1982_, 0, v_a_1976_);
v___x_1981_ = v_reuseFailAlloc_1982_;
goto v_reusejp_1980_;
}
v_reusejp_1980_:
{
return v___x_1981_;
}
}
}
}
else
{
lean_object* v_a_1984_; lean_object* v___x_1986_; uint8_t v_isShared_1987_; uint8_t v_isSharedCheck_1991_; 
lean_dec_ref(v_struct_1953_);
lean_dec_ref(v_params_1936_);
v_a_1984_ = lean_ctor_get(v___x_1957_, 0);
v_isSharedCheck_1991_ = !lean_is_exclusive(v___x_1957_);
if (v_isSharedCheck_1991_ == 0)
{
v___x_1986_ = v___x_1957_;
v_isShared_1987_ = v_isSharedCheck_1991_;
goto v_resetjp_1985_;
}
else
{
lean_inc(v_a_1984_);
lean_dec(v___x_1957_);
v___x_1986_ = lean_box(0);
v_isShared_1987_ = v_isSharedCheck_1991_;
goto v_resetjp_1985_;
}
v_resetjp_1985_:
{
lean_object* v___x_1989_; 
if (v_isShared_1987_ == 0)
{
v___x_1989_ = v___x_1986_;
goto v_reusejp_1988_;
}
else
{
lean_object* v_reuseFailAlloc_1990_; 
v_reuseFailAlloc_1990_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1990_, 0, v_a_1984_);
v___x_1989_ = v_reuseFailAlloc_1990_;
goto v_reusejp_1988_;
}
v_reusejp_1988_:
{
return v___x_1989_;
}
}
}
}
else
{
lean_object* v_a_1992_; lean_object* v___x_1994_; uint8_t v_isShared_1995_; uint8_t v_isSharedCheck_1999_; 
lean_dec_ref(v_struct_1953_);
lean_dec_ref(v_params_1936_);
v_a_1992_ = lean_ctor_get(v___x_1955_, 0);
v_isSharedCheck_1999_ = !lean_is_exclusive(v___x_1955_);
if (v_isSharedCheck_1999_ == 0)
{
v___x_1994_ = v___x_1955_;
v_isShared_1995_ = v_isSharedCheck_1999_;
goto v_resetjp_1993_;
}
else
{
lean_inc(v_a_1992_);
lean_dec(v___x_1955_);
v___x_1994_ = lean_box(0);
v_isShared_1995_ = v_isSharedCheck_1999_;
goto v_resetjp_1993_;
}
v_resetjp_1993_:
{
lean_object* v___x_1997_; 
if (v_isShared_1995_ == 0)
{
v___x_1997_ = v___x_1994_;
goto v_reusejp_1996_;
}
else
{
lean_object* v_reuseFailAlloc_1998_; 
v_reuseFailAlloc_1998_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1998_, 0, v_a_1992_);
v___x_1997_ = v_reuseFailAlloc_1998_;
goto v_reusejp_1996_;
}
v_reusejp_1996_:
{
return v___x_1997_;
}
}
}
}
}
else
{
lean_object* v___x_2004_; 
v___x_2004_ = l_Lean_Expr_getAppFn(v_e_1938_);
if (lean_obj_tag(v___x_2004_) == 4)
{
lean_object* v_declName_2005_; lean_object* v___x_2006_; lean_object* v_a_2007_; 
v_declName_2005_ = lean_ctor_get(v___x_2004_, 0);
lean_inc(v_declName_2005_);
lean_dec_ref_known(v___x_2004_, 2);
v___x_2006_ = l_Lean_getProjectionFnInfo_x3f___at___00__private_Lean_Meta_Structure_0__Lean_Meta_etaStruct_x3f_getProjectedExpr_spec__0___redArg(v_declName_2005_, v_a_1943_);
v_a_2007_ = lean_ctor_get(v___x_2006_, 0);
lean_inc(v_a_2007_);
lean_dec_ref(v___x_2006_);
if (lean_obj_tag(v_a_2007_) == 1)
{
lean_object* v_val_2008_; lean_object* v___x_2010_; uint8_t v_isShared_2011_; uint8_t v_isSharedCheck_2052_; 
v_val_2008_ = lean_ctor_get(v_a_2007_, 0);
v_isSharedCheck_2052_ = !lean_is_exclusive(v_a_2007_);
if (v_isSharedCheck_2052_ == 0)
{
v___x_2010_ = v_a_2007_;
v_isShared_2011_ = v_isSharedCheck_2052_;
goto v_resetjp_2009_;
}
else
{
lean_inc(v_val_2008_);
lean_dec(v_a_2007_);
v___x_2010_ = lean_box(0);
v_isShared_2011_ = v_isSharedCheck_2052_;
goto v_resetjp_2009_;
}
v_resetjp_2009_:
{
lean_object* v_ctorName_2012_; lean_object* v_numParams_2013_; lean_object* v_i_2014_; uint8_t v___x_2015_; 
v_ctorName_2012_ = lean_ctor_get(v_val_2008_, 0);
lean_inc(v_ctorName_2012_);
v_numParams_2013_ = lean_ctor_get(v_val_2008_, 1);
lean_inc(v_numParams_2013_);
v_i_2014_ = lean_ctor_get(v_val_2008_, 2);
lean_inc(v_i_2014_);
lean_dec(v_val_2008_);
v___x_2015_ = lean_name_eq(v_ctorName_2012_, v_ctor_1934_);
lean_dec(v_ctorName_2012_);
if (v___x_2015_ == 0)
{
lean_dec(v_i_2014_);
lean_dec(v_numParams_2013_);
lean_del_object(v___x_2010_);
lean_dec_ref(v_e_1938_);
lean_dec_ref(v_params_1936_);
goto v___jp_1945_;
}
else
{
uint8_t v___x_2016_; 
v___x_2016_ = lean_nat_dec_eq(v_i_2014_, v_idx_1937_);
lean_dec(v_i_2014_);
if (v___x_2016_ == 0)
{
lean_dec(v_numParams_2013_);
lean_del_object(v___x_2010_);
lean_dec_ref(v_e_1938_);
lean_dec_ref(v_params_1936_);
goto v___jp_1945_;
}
else
{
lean_object* v___x_2017_; lean_object* v___x_2018_; lean_object* v___x_2019_; uint8_t v___x_2020_; 
v___x_2017_ = l_Lean_Expr_getAppNumArgs(v_e_1938_);
v___x_2018_ = lean_unsigned_to_nat(1u);
v___x_2019_ = lean_nat_add(v_numParams_2013_, v___x_2018_);
lean_dec(v_numParams_2013_);
v___x_2020_ = lean_nat_dec_eq(v___x_2017_, v___x_2019_);
lean_dec(v___x_2019_);
lean_dec(v___x_2017_);
if (v___x_2020_ == 0)
{
lean_del_object(v___x_2010_);
lean_dec_ref(v_e_1938_);
lean_dec_ref(v_params_1936_);
goto v___jp_1945_;
}
else
{
lean_object* v___x_2021_; 
v___x_2021_ = l_Lean_Expr_appArg_x21(v_e_1938_);
if (lean_obj_tag(v_x_x3f_1939_) == 0)
{
goto v___jp_2022_;
}
else
{
lean_object* v_val_2050_; uint8_t v___x_2051_; 
v_val_2050_ = lean_ctor_get(v_x_x3f_1939_, 0);
v___x_2051_ = lean_expr_eqv(v_val_2050_, v___x_2021_);
if (v___x_2051_ == 0)
{
lean_dec_ref(v___x_2021_);
lean_del_object(v___x_2010_);
lean_dec_ref(v_e_1938_);
lean_dec_ref(v_params_1936_);
goto v___jp_1945_;
}
else
{
goto v___jp_2022_;
}
}
v___jp_2022_:
{
lean_object* v___x_2023_; lean_object* v_dummy_2024_; lean_object* v_nargs_2025_; lean_object* v___x_2026_; lean_object* v___x_2027_; lean_object* v___x_2028_; lean_object* v___x_2029_; 
v___x_2023_ = l_Lean_Expr_appFn_x21(v_e_1938_);
lean_dec_ref(v_e_1938_);
v_dummy_2024_ = lean_obj_once(&l___private_Lean_Meta_Structure_0__Lean_Meta_etaStruct_x3f_getProjectedExpr___closed__0, &l___private_Lean_Meta_Structure_0__Lean_Meta_etaStruct_x3f_getProjectedExpr___closed__0_once, _init_l___private_Lean_Meta_Structure_0__Lean_Meta_etaStruct_x3f_getProjectedExpr___closed__0);
v_nargs_2025_ = l_Lean_Expr_getAppNumArgs(v___x_2023_);
lean_inc(v_nargs_2025_);
v___x_2026_ = lean_mk_array(v_nargs_2025_, v_dummy_2024_);
v___x_2027_ = lean_nat_sub(v_nargs_2025_, v___x_2018_);
lean_dec(v_nargs_2025_);
v___x_2028_ = l___private_Lean_Expr_0__Lean_Expr_getAppArgsAux(v___x_2023_, v___x_2026_, v___x_2027_);
v___x_2029_ = l___private_Lean_Meta_Structure_0__Lean_Meta_etaStruct_x3f_sameParams(v_params_1936_, v___x_2028_, v_a_1940_, v_a_1941_, v_a_1942_, v_a_1943_);
if (lean_obj_tag(v___x_2029_) == 0)
{
lean_object* v_a_2030_; lean_object* v___x_2032_; uint8_t v_isShared_2033_; uint8_t v_isSharedCheck_2041_; 
v_a_2030_ = lean_ctor_get(v___x_2029_, 0);
v_isSharedCheck_2041_ = !lean_is_exclusive(v___x_2029_);
if (v_isSharedCheck_2041_ == 0)
{
v___x_2032_ = v___x_2029_;
v_isShared_2033_ = v_isSharedCheck_2041_;
goto v_resetjp_2031_;
}
else
{
lean_inc(v_a_2030_);
lean_dec(v___x_2029_);
v___x_2032_ = lean_box(0);
v_isShared_2033_ = v_isSharedCheck_2041_;
goto v_resetjp_2031_;
}
v_resetjp_2031_:
{
uint8_t v___x_2034_; 
v___x_2034_ = lean_unbox(v_a_2030_);
lean_dec(v_a_2030_);
if (v___x_2034_ == 0)
{
lean_del_object(v___x_2032_);
lean_dec_ref(v___x_2021_);
lean_del_object(v___x_2010_);
goto v___jp_1945_;
}
else
{
lean_object* v___x_2036_; 
if (v_isShared_2011_ == 0)
{
lean_ctor_set(v___x_2010_, 0, v___x_2021_);
v___x_2036_ = v___x_2010_;
goto v_reusejp_2035_;
}
else
{
lean_object* v_reuseFailAlloc_2040_; 
v_reuseFailAlloc_2040_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2040_, 0, v___x_2021_);
v___x_2036_ = v_reuseFailAlloc_2040_;
goto v_reusejp_2035_;
}
v_reusejp_2035_:
{
lean_object* v___x_2038_; 
if (v_isShared_2033_ == 0)
{
lean_ctor_set(v___x_2032_, 0, v___x_2036_);
v___x_2038_ = v___x_2032_;
goto v_reusejp_2037_;
}
else
{
lean_object* v_reuseFailAlloc_2039_; 
v_reuseFailAlloc_2039_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2039_, 0, v___x_2036_);
v___x_2038_ = v_reuseFailAlloc_2039_;
goto v_reusejp_2037_;
}
v_reusejp_2037_:
{
return v___x_2038_;
}
}
}
}
}
else
{
lean_object* v_a_2042_; lean_object* v___x_2044_; uint8_t v_isShared_2045_; uint8_t v_isSharedCheck_2049_; 
lean_dec_ref(v___x_2021_);
lean_del_object(v___x_2010_);
v_a_2042_ = lean_ctor_get(v___x_2029_, 0);
v_isSharedCheck_2049_ = !lean_is_exclusive(v___x_2029_);
if (v_isSharedCheck_2049_ == 0)
{
v___x_2044_ = v___x_2029_;
v_isShared_2045_ = v_isSharedCheck_2049_;
goto v_resetjp_2043_;
}
else
{
lean_inc(v_a_2042_);
lean_dec(v___x_2029_);
v___x_2044_ = lean_box(0);
v_isShared_2045_ = v_isSharedCheck_2049_;
goto v_resetjp_2043_;
}
v_resetjp_2043_:
{
lean_object* v___x_2047_; 
if (v_isShared_2045_ == 0)
{
v___x_2047_ = v___x_2044_;
goto v_reusejp_2046_;
}
else
{
lean_object* v_reuseFailAlloc_2048_; 
v_reuseFailAlloc_2048_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2048_, 0, v_a_2042_);
v___x_2047_ = v_reuseFailAlloc_2048_;
goto v_reusejp_2046_;
}
v_reusejp_2046_:
{
return v___x_2047_;
}
}
}
}
}
}
}
}
}
else
{
lean_dec(v_a_2007_);
lean_dec_ref(v_e_1938_);
lean_dec_ref(v_params_1936_);
goto v___jp_1945_;
}
}
else
{
lean_dec_ref(v___x_2004_);
lean_dec_ref(v_e_1938_);
lean_dec_ref(v_params_1936_);
goto v___jp_1945_;
}
}
v___jp_1945_:
{
lean_object* v___x_1946_; lean_object* v___x_1947_; 
v___x_1946_ = lean_box(0);
v___x_1947_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1947_, 0, v___x_1946_);
return v___x_1947_;
}
v___jp_1948_:
{
lean_object* v___x_1949_; lean_object* v___x_1950_; 
v___x_1949_ = lean_box(0);
v___x_1950_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1950_, 0, v___x_1949_);
return v___x_1950_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Structure_0__Lean_Meta_etaStruct_x3f_getProjectedExpr___boxed(lean_object* v_ctor_2053_, lean_object* v_induct_2054_, lean_object* v_params_2055_, lean_object* v_idx_2056_, lean_object* v_e_2057_, lean_object* v_x_x3f_2058_, lean_object* v_a_2059_, lean_object* v_a_2060_, lean_object* v_a_2061_, lean_object* v_a_2062_, lean_object* v_a_2063_){
_start:
{
lean_object* v_res_2064_; 
v_res_2064_ = l___private_Lean_Meta_Structure_0__Lean_Meta_etaStruct_x3f_getProjectedExpr(v_ctor_2053_, v_induct_2054_, v_params_2055_, v_idx_2056_, v_e_2057_, v_x_x3f_2058_, v_a_2059_, v_a_2060_, v_a_2061_, v_a_2062_);
lean_dec(v_a_2062_);
lean_dec_ref(v_a_2061_);
lean_dec(v_a_2060_);
lean_dec_ref(v_a_2059_);
lean_dec(v_x_x3f_2058_);
lean_dec(v_idx_2056_);
lean_dec(v_induct_2054_);
lean_dec(v_ctor_2053_);
return v_res_2064_;
}
}
LEAN_EXPORT lean_object* l_Lean_isCtor_x3f___at___00Lean_Meta_etaStruct_x3f_spec__0(lean_object* v_constName_2065_, lean_object* v___y_2066_, lean_object* v___y_2067_, lean_object* v___y_2068_, lean_object* v___y_2069_){
_start:
{
lean_object* v___x_2071_; lean_object* v_env_2075_; uint8_t v___x_2076_; lean_object* v___x_2077_; 
v___x_2071_ = lean_st_ref_get(v___y_2069_);
v_env_2075_ = lean_ctor_get(v___x_2071_, 0);
lean_inc_ref(v_env_2075_);
lean_dec(v___x_2071_);
v___x_2076_ = 0;
v___x_2077_ = l_Lean_Environment_findAsync_x3f(v_env_2075_, v_constName_2065_, v___x_2076_);
if (lean_obj_tag(v___x_2077_) == 1)
{
lean_object* v_val_2078_; lean_object* v___x_2080_; uint8_t v_isShared_2081_; uint8_t v_isSharedCheck_2097_; 
v_val_2078_ = lean_ctor_get(v___x_2077_, 0);
v_isSharedCheck_2097_ = !lean_is_exclusive(v___x_2077_);
if (v_isSharedCheck_2097_ == 0)
{
v___x_2080_ = v___x_2077_;
v_isShared_2081_ = v_isSharedCheck_2097_;
goto v_resetjp_2079_;
}
else
{
lean_inc(v_val_2078_);
lean_dec(v___x_2077_);
v___x_2080_ = lean_box(0);
v_isShared_2081_ = v_isSharedCheck_2097_;
goto v_resetjp_2079_;
}
v_resetjp_2079_:
{
uint8_t v_kind_2082_; 
v_kind_2082_ = lean_ctor_get_uint8(v_val_2078_, sizeof(void*)*3);
if (v_kind_2082_ == 6)
{
lean_object* v___x_2083_; 
v___x_2083_ = l_Lean_AsyncConstantInfo_toConstantInfo(v_val_2078_);
if (lean_obj_tag(v___x_2083_) == 6)
{
lean_object* v_val_2084_; lean_object* v___x_2086_; uint8_t v_isShared_2087_; uint8_t v_isSharedCheck_2094_; 
v_val_2084_ = lean_ctor_get(v___x_2083_, 0);
v_isSharedCheck_2094_ = !lean_is_exclusive(v___x_2083_);
if (v_isSharedCheck_2094_ == 0)
{
v___x_2086_ = v___x_2083_;
v_isShared_2087_ = v_isSharedCheck_2094_;
goto v_resetjp_2085_;
}
else
{
lean_inc(v_val_2084_);
lean_dec(v___x_2083_);
v___x_2086_ = lean_box(0);
v_isShared_2087_ = v_isSharedCheck_2094_;
goto v_resetjp_2085_;
}
v_resetjp_2085_:
{
lean_object* v___x_2089_; 
if (v_isShared_2081_ == 0)
{
lean_ctor_set(v___x_2080_, 0, v_val_2084_);
v___x_2089_ = v___x_2080_;
goto v_reusejp_2088_;
}
else
{
lean_object* v_reuseFailAlloc_2093_; 
v_reuseFailAlloc_2093_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2093_, 0, v_val_2084_);
v___x_2089_ = v_reuseFailAlloc_2093_;
goto v_reusejp_2088_;
}
v_reusejp_2088_:
{
lean_object* v___x_2091_; 
if (v_isShared_2087_ == 0)
{
lean_ctor_set_tag(v___x_2086_, 0);
lean_ctor_set(v___x_2086_, 0, v___x_2089_);
v___x_2091_ = v___x_2086_;
goto v_reusejp_2090_;
}
else
{
lean_object* v_reuseFailAlloc_2092_; 
v_reuseFailAlloc_2092_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2092_, 0, v___x_2089_);
v___x_2091_ = v_reuseFailAlloc_2092_;
goto v_reusejp_2090_;
}
v_reusejp_2090_:
{
return v___x_2091_;
}
}
}
}
else
{
lean_object* v___x_2095_; lean_object* v___x_2096_; 
lean_dec_ref(v___x_2083_);
lean_del_object(v___x_2080_);
v___x_2095_ = lean_obj_once(&l_Lean_getConstInfoCtor___at___00Lean_Meta_mkProjections_spec__1___closed__5, &l_Lean_getConstInfoCtor___at___00Lean_Meta_mkProjections_spec__1___closed__5_once, _init_l_Lean_getConstInfoCtor___at___00Lean_Meta_mkProjections_spec__1___closed__5);
v___x_2096_ = l_panic___at___00Lean_getConstInfoCtor___at___00Lean_Meta_mkProjections_spec__1_spec__1(v___x_2095_, v___y_2066_, v___y_2067_, v___y_2068_, v___y_2069_);
return v___x_2096_;
}
}
else
{
lean_del_object(v___x_2080_);
lean_dec(v_val_2078_);
goto v___jp_2072_;
}
}
}
else
{
lean_dec(v___x_2077_);
goto v___jp_2072_;
}
v___jp_2072_:
{
lean_object* v___x_2073_; lean_object* v___x_2074_; 
v___x_2073_ = lean_box(0);
v___x_2074_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2074_, 0, v___x_2073_);
return v___x_2074_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_isCtor_x3f___at___00Lean_Meta_etaStruct_x3f_spec__0___boxed(lean_object* v_constName_2098_, lean_object* v___y_2099_, lean_object* v___y_2100_, lean_object* v___y_2101_, lean_object* v___y_2102_, lean_object* v___y_2103_){
_start:
{
lean_object* v_res_2104_; 
v_res_2104_ = l_Lean_isCtor_x3f___at___00Lean_Meta_etaStruct_x3f_spec__0(v_constName_2098_, v___y_2099_, v___y_2100_, v___y_2101_, v___y_2102_);
lean_dec(v___y_2102_);
lean_dec_ref(v___y_2101_);
lean_dec(v___y_2100_);
lean_dec_ref(v___y_2099_);
return v_res_2104_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_etaStruct_x3f_spec__1___redArg(lean_object* v_upperBound_2113_, lean_object* v___x_2114_, lean_object* v___x_2115_, lean_object* v_declName_2116_, lean_object* v___x_2117_, lean_object* v___x_2118_, lean_object* v_a_2119_, lean_object* v_val_2120_, lean_object* v_a_2121_, lean_object* v_b_2122_, lean_object* v___y_2123_, lean_object* v___y_2124_, lean_object* v___y_2125_, lean_object* v___y_2126_){
_start:
{
uint8_t v___x_2128_; 
v___x_2128_ = lean_nat_dec_lt(v_a_2121_, v_upperBound_2113_);
if (v___x_2128_ == 0)
{
lean_object* v___x_2129_; 
lean_dec(v_a_2121_);
lean_dec_ref(v___x_2118_);
v___x_2129_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2129_, 0, v_b_2122_);
return v___x_2129_;
}
else
{
lean_object* v___x_2130_; lean_object* v___x_2131_; lean_object* v___x_2132_; lean_object* v___x_2133_; lean_object* v___x_2134_; 
lean_dec_ref(v_b_2122_);
v___x_2130_ = l_Lean_instInhabitedExpr;
v___x_2131_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_etaStruct_x3f_spec__1___redArg___closed__0));
v___x_2132_ = lean_nat_add(v___x_2114_, v_a_2121_);
v___x_2133_ = lean_array_get_borrowed(v___x_2130_, v___x_2115_, v___x_2132_);
lean_dec(v___x_2132_);
lean_inc(v___x_2133_);
lean_inc_ref(v___x_2118_);
v___x_2134_ = l___private_Lean_Meta_Structure_0__Lean_Meta_etaStruct_x3f_getProjectedExpr(v_declName_2116_, v___x_2117_, v___x_2118_, v_a_2121_, v___x_2133_, v_a_2119_, v___y_2123_, v___y_2124_, v___y_2125_, v___y_2126_);
if (lean_obj_tag(v___x_2134_) == 0)
{
lean_object* v_a_2135_; lean_object* v___x_2137_; uint8_t v_isShared_2138_; uint8_t v_isSharedCheck_2152_; 
v_a_2135_ = lean_ctor_get(v___x_2134_, 0);
v_isSharedCheck_2152_ = !lean_is_exclusive(v___x_2134_);
if (v_isSharedCheck_2152_ == 0)
{
v___x_2137_ = v___x_2134_;
v_isShared_2138_ = v_isSharedCheck_2152_;
goto v_resetjp_2136_;
}
else
{
lean_inc(v_a_2135_);
lean_dec(v___x_2134_);
v___x_2137_ = lean_box(0);
v_isShared_2138_ = v_isSharedCheck_2152_;
goto v_resetjp_2136_;
}
v_resetjp_2136_:
{
if (lean_obj_tag(v_a_2135_) == 1)
{
lean_object* v_val_2139_; uint8_t v___x_2140_; 
v_val_2139_ = lean_ctor_get(v_a_2135_, 0);
lean_inc(v_val_2139_);
lean_dec_ref_known(v_a_2135_, 1);
v___x_2140_ = lean_expr_eqv(v_val_2139_, v_val_2120_);
lean_dec(v_val_2139_);
if (v___x_2140_ == 0)
{
lean_object* v___x_2141_; lean_object* v___x_2143_; 
lean_dec(v_a_2121_);
lean_dec_ref(v___x_2118_);
v___x_2141_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_etaStruct_x3f_spec__1___redArg___closed__2));
if (v_isShared_2138_ == 0)
{
lean_ctor_set(v___x_2137_, 0, v___x_2141_);
v___x_2143_ = v___x_2137_;
goto v_reusejp_2142_;
}
else
{
lean_object* v_reuseFailAlloc_2144_; 
v_reuseFailAlloc_2144_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2144_, 0, v___x_2141_);
v___x_2143_ = v_reuseFailAlloc_2144_;
goto v_reusejp_2142_;
}
v_reusejp_2142_:
{
return v___x_2143_;
}
}
else
{
lean_object* v___x_2145_; lean_object* v___x_2146_; 
lean_del_object(v___x_2137_);
v___x_2145_ = lean_unsigned_to_nat(1u);
v___x_2146_ = lean_nat_add(v_a_2121_, v___x_2145_);
lean_dec(v_a_2121_);
v_a_2121_ = v___x_2146_;
v_b_2122_ = v___x_2131_;
goto _start;
}
}
else
{
lean_object* v___x_2148_; lean_object* v___x_2150_; 
lean_dec(v_a_2135_);
lean_dec(v_a_2121_);
lean_dec_ref(v___x_2118_);
v___x_2148_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_etaStruct_x3f_spec__1___redArg___closed__2));
if (v_isShared_2138_ == 0)
{
lean_ctor_set(v___x_2137_, 0, v___x_2148_);
v___x_2150_ = v___x_2137_;
goto v_reusejp_2149_;
}
else
{
lean_object* v_reuseFailAlloc_2151_; 
v_reuseFailAlloc_2151_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2151_, 0, v___x_2148_);
v___x_2150_ = v_reuseFailAlloc_2151_;
goto v_reusejp_2149_;
}
v_reusejp_2149_:
{
return v___x_2150_;
}
}
}
}
else
{
lean_object* v_a_2153_; lean_object* v___x_2155_; uint8_t v_isShared_2156_; uint8_t v_isSharedCheck_2160_; 
lean_dec(v_a_2121_);
lean_dec_ref(v___x_2118_);
v_a_2153_ = lean_ctor_get(v___x_2134_, 0);
v_isSharedCheck_2160_ = !lean_is_exclusive(v___x_2134_);
if (v_isSharedCheck_2160_ == 0)
{
v___x_2155_ = v___x_2134_;
v_isShared_2156_ = v_isSharedCheck_2160_;
goto v_resetjp_2154_;
}
else
{
lean_inc(v_a_2153_);
lean_dec(v___x_2134_);
v___x_2155_ = lean_box(0);
v_isShared_2156_ = v_isSharedCheck_2160_;
goto v_resetjp_2154_;
}
v_resetjp_2154_:
{
lean_object* v___x_2158_; 
if (v_isShared_2156_ == 0)
{
v___x_2158_ = v___x_2155_;
goto v_reusejp_2157_;
}
else
{
lean_object* v_reuseFailAlloc_2159_; 
v_reuseFailAlloc_2159_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2159_, 0, v_a_2153_);
v___x_2158_ = v_reuseFailAlloc_2159_;
goto v_reusejp_2157_;
}
v_reusejp_2157_:
{
return v___x_2158_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_etaStruct_x3f_spec__1___redArg___boxed(lean_object* v_upperBound_2161_, lean_object* v___x_2162_, lean_object* v___x_2163_, lean_object* v_declName_2164_, lean_object* v___x_2165_, lean_object* v___x_2166_, lean_object* v_a_2167_, lean_object* v_val_2168_, lean_object* v_a_2169_, lean_object* v_b_2170_, lean_object* v___y_2171_, lean_object* v___y_2172_, lean_object* v___y_2173_, lean_object* v___y_2174_, lean_object* v___y_2175_){
_start:
{
lean_object* v_res_2176_; 
v_res_2176_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_etaStruct_x3f_spec__1___redArg(v_upperBound_2161_, v___x_2162_, v___x_2163_, v_declName_2164_, v___x_2165_, v___x_2166_, v_a_2167_, v_val_2168_, v_a_2169_, v_b_2170_, v___y_2171_, v___y_2172_, v___y_2173_, v___y_2174_);
lean_dec(v___y_2174_);
lean_dec_ref(v___y_2173_);
lean_dec(v___y_2172_);
lean_dec_ref(v___y_2171_);
lean_dec_ref(v_val_2168_);
lean_dec(v_a_2167_);
lean_dec(v___x_2165_);
lean_dec(v_declName_2164_);
lean_dec_ref(v___x_2163_);
lean_dec(v___x_2162_);
lean_dec(v_upperBound_2161_);
return v_res_2176_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_etaStruct_x3f(lean_object* v_e_2177_, lean_object* v_p_2178_, lean_object* v_a_2179_, lean_object* v_a_2180_, lean_object* v_a_2181_, lean_object* v_a_2182_){
_start:
{
lean_object* v___x_2184_; 
v___x_2184_ = l_Lean_Expr_getAppFn(v_e_2177_);
if (lean_obj_tag(v___x_2184_) == 4)
{
lean_object* v_declName_2185_; lean_object* v___x_2186_; lean_object* v___x_2187_; 
v_declName_2185_ = lean_ctor_get(v___x_2184_, 0);
lean_inc_n(v_declName_2185_, 2);
lean_dec_ref_known(v___x_2184_, 2);
v___x_2186_ = l_Lean_instInhabitedExpr;
v___x_2187_ = l_Lean_isCtor_x3f___at___00Lean_Meta_etaStruct_x3f_spec__0(v_declName_2185_, v_a_2179_, v_a_2180_, v_a_2181_, v_a_2182_);
if (lean_obj_tag(v___x_2187_) == 0)
{
lean_object* v_a_2188_; lean_object* v___x_2190_; uint8_t v_isShared_2191_; uint8_t v_isSharedCheck_2259_; 
v_a_2188_ = lean_ctor_get(v___x_2187_, 0);
v_isSharedCheck_2259_ = !lean_is_exclusive(v___x_2187_);
if (v_isSharedCheck_2259_ == 0)
{
v___x_2190_ = v___x_2187_;
v_isShared_2191_ = v_isSharedCheck_2259_;
goto v_resetjp_2189_;
}
else
{
lean_inc(v_a_2188_);
lean_dec(v___x_2187_);
v___x_2190_ = lean_box(0);
v_isShared_2191_ = v_isSharedCheck_2259_;
goto v_resetjp_2189_;
}
v_resetjp_2189_:
{
if (lean_obj_tag(v_a_2188_) == 1)
{
lean_object* v_val_2197_; lean_object* v___x_2199_; uint8_t v_isShared_2200_; uint8_t v_isSharedCheck_2256_; 
v_val_2197_ = lean_ctor_get(v_a_2188_, 0);
v_isSharedCheck_2256_ = !lean_is_exclusive(v_a_2188_);
if (v_isSharedCheck_2256_ == 0)
{
v___x_2199_ = v_a_2188_;
v_isShared_2200_ = v_isSharedCheck_2256_;
goto v_resetjp_2198_;
}
else
{
lean_inc(v_val_2197_);
lean_dec(v_a_2188_);
v___x_2199_ = lean_box(0);
v_isShared_2200_ = v_isSharedCheck_2256_;
goto v_resetjp_2198_;
}
v_resetjp_2198_:
{
lean_object* v_induct_2201_; lean_object* v_numParams_2202_; lean_object* v_numFields_2203_; lean_object* v___x_2204_; uint8_t v___x_2205_; 
v_induct_2201_ = lean_ctor_get(v_val_2197_, 1);
lean_inc_n(v_induct_2201_, 2);
v_numParams_2202_ = lean_ctor_get(v_val_2197_, 3);
lean_inc(v_numParams_2202_);
v_numFields_2203_ = lean_ctor_get(v_val_2197_, 4);
lean_inc(v_numFields_2203_);
lean_dec(v_val_2197_);
v___x_2204_ = lean_apply_1(v_p_2178_, v_induct_2201_);
v___x_2205_ = lean_unbox(v___x_2204_);
if (v___x_2205_ == 0)
{
lean_object* v___x_2206_; lean_object* v___x_2208_; 
lean_dec(v_numFields_2203_);
lean_dec(v_numParams_2202_);
lean_dec(v_induct_2201_);
lean_del_object(v___x_2190_);
lean_dec(v_declName_2185_);
lean_dec_ref(v_e_2177_);
v___x_2206_ = lean_box(0);
if (v_isShared_2200_ == 0)
{
lean_ctor_set_tag(v___x_2199_, 0);
lean_ctor_set(v___x_2199_, 0, v___x_2206_);
v___x_2208_ = v___x_2199_;
goto v_reusejp_2207_;
}
else
{
lean_object* v_reuseFailAlloc_2209_; 
v_reuseFailAlloc_2209_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2209_, 0, v___x_2206_);
v___x_2208_ = v_reuseFailAlloc_2209_;
goto v_reusejp_2207_;
}
v_reusejp_2207_:
{
return v___x_2208_;
}
}
else
{
lean_object* v___x_2210_; uint8_t v___x_2211_; 
lean_del_object(v___x_2199_);
v___x_2210_ = lean_unsigned_to_nat(0u);
v___x_2211_ = lean_nat_dec_lt(v___x_2210_, v_numFields_2203_);
if (v___x_2211_ == 0)
{
lean_dec(v_numFields_2203_);
lean_dec(v_numParams_2202_);
lean_dec(v_induct_2201_);
lean_dec(v_declName_2185_);
lean_dec_ref(v_e_2177_);
goto v___jp_2192_;
}
else
{
lean_object* v___x_2212_; lean_object* v___x_2213_; uint8_t v___x_2214_; 
v___x_2212_ = l_Lean_Expr_getAppNumArgs(v_e_2177_);
v___x_2213_ = lean_nat_add(v_numParams_2202_, v_numFields_2203_);
v___x_2214_ = lean_nat_dec_eq(v___x_2212_, v___x_2213_);
lean_dec(v___x_2213_);
if (v___x_2214_ == 0)
{
lean_dec(v___x_2212_);
lean_dec(v_numFields_2203_);
lean_dec(v_numParams_2202_);
lean_dec(v_induct_2201_);
lean_dec(v_declName_2185_);
lean_dec_ref(v_e_2177_);
goto v___jp_2192_;
}
else
{
lean_object* v_dummy_2215_; lean_object* v___x_2216_; lean_object* v___x_2217_; lean_object* v___x_2218_; lean_object* v___x_2219_; lean_object* v___x_2220_; lean_object* v___x_2221_; lean_object* v___x_2222_; lean_object* v___x_2223_; 
lean_del_object(v___x_2190_);
v_dummy_2215_ = lean_obj_once(&l___private_Lean_Meta_Structure_0__Lean_Meta_etaStruct_x3f_getProjectedExpr___closed__0, &l___private_Lean_Meta_Structure_0__Lean_Meta_etaStruct_x3f_getProjectedExpr___closed__0_once, _init_l___private_Lean_Meta_Structure_0__Lean_Meta_etaStruct_x3f_getProjectedExpr___closed__0);
lean_inc(v___x_2212_);
v___x_2216_ = lean_mk_array(v___x_2212_, v_dummy_2215_);
v___x_2217_ = lean_unsigned_to_nat(1u);
v___x_2218_ = lean_nat_sub(v___x_2212_, v___x_2217_);
lean_dec(v___x_2212_);
v___x_2219_ = l___private_Lean_Expr_0__Lean_Expr_getAppArgsAux(v_e_2177_, v___x_2216_, v___x_2218_);
lean_inc(v_numParams_2202_);
v___x_2220_ = l_Array_extract___redArg(v___x_2219_, v___x_2210_, v_numParams_2202_);
v___x_2221_ = lean_array_get_borrowed(v___x_2186_, v___x_2219_, v_numParams_2202_);
v___x_2222_ = lean_box(0);
lean_inc(v___x_2221_);
lean_inc_ref(v___x_2220_);
v___x_2223_ = l___private_Lean_Meta_Structure_0__Lean_Meta_etaStruct_x3f_getProjectedExpr(v_declName_2185_, v_induct_2201_, v___x_2220_, v___x_2210_, v___x_2221_, v___x_2222_, v_a_2179_, v_a_2180_, v_a_2181_, v_a_2182_);
if (lean_obj_tag(v___x_2223_) == 0)
{
lean_object* v_a_2224_; lean_object* v___x_2226_; uint8_t v_isShared_2227_; uint8_t v_isSharedCheck_2255_; 
v_a_2224_ = lean_ctor_get(v___x_2223_, 0);
v_isSharedCheck_2255_ = !lean_is_exclusive(v___x_2223_);
if (v_isSharedCheck_2255_ == 0)
{
v___x_2226_ = v___x_2223_;
v_isShared_2227_ = v_isSharedCheck_2255_;
goto v_resetjp_2225_;
}
else
{
lean_inc(v_a_2224_);
lean_dec(v___x_2223_);
v___x_2226_ = lean_box(0);
v_isShared_2227_ = v_isSharedCheck_2255_;
goto v_resetjp_2225_;
}
v_resetjp_2225_:
{
if (lean_obj_tag(v_a_2224_) == 1)
{
lean_object* v_val_2228_; lean_object* v___x_2229_; lean_object* v___x_2230_; 
lean_del_object(v___x_2226_);
v_val_2228_ = lean_ctor_get(v_a_2224_, 0);
v___x_2229_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_etaStruct_x3f_spec__1___redArg___closed__0));
v___x_2230_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_etaStruct_x3f_spec__1___redArg(v_numFields_2203_, v_numParams_2202_, v___x_2219_, v_declName_2185_, v_induct_2201_, v___x_2220_, v_a_2224_, v_val_2228_, v___x_2217_, v___x_2229_, v_a_2179_, v_a_2180_, v_a_2181_, v_a_2182_);
lean_dec(v_induct_2201_);
lean_dec(v_declName_2185_);
lean_dec_ref(v___x_2219_);
lean_dec(v_numParams_2202_);
lean_dec(v_numFields_2203_);
if (lean_obj_tag(v___x_2230_) == 0)
{
lean_object* v_a_2231_; lean_object* v___x_2233_; uint8_t v_isShared_2234_; uint8_t v_isSharedCheck_2243_; 
v_a_2231_ = lean_ctor_get(v___x_2230_, 0);
v_isSharedCheck_2243_ = !lean_is_exclusive(v___x_2230_);
if (v_isSharedCheck_2243_ == 0)
{
v___x_2233_ = v___x_2230_;
v_isShared_2234_ = v_isSharedCheck_2243_;
goto v_resetjp_2232_;
}
else
{
lean_inc(v_a_2231_);
lean_dec(v___x_2230_);
v___x_2233_ = lean_box(0);
v_isShared_2234_ = v_isSharedCheck_2243_;
goto v_resetjp_2232_;
}
v_resetjp_2232_:
{
lean_object* v_fst_2235_; 
v_fst_2235_ = lean_ctor_get(v_a_2231_, 0);
lean_inc(v_fst_2235_);
lean_dec(v_a_2231_);
if (lean_obj_tag(v_fst_2235_) == 0)
{
lean_object* v___x_2237_; 
if (v_isShared_2234_ == 0)
{
lean_ctor_set(v___x_2233_, 0, v_a_2224_);
v___x_2237_ = v___x_2233_;
goto v_reusejp_2236_;
}
else
{
lean_object* v_reuseFailAlloc_2238_; 
v_reuseFailAlloc_2238_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2238_, 0, v_a_2224_);
v___x_2237_ = v_reuseFailAlloc_2238_;
goto v_reusejp_2236_;
}
v_reusejp_2236_:
{
return v___x_2237_;
}
}
else
{
lean_object* v_val_2239_; lean_object* v___x_2241_; 
lean_dec_ref_known(v_a_2224_, 1);
v_val_2239_ = lean_ctor_get(v_fst_2235_, 0);
lean_inc(v_val_2239_);
lean_dec_ref_known(v_fst_2235_, 1);
if (v_isShared_2234_ == 0)
{
lean_ctor_set(v___x_2233_, 0, v_val_2239_);
v___x_2241_ = v___x_2233_;
goto v_reusejp_2240_;
}
else
{
lean_object* v_reuseFailAlloc_2242_; 
v_reuseFailAlloc_2242_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2242_, 0, v_val_2239_);
v___x_2241_ = v_reuseFailAlloc_2242_;
goto v_reusejp_2240_;
}
v_reusejp_2240_:
{
return v___x_2241_;
}
}
}
}
else
{
lean_object* v_a_2244_; lean_object* v___x_2246_; uint8_t v_isShared_2247_; uint8_t v_isSharedCheck_2251_; 
lean_dec_ref_known(v_a_2224_, 1);
v_a_2244_ = lean_ctor_get(v___x_2230_, 0);
v_isSharedCheck_2251_ = !lean_is_exclusive(v___x_2230_);
if (v_isSharedCheck_2251_ == 0)
{
v___x_2246_ = v___x_2230_;
v_isShared_2247_ = v_isSharedCheck_2251_;
goto v_resetjp_2245_;
}
else
{
lean_inc(v_a_2244_);
lean_dec(v___x_2230_);
v___x_2246_ = lean_box(0);
v_isShared_2247_ = v_isSharedCheck_2251_;
goto v_resetjp_2245_;
}
v_resetjp_2245_:
{
lean_object* v___x_2249_; 
if (v_isShared_2247_ == 0)
{
v___x_2249_ = v___x_2246_;
goto v_reusejp_2248_;
}
else
{
lean_object* v_reuseFailAlloc_2250_; 
v_reuseFailAlloc_2250_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2250_, 0, v_a_2244_);
v___x_2249_ = v_reuseFailAlloc_2250_;
goto v_reusejp_2248_;
}
v_reusejp_2248_:
{
return v___x_2249_;
}
}
}
}
else
{
lean_object* v___x_2253_; 
lean_dec(v_a_2224_);
lean_dec_ref(v___x_2220_);
lean_dec_ref(v___x_2219_);
lean_dec(v_numFields_2203_);
lean_dec(v_numParams_2202_);
lean_dec(v_induct_2201_);
lean_dec(v_declName_2185_);
if (v_isShared_2227_ == 0)
{
lean_ctor_set(v___x_2226_, 0, v___x_2222_);
v___x_2253_ = v___x_2226_;
goto v_reusejp_2252_;
}
else
{
lean_object* v_reuseFailAlloc_2254_; 
v_reuseFailAlloc_2254_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2254_, 0, v___x_2222_);
v___x_2253_ = v_reuseFailAlloc_2254_;
goto v_reusejp_2252_;
}
v_reusejp_2252_:
{
return v___x_2253_;
}
}
}
}
else
{
lean_dec_ref(v___x_2220_);
lean_dec_ref(v___x_2219_);
lean_dec(v_numFields_2203_);
lean_dec(v_numParams_2202_);
lean_dec(v_induct_2201_);
lean_dec(v_declName_2185_);
return v___x_2223_;
}
}
}
}
}
}
else
{
lean_object* v___x_2257_; lean_object* v___x_2258_; 
lean_del_object(v___x_2190_);
lean_dec(v_a_2188_);
lean_dec(v_declName_2185_);
lean_dec_ref(v_p_2178_);
lean_dec_ref(v_e_2177_);
v___x_2257_ = lean_box(0);
v___x_2258_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2258_, 0, v___x_2257_);
return v___x_2258_;
}
v___jp_2192_:
{
lean_object* v___x_2193_; lean_object* v___x_2195_; 
v___x_2193_ = lean_box(0);
if (v_isShared_2191_ == 0)
{
lean_ctor_set(v___x_2190_, 0, v___x_2193_);
v___x_2195_ = v___x_2190_;
goto v_reusejp_2194_;
}
else
{
lean_object* v_reuseFailAlloc_2196_; 
v_reuseFailAlloc_2196_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2196_, 0, v___x_2193_);
v___x_2195_ = v_reuseFailAlloc_2196_;
goto v_reusejp_2194_;
}
v_reusejp_2194_:
{
return v___x_2195_;
}
}
}
}
else
{
lean_object* v_a_2260_; lean_object* v___x_2262_; uint8_t v_isShared_2263_; uint8_t v_isSharedCheck_2267_; 
lean_dec(v_declName_2185_);
lean_dec_ref(v_p_2178_);
lean_dec_ref(v_e_2177_);
v_a_2260_ = lean_ctor_get(v___x_2187_, 0);
v_isSharedCheck_2267_ = !lean_is_exclusive(v___x_2187_);
if (v_isSharedCheck_2267_ == 0)
{
v___x_2262_ = v___x_2187_;
v_isShared_2263_ = v_isSharedCheck_2267_;
goto v_resetjp_2261_;
}
else
{
lean_inc(v_a_2260_);
lean_dec(v___x_2187_);
v___x_2262_ = lean_box(0);
v_isShared_2263_ = v_isSharedCheck_2267_;
goto v_resetjp_2261_;
}
v_resetjp_2261_:
{
lean_object* v___x_2265_; 
if (v_isShared_2263_ == 0)
{
v___x_2265_ = v___x_2262_;
goto v_reusejp_2264_;
}
else
{
lean_object* v_reuseFailAlloc_2266_; 
v_reuseFailAlloc_2266_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2266_, 0, v_a_2260_);
v___x_2265_ = v_reuseFailAlloc_2266_;
goto v_reusejp_2264_;
}
v_reusejp_2264_:
{
return v___x_2265_;
}
}
}
}
else
{
lean_object* v___x_2268_; lean_object* v___x_2269_; 
lean_dec_ref(v___x_2184_);
lean_dec_ref(v_p_2178_);
lean_dec_ref(v_e_2177_);
v___x_2268_ = lean_box(0);
v___x_2269_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2269_, 0, v___x_2268_);
return v___x_2269_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_etaStruct_x3f___boxed(lean_object* v_e_2270_, lean_object* v_p_2271_, lean_object* v_a_2272_, lean_object* v_a_2273_, lean_object* v_a_2274_, lean_object* v_a_2275_, lean_object* v_a_2276_){
_start:
{
lean_object* v_res_2277_; 
v_res_2277_ = l_Lean_Meta_etaStruct_x3f(v_e_2270_, v_p_2271_, v_a_2272_, v_a_2273_, v_a_2274_, v_a_2275_);
lean_dec(v_a_2275_);
lean_dec_ref(v_a_2274_);
lean_dec(v_a_2273_);
lean_dec_ref(v_a_2272_);
return v_res_2277_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_etaStruct_x3f_spec__1(lean_object* v_upperBound_2278_, lean_object* v___x_2279_, lean_object* v___x_2280_, lean_object* v_declName_2281_, lean_object* v___x_2282_, lean_object* v___x_2283_, lean_object* v_a_2284_, lean_object* v_val_2285_, lean_object* v_inst_2286_, lean_object* v_R_2287_, lean_object* v_a_2288_, lean_object* v_b_2289_, lean_object* v_c_2290_, lean_object* v___y_2291_, lean_object* v___y_2292_, lean_object* v___y_2293_, lean_object* v___y_2294_){
_start:
{
lean_object* v___x_2296_; 
v___x_2296_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_etaStruct_x3f_spec__1___redArg(v_upperBound_2278_, v___x_2279_, v___x_2280_, v_declName_2281_, v___x_2282_, v___x_2283_, v_a_2284_, v_val_2285_, v_a_2288_, v_b_2289_, v___y_2291_, v___y_2292_, v___y_2293_, v___y_2294_);
return v___x_2296_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_etaStruct_x3f_spec__1___boxed(lean_object** _args){
lean_object* v_upperBound_2297_ = _args[0];
lean_object* v___x_2298_ = _args[1];
lean_object* v___x_2299_ = _args[2];
lean_object* v_declName_2300_ = _args[3];
lean_object* v___x_2301_ = _args[4];
lean_object* v___x_2302_ = _args[5];
lean_object* v_a_2303_ = _args[6];
lean_object* v_val_2304_ = _args[7];
lean_object* v_inst_2305_ = _args[8];
lean_object* v_R_2306_ = _args[9];
lean_object* v_a_2307_ = _args[10];
lean_object* v_b_2308_ = _args[11];
lean_object* v_c_2309_ = _args[12];
lean_object* v___y_2310_ = _args[13];
lean_object* v___y_2311_ = _args[14];
lean_object* v___y_2312_ = _args[15];
lean_object* v___y_2313_ = _args[16];
lean_object* v___y_2314_ = _args[17];
_start:
{
lean_object* v_res_2315_; 
v_res_2315_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_etaStruct_x3f_spec__1(v_upperBound_2297_, v___x_2298_, v___x_2299_, v_declName_2300_, v___x_2301_, v___x_2302_, v_a_2303_, v_val_2304_, v_inst_2305_, v_R_2306_, v_a_2307_, v_b_2308_, v_c_2309_, v___y_2310_, v___y_2311_, v___y_2312_, v___y_2313_);
lean_dec(v___y_2313_);
lean_dec_ref(v___y_2312_);
lean_dec(v___y_2311_);
lean_dec_ref(v___y_2310_);
lean_dec_ref(v_val_2304_);
lean_dec(v_a_2303_);
lean_dec(v___x_2301_);
lean_dec(v_declName_2300_);
lean_dec_ref(v___x_2299_);
lean_dec(v___x_2298_);
lean_dec(v_upperBound_2297_);
return v_res_2315_;
}
}
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00Lean_Meta_etaStructReduce_spec__0___redArg(lean_object* v_e_2316_, lean_object* v___y_2317_){
_start:
{
uint8_t v___x_2319_; 
v___x_2319_ = l_Lean_Expr_hasMVar(v_e_2316_);
if (v___x_2319_ == 0)
{
lean_object* v___x_2320_; 
v___x_2320_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2320_, 0, v_e_2316_);
return v___x_2320_;
}
else
{
lean_object* v___x_2321_; lean_object* v_mctx_2322_; lean_object* v___x_2323_; lean_object* v_fst_2324_; lean_object* v_snd_2325_; lean_object* v___x_2326_; lean_object* v_cache_2327_; lean_object* v_zetaDeltaFVarIds_2328_; lean_object* v_postponed_2329_; lean_object* v_diag_2330_; lean_object* v___x_2332_; uint8_t v_isShared_2333_; uint8_t v_isSharedCheck_2339_; 
v___x_2321_ = lean_st_ref_get(v___y_2317_);
v_mctx_2322_ = lean_ctor_get(v___x_2321_, 0);
lean_inc_ref(v_mctx_2322_);
lean_dec(v___x_2321_);
v___x_2323_ = l_Lean_instantiateMVarsCore(v_mctx_2322_, v_e_2316_);
v_fst_2324_ = lean_ctor_get(v___x_2323_, 0);
lean_inc(v_fst_2324_);
v_snd_2325_ = lean_ctor_get(v___x_2323_, 1);
lean_inc(v_snd_2325_);
lean_dec_ref(v___x_2323_);
v___x_2326_ = lean_st_ref_take(v___y_2317_);
v_cache_2327_ = lean_ctor_get(v___x_2326_, 1);
v_zetaDeltaFVarIds_2328_ = lean_ctor_get(v___x_2326_, 2);
v_postponed_2329_ = lean_ctor_get(v___x_2326_, 3);
v_diag_2330_ = lean_ctor_get(v___x_2326_, 4);
v_isSharedCheck_2339_ = !lean_is_exclusive(v___x_2326_);
if (v_isSharedCheck_2339_ == 0)
{
lean_object* v_unused_2340_; 
v_unused_2340_ = lean_ctor_get(v___x_2326_, 0);
lean_dec(v_unused_2340_);
v___x_2332_ = v___x_2326_;
v_isShared_2333_ = v_isSharedCheck_2339_;
goto v_resetjp_2331_;
}
else
{
lean_inc(v_diag_2330_);
lean_inc(v_postponed_2329_);
lean_inc(v_zetaDeltaFVarIds_2328_);
lean_inc(v_cache_2327_);
lean_dec(v___x_2326_);
v___x_2332_ = lean_box(0);
v_isShared_2333_ = v_isSharedCheck_2339_;
goto v_resetjp_2331_;
}
v_resetjp_2331_:
{
lean_object* v___x_2335_; 
if (v_isShared_2333_ == 0)
{
lean_ctor_set(v___x_2332_, 0, v_snd_2325_);
v___x_2335_ = v___x_2332_;
goto v_reusejp_2334_;
}
else
{
lean_object* v_reuseFailAlloc_2338_; 
v_reuseFailAlloc_2338_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2338_, 0, v_snd_2325_);
lean_ctor_set(v_reuseFailAlloc_2338_, 1, v_cache_2327_);
lean_ctor_set(v_reuseFailAlloc_2338_, 2, v_zetaDeltaFVarIds_2328_);
lean_ctor_set(v_reuseFailAlloc_2338_, 3, v_postponed_2329_);
lean_ctor_set(v_reuseFailAlloc_2338_, 4, v_diag_2330_);
v___x_2335_ = v_reuseFailAlloc_2338_;
goto v_reusejp_2334_;
}
v_reusejp_2334_:
{
lean_object* v___x_2336_; lean_object* v___x_2337_; 
v___x_2336_ = lean_st_ref_put(v___y_2317_, v___x_2335_);
v___x_2337_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2337_, 0, v_fst_2324_);
return v___x_2337_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00Lean_Meta_etaStructReduce_spec__0___redArg___boxed(lean_object* v_e_2341_, lean_object* v___y_2342_, lean_object* v___y_2343_){
_start:
{
lean_object* v_res_2344_; 
v_res_2344_ = l_Lean_instantiateMVars___at___00Lean_Meta_etaStructReduce_spec__0___redArg(v_e_2341_, v___y_2342_);
lean_dec(v___y_2342_);
return v_res_2344_;
}
}
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00Lean_Meta_etaStructReduce_spec__0(lean_object* v_e_2345_, lean_object* v___y_2346_, lean_object* v___y_2347_, lean_object* v___y_2348_, lean_object* v___y_2349_){
_start:
{
lean_object* v___x_2351_; 
v___x_2351_ = l_Lean_instantiateMVars___at___00Lean_Meta_etaStructReduce_spec__0___redArg(v_e_2345_, v___y_2347_);
return v___x_2351_;
}
}
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00Lean_Meta_etaStructReduce_spec__0___boxed(lean_object* v_e_2352_, lean_object* v___y_2353_, lean_object* v___y_2354_, lean_object* v___y_2355_, lean_object* v___y_2356_, lean_object* v___y_2357_){
_start:
{
lean_object* v_res_2358_; 
v_res_2358_ = l_Lean_instantiateMVars___at___00Lean_Meta_etaStructReduce_spec__0(v_e_2352_, v___y_2353_, v___y_2354_, v___y_2355_, v___y_2356_);
lean_dec(v___y_2356_);
lean_dec_ref(v___y_2355_);
lean_dec(v___y_2354_);
lean_dec_ref(v___y_2353_);
return v_res_2358_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_etaStructReduce___lam__0(lean_object* v_x_2361_, lean_object* v___y_2362_, lean_object* v___y_2363_, lean_object* v___y_2364_, lean_object* v___y_2365_){
_start:
{
lean_object* v___x_2367_; lean_object* v___x_2368_; 
v___x_2367_ = ((lean_object*)(l_Lean_Meta_etaStructReduce___lam__0___closed__0));
v___x_2368_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2368_, 0, v___x_2367_);
return v___x_2368_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_etaStructReduce___lam__0___boxed(lean_object* v_x_2369_, lean_object* v___y_2370_, lean_object* v___y_2371_, lean_object* v___y_2372_, lean_object* v___y_2373_, lean_object* v___y_2374_){
_start:
{
lean_object* v_res_2375_; 
v_res_2375_ = l_Lean_Meta_etaStructReduce___lam__0(v_x_2369_, v___y_2370_, v___y_2371_, v___y_2372_, v___y_2373_);
lean_dec(v___y_2373_);
lean_dec_ref(v___y_2372_);
lean_dec(v___y_2371_);
lean_dec_ref(v___y_2370_);
lean_dec_ref(v_x_2369_);
return v_res_2375_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_etaStructReduce___lam__1(lean_object* v_p_2376_, lean_object* v_e_2377_, lean_object* v___y_2378_, lean_object* v___y_2379_, lean_object* v___y_2380_, lean_object* v___y_2381_){
_start:
{
lean_object* v___x_2383_; 
v___x_2383_ = l_Lean_Meta_etaStruct_x3f(v_e_2377_, v_p_2376_, v___y_2378_, v___y_2379_, v___y_2380_, v___y_2381_);
if (lean_obj_tag(v___x_2383_) == 0)
{
lean_object* v_a_2384_; lean_object* v___x_2386_; uint8_t v_isShared_2387_; uint8_t v_isSharedCheck_2403_; 
v_a_2384_ = lean_ctor_get(v___x_2383_, 0);
v_isSharedCheck_2403_ = !lean_is_exclusive(v___x_2383_);
if (v_isSharedCheck_2403_ == 0)
{
v___x_2386_ = v___x_2383_;
v_isShared_2387_ = v_isSharedCheck_2403_;
goto v_resetjp_2385_;
}
else
{
lean_inc(v_a_2384_);
lean_dec(v___x_2383_);
v___x_2386_ = lean_box(0);
v_isShared_2387_ = v_isSharedCheck_2403_;
goto v_resetjp_2385_;
}
v_resetjp_2385_:
{
if (lean_obj_tag(v_a_2384_) == 1)
{
lean_object* v_val_2388_; lean_object* v___x_2390_; uint8_t v_isShared_2391_; uint8_t v_isSharedCheck_2398_; 
v_val_2388_ = lean_ctor_get(v_a_2384_, 0);
v_isSharedCheck_2398_ = !lean_is_exclusive(v_a_2384_);
if (v_isSharedCheck_2398_ == 0)
{
v___x_2390_ = v_a_2384_;
v_isShared_2391_ = v_isSharedCheck_2398_;
goto v_resetjp_2389_;
}
else
{
lean_inc(v_val_2388_);
lean_dec(v_a_2384_);
v___x_2390_ = lean_box(0);
v_isShared_2391_ = v_isSharedCheck_2398_;
goto v_resetjp_2389_;
}
v_resetjp_2389_:
{
lean_object* v___x_2393_; 
if (v_isShared_2391_ == 0)
{
lean_ctor_set_tag(v___x_2390_, 0);
v___x_2393_ = v___x_2390_;
goto v_reusejp_2392_;
}
else
{
lean_object* v_reuseFailAlloc_2397_; 
v_reuseFailAlloc_2397_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2397_, 0, v_val_2388_);
v___x_2393_ = v_reuseFailAlloc_2397_;
goto v_reusejp_2392_;
}
v_reusejp_2392_:
{
lean_object* v___x_2395_; 
if (v_isShared_2387_ == 0)
{
lean_ctor_set(v___x_2386_, 0, v___x_2393_);
v___x_2395_ = v___x_2386_;
goto v_reusejp_2394_;
}
else
{
lean_object* v_reuseFailAlloc_2396_; 
v_reuseFailAlloc_2396_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2396_, 0, v___x_2393_);
v___x_2395_ = v_reuseFailAlloc_2396_;
goto v_reusejp_2394_;
}
v_reusejp_2394_:
{
return v___x_2395_;
}
}
}
}
else
{
lean_object* v___x_2399_; lean_object* v___x_2401_; 
lean_dec(v_a_2384_);
v___x_2399_ = ((lean_object*)(l_Lean_Meta_etaStructReduce___lam__0___closed__0));
if (v_isShared_2387_ == 0)
{
lean_ctor_set(v___x_2386_, 0, v___x_2399_);
v___x_2401_ = v___x_2386_;
goto v_reusejp_2400_;
}
else
{
lean_object* v_reuseFailAlloc_2402_; 
v_reuseFailAlloc_2402_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2402_, 0, v___x_2399_);
v___x_2401_ = v_reuseFailAlloc_2402_;
goto v_reusejp_2400_;
}
v_reusejp_2400_:
{
return v___x_2401_;
}
}
}
}
else
{
lean_object* v_a_2404_; lean_object* v___x_2406_; uint8_t v_isShared_2407_; uint8_t v_isSharedCheck_2411_; 
v_a_2404_ = lean_ctor_get(v___x_2383_, 0);
v_isSharedCheck_2411_ = !lean_is_exclusive(v___x_2383_);
if (v_isSharedCheck_2411_ == 0)
{
v___x_2406_ = v___x_2383_;
v_isShared_2407_ = v_isSharedCheck_2411_;
goto v_resetjp_2405_;
}
else
{
lean_inc(v_a_2404_);
lean_dec(v___x_2383_);
v___x_2406_ = lean_box(0);
v_isShared_2407_ = v_isSharedCheck_2411_;
goto v_resetjp_2405_;
}
v_resetjp_2405_:
{
lean_object* v___x_2409_; 
if (v_isShared_2407_ == 0)
{
v___x_2409_ = v___x_2406_;
goto v_reusejp_2408_;
}
else
{
lean_object* v_reuseFailAlloc_2410_; 
v_reuseFailAlloc_2410_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2410_, 0, v_a_2404_);
v___x_2409_ = v_reuseFailAlloc_2410_;
goto v_reusejp_2408_;
}
v_reusejp_2408_:
{
return v___x_2409_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_etaStructReduce___lam__1___boxed(lean_object* v_p_2412_, lean_object* v_e_2413_, lean_object* v___y_2414_, lean_object* v___y_2415_, lean_object* v___y_2416_, lean_object* v___y_2417_, lean_object* v___y_2418_){
_start:
{
lean_object* v_res_2419_; 
v_res_2419_ = l_Lean_Meta_etaStructReduce___lam__1(v_p_2412_, v_e_2413_, v___y_2414_, v___y_2415_, v___y_2416_, v___y_2417_);
lean_dec(v___y_2417_);
lean_dec_ref(v___y_2416_);
lean_dec(v___y_2415_);
lean_dec_ref(v___y_2414_);
return v_res_2419_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1___lam__0(lean_object* v_00_u03b1_2420_, lean_object* v_x_2421_, lean_object* v___y_2422_, lean_object* v___y_2423_, lean_object* v___y_2424_, lean_object* v___y_2425_){
_start:
{
lean_object* v___x_2427_; lean_object* v___x_2428_; 
v___x_2427_ = lean_apply_1(v_x_2421_, lean_box(0));
v___x_2428_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2428_, 0, v___x_2427_);
return v___x_2428_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1___lam__0___boxed(lean_object* v_00_u03b1_2429_, lean_object* v_x_2430_, lean_object* v___y_2431_, lean_object* v___y_2432_, lean_object* v___y_2433_, lean_object* v___y_2434_, lean_object* v___y_2435_){
_start:
{
lean_object* v_res_2436_; 
v_res_2436_ = l_Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1___lam__0(v_00_u03b1_2429_, v_x_2430_, v___y_2431_, v___y_2432_, v___y_2433_, v___y_2434_);
lean_dec(v___y_2434_);
lean_dec_ref(v___y_2433_);
lean_dec(v___y_2432_);
lean_dec_ref(v___y_2431_);
return v_res_2436_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1_spec__1_spec__11_spec__18___redArg(lean_object* v_a_2437_, lean_object* v_b_2438_, lean_object* v_x_2439_){
_start:
{
if (lean_obj_tag(v_x_2439_) == 0)
{
lean_dec(v_b_2438_);
lean_dec_ref(v_a_2437_);
return v_x_2439_;
}
else
{
lean_object* v_key_2440_; lean_object* v_value_2441_; lean_object* v_tail_2442_; lean_object* v___x_2444_; uint8_t v_isShared_2445_; uint8_t v_isSharedCheck_2454_; 
v_key_2440_ = lean_ctor_get(v_x_2439_, 0);
v_value_2441_ = lean_ctor_get(v_x_2439_, 1);
v_tail_2442_ = lean_ctor_get(v_x_2439_, 2);
v_isSharedCheck_2454_ = !lean_is_exclusive(v_x_2439_);
if (v_isSharedCheck_2454_ == 0)
{
v___x_2444_ = v_x_2439_;
v_isShared_2445_ = v_isSharedCheck_2454_;
goto v_resetjp_2443_;
}
else
{
lean_inc(v_tail_2442_);
lean_inc(v_value_2441_);
lean_inc(v_key_2440_);
lean_dec(v_x_2439_);
v___x_2444_ = lean_box(0);
v_isShared_2445_ = v_isSharedCheck_2454_;
goto v_resetjp_2443_;
}
v_resetjp_2443_:
{
uint8_t v___x_2446_; 
v___x_2446_ = l_Lean_ExprStructEq_beq(v_key_2440_, v_a_2437_);
if (v___x_2446_ == 0)
{
lean_object* v___x_2447_; lean_object* v___x_2449_; 
v___x_2447_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1_spec__1_spec__11_spec__18___redArg(v_a_2437_, v_b_2438_, v_tail_2442_);
if (v_isShared_2445_ == 0)
{
lean_ctor_set(v___x_2444_, 2, v___x_2447_);
v___x_2449_ = v___x_2444_;
goto v_reusejp_2448_;
}
else
{
lean_object* v_reuseFailAlloc_2450_; 
v_reuseFailAlloc_2450_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_2450_, 0, v_key_2440_);
lean_ctor_set(v_reuseFailAlloc_2450_, 1, v_value_2441_);
lean_ctor_set(v_reuseFailAlloc_2450_, 2, v___x_2447_);
v___x_2449_ = v_reuseFailAlloc_2450_;
goto v_reusejp_2448_;
}
v_reusejp_2448_:
{
return v___x_2449_;
}
}
else
{
lean_object* v___x_2452_; 
lean_dec(v_value_2441_);
lean_dec(v_key_2440_);
if (v_isShared_2445_ == 0)
{
lean_ctor_set(v___x_2444_, 1, v_b_2438_);
lean_ctor_set(v___x_2444_, 0, v_a_2437_);
v___x_2452_ = v___x_2444_;
goto v_reusejp_2451_;
}
else
{
lean_object* v_reuseFailAlloc_2453_; 
v_reuseFailAlloc_2453_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_2453_, 0, v_a_2437_);
lean_ctor_set(v_reuseFailAlloc_2453_, 1, v_b_2438_);
lean_ctor_set(v_reuseFailAlloc_2453_, 2, v_tail_2442_);
v___x_2452_ = v_reuseFailAlloc_2453_;
goto v_reusejp_2451_;
}
v_reusejp_2451_:
{
return v___x_2452_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1_spec__1_spec__11_spec__17_spec__18_spec__19___redArg(lean_object* v_x_2455_, lean_object* v_x_2456_){
_start:
{
if (lean_obj_tag(v_x_2456_) == 0)
{
return v_x_2455_;
}
else
{
lean_object* v_key_2457_; lean_object* v_value_2458_; lean_object* v_tail_2459_; lean_object* v___x_2461_; uint8_t v_isShared_2462_; uint8_t v_isSharedCheck_2482_; 
v_key_2457_ = lean_ctor_get(v_x_2456_, 0);
v_value_2458_ = lean_ctor_get(v_x_2456_, 1);
v_tail_2459_ = lean_ctor_get(v_x_2456_, 2);
v_isSharedCheck_2482_ = !lean_is_exclusive(v_x_2456_);
if (v_isSharedCheck_2482_ == 0)
{
v___x_2461_ = v_x_2456_;
v_isShared_2462_ = v_isSharedCheck_2482_;
goto v_resetjp_2460_;
}
else
{
lean_inc(v_tail_2459_);
lean_inc(v_value_2458_);
lean_inc(v_key_2457_);
lean_dec(v_x_2456_);
v___x_2461_ = lean_box(0);
v_isShared_2462_ = v_isSharedCheck_2482_;
goto v_resetjp_2460_;
}
v_resetjp_2460_:
{
lean_object* v___x_2463_; uint64_t v___x_2464_; uint64_t v___x_2465_; uint64_t v___x_2466_; uint64_t v_fold_2467_; uint64_t v___x_2468_; uint64_t v___x_2469_; uint64_t v___x_2470_; size_t v___x_2471_; size_t v___x_2472_; size_t v___x_2473_; size_t v___x_2474_; size_t v___x_2475_; lean_object* v___x_2476_; lean_object* v___x_2478_; 
v___x_2463_ = lean_array_get_size(v_x_2455_);
v___x_2464_ = l_Lean_ExprStructEq_hash(v_key_2457_);
v___x_2465_ = 32ULL;
v___x_2466_ = lean_uint64_shift_right(v___x_2464_, v___x_2465_);
v_fold_2467_ = lean_uint64_xor(v___x_2464_, v___x_2466_);
v___x_2468_ = 16ULL;
v___x_2469_ = lean_uint64_shift_right(v_fold_2467_, v___x_2468_);
v___x_2470_ = lean_uint64_xor(v_fold_2467_, v___x_2469_);
v___x_2471_ = lean_uint64_to_usize(v___x_2470_);
v___x_2472_ = lean_usize_of_nat(v___x_2463_);
v___x_2473_ = ((size_t)1ULL);
v___x_2474_ = lean_usize_sub(v___x_2472_, v___x_2473_);
v___x_2475_ = lean_usize_land(v___x_2471_, v___x_2474_);
v___x_2476_ = lean_array_uget_borrowed(v_x_2455_, v___x_2475_);
lean_inc(v___x_2476_);
if (v_isShared_2462_ == 0)
{
lean_ctor_set(v___x_2461_, 2, v___x_2476_);
v___x_2478_ = v___x_2461_;
goto v_reusejp_2477_;
}
else
{
lean_object* v_reuseFailAlloc_2481_; 
v_reuseFailAlloc_2481_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_2481_, 0, v_key_2457_);
lean_ctor_set(v_reuseFailAlloc_2481_, 1, v_value_2458_);
lean_ctor_set(v_reuseFailAlloc_2481_, 2, v___x_2476_);
v___x_2478_ = v_reuseFailAlloc_2481_;
goto v_reusejp_2477_;
}
v_reusejp_2477_:
{
lean_object* v___x_2479_; 
v___x_2479_ = lean_array_uset(v_x_2455_, v___x_2475_, v___x_2478_);
v_x_2455_ = v___x_2479_;
v_x_2456_ = v_tail_2459_;
goto _start;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1_spec__1_spec__11_spec__17_spec__18___redArg(lean_object* v_i_2483_, lean_object* v_source_2484_, lean_object* v_target_2485_){
_start:
{
lean_object* v___x_2486_; uint8_t v___x_2487_; 
v___x_2486_ = lean_array_get_size(v_source_2484_);
v___x_2487_ = lean_nat_dec_lt(v_i_2483_, v___x_2486_);
if (v___x_2487_ == 0)
{
lean_dec_ref(v_source_2484_);
lean_dec(v_i_2483_);
return v_target_2485_;
}
else
{
lean_object* v_es_2488_; lean_object* v___x_2489_; lean_object* v_source_2490_; lean_object* v_target_2491_; lean_object* v___x_2492_; lean_object* v___x_2493_; 
v_es_2488_ = lean_array_fget(v_source_2484_, v_i_2483_);
v___x_2489_ = lean_box(0);
v_source_2490_ = lean_array_fset(v_source_2484_, v_i_2483_, v___x_2489_);
v_target_2491_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1_spec__1_spec__11_spec__17_spec__18_spec__19___redArg(v_target_2485_, v_es_2488_);
v___x_2492_ = lean_unsigned_to_nat(1u);
v___x_2493_ = lean_nat_add(v_i_2483_, v___x_2492_);
lean_dec(v_i_2483_);
v_i_2483_ = v___x_2493_;
v_source_2484_ = v_source_2490_;
v_target_2485_ = v_target_2491_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1_spec__1_spec__11_spec__17___redArg(lean_object* v_data_2495_){
_start:
{
lean_object* v___x_2496_; lean_object* v___x_2497_; lean_object* v_nbuckets_2498_; lean_object* v___x_2499_; lean_object* v___x_2500_; lean_object* v___x_2501_; lean_object* v___x_2502_; lean_object* v___x_2503_; 
v___x_2496_ = lean_array_get_size(v_data_2495_);
v___x_2497_ = lean_unsigned_to_nat(2u);
v_nbuckets_2498_ = lean_nat_mul(v___x_2496_, v___x_2497_);
v___x_2499_ = lean_unsigned_to_nat(0u);
v___x_2500_ = lean_box(0);
v___x_2501_ = lean_mk_array(v_nbuckets_2498_, v___x_2500_);
v___x_2502_ = lean_array_propagate_mark(v_data_2495_, v___x_2501_);
v___x_2503_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1_spec__1_spec__11_spec__17_spec__18___redArg(v___x_2499_, v_data_2495_, v___x_2502_);
return v___x_2503_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1_spec__1_spec__11_spec__16___redArg(lean_object* v_a_2504_, lean_object* v_x_2505_){
_start:
{
if (lean_obj_tag(v_x_2505_) == 0)
{
uint8_t v___x_2506_; 
v___x_2506_ = 0;
return v___x_2506_;
}
else
{
lean_object* v_key_2507_; lean_object* v_tail_2508_; uint8_t v___x_2509_; 
v_key_2507_ = lean_ctor_get(v_x_2505_, 0);
v_tail_2508_ = lean_ctor_get(v_x_2505_, 2);
v___x_2509_ = l_Lean_ExprStructEq_beq(v_key_2507_, v_a_2504_);
if (v___x_2509_ == 0)
{
v_x_2505_ = v_tail_2508_;
goto _start;
}
else
{
return v___x_2509_;
}
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1_spec__1_spec__11_spec__16___redArg___boxed(lean_object* v_a_2511_, lean_object* v_x_2512_){
_start:
{
uint8_t v_res_2513_; lean_object* v_r_2514_; 
v_res_2513_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1_spec__1_spec__11_spec__16___redArg(v_a_2511_, v_x_2512_);
lean_dec(v_x_2512_);
lean_dec_ref(v_a_2511_);
v_r_2514_ = lean_box(v_res_2513_);
return v_r_2514_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1_spec__1_spec__11___redArg(lean_object* v_m_2515_, lean_object* v_a_2516_, lean_object* v_b_2517_){
_start:
{
lean_object* v_size_2518_; lean_object* v_buckets_2519_; lean_object* v___x_2521_; uint8_t v_isShared_2522_; uint8_t v_isSharedCheck_2562_; 
v_size_2518_ = lean_ctor_get(v_m_2515_, 0);
v_buckets_2519_ = lean_ctor_get(v_m_2515_, 1);
v_isSharedCheck_2562_ = !lean_is_exclusive(v_m_2515_);
if (v_isSharedCheck_2562_ == 0)
{
v___x_2521_ = v_m_2515_;
v_isShared_2522_ = v_isSharedCheck_2562_;
goto v_resetjp_2520_;
}
else
{
lean_inc(v_buckets_2519_);
lean_inc(v_size_2518_);
lean_dec(v_m_2515_);
v___x_2521_ = lean_box(0);
v_isShared_2522_ = v_isSharedCheck_2562_;
goto v_resetjp_2520_;
}
v_resetjp_2520_:
{
lean_object* v___x_2523_; uint64_t v___x_2524_; uint64_t v___x_2525_; uint64_t v___x_2526_; uint64_t v_fold_2527_; uint64_t v___x_2528_; uint64_t v___x_2529_; uint64_t v___x_2530_; size_t v___x_2531_; size_t v___x_2532_; size_t v___x_2533_; size_t v___x_2534_; size_t v___x_2535_; lean_object* v_bkt_2536_; uint8_t v___x_2537_; 
v___x_2523_ = lean_array_get_size(v_buckets_2519_);
v___x_2524_ = l_Lean_ExprStructEq_hash(v_a_2516_);
v___x_2525_ = 32ULL;
v___x_2526_ = lean_uint64_shift_right(v___x_2524_, v___x_2525_);
v_fold_2527_ = lean_uint64_xor(v___x_2524_, v___x_2526_);
v___x_2528_ = 16ULL;
v___x_2529_ = lean_uint64_shift_right(v_fold_2527_, v___x_2528_);
v___x_2530_ = lean_uint64_xor(v_fold_2527_, v___x_2529_);
v___x_2531_ = lean_uint64_to_usize(v___x_2530_);
v___x_2532_ = lean_usize_of_nat(v___x_2523_);
v___x_2533_ = ((size_t)1ULL);
v___x_2534_ = lean_usize_sub(v___x_2532_, v___x_2533_);
v___x_2535_ = lean_usize_land(v___x_2531_, v___x_2534_);
v_bkt_2536_ = lean_array_uget_borrowed(v_buckets_2519_, v___x_2535_);
v___x_2537_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1_spec__1_spec__11_spec__16___redArg(v_a_2516_, v_bkt_2536_);
if (v___x_2537_ == 0)
{
lean_object* v___x_2538_; lean_object* v_size_x27_2539_; lean_object* v___x_2540_; lean_object* v_buckets_x27_2541_; lean_object* v___x_2542_; lean_object* v___x_2543_; lean_object* v___x_2544_; lean_object* v___x_2545_; lean_object* v___x_2546_; uint8_t v___x_2547_; 
v___x_2538_ = lean_unsigned_to_nat(1u);
v_size_x27_2539_ = lean_nat_add(v_size_2518_, v___x_2538_);
lean_dec(v_size_2518_);
lean_inc(v_bkt_2536_);
v___x_2540_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_2540_, 0, v_a_2516_);
lean_ctor_set(v___x_2540_, 1, v_b_2517_);
lean_ctor_set(v___x_2540_, 2, v_bkt_2536_);
v_buckets_x27_2541_ = lean_array_uset(v_buckets_2519_, v___x_2535_, v___x_2540_);
v___x_2542_ = lean_unsigned_to_nat(4u);
v___x_2543_ = lean_nat_mul(v_size_x27_2539_, v___x_2542_);
v___x_2544_ = lean_unsigned_to_nat(3u);
v___x_2545_ = lean_nat_div(v___x_2543_, v___x_2544_);
lean_dec(v___x_2543_);
v___x_2546_ = lean_array_get_size(v_buckets_x27_2541_);
v___x_2547_ = lean_nat_dec_le(v___x_2545_, v___x_2546_);
lean_dec(v___x_2545_);
if (v___x_2547_ == 0)
{
lean_object* v_val_2548_; lean_object* v___x_2550_; 
v_val_2548_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1_spec__1_spec__11_spec__17___redArg(v_buckets_x27_2541_);
if (v_isShared_2522_ == 0)
{
lean_ctor_set(v___x_2521_, 1, v_val_2548_);
lean_ctor_set(v___x_2521_, 0, v_size_x27_2539_);
v___x_2550_ = v___x_2521_;
goto v_reusejp_2549_;
}
else
{
lean_object* v_reuseFailAlloc_2551_; 
v_reuseFailAlloc_2551_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2551_, 0, v_size_x27_2539_);
lean_ctor_set(v_reuseFailAlloc_2551_, 1, v_val_2548_);
v___x_2550_ = v_reuseFailAlloc_2551_;
goto v_reusejp_2549_;
}
v_reusejp_2549_:
{
return v___x_2550_;
}
}
else
{
lean_object* v___x_2553_; 
if (v_isShared_2522_ == 0)
{
lean_ctor_set(v___x_2521_, 1, v_buckets_x27_2541_);
lean_ctor_set(v___x_2521_, 0, v_size_x27_2539_);
v___x_2553_ = v___x_2521_;
goto v_reusejp_2552_;
}
else
{
lean_object* v_reuseFailAlloc_2554_; 
v_reuseFailAlloc_2554_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2554_, 0, v_size_x27_2539_);
lean_ctor_set(v_reuseFailAlloc_2554_, 1, v_buckets_x27_2541_);
v___x_2553_ = v_reuseFailAlloc_2554_;
goto v_reusejp_2552_;
}
v_reusejp_2552_:
{
return v___x_2553_;
}
}
}
else
{
lean_object* v___x_2555_; lean_object* v_buckets_x27_2556_; lean_object* v___x_2557_; lean_object* v___x_2558_; lean_object* v___x_2560_; 
lean_inc(v_bkt_2536_);
v___x_2555_ = lean_box(0);
v_buckets_x27_2556_ = lean_array_uset(v_buckets_2519_, v___x_2535_, v___x_2555_);
v___x_2557_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1_spec__1_spec__11_spec__18___redArg(v_a_2516_, v_b_2517_, v_bkt_2536_);
v___x_2558_ = lean_array_uset(v_buckets_x27_2556_, v___x_2535_, v___x_2557_);
if (v_isShared_2522_ == 0)
{
lean_ctor_set(v___x_2521_, 1, v___x_2558_);
v___x_2560_ = v___x_2521_;
goto v_reusejp_2559_;
}
else
{
lean_object* v_reuseFailAlloc_2561_; 
v_reuseFailAlloc_2561_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2561_, 0, v_size_2518_);
lean_ctor_set(v_reuseFailAlloc_2561_, 1, v___x_2558_);
v___x_2560_ = v_reuseFailAlloc_2561_;
goto v_reusejp_2559_;
}
v_reusejp_2559_:
{
return v___x_2560_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1_spec__1___lam__2(lean_object* v_a_2563_, lean_object* v_e_2564_, lean_object* v_a_2565_){
_start:
{
lean_object* v___x_2567_; lean_object* v___x_2568_; lean_object* v___x_2569_; lean_object* v___x_2570_; 
v___x_2567_ = lean_st_ref_take(v_a_2563_);
v___x_2568_ = lean_box(0);
v___x_2569_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1_spec__1_spec__11___redArg(v___x_2567_, v_e_2564_, v_a_2565_);
v___x_2570_ = lean_st_ref_put(v_a_2563_, v___x_2569_);
return v___x_2568_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1_spec__1___lam__2___boxed(lean_object* v_a_2571_, lean_object* v_e_2572_, lean_object* v_a_2573_, lean_object* v___y_2574_){
_start:
{
lean_object* v_res_2575_; 
v_res_2575_ = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1_spec__1___lam__2(v_a_2571_, v_e_2572_, v_a_2573_);
lean_dec(v_a_2571_);
return v_res_2575_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1_spec__1___lam__0(lean_object* v_00_u03b1_2576_, lean_object* v_x_2577_, lean_object* v___y_2578_, lean_object* v___y_2579_, lean_object* v___y_2580_, lean_object* v___y_2581_){
_start:
{
lean_object* v___x_2583_; lean_object* v___x_2584_; 
v___x_2583_ = lean_apply_1(v_x_2577_, lean_box(0));
v___x_2584_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2584_, 0, v___x_2583_);
return v___x_2584_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1_spec__1___lam__0___boxed(lean_object* v_00_u03b1_2585_, lean_object* v_x_2586_, lean_object* v___y_2587_, lean_object* v___y_2588_, lean_object* v___y_2589_, lean_object* v___y_2590_, lean_object* v___y_2591_){
_start:
{
lean_object* v_res_2592_; 
v_res_2592_ = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1_spec__1___lam__0(v_00_u03b1_2585_, v_x_2586_, v___y_2587_, v___y_2588_, v___y_2589_, v___y_2590_);
lean_dec(v___y_2590_);
lean_dec_ref(v___y_2589_);
lean_dec(v___y_2588_);
lean_dec_ref(v___y_2587_);
return v_res_2592_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1_spec__1_spec__5_spec__6___redArg(lean_object* v_a_2593_, lean_object* v_x_2594_){
_start:
{
if (lean_obj_tag(v_x_2594_) == 0)
{
lean_object* v___x_2595_; 
v___x_2595_ = lean_box(0);
return v___x_2595_;
}
else
{
lean_object* v_key_2596_; lean_object* v_value_2597_; lean_object* v_tail_2598_; uint8_t v___x_2599_; 
v_key_2596_ = lean_ctor_get(v_x_2594_, 0);
v_value_2597_ = lean_ctor_get(v_x_2594_, 1);
v_tail_2598_ = lean_ctor_get(v_x_2594_, 2);
v___x_2599_ = l_Lean_ExprStructEq_beq(v_key_2596_, v_a_2593_);
if (v___x_2599_ == 0)
{
v_x_2594_ = v_tail_2598_;
goto _start;
}
else
{
lean_object* v___x_2601_; 
lean_inc(v_value_2597_);
v___x_2601_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2601_, 0, v_value_2597_);
return v___x_2601_;
}
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1_spec__1_spec__5_spec__6___redArg___boxed(lean_object* v_a_2602_, lean_object* v_x_2603_){
_start:
{
lean_object* v_res_2604_; 
v_res_2604_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1_spec__1_spec__5_spec__6___redArg(v_a_2602_, v_x_2603_);
lean_dec(v_x_2603_);
lean_dec_ref(v_a_2602_);
return v_res_2604_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1_spec__1_spec__5___redArg(lean_object* v_m_2605_, lean_object* v_a_2606_){
_start:
{
lean_object* v_buckets_2607_; lean_object* v___x_2608_; uint64_t v___x_2609_; uint64_t v___x_2610_; uint64_t v___x_2611_; uint64_t v_fold_2612_; uint64_t v___x_2613_; uint64_t v___x_2614_; uint64_t v___x_2615_; size_t v___x_2616_; size_t v___x_2617_; size_t v___x_2618_; size_t v___x_2619_; size_t v___x_2620_; lean_object* v___x_2621_; lean_object* v___x_2622_; 
v_buckets_2607_ = lean_ctor_get(v_m_2605_, 1);
v___x_2608_ = lean_array_get_size(v_buckets_2607_);
v___x_2609_ = l_Lean_ExprStructEq_hash(v_a_2606_);
v___x_2610_ = 32ULL;
v___x_2611_ = lean_uint64_shift_right(v___x_2609_, v___x_2610_);
v_fold_2612_ = lean_uint64_xor(v___x_2609_, v___x_2611_);
v___x_2613_ = 16ULL;
v___x_2614_ = lean_uint64_shift_right(v_fold_2612_, v___x_2613_);
v___x_2615_ = lean_uint64_xor(v_fold_2612_, v___x_2614_);
v___x_2616_ = lean_uint64_to_usize(v___x_2615_);
v___x_2617_ = lean_usize_of_nat(v___x_2608_);
v___x_2618_ = ((size_t)1ULL);
v___x_2619_ = lean_usize_sub(v___x_2617_, v___x_2618_);
v___x_2620_ = lean_usize_land(v___x_2616_, v___x_2619_);
v___x_2621_ = lean_array_uget_borrowed(v_buckets_2607_, v___x_2620_);
v___x_2622_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1_spec__1_spec__5_spec__6___redArg(v_a_2606_, v___x_2621_);
return v___x_2622_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1_spec__1_spec__5___redArg___boxed(lean_object* v_m_2623_, lean_object* v_a_2624_){
_start:
{
lean_object* v_res_2625_; 
v_res_2625_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1_spec__1_spec__5___redArg(v_m_2623_, v_a_2624_);
lean_dec_ref(v_a_2624_);
lean_dec_ref(v_m_2623_);
return v_res_2625_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitForall___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1_spec__1_spec__6_spec__8___redArg___lam__0(lean_object* v_k_2626_, lean_object* v___y_2627_, lean_object* v_b_2628_, lean_object* v___y_2629_, lean_object* v___y_2630_, lean_object* v___y_2631_, lean_object* v___y_2632_){
_start:
{
lean_object* v___x_2634_; 
lean_inc(v___y_2632_);
lean_inc_ref(v___y_2631_);
lean_inc(v___y_2630_);
lean_inc_ref(v___y_2629_);
lean_inc(v___y_2627_);
v___x_2634_ = lean_apply_7(v_k_2626_, v_b_2628_, v___y_2627_, v___y_2629_, v___y_2630_, v___y_2631_, v___y_2632_, lean_box(0));
return v___x_2634_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitForall___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1_spec__1_spec__6_spec__8___redArg___lam__0___boxed(lean_object* v_k_2635_, lean_object* v___y_2636_, lean_object* v_b_2637_, lean_object* v___y_2638_, lean_object* v___y_2639_, lean_object* v___y_2640_, lean_object* v___y_2641_, lean_object* v___y_2642_){
_start:
{
lean_object* v_res_2643_; 
v_res_2643_ = l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitForall___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1_spec__1_spec__6_spec__8___redArg___lam__0(v_k_2635_, v___y_2636_, v_b_2637_, v___y_2638_, v___y_2639_, v___y_2640_, v___y_2641_);
lean_dec(v___y_2641_);
lean_dec_ref(v___y_2640_);
lean_dec(v___y_2639_);
lean_dec_ref(v___y_2638_);
lean_dec(v___y_2636_);
return v_res_2643_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitForall___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1_spec__1_spec__6_spec__8___redArg(lean_object* v_name_2644_, uint8_t v_bi_2645_, lean_object* v_type_2646_, lean_object* v_k_2647_, uint8_t v_kind_2648_, lean_object* v___y_2649_, lean_object* v___y_2650_, lean_object* v___y_2651_, lean_object* v___y_2652_, lean_object* v___y_2653_){
_start:
{
lean_object* v___f_2655_; lean_object* v___x_2656_; 
lean_inc(v___y_2649_);
v___f_2655_ = lean_alloc_closure((void*)(l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitForall___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1_spec__1_spec__6_spec__8___redArg___lam__0___boxed), 8, 2);
lean_closure_set(v___f_2655_, 0, v_k_2647_);
lean_closure_set(v___f_2655_, 1, v___y_2649_);
v___x_2656_ = l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalDeclImp(lean_box(0), v_name_2644_, v_bi_2645_, v_type_2646_, v___f_2655_, v_kind_2648_, v___y_2650_, v___y_2651_, v___y_2652_, v___y_2653_);
if (lean_obj_tag(v___x_2656_) == 0)
{
return v___x_2656_;
}
else
{
lean_object* v_a_2657_; lean_object* v___x_2659_; uint8_t v_isShared_2660_; uint8_t v_isSharedCheck_2664_; 
v_a_2657_ = lean_ctor_get(v___x_2656_, 0);
v_isSharedCheck_2664_ = !lean_is_exclusive(v___x_2656_);
if (v_isSharedCheck_2664_ == 0)
{
v___x_2659_ = v___x_2656_;
v_isShared_2660_ = v_isSharedCheck_2664_;
goto v_resetjp_2658_;
}
else
{
lean_inc(v_a_2657_);
lean_dec(v___x_2656_);
v___x_2659_ = lean_box(0);
v_isShared_2660_ = v_isSharedCheck_2664_;
goto v_resetjp_2658_;
}
v_resetjp_2658_:
{
lean_object* v___x_2662_; 
if (v_isShared_2660_ == 0)
{
v___x_2662_ = v___x_2659_;
goto v_reusejp_2661_;
}
else
{
lean_object* v_reuseFailAlloc_2663_; 
v_reuseFailAlloc_2663_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2663_, 0, v_a_2657_);
v___x_2662_ = v_reuseFailAlloc_2663_;
goto v_reusejp_2661_;
}
v_reusejp_2661_:
{
return v___x_2662_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitForall___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1_spec__1_spec__6_spec__8___redArg___boxed(lean_object* v_name_2665_, lean_object* v_bi_2666_, lean_object* v_type_2667_, lean_object* v_k_2668_, lean_object* v_kind_2669_, lean_object* v___y_2670_, lean_object* v___y_2671_, lean_object* v___y_2672_, lean_object* v___y_2673_, lean_object* v___y_2674_, lean_object* v___y_2675_){
_start:
{
uint8_t v_bi_boxed_2676_; uint8_t v_kind_boxed_2677_; lean_object* v_res_2678_; 
v_bi_boxed_2676_ = lean_unbox(v_bi_2666_);
v_kind_boxed_2677_ = lean_unbox(v_kind_2669_);
v_res_2678_ = l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitForall___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1_spec__1_spec__6_spec__8___redArg(v_name_2665_, v_bi_boxed_2676_, v_type_2667_, v_k_2668_, v_kind_boxed_2677_, v___y_2670_, v___y_2671_, v___y_2672_, v___y_2673_, v___y_2674_);
lean_dec(v___y_2674_);
lean_dec_ref(v___y_2673_);
lean_dec(v___y_2672_);
lean_dec_ref(v___y_2671_);
lean_dec(v___y_2670_);
return v_res_2678_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1_spec__1_spec__4___redArg___lam__2(lean_object* v___x_2679_, lean_object* v___y_2680_, lean_object* v___y_2681_, lean_object* v___y_2682_, lean_object* v___y_2683_){
_start:
{
lean_object* v___x_2685_; 
v___x_2685_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2685_, 0, v___x_2679_);
return v___x_2685_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1_spec__1_spec__4___redArg___lam__2___boxed(lean_object* v___x_2686_, lean_object* v___y_2687_, lean_object* v___y_2688_, lean_object* v___y_2689_, lean_object* v___y_2690_, lean_object* v___y_2691_){
_start:
{
lean_object* v_res_2692_; 
v_res_2692_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1_spec__1_spec__4___redArg___lam__2(v___x_2686_, v___y_2687_, v___y_2688_, v___y_2689_, v___y_2690_);
lean_dec(v___y_2690_);
lean_dec_ref(v___y_2689_);
lean_dec(v___y_2688_);
lean_dec_ref(v___y_2687_);
return v_res_2692_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLetDecl___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLet___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1_spec__1_spec__8_spec__11___redArg(lean_object* v_name_2693_, lean_object* v_type_2694_, lean_object* v_val_2695_, lean_object* v_k_2696_, uint8_t v_nondep_2697_, uint8_t v_kind_2698_, lean_object* v___y_2699_, lean_object* v___y_2700_, lean_object* v___y_2701_, lean_object* v___y_2702_, lean_object* v___y_2703_){
_start:
{
lean_object* v___f_2705_; lean_object* v___x_2706_; 
lean_inc(v___y_2699_);
v___f_2705_ = lean_alloc_closure((void*)(l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitForall___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1_spec__1_spec__6_spec__8___redArg___lam__0___boxed), 8, 2);
lean_closure_set(v___f_2705_, 0, v_k_2696_);
lean_closure_set(v___f_2705_, 1, v___y_2699_);
v___x_2706_ = l___private_Lean_Meta_Basic_0__Lean_Meta_withLetDeclImp(lean_box(0), v_name_2693_, v_type_2694_, v_val_2695_, v___f_2705_, v_nondep_2697_, v_kind_2698_, v___y_2700_, v___y_2701_, v___y_2702_, v___y_2703_);
if (lean_obj_tag(v___x_2706_) == 0)
{
return v___x_2706_;
}
else
{
lean_object* v_a_2707_; lean_object* v___x_2709_; uint8_t v_isShared_2710_; uint8_t v_isSharedCheck_2714_; 
v_a_2707_ = lean_ctor_get(v___x_2706_, 0);
v_isSharedCheck_2714_ = !lean_is_exclusive(v___x_2706_);
if (v_isSharedCheck_2714_ == 0)
{
v___x_2709_ = v___x_2706_;
v_isShared_2710_ = v_isSharedCheck_2714_;
goto v_resetjp_2708_;
}
else
{
lean_inc(v_a_2707_);
lean_dec(v___x_2706_);
v___x_2709_ = lean_box(0);
v_isShared_2710_ = v_isSharedCheck_2714_;
goto v_resetjp_2708_;
}
v_resetjp_2708_:
{
lean_object* v___x_2712_; 
if (v_isShared_2710_ == 0)
{
v___x_2712_ = v___x_2709_;
goto v_reusejp_2711_;
}
else
{
lean_object* v_reuseFailAlloc_2713_; 
v_reuseFailAlloc_2713_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2713_, 0, v_a_2707_);
v___x_2712_ = v_reuseFailAlloc_2713_;
goto v_reusejp_2711_;
}
v_reusejp_2711_:
{
return v___x_2712_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLetDecl___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLet___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1_spec__1_spec__8_spec__11___redArg___boxed(lean_object* v_name_2715_, lean_object* v_type_2716_, lean_object* v_val_2717_, lean_object* v_k_2718_, lean_object* v_nondep_2719_, lean_object* v_kind_2720_, lean_object* v___y_2721_, lean_object* v___y_2722_, lean_object* v___y_2723_, lean_object* v___y_2724_, lean_object* v___y_2725_, lean_object* v___y_2726_){
_start:
{
uint8_t v_nondep_boxed_2727_; uint8_t v_kind_boxed_2728_; lean_object* v_res_2729_; 
v_nondep_boxed_2727_ = lean_unbox(v_nondep_2719_);
v_kind_boxed_2728_ = lean_unbox(v_kind_2720_);
v_res_2729_ = l_Lean_Meta_withLetDecl___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLet___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1_spec__1_spec__8_spec__11___redArg(v_name_2715_, v_type_2716_, v_val_2717_, v_k_2718_, v_nondep_boxed_2727_, v_kind_boxed_2728_, v___y_2721_, v___y_2722_, v___y_2723_, v___y_2724_, v___y_2725_);
lean_dec(v___y_2725_);
lean_dec_ref(v___y_2724_);
lean_dec(v___y_2723_);
lean_dec_ref(v___y_2722_);
lean_dec(v___y_2721_);
return v_res_2729_;
}
}
static lean_object* _init_l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1_spec__1_spec__10_spec__14___redArg___closed__3(void){
_start:
{
lean_object* v___x_2735_; lean_object* v___x_2736_; 
v___x_2735_ = l_Lean_maxRecDepthErrorMessage;
v___x_2736_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_2736_, 0, v___x_2735_);
return v___x_2736_;
}
}
static lean_object* _init_l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1_spec__1_spec__10_spec__14___redArg___closed__4(void){
_start:
{
lean_object* v___x_2737_; lean_object* v___x_2738_; 
v___x_2737_ = lean_obj_once(&l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1_spec__1_spec__10_spec__14___redArg___closed__3, &l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1_spec__1_spec__10_spec__14___redArg___closed__3_once, _init_l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1_spec__1_spec__10_spec__14___redArg___closed__3);
v___x_2738_ = l_Lean_MessageData_ofFormat(v___x_2737_);
return v___x_2738_;
}
}
static lean_object* _init_l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1_spec__1_spec__10_spec__14___redArg___closed__5(void){
_start:
{
lean_object* v___x_2739_; lean_object* v___x_2740_; lean_object* v___x_2741_; 
v___x_2739_ = lean_obj_once(&l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1_spec__1_spec__10_spec__14___redArg___closed__4, &l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1_spec__1_spec__10_spec__14___redArg___closed__4_once, _init_l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1_spec__1_spec__10_spec__14___redArg___closed__4);
v___x_2740_ = ((lean_object*)(l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1_spec__1_spec__10_spec__14___redArg___closed__2));
v___x_2741_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2741_, 0, v___x_2740_);
lean_ctor_set(v___x_2741_, 1, v___x_2739_);
return v___x_2741_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1_spec__1_spec__10_spec__14___redArg(lean_object* v_ref_2742_){
_start:
{
lean_object* v___x_2744_; lean_object* v___x_2745_; lean_object* v___x_2746_; 
v___x_2744_ = lean_obj_once(&l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1_spec__1_spec__10_spec__14___redArg___closed__5, &l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1_spec__1_spec__10_spec__14___redArg___closed__5_once, _init_l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1_spec__1_spec__10_spec__14___redArg___closed__5);
v___x_2745_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2745_, 0, v_ref_2742_);
lean_ctor_set(v___x_2745_, 1, v___x_2744_);
v___x_2746_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2746_, 0, v___x_2745_);
return v___x_2746_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1_spec__1_spec__10_spec__14___redArg___boxed(lean_object* v_ref_2747_, lean_object* v___y_2748_){
_start:
{
lean_object* v_res_2749_; 
v_res_2749_ = l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1_spec__1_spec__10_spec__14___redArg(v_ref_2747_);
return v_res_2749_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1_spec__1_spec__10___redArg(lean_object* v_x_2750_, lean_object* v___y_2751_, lean_object* v___y_2752_, lean_object* v___y_2753_, lean_object* v___y_2754_, lean_object* v___y_2755_){
_start:
{
lean_object* v___y_2758_; lean_object* v_toCold_2767_; lean_object* v_currRecDepth_2768_; lean_object* v_ref_2769_; uint16_t v_optionFlags_2770_; uint8_t v_suppressElabErrors_2771_; uint8_t v_checkDeprecated_2772_; uint8_t v_isRecordingDeps_2773_; lean_object* v_maxRecDepth_2779_; lean_object* v___x_2780_; uint8_t v___x_2781_; 
v_toCold_2767_ = lean_ctor_get(v___y_2754_, 0);
v_currRecDepth_2768_ = lean_ctor_get(v___y_2754_, 1);
v_ref_2769_ = lean_ctor_get(v___y_2754_, 2);
v_optionFlags_2770_ = lean_ctor_get_uint16(v___y_2754_, sizeof(void*)*3);
v_suppressElabErrors_2771_ = lean_ctor_get_uint8(v___y_2754_, sizeof(void*)*3 + 2);
v_checkDeprecated_2772_ = lean_ctor_get_uint8(v___y_2754_, sizeof(void*)*3 + 3);
v_isRecordingDeps_2773_ = lean_ctor_get_uint8(v___y_2754_, sizeof(void*)*3 + 4);
v_maxRecDepth_2779_ = lean_ctor_get(v_toCold_2767_, 3);
v___x_2780_ = lean_unsigned_to_nat(0u);
v___x_2781_ = lean_nat_dec_eq(v_maxRecDepth_2779_, v___x_2780_);
if (v___x_2781_ == 0)
{
uint8_t v___x_2782_; 
v___x_2782_ = lean_nat_dec_eq(v_currRecDepth_2768_, v_maxRecDepth_2779_);
if (v___x_2782_ == 0)
{
goto v___jp_2774_;
}
else
{
lean_object* v___x_2783_; 
lean_dec_ref(v_x_2750_);
lean_inc(v_ref_2769_);
v___x_2783_ = l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1_spec__1_spec__10_spec__14___redArg(v_ref_2769_);
v___y_2758_ = v___x_2783_;
goto v___jp_2757_;
}
}
else
{
goto v___jp_2774_;
}
v___jp_2757_:
{
if (lean_obj_tag(v___y_2758_) == 0)
{
return v___y_2758_;
}
else
{
lean_object* v_a_2759_; lean_object* v___x_2761_; uint8_t v_isShared_2762_; uint8_t v_isSharedCheck_2766_; 
v_a_2759_ = lean_ctor_get(v___y_2758_, 0);
v_isSharedCheck_2766_ = !lean_is_exclusive(v___y_2758_);
if (v_isSharedCheck_2766_ == 0)
{
v___x_2761_ = v___y_2758_;
v_isShared_2762_ = v_isSharedCheck_2766_;
goto v_resetjp_2760_;
}
else
{
lean_inc(v_a_2759_);
lean_dec(v___y_2758_);
v___x_2761_ = lean_box(0);
v_isShared_2762_ = v_isSharedCheck_2766_;
goto v_resetjp_2760_;
}
v_resetjp_2760_:
{
lean_object* v___x_2764_; 
if (v_isShared_2762_ == 0)
{
v___x_2764_ = v___x_2761_;
goto v_reusejp_2763_;
}
else
{
lean_object* v_reuseFailAlloc_2765_; 
v_reuseFailAlloc_2765_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2765_, 0, v_a_2759_);
v___x_2764_ = v_reuseFailAlloc_2765_;
goto v_reusejp_2763_;
}
v_reusejp_2763_:
{
return v___x_2764_;
}
}
}
}
v___jp_2774_:
{
lean_object* v___x_2775_; lean_object* v___x_2776_; lean_object* v___x_2777_; lean_object* v___x_2778_; 
v___x_2775_ = lean_unsigned_to_nat(1u);
v___x_2776_ = lean_nat_add(v_currRecDepth_2768_, v___x_2775_);
lean_inc(v_ref_2769_);
lean_inc_ref(v_toCold_2767_);
v___x_2777_ = lean_alloc_ctor(0, 3, 5);
lean_ctor_set(v___x_2777_, 0, v_toCold_2767_);
lean_ctor_set(v___x_2777_, 1, v___x_2776_);
lean_ctor_set(v___x_2777_, 2, v_ref_2769_);
lean_ctor_set_uint16(v___x_2777_, sizeof(void*)*3, v_optionFlags_2770_);
lean_ctor_set_uint8(v___x_2777_, sizeof(void*)*3 + 2, v_suppressElabErrors_2771_);
lean_ctor_set_uint8(v___x_2777_, sizeof(void*)*3 + 3, v_checkDeprecated_2772_);
lean_ctor_set_uint8(v___x_2777_, sizeof(void*)*3 + 4, v_isRecordingDeps_2773_);
lean_inc(v___y_2755_);
lean_inc(v___y_2753_);
lean_inc_ref(v___y_2752_);
lean_inc(v___y_2751_);
v___x_2778_ = lean_apply_6(v_x_2750_, v___y_2751_, v___y_2752_, v___y_2753_, v___x_2777_, v___y_2755_, lean_box(0));
v___y_2758_ = v___x_2778_;
goto v___jp_2757_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1_spec__1_spec__10___redArg___boxed(lean_object* v_x_2784_, lean_object* v___y_2785_, lean_object* v___y_2786_, lean_object* v___y_2787_, lean_object* v___y_2788_, lean_object* v___y_2789_, lean_object* v___y_2790_){
_start:
{
lean_object* v_res_2791_; 
v_res_2791_ = l_Lean_Meta_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1_spec__1_spec__10___redArg(v_x_2784_, v___y_2785_, v___y_2786_, v___y_2787_, v___y_2788_, v___y_2789_);
lean_dec(v___y_2789_);
lean_dec_ref(v___y_2788_);
lean_dec(v___y_2787_);
lean_dec_ref(v___y_2786_);
lean_dec(v___y_2785_);
return v_res_2791_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitForall___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1_spec__1_spec__6___lam__0___boxed(lean_object* v_fvars_2792_, lean_object* v_pre_2793_, lean_object* v_post_2794_, lean_object* v_usedLetOnly_2795_, lean_object* v_skipConstInApp_2796_, lean_object* v_skipInstances_2797_, lean_object* v_body_2798_, lean_object* v_x_2799_, lean_object* v___y_2800_, lean_object* v___y_2801_, lean_object* v___y_2802_, lean_object* v___y_2803_, lean_object* v___y_2804_, lean_object* v___y_2805_){
_start:
{
uint8_t v_usedLetOnly_boxed_2806_; uint8_t v_skipConstInApp_boxed_2807_; uint8_t v_skipInstances_boxed_2808_; lean_object* v_res_2809_; 
v_usedLetOnly_boxed_2806_ = lean_unbox(v_usedLetOnly_2795_);
v_skipConstInApp_boxed_2807_ = lean_unbox(v_skipConstInApp_2796_);
v_skipInstances_boxed_2808_ = lean_unbox(v_skipInstances_2797_);
v_res_2809_ = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitForall___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1_spec__1_spec__6___lam__0(v_fvars_2792_, v_pre_2793_, v_post_2794_, v_usedLetOnly_boxed_2806_, v_skipConstInApp_boxed_2807_, v_skipInstances_boxed_2808_, v_body_2798_, v_x_2799_, v___y_2800_, v___y_2801_, v___y_2802_, v___y_2803_, v___y_2804_);
lean_dec(v___y_2804_);
lean_dec_ref(v___y_2803_);
lean_dec(v___y_2802_);
lean_dec_ref(v___y_2801_);
lean_dec(v___y_2800_);
return v_res_2809_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLambda___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1_spec__1_spec__7___lam__0(lean_object* v_fvars_2813_, lean_object* v_pre_2814_, lean_object* v_post_2815_, uint8_t v_usedLetOnly_2816_, uint8_t v_skipConstInApp_2817_, uint8_t v_skipInstances_2818_, lean_object* v_body_2819_, lean_object* v_x_2820_, lean_object* v___y_2821_, lean_object* v___y_2822_, lean_object* v___y_2823_, lean_object* v___y_2824_, lean_object* v___y_2825_){
_start:
{
lean_object* v___x_2827_; lean_object* v___x_2828_; 
v___x_2827_ = lean_array_push(v_fvars_2813_, v_x_2820_);
v___x_2828_ = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLambda___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1_spec__1_spec__7(v_pre_2814_, v_post_2815_, v_usedLetOnly_2816_, v_skipConstInApp_2817_, v_skipInstances_2818_, v___x_2827_, v_body_2819_, v___y_2821_, v___y_2822_, v___y_2823_, v___y_2824_, v___y_2825_);
return v___x_2828_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLambda___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1_spec__1_spec__7___lam__0___boxed(lean_object* v_fvars_2829_, lean_object* v_pre_2830_, lean_object* v_post_2831_, lean_object* v_usedLetOnly_2832_, lean_object* v_skipConstInApp_2833_, lean_object* v_skipInstances_2834_, lean_object* v_body_2835_, lean_object* v_x_2836_, lean_object* v___y_2837_, lean_object* v___y_2838_, lean_object* v___y_2839_, lean_object* v___y_2840_, lean_object* v___y_2841_, lean_object* v___y_2842_){
_start:
{
uint8_t v_usedLetOnly_boxed_2843_; uint8_t v_skipConstInApp_boxed_2844_; uint8_t v_skipInstances_boxed_2845_; lean_object* v_res_2846_; 
v_usedLetOnly_boxed_2843_ = lean_unbox(v_usedLetOnly_2832_);
v_skipConstInApp_boxed_2844_ = lean_unbox(v_skipConstInApp_2833_);
v_skipInstances_boxed_2845_ = lean_unbox(v_skipInstances_2834_);
v_res_2846_ = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLambda___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1_spec__1_spec__7___lam__0(v_fvars_2829_, v_pre_2830_, v_post_2831_, v_usedLetOnly_boxed_2843_, v_skipConstInApp_boxed_2844_, v_skipInstances_boxed_2845_, v_body_2835_, v_x_2836_, v___y_2837_, v___y_2838_, v___y_2839_, v___y_2840_, v___y_2841_);
lean_dec(v___y_2841_);
lean_dec_ref(v___y_2840_);
lean_dec(v___y_2839_);
lean_dec_ref(v___y_2838_);
lean_dec(v___y_2837_);
return v_res_2846_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitPost___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1_spec__1_spec__3(lean_object* v_pre_2847_, lean_object* v_post_2848_, uint8_t v_usedLetOnly_2849_, uint8_t v_skipConstInApp_2850_, uint8_t v_skipInstances_2851_, lean_object* v_e_2852_, lean_object* v_a_2853_, lean_object* v___y_2854_, lean_object* v___y_2855_, lean_object* v___y_2856_, lean_object* v___y_2857_){
_start:
{
lean_object* v___x_2859_; 
lean_inc_ref(v_post_2848_);
lean_inc(v___y_2857_);
lean_inc_ref(v___y_2856_);
lean_inc(v___y_2855_);
lean_inc_ref(v___y_2854_);
lean_inc_ref(v_e_2852_);
v___x_2859_ = lean_apply_6(v_post_2848_, v_e_2852_, v___y_2854_, v___y_2855_, v___y_2856_, v___y_2857_, lean_box(0));
if (lean_obj_tag(v___x_2859_) == 0)
{
lean_object* v_a_2860_; lean_object* v___x_2862_; uint8_t v_isShared_2863_; uint8_t v_isSharedCheck_2878_; 
v_a_2860_ = lean_ctor_get(v___x_2859_, 0);
v_isSharedCheck_2878_ = !lean_is_exclusive(v___x_2859_);
if (v_isSharedCheck_2878_ == 0)
{
v___x_2862_ = v___x_2859_;
v_isShared_2863_ = v_isSharedCheck_2878_;
goto v_resetjp_2861_;
}
else
{
lean_inc(v_a_2860_);
lean_dec(v___x_2859_);
v___x_2862_ = lean_box(0);
v_isShared_2863_ = v_isSharedCheck_2878_;
goto v_resetjp_2861_;
}
v_resetjp_2861_:
{
switch(lean_obj_tag(v_a_2860_))
{
case 0:
{
lean_object* v_e_2864_; lean_object* v___x_2866_; 
lean_dec_ref(v_e_2852_);
lean_dec_ref(v_post_2848_);
lean_dec_ref(v_pre_2847_);
v_e_2864_ = lean_ctor_get(v_a_2860_, 0);
lean_inc_ref(v_e_2864_);
lean_dec_ref_known(v_a_2860_, 1);
if (v_isShared_2863_ == 0)
{
lean_ctor_set(v___x_2862_, 0, v_e_2864_);
v___x_2866_ = v___x_2862_;
goto v_reusejp_2865_;
}
else
{
lean_object* v_reuseFailAlloc_2867_; 
v_reuseFailAlloc_2867_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2867_, 0, v_e_2864_);
v___x_2866_ = v_reuseFailAlloc_2867_;
goto v_reusejp_2865_;
}
v_reusejp_2865_:
{
return v___x_2866_;
}
}
case 1:
{
lean_object* v_e_2868_; lean_object* v___x_2869_; 
lean_del_object(v___x_2862_);
lean_dec_ref(v_e_2852_);
v_e_2868_ = lean_ctor_get(v_a_2860_, 0);
lean_inc_ref(v_e_2868_);
lean_dec_ref_known(v_a_2860_, 1);
v___x_2869_ = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1_spec__1(v_pre_2847_, v_post_2848_, v_usedLetOnly_2849_, v_skipConstInApp_2850_, v_skipInstances_2851_, v_e_2868_, v_a_2853_, v___y_2854_, v___y_2855_, v___y_2856_, v___y_2857_);
return v___x_2869_;
}
default: 
{
lean_object* v_e_x3f_2870_; 
lean_dec_ref(v_post_2848_);
lean_dec_ref(v_pre_2847_);
v_e_x3f_2870_ = lean_ctor_get(v_a_2860_, 0);
lean_inc(v_e_x3f_2870_);
lean_dec_ref_known(v_a_2860_, 1);
if (lean_obj_tag(v_e_x3f_2870_) == 0)
{
lean_object* v___x_2872_; 
if (v_isShared_2863_ == 0)
{
lean_ctor_set(v___x_2862_, 0, v_e_2852_);
v___x_2872_ = v___x_2862_;
goto v_reusejp_2871_;
}
else
{
lean_object* v_reuseFailAlloc_2873_; 
v_reuseFailAlloc_2873_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2873_, 0, v_e_2852_);
v___x_2872_ = v_reuseFailAlloc_2873_;
goto v_reusejp_2871_;
}
v_reusejp_2871_:
{
return v___x_2872_;
}
}
else
{
lean_object* v_val_2874_; lean_object* v___x_2876_; 
lean_dec_ref(v_e_2852_);
v_val_2874_ = lean_ctor_get(v_e_x3f_2870_, 0);
lean_inc(v_val_2874_);
lean_dec_ref_known(v_e_x3f_2870_, 1);
if (v_isShared_2863_ == 0)
{
lean_ctor_set(v___x_2862_, 0, v_val_2874_);
v___x_2876_ = v___x_2862_;
goto v_reusejp_2875_;
}
else
{
lean_object* v_reuseFailAlloc_2877_; 
v_reuseFailAlloc_2877_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2877_, 0, v_val_2874_);
v___x_2876_ = v_reuseFailAlloc_2877_;
goto v_reusejp_2875_;
}
v_reusejp_2875_:
{
return v___x_2876_;
}
}
}
}
}
}
else
{
lean_object* v_a_2879_; lean_object* v___x_2881_; uint8_t v_isShared_2882_; uint8_t v_isSharedCheck_2886_; 
lean_dec_ref(v_e_2852_);
lean_dec_ref(v_post_2848_);
lean_dec_ref(v_pre_2847_);
v_a_2879_ = lean_ctor_get(v___x_2859_, 0);
v_isSharedCheck_2886_ = !lean_is_exclusive(v___x_2859_);
if (v_isSharedCheck_2886_ == 0)
{
v___x_2881_ = v___x_2859_;
v_isShared_2882_ = v_isSharedCheck_2886_;
goto v_resetjp_2880_;
}
else
{
lean_inc(v_a_2879_);
lean_dec(v___x_2859_);
v___x_2881_ = lean_box(0);
v_isShared_2882_ = v_isSharedCheck_2886_;
goto v_resetjp_2880_;
}
v_resetjp_2880_:
{
lean_object* v___x_2884_; 
if (v_isShared_2882_ == 0)
{
v___x_2884_ = v___x_2881_;
goto v_reusejp_2883_;
}
else
{
lean_object* v_reuseFailAlloc_2885_; 
v_reuseFailAlloc_2885_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2885_, 0, v_a_2879_);
v___x_2884_ = v_reuseFailAlloc_2885_;
goto v_reusejp_2883_;
}
v_reusejp_2883_:
{
return v___x_2884_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLambda___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1_spec__1_spec__7(lean_object* v_pre_2887_, lean_object* v_post_2888_, uint8_t v_usedLetOnly_2889_, uint8_t v_skipConstInApp_2890_, uint8_t v_skipInstances_2891_, lean_object* v_fvars_2892_, lean_object* v_e_2893_, lean_object* v_a_2894_, lean_object* v___y_2895_, lean_object* v___y_2896_, lean_object* v___y_2897_, lean_object* v___y_2898_){
_start:
{
if (lean_obj_tag(v_e_2893_) == 6)
{
lean_object* v_binderName_2900_; lean_object* v_binderType_2901_; lean_object* v_body_2902_; uint8_t v_binderInfo_2903_; lean_object* v___x_2904_; lean_object* v___x_2905_; lean_object* v___x_2906_; lean_object* v___f_2907_; lean_object* v___x_2908_; lean_object* v___x_2909_; 
v_binderName_2900_ = lean_ctor_get(v_e_2893_, 0);
lean_inc(v_binderName_2900_);
v_binderType_2901_ = lean_ctor_get(v_e_2893_, 1);
lean_inc_ref(v_binderType_2901_);
v_body_2902_ = lean_ctor_get(v_e_2893_, 2);
lean_inc_ref(v_body_2902_);
v_binderInfo_2903_ = lean_ctor_get_uint8(v_e_2893_, sizeof(void*)*3 + 8);
lean_dec_ref_known(v_e_2893_, 3);
v___x_2904_ = lean_box(v_usedLetOnly_2889_);
v___x_2905_ = lean_box(v_skipConstInApp_2890_);
v___x_2906_ = lean_box(v_skipInstances_2891_);
lean_inc_ref(v_post_2888_);
lean_inc_ref(v_pre_2887_);
lean_inc_ref(v_fvars_2892_);
v___f_2907_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLambda___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1_spec__1_spec__7___lam__0___boxed), 14, 7);
lean_closure_set(v___f_2907_, 0, v_fvars_2892_);
lean_closure_set(v___f_2907_, 1, v_pre_2887_);
lean_closure_set(v___f_2907_, 2, v_post_2888_);
lean_closure_set(v___f_2907_, 3, v___x_2904_);
lean_closure_set(v___f_2907_, 4, v___x_2905_);
lean_closure_set(v___f_2907_, 5, v___x_2906_);
lean_closure_set(v___f_2907_, 6, v_body_2902_);
v___x_2908_ = lean_expr_instantiate_rev(v_binderType_2901_, v_fvars_2892_);
lean_dec_ref(v_fvars_2892_);
lean_dec_ref(v_binderType_2901_);
v___x_2909_ = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1_spec__1(v_pre_2887_, v_post_2888_, v_usedLetOnly_2889_, v_skipConstInApp_2890_, v_skipInstances_2891_, v___x_2908_, v_a_2894_, v___y_2895_, v___y_2896_, v___y_2897_, v___y_2898_);
if (lean_obj_tag(v___x_2909_) == 0)
{
lean_object* v_a_2910_; uint8_t v___x_2911_; lean_object* v___x_2912_; 
v_a_2910_ = lean_ctor_get(v___x_2909_, 0);
lean_inc(v_a_2910_);
lean_dec_ref_known(v___x_2909_, 1);
v___x_2911_ = 0;
v___x_2912_ = l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitForall___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1_spec__1_spec__6_spec__8___redArg(v_binderName_2900_, v_binderInfo_2903_, v_a_2910_, v___f_2907_, v___x_2911_, v_a_2894_, v___y_2895_, v___y_2896_, v___y_2897_, v___y_2898_);
return v___x_2912_;
}
else
{
lean_dec_ref(v___f_2907_);
lean_dec(v_binderName_2900_);
return v___x_2909_;
}
}
else
{
lean_object* v___x_2913_; lean_object* v___x_2914_; 
v___x_2913_ = lean_expr_instantiate_rev(v_e_2893_, v_fvars_2892_);
lean_dec_ref(v_e_2893_);
lean_inc_ref(v_post_2888_);
lean_inc_ref(v_pre_2887_);
v___x_2914_ = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1_spec__1(v_pre_2887_, v_post_2888_, v_usedLetOnly_2889_, v_skipConstInApp_2890_, v_skipInstances_2891_, v___x_2913_, v_a_2894_, v___y_2895_, v___y_2896_, v___y_2897_, v___y_2898_);
if (lean_obj_tag(v___x_2914_) == 0)
{
lean_object* v_a_2915_; uint8_t v___x_2916_; uint8_t v___x_2917_; uint8_t v___x_2918_; lean_object* v___x_2919_; 
v_a_2915_ = lean_ctor_get(v___x_2914_, 0);
lean_inc(v_a_2915_);
lean_dec_ref_known(v___x_2914_, 1);
v___x_2916_ = 0;
v___x_2917_ = 1;
v___x_2918_ = 1;
v___x_2919_ = l_Lean_Meta_mkLambdaFVars(v_fvars_2892_, v_a_2915_, v___x_2916_, v_usedLetOnly_2889_, v___x_2916_, v___x_2917_, v___x_2918_, v___y_2895_, v___y_2896_, v___y_2897_, v___y_2898_);
lean_dec_ref(v_fvars_2892_);
if (lean_obj_tag(v___x_2919_) == 0)
{
lean_object* v_a_2920_; lean_object* v___x_2921_; 
v_a_2920_ = lean_ctor_get(v___x_2919_, 0);
lean_inc(v_a_2920_);
lean_dec_ref_known(v___x_2919_, 1);
v___x_2921_ = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitPost___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1_spec__1_spec__3(v_pre_2887_, v_post_2888_, v_usedLetOnly_2889_, v_skipConstInApp_2890_, v_skipInstances_2891_, v_a_2920_, v_a_2894_, v___y_2895_, v___y_2896_, v___y_2897_, v___y_2898_);
return v___x_2921_;
}
else
{
lean_dec_ref(v_post_2888_);
lean_dec_ref(v_pre_2887_);
return v___x_2919_;
}
}
else
{
lean_dec_ref(v_fvars_2892_);
lean_dec_ref(v_post_2888_);
lean_dec_ref(v_pre_2887_);
return v___x_2914_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLet___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1_spec__1_spec__8___lam__0(lean_object* v_fvars_2922_, lean_object* v_pre_2923_, lean_object* v_post_2924_, uint8_t v_usedLetOnly_2925_, uint8_t v_skipConstInApp_2926_, uint8_t v_skipInstances_2927_, lean_object* v_body_2928_, lean_object* v_x_2929_, lean_object* v___y_2930_, lean_object* v___y_2931_, lean_object* v___y_2932_, lean_object* v___y_2933_, lean_object* v___y_2934_){
_start:
{
lean_object* v___x_2936_; lean_object* v___x_2937_; 
v___x_2936_ = lean_array_push(v_fvars_2922_, v_x_2929_);
v___x_2937_ = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLet___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1_spec__1_spec__8(v_pre_2923_, v_post_2924_, v_usedLetOnly_2925_, v_skipConstInApp_2926_, v_skipInstances_2927_, v___x_2936_, v_body_2928_, v___y_2930_, v___y_2931_, v___y_2932_, v___y_2933_, v___y_2934_);
return v___x_2937_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLet___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1_spec__1_spec__8___lam__0___boxed(lean_object* v_fvars_2938_, lean_object* v_pre_2939_, lean_object* v_post_2940_, lean_object* v_usedLetOnly_2941_, lean_object* v_skipConstInApp_2942_, lean_object* v_skipInstances_2943_, lean_object* v_body_2944_, lean_object* v_x_2945_, lean_object* v___y_2946_, lean_object* v___y_2947_, lean_object* v___y_2948_, lean_object* v___y_2949_, lean_object* v___y_2950_, lean_object* v___y_2951_){
_start:
{
uint8_t v_usedLetOnly_boxed_2952_; uint8_t v_skipConstInApp_boxed_2953_; uint8_t v_skipInstances_boxed_2954_; lean_object* v_res_2955_; 
v_usedLetOnly_boxed_2952_ = lean_unbox(v_usedLetOnly_2941_);
v_skipConstInApp_boxed_2953_ = lean_unbox(v_skipConstInApp_2942_);
v_skipInstances_boxed_2954_ = lean_unbox(v_skipInstances_2943_);
v_res_2955_ = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLet___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1_spec__1_spec__8___lam__0(v_fvars_2938_, v_pre_2939_, v_post_2940_, v_usedLetOnly_boxed_2952_, v_skipConstInApp_boxed_2953_, v_skipInstances_boxed_2954_, v_body_2944_, v_x_2945_, v___y_2946_, v___y_2947_, v___y_2948_, v___y_2949_, v___y_2950_);
lean_dec(v___y_2950_);
lean_dec_ref(v___y_2949_);
lean_dec(v___y_2948_);
lean_dec_ref(v___y_2947_);
lean_dec(v___y_2946_);
return v_res_2955_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLet___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1_spec__1_spec__8(lean_object* v_pre_2956_, lean_object* v_post_2957_, uint8_t v_usedLetOnly_2958_, uint8_t v_skipConstInApp_2959_, uint8_t v_skipInstances_2960_, lean_object* v_fvars_2961_, lean_object* v_e_2962_, lean_object* v_a_2963_, lean_object* v___y_2964_, lean_object* v___y_2965_, lean_object* v___y_2966_, lean_object* v___y_2967_){
_start:
{
if (lean_obj_tag(v_e_2962_) == 8)
{
lean_object* v_declName_2969_; lean_object* v_type_2970_; lean_object* v_value_2971_; lean_object* v_body_2972_; uint8_t v_nondep_2973_; lean_object* v___x_2974_; lean_object* v___x_2975_; lean_object* v___x_2976_; lean_object* v___f_2977_; lean_object* v___x_2978_; lean_object* v___x_2979_; 
v_declName_2969_ = lean_ctor_get(v_e_2962_, 0);
lean_inc(v_declName_2969_);
v_type_2970_ = lean_ctor_get(v_e_2962_, 1);
lean_inc_ref(v_type_2970_);
v_value_2971_ = lean_ctor_get(v_e_2962_, 2);
lean_inc_ref(v_value_2971_);
v_body_2972_ = lean_ctor_get(v_e_2962_, 3);
lean_inc_ref(v_body_2972_);
v_nondep_2973_ = lean_ctor_get_uint8(v_e_2962_, sizeof(void*)*4 + 8);
lean_dec_ref_known(v_e_2962_, 4);
v___x_2974_ = lean_box(v_usedLetOnly_2958_);
v___x_2975_ = lean_box(v_skipConstInApp_2959_);
v___x_2976_ = lean_box(v_skipInstances_2960_);
lean_inc_ref_n(v_post_2957_, 2);
lean_inc_ref_n(v_pre_2956_, 2);
lean_inc_ref(v_fvars_2961_);
v___f_2977_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLet___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1_spec__1_spec__8___lam__0___boxed), 14, 7);
lean_closure_set(v___f_2977_, 0, v_fvars_2961_);
lean_closure_set(v___f_2977_, 1, v_pre_2956_);
lean_closure_set(v___f_2977_, 2, v_post_2957_);
lean_closure_set(v___f_2977_, 3, v___x_2974_);
lean_closure_set(v___f_2977_, 4, v___x_2975_);
lean_closure_set(v___f_2977_, 5, v___x_2976_);
lean_closure_set(v___f_2977_, 6, v_body_2972_);
v___x_2978_ = lean_expr_instantiate_rev(v_type_2970_, v_fvars_2961_);
lean_dec_ref(v_type_2970_);
v___x_2979_ = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1_spec__1(v_pre_2956_, v_post_2957_, v_usedLetOnly_2958_, v_skipConstInApp_2959_, v_skipInstances_2960_, v___x_2978_, v_a_2963_, v___y_2964_, v___y_2965_, v___y_2966_, v___y_2967_);
if (lean_obj_tag(v___x_2979_) == 0)
{
lean_object* v_a_2980_; lean_object* v___x_2981_; lean_object* v___x_2982_; 
v_a_2980_ = lean_ctor_get(v___x_2979_, 0);
lean_inc(v_a_2980_);
lean_dec_ref_known(v___x_2979_, 1);
v___x_2981_ = lean_expr_instantiate_rev(v_value_2971_, v_fvars_2961_);
lean_dec_ref(v_fvars_2961_);
lean_dec_ref(v_value_2971_);
v___x_2982_ = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1_spec__1(v_pre_2956_, v_post_2957_, v_usedLetOnly_2958_, v_skipConstInApp_2959_, v_skipInstances_2960_, v___x_2981_, v_a_2963_, v___y_2964_, v___y_2965_, v___y_2966_, v___y_2967_);
if (lean_obj_tag(v___x_2982_) == 0)
{
lean_object* v_a_2983_; uint8_t v___x_2984_; lean_object* v___x_2985_; 
v_a_2983_ = lean_ctor_get(v___x_2982_, 0);
lean_inc(v_a_2983_);
lean_dec_ref_known(v___x_2982_, 1);
v___x_2984_ = 0;
v___x_2985_ = l_Lean_Meta_withLetDecl___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLet___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1_spec__1_spec__8_spec__11___redArg(v_declName_2969_, v_a_2980_, v_a_2983_, v___f_2977_, v_nondep_2973_, v___x_2984_, v_a_2963_, v___y_2964_, v___y_2965_, v___y_2966_, v___y_2967_);
return v___x_2985_;
}
else
{
lean_dec(v_a_2980_);
lean_dec_ref(v___f_2977_);
lean_dec(v_declName_2969_);
return v___x_2982_;
}
}
else
{
lean_dec_ref(v___f_2977_);
lean_dec_ref(v_value_2971_);
lean_dec(v_declName_2969_);
lean_dec_ref(v_fvars_2961_);
lean_dec_ref(v_post_2957_);
lean_dec_ref(v_pre_2956_);
return v___x_2979_;
}
}
else
{
lean_object* v___x_2986_; lean_object* v___x_2987_; 
v___x_2986_ = lean_expr_instantiate_rev(v_e_2962_, v_fvars_2961_);
lean_dec_ref(v_e_2962_);
lean_inc_ref(v_post_2957_);
lean_inc_ref(v_pre_2956_);
v___x_2987_ = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1_spec__1(v_pre_2956_, v_post_2957_, v_usedLetOnly_2958_, v_skipConstInApp_2959_, v_skipInstances_2960_, v___x_2986_, v_a_2963_, v___y_2964_, v___y_2965_, v___y_2966_, v___y_2967_);
if (lean_obj_tag(v___x_2987_) == 0)
{
lean_object* v_a_2988_; uint8_t v___x_2989_; uint8_t v___x_2990_; lean_object* v___x_2991_; 
v_a_2988_ = lean_ctor_get(v___x_2987_, 0);
lean_inc(v_a_2988_);
lean_dec_ref_known(v___x_2987_, 1);
v___x_2989_ = 0;
v___x_2990_ = 1;
v___x_2991_ = l_Lean_Meta_mkLetFVars(v_fvars_2961_, v_a_2988_, v_usedLetOnly_2958_, v___x_2989_, v___x_2990_, v___y_2964_, v___y_2965_, v___y_2966_, v___y_2967_);
lean_dec_ref(v_fvars_2961_);
if (lean_obj_tag(v___x_2991_) == 0)
{
lean_object* v_a_2992_; lean_object* v___x_2993_; 
v_a_2992_ = lean_ctor_get(v___x_2991_, 0);
lean_inc(v_a_2992_);
lean_dec_ref_known(v___x_2991_, 1);
v___x_2993_ = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitPost___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1_spec__1_spec__3(v_pre_2956_, v_post_2957_, v_usedLetOnly_2958_, v_skipConstInApp_2959_, v_skipInstances_2960_, v_a_2992_, v_a_2963_, v___y_2964_, v___y_2965_, v___y_2966_, v___y_2967_);
return v___x_2993_;
}
else
{
lean_dec_ref(v_post_2957_);
lean_dec_ref(v_pre_2956_);
return v___x_2991_;
}
}
else
{
lean_dec_ref(v_fvars_2961_);
lean_dec_ref(v_post_2957_);
lean_dec_ref(v_pre_2956_);
return v___x_2987_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1_spec__1_spec__2(lean_object* v_pre_2994_, lean_object* v_post_2995_, uint8_t v_usedLetOnly_2996_, uint8_t v_skipConstInApp_2997_, uint8_t v_skipInstances_2998_, size_t v_sz_2999_, size_t v_i_3000_, lean_object* v_bs_3001_, lean_object* v___y_3002_, lean_object* v___y_3003_, lean_object* v___y_3004_, lean_object* v___y_3005_, lean_object* v___y_3006_){
_start:
{
uint8_t v___x_3008_; 
v___x_3008_ = lean_usize_dec_lt(v_i_3000_, v_sz_2999_);
if (v___x_3008_ == 0)
{
lean_object* v___x_3009_; 
lean_dec_ref(v_post_2995_);
lean_dec_ref(v_pre_2994_);
v___x_3009_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3009_, 0, v_bs_3001_);
return v___x_3009_;
}
else
{
lean_object* v_v_3010_; lean_object* v___x_3011_; lean_object* v_bs_x27_3012_; lean_object* v___x_3013_; 
v_v_3010_ = lean_array_uget(v_bs_3001_, v_i_3000_);
v___x_3011_ = lean_unsigned_to_nat(0u);
v_bs_x27_3012_ = lean_array_uset(v_bs_3001_, v_i_3000_, v___x_3011_);
lean_inc_ref(v_post_2995_);
lean_inc_ref(v_pre_2994_);
v___x_3013_ = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1_spec__1(v_pre_2994_, v_post_2995_, v_usedLetOnly_2996_, v_skipConstInApp_2997_, v_skipInstances_2998_, v_v_3010_, v___y_3002_, v___y_3003_, v___y_3004_, v___y_3005_, v___y_3006_);
if (lean_obj_tag(v___x_3013_) == 0)
{
lean_object* v_a_3014_; size_t v___x_3015_; size_t v___x_3016_; lean_object* v___x_3017_; 
v_a_3014_ = lean_ctor_get(v___x_3013_, 0);
lean_inc(v_a_3014_);
lean_dec_ref_known(v___x_3013_, 1);
v___x_3015_ = ((size_t)1ULL);
v___x_3016_ = lean_usize_add(v_i_3000_, v___x_3015_);
v___x_3017_ = lean_array_uset(v_bs_x27_3012_, v_i_3000_, v_a_3014_);
v_i_3000_ = v___x_3016_;
v_bs_3001_ = v___x_3017_;
goto _start;
}
else
{
lean_object* v_a_3019_; lean_object* v___x_3021_; uint8_t v_isShared_3022_; uint8_t v_isSharedCheck_3026_; 
lean_dec_ref(v_bs_x27_3012_);
lean_dec_ref(v_post_2995_);
lean_dec_ref(v_pre_2994_);
v_a_3019_ = lean_ctor_get(v___x_3013_, 0);
v_isSharedCheck_3026_ = !lean_is_exclusive(v___x_3013_);
if (v_isSharedCheck_3026_ == 0)
{
v___x_3021_ = v___x_3013_;
v_isShared_3022_ = v_isSharedCheck_3026_;
goto v_resetjp_3020_;
}
else
{
lean_inc(v_a_3019_);
lean_dec(v___x_3013_);
v___x_3021_ = lean_box(0);
v_isShared_3022_ = v_isSharedCheck_3026_;
goto v_resetjp_3020_;
}
v_resetjp_3020_:
{
lean_object* v___x_3024_; 
if (v_isShared_3022_ == 0)
{
v___x_3024_ = v___x_3021_;
goto v_reusejp_3023_;
}
else
{
lean_object* v_reuseFailAlloc_3025_; 
v_reuseFailAlloc_3025_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3025_, 0, v_a_3019_);
v___x_3024_ = v_reuseFailAlloc_3025_;
goto v_reusejp_3023_;
}
v_reusejp_3023_:
{
return v___x_3024_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1_spec__1_spec__4___redArg___lam__0(lean_object* v_pre_3027_, lean_object* v_post_3028_, uint8_t v_usedLetOnly_3029_, uint8_t v_skipConstInApp_3030_, uint8_t v_skipInstances_3031_, lean_object* v___x_3032_, lean_object* v___y_3033_, lean_object* v_b_3034_, lean_object* v_a_3035_, lean_object* v___y_3036_, lean_object* v___y_3037_, lean_object* v___y_3038_, lean_object* v___y_3039_){
_start:
{
lean_object* v___x_3041_; 
v___x_3041_ = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1_spec__1(v_pre_3027_, v_post_3028_, v_usedLetOnly_3029_, v_skipConstInApp_3030_, v_skipInstances_3031_, v___x_3032_, v___y_3033_, v___y_3036_, v___y_3037_, v___y_3038_, v___y_3039_);
if (lean_obj_tag(v___x_3041_) == 0)
{
lean_object* v_a_3042_; lean_object* v___x_3044_; uint8_t v_isShared_3045_; uint8_t v_isSharedCheck_3051_; 
v_a_3042_ = lean_ctor_get(v___x_3041_, 0);
v_isSharedCheck_3051_ = !lean_is_exclusive(v___x_3041_);
if (v_isSharedCheck_3051_ == 0)
{
v___x_3044_ = v___x_3041_;
v_isShared_3045_ = v_isSharedCheck_3051_;
goto v_resetjp_3043_;
}
else
{
lean_inc(v_a_3042_);
lean_dec(v___x_3041_);
v___x_3044_ = lean_box(0);
v_isShared_3045_ = v_isSharedCheck_3051_;
goto v_resetjp_3043_;
}
v_resetjp_3043_:
{
lean_object* v___x_3046_; lean_object* v___x_3047_; lean_object* v___x_3049_; 
v___x_3046_ = lean_array_fset(v_b_3034_, v_a_3035_, v_a_3042_);
v___x_3047_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3047_, 0, v___x_3046_);
if (v_isShared_3045_ == 0)
{
lean_ctor_set(v___x_3044_, 0, v___x_3047_);
v___x_3049_ = v___x_3044_;
goto v_reusejp_3048_;
}
else
{
lean_object* v_reuseFailAlloc_3050_; 
v_reuseFailAlloc_3050_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3050_, 0, v___x_3047_);
v___x_3049_ = v_reuseFailAlloc_3050_;
goto v_reusejp_3048_;
}
v_reusejp_3048_:
{
return v___x_3049_;
}
}
}
else
{
lean_object* v_a_3052_; lean_object* v___x_3054_; uint8_t v_isShared_3055_; uint8_t v_isSharedCheck_3059_; 
lean_dec_ref(v_b_3034_);
v_a_3052_ = lean_ctor_get(v___x_3041_, 0);
v_isSharedCheck_3059_ = !lean_is_exclusive(v___x_3041_);
if (v_isSharedCheck_3059_ == 0)
{
v___x_3054_ = v___x_3041_;
v_isShared_3055_ = v_isSharedCheck_3059_;
goto v_resetjp_3053_;
}
else
{
lean_inc(v_a_3052_);
lean_dec(v___x_3041_);
v___x_3054_ = lean_box(0);
v_isShared_3055_ = v_isSharedCheck_3059_;
goto v_resetjp_3053_;
}
v_resetjp_3053_:
{
lean_object* v___x_3057_; 
if (v_isShared_3055_ == 0)
{
v___x_3057_ = v___x_3054_;
goto v_reusejp_3056_;
}
else
{
lean_object* v_reuseFailAlloc_3058_; 
v_reuseFailAlloc_3058_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3058_, 0, v_a_3052_);
v___x_3057_ = v_reuseFailAlloc_3058_;
goto v_reusejp_3056_;
}
v_reusejp_3056_:
{
return v___x_3057_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1_spec__1_spec__4___redArg___lam__0___boxed(lean_object* v_pre_3060_, lean_object* v_post_3061_, lean_object* v_usedLetOnly_3062_, lean_object* v_skipConstInApp_3063_, lean_object* v_skipInstances_3064_, lean_object* v___x_3065_, lean_object* v___y_3066_, lean_object* v_b_3067_, lean_object* v_a_3068_, lean_object* v___y_3069_, lean_object* v___y_3070_, lean_object* v___y_3071_, lean_object* v___y_3072_, lean_object* v___y_3073_){
_start:
{
uint8_t v_usedLetOnly_boxed_3074_; uint8_t v_skipConstInApp_boxed_3075_; uint8_t v_skipInstances_boxed_3076_; lean_object* v_res_3077_; 
v_usedLetOnly_boxed_3074_ = lean_unbox(v_usedLetOnly_3062_);
v_skipConstInApp_boxed_3075_ = lean_unbox(v_skipConstInApp_3063_);
v_skipInstances_boxed_3076_ = lean_unbox(v_skipInstances_3064_);
v_res_3077_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1_spec__1_spec__4___redArg___lam__0(v_pre_3060_, v_post_3061_, v_usedLetOnly_boxed_3074_, v_skipConstInApp_boxed_3075_, v_skipInstances_boxed_3076_, v___x_3065_, v___y_3066_, v_b_3067_, v_a_3068_, v___y_3069_, v___y_3070_, v___y_3071_, v___y_3072_);
lean_dec(v___y_3072_);
lean_dec_ref(v___y_3071_);
lean_dec(v___y_3070_);
lean_dec_ref(v___y_3069_);
lean_dec(v_a_3068_);
lean_dec(v___y_3066_);
return v_res_3077_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1_spec__1_spec__4___redArg(lean_object* v_upperBound_3078_, lean_object* v___x_3079_, lean_object* v_pre_3080_, lean_object* v_post_3081_, uint8_t v_usedLetOnly_3082_, uint8_t v_skipConstInApp_3083_, uint8_t v_skipInstances_3084_, lean_object* v_a_3085_, lean_object* v_b_3086_, lean_object* v___y_3087_, lean_object* v___y_3088_, lean_object* v___y_3089_, lean_object* v___y_3090_, lean_object* v___y_3091_){
_start:
{
lean_object* v___y_3094_; uint8_t v___x_3117_; 
v___x_3117_ = lean_nat_dec_lt(v_a_3085_, v_upperBound_3078_);
if (v___x_3117_ == 0)
{
lean_object* v___x_3118_; 
lean_dec(v_a_3085_);
lean_dec_ref(v_post_3081_);
lean_dec_ref(v_pre_3080_);
v___x_3118_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3118_, 0, v_b_3086_);
return v___x_3118_;
}
else
{
lean_object* v___x_3119_; lean_object* v___x_3120_; uint8_t v___x_3121_; 
v___x_3119_ = lean_array_fget_borrowed(v_b_3086_, v_a_3085_);
v___x_3120_ = lean_array_get_size(v___x_3079_);
v___x_3121_ = lean_nat_dec_lt(v_a_3085_, v___x_3120_);
if (v___x_3121_ == 0)
{
lean_object* v___x_3122_; lean_object* v___x_3123_; lean_object* v___x_3124_; lean_object* v___f_3125_; 
lean_inc(v___x_3119_);
v___x_3122_ = lean_box(v_usedLetOnly_3082_);
v___x_3123_ = lean_box(v_skipConstInApp_3083_);
v___x_3124_ = lean_box(v_skipInstances_3084_);
lean_inc(v_a_3085_);
lean_inc(v___y_3087_);
lean_inc_ref(v_post_3081_);
lean_inc_ref(v_pre_3080_);
v___f_3125_ = lean_alloc_closure((void*)(l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1_spec__1_spec__4___redArg___lam__0___boxed), 14, 9);
lean_closure_set(v___f_3125_, 0, v_pre_3080_);
lean_closure_set(v___f_3125_, 1, v_post_3081_);
lean_closure_set(v___f_3125_, 2, v___x_3122_);
lean_closure_set(v___f_3125_, 3, v___x_3123_);
lean_closure_set(v___f_3125_, 4, v___x_3124_);
lean_closure_set(v___f_3125_, 5, v___x_3119_);
lean_closure_set(v___f_3125_, 6, v___y_3087_);
lean_closure_set(v___f_3125_, 7, v_b_3086_);
lean_closure_set(v___f_3125_, 8, v_a_3085_);
v___y_3094_ = v___f_3125_;
goto v___jp_3093_;
}
else
{
lean_object* v___x_3126_; uint8_t v_isInstance_3127_; 
v___x_3126_ = lean_array_fget_borrowed(v___x_3079_, v_a_3085_);
v_isInstance_3127_ = lean_ctor_get_uint8(v___x_3126_, sizeof(void*)*1 + 4);
if (v_isInstance_3127_ == 0)
{
lean_object* v___x_3128_; lean_object* v___x_3129_; lean_object* v___x_3130_; lean_object* v___f_3131_; 
lean_inc(v___x_3119_);
v___x_3128_ = lean_box(v_usedLetOnly_3082_);
v___x_3129_ = lean_box(v_skipConstInApp_3083_);
v___x_3130_ = lean_box(v_skipInstances_3084_);
lean_inc(v_a_3085_);
lean_inc(v___y_3087_);
lean_inc_ref(v_post_3081_);
lean_inc_ref(v_pre_3080_);
v___f_3131_ = lean_alloc_closure((void*)(l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1_spec__1_spec__4___redArg___lam__0___boxed), 14, 9);
lean_closure_set(v___f_3131_, 0, v_pre_3080_);
lean_closure_set(v___f_3131_, 1, v_post_3081_);
lean_closure_set(v___f_3131_, 2, v___x_3128_);
lean_closure_set(v___f_3131_, 3, v___x_3129_);
lean_closure_set(v___f_3131_, 4, v___x_3130_);
lean_closure_set(v___f_3131_, 5, v___x_3119_);
lean_closure_set(v___f_3131_, 6, v___y_3087_);
lean_closure_set(v___f_3131_, 7, v_b_3086_);
lean_closure_set(v___f_3131_, 8, v_a_3085_);
v___y_3094_ = v___f_3131_;
goto v___jp_3093_;
}
else
{
lean_object* v___x_3132_; lean_object* v___f_3133_; 
v___x_3132_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3132_, 0, v_b_3086_);
v___f_3133_ = lean_alloc_closure((void*)(l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1_spec__1_spec__4___redArg___lam__2___boxed), 6, 1);
lean_closure_set(v___f_3133_, 0, v___x_3132_);
v___y_3094_ = v___f_3133_;
goto v___jp_3093_;
}
}
}
v___jp_3093_:
{
lean_object* v___x_3095_; 
lean_inc(v___y_3091_);
lean_inc_ref(v___y_3090_);
lean_inc(v___y_3089_);
lean_inc_ref(v___y_3088_);
v___x_3095_ = lean_apply_5(v___y_3094_, v___y_3088_, v___y_3089_, v___y_3090_, v___y_3091_, lean_box(0));
if (lean_obj_tag(v___x_3095_) == 0)
{
lean_object* v_a_3096_; lean_object* v___x_3098_; uint8_t v_isShared_3099_; uint8_t v_isSharedCheck_3108_; 
v_a_3096_ = lean_ctor_get(v___x_3095_, 0);
v_isSharedCheck_3108_ = !lean_is_exclusive(v___x_3095_);
if (v_isSharedCheck_3108_ == 0)
{
v___x_3098_ = v___x_3095_;
v_isShared_3099_ = v_isSharedCheck_3108_;
goto v_resetjp_3097_;
}
else
{
lean_inc(v_a_3096_);
lean_dec(v___x_3095_);
v___x_3098_ = lean_box(0);
v_isShared_3099_ = v_isSharedCheck_3108_;
goto v_resetjp_3097_;
}
v_resetjp_3097_:
{
if (lean_obj_tag(v_a_3096_) == 0)
{
lean_object* v_a_3100_; lean_object* v___x_3102_; 
lean_dec(v_a_3085_);
lean_dec_ref(v_post_3081_);
lean_dec_ref(v_pre_3080_);
v_a_3100_ = lean_ctor_get(v_a_3096_, 0);
lean_inc(v_a_3100_);
lean_dec_ref_known(v_a_3096_, 1);
if (v_isShared_3099_ == 0)
{
lean_ctor_set(v___x_3098_, 0, v_a_3100_);
v___x_3102_ = v___x_3098_;
goto v_reusejp_3101_;
}
else
{
lean_object* v_reuseFailAlloc_3103_; 
v_reuseFailAlloc_3103_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3103_, 0, v_a_3100_);
v___x_3102_ = v_reuseFailAlloc_3103_;
goto v_reusejp_3101_;
}
v_reusejp_3101_:
{
return v___x_3102_;
}
}
else
{
lean_object* v_a_3104_; lean_object* v___x_3105_; lean_object* v___x_3106_; 
lean_del_object(v___x_3098_);
v_a_3104_ = lean_ctor_get(v_a_3096_, 0);
lean_inc(v_a_3104_);
lean_dec_ref_known(v_a_3096_, 1);
v___x_3105_ = lean_unsigned_to_nat(1u);
v___x_3106_ = lean_nat_add(v_a_3085_, v___x_3105_);
lean_dec(v_a_3085_);
v_a_3085_ = v___x_3106_;
v_b_3086_ = v_a_3104_;
goto _start;
}
}
}
else
{
lean_object* v_a_3109_; lean_object* v___x_3111_; uint8_t v_isShared_3112_; uint8_t v_isSharedCheck_3116_; 
lean_dec(v_a_3085_);
lean_dec_ref(v_post_3081_);
lean_dec_ref(v_pre_3080_);
v_a_3109_ = lean_ctor_get(v___x_3095_, 0);
v_isSharedCheck_3116_ = !lean_is_exclusive(v___x_3095_);
if (v_isSharedCheck_3116_ == 0)
{
v___x_3111_ = v___x_3095_;
v_isShared_3112_ = v_isSharedCheck_3116_;
goto v_resetjp_3110_;
}
else
{
lean_inc(v_a_3109_);
lean_dec(v___x_3095_);
v___x_3111_ = lean_box(0);
v_isShared_3112_ = v_isSharedCheck_3116_;
goto v_resetjp_3110_;
}
v_resetjp_3110_:
{
lean_object* v___x_3114_; 
if (v_isShared_3112_ == 0)
{
v___x_3114_ = v___x_3111_;
goto v_reusejp_3113_;
}
else
{
lean_object* v_reuseFailAlloc_3115_; 
v_reuseFailAlloc_3115_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3115_, 0, v_a_3109_);
v___x_3114_ = v_reuseFailAlloc_3115_;
goto v_reusejp_3113_;
}
v_reusejp_3113_:
{
return v___x_3114_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_withAppAux___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1_spec__1_spec__9(uint8_t v_skipInstances_3134_, lean_object* v_pre_3135_, lean_object* v_post_3136_, uint8_t v_usedLetOnly_3137_, uint8_t v_skipConstInApp_3138_, lean_object* v_x_3139_, lean_object* v_x_3140_, lean_object* v_x_3141_, lean_object* v___y_3142_, lean_object* v___y_3143_, lean_object* v___y_3144_, lean_object* v___y_3145_, lean_object* v___y_3146_){
_start:
{
lean_object* v_f_3149_; lean_object* v___y_3150_; lean_object* v___y_3151_; lean_object* v___y_3152_; lean_object* v___y_3153_; lean_object* v___y_3154_; 
if (lean_obj_tag(v_x_3139_) == 5)
{
lean_object* v_fn_3197_; lean_object* v_arg_3198_; lean_object* v___x_3199_; lean_object* v___x_3200_; lean_object* v___x_3201_; 
v_fn_3197_ = lean_ctor_get(v_x_3139_, 0);
lean_inc_ref(v_fn_3197_);
v_arg_3198_ = lean_ctor_get(v_x_3139_, 1);
lean_inc_ref(v_arg_3198_);
lean_dec_ref_known(v_x_3139_, 2);
v___x_3199_ = lean_array_set(v_x_3140_, v_x_3141_, v_arg_3198_);
v___x_3200_ = lean_unsigned_to_nat(1u);
v___x_3201_ = lean_nat_sub(v_x_3141_, v___x_3200_);
lean_dec(v_x_3141_);
v_x_3139_ = v_fn_3197_;
v_x_3140_ = v___x_3199_;
v_x_3141_ = v___x_3201_;
goto _start;
}
else
{
lean_dec(v_x_3141_);
if (v_skipConstInApp_3138_ == 0)
{
goto v___jp_3194_;
}
else
{
uint8_t v___x_3203_; 
v___x_3203_ = l_Lean_Expr_isConst(v_x_3139_);
if (v___x_3203_ == 0)
{
goto v___jp_3194_;
}
else
{
v_f_3149_ = v_x_3139_;
v___y_3150_ = v___y_3142_;
v___y_3151_ = v___y_3143_;
v___y_3152_ = v___y_3144_;
v___y_3153_ = v___y_3145_;
v___y_3154_ = v___y_3146_;
goto v___jp_3148_;
}
}
}
v___jp_3148_:
{
if (v_skipInstances_3134_ == 0)
{
size_t v_sz_3155_; size_t v___x_3156_; lean_object* v___x_3157_; 
v_sz_3155_ = lean_array_size(v_x_3140_);
v___x_3156_ = ((size_t)0ULL);
lean_inc_ref(v_post_3136_);
lean_inc_ref(v_pre_3135_);
v___x_3157_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1_spec__1_spec__2(v_pre_3135_, v_post_3136_, v_usedLetOnly_3137_, v_skipConstInApp_3138_, v_skipInstances_3134_, v_sz_3155_, v___x_3156_, v_x_3140_, v___y_3150_, v___y_3151_, v___y_3152_, v___y_3153_, v___y_3154_);
if (lean_obj_tag(v___x_3157_) == 0)
{
lean_object* v_a_3158_; lean_object* v___x_3159_; lean_object* v___x_3160_; 
v_a_3158_ = lean_ctor_get(v___x_3157_, 0);
lean_inc(v_a_3158_);
lean_dec_ref_known(v___x_3157_, 1);
v___x_3159_ = l_Lean_mkAppN(v_f_3149_, v_a_3158_);
lean_dec(v_a_3158_);
v___x_3160_ = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitPost___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1_spec__1_spec__3(v_pre_3135_, v_post_3136_, v_usedLetOnly_3137_, v_skipConstInApp_3138_, v_skipInstances_3134_, v___x_3159_, v___y_3150_, v___y_3151_, v___y_3152_, v___y_3153_, v___y_3154_);
return v___x_3160_;
}
else
{
lean_object* v_a_3161_; lean_object* v___x_3163_; uint8_t v_isShared_3164_; uint8_t v_isSharedCheck_3168_; 
lean_dec_ref(v_f_3149_);
lean_dec_ref(v_post_3136_);
lean_dec_ref(v_pre_3135_);
v_a_3161_ = lean_ctor_get(v___x_3157_, 0);
v_isSharedCheck_3168_ = !lean_is_exclusive(v___x_3157_);
if (v_isSharedCheck_3168_ == 0)
{
v___x_3163_ = v___x_3157_;
v_isShared_3164_ = v_isSharedCheck_3168_;
goto v_resetjp_3162_;
}
else
{
lean_inc(v_a_3161_);
lean_dec(v___x_3157_);
v___x_3163_ = lean_box(0);
v_isShared_3164_ = v_isSharedCheck_3168_;
goto v_resetjp_3162_;
}
v_resetjp_3162_:
{
lean_object* v___x_3166_; 
if (v_isShared_3164_ == 0)
{
v___x_3166_ = v___x_3163_;
goto v_reusejp_3165_;
}
else
{
lean_object* v_reuseFailAlloc_3167_; 
v_reuseFailAlloc_3167_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3167_, 0, v_a_3161_);
v___x_3166_ = v_reuseFailAlloc_3167_;
goto v_reusejp_3165_;
}
v_reusejp_3165_:
{
return v___x_3166_;
}
}
}
}
else
{
lean_object* v___x_3169_; lean_object* v___x_3170_; 
v___x_3169_ = lean_array_get_size(v_x_3140_);
lean_inc_ref(v_f_3149_);
v___x_3170_ = l_Lean_Meta_getFunInfoNArgs(v_f_3149_, v___x_3169_, v___y_3151_, v___y_3152_, v___y_3153_, v___y_3154_);
if (lean_obj_tag(v___x_3170_) == 0)
{
lean_object* v_a_3171_; lean_object* v_paramInfo_3172_; lean_object* v___x_3173_; lean_object* v___x_3174_; 
v_a_3171_ = lean_ctor_get(v___x_3170_, 0);
lean_inc(v_a_3171_);
lean_dec_ref_known(v___x_3170_, 1);
v_paramInfo_3172_ = lean_ctor_get(v_a_3171_, 0);
lean_inc_ref(v_paramInfo_3172_);
lean_dec(v_a_3171_);
v___x_3173_ = lean_unsigned_to_nat(0u);
lean_inc_ref(v_post_3136_);
lean_inc_ref(v_pre_3135_);
v___x_3174_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1_spec__1_spec__4___redArg(v___x_3169_, v_paramInfo_3172_, v_pre_3135_, v_post_3136_, v_usedLetOnly_3137_, v_skipConstInApp_3138_, v_skipInstances_3134_, v___x_3173_, v_x_3140_, v___y_3150_, v___y_3151_, v___y_3152_, v___y_3153_, v___y_3154_);
lean_dec_ref(v_paramInfo_3172_);
if (lean_obj_tag(v___x_3174_) == 0)
{
lean_object* v_a_3175_; lean_object* v___x_3176_; lean_object* v___x_3177_; 
v_a_3175_ = lean_ctor_get(v___x_3174_, 0);
lean_inc(v_a_3175_);
lean_dec_ref_known(v___x_3174_, 1);
v___x_3176_ = l_Lean_mkAppN(v_f_3149_, v_a_3175_);
lean_dec(v_a_3175_);
v___x_3177_ = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitPost___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1_spec__1_spec__3(v_pre_3135_, v_post_3136_, v_usedLetOnly_3137_, v_skipConstInApp_3138_, v_skipInstances_3134_, v___x_3176_, v___y_3150_, v___y_3151_, v___y_3152_, v___y_3153_, v___y_3154_);
return v___x_3177_;
}
else
{
lean_object* v_a_3178_; lean_object* v___x_3180_; uint8_t v_isShared_3181_; uint8_t v_isSharedCheck_3185_; 
lean_dec_ref(v_f_3149_);
lean_dec_ref(v_post_3136_);
lean_dec_ref(v_pre_3135_);
v_a_3178_ = lean_ctor_get(v___x_3174_, 0);
v_isSharedCheck_3185_ = !lean_is_exclusive(v___x_3174_);
if (v_isSharedCheck_3185_ == 0)
{
v___x_3180_ = v___x_3174_;
v_isShared_3181_ = v_isSharedCheck_3185_;
goto v_resetjp_3179_;
}
else
{
lean_inc(v_a_3178_);
lean_dec(v___x_3174_);
v___x_3180_ = lean_box(0);
v_isShared_3181_ = v_isSharedCheck_3185_;
goto v_resetjp_3179_;
}
v_resetjp_3179_:
{
lean_object* v___x_3183_; 
if (v_isShared_3181_ == 0)
{
v___x_3183_ = v___x_3180_;
goto v_reusejp_3182_;
}
else
{
lean_object* v_reuseFailAlloc_3184_; 
v_reuseFailAlloc_3184_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3184_, 0, v_a_3178_);
v___x_3183_ = v_reuseFailAlloc_3184_;
goto v_reusejp_3182_;
}
v_reusejp_3182_:
{
return v___x_3183_;
}
}
}
}
else
{
lean_object* v_a_3186_; lean_object* v___x_3188_; uint8_t v_isShared_3189_; uint8_t v_isSharedCheck_3193_; 
lean_dec_ref(v_f_3149_);
lean_dec_ref(v_x_3140_);
lean_dec_ref(v_post_3136_);
lean_dec_ref(v_pre_3135_);
v_a_3186_ = lean_ctor_get(v___x_3170_, 0);
v_isSharedCheck_3193_ = !lean_is_exclusive(v___x_3170_);
if (v_isSharedCheck_3193_ == 0)
{
v___x_3188_ = v___x_3170_;
v_isShared_3189_ = v_isSharedCheck_3193_;
goto v_resetjp_3187_;
}
else
{
lean_inc(v_a_3186_);
lean_dec(v___x_3170_);
v___x_3188_ = lean_box(0);
v_isShared_3189_ = v_isSharedCheck_3193_;
goto v_resetjp_3187_;
}
v_resetjp_3187_:
{
lean_object* v___x_3191_; 
if (v_isShared_3189_ == 0)
{
v___x_3191_ = v___x_3188_;
goto v_reusejp_3190_;
}
else
{
lean_object* v_reuseFailAlloc_3192_; 
v_reuseFailAlloc_3192_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3192_, 0, v_a_3186_);
v___x_3191_ = v_reuseFailAlloc_3192_;
goto v_reusejp_3190_;
}
v_reusejp_3190_:
{
return v___x_3191_;
}
}
}
}
}
v___jp_3194_:
{
lean_object* v___x_3195_; 
lean_inc_ref(v_post_3136_);
lean_inc_ref(v_pre_3135_);
v___x_3195_ = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1_spec__1(v_pre_3135_, v_post_3136_, v_usedLetOnly_3137_, v_skipConstInApp_3138_, v_skipInstances_3134_, v_x_3139_, v___y_3142_, v___y_3143_, v___y_3144_, v___y_3145_, v___y_3146_);
if (lean_obj_tag(v___x_3195_) == 0)
{
lean_object* v_a_3196_; 
v_a_3196_ = lean_ctor_get(v___x_3195_, 0);
lean_inc(v_a_3196_);
lean_dec_ref_known(v___x_3195_, 1);
v_f_3149_ = v_a_3196_;
v___y_3150_ = v___y_3142_;
v___y_3151_ = v___y_3143_;
v___y_3152_ = v___y_3144_;
v___y_3153_ = v___y_3145_;
v___y_3154_ = v___y_3146_;
goto v___jp_3148_;
}
else
{
lean_dec_ref(v_x_3140_);
lean_dec_ref(v_post_3136_);
lean_dec_ref(v_pre_3135_);
return v___x_3195_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1_spec__1___lam__1(lean_object* v___x_3204_, lean_object* v_pre_3205_, lean_object* v_e_3206_, lean_object* v_post_3207_, uint8_t v_usedLetOnly_3208_, uint8_t v_skipConstInApp_3209_, uint8_t v_skipInstances_3210_, lean_object* v___y_3211_, lean_object* v___y_3212_, lean_object* v___y_3213_, lean_object* v___y_3214_, lean_object* v___y_3215_){
_start:
{
lean_object* v___x_3217_; 
v___x_3217_ = l_Lean_Core_checkSystem(v___x_3204_, v___y_3214_, v___y_3215_);
if (lean_obj_tag(v___x_3217_) == 0)
{
lean_object* v___x_3218_; 
lean_dec_ref_known(v___x_3217_, 1);
lean_inc_ref(v_pre_3205_);
lean_inc(v___y_3215_);
lean_inc_ref(v___y_3214_);
lean_inc(v___y_3213_);
lean_inc_ref(v___y_3212_);
lean_inc_ref(v_e_3206_);
v___x_3218_ = lean_apply_6(v_pre_3205_, v_e_3206_, v___y_3212_, v___y_3213_, v___y_3214_, v___y_3215_, lean_box(0));
if (lean_obj_tag(v___x_3218_) == 0)
{
lean_object* v_a_3219_; lean_object* v___x_3221_; uint8_t v_isShared_3222_; uint8_t v_isSharedCheck_3267_; 
v_a_3219_ = lean_ctor_get(v___x_3218_, 0);
v_isSharedCheck_3267_ = !lean_is_exclusive(v___x_3218_);
if (v_isSharedCheck_3267_ == 0)
{
v___x_3221_ = v___x_3218_;
v_isShared_3222_ = v_isSharedCheck_3267_;
goto v_resetjp_3220_;
}
else
{
lean_inc(v_a_3219_);
lean_dec(v___x_3218_);
v___x_3221_ = lean_box(0);
v_isShared_3222_ = v_isSharedCheck_3267_;
goto v_resetjp_3220_;
}
v_resetjp_3220_:
{
lean_object* v___y_3224_; 
switch(lean_obj_tag(v_a_3219_))
{
case 0:
{
lean_object* v_e_3259_; lean_object* v___x_3261_; 
lean_dec_ref(v_post_3207_);
lean_dec_ref(v_e_3206_);
lean_dec_ref(v_pre_3205_);
v_e_3259_ = lean_ctor_get(v_a_3219_, 0);
lean_inc_ref(v_e_3259_);
lean_dec_ref_known(v_a_3219_, 1);
if (v_isShared_3222_ == 0)
{
lean_ctor_set(v___x_3221_, 0, v_e_3259_);
v___x_3261_ = v___x_3221_;
goto v_reusejp_3260_;
}
else
{
lean_object* v_reuseFailAlloc_3262_; 
v_reuseFailAlloc_3262_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3262_, 0, v_e_3259_);
v___x_3261_ = v_reuseFailAlloc_3262_;
goto v_reusejp_3260_;
}
v_reusejp_3260_:
{
return v___x_3261_;
}
}
case 1:
{
lean_object* v_e_3263_; lean_object* v___x_3264_; 
lean_del_object(v___x_3221_);
lean_dec_ref(v_e_3206_);
v_e_3263_ = lean_ctor_get(v_a_3219_, 0);
lean_inc_ref(v_e_3263_);
lean_dec_ref_known(v_a_3219_, 1);
v___x_3264_ = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1_spec__1(v_pre_3205_, v_post_3207_, v_usedLetOnly_3208_, v_skipConstInApp_3209_, v_skipInstances_3210_, v_e_3263_, v___y_3211_, v___y_3212_, v___y_3213_, v___y_3214_, v___y_3215_);
return v___x_3264_;
}
default: 
{
lean_object* v_e_x3f_3265_; 
lean_del_object(v___x_3221_);
v_e_x3f_3265_ = lean_ctor_get(v_a_3219_, 0);
lean_inc(v_e_x3f_3265_);
lean_dec_ref_known(v_a_3219_, 1);
if (lean_obj_tag(v_e_x3f_3265_) == 0)
{
v___y_3224_ = v_e_3206_;
goto v___jp_3223_;
}
else
{
lean_object* v_val_3266_; 
lean_dec_ref(v_e_3206_);
v_val_3266_ = lean_ctor_get(v_e_x3f_3265_, 0);
lean_inc(v_val_3266_);
lean_dec_ref_known(v_e_x3f_3265_, 1);
v___y_3224_ = v_val_3266_;
goto v___jp_3223_;
}
}
}
v___jp_3223_:
{
switch(lean_obj_tag(v___y_3224_))
{
case 7:
{
lean_object* v___x_3225_; lean_object* v___x_3226_; 
v___x_3225_ = ((lean_object*)(l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1_spec__1___lam__1___closed__0));
v___x_3226_ = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitForall___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1_spec__1_spec__6(v_pre_3205_, v_post_3207_, v_usedLetOnly_3208_, v_skipConstInApp_3209_, v_skipInstances_3210_, v___x_3225_, v___y_3224_, v___y_3211_, v___y_3212_, v___y_3213_, v___y_3214_, v___y_3215_);
return v___x_3226_;
}
case 6:
{
lean_object* v___x_3227_; lean_object* v___x_3228_; 
v___x_3227_ = ((lean_object*)(l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1_spec__1___lam__1___closed__0));
v___x_3228_ = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLambda___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1_spec__1_spec__7(v_pre_3205_, v_post_3207_, v_usedLetOnly_3208_, v_skipConstInApp_3209_, v_skipInstances_3210_, v___x_3227_, v___y_3224_, v___y_3211_, v___y_3212_, v___y_3213_, v___y_3214_, v___y_3215_);
return v___x_3228_;
}
case 8:
{
lean_object* v___x_3229_; lean_object* v___x_3230_; 
v___x_3229_ = ((lean_object*)(l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1_spec__1___lam__1___closed__0));
v___x_3230_ = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLet___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1_spec__1_spec__8(v_pre_3205_, v_post_3207_, v_usedLetOnly_3208_, v_skipConstInApp_3209_, v_skipInstances_3210_, v___x_3229_, v___y_3224_, v___y_3211_, v___y_3212_, v___y_3213_, v___y_3214_, v___y_3215_);
return v___x_3230_;
}
case 5:
{
lean_object* v_dummy_3231_; lean_object* v_nargs_3232_; lean_object* v___x_3233_; lean_object* v___x_3234_; lean_object* v___x_3235_; lean_object* v___x_3236_; 
v_dummy_3231_ = lean_obj_once(&l___private_Lean_Meta_Structure_0__Lean_Meta_etaStruct_x3f_getProjectedExpr___closed__0, &l___private_Lean_Meta_Structure_0__Lean_Meta_etaStruct_x3f_getProjectedExpr___closed__0_once, _init_l___private_Lean_Meta_Structure_0__Lean_Meta_etaStruct_x3f_getProjectedExpr___closed__0);
v_nargs_3232_ = l_Lean_Expr_getAppNumArgs(v___y_3224_);
lean_inc(v_nargs_3232_);
v___x_3233_ = lean_mk_array(v_nargs_3232_, v_dummy_3231_);
v___x_3234_ = lean_unsigned_to_nat(1u);
v___x_3235_ = lean_nat_sub(v_nargs_3232_, v___x_3234_);
lean_dec(v_nargs_3232_);
v___x_3236_ = l_Lean_Expr_withAppAux___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1_spec__1_spec__9(v_skipInstances_3210_, v_pre_3205_, v_post_3207_, v_usedLetOnly_3208_, v_skipConstInApp_3209_, v___y_3224_, v___x_3233_, v___x_3235_, v___y_3211_, v___y_3212_, v___y_3213_, v___y_3214_, v___y_3215_);
return v___x_3236_;
}
case 10:
{
lean_object* v_data_3237_; lean_object* v_expr_3238_; lean_object* v___x_3239_; 
v_data_3237_ = lean_ctor_get(v___y_3224_, 0);
v_expr_3238_ = lean_ctor_get(v___y_3224_, 1);
lean_inc_ref(v_expr_3238_);
lean_inc_ref(v_post_3207_);
lean_inc_ref(v_pre_3205_);
v___x_3239_ = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1_spec__1(v_pre_3205_, v_post_3207_, v_usedLetOnly_3208_, v_skipConstInApp_3209_, v_skipInstances_3210_, v_expr_3238_, v___y_3211_, v___y_3212_, v___y_3213_, v___y_3214_, v___y_3215_);
if (lean_obj_tag(v___x_3239_) == 0)
{
lean_object* v_a_3240_; size_t v___x_3241_; size_t v___x_3242_; uint8_t v___x_3243_; 
v_a_3240_ = lean_ctor_get(v___x_3239_, 0);
lean_inc(v_a_3240_);
lean_dec_ref_known(v___x_3239_, 1);
v___x_3241_ = lean_ptr_addr(v_expr_3238_);
v___x_3242_ = lean_ptr_addr(v_a_3240_);
v___x_3243_ = lean_usize_dec_eq(v___x_3241_, v___x_3242_);
if (v___x_3243_ == 0)
{
lean_object* v___x_3244_; lean_object* v___x_3245_; 
lean_inc(v_data_3237_);
lean_dec_ref_known(v___y_3224_, 2);
v___x_3244_ = l_Lean_Expr_mdata___override(v_data_3237_, v_a_3240_);
v___x_3245_ = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitPost___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1_spec__1_spec__3(v_pre_3205_, v_post_3207_, v_usedLetOnly_3208_, v_skipConstInApp_3209_, v_skipInstances_3210_, v___x_3244_, v___y_3211_, v___y_3212_, v___y_3213_, v___y_3214_, v___y_3215_);
return v___x_3245_;
}
else
{
lean_object* v___x_3246_; 
lean_dec(v_a_3240_);
v___x_3246_ = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitPost___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1_spec__1_spec__3(v_pre_3205_, v_post_3207_, v_usedLetOnly_3208_, v_skipConstInApp_3209_, v_skipInstances_3210_, v___y_3224_, v___y_3211_, v___y_3212_, v___y_3213_, v___y_3214_, v___y_3215_);
return v___x_3246_;
}
}
else
{
lean_dec_ref_known(v___y_3224_, 2);
lean_dec_ref(v_post_3207_);
lean_dec_ref(v_pre_3205_);
return v___x_3239_;
}
}
case 11:
{
lean_object* v_typeName_3247_; lean_object* v_idx_3248_; lean_object* v_struct_3249_; lean_object* v___x_3250_; 
v_typeName_3247_ = lean_ctor_get(v___y_3224_, 0);
v_idx_3248_ = lean_ctor_get(v___y_3224_, 1);
v_struct_3249_ = lean_ctor_get(v___y_3224_, 2);
lean_inc_ref(v_struct_3249_);
lean_inc_ref(v_post_3207_);
lean_inc_ref(v_pre_3205_);
v___x_3250_ = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1_spec__1(v_pre_3205_, v_post_3207_, v_usedLetOnly_3208_, v_skipConstInApp_3209_, v_skipInstances_3210_, v_struct_3249_, v___y_3211_, v___y_3212_, v___y_3213_, v___y_3214_, v___y_3215_);
if (lean_obj_tag(v___x_3250_) == 0)
{
lean_object* v_a_3251_; size_t v___x_3252_; size_t v___x_3253_; uint8_t v___x_3254_; 
v_a_3251_ = lean_ctor_get(v___x_3250_, 0);
lean_inc(v_a_3251_);
lean_dec_ref_known(v___x_3250_, 1);
v___x_3252_ = lean_ptr_addr(v_struct_3249_);
v___x_3253_ = lean_ptr_addr(v_a_3251_);
v___x_3254_ = lean_usize_dec_eq(v___x_3252_, v___x_3253_);
if (v___x_3254_ == 0)
{
lean_object* v___x_3255_; lean_object* v___x_3256_; 
lean_inc(v_idx_3248_);
lean_inc(v_typeName_3247_);
lean_dec_ref_known(v___y_3224_, 3);
v___x_3255_ = l_Lean_Expr_proj___override(v_typeName_3247_, v_idx_3248_, v_a_3251_);
v___x_3256_ = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitPost___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1_spec__1_spec__3(v_pre_3205_, v_post_3207_, v_usedLetOnly_3208_, v_skipConstInApp_3209_, v_skipInstances_3210_, v___x_3255_, v___y_3211_, v___y_3212_, v___y_3213_, v___y_3214_, v___y_3215_);
return v___x_3256_;
}
else
{
lean_object* v___x_3257_; 
lean_dec(v_a_3251_);
v___x_3257_ = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitPost___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1_spec__1_spec__3(v_pre_3205_, v_post_3207_, v_usedLetOnly_3208_, v_skipConstInApp_3209_, v_skipInstances_3210_, v___y_3224_, v___y_3211_, v___y_3212_, v___y_3213_, v___y_3214_, v___y_3215_);
return v___x_3257_;
}
}
else
{
lean_dec_ref_known(v___y_3224_, 3);
lean_dec_ref(v_post_3207_);
lean_dec_ref(v_pre_3205_);
return v___x_3250_;
}
}
default: 
{
lean_object* v___x_3258_; 
v___x_3258_ = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitPost___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1_spec__1_spec__3(v_pre_3205_, v_post_3207_, v_usedLetOnly_3208_, v_skipConstInApp_3209_, v_skipInstances_3210_, v___y_3224_, v___y_3211_, v___y_3212_, v___y_3213_, v___y_3214_, v___y_3215_);
return v___x_3258_;
}
}
}
}
}
else
{
lean_object* v_a_3268_; lean_object* v___x_3270_; uint8_t v_isShared_3271_; uint8_t v_isSharedCheck_3275_; 
lean_dec_ref(v_post_3207_);
lean_dec_ref(v_e_3206_);
lean_dec_ref(v_pre_3205_);
v_a_3268_ = lean_ctor_get(v___x_3218_, 0);
v_isSharedCheck_3275_ = !lean_is_exclusive(v___x_3218_);
if (v_isSharedCheck_3275_ == 0)
{
v___x_3270_ = v___x_3218_;
v_isShared_3271_ = v_isSharedCheck_3275_;
goto v_resetjp_3269_;
}
else
{
lean_inc(v_a_3268_);
lean_dec(v___x_3218_);
v___x_3270_ = lean_box(0);
v_isShared_3271_ = v_isSharedCheck_3275_;
goto v_resetjp_3269_;
}
v_resetjp_3269_:
{
lean_object* v___x_3273_; 
if (v_isShared_3271_ == 0)
{
v___x_3273_ = v___x_3270_;
goto v_reusejp_3272_;
}
else
{
lean_object* v_reuseFailAlloc_3274_; 
v_reuseFailAlloc_3274_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3274_, 0, v_a_3268_);
v___x_3273_ = v_reuseFailAlloc_3274_;
goto v_reusejp_3272_;
}
v_reusejp_3272_:
{
return v___x_3273_;
}
}
}
}
else
{
lean_object* v_a_3276_; lean_object* v___x_3278_; uint8_t v_isShared_3279_; uint8_t v_isSharedCheck_3283_; 
lean_dec_ref(v_post_3207_);
lean_dec_ref(v_e_3206_);
lean_dec_ref(v_pre_3205_);
v_a_3276_ = lean_ctor_get(v___x_3217_, 0);
v_isSharedCheck_3283_ = !lean_is_exclusive(v___x_3217_);
if (v_isSharedCheck_3283_ == 0)
{
v___x_3278_ = v___x_3217_;
v_isShared_3279_ = v_isSharedCheck_3283_;
goto v_resetjp_3277_;
}
else
{
lean_inc(v_a_3276_);
lean_dec(v___x_3217_);
v___x_3278_ = lean_box(0);
v_isShared_3279_ = v_isSharedCheck_3283_;
goto v_resetjp_3277_;
}
v_resetjp_3277_:
{
lean_object* v___x_3281_; 
if (v_isShared_3279_ == 0)
{
v___x_3281_ = v___x_3278_;
goto v_reusejp_3280_;
}
else
{
lean_object* v_reuseFailAlloc_3282_; 
v_reuseFailAlloc_3282_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3282_, 0, v_a_3276_);
v___x_3281_ = v_reuseFailAlloc_3282_;
goto v_reusejp_3280_;
}
v_reusejp_3280_:
{
return v___x_3281_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1_spec__1___lam__1___boxed(lean_object* v___x_3284_, lean_object* v_pre_3285_, lean_object* v_e_3286_, lean_object* v_post_3287_, lean_object* v_usedLetOnly_3288_, lean_object* v_skipConstInApp_3289_, lean_object* v_skipInstances_3290_, lean_object* v___y_3291_, lean_object* v___y_3292_, lean_object* v___y_3293_, lean_object* v___y_3294_, lean_object* v___y_3295_, lean_object* v___y_3296_){
_start:
{
uint8_t v_usedLetOnly_boxed_3297_; uint8_t v_skipConstInApp_boxed_3298_; uint8_t v_skipInstances_boxed_3299_; lean_object* v_res_3300_; 
v_usedLetOnly_boxed_3297_ = lean_unbox(v_usedLetOnly_3288_);
v_skipConstInApp_boxed_3298_ = lean_unbox(v_skipConstInApp_3289_);
v_skipInstances_boxed_3299_ = lean_unbox(v_skipInstances_3290_);
v_res_3300_ = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1_spec__1___lam__1(v___x_3284_, v_pre_3285_, v_e_3286_, v_post_3287_, v_usedLetOnly_boxed_3297_, v_skipConstInApp_boxed_3298_, v_skipInstances_boxed_3299_, v___y_3291_, v___y_3292_, v___y_3293_, v___y_3294_, v___y_3295_);
lean_dec(v___y_3295_);
lean_dec_ref(v___y_3294_);
lean_dec(v___y_3293_);
lean_dec_ref(v___y_3292_);
lean_dec(v___y_3291_);
return v_res_3300_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1_spec__1(lean_object* v_pre_3301_, lean_object* v_post_3302_, uint8_t v_usedLetOnly_3303_, uint8_t v_skipConstInApp_3304_, uint8_t v_skipInstances_3305_, lean_object* v_e_3306_, lean_object* v_a_3307_, lean_object* v___y_3308_, lean_object* v___y_3309_, lean_object* v___y_3310_, lean_object* v___y_3311_){
_start:
{
lean_object* v___x_3313_; lean_object* v___x_3314_; 
lean_inc(v_a_3307_);
v___x_3313_ = lean_alloc_closure((void*)(l_ST_Prim_Ref_get___boxed), 4, 3);
lean_closure_set(v___x_3313_, 0, lean_box(0));
lean_closure_set(v___x_3313_, 1, lean_box(0));
lean_closure_set(v___x_3313_, 2, v_a_3307_);
v___x_3314_ = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1_spec__1___lam__0(lean_box(0), v___x_3313_, v___y_3308_, v___y_3309_, v___y_3310_, v___y_3311_);
if (lean_obj_tag(v___x_3314_) == 0)
{
lean_object* v_a_3315_; lean_object* v___x_3317_; uint8_t v_isShared_3318_; uint8_t v_isSharedCheck_3349_; 
v_a_3315_ = lean_ctor_get(v___x_3314_, 0);
v_isSharedCheck_3349_ = !lean_is_exclusive(v___x_3314_);
if (v_isSharedCheck_3349_ == 0)
{
v___x_3317_ = v___x_3314_;
v_isShared_3318_ = v_isSharedCheck_3349_;
goto v_resetjp_3316_;
}
else
{
lean_inc(v_a_3315_);
lean_dec(v___x_3314_);
v___x_3317_ = lean_box(0);
v_isShared_3318_ = v_isSharedCheck_3349_;
goto v_resetjp_3316_;
}
v_resetjp_3316_:
{
lean_object* v___x_3319_; 
v___x_3319_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1_spec__1_spec__5___redArg(v_a_3315_, v_e_3306_);
lean_dec(v_a_3315_);
if (lean_obj_tag(v___x_3319_) == 0)
{
lean_object* v___x_3320_; lean_object* v___x_3321_; lean_object* v___x_3322_; lean_object* v___x_3323_; lean_object* v___f_3324_; lean_object* v___x_3325_; 
lean_del_object(v___x_3317_);
v___x_3320_ = ((lean_object*)(l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1_spec__1___closed__0));
v___x_3321_ = lean_box(v_usedLetOnly_3303_);
v___x_3322_ = lean_box(v_skipConstInApp_3304_);
v___x_3323_ = lean_box(v_skipInstances_3305_);
lean_inc_ref(v_e_3306_);
v___f_3324_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1_spec__1___lam__1___boxed), 13, 7);
lean_closure_set(v___f_3324_, 0, v___x_3320_);
lean_closure_set(v___f_3324_, 1, v_pre_3301_);
lean_closure_set(v___f_3324_, 2, v_e_3306_);
lean_closure_set(v___f_3324_, 3, v_post_3302_);
lean_closure_set(v___f_3324_, 4, v___x_3321_);
lean_closure_set(v___f_3324_, 5, v___x_3322_);
lean_closure_set(v___f_3324_, 6, v___x_3323_);
v___x_3325_ = l_Lean_Meta_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1_spec__1_spec__10___redArg(v___f_3324_, v_a_3307_, v___y_3308_, v___y_3309_, v___y_3310_, v___y_3311_);
if (lean_obj_tag(v___x_3325_) == 0)
{
lean_object* v_a_3326_; lean_object* v___f_3327_; lean_object* v___x_3328_; 
v_a_3326_ = lean_ctor_get(v___x_3325_, 0);
lean_inc_n(v_a_3326_, 2);
lean_dec_ref_known(v___x_3325_, 1);
lean_inc(v_a_3307_);
v___f_3327_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1_spec__1___lam__2___boxed), 4, 3);
lean_closure_set(v___f_3327_, 0, v_a_3307_);
lean_closure_set(v___f_3327_, 1, v_e_3306_);
lean_closure_set(v___f_3327_, 2, v_a_3326_);
v___x_3328_ = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1_spec__1___lam__0(lean_box(0), v___f_3327_, v___y_3308_, v___y_3309_, v___y_3310_, v___y_3311_);
if (lean_obj_tag(v___x_3328_) == 0)
{
lean_object* v___x_3330_; uint8_t v_isShared_3331_; uint8_t v_isSharedCheck_3335_; 
v_isSharedCheck_3335_ = !lean_is_exclusive(v___x_3328_);
if (v_isSharedCheck_3335_ == 0)
{
lean_object* v_unused_3336_; 
v_unused_3336_ = lean_ctor_get(v___x_3328_, 0);
lean_dec(v_unused_3336_);
v___x_3330_ = v___x_3328_;
v_isShared_3331_ = v_isSharedCheck_3335_;
goto v_resetjp_3329_;
}
else
{
lean_dec(v___x_3328_);
v___x_3330_ = lean_box(0);
v_isShared_3331_ = v_isSharedCheck_3335_;
goto v_resetjp_3329_;
}
v_resetjp_3329_:
{
lean_object* v___x_3333_; 
if (v_isShared_3331_ == 0)
{
lean_ctor_set(v___x_3330_, 0, v_a_3326_);
v___x_3333_ = v___x_3330_;
goto v_reusejp_3332_;
}
else
{
lean_object* v_reuseFailAlloc_3334_; 
v_reuseFailAlloc_3334_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3334_, 0, v_a_3326_);
v___x_3333_ = v_reuseFailAlloc_3334_;
goto v_reusejp_3332_;
}
v_reusejp_3332_:
{
return v___x_3333_;
}
}
}
else
{
lean_object* v_a_3337_; lean_object* v___x_3339_; uint8_t v_isShared_3340_; uint8_t v_isSharedCheck_3344_; 
lean_dec(v_a_3326_);
v_a_3337_ = lean_ctor_get(v___x_3328_, 0);
v_isSharedCheck_3344_ = !lean_is_exclusive(v___x_3328_);
if (v_isSharedCheck_3344_ == 0)
{
v___x_3339_ = v___x_3328_;
v_isShared_3340_ = v_isSharedCheck_3344_;
goto v_resetjp_3338_;
}
else
{
lean_inc(v_a_3337_);
lean_dec(v___x_3328_);
v___x_3339_ = lean_box(0);
v_isShared_3340_ = v_isSharedCheck_3344_;
goto v_resetjp_3338_;
}
v_resetjp_3338_:
{
lean_object* v___x_3342_; 
if (v_isShared_3340_ == 0)
{
v___x_3342_ = v___x_3339_;
goto v_reusejp_3341_;
}
else
{
lean_object* v_reuseFailAlloc_3343_; 
v_reuseFailAlloc_3343_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3343_, 0, v_a_3337_);
v___x_3342_ = v_reuseFailAlloc_3343_;
goto v_reusejp_3341_;
}
v_reusejp_3341_:
{
return v___x_3342_;
}
}
}
}
else
{
lean_dec_ref(v_e_3306_);
return v___x_3325_;
}
}
else
{
lean_object* v_val_3345_; lean_object* v___x_3347_; 
lean_dec_ref(v_e_3306_);
lean_dec_ref(v_post_3302_);
lean_dec_ref(v_pre_3301_);
v_val_3345_ = lean_ctor_get(v___x_3319_, 0);
lean_inc(v_val_3345_);
lean_dec_ref_known(v___x_3319_, 1);
if (v_isShared_3318_ == 0)
{
lean_ctor_set(v___x_3317_, 0, v_val_3345_);
v___x_3347_ = v___x_3317_;
goto v_reusejp_3346_;
}
else
{
lean_object* v_reuseFailAlloc_3348_; 
v_reuseFailAlloc_3348_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3348_, 0, v_val_3345_);
v___x_3347_ = v_reuseFailAlloc_3348_;
goto v_reusejp_3346_;
}
v_reusejp_3346_:
{
return v___x_3347_;
}
}
}
}
else
{
lean_object* v_a_3350_; lean_object* v___x_3352_; uint8_t v_isShared_3353_; uint8_t v_isSharedCheck_3357_; 
lean_dec_ref(v_e_3306_);
lean_dec_ref(v_post_3302_);
lean_dec_ref(v_pre_3301_);
v_a_3350_ = lean_ctor_get(v___x_3314_, 0);
v_isSharedCheck_3357_ = !lean_is_exclusive(v___x_3314_);
if (v_isSharedCheck_3357_ == 0)
{
v___x_3352_ = v___x_3314_;
v_isShared_3353_ = v_isSharedCheck_3357_;
goto v_resetjp_3351_;
}
else
{
lean_inc(v_a_3350_);
lean_dec(v___x_3314_);
v___x_3352_ = lean_box(0);
v_isShared_3353_ = v_isSharedCheck_3357_;
goto v_resetjp_3351_;
}
v_resetjp_3351_:
{
lean_object* v___x_3355_; 
if (v_isShared_3353_ == 0)
{
v___x_3355_ = v___x_3352_;
goto v_reusejp_3354_;
}
else
{
lean_object* v_reuseFailAlloc_3356_; 
v_reuseFailAlloc_3356_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3356_, 0, v_a_3350_);
v___x_3355_ = v_reuseFailAlloc_3356_;
goto v_reusejp_3354_;
}
v_reusejp_3354_:
{
return v___x_3355_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitForall___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1_spec__1_spec__6(lean_object* v_pre_3358_, lean_object* v_post_3359_, uint8_t v_usedLetOnly_3360_, uint8_t v_skipConstInApp_3361_, uint8_t v_skipInstances_3362_, lean_object* v_fvars_3363_, lean_object* v_e_3364_, lean_object* v_a_3365_, lean_object* v___y_3366_, lean_object* v___y_3367_, lean_object* v___y_3368_, lean_object* v___y_3369_){
_start:
{
if (lean_obj_tag(v_e_3364_) == 7)
{
lean_object* v_binderName_3371_; lean_object* v_binderType_3372_; lean_object* v_body_3373_; uint8_t v_binderInfo_3374_; lean_object* v___x_3375_; lean_object* v___x_3376_; lean_object* v___x_3377_; lean_object* v___f_3378_; lean_object* v___x_3379_; lean_object* v___x_3380_; 
v_binderName_3371_ = lean_ctor_get(v_e_3364_, 0);
lean_inc(v_binderName_3371_);
v_binderType_3372_ = lean_ctor_get(v_e_3364_, 1);
lean_inc_ref(v_binderType_3372_);
v_body_3373_ = lean_ctor_get(v_e_3364_, 2);
lean_inc_ref(v_body_3373_);
v_binderInfo_3374_ = lean_ctor_get_uint8(v_e_3364_, sizeof(void*)*3 + 8);
lean_dec_ref_known(v_e_3364_, 3);
v___x_3375_ = lean_box(v_usedLetOnly_3360_);
v___x_3376_ = lean_box(v_skipConstInApp_3361_);
v___x_3377_ = lean_box(v_skipInstances_3362_);
lean_inc_ref(v_post_3359_);
lean_inc_ref(v_pre_3358_);
lean_inc_ref(v_fvars_3363_);
v___f_3378_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitForall___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1_spec__1_spec__6___lam__0___boxed), 14, 7);
lean_closure_set(v___f_3378_, 0, v_fvars_3363_);
lean_closure_set(v___f_3378_, 1, v_pre_3358_);
lean_closure_set(v___f_3378_, 2, v_post_3359_);
lean_closure_set(v___f_3378_, 3, v___x_3375_);
lean_closure_set(v___f_3378_, 4, v___x_3376_);
lean_closure_set(v___f_3378_, 5, v___x_3377_);
lean_closure_set(v___f_3378_, 6, v_body_3373_);
v___x_3379_ = lean_expr_instantiate_rev(v_binderType_3372_, v_fvars_3363_);
lean_dec_ref(v_fvars_3363_);
lean_dec_ref(v_binderType_3372_);
v___x_3380_ = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1_spec__1(v_pre_3358_, v_post_3359_, v_usedLetOnly_3360_, v_skipConstInApp_3361_, v_skipInstances_3362_, v___x_3379_, v_a_3365_, v___y_3366_, v___y_3367_, v___y_3368_, v___y_3369_);
if (lean_obj_tag(v___x_3380_) == 0)
{
lean_object* v_a_3381_; uint8_t v___x_3382_; lean_object* v___x_3383_; 
v_a_3381_ = lean_ctor_get(v___x_3380_, 0);
lean_inc(v_a_3381_);
lean_dec_ref_known(v___x_3380_, 1);
v___x_3382_ = 0;
v___x_3383_ = l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitForall___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1_spec__1_spec__6_spec__8___redArg(v_binderName_3371_, v_binderInfo_3374_, v_a_3381_, v___f_3378_, v___x_3382_, v_a_3365_, v___y_3366_, v___y_3367_, v___y_3368_, v___y_3369_);
return v___x_3383_;
}
else
{
lean_dec_ref(v___f_3378_);
lean_dec(v_binderName_3371_);
return v___x_3380_;
}
}
else
{
lean_object* v___x_3384_; lean_object* v___x_3385_; 
v___x_3384_ = lean_expr_instantiate_rev(v_e_3364_, v_fvars_3363_);
lean_dec_ref(v_e_3364_);
lean_inc_ref(v_post_3359_);
lean_inc_ref(v_pre_3358_);
v___x_3385_ = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1_spec__1(v_pre_3358_, v_post_3359_, v_usedLetOnly_3360_, v_skipConstInApp_3361_, v_skipInstances_3362_, v___x_3384_, v_a_3365_, v___y_3366_, v___y_3367_, v___y_3368_, v___y_3369_);
if (lean_obj_tag(v___x_3385_) == 0)
{
lean_object* v_a_3386_; uint8_t v___x_3387_; uint8_t v___x_3388_; uint8_t v___x_3389_; lean_object* v___x_3390_; 
v_a_3386_ = lean_ctor_get(v___x_3385_, 0);
lean_inc(v_a_3386_);
lean_dec_ref_known(v___x_3385_, 1);
v___x_3387_ = 0;
v___x_3388_ = 1;
v___x_3389_ = 1;
v___x_3390_ = l_Lean_Meta_mkForallFVars(v_fvars_3363_, v_a_3386_, v___x_3387_, v_usedLetOnly_3360_, v___x_3388_, v___x_3389_, v___y_3366_, v___y_3367_, v___y_3368_, v___y_3369_);
lean_dec_ref(v_fvars_3363_);
if (lean_obj_tag(v___x_3390_) == 0)
{
lean_object* v_a_3391_; lean_object* v___x_3392_; 
v_a_3391_ = lean_ctor_get(v___x_3390_, 0);
lean_inc(v_a_3391_);
lean_dec_ref_known(v___x_3390_, 1);
v___x_3392_ = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitPost___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1_spec__1_spec__3(v_pre_3358_, v_post_3359_, v_usedLetOnly_3360_, v_skipConstInApp_3361_, v_skipInstances_3362_, v_a_3391_, v_a_3365_, v___y_3366_, v___y_3367_, v___y_3368_, v___y_3369_);
return v___x_3392_;
}
else
{
lean_dec_ref(v_post_3359_);
lean_dec_ref(v_pre_3358_);
return v___x_3390_;
}
}
else
{
lean_dec_ref(v_fvars_3363_);
lean_dec_ref(v_post_3359_);
lean_dec_ref(v_pre_3358_);
return v___x_3385_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitForall___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1_spec__1_spec__6___lam__0(lean_object* v_fvars_3393_, lean_object* v_pre_3394_, lean_object* v_post_3395_, uint8_t v_usedLetOnly_3396_, uint8_t v_skipConstInApp_3397_, uint8_t v_skipInstances_3398_, lean_object* v_body_3399_, lean_object* v_x_3400_, lean_object* v___y_3401_, lean_object* v___y_3402_, lean_object* v___y_3403_, lean_object* v___y_3404_, lean_object* v___y_3405_){
_start:
{
lean_object* v___x_3407_; lean_object* v___x_3408_; 
v___x_3407_ = lean_array_push(v_fvars_3393_, v_x_3400_);
v___x_3408_ = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitForall___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1_spec__1_spec__6(v_pre_3394_, v_post_3395_, v_usedLetOnly_3396_, v_skipConstInApp_3397_, v_skipInstances_3398_, v___x_3407_, v_body_3399_, v___y_3401_, v___y_3402_, v___y_3403_, v___y_3404_, v___y_3405_);
return v___x_3408_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitPost___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1_spec__1_spec__3___boxed(lean_object* v_pre_3409_, lean_object* v_post_3410_, lean_object* v_usedLetOnly_3411_, lean_object* v_skipConstInApp_3412_, lean_object* v_skipInstances_3413_, lean_object* v_e_3414_, lean_object* v_a_3415_, lean_object* v___y_3416_, lean_object* v___y_3417_, lean_object* v___y_3418_, lean_object* v___y_3419_, lean_object* v___y_3420_){
_start:
{
uint8_t v_usedLetOnly_boxed_3421_; uint8_t v_skipConstInApp_boxed_3422_; uint8_t v_skipInstances_boxed_3423_; lean_object* v_res_3424_; 
v_usedLetOnly_boxed_3421_ = lean_unbox(v_usedLetOnly_3411_);
v_skipConstInApp_boxed_3422_ = lean_unbox(v_skipConstInApp_3412_);
v_skipInstances_boxed_3423_ = lean_unbox(v_skipInstances_3413_);
v_res_3424_ = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitPost___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1_spec__1_spec__3(v_pre_3409_, v_post_3410_, v_usedLetOnly_boxed_3421_, v_skipConstInApp_boxed_3422_, v_skipInstances_boxed_3423_, v_e_3414_, v_a_3415_, v___y_3416_, v___y_3417_, v___y_3418_, v___y_3419_);
lean_dec(v___y_3419_);
lean_dec_ref(v___y_3418_);
lean_dec(v___y_3417_);
lean_dec_ref(v___y_3416_);
lean_dec(v_a_3415_);
return v_res_3424_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1_spec__1_spec__2___boxed(lean_object* v_pre_3425_, lean_object* v_post_3426_, lean_object* v_usedLetOnly_3427_, lean_object* v_skipConstInApp_3428_, lean_object* v_skipInstances_3429_, lean_object* v_sz_3430_, lean_object* v_i_3431_, lean_object* v_bs_3432_, lean_object* v___y_3433_, lean_object* v___y_3434_, lean_object* v___y_3435_, lean_object* v___y_3436_, lean_object* v___y_3437_, lean_object* v___y_3438_){
_start:
{
uint8_t v_usedLetOnly_boxed_3439_; uint8_t v_skipConstInApp_boxed_3440_; uint8_t v_skipInstances_boxed_3441_; size_t v_sz_boxed_3442_; size_t v_i_boxed_3443_; lean_object* v_res_3444_; 
v_usedLetOnly_boxed_3439_ = lean_unbox(v_usedLetOnly_3427_);
v_skipConstInApp_boxed_3440_ = lean_unbox(v_skipConstInApp_3428_);
v_skipInstances_boxed_3441_ = lean_unbox(v_skipInstances_3429_);
v_sz_boxed_3442_ = lean_unbox_usize(v_sz_3430_);
lean_dec(v_sz_3430_);
v_i_boxed_3443_ = lean_unbox_usize(v_i_3431_);
lean_dec(v_i_3431_);
v_res_3444_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1_spec__1_spec__2(v_pre_3425_, v_post_3426_, v_usedLetOnly_boxed_3439_, v_skipConstInApp_boxed_3440_, v_skipInstances_boxed_3441_, v_sz_boxed_3442_, v_i_boxed_3443_, v_bs_3432_, v___y_3433_, v___y_3434_, v___y_3435_, v___y_3436_, v___y_3437_);
lean_dec(v___y_3437_);
lean_dec_ref(v___y_3436_);
lean_dec(v___y_3435_);
lean_dec_ref(v___y_3434_);
lean_dec(v___y_3433_);
return v_res_3444_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1_spec__1___boxed(lean_object* v_pre_3445_, lean_object* v_post_3446_, lean_object* v_usedLetOnly_3447_, lean_object* v_skipConstInApp_3448_, lean_object* v_skipInstances_3449_, lean_object* v_e_3450_, lean_object* v_a_3451_, lean_object* v___y_3452_, lean_object* v___y_3453_, lean_object* v___y_3454_, lean_object* v___y_3455_, lean_object* v___y_3456_){
_start:
{
uint8_t v_usedLetOnly_boxed_3457_; uint8_t v_skipConstInApp_boxed_3458_; uint8_t v_skipInstances_boxed_3459_; lean_object* v_res_3460_; 
v_usedLetOnly_boxed_3457_ = lean_unbox(v_usedLetOnly_3447_);
v_skipConstInApp_boxed_3458_ = lean_unbox(v_skipConstInApp_3448_);
v_skipInstances_boxed_3459_ = lean_unbox(v_skipInstances_3449_);
v_res_3460_ = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1_spec__1(v_pre_3445_, v_post_3446_, v_usedLetOnly_boxed_3457_, v_skipConstInApp_boxed_3458_, v_skipInstances_boxed_3459_, v_e_3450_, v_a_3451_, v___y_3452_, v___y_3453_, v___y_3454_, v___y_3455_);
lean_dec(v___y_3455_);
lean_dec_ref(v___y_3454_);
lean_dec(v___y_3453_);
lean_dec_ref(v___y_3452_);
lean_dec(v_a_3451_);
return v_res_3460_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitForall___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1_spec__1_spec__6___boxed(lean_object* v_pre_3461_, lean_object* v_post_3462_, lean_object* v_usedLetOnly_3463_, lean_object* v_skipConstInApp_3464_, lean_object* v_skipInstances_3465_, lean_object* v_fvars_3466_, lean_object* v_e_3467_, lean_object* v_a_3468_, lean_object* v___y_3469_, lean_object* v___y_3470_, lean_object* v___y_3471_, lean_object* v___y_3472_, lean_object* v___y_3473_){
_start:
{
uint8_t v_usedLetOnly_boxed_3474_; uint8_t v_skipConstInApp_boxed_3475_; uint8_t v_skipInstances_boxed_3476_; lean_object* v_res_3477_; 
v_usedLetOnly_boxed_3474_ = lean_unbox(v_usedLetOnly_3463_);
v_skipConstInApp_boxed_3475_ = lean_unbox(v_skipConstInApp_3464_);
v_skipInstances_boxed_3476_ = lean_unbox(v_skipInstances_3465_);
v_res_3477_ = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitForall___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1_spec__1_spec__6(v_pre_3461_, v_post_3462_, v_usedLetOnly_boxed_3474_, v_skipConstInApp_boxed_3475_, v_skipInstances_boxed_3476_, v_fvars_3466_, v_e_3467_, v_a_3468_, v___y_3469_, v___y_3470_, v___y_3471_, v___y_3472_);
lean_dec(v___y_3472_);
lean_dec_ref(v___y_3471_);
lean_dec(v___y_3470_);
lean_dec_ref(v___y_3469_);
lean_dec(v_a_3468_);
return v_res_3477_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLambda___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1_spec__1_spec__7___boxed(lean_object* v_pre_3478_, lean_object* v_post_3479_, lean_object* v_usedLetOnly_3480_, lean_object* v_skipConstInApp_3481_, lean_object* v_skipInstances_3482_, lean_object* v_fvars_3483_, lean_object* v_e_3484_, lean_object* v_a_3485_, lean_object* v___y_3486_, lean_object* v___y_3487_, lean_object* v___y_3488_, lean_object* v___y_3489_, lean_object* v___y_3490_){
_start:
{
uint8_t v_usedLetOnly_boxed_3491_; uint8_t v_skipConstInApp_boxed_3492_; uint8_t v_skipInstances_boxed_3493_; lean_object* v_res_3494_; 
v_usedLetOnly_boxed_3491_ = lean_unbox(v_usedLetOnly_3480_);
v_skipConstInApp_boxed_3492_ = lean_unbox(v_skipConstInApp_3481_);
v_skipInstances_boxed_3493_ = lean_unbox(v_skipInstances_3482_);
v_res_3494_ = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLambda___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1_spec__1_spec__7(v_pre_3478_, v_post_3479_, v_usedLetOnly_boxed_3491_, v_skipConstInApp_boxed_3492_, v_skipInstances_boxed_3493_, v_fvars_3483_, v_e_3484_, v_a_3485_, v___y_3486_, v___y_3487_, v___y_3488_, v___y_3489_);
lean_dec(v___y_3489_);
lean_dec_ref(v___y_3488_);
lean_dec(v___y_3487_);
lean_dec_ref(v___y_3486_);
lean_dec(v_a_3485_);
return v_res_3494_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLet___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1_spec__1_spec__8___boxed(lean_object* v_pre_3495_, lean_object* v_post_3496_, lean_object* v_usedLetOnly_3497_, lean_object* v_skipConstInApp_3498_, lean_object* v_skipInstances_3499_, lean_object* v_fvars_3500_, lean_object* v_e_3501_, lean_object* v_a_3502_, lean_object* v___y_3503_, lean_object* v___y_3504_, lean_object* v___y_3505_, lean_object* v___y_3506_, lean_object* v___y_3507_){
_start:
{
uint8_t v_usedLetOnly_boxed_3508_; uint8_t v_skipConstInApp_boxed_3509_; uint8_t v_skipInstances_boxed_3510_; lean_object* v_res_3511_; 
v_usedLetOnly_boxed_3508_ = lean_unbox(v_usedLetOnly_3497_);
v_skipConstInApp_boxed_3509_ = lean_unbox(v_skipConstInApp_3498_);
v_skipInstances_boxed_3510_ = lean_unbox(v_skipInstances_3499_);
v_res_3511_ = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLet___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1_spec__1_spec__8(v_pre_3495_, v_post_3496_, v_usedLetOnly_boxed_3508_, v_skipConstInApp_boxed_3509_, v_skipInstances_boxed_3510_, v_fvars_3500_, v_e_3501_, v_a_3502_, v___y_3503_, v___y_3504_, v___y_3505_, v___y_3506_);
lean_dec(v___y_3506_);
lean_dec_ref(v___y_3505_);
lean_dec(v___y_3504_);
lean_dec_ref(v___y_3503_);
lean_dec(v_a_3502_);
return v_res_3511_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1_spec__1_spec__4___redArg___boxed(lean_object* v_upperBound_3512_, lean_object* v___x_3513_, lean_object* v_pre_3514_, lean_object* v_post_3515_, lean_object* v_usedLetOnly_3516_, lean_object* v_skipConstInApp_3517_, lean_object* v_skipInstances_3518_, lean_object* v_a_3519_, lean_object* v_b_3520_, lean_object* v___y_3521_, lean_object* v___y_3522_, lean_object* v___y_3523_, lean_object* v___y_3524_, lean_object* v___y_3525_, lean_object* v___y_3526_){
_start:
{
uint8_t v_usedLetOnly_boxed_3527_; uint8_t v_skipConstInApp_boxed_3528_; uint8_t v_skipInstances_boxed_3529_; lean_object* v_res_3530_; 
v_usedLetOnly_boxed_3527_ = lean_unbox(v_usedLetOnly_3516_);
v_skipConstInApp_boxed_3528_ = lean_unbox(v_skipConstInApp_3517_);
v_skipInstances_boxed_3529_ = lean_unbox(v_skipInstances_3518_);
v_res_3530_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1_spec__1_spec__4___redArg(v_upperBound_3512_, v___x_3513_, v_pre_3514_, v_post_3515_, v_usedLetOnly_boxed_3527_, v_skipConstInApp_boxed_3528_, v_skipInstances_boxed_3529_, v_a_3519_, v_b_3520_, v___y_3521_, v___y_3522_, v___y_3523_, v___y_3524_, v___y_3525_);
lean_dec(v___y_3525_);
lean_dec_ref(v___y_3524_);
lean_dec(v___y_3523_);
lean_dec_ref(v___y_3522_);
lean_dec(v___y_3521_);
lean_dec_ref(v___x_3513_);
lean_dec(v_upperBound_3512_);
return v_res_3530_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_withAppAux___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1_spec__1_spec__9___boxed(lean_object* v_skipInstances_3531_, lean_object* v_pre_3532_, lean_object* v_post_3533_, lean_object* v_usedLetOnly_3534_, lean_object* v_skipConstInApp_3535_, lean_object* v_x_3536_, lean_object* v_x_3537_, lean_object* v_x_3538_, lean_object* v___y_3539_, lean_object* v___y_3540_, lean_object* v___y_3541_, lean_object* v___y_3542_, lean_object* v___y_3543_, lean_object* v___y_3544_){
_start:
{
uint8_t v_skipInstances_boxed_3545_; uint8_t v_usedLetOnly_boxed_3546_; uint8_t v_skipConstInApp_boxed_3547_; lean_object* v_res_3548_; 
v_skipInstances_boxed_3545_ = lean_unbox(v_skipInstances_3531_);
v_usedLetOnly_boxed_3546_ = lean_unbox(v_usedLetOnly_3534_);
v_skipConstInApp_boxed_3547_ = lean_unbox(v_skipConstInApp_3535_);
v_res_3548_ = l_Lean_Expr_withAppAux___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1_spec__1_spec__9(v_skipInstances_boxed_3545_, v_pre_3532_, v_post_3533_, v_usedLetOnly_boxed_3546_, v_skipConstInApp_boxed_3547_, v_x_3536_, v_x_3537_, v_x_3538_, v___y_3539_, v___y_3540_, v___y_3541_, v___y_3542_, v___y_3543_);
lean_dec(v___y_3543_);
lean_dec_ref(v___y_3542_);
lean_dec(v___y_3541_);
lean_dec_ref(v___y_3540_);
lean_dec(v___y_3539_);
return v_res_3548_;
}
}
static lean_object* _init_l_Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1___closed__0(void){
_start:
{
lean_object* v___x_3549_; lean_object* v___x_3550_; lean_object* v___x_3551_; 
v___x_3549_ = lean_box(0);
v___x_3550_ = lean_unsigned_to_nat(16u);
v___x_3551_ = lean_mk_array(v___x_3550_, v___x_3549_);
return v___x_3551_;
}
}
static lean_object* _init_l_Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1___closed__1(void){
_start:
{
lean_object* v___x_3552_; lean_object* v___x_3553_; lean_object* v___x_3554_; 
v___x_3552_ = lean_obj_once(&l_Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1___closed__0, &l_Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1___closed__0_once, _init_l_Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1___closed__0);
v___x_3553_ = lean_unsigned_to_nat(0u);
v___x_3554_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3554_, 0, v___x_3553_);
lean_ctor_set(v___x_3554_, 1, v___x_3552_);
return v___x_3554_;
}
}
static lean_object* _init_l_Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1___closed__2(void){
_start:
{
lean_object* v___x_3555_; lean_object* v___x_3556_; 
v___x_3555_ = lean_obj_once(&l_Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1___closed__1, &l_Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1___closed__1_once, _init_l_Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1___closed__1);
v___x_3556_ = lean_alloc_closure((void*)(l_ST_Prim_mkRef___boxed), 4, 3);
lean_closure_set(v___x_3556_, 0, lean_box(0));
lean_closure_set(v___x_3556_, 1, lean_box(0));
lean_closure_set(v___x_3556_, 2, v___x_3555_);
return v___x_3556_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1(lean_object* v_input_3557_, lean_object* v_pre_3558_, lean_object* v_post_3559_, uint8_t v_usedLetOnly_3560_, uint8_t v_skipConstInApp_3561_, lean_object* v___y_3562_, lean_object* v___y_3563_, lean_object* v___y_3564_, lean_object* v___y_3565_){
_start:
{
uint8_t v___x_3567_; lean_object* v___x_3568_; lean_object* v___x_3569_; lean_object* v_a_3570_; lean_object* v___x_3571_; 
v___x_3567_ = 0;
v___x_3568_ = lean_obj_once(&l_Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1___closed__2, &l_Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1___closed__2_once, _init_l_Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1___closed__2);
v___x_3569_ = l_Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1___lam__0(lean_box(0), v___x_3568_, v___y_3562_, v___y_3563_, v___y_3564_, v___y_3565_);
v_a_3570_ = lean_ctor_get(v___x_3569_, 0);
lean_inc(v_a_3570_);
lean_dec_ref(v___x_3569_);
v___x_3571_ = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1_spec__1(v_pre_3558_, v_post_3559_, v_usedLetOnly_3560_, v_skipConstInApp_3561_, v___x_3567_, v_input_3557_, v_a_3570_, v___y_3562_, v___y_3563_, v___y_3564_, v___y_3565_);
if (lean_obj_tag(v___x_3571_) == 0)
{
lean_object* v_a_3572_; lean_object* v___x_3573_; lean_object* v___x_3574_; lean_object* v___x_3576_; uint8_t v_isShared_3577_; uint8_t v_isSharedCheck_3581_; 
v_a_3572_ = lean_ctor_get(v___x_3571_, 0);
lean_inc(v_a_3572_);
lean_dec_ref_known(v___x_3571_, 1);
v___x_3573_ = lean_alloc_closure((void*)(l_ST_Prim_Ref_get___boxed), 4, 3);
lean_closure_set(v___x_3573_, 0, lean_box(0));
lean_closure_set(v___x_3573_, 1, lean_box(0));
lean_closure_set(v___x_3573_, 2, v_a_3570_);
v___x_3574_ = l_Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1___lam__0(lean_box(0), v___x_3573_, v___y_3562_, v___y_3563_, v___y_3564_, v___y_3565_);
v_isSharedCheck_3581_ = !lean_is_exclusive(v___x_3574_);
if (v_isSharedCheck_3581_ == 0)
{
lean_object* v_unused_3582_; 
v_unused_3582_ = lean_ctor_get(v___x_3574_, 0);
lean_dec(v_unused_3582_);
v___x_3576_ = v___x_3574_;
v_isShared_3577_ = v_isSharedCheck_3581_;
goto v_resetjp_3575_;
}
else
{
lean_dec(v___x_3574_);
v___x_3576_ = lean_box(0);
v_isShared_3577_ = v_isSharedCheck_3581_;
goto v_resetjp_3575_;
}
v_resetjp_3575_:
{
lean_object* v___x_3579_; 
if (v_isShared_3577_ == 0)
{
lean_ctor_set(v___x_3576_, 0, v_a_3572_);
v___x_3579_ = v___x_3576_;
goto v_reusejp_3578_;
}
else
{
lean_object* v_reuseFailAlloc_3580_; 
v_reuseFailAlloc_3580_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3580_, 0, v_a_3572_);
v___x_3579_ = v_reuseFailAlloc_3580_;
goto v_reusejp_3578_;
}
v_reusejp_3578_:
{
return v___x_3579_;
}
}
}
else
{
lean_dec(v_a_3570_);
return v___x_3571_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1___boxed(lean_object* v_input_3583_, lean_object* v_pre_3584_, lean_object* v_post_3585_, lean_object* v_usedLetOnly_3586_, lean_object* v_skipConstInApp_3587_, lean_object* v___y_3588_, lean_object* v___y_3589_, lean_object* v___y_3590_, lean_object* v___y_3591_, lean_object* v___y_3592_){
_start:
{
uint8_t v_usedLetOnly_boxed_3593_; uint8_t v_skipConstInApp_boxed_3594_; lean_object* v_res_3595_; 
v_usedLetOnly_boxed_3593_ = lean_unbox(v_usedLetOnly_3586_);
v_skipConstInApp_boxed_3594_ = lean_unbox(v_skipConstInApp_3587_);
v_res_3595_ = l_Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1(v_input_3583_, v_pre_3584_, v_post_3585_, v_usedLetOnly_boxed_3593_, v_skipConstInApp_boxed_3594_, v___y_3588_, v___y_3589_, v___y_3590_, v___y_3591_);
lean_dec(v___y_3591_);
lean_dec_ref(v___y_3590_);
lean_dec(v___y_3589_);
lean_dec_ref(v___y_3588_);
return v_res_3595_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_etaStructReduce(lean_object* v_e_3597_, lean_object* v_p_3598_, lean_object* v_a_3599_, lean_object* v_a_3600_, lean_object* v_a_3601_, lean_object* v_a_3602_){
_start:
{
lean_object* v___f_3604_; lean_object* v___f_3605_; lean_object* v___x_3606_; lean_object* v_a_3607_; uint8_t v___x_3608_; lean_object* v___x_3609_; 
v___f_3604_ = ((lean_object*)(l_Lean_Meta_etaStructReduce___closed__0));
v___f_3605_ = lean_alloc_closure((void*)(l_Lean_Meta_etaStructReduce___lam__1___boxed), 7, 1);
lean_closure_set(v___f_3605_, 0, v_p_3598_);
v___x_3606_ = l_Lean_instantiateMVars___at___00Lean_Meta_etaStructReduce_spec__0___redArg(v_e_3597_, v_a_3600_);
v_a_3607_ = lean_ctor_get(v___x_3606_, 0);
lean_inc(v_a_3607_);
lean_dec_ref(v___x_3606_);
v___x_3608_ = 0;
v___x_3609_ = l_Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1(v_a_3607_, v___f_3604_, v___f_3605_, v___x_3608_, v___x_3608_, v_a_3599_, v_a_3600_, v_a_3601_, v_a_3602_);
return v___x_3609_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_etaStructReduce___boxed(lean_object* v_e_3610_, lean_object* v_p_3611_, lean_object* v_a_3612_, lean_object* v_a_3613_, lean_object* v_a_3614_, lean_object* v_a_3615_, lean_object* v_a_3616_){
_start:
{
lean_object* v_res_3617_; 
v_res_3617_ = l_Lean_Meta_etaStructReduce(v_e_3610_, v_p_3611_, v_a_3612_, v_a_3613_, v_a_3614_, v_a_3615_);
lean_dec(v_a_3615_);
lean_dec_ref(v_a_3614_);
lean_dec(v_a_3613_);
lean_dec_ref(v_a_3612_);
return v_res_3617_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1_spec__1_spec__4(lean_object* v_upperBound_3618_, lean_object* v___x_3619_, lean_object* v_pre_3620_, lean_object* v_post_3621_, uint8_t v_usedLetOnly_3622_, uint8_t v_skipConstInApp_3623_, uint8_t v_skipInstances_3624_, lean_object* v___x_3625_, lean_object* v_inst_3626_, lean_object* v_R_3627_, lean_object* v_a_3628_, lean_object* v_b_3629_, lean_object* v_c_3630_, lean_object* v___y_3631_, lean_object* v___y_3632_, lean_object* v___y_3633_, lean_object* v___y_3634_, lean_object* v___y_3635_){
_start:
{
lean_object* v___x_3637_; 
v___x_3637_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1_spec__1_spec__4___redArg(v_upperBound_3618_, v___x_3619_, v_pre_3620_, v_post_3621_, v_usedLetOnly_3622_, v_skipConstInApp_3623_, v_skipInstances_3624_, v_a_3628_, v_b_3629_, v___y_3631_, v___y_3632_, v___y_3633_, v___y_3634_, v___y_3635_);
return v___x_3637_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1_spec__1_spec__4___boxed(lean_object** _args){
lean_object* v_upperBound_3638_ = _args[0];
lean_object* v___x_3639_ = _args[1];
lean_object* v_pre_3640_ = _args[2];
lean_object* v_post_3641_ = _args[3];
lean_object* v_usedLetOnly_3642_ = _args[4];
lean_object* v_skipConstInApp_3643_ = _args[5];
lean_object* v_skipInstances_3644_ = _args[6];
lean_object* v___x_3645_ = _args[7];
lean_object* v_inst_3646_ = _args[8];
lean_object* v_R_3647_ = _args[9];
lean_object* v_a_3648_ = _args[10];
lean_object* v_b_3649_ = _args[11];
lean_object* v_c_3650_ = _args[12];
lean_object* v___y_3651_ = _args[13];
lean_object* v___y_3652_ = _args[14];
lean_object* v___y_3653_ = _args[15];
lean_object* v___y_3654_ = _args[16];
lean_object* v___y_3655_ = _args[17];
lean_object* v___y_3656_ = _args[18];
_start:
{
uint8_t v_usedLetOnly_boxed_3657_; uint8_t v_skipConstInApp_boxed_3658_; uint8_t v_skipInstances_boxed_3659_; lean_object* v_res_3660_; 
v_usedLetOnly_boxed_3657_ = lean_unbox(v_usedLetOnly_3642_);
v_skipConstInApp_boxed_3658_ = lean_unbox(v_skipConstInApp_3643_);
v_skipInstances_boxed_3659_ = lean_unbox(v_skipInstances_3644_);
v_res_3660_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1_spec__1_spec__4(v_upperBound_3638_, v___x_3639_, v_pre_3640_, v_post_3641_, v_usedLetOnly_boxed_3657_, v_skipConstInApp_boxed_3658_, v_skipInstances_boxed_3659_, v___x_3645_, v_inst_3646_, v_R_3647_, v_a_3648_, v_b_3649_, v_c_3650_, v___y_3651_, v___y_3652_, v___y_3653_, v___y_3654_, v___y_3655_);
lean_dec(v___y_3655_);
lean_dec_ref(v___y_3654_);
lean_dec(v___y_3653_);
lean_dec_ref(v___y_3652_);
lean_dec(v___y_3651_);
lean_dec(v___x_3645_);
lean_dec_ref(v___x_3639_);
lean_dec(v_upperBound_3638_);
return v_res_3660_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1_spec__1_spec__5(lean_object* v_00_u03b2_3661_, lean_object* v_m_3662_, lean_object* v_a_3663_){
_start:
{
lean_object* v___x_3664_; 
v___x_3664_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1_spec__1_spec__5___redArg(v_m_3662_, v_a_3663_);
return v___x_3664_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1_spec__1_spec__5___boxed(lean_object* v_00_u03b2_3665_, lean_object* v_m_3666_, lean_object* v_a_3667_){
_start:
{
lean_object* v_res_3668_; 
v_res_3668_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1_spec__1_spec__5(v_00_u03b2_3665_, v_m_3666_, v_a_3667_);
lean_dec_ref(v_a_3667_);
lean_dec_ref(v_m_3666_);
return v_res_3668_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitForall___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1_spec__1_spec__6_spec__8(lean_object* v_00_u03b1_3669_, lean_object* v_name_3670_, uint8_t v_bi_3671_, lean_object* v_type_3672_, lean_object* v_k_3673_, uint8_t v_kind_3674_, lean_object* v___y_3675_, lean_object* v___y_3676_, lean_object* v___y_3677_, lean_object* v___y_3678_, lean_object* v___y_3679_){
_start:
{
lean_object* v___x_3681_; 
v___x_3681_ = l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitForall___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1_spec__1_spec__6_spec__8___redArg(v_name_3670_, v_bi_3671_, v_type_3672_, v_k_3673_, v_kind_3674_, v___y_3675_, v___y_3676_, v___y_3677_, v___y_3678_, v___y_3679_);
return v___x_3681_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitForall___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1_spec__1_spec__6_spec__8___boxed(lean_object* v_00_u03b1_3682_, lean_object* v_name_3683_, lean_object* v_bi_3684_, lean_object* v_type_3685_, lean_object* v_k_3686_, lean_object* v_kind_3687_, lean_object* v___y_3688_, lean_object* v___y_3689_, lean_object* v___y_3690_, lean_object* v___y_3691_, lean_object* v___y_3692_, lean_object* v___y_3693_){
_start:
{
uint8_t v_bi_boxed_3694_; uint8_t v_kind_boxed_3695_; lean_object* v_res_3696_; 
v_bi_boxed_3694_ = lean_unbox(v_bi_3684_);
v_kind_boxed_3695_ = lean_unbox(v_kind_3687_);
v_res_3696_ = l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitForall___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1_spec__1_spec__6_spec__8(v_00_u03b1_3682_, v_name_3683_, v_bi_boxed_3694_, v_type_3685_, v_k_3686_, v_kind_boxed_3695_, v___y_3688_, v___y_3689_, v___y_3690_, v___y_3691_, v___y_3692_);
lean_dec(v___y_3692_);
lean_dec_ref(v___y_3691_);
lean_dec(v___y_3690_);
lean_dec_ref(v___y_3689_);
lean_dec(v___y_3688_);
return v_res_3696_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLetDecl___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLet___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1_spec__1_spec__8_spec__11(lean_object* v_00_u03b1_3697_, lean_object* v_name_3698_, lean_object* v_type_3699_, lean_object* v_val_3700_, lean_object* v_k_3701_, uint8_t v_nondep_3702_, uint8_t v_kind_3703_, lean_object* v___y_3704_, lean_object* v___y_3705_, lean_object* v___y_3706_, lean_object* v___y_3707_, lean_object* v___y_3708_){
_start:
{
lean_object* v___x_3710_; 
v___x_3710_ = l_Lean_Meta_withLetDecl___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLet___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1_spec__1_spec__8_spec__11___redArg(v_name_3698_, v_type_3699_, v_val_3700_, v_k_3701_, v_nondep_3702_, v_kind_3703_, v___y_3704_, v___y_3705_, v___y_3706_, v___y_3707_, v___y_3708_);
return v___x_3710_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLetDecl___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLet___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1_spec__1_spec__8_spec__11___boxed(lean_object* v_00_u03b1_3711_, lean_object* v_name_3712_, lean_object* v_type_3713_, lean_object* v_val_3714_, lean_object* v_k_3715_, lean_object* v_nondep_3716_, lean_object* v_kind_3717_, lean_object* v___y_3718_, lean_object* v___y_3719_, lean_object* v___y_3720_, lean_object* v___y_3721_, lean_object* v___y_3722_, lean_object* v___y_3723_){
_start:
{
uint8_t v_nondep_boxed_3724_; uint8_t v_kind_boxed_3725_; lean_object* v_res_3726_; 
v_nondep_boxed_3724_ = lean_unbox(v_nondep_3716_);
v_kind_boxed_3725_ = lean_unbox(v_kind_3717_);
v_res_3726_ = l_Lean_Meta_withLetDecl___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLet___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1_spec__1_spec__8_spec__11(v_00_u03b1_3711_, v_name_3712_, v_type_3713_, v_val_3714_, v_k_3715_, v_nondep_boxed_3724_, v_kind_boxed_3725_, v___y_3718_, v___y_3719_, v___y_3720_, v___y_3721_, v___y_3722_);
lean_dec(v___y_3722_);
lean_dec_ref(v___y_3721_);
lean_dec(v___y_3720_);
lean_dec_ref(v___y_3719_);
lean_dec(v___y_3718_);
return v_res_3726_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1_spec__1_spec__10_spec__14(lean_object* v_00_u03b1_3727_, lean_object* v_ref_3728_, lean_object* v___y_3729_, lean_object* v___y_3730_, lean_object* v___y_3731_, lean_object* v___y_3732_){
_start:
{
lean_object* v___x_3734_; 
v___x_3734_ = l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1_spec__1_spec__10_spec__14___redArg(v_ref_3728_);
return v___x_3734_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1_spec__1_spec__10_spec__14___boxed(lean_object* v_00_u03b1_3735_, lean_object* v_ref_3736_, lean_object* v___y_3737_, lean_object* v___y_3738_, lean_object* v___y_3739_, lean_object* v___y_3740_, lean_object* v___y_3741_){
_start:
{
lean_object* v_res_3742_; 
v_res_3742_ = l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1_spec__1_spec__10_spec__14(v_00_u03b1_3735_, v_ref_3736_, v___y_3737_, v___y_3738_, v___y_3739_, v___y_3740_);
lean_dec(v___y_3740_);
lean_dec_ref(v___y_3739_);
lean_dec(v___y_3738_);
lean_dec_ref(v___y_3737_);
return v_res_3742_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1_spec__1_spec__10(lean_object* v_00_u03b1_3743_, lean_object* v_x_3744_, lean_object* v___y_3745_, lean_object* v___y_3746_, lean_object* v___y_3747_, lean_object* v___y_3748_, lean_object* v___y_3749_){
_start:
{
lean_object* v___x_3751_; 
v___x_3751_ = l_Lean_Meta_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1_spec__1_spec__10___redArg(v_x_3744_, v___y_3745_, v___y_3746_, v___y_3747_, v___y_3748_, v___y_3749_);
return v___x_3751_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1_spec__1_spec__10___boxed(lean_object* v_00_u03b1_3752_, lean_object* v_x_3753_, lean_object* v___y_3754_, lean_object* v___y_3755_, lean_object* v___y_3756_, lean_object* v___y_3757_, lean_object* v___y_3758_, lean_object* v___y_3759_){
_start:
{
lean_object* v_res_3760_; 
v_res_3760_ = l_Lean_Meta_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1_spec__1_spec__10(v_00_u03b1_3752_, v_x_3753_, v___y_3754_, v___y_3755_, v___y_3756_, v___y_3757_, v___y_3758_);
lean_dec(v___y_3758_);
lean_dec_ref(v___y_3757_);
lean_dec(v___y_3756_);
lean_dec_ref(v___y_3755_);
lean_dec(v___y_3754_);
return v_res_3760_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1_spec__1_spec__11(lean_object* v_00_u03b2_3761_, lean_object* v_m_3762_, lean_object* v_a_3763_, lean_object* v_b_3764_){
_start:
{
lean_object* v___x_3765_; 
v___x_3765_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1_spec__1_spec__11___redArg(v_m_3762_, v_a_3763_, v_b_3764_);
return v___x_3765_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1_spec__1_spec__5_spec__6(lean_object* v_00_u03b2_3766_, lean_object* v_a_3767_, lean_object* v_x_3768_){
_start:
{
lean_object* v___x_3769_; 
v___x_3769_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1_spec__1_spec__5_spec__6___redArg(v_a_3767_, v_x_3768_);
return v___x_3769_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1_spec__1_spec__5_spec__6___boxed(lean_object* v_00_u03b2_3770_, lean_object* v_a_3771_, lean_object* v_x_3772_){
_start:
{
lean_object* v_res_3773_; 
v_res_3773_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1_spec__1_spec__5_spec__6(v_00_u03b2_3770_, v_a_3771_, v_x_3772_);
lean_dec(v_x_3772_);
lean_dec_ref(v_a_3771_);
return v_res_3773_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1_spec__1_spec__11_spec__16(lean_object* v_00_u03b2_3774_, lean_object* v_a_3775_, lean_object* v_x_3776_){
_start:
{
uint8_t v___x_3777_; 
v___x_3777_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1_spec__1_spec__11_spec__16___redArg(v_a_3775_, v_x_3776_);
return v___x_3777_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1_spec__1_spec__11_spec__16___boxed(lean_object* v_00_u03b2_3778_, lean_object* v_a_3779_, lean_object* v_x_3780_){
_start:
{
uint8_t v_res_3781_; lean_object* v_r_3782_; 
v_res_3781_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1_spec__1_spec__11_spec__16(v_00_u03b2_3778_, v_a_3779_, v_x_3780_);
lean_dec(v_x_3780_);
lean_dec_ref(v_a_3779_);
v_r_3782_ = lean_box(v_res_3781_);
return v_r_3782_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1_spec__1_spec__11_spec__17(lean_object* v_00_u03b2_3783_, lean_object* v_data_3784_){
_start:
{
lean_object* v___x_3785_; 
v___x_3785_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1_spec__1_spec__11_spec__17___redArg(v_data_3784_);
return v___x_3785_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1_spec__1_spec__11_spec__18(lean_object* v_00_u03b2_3786_, lean_object* v_a_3787_, lean_object* v_b_3788_, lean_object* v_x_3789_){
_start:
{
lean_object* v___x_3790_; 
v___x_3790_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1_spec__1_spec__11_spec__18___redArg(v_a_3787_, v_b_3788_, v_x_3789_);
return v___x_3790_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1_spec__1_spec__11_spec__17_spec__18(lean_object* v_00_u03b2_3791_, lean_object* v_i_3792_, lean_object* v_source_3793_, lean_object* v_target_3794_){
_start:
{
lean_object* v___x_3795_; 
v___x_3795_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1_spec__1_spec__11_spec__17_spec__18___redArg(v_i_3792_, v_source_3793_, v_target_3794_);
return v___x_3795_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1_spec__1_spec__11_spec__17_spec__18_spec__19(lean_object* v_00_u03b2_3796_, lean_object* v_x_3797_, lean_object* v_x_3798_){
_start:
{
lean_object* v___x_3799_; 
v___x_3799_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1_spec__1_spec__11_spec__17_spec__18_spec__19___redArg(v_x_3797_, v_x_3798_);
return v___x_3799_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Structure_0__Lean_Meta_instantiateStructDefaultValueFn_x3f_go_x3f___redArg___lam__1(lean_object* v_binderType_3800_, lean_object* v_inst_3801_, lean_object* v_toBind_3802_, lean_object* v___f_3803_, lean_object* v_____do__lift_3804_){
_start:
{
lean_object* v___x_3805_; lean_object* v___x_3806_; lean_object* v___x_3807_; 
v___x_3805_ = lean_alloc_closure((void*)(l_Lean_Meta_isDefEq___boxed), 7, 2);
lean_closure_set(v___x_3805_, 0, v_____do__lift_3804_);
lean_closure_set(v___x_3805_, 1, v_binderType_3800_);
v___x_3806_ = lean_apply_2(v_inst_3801_, lean_box(0), v___x_3805_);
v___x_3807_ = lean_apply_4(v_toBind_3802_, lean_box(0), lean_box(0), v___x_3806_, v___f_3803_);
return v___x_3807_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Structure_0__Lean_Meta_instantiateStructDefaultValueFn_x3f_go_x3f___redArg___lam__0___boxed(lean_object* v_toPure_3808_, lean_object* v_usedFields_3809_, lean_object* v_binderName_3810_, lean_object* v_body_3811_, lean_object* v_val_3812_, lean_object* v_inst_3813_, lean_object* v_inst_3814_, lean_object* v_fieldVal_x3f_3815_, lean_object* v_____do__lift_3816_){
_start:
{
uint8_t v_____do__lift_285__boxed_3817_; lean_object* v_res_3818_; 
v_____do__lift_285__boxed_3817_ = lean_unbox(v_____do__lift_3816_);
v_res_3818_ = l___private_Lean_Meta_Structure_0__Lean_Meta_instantiateStructDefaultValueFn_x3f_go_x3f___redArg___lam__0(v_toPure_3808_, v_usedFields_3809_, v_binderName_3810_, v_body_3811_, v_val_3812_, v_inst_3813_, v_inst_3814_, v_fieldVal_x3f_3815_, v_____do__lift_285__boxed_3817_);
lean_dec_ref(v_val_3812_);
lean_dec_ref(v_body_3811_);
return v_res_3818_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Structure_0__Lean_Meta_instantiateStructDefaultValueFn_x3f_go_x3f___redArg___lam__2(lean_object* v_toPure_3819_, lean_object* v_usedFields_3820_, lean_object* v_binderName_3821_, lean_object* v_body_3822_, lean_object* v_inst_3823_, lean_object* v_inst_3824_, lean_object* v_fieldVal_x3f_3825_, lean_object* v_binderType_3826_, lean_object* v_toBind_3827_, lean_object* v_____x_3828_){
_start:
{
if (lean_obj_tag(v_____x_3828_) == 1)
{
lean_object* v_val_3829_; lean_object* v___f_3830_; lean_object* v___f_3831_; lean_object* v___x_3832_; lean_object* v___x_3833_; lean_object* v___x_3834_; 
v_val_3829_ = lean_ctor_get(v_____x_3828_, 0);
lean_inc_n(v_val_3829_, 2);
lean_dec_ref_known(v_____x_3828_, 1);
lean_inc_n(v_inst_3824_, 2);
v___f_3830_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Structure_0__Lean_Meta_instantiateStructDefaultValueFn_x3f_go_x3f___redArg___lam__0___boxed), 9, 8);
lean_closure_set(v___f_3830_, 0, v_toPure_3819_);
lean_closure_set(v___f_3830_, 1, v_usedFields_3820_);
lean_closure_set(v___f_3830_, 2, v_binderName_3821_);
lean_closure_set(v___f_3830_, 3, v_body_3822_);
lean_closure_set(v___f_3830_, 4, v_val_3829_);
lean_closure_set(v___f_3830_, 5, v_inst_3823_);
lean_closure_set(v___f_3830_, 6, v_inst_3824_);
lean_closure_set(v___f_3830_, 7, v_fieldVal_x3f_3825_);
lean_inc(v_toBind_3827_);
v___f_3831_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Structure_0__Lean_Meta_instantiateStructDefaultValueFn_x3f_go_x3f___redArg___lam__1), 5, 4);
lean_closure_set(v___f_3831_, 0, v_binderType_3826_);
lean_closure_set(v___f_3831_, 1, v_inst_3824_);
lean_closure_set(v___f_3831_, 2, v_toBind_3827_);
lean_closure_set(v___f_3831_, 3, v___f_3830_);
v___x_3832_ = lean_alloc_closure((void*)(l_Lean_Meta_inferType___boxed), 6, 1);
lean_closure_set(v___x_3832_, 0, v_val_3829_);
v___x_3833_ = lean_apply_2(v_inst_3824_, lean_box(0), v___x_3832_);
v___x_3834_ = lean_apply_4(v_toBind_3827_, lean_box(0), lean_box(0), v___x_3833_, v___f_3831_);
return v___x_3834_;
}
else
{
lean_object* v___x_3835_; lean_object* v___x_3836_; 
lean_dec(v_____x_3828_);
lean_dec(v_toBind_3827_);
lean_dec_ref(v_binderType_3826_);
lean_dec(v_fieldVal_x3f_3825_);
lean_dec(v_inst_3824_);
lean_dec_ref(v_inst_3823_);
lean_dec_ref(v_body_3822_);
lean_dec(v_binderName_3821_);
lean_dec(v_usedFields_3820_);
v___x_3835_ = lean_box(0);
v___x_3836_ = lean_apply_2(v_toPure_3819_, lean_box(0), v___x_3835_);
return v___x_3836_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Structure_0__Lean_Meta_instantiateStructDefaultValueFn_x3f_go_x3f___redArg(lean_object* v_inst_3840_, lean_object* v_inst_3841_, lean_object* v_fieldVal_x3f_3842_, lean_object* v_usedFields_3843_, lean_object* v_e_3844_){
_start:
{
lean_object* v_toApplicative_3845_; lean_object* v_toBind_3846_; lean_object* v_toPure_3847_; 
v_toApplicative_3845_ = lean_ctor_get(v_inst_3840_, 0);
v_toBind_3846_ = lean_ctor_get(v_inst_3840_, 1);
v_toPure_3847_ = lean_ctor_get(v_toApplicative_3845_, 1);
lean_inc(v_toPure_3847_);
if (lean_obj_tag(v_e_3844_) == 6)
{
lean_object* v_binderName_3852_; lean_object* v_binderType_3853_; lean_object* v_body_3854_; lean_object* v___f_3855_; lean_object* v___x_3856_; lean_object* v___x_3857_; 
lean_inc_n(v_toBind_3846_, 2);
v_binderName_3852_ = lean_ctor_get(v_e_3844_, 0);
lean_inc_n(v_binderName_3852_, 2);
v_binderType_3853_ = lean_ctor_get(v_e_3844_, 1);
lean_inc_ref(v_binderType_3853_);
v_body_3854_ = lean_ctor_get(v_e_3844_, 2);
lean_inc_ref(v_body_3854_);
lean_dec_ref_known(v_e_3844_, 3);
lean_inc(v_fieldVal_x3f_3842_);
v___f_3855_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Structure_0__Lean_Meta_instantiateStructDefaultValueFn_x3f_go_x3f___redArg___lam__2), 10, 9);
lean_closure_set(v___f_3855_, 0, v_toPure_3847_);
lean_closure_set(v___f_3855_, 1, v_usedFields_3843_);
lean_closure_set(v___f_3855_, 2, v_binderName_3852_);
lean_closure_set(v___f_3855_, 3, v_body_3854_);
lean_closure_set(v___f_3855_, 4, v_inst_3840_);
lean_closure_set(v___f_3855_, 5, v_inst_3841_);
lean_closure_set(v___f_3855_, 6, v_fieldVal_x3f_3842_);
lean_closure_set(v___f_3855_, 7, v_binderType_3853_);
lean_closure_set(v___f_3855_, 8, v_toBind_3846_);
v___x_3856_ = lean_apply_1(v_fieldVal_x3f_3842_, v_binderName_3852_);
v___x_3857_ = lean_apply_4(v_toBind_3846_, lean_box(0), lean_box(0), v___x_3856_, v___f_3855_);
return v___x_3857_;
}
else
{
lean_object* v___x_3859_; uint8_t v_isShared_3860_; uint8_t v_isSharedCheck_3874_; 
lean_dec(v_fieldVal_x3f_3842_);
lean_dec(v_inst_3841_);
v_isSharedCheck_3874_ = !lean_is_exclusive(v_inst_3840_);
if (v_isSharedCheck_3874_ == 0)
{
lean_object* v_unused_3875_; lean_object* v_unused_3876_; 
v_unused_3875_ = lean_ctor_get(v_inst_3840_, 1);
lean_dec(v_unused_3875_);
v_unused_3876_ = lean_ctor_get(v_inst_3840_, 0);
lean_dec(v_unused_3876_);
v___x_3859_ = v_inst_3840_;
v_isShared_3860_ = v_isSharedCheck_3874_;
goto v_resetjp_3858_;
}
else
{
lean_dec(v_inst_3840_);
v___x_3859_ = lean_box(0);
v_isShared_3860_ = v_isSharedCheck_3874_;
goto v_resetjp_3858_;
}
v_resetjp_3858_:
{
lean_object* v___x_3861_; uint8_t v___x_3862_; 
v___x_3861_ = l_Lean_Expr_cleanupAnnotations(v_e_3844_);
v___x_3862_ = l_Lean_Expr_isApp(v___x_3861_);
if (v___x_3862_ == 0)
{
lean_dec_ref(v___x_3861_);
lean_del_object(v___x_3859_);
goto v___jp_3848_;
}
else
{
lean_object* v___x_3863_; uint8_t v___x_3864_; 
v___x_3863_ = l_Lean_Expr_appFnCleanup___redArg(v___x_3861_);
v___x_3864_ = l_Lean_Expr_isApp(v___x_3863_);
if (v___x_3864_ == 0)
{
lean_dec_ref(v___x_3863_);
lean_dec_ref(v___x_3861_);
lean_del_object(v___x_3859_);
goto v___jp_3848_;
}
else
{
lean_object* v___x_3865_; lean_object* v___x_3866_; uint8_t v___x_3867_; 
v___x_3865_ = l_Lean_Expr_appFnCleanup___redArg(v___x_3863_);
lean_dec_ref(v___x_3863_);
v___x_3866_ = ((lean_object*)(l___private_Lean_Meta_Structure_0__Lean_Meta_instantiateStructDefaultValueFn_x3f_go_x3f___redArg___closed__1));
v___x_3867_ = l_Lean_Expr_isConstOf(v___x_3865_, v___x_3866_);
lean_dec_ref(v___x_3865_);
if (v___x_3867_ == 0)
{
lean_dec_ref(v___x_3861_);
lean_del_object(v___x_3859_);
goto v___jp_3848_;
}
else
{
lean_object* v_arg_3868_; lean_object* v___x_3870_; 
lean_dec_ref(v_e_3844_);
v_arg_3868_ = lean_ctor_get(v___x_3861_, 1);
lean_inc_ref(v_arg_3868_);
lean_dec_ref(v___x_3861_);
if (v_isShared_3860_ == 0)
{
lean_ctor_set(v___x_3859_, 1, v_arg_3868_);
lean_ctor_set(v___x_3859_, 0, v_usedFields_3843_);
v___x_3870_ = v___x_3859_;
goto v_reusejp_3869_;
}
else
{
lean_object* v_reuseFailAlloc_3873_; 
v_reuseFailAlloc_3873_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3873_, 0, v_usedFields_3843_);
lean_ctor_set(v_reuseFailAlloc_3873_, 1, v_arg_3868_);
v___x_3870_ = v_reuseFailAlloc_3873_;
goto v_reusejp_3869_;
}
v_reusejp_3869_:
{
lean_object* v___x_3871_; lean_object* v___x_3872_; 
v___x_3871_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3871_, 0, v___x_3870_);
v___x_3872_ = lean_apply_2(v_toPure_3847_, lean_box(0), v___x_3871_);
return v___x_3872_;
}
}
}
}
}
}
v___jp_3848_:
{
lean_object* v___x_3849_; lean_object* v___x_3850_; lean_object* v___x_3851_; 
v___x_3849_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3849_, 0, v_usedFields_3843_);
lean_ctor_set(v___x_3849_, 1, v_e_3844_);
v___x_3850_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3850_, 0, v___x_3849_);
v___x_3851_ = lean_apply_2(v_toPure_3847_, lean_box(0), v___x_3850_);
return v___x_3851_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Structure_0__Lean_Meta_instantiateStructDefaultValueFn_x3f_go_x3f___redArg___lam__0(lean_object* v_toPure_3877_, lean_object* v_usedFields_3878_, lean_object* v_binderName_3879_, lean_object* v_body_3880_, lean_object* v_val_3881_, lean_object* v_inst_3882_, lean_object* v_inst_3883_, lean_object* v_fieldVal_x3f_3884_, uint8_t v_____do__lift_3885_){
_start:
{
if (v_____do__lift_3885_ == 0)
{
lean_object* v___x_3886_; lean_object* v___x_3887_; 
lean_dec(v_fieldVal_x3f_3884_);
lean_dec(v_inst_3883_);
lean_dec_ref(v_inst_3882_);
lean_dec(v_binderName_3879_);
lean_dec(v_usedFields_3878_);
v___x_3886_ = lean_box(0);
v___x_3887_ = lean_apply_2(v_toPure_3877_, lean_box(0), v___x_3886_);
return v___x_3887_;
}
else
{
lean_object* v___x_3888_; lean_object* v___x_3889_; lean_object* v___x_3890_; 
lean_dec(v_toPure_3877_);
v___x_3888_ = l_Lean_NameSet_insert(v_usedFields_3878_, v_binderName_3879_);
v___x_3889_ = lean_expr_instantiate1(v_body_3880_, v_val_3881_);
v___x_3890_ = l___private_Lean_Meta_Structure_0__Lean_Meta_instantiateStructDefaultValueFn_x3f_go_x3f___redArg(v_inst_3882_, v_inst_3883_, v_fieldVal_x3f_3884_, v___x_3888_, v___x_3889_);
return v___x_3890_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Structure_0__Lean_Meta_instantiateStructDefaultValueFn_x3f_go_x3f(lean_object* v_m_3891_, lean_object* v_inst_3892_, lean_object* v_inst_3893_, lean_object* v_fieldVal_x3f_3894_, lean_object* v_usedFields_3895_, lean_object* v_e_3896_){
_start:
{
lean_object* v___x_3897_; 
v___x_3897_ = l___private_Lean_Meta_Structure_0__Lean_Meta_instantiateStructDefaultValueFn_x3f_go_x3f___redArg(v_inst_3892_, v_inst_3893_, v_fieldVal_x3f_3894_, v_usedFields_3895_, v_e_3896_);
return v___x_3897_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_instantiateStructDefaultValueFn_x3f___redArg___lam__0(lean_object* v_inst_3898_, lean_object* v_inst_3899_, lean_object* v_fieldVal_x3f_3900_, lean_object* v_toPure_3901_, lean_object* v_____s_3902_){
_start:
{
lean_object* v_fst_3903_; 
v_fst_3903_ = lean_ctor_get(v_____s_3902_, 0);
if (lean_obj_tag(v_fst_3903_) == 0)
{
lean_object* v_snd_3904_; lean_object* v___x_3905_; lean_object* v___x_3906_; 
lean_dec(v_toPure_3901_);
v_snd_3904_ = lean_ctor_get(v_____s_3902_, 1);
lean_inc(v_snd_3904_);
lean_dec_ref(v_____s_3902_);
v___x_3905_ = l_Lean_NameSet_empty;
v___x_3906_ = l___private_Lean_Meta_Structure_0__Lean_Meta_instantiateStructDefaultValueFn_x3f_go_x3f___redArg(v_inst_3898_, v_inst_3899_, v_fieldVal_x3f_3900_, v___x_3905_, v_snd_3904_);
return v___x_3906_;
}
else
{
lean_object* v_val_3907_; lean_object* v___x_3908_; 
lean_inc_ref(v_fst_3903_);
lean_dec_ref(v_____s_3902_);
lean_dec(v_fieldVal_x3f_3900_);
lean_dec(v_inst_3899_);
lean_dec_ref(v_inst_3898_);
v_val_3907_ = lean_ctor_get(v_fst_3903_, 0);
lean_inc(v_val_3907_);
lean_dec_ref_known(v_fst_3903_, 1);
v___x_3908_ = lean_apply_2(v_toPure_3901_, lean_box(0), v_val_3907_);
return v___x_3908_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_instantiateStructDefaultValueFn_x3f___redArg___lam__1(lean_object* v_body_3909_, lean_object* v_a_3910_, lean_object* v___x_3911_, lean_object* v_toPure_3912_, lean_object* v_____r_3913_){
_start:
{
lean_object* v___x_3914_; lean_object* v___x_3915_; lean_object* v___x_3916_; lean_object* v___x_3917_; 
v___x_3914_ = lean_expr_instantiate1(v_body_3909_, v_a_3910_);
v___x_3915_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3915_, 0, v___x_3911_);
lean_ctor_set(v___x_3915_, 1, v___x_3914_);
v___x_3916_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3916_, 0, v___x_3915_);
v___x_3917_ = lean_apply_2(v_toPure_3912_, lean_box(0), v___x_3916_);
return v___x_3917_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_instantiateStructDefaultValueFn_x3f___redArg___lam__1___boxed(lean_object* v_body_3918_, lean_object* v_a_3919_, lean_object* v___x_3920_, lean_object* v_toPure_3921_, lean_object* v_____r_3922_){
_start:
{
lean_object* v_res_3923_; 
v_res_3923_ = l_Lean_Meta_instantiateStructDefaultValueFn_x3f___redArg___lam__1(v_body_3918_, v_a_3919_, v___x_3920_, v_toPure_3921_, v_____r_3922_);
lean_dec_ref(v_a_3919_);
lean_dec_ref(v_body_3918_);
return v_res_3923_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_instantiateStructDefaultValueFn_x3f___redArg___lam__2(lean_object* v_snd_3926_, lean_object* v_toPure_3927_, lean_object* v___f_3928_, uint8_t v_____do__lift_3929_){
_start:
{
if (v_____do__lift_3929_ == 0)
{
lean_object* v___x_3930_; lean_object* v___x_3931_; lean_object* v___x_3932_; lean_object* v___x_3933_; 
lean_dec(v___f_3928_);
v___x_3930_ = ((lean_object*)(l_Lean_Meta_instantiateStructDefaultValueFn_x3f___redArg___lam__2___closed__0));
v___x_3931_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3931_, 0, v___x_3930_);
lean_ctor_set(v___x_3931_, 1, v_snd_3926_);
v___x_3932_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3932_, 0, v___x_3931_);
v___x_3933_ = lean_apply_2(v_toPure_3927_, lean_box(0), v___x_3932_);
return v___x_3933_;
}
else
{
lean_object* v___x_3934_; lean_object* v___x_3935_; 
lean_dec(v_toPure_3927_);
lean_dec(v_snd_3926_);
v___x_3934_ = lean_box(0);
v___x_3935_ = lean_apply_1(v___f_3928_, v___x_3934_);
return v___x_3935_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_instantiateStructDefaultValueFn_x3f___redArg___lam__2___boxed(lean_object* v_snd_3936_, lean_object* v_toPure_3937_, lean_object* v___f_3938_, lean_object* v_____do__lift_3939_){
_start:
{
uint8_t v_____do__lift_565__boxed_3940_; lean_object* v_res_3941_; 
v_____do__lift_565__boxed_3940_ = lean_unbox(v_____do__lift_3939_);
v_res_3941_ = l_Lean_Meta_instantiateStructDefaultValueFn_x3f___redArg___lam__2(v_snd_3936_, v_toPure_3937_, v___f_3938_, v_____do__lift_565__boxed_3940_);
return v_res_3941_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_instantiateStructDefaultValueFn_x3f___redArg___lam__3(lean_object* v_binderType_3942_, lean_object* v_inst_3943_, lean_object* v_toBind_3944_, lean_object* v___f_3945_, lean_object* v_____do__lift_3946_){
_start:
{
lean_object* v___x_3947_; lean_object* v___x_3948_; lean_object* v___x_3949_; 
v___x_3947_ = lean_alloc_closure((void*)(l_Lean_Meta_isDefEq___boxed), 7, 2);
lean_closure_set(v___x_3947_, 0, v_____do__lift_3946_);
lean_closure_set(v___x_3947_, 1, v_binderType_3942_);
v___x_3948_ = lean_apply_2(v_inst_3943_, lean_box(0), v___x_3947_);
v___x_3949_ = lean_apply_4(v_toBind_3944_, lean_box(0), lean_box(0), v___x_3948_, v___f_3945_);
return v___x_3949_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_instantiateStructDefaultValueFn_x3f___redArg___lam__4(lean_object* v___x_3950_, lean_object* v_toPure_3951_, lean_object* v_levels_x3f_3952_, lean_object* v_inst_3953_, lean_object* v_toBind_3954_, lean_object* v_a_3955_, lean_object* v_x_3956_, lean_object* v___y_3957_){
_start:
{
lean_object* v_snd_3958_; lean_object* v___x_3960_; uint8_t v_isShared_3961_; uint8_t v_isSharedCheck_3978_; 
v_snd_3958_ = lean_ctor_get(v___y_3957_, 1);
v_isSharedCheck_3978_ = !lean_is_exclusive(v___y_3957_);
if (v_isSharedCheck_3978_ == 0)
{
lean_object* v_unused_3979_; 
v_unused_3979_ = lean_ctor_get(v___y_3957_, 0);
lean_dec(v_unused_3979_);
v___x_3960_ = v___y_3957_;
v_isShared_3961_ = v_isSharedCheck_3978_;
goto v_resetjp_3959_;
}
else
{
lean_inc(v_snd_3958_);
lean_dec(v___y_3957_);
v___x_3960_ = lean_box(0);
v_isShared_3961_ = v_isSharedCheck_3978_;
goto v_resetjp_3959_;
}
v_resetjp_3959_:
{
if (lean_obj_tag(v_snd_3958_) == 6)
{
lean_object* v_binderType_3962_; lean_object* v_body_3963_; lean_object* v___f_3964_; 
lean_del_object(v___x_3960_);
v_binderType_3962_ = lean_ctor_get(v_snd_3958_, 1);
lean_inc_ref(v_binderType_3962_);
v_body_3963_ = lean_ctor_get(v_snd_3958_, 2);
lean_inc(v_toPure_3951_);
lean_inc(v___x_3950_);
lean_inc_ref(v_a_3955_);
lean_inc_ref(v_body_3963_);
v___f_3964_ = lean_alloc_closure((void*)(l_Lean_Meta_instantiateStructDefaultValueFn_x3f___redArg___lam__1___boxed), 5, 4);
lean_closure_set(v___f_3964_, 0, v_body_3963_);
lean_closure_set(v___f_3964_, 1, v_a_3955_);
lean_closure_set(v___f_3964_, 2, v___x_3950_);
lean_closure_set(v___f_3964_, 3, v_toPure_3951_);
if (lean_obj_tag(v_levels_x3f_3952_) == 0)
{
lean_object* v___f_3965_; lean_object* v___f_3966_; lean_object* v___x_3967_; lean_object* v___x_3968_; lean_object* v___x_3969_; 
lean_dec(v___x_3950_);
v___f_3965_ = lean_alloc_closure((void*)(l_Lean_Meta_instantiateStructDefaultValueFn_x3f___redArg___lam__2___boxed), 4, 3);
lean_closure_set(v___f_3965_, 0, v_snd_3958_);
lean_closure_set(v___f_3965_, 1, v_toPure_3951_);
lean_closure_set(v___f_3965_, 2, v___f_3964_);
lean_inc(v_toBind_3954_);
lean_inc(v_inst_3953_);
v___f_3966_ = lean_alloc_closure((void*)(l_Lean_Meta_instantiateStructDefaultValueFn_x3f___redArg___lam__3), 5, 4);
lean_closure_set(v___f_3966_, 0, v_binderType_3962_);
lean_closure_set(v___f_3966_, 1, v_inst_3953_);
lean_closure_set(v___f_3966_, 2, v_toBind_3954_);
lean_closure_set(v___f_3966_, 3, v___f_3965_);
v___x_3967_ = lean_alloc_closure((void*)(l_Lean_Meta_inferType___boxed), 6, 1);
lean_closure_set(v___x_3967_, 0, v_a_3955_);
v___x_3968_ = lean_apply_2(v_inst_3953_, lean_box(0), v___x_3967_);
v___x_3969_ = lean_apply_4(v_toBind_3954_, lean_box(0), lean_box(0), v___x_3968_, v___f_3966_);
return v___x_3969_;
}
else
{
lean_object* v___x_3970_; lean_object* v___x_3971_; 
lean_inc_ref(v_body_3963_);
lean_dec_ref(v___f_3964_);
lean_dec_ref_known(v_snd_3958_, 3);
lean_dec_ref(v_binderType_3962_);
lean_dec(v_toBind_3954_);
lean_dec(v_inst_3953_);
v___x_3970_ = lean_box(0);
v___x_3971_ = l_Lean_Meta_instantiateStructDefaultValueFn_x3f___redArg___lam__1(v_body_3963_, v_a_3955_, v___x_3950_, v_toPure_3951_, v___x_3970_);
lean_dec_ref(v_a_3955_);
lean_dec_ref(v_body_3963_);
return v___x_3971_;
}
}
else
{
lean_object* v___x_3972_; lean_object* v___x_3974_; 
lean_dec_ref(v_a_3955_);
lean_dec(v_toBind_3954_);
lean_dec(v_inst_3953_);
lean_dec(v___x_3950_);
v___x_3972_ = ((lean_object*)(l_Lean_Meta_instantiateStructDefaultValueFn_x3f___redArg___lam__2___closed__0));
if (v_isShared_3961_ == 0)
{
lean_ctor_set(v___x_3960_, 0, v___x_3972_);
v___x_3974_ = v___x_3960_;
goto v_reusejp_3973_;
}
else
{
lean_object* v_reuseFailAlloc_3977_; 
v_reuseFailAlloc_3977_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3977_, 0, v___x_3972_);
lean_ctor_set(v_reuseFailAlloc_3977_, 1, v_snd_3958_);
v___x_3974_ = v_reuseFailAlloc_3977_;
goto v_reusejp_3973_;
}
v_reusejp_3973_:
{
lean_object* v___x_3975_; lean_object* v___x_3976_; 
v___x_3975_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3975_, 0, v___x_3974_);
v___x_3976_ = lean_apply_2(v_toPure_3951_, lean_box(0), v___x_3975_);
return v___x_3976_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_instantiateStructDefaultValueFn_x3f___redArg___lam__4___boxed(lean_object* v___x_3980_, lean_object* v_toPure_3981_, lean_object* v_levels_x3f_3982_, lean_object* v_inst_3983_, lean_object* v_toBind_3984_, lean_object* v_a_3985_, lean_object* v_x_3986_, lean_object* v___y_3987_){
_start:
{
lean_object* v_res_3988_; 
v_res_3988_ = l_Lean_Meta_instantiateStructDefaultValueFn_x3f___redArg___lam__4(v___x_3980_, v_toPure_3981_, v_levels_x3f_3982_, v_inst_3983_, v_toBind_3984_, v_a_3985_, v_x_3986_, v___y_3987_);
lean_dec(v_levels_x3f_3982_);
return v_res_3988_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_instantiateStructDefaultValueFn_x3f___redArg___lam__5(lean_object* v_toPure_3989_, lean_object* v_levels_x3f_3990_, lean_object* v_inst_3991_, lean_object* v_toBind_3992_, lean_object* v_params_3993_, lean_object* v_inst_3994_, lean_object* v___f_3995_, lean_object* v_val_3996_){
_start:
{
lean_object* v___x_3997_; lean_object* v___f_3998_; lean_object* v___x_3999_; size_t v_sz_4000_; size_t v___x_4001_; lean_object* v___x_4002_; lean_object* v___x_4003_; 
v___x_3997_ = lean_box(0);
lean_inc(v_toBind_3992_);
v___f_3998_ = lean_alloc_closure((void*)(l_Lean_Meta_instantiateStructDefaultValueFn_x3f___redArg___lam__4___boxed), 8, 5);
lean_closure_set(v___f_3998_, 0, v___x_3997_);
lean_closure_set(v___f_3998_, 1, v_toPure_3989_);
lean_closure_set(v___f_3998_, 2, v_levels_x3f_3990_);
lean_closure_set(v___f_3998_, 3, v_inst_3991_);
lean_closure_set(v___f_3998_, 4, v_toBind_3992_);
v___x_3999_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3999_, 0, v___x_3997_);
lean_ctor_set(v___x_3999_, 1, v_val_3996_);
v_sz_4000_ = lean_array_size(v_params_3993_);
v___x_4001_ = ((size_t)0ULL);
v___x_4002_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop(lean_box(0), lean_box(0), lean_box(0), v_inst_3994_, v_params_3993_, v___f_3998_, v_sz_4000_, v___x_4001_, v___x_3999_);
v___x_4003_ = lean_apply_4(v_toBind_3992_, lean_box(0), lean_box(0), v___x_4002_, v___f_3995_);
return v___x_4003_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_instantiateStructDefaultValueFn_x3f___redArg___lam__6(lean_object* v_cinfo_4004_, lean_object* v_us_4005_, uint8_t v___x_4006_, lean_object* v___y_4007_, lean_object* v___y_4008_, lean_object* v___y_4009_, lean_object* v___y_4010_){
_start:
{
lean_object* v___x_4012_; 
v___x_4012_ = l_Lean_Core_instantiateValueLevelParams(v_cinfo_4004_, v_us_4005_, v___x_4006_, v___y_4009_, v___y_4010_);
return v___x_4012_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_instantiateStructDefaultValueFn_x3f___redArg___lam__6___boxed(lean_object* v_cinfo_4013_, lean_object* v_us_4014_, lean_object* v___x_4015_, lean_object* v___y_4016_, lean_object* v___y_4017_, lean_object* v___y_4018_, lean_object* v___y_4019_, lean_object* v___y_4020_){
_start:
{
uint8_t v___x_676__boxed_4021_; lean_object* v_res_4022_; 
v___x_676__boxed_4021_ = lean_unbox(v___x_4015_);
v_res_4022_ = l_Lean_Meta_instantiateStructDefaultValueFn_x3f___redArg___lam__6(v_cinfo_4013_, v_us_4014_, v___x_676__boxed_4021_, v___y_4016_, v___y_4017_, v___y_4018_, v___y_4019_);
lean_dec(v___y_4019_);
lean_dec_ref(v___y_4018_);
lean_dec(v___y_4017_);
lean_dec_ref(v___y_4016_);
lean_dec_ref(v_cinfo_4013_);
return v_res_4022_;
}
}
static lean_object* _init_l_Lean_Meta_instantiateStructDefaultValueFn_x3f___redArg___lam__7___closed__3(void){
_start:
{
lean_object* v___x_4026_; lean_object* v___x_4027_; lean_object* v___x_4028_; lean_object* v___x_4029_; lean_object* v___x_4030_; lean_object* v___x_4031_; 
v___x_4026_ = ((lean_object*)(l_Lean_Meta_instantiateStructDefaultValueFn_x3f___redArg___lam__7___closed__2));
v___x_4027_ = lean_unsigned_to_nat(2u);
v___x_4028_ = lean_unsigned_to_nat(202u);
v___x_4029_ = ((lean_object*)(l_Lean_Meta_instantiateStructDefaultValueFn_x3f___redArg___lam__7___closed__1));
v___x_4030_ = ((lean_object*)(l_Lean_Meta_instantiateStructDefaultValueFn_x3f___redArg___lam__7___closed__0));
v___x_4031_ = l_mkPanicMessageWithDecl(v___x_4030_, v___x_4029_, v___x_4028_, v___x_4027_, v___x_4026_);
return v___x_4031_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_instantiateStructDefaultValueFn_x3f___redArg___lam__7(lean_object* v_cinfo_4032_, lean_object* v___x_4033_, lean_object* v_inst_4034_, lean_object* v_toBind_4035_, lean_object* v___f_4036_, lean_object* v_us_4037_){
_start:
{
lean_object* v___x_4038_; lean_object* v___x_4039_; lean_object* v___x_4040_; uint8_t v___x_4041_; 
v___x_4038_ = l_List_lengthTR___redArg(v_us_4037_);
v___x_4039_ = l_Lean_ConstantInfo_levelParams(v_cinfo_4032_);
v___x_4040_ = l_List_lengthTR___redArg(v___x_4039_);
lean_dec(v___x_4039_);
v___x_4041_ = lean_nat_dec_eq(v___x_4038_, v___x_4040_);
lean_dec(v___x_4040_);
lean_dec(v___x_4038_);
if (v___x_4041_ == 0)
{
lean_object* v___x_4042_; lean_object* v___x_4043_; 
lean_dec(v_us_4037_);
lean_dec(v___f_4036_);
lean_dec(v_toBind_4035_);
lean_dec(v_inst_4034_);
lean_dec_ref(v_cinfo_4032_);
v___x_4042_ = lean_obj_once(&l_Lean_Meta_instantiateStructDefaultValueFn_x3f___redArg___lam__7___closed__3, &l_Lean_Meta_instantiateStructDefaultValueFn_x3f___redArg___lam__7___closed__3_once, _init_l_Lean_Meta_instantiateStructDefaultValueFn_x3f___redArg___lam__7___closed__3);
v___x_4043_ = l_panic___redArg(v___x_4033_, v___x_4042_);
return v___x_4043_;
}
else
{
uint8_t v___x_4044_; lean_object* v___x_4045_; lean_object* v___f_4046_; lean_object* v___x_4047_; lean_object* v___x_4048_; 
v___x_4044_ = 0;
v___x_4045_ = lean_box(v___x_4044_);
v___f_4046_ = lean_alloc_closure((void*)(l_Lean_Meta_instantiateStructDefaultValueFn_x3f___redArg___lam__6___boxed), 8, 3);
lean_closure_set(v___f_4046_, 0, v_cinfo_4032_);
lean_closure_set(v___f_4046_, 1, v_us_4037_);
lean_closure_set(v___f_4046_, 2, v___x_4045_);
v___x_4047_ = lean_apply_2(v_inst_4034_, lean_box(0), v___f_4046_);
v___x_4048_ = lean_apply_4(v_toBind_4035_, lean_box(0), lean_box(0), v___x_4047_, v___f_4036_);
return v___x_4048_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_instantiateStructDefaultValueFn_x3f___redArg___lam__7___boxed(lean_object* v_cinfo_4049_, lean_object* v___x_4050_, lean_object* v_inst_4051_, lean_object* v_toBind_4052_, lean_object* v___f_4053_, lean_object* v_us_4054_){
_start:
{
lean_object* v_res_4055_; 
v_res_4055_ = l_Lean_Meta_instantiateStructDefaultValueFn_x3f___redArg___lam__7(v_cinfo_4049_, v___x_4050_, v_inst_4051_, v_toBind_4052_, v___f_4053_, v_us_4054_);
lean_dec(v___x_4050_);
return v_res_4055_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_instantiateStructDefaultValueFn_x3f___redArg___lam__8(lean_object* v___x_4056_, lean_object* v_inst_4057_, lean_object* v_toBind_4058_, lean_object* v___f_4059_, lean_object* v_levels_x3f_4060_, lean_object* v_toPure_4061_, lean_object* v_cinfo_4062_){
_start:
{
lean_object* v___f_4063_; 
lean_inc(v_toBind_4058_);
lean_inc(v_inst_4057_);
lean_inc_ref(v_cinfo_4062_);
v___f_4063_ = lean_alloc_closure((void*)(l_Lean_Meta_instantiateStructDefaultValueFn_x3f___redArg___lam__7___boxed), 6, 5);
lean_closure_set(v___f_4063_, 0, v_cinfo_4062_);
lean_closure_set(v___f_4063_, 1, v___x_4056_);
lean_closure_set(v___f_4063_, 2, v_inst_4057_);
lean_closure_set(v___f_4063_, 3, v_toBind_4058_);
lean_closure_set(v___f_4063_, 4, v___f_4059_);
if (lean_obj_tag(v_levels_x3f_4060_) == 0)
{
lean_object* v___x_4064_; lean_object* v___x_4065_; lean_object* v___x_4066_; 
lean_dec(v_toPure_4061_);
v___x_4064_ = lean_alloc_closure((void*)(l_Lean_Meta_mkFreshLevelMVarsFor___boxed), 6, 1);
lean_closure_set(v___x_4064_, 0, v_cinfo_4062_);
v___x_4065_ = lean_apply_2(v_inst_4057_, lean_box(0), v___x_4064_);
v___x_4066_ = lean_apply_4(v_toBind_4058_, lean_box(0), lean_box(0), v___x_4065_, v___f_4063_);
return v___x_4066_;
}
else
{
lean_object* v_val_4067_; lean_object* v___x_4068_; lean_object* v___x_4069_; 
lean_dec_ref(v_cinfo_4062_);
lean_dec(v_inst_4057_);
v_val_4067_ = lean_ctor_get(v_levels_x3f_4060_, 0);
lean_inc(v_val_4067_);
lean_dec_ref_known(v_levels_x3f_4060_, 1);
v___x_4068_ = lean_apply_2(v_toPure_4061_, lean_box(0), v_val_4067_);
v___x_4069_ = lean_apply_4(v_toBind_4058_, lean_box(0), lean_box(0), v___x_4068_, v___f_4063_);
return v___x_4069_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_instantiateStructDefaultValueFn_x3f___redArg(lean_object* v_inst_4070_, lean_object* v_inst_4071_, lean_object* v_inst_4072_, lean_object* v_inst_4073_, lean_object* v_defaultFn_4074_, lean_object* v_levels_x3f_4075_, lean_object* v_params_4076_, lean_object* v_fieldVal_x3f_4077_){
_start:
{
lean_object* v_toApplicative_4078_; lean_object* v_toBind_4079_; lean_object* v_toPure_4080_; lean_object* v___x_4081_; lean_object* v___x_4082_; lean_object* v___f_4083_; lean_object* v___f_4084_; lean_object* v___x_4085_; lean_object* v___f_4086_; lean_object* v___x_4087_; 
v_toApplicative_4078_ = lean_ctor_get(v_inst_4070_, 0);
v_toBind_4079_ = lean_ctor_get(v_inst_4070_, 1);
lean_inc_n(v_toBind_4079_, 3);
v_toPure_4080_ = lean_ctor_get(v_toApplicative_4078_, 1);
lean_inc_n(v_toPure_4080_, 3);
v___x_4081_ = lean_box(0);
lean_inc_ref_n(v_inst_4070_, 3);
v___x_4082_ = l_Lean_getConstInfo___redArg(v_inst_4070_, v_inst_4071_, v_inst_4072_, v_defaultFn_4074_);
lean_inc_n(v_inst_4073_, 2);
v___f_4083_ = lean_alloc_closure((void*)(l_Lean_Meta_instantiateStructDefaultValueFn_x3f___redArg___lam__0), 5, 4);
lean_closure_set(v___f_4083_, 0, v_inst_4070_);
lean_closure_set(v___f_4083_, 1, v_inst_4073_);
lean_closure_set(v___f_4083_, 2, v_fieldVal_x3f_4077_);
lean_closure_set(v___f_4083_, 3, v_toPure_4080_);
lean_inc(v_levels_x3f_4075_);
v___f_4084_ = lean_alloc_closure((void*)(l_Lean_Meta_instantiateStructDefaultValueFn_x3f___redArg___lam__5), 8, 7);
lean_closure_set(v___f_4084_, 0, v_toPure_4080_);
lean_closure_set(v___f_4084_, 1, v_levels_x3f_4075_);
lean_closure_set(v___f_4084_, 2, v_inst_4073_);
lean_closure_set(v___f_4084_, 3, v_toBind_4079_);
lean_closure_set(v___f_4084_, 4, v_params_4076_);
lean_closure_set(v___f_4084_, 5, v_inst_4070_);
lean_closure_set(v___f_4084_, 6, v___f_4083_);
v___x_4085_ = l_instInhabitedOfMonad___redArg(v_inst_4070_, v___x_4081_);
v___f_4086_ = lean_alloc_closure((void*)(l_Lean_Meta_instantiateStructDefaultValueFn_x3f___redArg___lam__8), 7, 6);
lean_closure_set(v___f_4086_, 0, v___x_4085_);
lean_closure_set(v___f_4086_, 1, v_inst_4073_);
lean_closure_set(v___f_4086_, 2, v_toBind_4079_);
lean_closure_set(v___f_4086_, 3, v___f_4084_);
lean_closure_set(v___f_4086_, 4, v_levels_x3f_4075_);
lean_closure_set(v___f_4086_, 5, v_toPure_4080_);
v___x_4087_ = lean_apply_4(v_toBind_4079_, lean_box(0), lean_box(0), v___x_4082_, v___f_4086_);
return v___x_4087_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_instantiateStructDefaultValueFn_x3f(lean_object* v_m_4088_, lean_object* v_inst_4089_, lean_object* v_inst_4090_, lean_object* v_inst_4091_, lean_object* v_inst_4092_, lean_object* v_inst_4093_, lean_object* v_defaultFn_4094_, lean_object* v_levels_x3f_4095_, lean_object* v_params_4096_, lean_object* v_fieldVal_x3f_4097_){
_start:
{
lean_object* v___x_4098_; 
v___x_4098_ = l_Lean_Meta_instantiateStructDefaultValueFn_x3f___redArg(v_inst_4089_, v_inst_4090_, v_inst_4091_, v_inst_4092_, v_defaultFn_4094_, v_levels_x3f_4095_, v_params_4096_, v_fieldVal_x3f_4097_);
return v___x_4098_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_instantiateStructDefaultValueFn_x3f___boxed(lean_object* v_m_4099_, lean_object* v_inst_4100_, lean_object* v_inst_4101_, lean_object* v_inst_4102_, lean_object* v_inst_4103_, lean_object* v_inst_4104_, lean_object* v_defaultFn_4105_, lean_object* v_levels_x3f_4106_, lean_object* v_params_4107_, lean_object* v_fieldVal_x3f_4108_){
_start:
{
lean_object* v_res_4109_; 
v_res_4109_ = l_Lean_Meta_instantiateStructDefaultValueFn_x3f(v_m_4099_, v_inst_4100_, v_inst_4101_, v_inst_4102_, v_inst_4103_, v_inst_4104_, v_defaultFn_4105_, v_levels_x3f_4106_, v_params_4107_, v_fieldVal_x3f_4108_);
lean_dec_ref(v_inst_4104_);
return v_res_4109_;
}
}
lean_object* runtime_initialize_Lean_AddDecl(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_AppBuilder(uint8_t builtin);
lean_object* runtime_initialize_Lean_Structure(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_Transform(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lean_Meta_Structure(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Lean_AddDecl(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_AppBuilder(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Structure(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Transform(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lean_Meta_Structure(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Lean_AddDecl(uint8_t builtin);
lean_object* initialize_Lean_Meta_AppBuilder(uint8_t builtin);
lean_object* initialize_Lean_Structure(uint8_t builtin);
lean_object* initialize_Lean_Meta_Transform(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lean_Meta_Structure(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Lean_AddDecl(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_AppBuilder(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Structure(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_Transform(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Structure(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lean_Meta_Structure(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lean_Meta_Structure(builtin);
}
#ifdef __cplusplus
}
#endif
