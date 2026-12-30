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
lean_object* l_Lean_Name_mkStr1(lean_object*);
struct lean_results_1 {
lean_object* v0;
uint8_t v1;
};
struct lean_results_1 l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalDeclImp(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_array_push(lean_object*, lean_object*);
size_t lean_array_size(lean_object*);
size_t lean_usize_add(size_t, size_t);
uint8_t lean_usize_dec_lt(size_t, size_t);
lean_object* lean_array_uget_borrowed(lean_object*, size_t);
lean_object* l_Lean_Expr_fvarId_x21(lean_object*);
struct lean_results_1 l_Lean_FVarId_getDecl___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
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
struct lean_results_1 l_Lean_addDecl(lean_object*, uint8_t, lean_object*, lean_object*);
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
struct lean_results_1 l_Lean_Meta_isProp(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
extern lean_object* l_Lean_maxRecDepthErrorMessage;
lean_object* lean_expr_instantiate_rev(lean_object*, lean_object*);
lean_object* l_ST_Prim_Ref_get___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
uint64_t l_Lean_ExprStructEq_hash(lean_object*);
uint64_t lean_uint64_shift_right(uint64_t, uint64_t);
uint64_t lean_uint64_xor(uint64_t, uint64_t);
size_t lean_uint64_to_usize(uint64_t);
size_t lean_usize_of_nat(lean_object*);
size_t lean_usize_sub(size_t, size_t);
size_t lean_usize_land(size_t, size_t);
uint8_t l_Lean_ExprStructEq_beq(lean_object*, lean_object*);
lean_object* lean_array_uget(lean_object*, size_t);
lean_object* lean_array_uset(lean_object*, size_t, lean_object*);
struct lean_results_1 l_Lean_Meta_getFunInfoNArgs(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_array_fset(lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Core_checkSystem(lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_Expr_isConst(lean_object*);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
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
lean_object* l_Lean_Name_mkStr2(lean_object*, lean_object*);
lean_object* lean_nat_mul(lean_object*, lean_object*);
lean_object* lean_nat_div(lean_object*, lean_object*);
lean_object* lean_mk_array(lean_object*, lean_object*);
lean_object* lean_array_propagate_mark(lean_object*, lean_object*);
lean_object* lean_ensure_exclusive_array(lean_object*);
lean_object* lean_array_fset_exclusive_no_dec(lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_mkForallFVars(lean_object*, lean_object*, uint8_t, uint8_t, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_isDefEq___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_inferType___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*);
struct lean_results_1 l___private_Lean_Meta_Basic_0__Lean_Meta_withNewMCtxDepthImp(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
extern lean_object* l_Lean_NameSet_empty;
lean_object* l_Lean_NameSet_insert(lean_object*, lean_object*);
lean_object* l_Lean_Expr_cleanupAnnotations(lean_object*);
lean_object* l_Lean_Expr_appFnCleanup___redArg(lean_object*);
uint8_t l_Lean_Expr_isConstOf(lean_object*, lean_object*);
lean_object* l_Lean_ConstantInfo_levelParams(lean_object*);
lean_object* l_mkPanicMessageWithDecl(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_panic___redArg(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Core_instantiateValueLevelParams(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*);
lean_object* lean_array_fget(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_isExprDefEqGuarded(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_ST_Prim_mkRef___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_getConstInfo___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_instInhabitedOfMonad___redArg(lean_object*, lean_object*);
lean_object* l_Lean_Meta_mkFreshLevelMVarsFor___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
lean_object* l_Array_extract___redArg(lean_object*, lean_object*, lean_object*);
lean_object* lean_array_get_borrowed(lean_object*, lean_object*, lean_object*);
lean_object* l_Array_toSubarray___redArg(lean_object*, lean_object*, lean_object*);
lean_object* lean_infer_type(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_whnf(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t lean_name_eq(lean_object*, lean_object*);
uint8_t lean_expr_eqv(lean_object*, lean_object*);
lean_object* l_Lean_Environment_getProjectionFnInfo_x3f(lean_object*, lean_object*);
lean_object* l_Lean_Expr_appArg_x21(lean_object*);
lean_object* l_Lean_Expr_appFn_x21(lean_object*);
uint8_t l_Lean_Expr_hasMVar(lean_object*);
lean_object* l_Lean_instantiateExprMVars___at___00Lean_instantiateMVarsCore_spec__0(lean_object*, lean_object*);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
lean_object* l_Lean_isInductiveCore_x3f(lean_object*, lean_object*);
struct lean_results_1 l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalContextImp(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_isStructure(lean_object*, lean_object*);
lean_object* l_List_head_x21___redArg(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_isPropFormerType(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_List_reverse___redArg(lean_object*);
lean_object* l_Lean_mkLevelParam(lean_object*);
struct lean_results_1 l___private_Lean_Meta_Basic_0__Lean_Meta_forallTelescopeReducingAux(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_InductiveVal_numCtors(lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_Meta_getStructureName_spec__0_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_Meta_getStructureName_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_Meta_getStructureName_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_getStructureName(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_getStructureName___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_Meta_getStructureName_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT struct lean_results_1 l_Lean_mkDefinitionValInferringUnsafe___at___00Lean_Meta_mkProjections_spec__6___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkDefinitionValInferringUnsafe___at___00Lean_Meta_mkProjections_spec__6___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_mkDefinitionValInferringUnsafe___at___00Lean_Meta_mkProjections_spec__6(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkDefinitionValInferringUnsafe___at___00Lean_Meta_mkProjections_spec__6___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDecl___at___00Lean_Meta_mkProjections_spec__11___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00Lean_Meta_mkProjections_spec__11___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDecl___at___00Lean_Meta_mkProjections_spec__11___redArg(lean_object*, uint8_t, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00Lean_Meta_mkProjections_spec__11___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDecl___at___00Lean_Meta_mkProjections_spec__11(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00Lean_Meta_mkProjections_spec__11___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_forallBoundedTelescope___at___00Lean_Meta_mkProjections_spec__12___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_forallBoundedTelescope___at___00Lean_Meta_mkProjections_spec__12___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_forallBoundedTelescope___at___00Lean_Meta_mkProjections_spec__12___redArg(lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_forallBoundedTelescope___at___00Lean_Meta_mkProjections_spec__12___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_forallBoundedTelescope___at___00Lean_Meta_mkProjections_spec__12(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_forallBoundedTelescope___at___00Lean_Meta_mkProjections_spec__12___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLCtx___at___00Lean_Meta_mkProjections_spec__13___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLCtx___at___00Lean_Meta_mkProjections_spec__13___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLCtx___at___00Lean_Meta_mkProjections_spec__13(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLCtx___at___00Lean_Meta_mkProjections_spec__13___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_mkProjections_spec__9_spec__12___redArg___lam__0(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT struct lean_results_1 l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_mkProjections_spec__9_spec__12___redArg(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_mkProjections_spec__9_spec__12___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_withoutExporting___at___00Lean_Meta_mkProjections_spec__9___redArg(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_withoutExporting___at___00Lean_Meta_mkProjections_spec__9___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwErrorAt___at___00Lean_Meta_mkProjections_spec__8___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwErrorAt___at___00Lean_Meta_mkProjections_spec__8___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00Lean_Meta_mkProjections_spec__7_spec__9___redArg(lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00Lean_Meta_mkProjections_spec__7_spec__9___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_setReducibleAttribute___at___00Lean_Meta_mkProjections_spec__7(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_mkProjections_spec__10___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_mkProjections_spec__10___redArg___lam__0___boxed(lean_object**);
static const lean_string_object l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_mkProjections_spec__10___redArg___lam__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 33, .m_capacity = 33, .m_length = 32, .m_data = "`, not enough constructor fields"};
static const lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_mkProjections_spec__10___redArg___lam__1___closed__0 = (const lean_object*)&l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_mkProjections_spec__10___redArg___lam__1___closed__0_value;
static lean_once_cell_t l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_mkProjections_spec__10___redArg___lam__1___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_mkProjections_spec__10___redArg___lam__1___closed__1;
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_mkProjections_spec__10___redArg___lam__1(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_mkProjections_spec__10___redArg___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_mkProjections_spec__10___redArg(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_mkProjections_spec__10___redArg___boxed(lean_object**);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_mkProjections_spec__3___redArg(uint8_t, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_mkProjections_spec__3___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_mkProjections___lam__0(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_mkProjections___lam__1(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT struct lean_results_1 l_panic___at___00Lean_getConstInfoCtor___at___00Lean_Meta_mkProjections_spec__1_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT struct lean_results_1 l_Lean_getConstInfoCtor___at___00Lean_Meta_mkProjections_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_getConstInfoCtor___at___00Lean_Meta_mkProjections_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_getConstInfoInduct___at___00Lean_Meta_mkProjections_spec__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 27, .m_capacity = 27, .m_length = 26, .m_data = "` is not an inductive type"};
static const lean_object* l_Lean_getConstInfoInduct___at___00Lean_Meta_mkProjections_spec__0___closed__0 = (const lean_object*)&l_Lean_getConstInfoInduct___at___00Lean_Meta_mkProjections_spec__0___closed__0_value;
static lean_once_cell_t l_Lean_getConstInfoInduct___at___00Lean_Meta_mkProjections_spec__0___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_getConstInfoInduct___at___00Lean_Meta_mkProjections_spec__0___closed__1;
LEAN_EXPORT struct lean_results_1 l_Lean_getConstInfoInduct___at___00Lean_Meta_mkProjections_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_getConstInfoInduct___at___00Lean_Meta_mkProjections_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Meta_mkProjections___lam__2___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 34, .m_capacity = 34, .m_length = 33, .m_data = "cannot generate projections for `"};
static const lean_object* l_Lean_Meta_mkProjections___lam__2___closed__0 = (const lean_object*)&l_Lean_Meta_mkProjections___lam__2___closed__0_value;
static lean_once_cell_t l_Lean_Meta_mkProjections___lam__2___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_mkProjections___lam__2___closed__1;
static const lean_string_object l_Lean_Meta_mkProjections___lam__2___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 41, .m_capacity = 41, .m_length = 40, .m_data = "`, does not have exactly one constructor"};
static const lean_object* l_Lean_Meta_mkProjections___lam__2___closed__2 = (const lean_object*)&l_Lean_Meta_mkProjections___lam__2___closed__2_value;
static lean_once_cell_t l_Lean_Meta_mkProjections___lam__2___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_mkProjections___lam__2___closed__3;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_mkProjections___lam__2(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_mkProjections(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_mkProjections___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_mkProjections_spec__3(uint8_t, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_mkProjections_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_Meta_mkProjections_spec__4_spec__5(lean_object*);
LEAN_EXPORT lean_object* l_Lean_instInhabitedBudgetedCache_default___at___00Lean_Meta_mkProjections_spec__4___redArg();
LEAN_EXPORT lean_object* l_Lean_instInhabitedBudgetedCache_default___at___00Lean_Meta_mkProjections_spec__4___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_instInhabitedBudgetedCache_default___at___00Lean_Meta_mkProjections_spec__4(lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwErrorAt___at___00Lean_Meta_mkProjections_spec__8(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwErrorAt___at___00Lean_Meta_mkProjections_spec__8___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_withoutExporting___at___00Lean_Meta_mkProjections_spec__9(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_withoutExporting___at___00Lean_Meta_mkProjections_spec__9___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_mkProjections_spec__10(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_mkProjections_spec__10___boxed(lean_object**);
LEAN_EXPORT struct lean_results_1 l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00Lean_Meta_mkProjections_spec__7_spec__9(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00Lean_Meta_mkProjections_spec__7_spec__9___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_mkProjections_spec__9_spec__12(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_mkProjections_spec__9_spec__12___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withNewMCtxDepth___at___00__private_Lean_Meta_Structure_0__Lean_Meta_etaStruct_x3f_sameParams_spec__1___redArg(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withNewMCtxDepth___at___00__private_Lean_Meta_Structure_0__Lean_Meta_etaStruct_x3f_sameParams_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withNewMCtxDepth___at___00__private_Lean_Meta_Structure_0__Lean_Meta_etaStruct_x3f_sameParams_spec__1(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withNewMCtxDepth___at___00__private_Lean_Meta_Structure_0__Lean_Meta_etaStruct_x3f_sameParams_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Structure_0__Lean_Meta_etaStruct_x3f_sameParams_spec__0(lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Structure_0__Lean_Meta_etaStruct_x3f_sameParams_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Structure_0__Lean_Meta_etaStruct_x3f_sameParams___lam__0(uint8_t, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Structure_0__Lean_Meta_etaStruct_x3f_sameParams___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Structure_0__Lean_Meta_etaStruct_x3f_sameParams(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Structure_0__Lean_Meta_etaStruct_x3f_sameParams___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_getProjectionFnInfo_x3f___at___00__private_Lean_Meta_Structure_0__Lean_Meta_etaStruct_x3f_getProjectedExpr_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_getProjectionFnInfo_x3f___at___00__private_Lean_Meta_Structure_0__Lean_Meta_etaStruct_x3f_getProjectedExpr_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_getProjectionFnInfo_x3f___at___00__private_Lean_Meta_Structure_0__Lean_Meta_etaStruct_x3f_getProjectedExpr_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_getProjectionFnInfo_x3f___at___00__private_Lean_Meta_Structure_0__Lean_Meta_etaStruct_x3f_getProjectedExpr_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_array_object l___private_Lean_Meta_Structure_0__Lean_Meta_etaStruct_x3f_getProjectedExpr___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l___private_Lean_Meta_Structure_0__Lean_Meta_etaStruct_x3f_getProjectedExpr___closed__0 = (const lean_object*)&l___private_Lean_Meta_Structure_0__Lean_Meta_etaStruct_x3f_getProjectedExpr___closed__0_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Structure_0__Lean_Meta_etaStruct_x3f_getProjectedExpr(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Structure_0__Lean_Meta_etaStruct_x3f_getProjectedExpr___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_isCtor_x3f___at___00Lean_Meta_etaStruct_x3f_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_isCtor_x3f___at___00Lean_Meta_etaStruct_x3f_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_ctor_object l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_etaStruct_x3f_spec__1___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_etaStruct_x3f_spec__1___redArg___closed__0 = (const lean_object*)&l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_etaStruct_x3f_spec__1___redArg___closed__0_value;
static const lean_ctor_object l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_etaStruct_x3f_spec__1___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_etaStruct_x3f_spec__1___redArg___closed__1 = (const lean_object*)&l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_etaStruct_x3f_spec__1___redArg___closed__1_value;
static const lean_ctor_object l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_etaStruct_x3f_spec__1___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)&l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_etaStruct_x3f_spec__1___redArg___closed__1_value),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_etaStruct_x3f_spec__1___redArg___closed__2 = (const lean_object*)&l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_etaStruct_x3f_spec__1___redArg___closed__2_value;
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_etaStruct_x3f_spec__1___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_etaStruct_x3f_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_etaStruct_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_etaStruct_x3f___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_etaStruct_x3f_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_etaStruct_x3f_spec__1___boxed(lean_object**);
LEAN_EXPORT struct lean_results_1 l_Lean_instantiateMVars___at___00Lean_Meta_etaStructReduce_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00Lean_Meta_etaStructReduce_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_instantiateMVars___at___00Lean_Meta_etaStructReduce_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00Lean_Meta_etaStructReduce_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_ctor_object l_Lean_Meta_etaStructReduce___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 2}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l_Lean_Meta_etaStructReduce___lam__0___closed__0 = (const lean_object*)&l_Lean_Meta_etaStructReduce___lam__0___closed__0_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_etaStructReduce___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_etaStructReduce___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_etaStructReduce___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_etaStructReduce___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1_spec__1_spec__10_spec__17___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1_spec__1_spec__10_spec__15___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1_spec__1_spec__10_spec__15___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1_spec__1_spec__10_spec__16_spec__17_spec__18___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1_spec__1_spec__10_spec__16_spec__17___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1_spec__1_spec__10_spec__16___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1_spec__1_spec__10___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1_spec__1___lam__2(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1_spec__1___lam__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1_spec__1___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1_spec__1___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitForall___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1_spec__1_spec__6_spec__8___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitForall___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1_spec__1_spec__6_spec__8___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitForall___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1_spec__1_spec__6_spec__8___redArg(lean_object*, uint8_t, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitForall___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1_spec__1_spec__6_spec__8___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1_spec__1_spec__5___redArg___lam__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1_spec__1_spec__5___redArg___lam__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLetDecl___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLet___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1_spec__1_spec__8_spec__11___redArg(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLetDecl___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLet___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1_spec__1_spec__8_spec__11___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1_spec__1_spec__2_spec__3___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1_spec__1_spec__2_spec__3___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1_spec__1_spec__2___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1_spec__1_spec__2___redArg___boxed(lean_object*, lean_object*);
static const lean_string_object l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1_spec__1_spec__9_spec__13___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "runtime"};
static const lean_object* l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1_spec__1_spec__9_spec__13___redArg___closed__0 = (const lean_object*)&l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1_spec__1_spec__9_spec__13___redArg___closed__0_value;
static const lean_string_object l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1_spec__1_spec__9_spec__13___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "maxRecDepth"};
static const lean_object* l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1_spec__1_spec__9_spec__13___redArg___closed__1 = (const lean_object*)&l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1_spec__1_spec__9_spec__13___redArg___closed__1_value;
static const lean_ctor_object l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1_spec__1_spec__9_spec__13___redArg___closed__2_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1_spec__1_spec__9_spec__13___redArg___closed__0_value),LEAN_SCALAR_PTR_LITERAL(2, 128, 123, 132, 117, 90, 116, 101)}};
static const lean_ctor_object l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1_spec__1_spec__9_spec__13___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1_spec__1_spec__9_spec__13___redArg___closed__2_value_aux_0),((lean_object*)&l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1_spec__1_spec__9_spec__13___redArg___closed__1_value),LEAN_SCALAR_PTR_LITERAL(88, 230, 219, 180, 63, 89, 202, 3)}};
static const lean_object* l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1_spec__1_spec__9_spec__13___redArg___closed__2 = (const lean_object*)&l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1_spec__1_spec__9_spec__13___redArg___closed__2_value;
static lean_once_cell_t l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1_spec__1_spec__9_spec__13___redArg___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1_spec__1_spec__9_spec__13___redArg___closed__3;
static lean_once_cell_t l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1_spec__1_spec__9_spec__13___redArg___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1_spec__1_spec__9_spec__13___redArg___closed__4;
static lean_once_cell_t l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1_spec__1_spec__9_spec__13___redArg___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1_spec__1_spec__9_spec__13___redArg___closed__5;
LEAN_EXPORT struct lean_results_1 l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1_spec__1_spec__9_spec__13___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1_spec__1_spec__9_spec__13___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1_spec__1_spec__9___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1_spec__1_spec__9___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitForall___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1_spec__1_spec__6___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1_spec__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "transform"};
static const lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1_spec__1___closed__0 = (const lean_object*)&l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1_spec__1___closed__0_value;
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1_spec__1_spec__3(lean_object*, lean_object*, uint8_t, uint8_t, uint8_t, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitPost___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1_spec__1_spec__4(lean_object*, lean_object*, uint8_t, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1_spec__1_spec__5___redArg___lam__0(lean_object*, lean_object*, uint8_t, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1_spec__1_spec__5___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1_spec__1_spec__5___redArg(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLambda___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1_spec__1_spec__7___lam__0(lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLambda___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1_spec__1_spec__7___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLambda___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1_spec__1_spec__7(lean_object*, lean_object*, uint8_t, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLet___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1_spec__1_spec__8___lam__0(lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLet___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1_spec__1_spec__8___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLet___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1_spec__1_spec__8(lean_object*, lean_object*, uint8_t, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1_spec__1___lam__1(uint8_t, lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1_spec__1___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1_spec__1(lean_object*, lean_object*, uint8_t, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitForall___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1_spec__1_spec__6(lean_object*, lean_object*, uint8_t, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitForall___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1_spec__1_spec__6___lam__0(lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitPost___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1_spec__1_spec__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1_spec__1_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitForall___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1_spec__1_spec__6___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLambda___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1_spec__1_spec__7___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLet___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1_spec__1_spec__8___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1_spec__1_spec__5___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1___closed__0;
static lean_once_cell_t l_Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1___closed__1;
static lean_once_cell_t l_Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1___closed__2;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1(lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Lean_Meta_etaStructReduce___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Meta_etaStructReduce___lam__0___boxed, .m_arity = 6, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Meta_etaStructReduce___closed__0 = (const lean_object*)&l_Lean_Meta_etaStructReduce___closed__0_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_etaStructReduce(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_etaStructReduce___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1_spec__1_spec__2(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1_spec__1_spec__2___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1_spec__1_spec__5(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1_spec__1_spec__5___boxed(lean_object**);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitForall___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1_spec__1_spec__6_spec__8(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitForall___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1_spec__1_spec__6_spec__8___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLetDecl___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLet___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1_spec__1_spec__8_spec__11(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLetDecl___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLet___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1_spec__1_spec__8_spec__11___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1_spec__1_spec__9_spec__13(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1_spec__1_spec__9_spec__13___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1_spec__1_spec__9(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1_spec__1_spec__9___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1_spec__1_spec__10(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1_spec__1_spec__2_spec__3(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1_spec__1_spec__2_spec__3___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1_spec__1_spec__10_spec__15(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1_spec__1_spec__10_spec__15___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1_spec__1_spec__10_spec__16(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1_spec__1_spec__10_spec__17(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1_spec__1_spec__10_spec__16_spec__17(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1_spec__1_spec__10_spec__16_spec__17_spec__18(lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_instantiateStructDefaultValueFn_x3f___redArg___lam__6(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT struct lean_results_1 l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_Meta_getStructureName_spec__0_spec__0(lean_object* v_msgData_1_, lean_object* v___y_2_, lean_object* v___y_3_, lean_object* v___y_4_, lean_object* v___y_5_){
_start:
{
lean_object* v___x_7_; lean_object* v_env_8_; uint8_t v___x_9_; lean_object* v_env_10_; lean_object* v___x_11_; lean_object* v_toCold_12_; lean_object* v_mctx_13_; lean_object* v_lctx_14_; lean_object* v_options_15_; lean_object* v___x_16_; lean_object* v___x_17_; uint8_t v_tag_18_; 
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
v___x_17_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_17_, 0, v___x_16_);
lean_ctor_set(v___x_17_, 1, v_msgData_1_);
v_tag_18_ = 0;
struct lean_results_1 _res = {v___x_17_, v_tag_18_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_Meta_getStructureName_spec__0_spec__0___boxed(lean_object* v_msgData_19_, lean_object* v___y_20_, lean_object* v___y_21_, lean_object* v___y_22_, lean_object* v___y_23_, lean_object* v___y_24_){
_start:
{
lean_object* v_res_25_; 
{
struct lean_results_1 _res = l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_Meta_getStructureName_spec__0_spec__0(v_msgData_19_, v___y_20_, v___y_21_, v___y_22_, v___y_23_);
v_res_25_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_25_, 0, _res.v0);
}
lean_dec(v___y_23_);
lean_dec_ref(v___y_22_);
lean_dec(v___y_21_);
lean_dec_ref(v___y_20_);
return v_res_25_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_Meta_getStructureName_spec__0___redArg(lean_object* v_msg_26_, lean_object* v___y_27_, lean_object* v___y_28_, lean_object* v___y_29_, lean_object* v___y_30_){
_start:
{
lean_object* v_ref_32_; lean_object* v___y_33_; uint8_t v___y_34_; lean_object* v___x_35_; uint8_t v_tag_36_; 
v_ref_32_ = lean_ctor_get(v___y_29_, 2);
{
struct lean_results_1 _res = l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_Meta_getStructureName_spec__0_spec__0(v_msg_26_, v___y_27_, v___y_28_, v___y_29_, v___y_30_);
v___y_33_ = _res.v0;
v___y_34_ = _res.v1;
}
lean_inc(v_ref_32_);
v___x_35_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_35_, 0, v_ref_32_);
lean_ctor_set(v___x_35_, 1, v___y_33_);
v_tag_36_ = 1;
struct lean_results_1 _res = {v___x_35_, v_tag_36_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Meta_getStructureName_spec__0___redArg___boxed(lean_object* v_msg_37_, lean_object* v___y_38_, lean_object* v___y_39_, lean_object* v___y_40_, lean_object* v___y_41_, lean_object* v___y_42_){
_start:
{
lean_object* v_res_43_; 
{
struct lean_results_1 _res = l_Lean_throwError___at___00Lean_Meta_getStructureName_spec__0___redArg(v_msg_37_, v___y_38_, v___y_39_, v___y_40_, v___y_41_);
v_res_43_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_43_, 0, _res.v0);
}
lean_dec(v___y_41_);
lean_dec_ref(v___y_40_);
lean_dec(v___y_39_);
lean_dec_ref(v___y_38_);
return v_res_43_;
}
}
static lean_object* _init_l_Lean_Meta_getStructureName___closed__1(void){
_start:
{
lean_object* v___x_45_; lean_object* v___x_46_; 
v___x_45_ = ((lean_object*)(l_Lean_Meta_getStructureName___closed__0));
v___x_46_ = l_Lean_stringToMessageData(v___x_45_);
return v___x_46_;
}
}
static lean_object* _init_l_Lean_Meta_getStructureName___closed__3(void){
_start:
{
lean_object* v___x_48_; lean_object* v___x_49_; 
v___x_48_ = ((lean_object*)(l_Lean_Meta_getStructureName___closed__2));
v___x_49_ = l_Lean_stringToMessageData(v___x_48_);
return v___x_49_;
}
}
static lean_object* _init_l_Lean_Meta_getStructureName___closed__5(void){
_start:
{
lean_object* v___x_51_; lean_object* v___x_52_; 
v___x_51_ = ((lean_object*)(l_Lean_Meta_getStructureName___closed__4));
v___x_52_ = l_Lean_stringToMessageData(v___x_51_);
return v___x_52_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_getStructureName(lean_object* v_struct_53_, lean_object* v_a_54_, lean_object* v_a_55_, lean_object* v_a_56_, lean_object* v_a_57_){
_start:
{
lean_object* v___x_59_; 
v___x_59_ = l_Lean_Expr_getAppFn(v_struct_53_);
if (lean_ptr_tag(v___x_59_) == 4)
{
lean_object* v_declName_60_; lean_object* v___x_61_; lean_object* v_env_62_; uint8_t v___x_63_; 
v_declName_60_ = lean_ctor_get(v___x_59_, 0);
lean_inc_n(v_declName_60_, 2);
lean_dec_ref_known(v___x_59_, 2);
v___x_61_ = lean_st_ref_get(v_a_57_);
v_env_62_ = lean_ctor_get(v___x_61_, 0);
lean_inc_ref(v_env_62_);
lean_dec(v___x_61_);
v___x_63_ = l_Lean_isStructure(v_env_62_, v_declName_60_);
lean_dec_ref(v_env_62_);
if (v___x_63_ == 0)
{
lean_object* v___x_64_; lean_object* v___x_65_; lean_object* v___x_66_; lean_object* v___x_67_; lean_object* v___x_68_; lean_object* v___y_69_; uint8_t v___y_70_; uint8_t v_tag_71_; 
v___x_64_ = lean_obj_once(&l_Lean_Meta_getStructureName___closed__1, &l_Lean_Meta_getStructureName___closed__1_once, _init_l_Lean_Meta_getStructureName___closed__1);
v___x_65_ = l_Lean_MessageData_ofConstName(v_declName_60_, v___x_63_);
v___x_66_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_66_, 0, v___x_64_);
lean_ctor_set(v___x_66_, 1, v___x_65_);
v___x_67_ = lean_obj_once(&l_Lean_Meta_getStructureName___closed__3, &l_Lean_Meta_getStructureName___closed__3_once, _init_l_Lean_Meta_getStructureName___closed__3);
v___x_68_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_68_, 0, v___x_66_);
lean_ctor_set(v___x_68_, 1, v___x_67_);
{
struct lean_results_1 _res = l_Lean_throwError___at___00Lean_Meta_getStructureName_spec__0___redArg(v___x_68_, v_a_54_, v_a_55_, v_a_56_, v_a_57_);
v___y_69_ = _res.v0;
v___y_70_ = _res.v1;
}
v_tag_71_ = 1;
struct lean_results_1 _res = {v___y_69_, v_tag_71_};
return _res;
}
else
{
uint8_t v_tag_72_; 
v_tag_72_ = 0;
struct lean_results_1 _res = {v_declName_60_, v_tag_72_};
return _res;
}
}
else
{
lean_object* v___x_73_; 
lean_dec_ref(v___x_59_);
v___x_73_ = lean_obj_once(&l_Lean_Meta_getStructureName___closed__5, &l_Lean_Meta_getStructureName___closed__5_once, _init_l_Lean_Meta_getStructureName___closed__5);
return l_Lean_throwError___at___00Lean_Meta_getStructureName_spec__0___redArg(v___x_73_, v_a_54_, v_a_55_, v_a_56_, v_a_57_);
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_getStructureName___boxed(lean_object* v_struct_76_, lean_object* v_a_77_, lean_object* v_a_78_, lean_object* v_a_79_, lean_object* v_a_80_, lean_object* v_a_81_){
_start:
{
lean_object* v_res_82_; 
{
struct lean_results_1 _res = l_Lean_Meta_getStructureName(v_struct_76_, v_a_77_, v_a_78_, v_a_79_, v_a_80_);
v_res_82_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_82_, 0, _res.v0);
}
lean_dec(v_a_80_);
lean_dec_ref(v_a_79_);
lean_dec(v_a_78_);
lean_dec_ref(v_a_77_);
lean_dec_ref(v_struct_76_);
return v_res_82_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_Meta_getStructureName_spec__0(lean_object* v_00_u03b1_83_, lean_object* v_msg_84_, lean_object* v___y_85_, lean_object* v___y_86_, lean_object* v___y_87_, lean_object* v___y_88_){
_start:
{
return l_Lean_throwError___at___00Lean_Meta_getStructureName_spec__0___redArg(v_msg_84_, v___y_85_, v___y_86_, v___y_87_, v___y_88_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Meta_getStructureName_spec__0___boxed(lean_object* v_00_u03b1_92_, lean_object* v_msg_93_, lean_object* v___y_94_, lean_object* v___y_95_, lean_object* v___y_96_, lean_object* v___y_97_, lean_object* v___y_98_){
_start:
{
lean_object* v_res_99_; 
{
struct lean_results_1 _res = l_Lean_throwError___at___00Lean_Meta_getStructureName_spec__0(v_00_u03b1_92_, v_msg_93_, v___y_94_, v___y_95_, v___y_96_, v___y_97_);
v_res_99_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_99_, 0, _res.v0);
}
lean_dec(v___y_97_);
lean_dec_ref(v___y_96_);
lean_dec(v___y_95_);
lean_dec_ref(v___y_94_);
return v_res_99_;
}
}
static lean_object* _init_l_Lean_PersistentHashMap_empty___at___00Lean_Meta_mkProjections_spec__5___redArg___closed__0(void){
_start:
{
lean_object* v___x_100_; 
v___x_100_ = l_Lean_PersistentHashMap_mkEmptyEntriesArray___redArg();
return v___x_100_;
}
}
static lean_object* _init_l_Lean_PersistentHashMap_empty___at___00Lean_Meta_mkProjections_spec__5___redArg___closed__1(void){
_start:
{
lean_object* v___x_101_; lean_object* v___x_102_; 
v___x_101_ = lean_obj_once(&l_Lean_PersistentHashMap_empty___at___00Lean_Meta_mkProjections_spec__5___redArg___closed__0, &l_Lean_PersistentHashMap_empty___at___00Lean_Meta_mkProjections_spec__5___redArg___closed__0_once, _init_l_Lean_PersistentHashMap_empty___at___00Lean_Meta_mkProjections_spec__5___redArg___closed__0);
v___x_102_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_102_, 0, v___x_101_);
return v___x_102_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_Meta_mkProjections_spec__5___redArg(){
_start:
{
lean_object* v___x_104_; 
v___x_104_ = lean_obj_once(&l_Lean_PersistentHashMap_empty___at___00Lean_Meta_mkProjections_spec__5___redArg___closed__1, &l_Lean_PersistentHashMap_empty___at___00Lean_Meta_mkProjections_spec__5___redArg___closed__1_once, _init_l_Lean_PersistentHashMap_empty___at___00Lean_Meta_mkProjections_spec__5___redArg___closed__1);
return v___x_104_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_Meta_mkProjections_spec__5___redArg___boxed(lean_object* v___dummy_105_){
_start:
{
lean_object* v_res_106_; 
v_res_106_ = l_Lean_PersistentHashMap_empty___at___00Lean_Meta_mkProjections_spec__5___redArg();
return v_res_106_;
}
}
static lean_object* _init_l_Lean_PersistentHashMap_empty___at___00Lean_Meta_mkProjections_spec__5___closed__0(void){
_start:
{
lean_object* v___x_107_; 
v___x_107_ = l_Lean_PersistentHashMap_empty___at___00Lean_Meta_mkProjections_spec__5___redArg();
return v___x_107_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_Meta_mkProjections_spec__5(lean_object* v_00_u03b2_108_){
_start:
{
lean_object* v___x_109_; 
v___x_109_ = lean_obj_once(&l_Lean_PersistentHashMap_empty___at___00Lean_Meta_mkProjections_spec__5___closed__0, &l_Lean_PersistentHashMap_empty___at___00Lean_Meta_mkProjections_spec__5___closed__0_once, _init_l_Lean_PersistentHashMap_empty___at___00Lean_Meta_mkProjections_spec__5___closed__0);
return v___x_109_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_mkDefinitionValInferringUnsafe___at___00Lean_Meta_mkProjections_spec__6___redArg(lean_object* v_name_110_, lean_object* v_levelParams_111_, lean_object* v_type_112_, lean_object* v_value_113_, lean_object* v_hints_114_, lean_object* v___y_115_){
_start:
{
lean_object* v___x_117_; uint8_t v___y_119_; lean_object* v_env_127_; uint8_t v___x_128_; 
v___x_117_ = lean_st_ref_get(v___y_115_);
v_env_127_ = lean_ctor_get(v___x_117_, 0);
lean_inc_ref_n(v_env_127_, 2);
lean_dec(v___x_117_);
v___x_128_ = l_Lean_Environment_hasUnsafe(v_env_127_, v_type_112_);
if (v___x_128_ == 0)
{
uint8_t v___x_129_; 
v___x_129_ = l_Lean_Environment_hasUnsafe(v_env_127_, v_value_113_);
if (v___x_129_ == 0)
{
uint8_t v___x_130_; 
v___x_130_ = 1;
v___y_119_ = v___x_130_;
goto v___jp_118_;
}
else
{
goto v___jp_125_;
}
}
else
{
lean_dec_ref(v_env_127_);
goto v___jp_125_;
}
v___jp_118_:
{
lean_object* v___x_120_; lean_object* v___x_121_; lean_object* v___x_122_; lean_object* v___x_123_; uint8_t v_tag_124_; 
lean_inc(v_name_110_);
v___x_120_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_120_, 0, v_name_110_);
lean_ctor_set(v___x_120_, 1, v_levelParams_111_);
lean_ctor_set(v___x_120_, 2, v_type_112_);
v___x_121_ = lean_box(0);
v___x_122_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_122_, 0, v_name_110_);
lean_ctor_set(v___x_122_, 1, v___x_121_);
v___x_123_ = lean_alloc_ctor(0, 4, 1);
lean_ctor_set(v___x_123_, 0, v___x_120_);
lean_ctor_set(v___x_123_, 1, v_value_113_);
lean_ctor_set(v___x_123_, 2, v_hints_114_);
lean_ctor_set(v___x_123_, 3, v___x_122_);
lean_ctor_set_uint8(v___x_123_, sizeof(void*)*4, v___y_119_);
v_tag_124_ = 0;
struct lean_results_1 _res = {v___x_123_, v_tag_124_};
return _res;
}
v___jp_125_:
{
uint8_t v___x_126_; 
v___x_126_ = 0;
v___y_119_ = v___x_126_;
goto v___jp_118_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_mkDefinitionValInferringUnsafe___at___00Lean_Meta_mkProjections_spec__6___redArg___boxed(lean_object* v_name_131_, lean_object* v_levelParams_132_, lean_object* v_type_133_, lean_object* v_value_134_, lean_object* v_hints_135_, lean_object* v___y_136_, lean_object* v___y_137_){
_start:
{
lean_object* v_res_138_; 
{
struct lean_results_1 _res = l_Lean_mkDefinitionValInferringUnsafe___at___00Lean_Meta_mkProjections_spec__6___redArg(v_name_131_, v_levelParams_132_, v_type_133_, v_value_134_, v_hints_135_, v___y_136_);
v_res_138_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_138_, 0, _res.v0);
}
lean_dec(v___y_136_);
return v_res_138_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_mkDefinitionValInferringUnsafe___at___00Lean_Meta_mkProjections_spec__6(lean_object* v_name_139_, lean_object* v_levelParams_140_, lean_object* v_type_141_, lean_object* v_value_142_, lean_object* v_hints_143_, lean_object* v___y_144_, lean_object* v___y_145_, lean_object* v___y_146_, lean_object* v___y_147_){
_start:
{
return l_Lean_mkDefinitionValInferringUnsafe___at___00Lean_Meta_mkProjections_spec__6___redArg(v_name_139_, v_levelParams_140_, v_type_141_, v_value_142_, v_hints_143_, v___y_147_);
}
}
LEAN_EXPORT lean_object* l_Lean_mkDefinitionValInferringUnsafe___at___00Lean_Meta_mkProjections_spec__6___boxed(lean_object* v_name_151_, lean_object* v_levelParams_152_, lean_object* v_type_153_, lean_object* v_value_154_, lean_object* v_hints_155_, lean_object* v___y_156_, lean_object* v___y_157_, lean_object* v___y_158_, lean_object* v___y_159_, lean_object* v___y_160_){
_start:
{
lean_object* v_res_161_; 
{
struct lean_results_1 _res = l_Lean_mkDefinitionValInferringUnsafe___at___00Lean_Meta_mkProjections_spec__6(v_name_151_, v_levelParams_152_, v_type_153_, v_value_154_, v_hints_155_, v___y_156_, v___y_157_, v___y_158_, v___y_159_);
v_res_161_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_161_, 0, _res.v0);
}
lean_dec(v___y_159_);
lean_dec_ref(v___y_158_);
lean_dec(v___y_157_);
lean_dec_ref(v___y_156_);
return v_res_161_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDecl___at___00Lean_Meta_mkProjections_spec__11___redArg___lam__0(lean_object* v_k_162_, lean_object* v_b_163_, lean_object* v___y_164_, lean_object* v___y_165_, lean_object* v___y_166_, lean_object* v___y_167_){
_start:
{
lean_object* v___x_169_; 
lean_inc(v___y_167_);
lean_inc_ref(v___y_166_);
lean_inc(v___y_165_);
lean_inc_ref(v___y_164_);
v___x_169_ = lean_apply_6(v_k_162_, v_b_163_, v___y_164_, v___y_165_, v___y_166_, v___y_167_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_169_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_169_);
lean_dec_ref(v___x_169_);
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00Lean_Meta_mkProjections_spec__11___redArg___lam__0___boxed(lean_object* v_k_170_, lean_object* v_b_171_, lean_object* v___y_172_, lean_object* v___y_173_, lean_object* v___y_174_, lean_object* v___y_175_, lean_object* v___y_176_){
_start:
{
lean_object* v_res_177_; 
{
struct lean_results_1 _res = l_Lean_Meta_withLocalDecl___at___00Lean_Meta_mkProjections_spec__11___redArg___lam__0(v_k_170_, v_b_171_, v___y_172_, v___y_173_, v___y_174_, v___y_175_);
v_res_177_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_177_, 0, _res.v0);
}
lean_dec(v___y_175_);
lean_dec_ref(v___y_174_);
lean_dec(v___y_173_);
lean_dec_ref(v___y_172_);
return v_res_177_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDecl___at___00Lean_Meta_mkProjections_spec__11___redArg(lean_object* v_name_178_, uint8_t v_bi_179_, lean_object* v_type_180_, lean_object* v_k_181_, uint8_t v_kind_182_, lean_object* v___y_183_, lean_object* v___y_184_, lean_object* v___y_185_, lean_object* v___y_186_){
_start:
{
lean_object* v___f_188_; lean_object* v___y_189_; uint8_t v___y_190_; 
v___f_188_ = lean_alloc_closure((void*)(l_Lean_Meta_withLocalDecl___at___00Lean_Meta_mkProjections_spec__11___redArg___lam__0___boxed), 7, 1);
lean_closure_set(v___f_188_, 0, v_k_181_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalDeclImp(lean_box(0), v_name_178_, v_bi_179_, v_type_180_, v___f_188_, v_kind_182_, v___y_183_, v___y_184_, v___y_185_, v___y_186_);
v___y_189_ = _res.v0;
v___y_190_ = _res.v1;
}
if (v___y_190_ == 0)
{
uint8_t v_tag_191_; 
v_tag_191_ = 0;
struct lean_results_1 _res = {v___y_189_, v_tag_191_};
return _res;
}
else
{
uint8_t v_tag_192_; 
v_tag_192_ = 1;
struct lean_results_1 _res = {v___y_189_, v_tag_192_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00Lean_Meta_mkProjections_spec__11___redArg___boxed(lean_object* v_name_193_, lean_object* v_bi_194_, lean_object* v_type_195_, lean_object* v_k_196_, lean_object* v_kind_197_, lean_object* v___y_198_, lean_object* v___y_199_, lean_object* v___y_200_, lean_object* v___y_201_, lean_object* v___y_202_){
_start:
{
uint8_t v_bi_boxed_203_; uint8_t v_kind_boxed_204_; lean_object* v_res_205_; 
v_bi_boxed_203_ = lean_unbox(v_bi_194_);
v_kind_boxed_204_ = lean_unbox(v_kind_197_);
{
struct lean_results_1 _res = l_Lean_Meta_withLocalDecl___at___00Lean_Meta_mkProjections_spec__11___redArg(v_name_193_, v_bi_boxed_203_, v_type_195_, v_k_196_, v_kind_boxed_204_, v___y_198_, v___y_199_, v___y_200_, v___y_201_);
v_res_205_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_205_, 0, _res.v0);
}
lean_dec(v___y_201_);
lean_dec_ref(v___y_200_);
lean_dec(v___y_199_);
lean_dec_ref(v___y_198_);
return v_res_205_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDecl___at___00Lean_Meta_mkProjections_spec__11(lean_object* v_00_u03b1_206_, lean_object* v_name_207_, uint8_t v_bi_208_, lean_object* v_type_209_, lean_object* v_k_210_, uint8_t v_kind_211_, lean_object* v___y_212_, lean_object* v___y_213_, lean_object* v___y_214_, lean_object* v___y_215_){
_start:
{
return l_Lean_Meta_withLocalDecl___at___00Lean_Meta_mkProjections_spec__11___redArg(v_name_207_, v_bi_208_, v_type_209_, v_k_210_, v_kind_211_, v___y_212_, v___y_213_, v___y_214_, v___y_215_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00Lean_Meta_mkProjections_spec__11___boxed(lean_object* v_00_u03b1_219_, lean_object* v_name_220_, lean_object* v_bi_221_, lean_object* v_type_222_, lean_object* v_k_223_, lean_object* v_kind_224_, lean_object* v___y_225_, lean_object* v___y_226_, lean_object* v___y_227_, lean_object* v___y_228_, lean_object* v___y_229_){
_start:
{
uint8_t v_bi_boxed_230_; uint8_t v_kind_boxed_231_; lean_object* v_res_232_; 
v_bi_boxed_230_ = lean_unbox(v_bi_221_);
v_kind_boxed_231_ = lean_unbox(v_kind_224_);
{
struct lean_results_1 _res = l_Lean_Meta_withLocalDecl___at___00Lean_Meta_mkProjections_spec__11(v_00_u03b1_219_, v_name_220_, v_bi_boxed_230_, v_type_222_, v_k_223_, v_kind_boxed_231_, v___y_225_, v___y_226_, v___y_227_, v___y_228_);
v_res_232_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_232_, 0, _res.v0);
}
lean_dec(v___y_228_);
lean_dec_ref(v___y_227_);
lean_dec(v___y_226_);
lean_dec_ref(v___y_225_);
return v_res_232_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_forallBoundedTelescope___at___00Lean_Meta_mkProjections_spec__12___redArg___lam__0(lean_object* v_k_233_, lean_object* v_b_234_, lean_object* v_c_235_, lean_object* v___y_236_, lean_object* v___y_237_, lean_object* v___y_238_, lean_object* v___y_239_){
_start:
{
lean_object* v___x_241_; 
lean_inc(v___y_239_);
lean_inc_ref(v___y_238_);
lean_inc(v___y_237_);
lean_inc_ref(v___y_236_);
v___x_241_ = lean_apply_7(v_k_233_, v_b_234_, v_c_235_, v___y_236_, v___y_237_, v___y_238_, v___y_239_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_241_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_241_);
lean_dec_ref(v___x_241_);
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_forallBoundedTelescope___at___00Lean_Meta_mkProjections_spec__12___redArg___lam__0___boxed(lean_object* v_k_242_, lean_object* v_b_243_, lean_object* v_c_244_, lean_object* v___y_245_, lean_object* v___y_246_, lean_object* v___y_247_, lean_object* v___y_248_, lean_object* v___y_249_){
_start:
{
lean_object* v_res_250_; 
{
struct lean_results_1 _res = l_Lean_Meta_forallBoundedTelescope___at___00Lean_Meta_mkProjections_spec__12___redArg___lam__0(v_k_242_, v_b_243_, v_c_244_, v___y_245_, v___y_246_, v___y_247_, v___y_248_);
v_res_250_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_250_, 0, _res.v0);
}
lean_dec(v___y_248_);
lean_dec_ref(v___y_247_);
lean_dec(v___y_246_);
lean_dec_ref(v___y_245_);
return v_res_250_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_forallBoundedTelescope___at___00Lean_Meta_mkProjections_spec__12___redArg(lean_object* v_type_251_, lean_object* v_maxFVars_x3f_252_, lean_object* v_k_253_, uint8_t v_cleanupAnnotations_254_, uint8_t v_whnfType_255_, lean_object* v___y_256_, lean_object* v___y_257_, lean_object* v___y_258_, lean_object* v___y_259_){
_start:
{
lean_object* v___f_261_; lean_object* v___y_262_; uint8_t v___y_263_; 
v___f_261_ = lean_alloc_closure((void*)(l_Lean_Meta_forallBoundedTelescope___at___00Lean_Meta_mkProjections_spec__12___redArg___lam__0___boxed), 8, 1);
lean_closure_set(v___f_261_, 0, v_k_253_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Basic_0__Lean_Meta_forallTelescopeReducingAux(lean_box(0), v_type_251_, v_maxFVars_x3f_252_, v___f_261_, v_cleanupAnnotations_254_, v_whnfType_255_, v___y_256_, v___y_257_, v___y_258_, v___y_259_);
v___y_262_ = _res.v0;
v___y_263_ = _res.v1;
}
if (v___y_263_ == 0)
{
uint8_t v_tag_264_; 
v_tag_264_ = 0;
struct lean_results_1 _res = {v___y_262_, v_tag_264_};
return _res;
}
else
{
uint8_t v_tag_265_; 
v_tag_265_ = 1;
struct lean_results_1 _res = {v___y_262_, v_tag_265_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_forallBoundedTelescope___at___00Lean_Meta_mkProjections_spec__12___redArg___boxed(lean_object* v_type_266_, lean_object* v_maxFVars_x3f_267_, lean_object* v_k_268_, lean_object* v_cleanupAnnotations_269_, lean_object* v_whnfType_270_, lean_object* v___y_271_, lean_object* v___y_272_, lean_object* v___y_273_, lean_object* v___y_274_, lean_object* v___y_275_){
_start:
{
uint8_t v_cleanupAnnotations_boxed_276_; uint8_t v_whnfType_boxed_277_; lean_object* v_res_278_; 
v_cleanupAnnotations_boxed_276_ = lean_unbox(v_cleanupAnnotations_269_);
v_whnfType_boxed_277_ = lean_unbox(v_whnfType_270_);
{
struct lean_results_1 _res = l_Lean_Meta_forallBoundedTelescope___at___00Lean_Meta_mkProjections_spec__12___redArg(v_type_266_, v_maxFVars_x3f_267_, v_k_268_, v_cleanupAnnotations_boxed_276_, v_whnfType_boxed_277_, v___y_271_, v___y_272_, v___y_273_, v___y_274_);
v_res_278_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_278_, 0, _res.v0);
}
lean_dec(v___y_274_);
lean_dec_ref(v___y_273_);
lean_dec(v___y_272_);
lean_dec_ref(v___y_271_);
return v_res_278_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_forallBoundedTelescope___at___00Lean_Meta_mkProjections_spec__12(lean_object* v_00_u03b1_279_, lean_object* v_type_280_, lean_object* v_maxFVars_x3f_281_, lean_object* v_k_282_, uint8_t v_cleanupAnnotations_283_, uint8_t v_whnfType_284_, lean_object* v___y_285_, lean_object* v___y_286_, lean_object* v___y_287_, lean_object* v___y_288_){
_start:
{
return l_Lean_Meta_forallBoundedTelescope___at___00Lean_Meta_mkProjections_spec__12___redArg(v_type_280_, v_maxFVars_x3f_281_, v_k_282_, v_cleanupAnnotations_283_, v_whnfType_284_, v___y_285_, v___y_286_, v___y_287_, v___y_288_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_forallBoundedTelescope___at___00Lean_Meta_mkProjections_spec__12___boxed(lean_object* v_00_u03b1_292_, lean_object* v_type_293_, lean_object* v_maxFVars_x3f_294_, lean_object* v_k_295_, lean_object* v_cleanupAnnotations_296_, lean_object* v_whnfType_297_, lean_object* v___y_298_, lean_object* v___y_299_, lean_object* v___y_300_, lean_object* v___y_301_, lean_object* v___y_302_){
_start:
{
uint8_t v_cleanupAnnotations_boxed_303_; uint8_t v_whnfType_boxed_304_; lean_object* v_res_305_; 
v_cleanupAnnotations_boxed_303_ = lean_unbox(v_cleanupAnnotations_296_);
v_whnfType_boxed_304_ = lean_unbox(v_whnfType_297_);
{
struct lean_results_1 _res = l_Lean_Meta_forallBoundedTelescope___at___00Lean_Meta_mkProjections_spec__12(v_00_u03b1_292_, v_type_293_, v_maxFVars_x3f_294_, v_k_295_, v_cleanupAnnotations_boxed_303_, v_whnfType_boxed_304_, v___y_298_, v___y_299_, v___y_300_, v___y_301_);
v_res_305_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_305_, 0, _res.v0);
}
lean_dec(v___y_301_);
lean_dec_ref(v___y_300_);
lean_dec(v___y_299_);
lean_dec_ref(v___y_298_);
return v_res_305_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLCtx___at___00Lean_Meta_mkProjections_spec__13___redArg(lean_object* v_lctx_306_, lean_object* v_localInsts_307_, lean_object* v_x_308_, lean_object* v___y_309_, lean_object* v___y_310_, lean_object* v___y_311_, lean_object* v___y_312_){
_start:
{
lean_object* v___y_314_; uint8_t v___y_315_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalContextImp(lean_box(0), v_lctx_306_, v_localInsts_307_, v_x_308_, v___y_309_, v___y_310_, v___y_311_, v___y_312_);
v___y_314_ = _res.v0;
v___y_315_ = _res.v1;
}
if (v___y_315_ == 0)
{
uint8_t v_tag_316_; 
v_tag_316_ = 0;
struct lean_results_1 _res = {v___y_314_, v_tag_316_};
return _res;
}
else
{
uint8_t v_tag_317_; 
v_tag_317_ = 1;
struct lean_results_1 _res = {v___y_314_, v_tag_317_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLCtx___at___00Lean_Meta_mkProjections_spec__13___redArg___boxed(lean_object* v_lctx_318_, lean_object* v_localInsts_319_, lean_object* v_x_320_, lean_object* v___y_321_, lean_object* v___y_322_, lean_object* v___y_323_, lean_object* v___y_324_, lean_object* v___y_325_){
_start:
{
lean_object* v_res_326_; 
{
struct lean_results_1 _res = l_Lean_Meta_withLCtx___at___00Lean_Meta_mkProjections_spec__13___redArg(v_lctx_318_, v_localInsts_319_, v_x_320_, v___y_321_, v___y_322_, v___y_323_, v___y_324_);
v_res_326_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_326_, 0, _res.v0);
}
lean_dec(v___y_324_);
lean_dec_ref(v___y_323_);
lean_dec(v___y_322_);
lean_dec_ref(v___y_321_);
return v_res_326_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLCtx___at___00Lean_Meta_mkProjections_spec__13(lean_object* v_00_u03b1_327_, lean_object* v_lctx_328_, lean_object* v_localInsts_329_, lean_object* v_x_330_, lean_object* v___y_331_, lean_object* v___y_332_, lean_object* v___y_333_, lean_object* v___y_334_){
_start:
{
return l_Lean_Meta_withLCtx___at___00Lean_Meta_mkProjections_spec__13___redArg(v_lctx_328_, v_localInsts_329_, v_x_330_, v___y_331_, v___y_332_, v___y_333_, v___y_334_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLCtx___at___00Lean_Meta_mkProjections_spec__13___boxed(lean_object* v_00_u03b1_338_, lean_object* v_lctx_339_, lean_object* v_localInsts_340_, lean_object* v_x_341_, lean_object* v___y_342_, lean_object* v___y_343_, lean_object* v___y_344_, lean_object* v___y_345_, lean_object* v___y_346_){
_start:
{
lean_object* v_res_347_; 
{
struct lean_results_1 _res = l_Lean_Meta_withLCtx___at___00Lean_Meta_mkProjections_spec__13(v_00_u03b1_338_, v_lctx_339_, v_localInsts_340_, v_x_341_, v___y_342_, v___y_343_, v___y_344_, v___y_345_);
v_res_347_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_347_, 0, _res.v0);
}
lean_dec(v___y_345_);
lean_dec_ref(v___y_344_);
lean_dec(v___y_343_);
lean_dec_ref(v___y_342_);
return v_res_347_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_mkProjections_spec__9_spec__12___redArg___lam__0(lean_object* v___y_348_, uint8_t v_isExporting_349_, lean_object* v___x_350_, lean_object* v___y_351_, lean_object* v___x_352_, lean_object* v_a_x3f_353_){
_start:
{
lean_object* v___x_355_; lean_object* v_env_356_; lean_object* v_nextMacroScope_357_; lean_object* v_ngen_358_; lean_object* v_auxDeclNGen_359_; lean_object* v_traceState_360_; lean_object* v_recordedDeps_361_; lean_object* v_messages_362_; lean_object* v_infoState_363_; lean_object* v_snapshotTasks_364_; lean_object* v___x_366_; uint8_t v_isShared_367_; uint8_t v_isSharedCheck_389_; 
v___x_355_ = lean_st_ref_take(v___y_348_);
v_env_356_ = lean_ctor_get(v___x_355_, 0);
v_nextMacroScope_357_ = lean_ctor_get(v___x_355_, 1);
v_ngen_358_ = lean_ctor_get(v___x_355_, 2);
v_auxDeclNGen_359_ = lean_ctor_get(v___x_355_, 3);
v_traceState_360_ = lean_ctor_get(v___x_355_, 4);
v_recordedDeps_361_ = lean_ctor_get(v___x_355_, 6);
v_messages_362_ = lean_ctor_get(v___x_355_, 7);
v_infoState_363_ = lean_ctor_get(v___x_355_, 8);
v_snapshotTasks_364_ = lean_ctor_get(v___x_355_, 9);
v_isSharedCheck_389_ = !lean_is_exclusive(v___x_355_);
if (v_isSharedCheck_389_ == 0)
{
lean_object* v_unused_390_; 
v_unused_390_ = lean_ctor_get(v___x_355_, 5);
lean_dec(v_unused_390_);
v___x_366_ = v___x_355_;
v_isShared_367_ = v_isSharedCheck_389_;
goto v_resetjp_365_;
}
else
{
lean_inc(v_snapshotTasks_364_);
lean_inc(v_infoState_363_);
lean_inc(v_messages_362_);
lean_inc(v_recordedDeps_361_);
lean_inc(v_traceState_360_);
lean_inc(v_auxDeclNGen_359_);
lean_inc(v_ngen_358_);
lean_inc(v_nextMacroScope_357_);
lean_inc(v_env_356_);
lean_dec(v___x_355_);
v___x_366_ = lean_box(0);
v_isShared_367_ = v_isSharedCheck_389_;
goto v_resetjp_365_;
}
v_resetjp_365_:
{
lean_object* v___x_368_; lean_object* v___x_370_; 
v___x_368_ = l_Lean_Environment_setExporting(v_env_356_, v_isExporting_349_);
if (v_isShared_367_ == 0)
{
lean_ctor_set(v___x_366_, 5, v___x_350_);
lean_ctor_set(v___x_366_, 0, v___x_368_);
v___x_370_ = v___x_366_;
goto v_reusejp_369_;
}
else
{
lean_object* v_reuseFailAlloc_388_; 
v_reuseFailAlloc_388_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_388_, 0, v___x_368_);
lean_ctor_set(v_reuseFailAlloc_388_, 1, v_nextMacroScope_357_);
lean_ctor_set(v_reuseFailAlloc_388_, 2, v_ngen_358_);
lean_ctor_set(v_reuseFailAlloc_388_, 3, v_auxDeclNGen_359_);
lean_ctor_set(v_reuseFailAlloc_388_, 4, v_traceState_360_);
lean_ctor_set(v_reuseFailAlloc_388_, 5, v___x_350_);
lean_ctor_set(v_reuseFailAlloc_388_, 6, v_recordedDeps_361_);
lean_ctor_set(v_reuseFailAlloc_388_, 7, v_messages_362_);
lean_ctor_set(v_reuseFailAlloc_388_, 8, v_infoState_363_);
lean_ctor_set(v_reuseFailAlloc_388_, 9, v_snapshotTasks_364_);
v___x_370_ = v_reuseFailAlloc_388_;
goto v_reusejp_369_;
}
v_reusejp_369_:
{
lean_object* v___x_371_; lean_object* v___x_372_; lean_object* v_mctx_373_; lean_object* v_zetaDeltaFVarIds_374_; lean_object* v_postponed_375_; lean_object* v_diag_376_; lean_object* v___x_378_; uint8_t v_isShared_379_; uint8_t v_isSharedCheck_386_; 
v___x_371_ = lean_st_ref_put(v___y_348_, v___x_370_);
v___x_372_ = lean_st_ref_take(v___y_351_);
v_mctx_373_ = lean_ctor_get(v___x_372_, 0);
v_zetaDeltaFVarIds_374_ = lean_ctor_get(v___x_372_, 2);
v_postponed_375_ = lean_ctor_get(v___x_372_, 3);
v_diag_376_ = lean_ctor_get(v___x_372_, 4);
v_isSharedCheck_386_ = !lean_is_exclusive(v___x_372_);
if (v_isSharedCheck_386_ == 0)
{
lean_object* v_unused_387_; 
v_unused_387_ = lean_ctor_get(v___x_372_, 1);
lean_dec(v_unused_387_);
v___x_378_ = v___x_372_;
v_isShared_379_ = v_isSharedCheck_386_;
goto v_resetjp_377_;
}
else
{
lean_inc(v_diag_376_);
lean_inc(v_postponed_375_);
lean_inc(v_zetaDeltaFVarIds_374_);
lean_inc(v_mctx_373_);
lean_dec(v___x_372_);
v___x_378_ = lean_box(0);
v_isShared_379_ = v_isSharedCheck_386_;
goto v_resetjp_377_;
}
v_resetjp_377_:
{
lean_object* v___x_380_; lean_object* v___x_382_; 
v___x_380_ = lean_box(0);
if (v_isShared_379_ == 0)
{
lean_ctor_set(v___x_378_, 1, v___x_352_);
v___x_382_ = v___x_378_;
goto v_reusejp_381_;
}
else
{
lean_object* v_reuseFailAlloc_385_; 
v_reuseFailAlloc_385_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_385_, 0, v_mctx_373_);
lean_ctor_set(v_reuseFailAlloc_385_, 1, v___x_352_);
lean_ctor_set(v_reuseFailAlloc_385_, 2, v_zetaDeltaFVarIds_374_);
lean_ctor_set(v_reuseFailAlloc_385_, 3, v_postponed_375_);
lean_ctor_set(v_reuseFailAlloc_385_, 4, v_diag_376_);
v___x_382_ = v_reuseFailAlloc_385_;
goto v_reusejp_381_;
}
v_reusejp_381_:
{
lean_object* v___x_383_; uint8_t v_tag_384_; 
v___x_383_ = lean_st_ref_put(v___y_351_, v___x_382_);
v_tag_384_ = 0;
struct lean_results_1 _res = {v___x_380_, v_tag_384_};
return _res;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_mkProjections_spec__9_spec__12___redArg___lam__0___boxed(lean_object* v___y_391_, lean_object* v_isExporting_392_, lean_object* v___x_393_, lean_object* v___y_394_, lean_object* v___x_395_, lean_object* v_a_x3f_396_, lean_object* v___y_397_){
_start:
{
uint8_t v_isExporting_boxed_398_; lean_object* v_res_399_; 
v_isExporting_boxed_398_ = lean_unbox(v_isExporting_392_);
{
struct lean_results_1 _res = l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_mkProjections_spec__9_spec__12___redArg___lam__0(v___y_391_, v_isExporting_boxed_398_, v___x_393_, v___y_394_, v___x_395_, v_a_x3f_396_);
v_res_399_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_399_, 0, _res.v0);
}
lean_dec(v_a_x3f_396_);
lean_dec(v___y_394_);
lean_dec(v___y_391_);
return v_res_399_;
}
}
static lean_object* _init_l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_Meta_mkProjections_spec__4_spec__5___redArg___closed__0(void){
_start:
{
lean_object* v___x_400_; lean_object* v___x_401_; 
v___x_400_ = lean_obj_once(&l_Lean_PersistentHashMap_empty___at___00Lean_Meta_mkProjections_spec__5___redArg___closed__0, &l_Lean_PersistentHashMap_empty___at___00Lean_Meta_mkProjections_spec__5___redArg___closed__0_once, _init_l_Lean_PersistentHashMap_empty___at___00Lean_Meta_mkProjections_spec__5___redArg___closed__0);
v___x_401_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_401_, 0, v___x_400_);
return v___x_401_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_Meta_mkProjections_spec__4_spec__5___redArg(){
_start:
{
lean_object* v___x_403_; 
v___x_403_ = lean_obj_once(&l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_Meta_mkProjections_spec__4_spec__5___redArg___closed__0, &l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_Meta_mkProjections_spec__4_spec__5___redArg___closed__0_once, _init_l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_Meta_mkProjections_spec__4_spec__5___redArg___closed__0);
return v___x_403_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_Meta_mkProjections_spec__4_spec__5___redArg___boxed(lean_object* v___dummy_404_){
_start:
{
lean_object* v_res_405_; 
v_res_405_ = l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_Meta_mkProjections_spec__4_spec__5___redArg();
return v_res_405_;
}
}
static lean_object* _init_l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_mkProjections_spec__9_spec__12___redArg___closed__0(void){
_start:
{
lean_object* v___x_406_; lean_object* v___x_407_; 
v___x_406_ = lean_obj_once(&l_Lean_PersistentHashMap_empty___at___00Lean_Meta_mkProjections_spec__5___redArg___closed__0, &l_Lean_PersistentHashMap_empty___at___00Lean_Meta_mkProjections_spec__5___redArg___closed__0_once, _init_l_Lean_PersistentHashMap_empty___at___00Lean_Meta_mkProjections_spec__5___redArg___closed__0);
v___x_407_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_407_, 0, v___x_406_);
return v___x_407_;
}
}
static lean_object* _init_l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_mkProjections_spec__9_spec__12___redArg___closed__1(void){
_start:
{
lean_object* v___x_408_; lean_object* v___x_409_; 
v___x_408_ = lean_obj_once(&l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_mkProjections_spec__9_spec__12___redArg___closed__0, &l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_mkProjections_spec__9_spec__12___redArg___closed__0_once, _init_l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_mkProjections_spec__9_spec__12___redArg___closed__0);
v___x_409_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_409_, 0, v___x_408_);
lean_ctor_set(v___x_409_, 1, v___x_408_);
return v___x_409_;
}
}
static lean_object* _init_l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_mkProjections_spec__9_spec__12___redArg___closed__2(void){
_start:
{
lean_object* v___x_410_; 
v___x_410_ = l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_Meta_mkProjections_spec__4_spec__5___redArg();
return v___x_410_;
}
}
static lean_object* _init_l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_mkProjections_spec__9_spec__12___redArg___closed__3(void){
_start:
{
lean_object* v___x_411_; lean_object* v___x_412_; 
v___x_411_ = lean_obj_once(&l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_mkProjections_spec__9_spec__12___redArg___closed__0, &l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_mkProjections_spec__9_spec__12___redArg___closed__0_once, _init_l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_mkProjections_spec__9_spec__12___redArg___closed__0);
v___x_412_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_412_, 0, v___x_411_);
lean_ctor_set(v___x_412_, 1, v___x_411_);
return v___x_412_;
}
}
static lean_object* _init_l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_mkProjections_spec__9_spec__12___redArg___closed__4(void){
_start:
{
lean_object* v___x_413_; lean_object* v___x_414_; lean_object* v___x_415_; 
v___x_413_ = lean_unsigned_to_nat(0u);
v___x_414_ = lean_obj_once(&l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_mkProjections_spec__9_spec__12___redArg___closed__0, &l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_mkProjections_spec__9_spec__12___redArg___closed__0_once, _init_l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_mkProjections_spec__9_spec__12___redArg___closed__0);
v___x_415_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_415_, 0, v___x_414_);
lean_ctor_set(v___x_415_, 1, v___x_414_);
lean_ctor_set(v___x_415_, 2, v___x_413_);
return v___x_415_;
}
}
static lean_object* _init_l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_mkProjections_spec__9_spec__12___redArg___closed__5(void){
_start:
{
lean_object* v___x_416_; lean_object* v___x_417_; 
v___x_416_ = lean_obj_once(&l_Lean_PersistentHashMap_empty___at___00Lean_Meta_mkProjections_spec__5___closed__0, &l_Lean_PersistentHashMap_empty___at___00Lean_Meta_mkProjections_spec__5___closed__0_once, _init_l_Lean_PersistentHashMap_empty___at___00Lean_Meta_mkProjections_spec__5___closed__0);
v___x_417_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_417_, 0, v___x_416_);
lean_ctor_set(v___x_417_, 1, v___x_416_);
return v___x_417_;
}
}
static lean_object* _init_l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_mkProjections_spec__9_spec__12___redArg___closed__6(void){
_start:
{
lean_object* v___x_418_; lean_object* v___x_419_; lean_object* v___x_420_; lean_object* v___x_421_; lean_object* v___x_422_; lean_object* v___x_423_; lean_object* v___x_424_; 
v___x_418_ = lean_obj_once(&l_Lean_PersistentHashMap_empty___at___00Lean_Meta_mkProjections_spec__5___closed__0, &l_Lean_PersistentHashMap_empty___at___00Lean_Meta_mkProjections_spec__5___closed__0_once, _init_l_Lean_PersistentHashMap_empty___at___00Lean_Meta_mkProjections_spec__5___closed__0);
v___x_419_ = lean_obj_once(&l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_mkProjections_spec__9_spec__12___redArg___closed__5, &l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_mkProjections_spec__9_spec__12___redArg___closed__5_once, _init_l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_mkProjections_spec__9_spec__12___redArg___closed__5);
v___x_420_ = lean_obj_once(&l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_mkProjections_spec__9_spec__12___redArg___closed__4, &l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_mkProjections_spec__9_spec__12___redArg___closed__4_once, _init_l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_mkProjections_spec__9_spec__12___redArg___closed__4);
v___x_421_ = lean_obj_once(&l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_mkProjections_spec__9_spec__12___redArg___closed__3, &l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_mkProjections_spec__9_spec__12___redArg___closed__3_once, _init_l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_mkProjections_spec__9_spec__12___redArg___closed__3);
v___x_422_ = lean_obj_once(&l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_mkProjections_spec__9_spec__12___redArg___closed__0, &l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_mkProjections_spec__9_spec__12___redArg___closed__0_once, _init_l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_mkProjections_spec__9_spec__12___redArg___closed__0);
v___x_423_ = lean_obj_once(&l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_mkProjections_spec__9_spec__12___redArg___closed__2, &l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_mkProjections_spec__9_spec__12___redArg___closed__2_once, _init_l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_mkProjections_spec__9_spec__12___redArg___closed__2);
v___x_424_ = lean_alloc_ctor(0, 9, 0);
lean_ctor_set(v___x_424_, 0, v___x_423_);
lean_ctor_set(v___x_424_, 1, v___x_422_);
lean_ctor_set(v___x_424_, 2, v___x_421_);
lean_ctor_set(v___x_424_, 3, v___x_422_);
lean_ctor_set(v___x_424_, 4, v___x_422_);
lean_ctor_set(v___x_424_, 5, v___x_422_);
lean_ctor_set(v___x_424_, 6, v___x_420_);
lean_ctor_set(v___x_424_, 7, v___x_419_);
lean_ctor_set(v___x_424_, 8, v___x_418_);
return v___x_424_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_mkProjections_spec__9_spec__12___redArg(lean_object* v_x_425_, uint8_t v_isExporting_426_, lean_object* v___y_427_, lean_object* v___y_428_, lean_object* v___y_429_, lean_object* v___y_430_){
_start:
{
lean_object* v___x_432_; lean_object* v_env_433_; lean_object* v___x_434_; uint8_t v_isModule_435_; 
v___x_432_ = lean_st_ref_get(v___y_430_);
v_env_433_ = lean_ctor_get(v___x_432_, 0);
lean_inc_ref(v_env_433_);
lean_dec(v___x_432_);
v___x_434_ = l_Lean_Environment_header(v_env_433_);
v_isModule_435_ = lean_ctor_get_uint8(v___x_434_, sizeof(void*)*8 + 4);
lean_dec_ref(v___x_434_);
if (v_isModule_435_ == 0)
{
lean_object* v___x_436_; 
lean_dec_ref(v_env_433_);
lean_inc(v___y_430_);
lean_inc_ref(v___y_429_);
lean_inc(v___y_428_);
lean_inc_ref(v___y_427_);
v___x_436_ = lean_apply_5(v_x_425_, v___y_427_, v___y_428_, v___y_429_, v___y_430_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_436_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_436_);
lean_dec_ref(v___x_436_);
return _res;
}
else
{
uint8_t v_isExporting_437_; 
v_isExporting_437_ = lean_ctor_get_uint8(v_env_433_, sizeof(void*)*13);
lean_dec_ref(v_env_433_);
if (v_isExporting_426_ == 0)
{
if (v_isExporting_437_ == 0)
{
lean_object* v___x_492_; 
lean_inc(v___y_430_);
lean_inc_ref(v___y_429_);
lean_inc(v___y_428_);
lean_inc_ref(v___y_427_);
v___x_492_ = lean_apply_5(v_x_425_, v___y_427_, v___y_428_, v___y_429_, v___y_430_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_492_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_492_);
lean_dec_ref(v___x_492_);
return _res;
}
else
{
goto v___jp_438_;
}
}
else
{
if (v_isExporting_437_ == 0)
{
goto v___jp_438_;
}
else
{
lean_object* v___x_493_; 
lean_inc(v___y_430_);
lean_inc_ref(v___y_429_);
lean_inc(v___y_428_);
lean_inc_ref(v___y_427_);
v___x_493_ = lean_apply_5(v_x_425_, v___y_427_, v___y_428_, v___y_429_, v___y_430_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_493_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_493_);
lean_dec_ref(v___x_493_);
return _res;
}
}
v___jp_438_:
{
lean_object* v___x_439_; lean_object* v_env_440_; lean_object* v_nextMacroScope_441_; lean_object* v_ngen_442_; lean_object* v_auxDeclNGen_443_; lean_object* v_traceState_444_; lean_object* v_recordedDeps_445_; lean_object* v_messages_446_; lean_object* v_infoState_447_; lean_object* v_snapshotTasks_448_; lean_object* v___x_450_; uint8_t v_isShared_451_; uint8_t v_isSharedCheck_490_; 
v___x_439_ = lean_st_ref_take(v___y_430_);
v_env_440_ = lean_ctor_get(v___x_439_, 0);
v_nextMacroScope_441_ = lean_ctor_get(v___x_439_, 1);
v_ngen_442_ = lean_ctor_get(v___x_439_, 2);
v_auxDeclNGen_443_ = lean_ctor_get(v___x_439_, 3);
v_traceState_444_ = lean_ctor_get(v___x_439_, 4);
v_recordedDeps_445_ = lean_ctor_get(v___x_439_, 6);
v_messages_446_ = lean_ctor_get(v___x_439_, 7);
v_infoState_447_ = lean_ctor_get(v___x_439_, 8);
v_snapshotTasks_448_ = lean_ctor_get(v___x_439_, 9);
v_isSharedCheck_490_ = !lean_is_exclusive(v___x_439_);
if (v_isSharedCheck_490_ == 0)
{
lean_object* v_unused_491_; 
v_unused_491_ = lean_ctor_get(v___x_439_, 5);
lean_dec(v_unused_491_);
v___x_450_ = v___x_439_;
v_isShared_451_ = v_isSharedCheck_490_;
goto v_resetjp_449_;
}
else
{
lean_inc(v_snapshotTasks_448_);
lean_inc(v_infoState_447_);
lean_inc(v_messages_446_);
lean_inc(v_recordedDeps_445_);
lean_inc(v_traceState_444_);
lean_inc(v_auxDeclNGen_443_);
lean_inc(v_ngen_442_);
lean_inc(v_nextMacroScope_441_);
lean_inc(v_env_440_);
lean_dec(v___x_439_);
v___x_450_ = lean_box(0);
v_isShared_451_ = v_isSharedCheck_490_;
goto v_resetjp_449_;
}
v_resetjp_449_:
{
lean_object* v___x_452_; lean_object* v___x_453_; lean_object* v___x_455_; 
v___x_452_ = l_Lean_Environment_setExporting(v_env_440_, v_isExporting_426_);
v___x_453_ = lean_obj_once(&l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_mkProjections_spec__9_spec__12___redArg___closed__1, &l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_mkProjections_spec__9_spec__12___redArg___closed__1_once, _init_l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_mkProjections_spec__9_spec__12___redArg___closed__1);
if (v_isShared_451_ == 0)
{
lean_ctor_set(v___x_450_, 5, v___x_453_);
lean_ctor_set(v___x_450_, 0, v___x_452_);
v___x_455_ = v___x_450_;
goto v_reusejp_454_;
}
else
{
lean_object* v_reuseFailAlloc_489_; 
v_reuseFailAlloc_489_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_489_, 0, v___x_452_);
lean_ctor_set(v_reuseFailAlloc_489_, 1, v_nextMacroScope_441_);
lean_ctor_set(v_reuseFailAlloc_489_, 2, v_ngen_442_);
lean_ctor_set(v_reuseFailAlloc_489_, 3, v_auxDeclNGen_443_);
lean_ctor_set(v_reuseFailAlloc_489_, 4, v_traceState_444_);
lean_ctor_set(v_reuseFailAlloc_489_, 5, v___x_453_);
lean_ctor_set(v_reuseFailAlloc_489_, 6, v_recordedDeps_445_);
lean_ctor_set(v_reuseFailAlloc_489_, 7, v_messages_446_);
lean_ctor_set(v_reuseFailAlloc_489_, 8, v_infoState_447_);
lean_ctor_set(v_reuseFailAlloc_489_, 9, v_snapshotTasks_448_);
v___x_455_ = v_reuseFailAlloc_489_;
goto v_reusejp_454_;
}
v_reusejp_454_:
{
lean_object* v___x_456_; lean_object* v___x_457_; lean_object* v_mctx_458_; lean_object* v_zetaDeltaFVarIds_459_; lean_object* v_postponed_460_; lean_object* v_diag_461_; lean_object* v___x_463_; uint8_t v_isShared_464_; uint8_t v_isSharedCheck_487_; 
v___x_456_ = lean_st_ref_put(v___y_430_, v___x_455_);
v___x_457_ = lean_st_ref_take(v___y_428_);
v_mctx_458_ = lean_ctor_get(v___x_457_, 0);
v_zetaDeltaFVarIds_459_ = lean_ctor_get(v___x_457_, 2);
v_postponed_460_ = lean_ctor_get(v___x_457_, 3);
v_diag_461_ = lean_ctor_get(v___x_457_, 4);
v_isSharedCheck_487_ = !lean_is_exclusive(v___x_457_);
if (v_isSharedCheck_487_ == 0)
{
lean_object* v_unused_488_; 
v_unused_488_ = lean_ctor_get(v___x_457_, 1);
lean_dec(v_unused_488_);
v___x_463_ = v___x_457_;
v_isShared_464_ = v_isSharedCheck_487_;
goto v_resetjp_462_;
}
else
{
lean_inc(v_diag_461_);
lean_inc(v_postponed_460_);
lean_inc(v_zetaDeltaFVarIds_459_);
lean_inc(v_mctx_458_);
lean_dec(v___x_457_);
v___x_463_ = lean_box(0);
v_isShared_464_ = v_isSharedCheck_487_;
goto v_resetjp_462_;
}
v_resetjp_462_:
{
lean_object* v___x_465_; lean_object* v___x_467_; 
v___x_465_ = lean_obj_once(&l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_mkProjections_spec__9_spec__12___redArg___closed__6, &l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_mkProjections_spec__9_spec__12___redArg___closed__6_once, _init_l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_mkProjections_spec__9_spec__12___redArg___closed__6);
if (v_isShared_464_ == 0)
{
lean_ctor_set(v___x_463_, 1, v___x_465_);
v___x_467_ = v___x_463_;
goto v_reusejp_466_;
}
else
{
lean_object* v_reuseFailAlloc_486_; 
v_reuseFailAlloc_486_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_486_, 0, v_mctx_458_);
lean_ctor_set(v_reuseFailAlloc_486_, 1, v___x_465_);
lean_ctor_set(v_reuseFailAlloc_486_, 2, v_zetaDeltaFVarIds_459_);
lean_ctor_set(v_reuseFailAlloc_486_, 3, v_postponed_460_);
lean_ctor_set(v_reuseFailAlloc_486_, 4, v_diag_461_);
v___x_467_ = v_reuseFailAlloc_486_;
goto v_reusejp_466_;
}
v_reusejp_466_:
{
lean_object* v___x_468_; lean_object* v_r_469_; 
v___x_468_ = lean_st_ref_put(v___y_428_, v___x_467_);
lean_inc(v___y_430_);
lean_inc_ref(v___y_429_);
lean_inc(v___y_428_);
lean_inc_ref(v___y_427_);
v_r_469_ = lean_apply_5(v_x_425_, v___y_427_, v___y_428_, v___y_429_, v___y_430_, lean_box(0));
if (lean_ptr_tag(v_r_469_) == 0)
{
lean_object* v_a_470_; lean_object* v___x_472_; uint8_t v_isShared_473_; uint8_t v_isSharedCheck_480_; 
v_a_470_ = lean_ctor_get(v_r_469_, 0);
v_isSharedCheck_480_ = !lean_is_exclusive(v_r_469_);
if (v_isSharedCheck_480_ == 0)
{
v___x_472_ = v_r_469_;
v_isShared_473_ = v_isSharedCheck_480_;
goto v_resetjp_471_;
}
else
{
lean_inc(v_a_470_);
lean_dec(v_r_469_);
v___x_472_ = lean_box(0);
v_isShared_473_ = v_isSharedCheck_480_;
goto v_resetjp_471_;
}
v_resetjp_471_:
{
lean_object* v___x_475_; 
lean_inc(v_a_470_);
if (v_isShared_473_ == 0)
{
lean_ctor_set_tag(v___x_472_, 1);
v___x_475_ = v___x_472_;
goto v_reusejp_474_;
}
else
{
lean_object* v_reuseFailAlloc_479_; 
v_reuseFailAlloc_479_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_479_, 0, v_a_470_);
v___x_475_ = v_reuseFailAlloc_479_;
goto v_reusejp_474_;
}
v_reusejp_474_:
{
lean_object* v___y_476_; uint8_t v___y_477_; uint8_t v_tag_478_; 
{
struct lean_results_1 _res = l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_mkProjections_spec__9_spec__12___redArg___lam__0(v___y_430_, v_isExporting_437_, v___x_453_, v___y_428_, v___x_465_, v___x_475_);
v___y_476_ = _res.v0;
v___y_477_ = _res.v1;
}
lean_dec_ref(v___x_475_);
lean_dec(v___y_476_);
v_tag_478_ = 0;
struct lean_results_1 _res = {v_a_470_, v_tag_478_};
return _res;
}
}
}
else
{
lean_object* v_a_481_; lean_object* v___x_482_; lean_object* v___y_483_; uint8_t v___y_484_; uint8_t v_tag_485_; 
v_a_481_ = lean_ctor_get(v_r_469_, 0);
lean_inc(v_a_481_);
lean_dec_ref_known(v_r_469_, 1);
v___x_482_ = lean_box(0);
{
struct lean_results_1 _res = l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_mkProjections_spec__9_spec__12___redArg___lam__0(v___y_430_, v_isExporting_437_, v___x_453_, v___y_428_, v___x_465_, v___x_482_);
v___y_483_ = _res.v0;
v___y_484_ = _res.v1;
}
lean_dec(v___y_483_);
v_tag_485_ = 1;
struct lean_results_1 _res = {v_a_481_, v_tag_485_};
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
LEAN_EXPORT lean_object* l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_mkProjections_spec__9_spec__12___redArg___boxed(lean_object* v_x_494_, lean_object* v_isExporting_495_, lean_object* v___y_496_, lean_object* v___y_497_, lean_object* v___y_498_, lean_object* v___y_499_, lean_object* v___y_500_){
_start:
{
uint8_t v_isExporting_boxed_501_; lean_object* v_res_502_; 
v_isExporting_boxed_501_ = lean_unbox(v_isExporting_495_);
{
struct lean_results_1 _res = l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_mkProjections_spec__9_spec__12___redArg(v_x_494_, v_isExporting_boxed_501_, v___y_496_, v___y_497_, v___y_498_, v___y_499_);
v_res_502_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_502_, 0, _res.v0);
}
lean_dec(v___y_499_);
lean_dec_ref(v___y_498_);
lean_dec(v___y_497_);
lean_dec_ref(v___y_496_);
return v_res_502_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_withoutExporting___at___00Lean_Meta_mkProjections_spec__9___redArg(lean_object* v_x_503_, uint8_t v_when_504_, lean_object* v___y_505_, lean_object* v___y_506_, lean_object* v___y_507_, lean_object* v___y_508_){
_start:
{
if (v_when_504_ == 0)
{
lean_object* v___x_510_; 
lean_inc(v___y_508_);
lean_inc_ref(v___y_507_);
lean_inc(v___y_506_);
lean_inc_ref(v___y_505_);
v___x_510_ = lean_apply_5(v_x_503_, v___y_505_, v___y_506_, v___y_507_, v___y_508_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_510_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_510_);
lean_dec_ref(v___x_510_);
return _res;
}
else
{
uint8_t v___x_511_; 
v___x_511_ = 0;
return l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_mkProjections_spec__9_spec__12___redArg(v_x_503_, v___x_511_, v___y_505_, v___y_506_, v___y_507_, v___y_508_);
}
}
}
LEAN_EXPORT lean_object* l_Lean_withoutExporting___at___00Lean_Meta_mkProjections_spec__9___redArg___boxed(lean_object* v_x_514_, lean_object* v_when_515_, lean_object* v___y_516_, lean_object* v___y_517_, lean_object* v___y_518_, lean_object* v___y_519_, lean_object* v___y_520_){
_start:
{
uint8_t v_when_boxed_521_; lean_object* v_res_522_; 
v_when_boxed_521_ = lean_unbox(v_when_515_);
{
struct lean_results_1 _res = l_Lean_withoutExporting___at___00Lean_Meta_mkProjections_spec__9___redArg(v_x_514_, v_when_boxed_521_, v___y_516_, v___y_517_, v___y_518_, v___y_519_);
v_res_522_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_522_, 0, _res.v0);
}
lean_dec(v___y_519_);
lean_dec_ref(v___y_518_);
lean_dec(v___y_517_);
lean_dec_ref(v___y_516_);
return v_res_522_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwErrorAt___at___00Lean_Meta_mkProjections_spec__8___redArg(lean_object* v_ref_523_, lean_object* v_msg_524_, lean_object* v___y_525_, lean_object* v___y_526_, lean_object* v___y_527_, lean_object* v___y_528_){
_start:
{
lean_object* v_toCold_530_; lean_object* v_currRecDepth_531_; lean_object* v_ref_532_; uint16_t v_optionFlags_533_; uint8_t v_suppressElabErrors_534_; uint8_t v_checkDeprecated_535_; uint8_t v_isRecordingDeps_536_; lean_object* v_ref_537_; lean_object* v___x_538_; lean_object* v___y_539_; uint8_t v___y_540_; 
v_toCold_530_ = lean_ctor_get(v___y_527_, 0);
v_currRecDepth_531_ = lean_ctor_get(v___y_527_, 1);
v_ref_532_ = lean_ctor_get(v___y_527_, 2);
v_optionFlags_533_ = lean_ctor_get_uint16(v___y_527_, sizeof(void*)*3);
v_suppressElabErrors_534_ = lean_ctor_get_uint8(v___y_527_, sizeof(void*)*3 + 2);
v_checkDeprecated_535_ = lean_ctor_get_uint8(v___y_527_, sizeof(void*)*3 + 3);
v_isRecordingDeps_536_ = lean_ctor_get_uint8(v___y_527_, sizeof(void*)*3 + 4);
v_ref_537_ = l_Lean_replaceRef(v_ref_523_, v_ref_532_);
lean_inc(v_currRecDepth_531_);
lean_inc_ref(v_toCold_530_);
v___x_538_ = lean_alloc_ctor(0, 3, 5);
lean_ctor_set(v___x_538_, 0, v_toCold_530_);
lean_ctor_set(v___x_538_, 1, v_currRecDepth_531_);
lean_ctor_set(v___x_538_, 2, v_ref_537_);
lean_ctor_set_uint16(v___x_538_, sizeof(void*)*3, v_optionFlags_533_);
lean_ctor_set_uint8(v___x_538_, sizeof(void*)*3 + 2, v_suppressElabErrors_534_);
lean_ctor_set_uint8(v___x_538_, sizeof(void*)*3 + 3, v_checkDeprecated_535_);
lean_ctor_set_uint8(v___x_538_, sizeof(void*)*3 + 4, v_isRecordingDeps_536_);
{
struct lean_results_1 _res = l_Lean_throwError___at___00Lean_Meta_getStructureName_spec__0___redArg(v_msg_524_, v___y_525_, v___y_526_, v___x_538_, v___y_528_);
v___y_539_ = _res.v0;
v___y_540_ = _res.v1;
}
lean_dec_ref_known(v___x_538_, 3);
struct lean_results_1 _res = {v___y_539_, v___y_540_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_throwErrorAt___at___00Lean_Meta_mkProjections_spec__8___redArg___boxed(lean_object* v_ref_541_, lean_object* v_msg_542_, lean_object* v___y_543_, lean_object* v___y_544_, lean_object* v___y_545_, lean_object* v___y_546_, lean_object* v___y_547_){
_start:
{
lean_object* v_res_548_; 
{
struct lean_results_1 _res = l_Lean_throwErrorAt___at___00Lean_Meta_mkProjections_spec__8___redArg(v_ref_541_, v_msg_542_, v___y_543_, v___y_544_, v___y_545_, v___y_546_);
v_res_548_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_548_, 0, _res.v0);
}
lean_dec(v___y_546_);
lean_dec_ref(v___y_545_);
lean_dec(v___y_544_);
lean_dec_ref(v___y_543_);
lean_dec(v_ref_541_);
return v_res_548_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00Lean_Meta_mkProjections_spec__7_spec__9___redArg(lean_object* v_declName_549_, uint8_t v_s_550_, lean_object* v___y_551_, lean_object* v___y_552_){
_start:
{
lean_object* v___x_554_; lean_object* v_env_555_; lean_object* v_nextMacroScope_556_; lean_object* v_ngen_557_; lean_object* v_auxDeclNGen_558_; lean_object* v_traceState_559_; lean_object* v_recordedDeps_560_; lean_object* v_messages_561_; lean_object* v_infoState_562_; lean_object* v_snapshotTasks_563_; lean_object* v___x_565_; uint8_t v_isShared_566_; uint8_t v_isSharedCheck_592_; 
v___x_554_ = lean_st_ref_take(v___y_552_);
v_env_555_ = lean_ctor_get(v___x_554_, 0);
v_nextMacroScope_556_ = lean_ctor_get(v___x_554_, 1);
v_ngen_557_ = lean_ctor_get(v___x_554_, 2);
v_auxDeclNGen_558_ = lean_ctor_get(v___x_554_, 3);
v_traceState_559_ = lean_ctor_get(v___x_554_, 4);
v_recordedDeps_560_ = lean_ctor_get(v___x_554_, 6);
v_messages_561_ = lean_ctor_get(v___x_554_, 7);
v_infoState_562_ = lean_ctor_get(v___x_554_, 8);
v_snapshotTasks_563_ = lean_ctor_get(v___x_554_, 9);
v_isSharedCheck_592_ = !lean_is_exclusive(v___x_554_);
if (v_isSharedCheck_592_ == 0)
{
lean_object* v_unused_593_; 
v_unused_593_ = lean_ctor_get(v___x_554_, 5);
lean_dec(v_unused_593_);
v___x_565_ = v___x_554_;
v_isShared_566_ = v_isSharedCheck_592_;
goto v_resetjp_564_;
}
else
{
lean_inc(v_snapshotTasks_563_);
lean_inc(v_infoState_562_);
lean_inc(v_messages_561_);
lean_inc(v_recordedDeps_560_);
lean_inc(v_traceState_559_);
lean_inc(v_auxDeclNGen_558_);
lean_inc(v_ngen_557_);
lean_inc(v_nextMacroScope_556_);
lean_inc(v_env_555_);
lean_dec(v___x_554_);
v___x_565_ = lean_box(0);
v_isShared_566_ = v_isSharedCheck_592_;
goto v_resetjp_564_;
}
v_resetjp_564_:
{
uint8_t v___x_567_; lean_object* v___x_568_; lean_object* v___x_569_; lean_object* v___x_570_; lean_object* v___x_572_; 
v___x_567_ = 0;
v___x_568_ = lean_box(0);
v___x_569_ = l___private_Lean_ReducibilityAttrs_0__Lean_setReducibilityStatusCore(v_env_555_, v_declName_549_, v_s_550_, v___x_567_, v___x_568_);
v___x_570_ = lean_obj_once(&l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_mkProjections_spec__9_spec__12___redArg___closed__1, &l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_mkProjections_spec__9_spec__12___redArg___closed__1_once, _init_l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_mkProjections_spec__9_spec__12___redArg___closed__1);
if (v_isShared_566_ == 0)
{
lean_ctor_set(v___x_565_, 5, v___x_570_);
lean_ctor_set(v___x_565_, 0, v___x_569_);
v___x_572_ = v___x_565_;
goto v_reusejp_571_;
}
else
{
lean_object* v_reuseFailAlloc_591_; 
v_reuseFailAlloc_591_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_591_, 0, v___x_569_);
lean_ctor_set(v_reuseFailAlloc_591_, 1, v_nextMacroScope_556_);
lean_ctor_set(v_reuseFailAlloc_591_, 2, v_ngen_557_);
lean_ctor_set(v_reuseFailAlloc_591_, 3, v_auxDeclNGen_558_);
lean_ctor_set(v_reuseFailAlloc_591_, 4, v_traceState_559_);
lean_ctor_set(v_reuseFailAlloc_591_, 5, v___x_570_);
lean_ctor_set(v_reuseFailAlloc_591_, 6, v_recordedDeps_560_);
lean_ctor_set(v_reuseFailAlloc_591_, 7, v_messages_561_);
lean_ctor_set(v_reuseFailAlloc_591_, 8, v_infoState_562_);
lean_ctor_set(v_reuseFailAlloc_591_, 9, v_snapshotTasks_563_);
v___x_572_ = v_reuseFailAlloc_591_;
goto v_reusejp_571_;
}
v_reusejp_571_:
{
lean_object* v___x_573_; lean_object* v___x_574_; lean_object* v_mctx_575_; lean_object* v_zetaDeltaFVarIds_576_; lean_object* v_postponed_577_; lean_object* v_diag_578_; lean_object* v___x_580_; uint8_t v_isShared_581_; uint8_t v_isSharedCheck_589_; 
v___x_573_ = lean_st_ref_put(v___y_552_, v___x_572_);
v___x_574_ = lean_st_ref_take(v___y_551_);
v_mctx_575_ = lean_ctor_get(v___x_574_, 0);
v_zetaDeltaFVarIds_576_ = lean_ctor_get(v___x_574_, 2);
v_postponed_577_ = lean_ctor_get(v___x_574_, 3);
v_diag_578_ = lean_ctor_get(v___x_574_, 4);
v_isSharedCheck_589_ = !lean_is_exclusive(v___x_574_);
if (v_isSharedCheck_589_ == 0)
{
lean_object* v_unused_590_; 
v_unused_590_ = lean_ctor_get(v___x_574_, 1);
lean_dec(v_unused_590_);
v___x_580_ = v___x_574_;
v_isShared_581_ = v_isSharedCheck_589_;
goto v_resetjp_579_;
}
else
{
lean_inc(v_diag_578_);
lean_inc(v_postponed_577_);
lean_inc(v_zetaDeltaFVarIds_576_);
lean_inc(v_mctx_575_);
lean_dec(v___x_574_);
v___x_580_ = lean_box(0);
v_isShared_581_ = v_isSharedCheck_589_;
goto v_resetjp_579_;
}
v_resetjp_579_:
{
lean_object* v___x_582_; lean_object* v___x_583_; lean_object* v___x_585_; 
v___x_582_ = lean_box(0);
v___x_583_ = lean_obj_once(&l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_mkProjections_spec__9_spec__12___redArg___closed__6, &l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_mkProjections_spec__9_spec__12___redArg___closed__6_once, _init_l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_mkProjections_spec__9_spec__12___redArg___closed__6);
if (v_isShared_581_ == 0)
{
lean_ctor_set(v___x_580_, 1, v___x_583_);
v___x_585_ = v___x_580_;
goto v_reusejp_584_;
}
else
{
lean_object* v_reuseFailAlloc_588_; 
v_reuseFailAlloc_588_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_588_, 0, v_mctx_575_);
lean_ctor_set(v_reuseFailAlloc_588_, 1, v___x_583_);
lean_ctor_set(v_reuseFailAlloc_588_, 2, v_zetaDeltaFVarIds_576_);
lean_ctor_set(v_reuseFailAlloc_588_, 3, v_postponed_577_);
lean_ctor_set(v_reuseFailAlloc_588_, 4, v_diag_578_);
v___x_585_ = v_reuseFailAlloc_588_;
goto v_reusejp_584_;
}
v_reusejp_584_:
{
lean_object* v___x_586_; uint8_t v_tag_587_; 
v___x_586_ = lean_st_ref_put(v___y_551_, v___x_585_);
v_tag_587_ = 0;
struct lean_results_1 _res = {v___x_582_, v_tag_587_};
return _res;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00Lean_Meta_mkProjections_spec__7_spec__9___redArg___boxed(lean_object* v_declName_594_, lean_object* v_s_595_, lean_object* v___y_596_, lean_object* v___y_597_, lean_object* v___y_598_){
_start:
{
uint8_t v_s_boxed_599_; lean_object* v_res_600_; 
v_s_boxed_599_ = lean_unbox(v_s_595_);
{
struct lean_results_1 _res = l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00Lean_Meta_mkProjections_spec__7_spec__9___redArg(v_declName_594_, v_s_boxed_599_, v___y_596_, v___y_597_);
v_res_600_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_600_, 0, _res.v0);
}
lean_dec(v___y_597_);
lean_dec(v___y_596_);
return v_res_600_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_setReducibleAttribute___at___00Lean_Meta_mkProjections_spec__7(lean_object* v_declName_601_, lean_object* v___y_602_, lean_object* v___y_603_, lean_object* v___y_604_, lean_object* v___y_605_){
_start:
{
uint8_t v___x_607_; 
v___x_607_ = 0;
return l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00Lean_Meta_mkProjections_spec__7_spec__9___redArg(v_declName_601_, v___x_607_, v___y_603_, v___y_605_);
}
}
LEAN_EXPORT lean_object* l_Lean_setReducibleAttribute___at___00Lean_Meta_mkProjections_spec__7___boxed(lean_object* v_declName_610_, lean_object* v___y_611_, lean_object* v___y_612_, lean_object* v___y_613_, lean_object* v___y_614_, lean_object* v___y_615_){
_start:
{
lean_object* v_res_616_; 
{
struct lean_results_1 _res = l_Lean_setReducibleAttribute___at___00Lean_Meta_mkProjections_spec__7(v_declName_610_, v___y_611_, v___y_612_, v___y_613_, v___y_614_);
v_res_616_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_616_, 0, _res.v0);
}
lean_dec(v___y_614_);
lean_dec_ref(v___y_613_);
lean_dec(v___y_612_);
lean_dec_ref(v___y_611_);
return v_res_616_;
}
}
static lean_object* _init_l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_mkProjections_spec__10___redArg___lam__0___closed__1(void){
_start:
{
lean_object* v___x_618_; lean_object* v___x_619_; 
v___x_618_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_mkProjections_spec__10___redArg___lam__0___closed__0));
v___x_619_ = l_Lean_stringToMessageData(v___x_618_);
return v___x_619_;
}
}
static lean_object* _init_l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_mkProjections_spec__10___redArg___lam__0___closed__3(void){
_start:
{
lean_object* v___x_621_; lean_object* v___x_622_; 
v___x_621_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_mkProjections_spec__10___redArg___lam__0___closed__2));
v___x_622_ = l_Lean_stringToMessageData(v___x_621_);
return v___x_622_;
}
}
static lean_object* _init_l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_mkProjections_spec__10___redArg___lam__0___closed__5(void){
_start:
{
lean_object* v___x_624_; lean_object* v___x_625_; 
v___x_624_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_mkProjections_spec__10___redArg___lam__0___closed__4));
v___x_625_ = l_Lean_stringToMessageData(v___x_624_);
return v___x_625_;
}
}
static lean_object* _init_l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_mkProjections_spec__10___redArg___lam__0___closed__7(void){
_start:
{
lean_object* v___x_627_; lean_object* v___x_628_; 
v___x_627_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_mkProjections_spec__10___redArg___lam__0___closed__6));
v___x_628_ = l_Lean_stringToMessageData(v___x_627_);
return v___x_628_;
}
}
static lean_object* _init_l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_mkProjections_spec__10___redArg___lam__0___closed__9(void){
_start:
{
lean_object* v___x_630_; lean_object* v___x_631_; 
v___x_630_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_mkProjections_spec__10___redArg___lam__0___closed__8));
v___x_631_ = l_Lean_stringToMessageData(v___x_630_);
return v___x_631_;
}
}
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_mkProjections_spec__10___redArg___lam__0(lean_object* v___x_632_, lean_object* v_projName_633_, lean_object* v___x_634_, lean_object* v_a_635_, uint8_t v_instImplicit_636_, lean_object* v___x_637_, lean_object* v_params_638_, lean_object* v_self_639_, lean_object* v_b_640_, uint8_t v___x_641_, lean_object* v_a_642_, lean_object* v___x_643_, lean_object* v_paramInfoOverrides_644_, lean_object* v_n_645_, lean_object* v_ref_646_, lean_object* v___x_647_, uint8_t v_a_648_, lean_object* v_____r_649_, lean_object* v___y_650_, lean_object* v___y_651_, lean_object* v___y_652_, lean_object* v___y_653_){
_start:
{
lean_object* v___y_656_; lean_object* v___y_657_; lean_object* v___y_702_; lean_object* v___y_703_; lean_object* v___y_704_; lean_object* v___y_708_; lean_object* v___y_709_; uint8_t v___y_710_; lean_object* v___y_711_; lean_object* v___y_712_; lean_object* v___y_713_; lean_object* v___y_720_; uint8_t v___y_721_; lean_object* v___y_722_; lean_object* v___y_723_; lean_object* v___y_724_; lean_object* v___y_725_; lean_object* v___x_785_; lean_object* v___x_786_; uint8_t v___x_787_; 
v___x_785_ = l_List_lengthTR___redArg(v_paramInfoOverrides_644_);
v___x_786_ = lean_array_get_size(v_params_638_);
v___x_787_ = lean_nat_dec_le(v___x_785_, v___x_786_);
lean_dec(v___x_785_);
if (v___x_787_ == 0)
{
lean_object* v___x_788_; lean_object* v___x_789_; lean_object* v___x_790_; lean_object* v___x_791_; lean_object* v___x_792_; lean_object* v___x_793_; lean_object* v___x_794_; lean_object* v___x_795_; lean_object* v___x_796_; lean_object* v___y_797_; uint8_t v___y_798_; 
v___x_788_ = lean_obj_once(&l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_mkProjections_spec__10___redArg___lam__0___closed__1, &l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_mkProjections_spec__10___redArg___lam__0___closed__1_once, _init_l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_mkProjections_spec__10___redArg___lam__0___closed__1);
lean_inc(v_projName_633_);
v___x_789_ = l_Lean_MessageData_ofName(v_projName_633_);
v___x_790_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_790_, 0, v___x_788_);
lean_ctor_set(v___x_790_, 1, v___x_789_);
v___x_791_ = lean_obj_once(&l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_mkProjections_spec__10___redArg___lam__0___closed__7, &l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_mkProjections_spec__10___redArg___lam__0___closed__7_once, _init_l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_mkProjections_spec__10___redArg___lam__0___closed__7);
v___x_792_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_792_, 0, v___x_790_);
lean_ctor_set(v___x_792_, 1, v___x_791_);
lean_inc(v_n_645_);
v___x_793_ = l_Lean_MessageData_ofConstName(v_n_645_, v___x_787_);
v___x_794_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_794_, 0, v___x_792_);
lean_ctor_set(v___x_794_, 1, v___x_793_);
v___x_795_ = lean_obj_once(&l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_mkProjections_spec__10___redArg___lam__0___closed__9, &l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_mkProjections_spec__10___redArg___lam__0___closed__9_once, _init_l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_mkProjections_spec__10___redArg___lam__0___closed__9);
v___x_796_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_796_, 0, v___x_794_);
lean_ctor_set(v___x_796_, 1, v___x_795_);
{
struct lean_results_1 _res = l_Lean_throwErrorAt___at___00Lean_Meta_mkProjections_spec__8___redArg(v_ref_646_, v___x_796_, v___y_650_, v___y_651_, v___y_652_, v___y_653_);
v___y_797_ = _res.v0;
v___y_798_ = _res.v1;
}
if (v___y_798_ == 0)
{
lean_dec(v___y_797_);
goto v___jp_760_;
}
else
{
uint8_t v_tag_799_; 
lean_dec(v___x_647_);
lean_dec(v_n_645_);
lean_dec_ref(v_self_639_);
lean_dec(v___x_637_);
lean_dec(v_a_635_);
lean_dec(v___x_634_);
lean_dec(v_projName_633_);
lean_dec_ref(v___x_632_);
v_tag_799_ = 1;
struct lean_results_1 _res = {v___y_797_, v_tag_799_};
return _res;
}
}
else
{
goto v___jp_760_;
}
v___jp_655_:
{
lean_object* v___x_658_; lean_object* v_env_659_; lean_object* v_nextMacroScope_660_; lean_object* v_ngen_661_; lean_object* v_auxDeclNGen_662_; lean_object* v_traceState_663_; lean_object* v_recordedDeps_664_; lean_object* v_messages_665_; lean_object* v_infoState_666_; lean_object* v_snapshotTasks_667_; lean_object* v___x_669_; uint8_t v_isShared_670_; uint8_t v_isSharedCheck_699_; 
v___x_658_ = lean_st_ref_take(v___y_656_);
v_env_659_ = lean_ctor_get(v___x_658_, 0);
v_nextMacroScope_660_ = lean_ctor_get(v___x_658_, 1);
v_ngen_661_ = lean_ctor_get(v___x_658_, 2);
v_auxDeclNGen_662_ = lean_ctor_get(v___x_658_, 3);
v_traceState_663_ = lean_ctor_get(v___x_658_, 4);
v_recordedDeps_664_ = lean_ctor_get(v___x_658_, 6);
v_messages_665_ = lean_ctor_get(v___x_658_, 7);
v_infoState_666_ = lean_ctor_get(v___x_658_, 8);
v_snapshotTasks_667_ = lean_ctor_get(v___x_658_, 9);
v_isSharedCheck_699_ = !lean_is_exclusive(v___x_658_);
if (v_isSharedCheck_699_ == 0)
{
lean_object* v_unused_700_; 
v_unused_700_ = lean_ctor_get(v___x_658_, 5);
lean_dec(v_unused_700_);
v___x_669_ = v___x_658_;
v_isShared_670_ = v_isSharedCheck_699_;
goto v_resetjp_668_;
}
else
{
lean_inc(v_snapshotTasks_667_);
lean_inc(v_infoState_666_);
lean_inc(v_messages_665_);
lean_inc(v_recordedDeps_664_);
lean_inc(v_traceState_663_);
lean_inc(v_auxDeclNGen_662_);
lean_inc(v_ngen_661_);
lean_inc(v_nextMacroScope_660_);
lean_inc(v_env_659_);
lean_dec(v___x_658_);
v___x_669_ = lean_box(0);
v_isShared_670_ = v_isSharedCheck_699_;
goto v_resetjp_668_;
}
v_resetjp_668_:
{
lean_object* v_name_671_; lean_object* v___x_672_; lean_object* v___x_673_; lean_object* v___x_675_; 
v_name_671_ = lean_ctor_get(v___x_632_, 0);
lean_inc(v_name_671_);
lean_dec_ref(v___x_632_);
lean_inc(v_projName_633_);
v___x_672_ = l_Lean_addProjectionFnInfo(v_env_659_, v_projName_633_, v_name_671_, v___x_634_, v_a_635_, v_instImplicit_636_);
v___x_673_ = lean_obj_once(&l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_mkProjections_spec__9_spec__12___redArg___closed__1, &l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_mkProjections_spec__9_spec__12___redArg___closed__1_once, _init_l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_mkProjections_spec__9_spec__12___redArg___closed__1);
if (v_isShared_670_ == 0)
{
lean_ctor_set(v___x_669_, 5, v___x_673_);
lean_ctor_set(v___x_669_, 0, v___x_672_);
v___x_675_ = v___x_669_;
goto v_reusejp_674_;
}
else
{
lean_object* v_reuseFailAlloc_698_; 
v_reuseFailAlloc_698_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_698_, 0, v___x_672_);
lean_ctor_set(v_reuseFailAlloc_698_, 1, v_nextMacroScope_660_);
lean_ctor_set(v_reuseFailAlloc_698_, 2, v_ngen_661_);
lean_ctor_set(v_reuseFailAlloc_698_, 3, v_auxDeclNGen_662_);
lean_ctor_set(v_reuseFailAlloc_698_, 4, v_traceState_663_);
lean_ctor_set(v_reuseFailAlloc_698_, 5, v___x_673_);
lean_ctor_set(v_reuseFailAlloc_698_, 6, v_recordedDeps_664_);
lean_ctor_set(v_reuseFailAlloc_698_, 7, v_messages_665_);
lean_ctor_set(v_reuseFailAlloc_698_, 8, v_infoState_666_);
lean_ctor_set(v_reuseFailAlloc_698_, 9, v_snapshotTasks_667_);
v___x_675_ = v_reuseFailAlloc_698_;
goto v_reusejp_674_;
}
v_reusejp_674_:
{
lean_object* v___x_676_; lean_object* v___x_677_; lean_object* v_mctx_678_; lean_object* v_zetaDeltaFVarIds_679_; lean_object* v_postponed_680_; lean_object* v_diag_681_; lean_object* v___x_683_; uint8_t v_isShared_684_; uint8_t v_isSharedCheck_696_; 
v___x_676_ = lean_st_ref_put(v___y_656_, v___x_675_);
v___x_677_ = lean_st_ref_take(v___y_657_);
v_mctx_678_ = lean_ctor_get(v___x_677_, 0);
v_zetaDeltaFVarIds_679_ = lean_ctor_get(v___x_677_, 2);
v_postponed_680_ = lean_ctor_get(v___x_677_, 3);
v_diag_681_ = lean_ctor_get(v___x_677_, 4);
v_isSharedCheck_696_ = !lean_is_exclusive(v___x_677_);
if (v_isSharedCheck_696_ == 0)
{
lean_object* v_unused_697_; 
v_unused_697_ = lean_ctor_get(v___x_677_, 1);
lean_dec(v_unused_697_);
v___x_683_ = v___x_677_;
v_isShared_684_ = v_isSharedCheck_696_;
goto v_resetjp_682_;
}
else
{
lean_inc(v_diag_681_);
lean_inc(v_postponed_680_);
lean_inc(v_zetaDeltaFVarIds_679_);
lean_inc(v_mctx_678_);
lean_dec(v___x_677_);
v___x_683_ = lean_box(0);
v_isShared_684_ = v_isSharedCheck_696_;
goto v_resetjp_682_;
}
v_resetjp_682_:
{
lean_object* v___x_685_; lean_object* v___x_687_; 
v___x_685_ = lean_obj_once(&l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_mkProjections_spec__9_spec__12___redArg___closed__6, &l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_mkProjections_spec__9_spec__12___redArg___closed__6_once, _init_l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_mkProjections_spec__9_spec__12___redArg___closed__6);
if (v_isShared_684_ == 0)
{
lean_ctor_set(v___x_683_, 1, v___x_685_);
v___x_687_ = v___x_683_;
goto v_reusejp_686_;
}
else
{
lean_object* v_reuseFailAlloc_695_; 
v_reuseFailAlloc_695_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_695_, 0, v_mctx_678_);
lean_ctor_set(v_reuseFailAlloc_695_, 1, v___x_685_);
lean_ctor_set(v_reuseFailAlloc_695_, 2, v_zetaDeltaFVarIds_679_);
lean_ctor_set(v_reuseFailAlloc_695_, 3, v_postponed_680_);
lean_ctor_set(v_reuseFailAlloc_695_, 4, v_diag_681_);
v___x_687_ = v_reuseFailAlloc_695_;
goto v_reusejp_686_;
}
v_reusejp_686_:
{
lean_object* v___x_688_; lean_object* v___x_689_; lean_object* v___x_690_; lean_object* v___x_691_; lean_object* v___x_692_; lean_object* v___x_693_; uint8_t v_tag_694_; 
v___x_688_ = lean_st_ref_put(v___y_657_, v___x_687_);
v___x_689_ = l_Lean_Expr_const___override(v_projName_633_, v___x_637_);
v___x_690_ = l_Lean_mkAppN(v___x_689_, v_params_638_);
v___x_691_ = l_Lean_Expr_app___override(v___x_690_, v_self_639_);
v___x_692_ = l_Lean_Expr_bindingBody_x21(v_b_640_);
v___x_693_ = lean_expr_instantiate1(v___x_692_, v___x_691_);
lean_dec_ref(v___x_691_);
lean_dec_ref(v___x_692_);
v_tag_694_ = 0;
struct lean_results_1 _res = {v___x_693_, v_tag_694_};
return _res;
}
}
}
}
}
v___jp_701_:
{
if (lean_ptr_tag(v___y_704_) == 0)
{
lean_dec_ref_known(v___y_704_, 1);
v___y_656_ = v___y_702_;
v___y_657_ = v___y_703_;
goto v___jp_655_;
}
else
{
lean_object* v_a_705_; uint8_t v_tag_706_; 
lean_dec_ref(v_self_639_);
lean_dec(v___x_637_);
lean_dec(v_a_635_);
lean_dec(v___x_634_);
lean_dec(v_projName_633_);
lean_dec_ref(v___x_632_);
v_a_705_ = lean_ctor_get(v___y_704_, 0);
lean_inc(v_a_705_);
lean_dec_ref_known(v___y_704_, 1);
v_tag_706_ = 1;
struct lean_results_1 _res = {v_a_705_, v_tag_706_};
return _res;
}
}
v___jp_707_:
{
lean_object* v___x_714_; lean_object* v___x_715_; lean_object* v___x_716_; lean_object* v___x_717_; lean_object* v___x_718_; 
v___x_714_ = lean_box(0);
lean_inc(v_projName_633_);
v___x_715_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_715_, 0, v_projName_633_);
lean_ctor_set(v___x_715_, 1, v___x_714_);
v___x_716_ = lean_alloc_ctor(0, 3, 1);
lean_ctor_set(v___x_716_, 0, v___y_712_);
lean_ctor_set(v___x_716_, 1, v___y_711_);
lean_ctor_set(v___x_716_, 2, v___x_715_);
lean_ctor_set_uint8(v___x_716_, sizeof(void*)*3, v___x_641_);
v___x_717_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_717_, 0, v___x_716_);
{
struct lean_results_1 _res = l_Lean_addDecl(v___x_717_, v___y_710_, v___y_708_, v___y_709_);
v___x_718_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_718_, 0, _res.v0);
}
lean_dec_ref(v___y_708_);
v___y_702_ = v___y_709_;
v___y_703_ = v___y_713_;
v___y_704_ = v___x_718_;
goto v___jp_701_;
}
v___jp_719_:
{
uint8_t v___x_726_; lean_object* v___x_727_; lean_object* v_toCold_728_; lean_object* v_currRecDepth_729_; lean_object* v_ref_730_; uint16_t v_optionFlags_731_; uint8_t v_suppressElabErrors_732_; uint8_t v_checkDeprecated_733_; uint8_t v_isRecordingDeps_734_; lean_object* v___x_735_; lean_object* v___x_736_; lean_object* v___x_737_; lean_object* v___x_738_; lean_object* v_ref_739_; lean_object* v___x_740_; 
v___x_726_ = 0;
v___x_727_ = l_Lean_LocalContext_mkForall(v_a_642_, v___x_643_, v___y_720_, v___x_641_, v___x_726_);
lean_dec_ref(v___y_720_);
v_toCold_728_ = lean_ctor_get(v___y_724_, 0);
v_currRecDepth_729_ = lean_ctor_get(v___y_724_, 1);
v_ref_730_ = lean_ctor_get(v___y_724_, 2);
v_optionFlags_731_ = lean_ctor_get_uint16(v___y_724_, sizeof(void*)*3);
v_suppressElabErrors_732_ = lean_ctor_get_uint8(v___y_724_, sizeof(void*)*3 + 2);
v_checkDeprecated_733_ = lean_ctor_get_uint8(v___y_724_, sizeof(void*)*3 + 3);
v_isRecordingDeps_734_ = lean_ctor_get_uint8(v___y_724_, sizeof(void*)*3 + 4);
v___x_735_ = l_Lean_Expr_inferImplicit(v___x_727_, v___x_634_, v___x_641_);
v___x_736_ = l_Lean_Expr_updateForallBinderInfos(v___x_735_, v_paramInfoOverrides_644_);
lean_inc_ref(v_self_639_);
lean_inc(v_a_635_);
v___x_737_ = l_Lean_Expr_proj___override(v_n_645_, v_a_635_, v_self_639_);
v___x_738_ = l_Lean_LocalContext_mkLambda(v_a_642_, v___x_643_, v___x_737_, v___x_641_, v___x_726_);
lean_dec_ref(v___x_737_);
v_ref_739_ = l_Lean_replaceRef(v_ref_646_, v_ref_730_);
lean_inc(v_currRecDepth_729_);
lean_inc_ref(v_toCold_728_);
v___x_740_ = lean_alloc_ctor(0, 3, 5);
lean_ctor_set(v___x_740_, 0, v_toCold_728_);
lean_ctor_set(v___x_740_, 1, v_currRecDepth_729_);
lean_ctor_set(v___x_740_, 2, v_ref_739_);
lean_ctor_set_uint16(v___x_740_, sizeof(void*)*3, v_optionFlags_731_);
lean_ctor_set_uint8(v___x_740_, sizeof(void*)*3 + 2, v_suppressElabErrors_732_);
lean_ctor_set_uint8(v___x_740_, sizeof(void*)*3 + 3, v_checkDeprecated_733_);
lean_ctor_set_uint8(v___x_740_, sizeof(void*)*3 + 4, v_isRecordingDeps_734_);
if (v___y_721_ == 0)
{
lean_object* v___x_741_; lean_object* v___y_742_; uint8_t v___y_743_; 
v___x_741_ = lean_box(1);
lean_inc(v_projName_633_);
{
struct lean_results_1 _res = l_Lean_mkDefinitionValInferringUnsafe___at___00Lean_Meta_mkProjections_spec__6___redArg(v_projName_633_, v___x_647_, v___x_736_, v___x_738_, v___x_741_, v___y_725_);
v___y_742_ = _res.v0;
v___y_743_ = _res.v1;
}
if (v___y_743_ == 0)
{
lean_object* v___x_744_; lean_object* v___y_745_; uint8_t v___y_746_; 
v___x_744_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_744_, 0, v___y_742_);
{
struct lean_results_1 _res = l_Lean_addDecl(v___x_744_, v___x_726_, v___x_740_, v___y_725_);
v___y_745_ = _res.v0;
v___y_746_ = _res.v1;
}
if (v___y_746_ == 0)
{
lean_dec(v___y_745_);
if (v_instImplicit_636_ == 0)
{
lean_object* v___x_747_; 
lean_inc(v_projName_633_);
{
struct lean_results_1 _res = l_Lean_setReducibleAttribute___at___00Lean_Meta_mkProjections_spec__7(v_projName_633_, v___y_722_, v___y_723_, v___x_740_, v___y_725_);
v___x_747_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_747_, 0, _res.v0);
}
lean_dec_ref_known(v___x_740_, 3);
v___y_702_ = v___y_725_;
v___y_703_ = v___y_723_;
v___y_704_ = v___x_747_;
goto v___jp_701_;
}
else
{
lean_dec_ref_known(v___x_740_, 3);
v___y_656_ = v___y_725_;
v___y_657_ = v___y_723_;
goto v___jp_655_;
}
}
else
{
uint8_t v_tag_748_; 
lean_dec_ref_known(v___x_740_, 3);
lean_dec_ref(v_self_639_);
lean_dec(v___x_637_);
lean_dec(v_a_635_);
lean_dec(v___x_634_);
lean_dec(v_projName_633_);
lean_dec_ref(v___x_632_);
v_tag_748_ = 1;
struct lean_results_1 _res = {v___y_745_, v_tag_748_};
return _res;
}
}
else
{
uint8_t v_tag_749_; 
lean_dec_ref_known(v___x_740_, 3);
lean_dec_ref(v_self_639_);
lean_dec(v___x_637_);
lean_dec(v_a_635_);
lean_dec(v___x_634_);
lean_dec(v_projName_633_);
lean_dec_ref(v___x_632_);
v_tag_749_ = 1;
struct lean_results_1 _res = {v___y_742_, v_tag_749_};
return _res;
}
}
else
{
lean_object* v___x_750_; lean_object* v___x_751_; lean_object* v_env_752_; uint8_t v___x_753_; 
lean_inc_ref(v___x_736_);
lean_inc(v_projName_633_);
v___x_750_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_750_, 0, v_projName_633_);
lean_ctor_set(v___x_750_, 1, v___x_647_);
lean_ctor_set(v___x_750_, 2, v___x_736_);
v___x_751_ = lean_st_ref_get(v___y_725_);
v_env_752_ = lean_ctor_get(v___x_751_, 0);
lean_inc_ref_n(v_env_752_, 2);
lean_dec(v___x_751_);
v___x_753_ = l_Lean_Environment_hasUnsafe(v_env_752_, v___x_736_);
lean_dec_ref(v___x_736_);
if (v___x_753_ == 0)
{
uint8_t v___x_754_; 
v___x_754_ = l_Lean_Environment_hasUnsafe(v_env_752_, v___x_738_);
if (v___x_754_ == 0)
{
lean_object* v___x_755_; lean_object* v___x_756_; lean_object* v___x_757_; lean_object* v___x_758_; lean_object* v___x_759_; 
v___x_755_ = lean_box(0);
lean_inc(v_projName_633_);
v___x_756_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_756_, 0, v_projName_633_);
lean_ctor_set(v___x_756_, 1, v___x_755_);
v___x_757_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_757_, 0, v___x_750_);
lean_ctor_set(v___x_757_, 1, v___x_738_);
lean_ctor_set(v___x_757_, 2, v___x_756_);
v___x_758_ = lean_alloc_ctor(2, 1, 0);
lean_ctor_set(v___x_758_, 0, v___x_757_);
{
struct lean_results_1 _res = l_Lean_addDecl(v___x_758_, v___x_726_, v___x_740_, v___y_725_);
v___x_759_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_759_, 0, _res.v0);
}
lean_dec_ref_known(v___x_740_, 3);
v___y_702_ = v___y_725_;
v___y_703_ = v___y_723_;
v___y_704_ = v___x_759_;
goto v___jp_701_;
}
else
{
v___y_708_ = v___x_740_;
v___y_709_ = v___y_725_;
v___y_710_ = v___x_726_;
v___y_711_ = v___x_738_;
v___y_712_ = v___x_750_;
v___y_713_ = v___y_723_;
goto v___jp_707_;
}
}
else
{
lean_dec_ref(v_env_752_);
v___y_708_ = v___x_740_;
v___y_709_ = v___y_725_;
v___y_710_ = v___x_726_;
v___y_711_ = v___x_738_;
v___y_712_ = v___x_750_;
v___y_713_ = v___y_723_;
goto v___jp_707_;
}
}
}
v___jp_760_:
{
lean_object* v___x_761_; lean_object* v___x_762_; lean_object* v___y_763_; uint8_t v___y_764_; 
v___x_761_ = l_Lean_Expr_bindingDomain_x21(v_b_640_);
v___x_762_ = lean_expr_consume_type_annotations(v___x_761_);
lean_inc_ref(v___x_762_);
{
struct lean_results_1 _res = l_Lean_Meta_isProp(v___x_762_, v___y_650_, v___y_651_, v___y_652_, v___y_653_);
v___y_763_ = _res.v0;
v___y_764_ = _res.v1;
}
if (v___y_764_ == 0)
{
if (v_a_648_ == 0)
{
uint8_t v___x_765_; 
v___x_765_ = lean_unbox(v___y_763_);
lean_dec(v___y_763_);
v___y_720_ = v___x_762_;
v___y_721_ = v___x_765_;
v___y_722_ = v___y_650_;
v___y_723_ = v___y_651_;
v___y_724_ = v___y_652_;
v___y_725_ = v___y_653_;
goto v___jp_719_;
}
else
{
uint8_t v___x_766_; 
v___x_766_ = lean_unbox(v___y_763_);
if (v___x_766_ == 0)
{
lean_object* v___x_767_; lean_object* v___x_768_; lean_object* v___x_769_; lean_object* v___x_770_; lean_object* v___x_771_; uint8_t v___x_772_; lean_object* v___x_773_; lean_object* v___x_774_; lean_object* v___x_775_; lean_object* v___x_776_; lean_object* v___x_777_; lean_object* v___x_778_; lean_object* v___y_779_; uint8_t v___y_780_; 
v___x_767_ = lean_obj_once(&l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_mkProjections_spec__10___redArg___lam__0___closed__1, &l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_mkProjections_spec__10___redArg___lam__0___closed__1_once, _init_l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_mkProjections_spec__10___redArg___lam__0___closed__1);
lean_inc(v_projName_633_);
v___x_768_ = l_Lean_MessageData_ofName(v_projName_633_);
v___x_769_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_769_, 0, v___x_767_);
lean_ctor_set(v___x_769_, 1, v___x_768_);
v___x_770_ = lean_obj_once(&l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_mkProjections_spec__10___redArg___lam__0___closed__3, &l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_mkProjections_spec__10___redArg___lam__0___closed__3_once, _init_l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_mkProjections_spec__10___redArg___lam__0___closed__3);
v___x_771_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_771_, 0, v___x_769_);
lean_ctor_set(v___x_771_, 1, v___x_770_);
v___x_772_ = lean_unbox(v___y_763_);
lean_inc(v_n_645_);
v___x_773_ = l_Lean_MessageData_ofConstName(v_n_645_, v___x_772_);
v___x_774_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_774_, 0, v___x_771_);
lean_ctor_set(v___x_774_, 1, v___x_773_);
v___x_775_ = lean_obj_once(&l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_mkProjections_spec__10___redArg___lam__0___closed__5, &l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_mkProjections_spec__10___redArg___lam__0___closed__5_once, _init_l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_mkProjections_spec__10___redArg___lam__0___closed__5);
v___x_776_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_776_, 0, v___x_774_);
lean_ctor_set(v___x_776_, 1, v___x_775_);
lean_inc_ref(v___x_762_);
v___x_777_ = l_Lean_indentExpr(v___x_762_);
v___x_778_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_778_, 0, v___x_776_);
lean_ctor_set(v___x_778_, 1, v___x_777_);
{
struct lean_results_1 _res = l_Lean_throwErrorAt___at___00Lean_Meta_mkProjections_spec__8___redArg(v_ref_646_, v___x_778_, v___y_650_, v___y_651_, v___y_652_, v___y_653_);
v___y_779_ = _res.v0;
v___y_780_ = _res.v1;
}
if (v___y_780_ == 0)
{
uint8_t v___x_781_; 
lean_dec(v___y_779_);
v___x_781_ = lean_unbox(v___y_763_);
lean_dec(v___y_763_);
v___y_720_ = v___x_762_;
v___y_721_ = v___x_781_;
v___y_722_ = v___y_650_;
v___y_723_ = v___y_651_;
v___y_724_ = v___y_652_;
v___y_725_ = v___y_653_;
goto v___jp_719_;
}
else
{
uint8_t v_tag_782_; 
lean_dec(v___y_763_);
lean_dec_ref(v___x_762_);
lean_dec(v___x_647_);
lean_dec(v_n_645_);
lean_dec_ref(v_self_639_);
lean_dec(v___x_637_);
lean_dec(v_a_635_);
lean_dec(v___x_634_);
lean_dec(v_projName_633_);
lean_dec_ref(v___x_632_);
v_tag_782_ = 1;
struct lean_results_1 _res = {v___y_779_, v_tag_782_};
return _res;
}
}
else
{
uint8_t v___x_783_; 
v___x_783_ = lean_unbox(v___y_763_);
lean_dec(v___y_763_);
v___y_720_ = v___x_762_;
v___y_721_ = v___x_783_;
v___y_722_ = v___y_650_;
v___y_723_ = v___y_651_;
v___y_724_ = v___y_652_;
v___y_725_ = v___y_653_;
goto v___jp_719_;
}
}
}
else
{
uint8_t v_tag_784_; 
lean_dec_ref(v___x_762_);
lean_dec(v___x_647_);
lean_dec(v_n_645_);
lean_dec_ref(v_self_639_);
lean_dec(v___x_637_);
lean_dec(v_a_635_);
lean_dec(v___x_634_);
lean_dec(v_projName_633_);
lean_dec_ref(v___x_632_);
v_tag_784_ = 1;
struct lean_results_1 _res = {v___y_763_, v_tag_784_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_mkProjections_spec__10___redArg___lam__0___boxed(lean_object** _args){
lean_object* v___x_800_ = _args[0];
lean_object* v_projName_801_ = _args[1];
lean_object* v___x_802_ = _args[2];
lean_object* v_a_803_ = _args[3];
lean_object* v_instImplicit_804_ = _args[4];
lean_object* v___x_805_ = _args[5];
lean_object* v_params_806_ = _args[6];
lean_object* v_self_807_ = _args[7];
lean_object* v_b_808_ = _args[8];
lean_object* v___x_809_ = _args[9];
lean_object* v_a_810_ = _args[10];
lean_object* v___x_811_ = _args[11];
lean_object* v_paramInfoOverrides_812_ = _args[12];
lean_object* v_n_813_ = _args[13];
lean_object* v_ref_814_ = _args[14];
lean_object* v___x_815_ = _args[15];
lean_object* v_a_816_ = _args[16];
lean_object* v_____r_817_ = _args[17];
lean_object* v___y_818_ = _args[18];
lean_object* v___y_819_ = _args[19];
lean_object* v___y_820_ = _args[20];
lean_object* v___y_821_ = _args[21];
lean_object* v___y_822_ = _args[22];
_start:
{
uint8_t v_instImplicit_boxed_823_; uint8_t v___x_16529__boxed_824_; uint8_t v_a_16535__boxed_825_; lean_object* v_res_826_; 
v_instImplicit_boxed_823_ = lean_unbox(v_instImplicit_804_);
v___x_16529__boxed_824_ = lean_unbox(v___x_809_);
v_a_16535__boxed_825_ = lean_unbox(v_a_816_);
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_mkProjections_spec__10___redArg___lam__0(v___x_800_, v_projName_801_, v___x_802_, v_a_803_, v_instImplicit_boxed_823_, v___x_805_, v_params_806_, v_self_807_, v_b_808_, v___x_16529__boxed_824_, v_a_810_, v___x_811_, v_paramInfoOverrides_812_, v_n_813_, v_ref_814_, v___x_815_, v_a_16535__boxed_825_, v_____r_817_, v___y_818_, v___y_819_, v___y_820_, v___y_821_);
v_res_826_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_826_, 0, _res.v0);
}
lean_dec(v___y_821_);
lean_dec_ref(v___y_820_);
lean_dec(v___y_819_);
lean_dec_ref(v___y_818_);
lean_dec(v_ref_814_);
lean_dec(v_paramInfoOverrides_812_);
lean_dec_ref(v___x_811_);
lean_dec_ref(v_a_810_);
lean_dec_ref(v_b_808_);
lean_dec_ref(v_params_806_);
return v_res_826_;
}
}
static lean_object* _init_l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_mkProjections_spec__10___redArg___lam__1___closed__1(void){
_start:
{
lean_object* v___x_828_; lean_object* v___x_829_; 
v___x_828_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_mkProjections_spec__10___redArg___lam__1___closed__0));
v___x_829_ = l_Lean_stringToMessageData(v___x_828_);
return v___x_829_;
}
}
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_mkProjections_spec__10___redArg___lam__1(uint8_t v___x_830_, lean_object* v_projName_831_, lean_object* v_n_832_, lean_object* v_ref_833_, lean_object* v___f_834_, lean_object* v___y_835_, lean_object* v___y_836_, lean_object* v___y_837_, lean_object* v___y_838_){
_start:
{
if (v___x_830_ == 0)
{
lean_object* v___x_840_; lean_object* v___x_841_; lean_object* v___x_842_; lean_object* v___x_843_; lean_object* v___x_844_; lean_object* v___x_845_; lean_object* v___x_846_; lean_object* v___x_847_; lean_object* v___x_848_; lean_object* v___y_849_; uint8_t v___y_850_; 
v___x_840_ = lean_obj_once(&l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_mkProjections_spec__10___redArg___lam__0___closed__1, &l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_mkProjections_spec__10___redArg___lam__0___closed__1_once, _init_l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_mkProjections_spec__10___redArg___lam__0___closed__1);
v___x_841_ = l_Lean_MessageData_ofName(v_projName_831_);
v___x_842_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_842_, 0, v___x_840_);
lean_ctor_set(v___x_842_, 1, v___x_841_);
v___x_843_ = lean_obj_once(&l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_mkProjections_spec__10___redArg___lam__0___closed__7, &l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_mkProjections_spec__10___redArg___lam__0___closed__7_once, _init_l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_mkProjections_spec__10___redArg___lam__0___closed__7);
v___x_844_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_844_, 0, v___x_842_);
lean_ctor_set(v___x_844_, 1, v___x_843_);
v___x_845_ = l_Lean_MessageData_ofConstName(v_n_832_, v___x_830_);
v___x_846_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_846_, 0, v___x_844_);
lean_ctor_set(v___x_846_, 1, v___x_845_);
v___x_847_ = lean_obj_once(&l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_mkProjections_spec__10___redArg___lam__1___closed__1, &l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_mkProjections_spec__10___redArg___lam__1___closed__1_once, _init_l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_mkProjections_spec__10___redArg___lam__1___closed__1);
v___x_848_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_848_, 0, v___x_846_);
lean_ctor_set(v___x_848_, 1, v___x_847_);
{
struct lean_results_1 _res = l_Lean_throwErrorAt___at___00Lean_Meta_mkProjections_spec__8___redArg(v_ref_833_, v___x_848_, v___y_835_, v___y_836_, v___y_837_, v___y_838_);
v___y_849_ = _res.v0;
v___y_850_ = _res.v1;
}
if (v___y_850_ == 0)
{
lean_object* v___x_851_; 
lean_inc(v___y_838_);
lean_inc_ref(v___y_837_);
lean_inc(v___y_836_);
lean_inc_ref(v___y_835_);
v___x_851_ = lean_apply_6(v___f_834_, v___y_849_, v___y_835_, v___y_836_, v___y_837_, v___y_838_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_851_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_851_);
lean_dec_ref(v___x_851_);
return _res;
}
else
{
uint8_t v_tag_852_; 
lean_dec_ref(v___f_834_);
v_tag_852_ = 1;
struct lean_results_1 _res = {v___y_849_, v_tag_852_};
return _res;
}
}
else
{
lean_object* v___x_853_; lean_object* v___x_854_; 
lean_dec(v_n_832_);
lean_dec(v_projName_831_);
v___x_853_ = lean_box(0);
lean_inc(v___y_838_);
lean_inc_ref(v___y_837_);
lean_inc(v___y_836_);
lean_inc_ref(v___y_835_);
v___x_854_ = lean_apply_6(v___f_834_, v___x_853_, v___y_835_, v___y_836_, v___y_837_, v___y_838_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_854_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_854_);
lean_dec_ref(v___x_854_);
return _res;
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_mkProjections_spec__10___redArg___lam__1___boxed(lean_object* v___x_855_, lean_object* v_projName_856_, lean_object* v_n_857_, lean_object* v_ref_858_, lean_object* v___f_859_, lean_object* v___y_860_, lean_object* v___y_861_, lean_object* v___y_862_, lean_object* v___y_863_, lean_object* v___y_864_){
_start:
{
uint8_t v___x_16851__boxed_865_; lean_object* v_res_866_; 
v___x_16851__boxed_865_ = lean_unbox(v___x_855_);
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_mkProjections_spec__10___redArg___lam__1(v___x_16851__boxed_865_, v_projName_856_, v_n_857_, v_ref_858_, v___f_859_, v___y_860_, v___y_861_, v___y_862_, v___y_863_);
v_res_866_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_866_, 0, _res.v0);
}
lean_dec(v___y_863_);
lean_dec_ref(v___y_862_);
lean_dec(v___y_861_);
lean_dec_ref(v___y_860_);
lean_dec(v_ref_858_);
return v_res_866_;
}
}
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_mkProjections_spec__10___redArg(lean_object* v_upperBound_867_, lean_object* v_projDecls_868_, lean_object* v___x_869_, lean_object* v___x_870_, uint8_t v_instImplicit_871_, lean_object* v___x_872_, lean_object* v_params_873_, lean_object* v_self_874_, lean_object* v_a_875_, lean_object* v___x_876_, lean_object* v_n_877_, lean_object* v___x_878_, uint8_t v_a_879_, lean_object* v_a_880_, lean_object* v_b_881_, lean_object* v___y_882_, lean_object* v___y_883_, lean_object* v___y_884_, lean_object* v___y_885_){
_start:
{
uint8_t v___x_887_; 
v___x_887_ = lean_nat_dec_lt(v_a_880_, v_upperBound_867_);
if (v___x_887_ == 0)
{
uint8_t v_tag_888_; 
lean_dec(v_a_880_);
lean_dec(v___x_878_);
lean_dec(v_n_877_);
lean_dec_ref(v___x_876_);
lean_dec_ref(v_a_875_);
lean_dec_ref(v_self_874_);
lean_dec_ref(v_params_873_);
lean_dec(v___x_872_);
lean_dec(v___x_870_);
lean_dec_ref(v___x_869_);
v_tag_888_ = 0;
struct lean_results_1 _res = {v_b_881_, v_tag_888_};
return _res;
}
else
{
lean_object* v___x_889_; lean_object* v_ref_890_; lean_object* v_projName_891_; lean_object* v_paramInfoOverrides_892_; lean_object* v___x_893_; lean_object* v___x_894_; lean_object* v___x_895_; lean_object* v___f_896_; uint8_t v___x_897_; lean_object* v___x_898_; lean_object* v___y_899_; uint8_t v___x_900_; lean_object* v___y_901_; uint8_t v___y_902_; 
v___x_889_ = lean_array_fget_borrowed(v_projDecls_868_, v_a_880_);
v_ref_890_ = lean_ctor_get(v___x_889_, 0);
v_projName_891_ = lean_ctor_get(v___x_889_, 1);
v_paramInfoOverrides_892_ = lean_ctor_get(v___x_889_, 2);
v___x_893_ = lean_box(v_instImplicit_871_);
v___x_894_ = lean_box(v___x_887_);
v___x_895_ = lean_box(v_a_879_);
lean_inc(v___x_878_);
lean_inc_n(v_ref_890_, 2);
lean_inc_n(v_n_877_, 2);
lean_inc(v_paramInfoOverrides_892_);
lean_inc_ref(v___x_876_);
lean_inc_ref(v_a_875_);
lean_inc_ref(v_b_881_);
lean_inc_ref(v_self_874_);
lean_inc_ref(v_params_873_);
lean_inc(v___x_872_);
lean_inc(v_a_880_);
lean_inc(v___x_870_);
lean_inc_n(v_projName_891_, 2);
lean_inc_ref(v___x_869_);
v___f_896_ = lean_alloc_closure((void*)(l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_mkProjections_spec__10___redArg___lam__0___boxed), 23, 17);
lean_closure_set(v___f_896_, 0, v___x_869_);
lean_closure_set(v___f_896_, 1, v_projName_891_);
lean_closure_set(v___f_896_, 2, v___x_870_);
lean_closure_set(v___f_896_, 3, v_a_880_);
lean_closure_set(v___f_896_, 4, v___x_893_);
lean_closure_set(v___f_896_, 5, v___x_872_);
lean_closure_set(v___f_896_, 6, v_params_873_);
lean_closure_set(v___f_896_, 7, v_self_874_);
lean_closure_set(v___f_896_, 8, v_b_881_);
lean_closure_set(v___f_896_, 9, v___x_894_);
lean_closure_set(v___f_896_, 10, v_a_875_);
lean_closure_set(v___f_896_, 11, v___x_876_);
lean_closure_set(v___f_896_, 12, v_paramInfoOverrides_892_);
lean_closure_set(v___f_896_, 13, v_n_877_);
lean_closure_set(v___f_896_, 14, v_ref_890_);
lean_closure_set(v___f_896_, 15, v___x_878_);
lean_closure_set(v___f_896_, 16, v___x_895_);
v___x_897_ = l_Lean_Expr_isForall(v_b_881_);
lean_dec_ref(v_b_881_);
v___x_898_ = lean_box(v___x_897_);
v___y_899_ = lean_alloc_closure((void*)(l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_mkProjections_spec__10___redArg___lam__1___boxed), 10, 5);
lean_closure_set(v___y_899_, 0, v___x_898_);
lean_closure_set(v___y_899_, 1, v_projName_891_);
lean_closure_set(v___y_899_, 2, v_n_877_);
lean_closure_set(v___y_899_, 3, v_ref_890_);
lean_closure_set(v___y_899_, 4, v___f_896_);
v___x_900_ = l_Lean_isPrivateName(v_projName_891_);
{
struct lean_results_1 _res = l_Lean_withoutExporting___at___00Lean_Meta_mkProjections_spec__9___redArg(v___y_899_, v___x_900_, v___y_882_, v___y_883_, v___y_884_, v___y_885_);
v___y_901_ = _res.v0;
v___y_902_ = _res.v1;
}
if (v___y_902_ == 0)
{
lean_object* v___x_903_; lean_object* v___x_904_; 
v___x_903_ = lean_unsigned_to_nat(1u);
v___x_904_ = lean_nat_add(v_a_880_, v___x_903_);
lean_dec(v_a_880_);
v_a_880_ = v___x_904_;
v_b_881_ = v___y_901_;
goto _start;
}
else
{
lean_dec(v_a_880_);
lean_dec(v___x_878_);
lean_dec(v_n_877_);
lean_dec_ref(v___x_876_);
lean_dec_ref(v_a_875_);
lean_dec_ref(v_self_874_);
lean_dec_ref(v_params_873_);
lean_dec(v___x_872_);
lean_dec(v___x_870_);
lean_dec_ref(v___x_869_);
struct lean_results_1 _res = {v___y_901_, v___y_902_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_mkProjections_spec__10___redArg___boxed(lean_object** _args){
lean_object* v_upperBound_907_ = _args[0];
lean_object* v_projDecls_908_ = _args[1];
lean_object* v___x_909_ = _args[2];
lean_object* v___x_910_ = _args[3];
lean_object* v_instImplicit_911_ = _args[4];
lean_object* v___x_912_ = _args[5];
lean_object* v_params_913_ = _args[6];
lean_object* v_self_914_ = _args[7];
lean_object* v_a_915_ = _args[8];
lean_object* v___x_916_ = _args[9];
lean_object* v_n_917_ = _args[10];
lean_object* v___x_918_ = _args[11];
lean_object* v_a_919_ = _args[12];
lean_object* v_a_920_ = _args[13];
lean_object* v_b_921_ = _args[14];
lean_object* v___y_922_ = _args[15];
lean_object* v___y_923_ = _args[16];
lean_object* v___y_924_ = _args[17];
lean_object* v___y_925_ = _args[18];
lean_object* v___y_926_ = _args[19];
_start:
{
uint8_t v_instImplicit_boxed_927_; uint8_t v_a_16923__boxed_928_; lean_object* v_res_929_; 
v_instImplicit_boxed_927_ = lean_unbox(v_instImplicit_911_);
v_a_16923__boxed_928_ = lean_unbox(v_a_919_);
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_mkProjections_spec__10___redArg(v_upperBound_907_, v_projDecls_908_, v___x_909_, v___x_910_, v_instImplicit_boxed_927_, v___x_912_, v_params_913_, v_self_914_, v_a_915_, v___x_916_, v_n_917_, v___x_918_, v_a_16923__boxed_928_, v_a_920_, v_b_921_, v___y_922_, v___y_923_, v___y_924_, v___y_925_);
v_res_929_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_929_, 0, _res.v0);
}
lean_dec(v___y_925_);
lean_dec_ref(v___y_924_);
lean_dec(v___y_923_);
lean_dec_ref(v___y_922_);
lean_dec_ref(v_projDecls_908_);
lean_dec(v_upperBound_907_);
return v_res_929_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_mkProjections_spec__3___redArg(uint8_t v_instImplicit_930_, lean_object* v_as_931_, size_t v_sz_932_, size_t v_i_933_, lean_object* v_b_934_, lean_object* v___y_935_, lean_object* v___y_936_, lean_object* v___y_937_){
_start:
{
lean_object* v_a_940_; uint8_t v___x_945_; 
v___x_945_ = lean_usize_dec_lt(v_i_933_, v_sz_932_);
if (v___x_945_ == 0)
{
uint8_t v_tag_946_; 
v_tag_946_ = 0;
struct lean_results_1 _res = {v_b_934_, v_tag_946_};
return _res;
}
else
{
lean_object* v_a_947_; lean_object* v___x_948_; lean_object* v___y_949_; uint8_t v___y_950_; 
v_a_947_ = lean_array_uget_borrowed(v_as_931_, v_i_933_);
v___x_948_ = l_Lean_Expr_fvarId_x21(v_a_947_);
lean_inc(v___x_948_);
{
struct lean_results_1 _res = l_Lean_FVarId_getDecl___redArg(v___x_948_, v___y_935_, v___y_936_, v___y_937_);
v___y_949_ = _res.v0;
v___y_950_ = _res.v1;
}
if (v___y_950_ == 0)
{
uint8_t v___x_951_; uint8_t v___x_952_; 
v___x_951_ = l_Lean_LocalDecl_binderInfo(v___y_949_);
v___x_952_ = l_Lean_BinderInfo_isInstImplicit(v___x_951_);
if (v___x_952_ == 0)
{
lean_object* v___x_956_; uint8_t v___x_957_; 
v___x_956_ = l_Lean_LocalDecl_type(v___y_949_);
lean_dec(v___y_949_);
v___x_957_ = l_Lean_Expr_isOutParam(v___x_956_);
lean_dec_ref(v___x_956_);
if (v___x_957_ == 0)
{
uint8_t v___x_958_; lean_object* v___x_959_; 
v___x_958_ = 0;
v___x_959_ = l_Lean_LocalContext_setBinderInfo(v_b_934_, v___x_948_, v___x_958_);
lean_dec(v___x_948_);
v_a_940_ = v___x_959_;
goto v___jp_939_;
}
else
{
goto v___jp_953_;
}
}
else
{
lean_dec(v___y_949_);
goto v___jp_953_;
}
v___jp_953_:
{
if (v___x_952_ == 0)
{
lean_dec(v___x_948_);
v_a_940_ = v_b_934_;
goto v___jp_939_;
}
else
{
if (v_instImplicit_930_ == 0)
{
lean_dec(v___x_948_);
v_a_940_ = v_b_934_;
goto v___jp_939_;
}
else
{
uint8_t v___x_954_; lean_object* v___x_955_; 
v___x_954_ = 1;
v___x_955_ = l_Lean_LocalContext_setBinderInfo(v_b_934_, v___x_948_, v___x_954_);
lean_dec(v___x_948_);
v_a_940_ = v___x_955_;
goto v___jp_939_;
}
}
}
}
else
{
uint8_t v_tag_960_; 
lean_dec(v___x_948_);
lean_dec_ref(v_b_934_);
v_tag_960_ = 1;
struct lean_results_1 _res = {v___y_949_, v_tag_960_};
return _res;
}
}
v___jp_939_:
{
size_t v___x_941_; size_t v___x_942_; 
v___x_941_ = ((size_t)1ULL);
v___x_942_ = lean_usize_add(v_i_933_, v___x_941_);
v_i_933_ = v___x_942_;
v_b_934_ = v_a_940_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_mkProjections_spec__3___redArg___boxed(lean_object* v_instImplicit_961_, lean_object* v_as_962_, lean_object* v_sz_963_, lean_object* v_i_964_, lean_object* v_b_965_, lean_object* v___y_966_, lean_object* v___y_967_, lean_object* v___y_968_, lean_object* v___y_969_){
_start:
{
uint8_t v_instImplicit_boxed_970_; size_t v_sz_boxed_971_; size_t v_i_boxed_972_; lean_object* v_res_973_; 
v_instImplicit_boxed_970_ = lean_unbox(v_instImplicit_961_);
v_sz_boxed_971_ = lean_unbox_usize(v_sz_963_);
lean_dec(v_sz_963_);
v_i_boxed_972_ = lean_unbox_usize(v_i_964_);
lean_dec(v_i_964_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_mkProjections_spec__3___redArg(v_instImplicit_boxed_970_, v_as_962_, v_sz_boxed_971_, v_i_boxed_972_, v_b_965_, v___y_966_, v___y_967_, v___y_968_);
v_res_973_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_973_, 0, _res.v0);
}
lean_dec(v___y_968_);
lean_dec_ref(v___y_967_);
lean_dec_ref(v___y_966_);
lean_dec_ref(v_as_962_);
return v_res_973_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_mkProjections___lam__0(lean_object* v_params_974_, uint8_t v_instImplicit_975_, lean_object* v_projDecls_976_, lean_object* v_toConstantVal_977_, lean_object* v_numParams_978_, lean_object* v___x_979_, lean_object* v_n_980_, lean_object* v_levelParams_981_, uint8_t v_a_982_, lean_object* v_ctorType_983_, lean_object* v_self_984_, lean_object* v___y_985_, lean_object* v___y_986_, lean_object* v___y_987_, lean_object* v___y_988_){
_start:
{
lean_object* v_lctx_990_; lean_object* v___x_991_; size_t v_sz_992_; size_t v___x_993_; lean_object* v___y_994_; uint8_t v___y_995_; 
v_lctx_990_ = lean_ctor_get(v___y_985_, 2);
lean_inc_ref(v_self_984_);
lean_inc_ref(v_params_974_);
v___x_991_ = lean_array_push(v_params_974_, v_self_984_);
v_sz_992_ = lean_array_size(v_params_974_);
v___x_993_ = ((size_t)0ULL);
lean_inc_ref(v_lctx_990_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_mkProjections_spec__3___redArg(v_instImplicit_975_, v_params_974_, v_sz_992_, v___x_993_, v_lctx_990_, v___y_985_, v___y_987_, v___y_988_);
v___y_994_ = _res.v0;
v___y_995_ = _res.v1;
}
if (v___y_995_ == 0)
{
lean_object* v___x_996_; lean_object* v___x_997_; lean_object* v___y_998_; uint8_t v___y_999_; 
v___x_996_ = lean_array_get_size(v_projDecls_976_);
v___x_997_ = lean_unsigned_to_nat(0u);
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_mkProjections_spec__10___redArg(v___x_996_, v_projDecls_976_, v_toConstantVal_977_, v_numParams_978_, v_instImplicit_975_, v___x_979_, v_params_974_, v_self_984_, v___y_994_, v___x_991_, v_n_980_, v_levelParams_981_, v_a_982_, v___x_997_, v_ctorType_983_, v___y_985_, v___y_986_, v___y_987_, v___y_988_);
v___y_998_ = _res.v0;
v___y_999_ = _res.v1;
}
if (v___y_999_ == 0)
{
lean_object* v___x_1000_; uint8_t v_tag_1001_; 
lean_dec(v___y_998_);
v___x_1000_ = lean_box(0);
v_tag_1001_ = 0;
struct lean_results_1 _res = {v___x_1000_, v_tag_1001_};
return _res;
}
else
{
uint8_t v_tag_1002_; 
v_tag_1002_ = 1;
struct lean_results_1 _res = {v___y_998_, v_tag_1002_};
return _res;
}
}
else
{
uint8_t v_tag_1003_; 
lean_dec_ref(v___x_991_);
lean_dec_ref(v_self_984_);
lean_dec_ref(v_ctorType_983_);
lean_dec(v_levelParams_981_);
lean_dec(v_n_980_);
lean_dec(v___x_979_);
lean_dec(v_numParams_978_);
lean_dec_ref(v_toConstantVal_977_);
lean_dec_ref(v_params_974_);
v_tag_1003_ = 1;
struct lean_results_1 _res = {v___y_994_, v_tag_1003_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_mkProjections___lam__0___boxed(lean_object* v_params_1004_, lean_object* v_instImplicit_1005_, lean_object* v_projDecls_1006_, lean_object* v_toConstantVal_1007_, lean_object* v_numParams_1008_, lean_object* v___x_1009_, lean_object* v_n_1010_, lean_object* v_levelParams_1011_, lean_object* v_a_1012_, lean_object* v_ctorType_1013_, lean_object* v_self_1014_, lean_object* v___y_1015_, lean_object* v___y_1016_, lean_object* v___y_1017_, lean_object* v___y_1018_, lean_object* v___y_1019_){
_start:
{
uint8_t v_instImplicit_boxed_1020_; uint8_t v_a_17063__boxed_1021_; lean_object* v_res_1022_; 
v_instImplicit_boxed_1020_ = lean_unbox(v_instImplicit_1005_);
v_a_17063__boxed_1021_ = lean_unbox(v_a_1012_);
{
struct lean_results_1 _res = l_Lean_Meta_mkProjections___lam__0(v_params_1004_, v_instImplicit_boxed_1020_, v_projDecls_1006_, v_toConstantVal_1007_, v_numParams_1008_, v___x_1009_, v_n_1010_, v_levelParams_1011_, v_a_17063__boxed_1021_, v_ctorType_1013_, v_self_1014_, v___y_1015_, v___y_1016_, v___y_1017_, v___y_1018_);
v_res_1022_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1022_, 0, _res.v0);
}
lean_dec(v___y_1018_);
lean_dec_ref(v___y_1017_);
lean_dec(v___y_1016_);
lean_dec_ref(v___y_1015_);
lean_dec_ref(v_projDecls_1006_);
return v_res_1022_;
}
}
static lean_object* _init_l_Lean_Meta_mkProjections___lam__1___closed__3(void){
_start:
{
lean_object* v___x_1027_; lean_object* v___x_1028_; 
v___x_1027_ = ((lean_object*)(l_Lean_Meta_mkProjections___lam__1___closed__2));
v___x_1028_ = l_Lean_stringToMessageData(v___x_1027_);
return v___x_1028_;
}
}
static lean_object* _init_l_Lean_Meta_mkProjections___lam__1___closed__5(void){
_start:
{
lean_object* v___x_1030_; lean_object* v___x_1031_; 
v___x_1030_ = ((lean_object*)(l_Lean_Meta_mkProjections___lam__1___closed__4));
v___x_1031_ = l_Lean_stringToMessageData(v___x_1030_);
return v___x_1031_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_mkProjections___lam__1(uint8_t v_instImplicit_1032_, lean_object* v_projDecls_1033_, lean_object* v_toConstantVal_1034_, lean_object* v_numParams_1035_, lean_object* v___x_1036_, lean_object* v_n_1037_, lean_object* v_levelParams_1038_, uint8_t v_a_1039_, lean_object* v_params_1040_, lean_object* v_ctorType_1041_, lean_object* v___y_1042_, lean_object* v___y_1043_, lean_object* v___y_1044_, lean_object* v___y_1045_){
_start:
{
lean_object* v___y_1048_; lean_object* v___y_1049_; lean_object* v___y_1050_; lean_object* v___y_1051_; lean_object* v___y_1052_; lean_object* v___y_1053_; uint8_t v___y_1054_; lean_object* v___x_1059_; lean_object* v___x_1060_; lean_object* v___f_1061_; lean_object* v___x_1067_; uint8_t v___x_1068_; 
v___x_1059_ = lean_box(v_instImplicit_1032_);
v___x_1060_ = lean_box(v_a_1039_);
lean_inc(v_n_1037_);
lean_inc(v___x_1036_);
lean_inc(v_numParams_1035_);
lean_inc_ref(v_params_1040_);
v___f_1061_ = lean_alloc_closure((void*)(l_Lean_Meta_mkProjections___lam__0___boxed), 16, 10);
lean_closure_set(v___f_1061_, 0, v_params_1040_);
lean_closure_set(v___f_1061_, 1, v___x_1059_);
lean_closure_set(v___f_1061_, 2, v_projDecls_1033_);
lean_closure_set(v___f_1061_, 3, v_toConstantVal_1034_);
lean_closure_set(v___f_1061_, 4, v_numParams_1035_);
lean_closure_set(v___f_1061_, 5, v___x_1036_);
lean_closure_set(v___f_1061_, 6, v_n_1037_);
lean_closure_set(v___f_1061_, 7, v_levelParams_1038_);
lean_closure_set(v___f_1061_, 8, v___x_1060_);
lean_closure_set(v___f_1061_, 9, v_ctorType_1041_);
v___x_1067_ = lean_array_get_size(v_params_1040_);
v___x_1068_ = lean_nat_dec_eq(v___x_1067_, v_numParams_1035_);
lean_dec(v_numParams_1035_);
if (v___x_1068_ == 0)
{
lean_object* v___x_1069_; lean_object* v___x_1070_; lean_object* v___x_1071_; lean_object* v___x_1072_; lean_object* v___x_1073_; 
lean_dec_ref(v___f_1061_);
lean_dec_ref(v_params_1040_);
lean_dec(v___x_1036_);
v___x_1069_ = lean_obj_once(&l_Lean_Meta_mkProjections___lam__1___closed__3, &l_Lean_Meta_mkProjections___lam__1___closed__3_once, _init_l_Lean_Meta_mkProjections___lam__1___closed__3);
v___x_1070_ = l_Lean_MessageData_ofConstName(v_n_1037_, v___x_1068_);
v___x_1071_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1071_, 0, v___x_1069_);
lean_ctor_set(v___x_1071_, 1, v___x_1070_);
v___x_1072_ = lean_obj_once(&l_Lean_Meta_mkProjections___lam__1___closed__5, &l_Lean_Meta_mkProjections___lam__1___closed__5_once, _init_l_Lean_Meta_mkProjections___lam__1___closed__5);
v___x_1073_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1073_, 0, v___x_1071_);
lean_ctor_set(v___x_1073_, 1, v___x_1072_);
return l_Lean_throwError___at___00Lean_Meta_getStructureName_spec__0___redArg(v___x_1073_, v___y_1042_, v___y_1043_, v___y_1044_, v___y_1045_);
}
else
{
goto v___jp_1062_;
}
v___jp_1047_:
{
lean_object* v___x_1055_; uint8_t v___x_1056_; 
v___x_1055_ = ((lean_object*)(l_Lean_Meta_mkProjections___lam__1___closed__1));
v___x_1056_ = 0;
return l_Lean_Meta_withLocalDecl___at___00Lean_Meta_mkProjections_spec__11___redArg(v___x_1055_, v___y_1054_, v___y_1051_, v___y_1053_, v___x_1056_, v___y_1049_, v___y_1052_, v___y_1048_, v___y_1050_);
}
v___jp_1062_:
{
lean_object* v___x_1063_; lean_object* v___x_1064_; 
v___x_1063_ = l_Lean_Expr_const___override(v_n_1037_, v___x_1036_);
v___x_1064_ = l_Lean_mkAppN(v___x_1063_, v_params_1040_);
lean_dec_ref(v_params_1040_);
if (v_instImplicit_1032_ == 0)
{
uint8_t v___x_1065_; 
v___x_1065_ = 0;
v___y_1048_ = v___y_1044_;
v___y_1049_ = v___y_1042_;
v___y_1050_ = v___y_1045_;
v___y_1051_ = v___x_1064_;
v___y_1052_ = v___y_1043_;
v___y_1053_ = v___f_1061_;
v___y_1054_ = v___x_1065_;
goto v___jp_1047_;
}
else
{
uint8_t v___x_1066_; 
v___x_1066_ = 3;
v___y_1048_ = v___y_1044_;
v___y_1049_ = v___y_1042_;
v___y_1050_ = v___y_1045_;
v___y_1051_ = v___x_1064_;
v___y_1052_ = v___y_1043_;
v___y_1053_ = v___f_1061_;
v___y_1054_ = v___x_1066_;
goto v___jp_1047_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_mkProjections___lam__1___boxed(lean_object* v_instImplicit_1076_, lean_object* v_projDecls_1077_, lean_object* v_toConstantVal_1078_, lean_object* v_numParams_1079_, lean_object* v___x_1080_, lean_object* v_n_1081_, lean_object* v_levelParams_1082_, lean_object* v_a_1083_, lean_object* v_params_1084_, lean_object* v_ctorType_1085_, lean_object* v___y_1086_, lean_object* v___y_1087_, lean_object* v___y_1088_, lean_object* v___y_1089_, lean_object* v___y_1090_){
_start:
{
uint8_t v_instImplicit_boxed_1091_; uint8_t v_a_17130__boxed_1092_; lean_object* v_res_1093_; 
v_instImplicit_boxed_1091_ = lean_unbox(v_instImplicit_1076_);
v_a_17130__boxed_1092_ = lean_unbox(v_a_1083_);
{
struct lean_results_1 _res = l_Lean_Meta_mkProjections___lam__1(v_instImplicit_boxed_1091_, v_projDecls_1077_, v_toConstantVal_1078_, v_numParams_1079_, v___x_1080_, v_n_1081_, v_levelParams_1082_, v_a_17130__boxed_1092_, v_params_1084_, v_ctorType_1085_, v___y_1086_, v___y_1087_, v___y_1088_, v___y_1089_);
v_res_1093_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1093_, 0, _res.v0);
}
lean_dec(v___y_1089_);
lean_dec_ref(v___y_1088_);
lean_dec(v___y_1087_);
lean_dec_ref(v___y_1086_);
return v_res_1093_;
}
}
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00Lean_Meta_mkProjections_spec__2(lean_object* v_a_1094_, lean_object* v_a_1095_){
_start:
{
if (!lean_is_scalar(v_a_1094_))
{
lean_object* v_head_1097_; lean_object* v_tail_1098_; lean_object* v___x_1100_; uint8_t v_isShared_1101_; uint8_t v_isSharedCheck_1107_; 
v_head_1097_ = lean_ctor_get(v_a_1094_, 0);
v_tail_1098_ = lean_ctor_get(v_a_1094_, 1);
v_isSharedCheck_1107_ = !lean_is_exclusive(v_a_1094_);
if (v_isSharedCheck_1107_ == 0)
{
v___x_1100_ = v_a_1094_;
v_isShared_1101_ = v_isSharedCheck_1107_;
goto v_resetjp_1099_;
}
else
{
lean_inc(v_tail_1098_);
lean_inc(v_head_1097_);
lean_dec(v_a_1094_);
v___x_1100_ = lean_box(0);
v_isShared_1101_ = v_isSharedCheck_1107_;
goto v_resetjp_1099_;
}
v_resetjp_1099_:
{
lean_object* v___x_1102_; lean_object* v___x_1104_; 
v___x_1102_ = l_Lean_mkLevelParam(v_head_1097_);
if (v_isShared_1101_ == 0)
{
lean_ctor_set(v___x_1100_, 1, v_a_1095_);
lean_ctor_set(v___x_1100_, 0, v___x_1102_);
v___x_1104_ = v___x_1100_;
goto v_reusejp_1103_;
}
else
{
lean_object* v_reuseFailAlloc_1106_; 
v_reuseFailAlloc_1106_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1106_, 0, v___x_1102_);
lean_ctor_set(v_reuseFailAlloc_1106_, 1, v_a_1095_);
v___x_1104_ = v_reuseFailAlloc_1106_;
goto v_reusejp_1103_;
}
v_reusejp_1103_:
{
v_a_1094_ = v_tail_1098_;
v_a_1095_ = v___x_1104_;
goto _start;
}
}
}
else
{
lean_object* v___x_1096_; 
v___x_1096_ = l_List_reverse___redArg(v_a_1095_);
return v___x_1096_;
}
}
}
static lean_object* _init_l_panic___at___00Lean_getConstInfoCtor___at___00Lean_Meta_mkProjections_spec__1_spec__1___closed__0(void){
_start:
{
lean_object* v___x_1108_; 
v___x_1108_ = l_instMonadEIO___redArg();
return v___x_1108_;
}
}
LEAN_EXPORT struct lean_results_1 l_panic___at___00Lean_getConstInfoCtor___at___00Lean_Meta_mkProjections_spec__1_spec__1(lean_object* v_msg_1113_, lean_object* v___y_1114_, lean_object* v___y_1115_, lean_object* v___y_1116_, lean_object* v___y_1117_){
_start:
{
lean_object* v___x_1119_; lean_object* v___x_1120_; lean_object* v_toApplicative_1121_; lean_object* v___x_1123_; uint8_t v_isShared_1124_; uint8_t v_isSharedCheck_1182_; 
v___x_1119_ = lean_obj_once(&l_panic___at___00Lean_getConstInfoCtor___at___00Lean_Meta_mkProjections_spec__1_spec__1___closed__0, &l_panic___at___00Lean_getConstInfoCtor___at___00Lean_Meta_mkProjections_spec__1_spec__1___closed__0_once, _init_l_panic___at___00Lean_getConstInfoCtor___at___00Lean_Meta_mkProjections_spec__1_spec__1___closed__0);
v___x_1120_ = l_StateRefT_x27_instMonad___redArg(v___x_1119_);
v_toApplicative_1121_ = lean_ctor_get(v___x_1120_, 0);
v_isSharedCheck_1182_ = !lean_is_exclusive(v___x_1120_);
if (v_isSharedCheck_1182_ == 0)
{
lean_object* v_unused_1183_; 
v_unused_1183_ = lean_ctor_get(v___x_1120_, 1);
lean_dec(v_unused_1183_);
v___x_1123_ = v___x_1120_;
v_isShared_1124_ = v_isSharedCheck_1182_;
goto v_resetjp_1122_;
}
else
{
lean_inc(v_toApplicative_1121_);
lean_dec(v___x_1120_);
v___x_1123_ = lean_box(0);
v_isShared_1124_ = v_isSharedCheck_1182_;
goto v_resetjp_1122_;
}
v_resetjp_1122_:
{
lean_object* v_toFunctor_1125_; lean_object* v_toSeq_1126_; lean_object* v_toSeqLeft_1127_; lean_object* v_toSeqRight_1128_; lean_object* v___x_1130_; uint8_t v_isShared_1131_; uint8_t v_isSharedCheck_1180_; 
v_toFunctor_1125_ = lean_ctor_get(v_toApplicative_1121_, 0);
v_toSeq_1126_ = lean_ctor_get(v_toApplicative_1121_, 2);
v_toSeqLeft_1127_ = lean_ctor_get(v_toApplicative_1121_, 3);
v_toSeqRight_1128_ = lean_ctor_get(v_toApplicative_1121_, 4);
v_isSharedCheck_1180_ = !lean_is_exclusive(v_toApplicative_1121_);
if (v_isSharedCheck_1180_ == 0)
{
lean_object* v_unused_1181_; 
v_unused_1181_ = lean_ctor_get(v_toApplicative_1121_, 1);
lean_dec(v_unused_1181_);
v___x_1130_ = v_toApplicative_1121_;
v_isShared_1131_ = v_isSharedCheck_1180_;
goto v_resetjp_1129_;
}
else
{
lean_inc(v_toSeqRight_1128_);
lean_inc(v_toSeqLeft_1127_);
lean_inc(v_toSeq_1126_);
lean_inc(v_toFunctor_1125_);
lean_dec(v_toApplicative_1121_);
v___x_1130_ = lean_box(0);
v_isShared_1131_ = v_isSharedCheck_1180_;
goto v_resetjp_1129_;
}
v_resetjp_1129_:
{
lean_object* v___f_1132_; lean_object* v___f_1133_; lean_object* v___f_1134_; lean_object* v___f_1135_; lean_object* v___x_1136_; lean_object* v___f_1137_; lean_object* v___f_1138_; lean_object* v___f_1139_; lean_object* v___x_1141_; 
v___f_1132_ = ((lean_object*)(l_panic___at___00Lean_getConstInfoCtor___at___00Lean_Meta_mkProjections_spec__1_spec__1___closed__1));
v___f_1133_ = ((lean_object*)(l_panic___at___00Lean_getConstInfoCtor___at___00Lean_Meta_mkProjections_spec__1_spec__1___closed__2));
lean_inc_ref(v_toFunctor_1125_);
v___f_1134_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__0), 6, 1);
lean_closure_set(v___f_1134_, 0, v_toFunctor_1125_);
v___f_1135_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_1135_, 0, v_toFunctor_1125_);
v___x_1136_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1136_, 0, v___f_1134_);
lean_ctor_set(v___x_1136_, 1, v___f_1135_);
v___f_1137_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_1137_, 0, v_toSeqRight_1128_);
v___f_1138_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__3), 6, 1);
lean_closure_set(v___f_1138_, 0, v_toSeqLeft_1127_);
v___f_1139_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__4), 6, 1);
lean_closure_set(v___f_1139_, 0, v_toSeq_1126_);
if (v_isShared_1131_ == 0)
{
lean_ctor_set(v___x_1130_, 4, v___f_1137_);
lean_ctor_set(v___x_1130_, 3, v___f_1138_);
lean_ctor_set(v___x_1130_, 2, v___f_1139_);
lean_ctor_set(v___x_1130_, 1, v___f_1132_);
lean_ctor_set(v___x_1130_, 0, v___x_1136_);
v___x_1141_ = v___x_1130_;
goto v_reusejp_1140_;
}
else
{
lean_object* v_reuseFailAlloc_1179_; 
v_reuseFailAlloc_1179_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1179_, 0, v___x_1136_);
lean_ctor_set(v_reuseFailAlloc_1179_, 1, v___f_1132_);
lean_ctor_set(v_reuseFailAlloc_1179_, 2, v___f_1139_);
lean_ctor_set(v_reuseFailAlloc_1179_, 3, v___f_1138_);
lean_ctor_set(v_reuseFailAlloc_1179_, 4, v___f_1137_);
v___x_1141_ = v_reuseFailAlloc_1179_;
goto v_reusejp_1140_;
}
v_reusejp_1140_:
{
lean_object* v___x_1143_; 
if (v_isShared_1124_ == 0)
{
lean_ctor_set(v___x_1123_, 1, v___f_1133_);
lean_ctor_set(v___x_1123_, 0, v___x_1141_);
v___x_1143_ = v___x_1123_;
goto v_reusejp_1142_;
}
else
{
lean_object* v_reuseFailAlloc_1178_; 
v_reuseFailAlloc_1178_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1178_, 0, v___x_1141_);
lean_ctor_set(v_reuseFailAlloc_1178_, 1, v___f_1133_);
v___x_1143_ = v_reuseFailAlloc_1178_;
goto v_reusejp_1142_;
}
v_reusejp_1142_:
{
lean_object* v___x_1144_; lean_object* v_toApplicative_1145_; lean_object* v___x_1147_; uint8_t v_isShared_1148_; uint8_t v_isSharedCheck_1176_; 
v___x_1144_ = l_StateRefT_x27_instMonad___redArg(v___x_1143_);
v_toApplicative_1145_ = lean_ctor_get(v___x_1144_, 0);
v_isSharedCheck_1176_ = !lean_is_exclusive(v___x_1144_);
if (v_isSharedCheck_1176_ == 0)
{
lean_object* v_unused_1177_; 
v_unused_1177_ = lean_ctor_get(v___x_1144_, 1);
lean_dec(v_unused_1177_);
v___x_1147_ = v___x_1144_;
v_isShared_1148_ = v_isSharedCheck_1176_;
goto v_resetjp_1146_;
}
else
{
lean_inc(v_toApplicative_1145_);
lean_dec(v___x_1144_);
v___x_1147_ = lean_box(0);
v_isShared_1148_ = v_isSharedCheck_1176_;
goto v_resetjp_1146_;
}
v_resetjp_1146_:
{
lean_object* v_toFunctor_1149_; lean_object* v_toSeq_1150_; lean_object* v_toSeqLeft_1151_; lean_object* v_toSeqRight_1152_; lean_object* v___x_1154_; uint8_t v_isShared_1155_; uint8_t v_isSharedCheck_1174_; 
v_toFunctor_1149_ = lean_ctor_get(v_toApplicative_1145_, 0);
v_toSeq_1150_ = lean_ctor_get(v_toApplicative_1145_, 2);
v_toSeqLeft_1151_ = lean_ctor_get(v_toApplicative_1145_, 3);
v_toSeqRight_1152_ = lean_ctor_get(v_toApplicative_1145_, 4);
v_isSharedCheck_1174_ = !lean_is_exclusive(v_toApplicative_1145_);
if (v_isSharedCheck_1174_ == 0)
{
lean_object* v_unused_1175_; 
v_unused_1175_ = lean_ctor_get(v_toApplicative_1145_, 1);
lean_dec(v_unused_1175_);
v___x_1154_ = v_toApplicative_1145_;
v_isShared_1155_ = v_isSharedCheck_1174_;
goto v_resetjp_1153_;
}
else
{
lean_inc(v_toSeqRight_1152_);
lean_inc(v_toSeqLeft_1151_);
lean_inc(v_toSeq_1150_);
lean_inc(v_toFunctor_1149_);
lean_dec(v_toApplicative_1145_);
v___x_1154_ = lean_box(0);
v_isShared_1155_ = v_isSharedCheck_1174_;
goto v_resetjp_1153_;
}
v_resetjp_1153_:
{
lean_object* v___f_1156_; lean_object* v___f_1157_; lean_object* v___f_1158_; lean_object* v___f_1159_; lean_object* v___x_1160_; lean_object* v___f_1161_; lean_object* v___f_1162_; lean_object* v___f_1163_; lean_object* v___x_1165_; 
v___f_1156_ = ((lean_object*)(l_panic___at___00Lean_getConstInfoCtor___at___00Lean_Meta_mkProjections_spec__1_spec__1___closed__3));
v___f_1157_ = ((lean_object*)(l_panic___at___00Lean_getConstInfoCtor___at___00Lean_Meta_mkProjections_spec__1_spec__1___closed__4));
lean_inc_ref(v_toFunctor_1149_);
v___f_1158_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__0), 6, 1);
lean_closure_set(v___f_1158_, 0, v_toFunctor_1149_);
v___f_1159_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_1159_, 0, v_toFunctor_1149_);
v___x_1160_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1160_, 0, v___f_1158_);
lean_ctor_set(v___x_1160_, 1, v___f_1159_);
v___f_1161_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_1161_, 0, v_toSeqRight_1152_);
v___f_1162_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__3), 6, 1);
lean_closure_set(v___f_1162_, 0, v_toSeqLeft_1151_);
v___f_1163_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__4), 6, 1);
lean_closure_set(v___f_1163_, 0, v_toSeq_1150_);
if (v_isShared_1155_ == 0)
{
lean_ctor_set(v___x_1154_, 4, v___f_1161_);
lean_ctor_set(v___x_1154_, 3, v___f_1162_);
lean_ctor_set(v___x_1154_, 2, v___f_1163_);
lean_ctor_set(v___x_1154_, 1, v___f_1156_);
lean_ctor_set(v___x_1154_, 0, v___x_1160_);
v___x_1165_ = v___x_1154_;
goto v_reusejp_1164_;
}
else
{
lean_object* v_reuseFailAlloc_1173_; 
v_reuseFailAlloc_1173_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1173_, 0, v___x_1160_);
lean_ctor_set(v_reuseFailAlloc_1173_, 1, v___f_1156_);
lean_ctor_set(v_reuseFailAlloc_1173_, 2, v___f_1163_);
lean_ctor_set(v_reuseFailAlloc_1173_, 3, v___f_1162_);
lean_ctor_set(v_reuseFailAlloc_1173_, 4, v___f_1161_);
v___x_1165_ = v_reuseFailAlloc_1173_;
goto v_reusejp_1164_;
}
v_reusejp_1164_:
{
lean_object* v___x_1167_; 
if (v_isShared_1148_ == 0)
{
lean_ctor_set(v___x_1147_, 1, v___f_1157_);
lean_ctor_set(v___x_1147_, 0, v___x_1165_);
v___x_1167_ = v___x_1147_;
goto v_reusejp_1166_;
}
else
{
lean_object* v_reuseFailAlloc_1172_; 
v_reuseFailAlloc_1172_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1172_, 0, v___x_1165_);
lean_ctor_set(v_reuseFailAlloc_1172_, 1, v___f_1157_);
v___x_1167_ = v_reuseFailAlloc_1172_;
goto v_reusejp_1166_;
}
v_reusejp_1166_:
{
lean_object* v___x_1168_; lean_object* v___x_1169_; lean_object* v___x_11830__overap_1170_; lean_object* v___x_1171_; 
v___x_1168_ = lean_box(0);
v___x_1169_ = l_instInhabitedOfMonad___redArg(v___x_1167_, v___x_1168_);
v___x_11830__overap_1170_ = lean_panic_fn_borrowed(v___x_1169_, v_msg_1113_);
lean_dec(v___x_1169_);
lean_inc(v___y_1117_);
lean_inc_ref(v___y_1116_);
lean_inc(v___y_1115_);
lean_inc_ref(v___y_1114_);
v___x_1171_ = lean_apply_5(v___x_11830__overap_1170_, v___y_1114_, v___y_1115_, v___y_1116_, v___y_1117_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_1171_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_1171_);
lean_dec_ref(v___x_1171_);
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
LEAN_EXPORT lean_object* l_panic___at___00Lean_getConstInfoCtor___at___00Lean_Meta_mkProjections_spec__1_spec__1___boxed(lean_object* v_msg_1184_, lean_object* v___y_1185_, lean_object* v___y_1186_, lean_object* v___y_1187_, lean_object* v___y_1188_, lean_object* v___y_1189_){
_start:
{
lean_object* v_res_1190_; 
{
struct lean_results_1 _res = l_panic___at___00Lean_getConstInfoCtor___at___00Lean_Meta_mkProjections_spec__1_spec__1(v_msg_1184_, v___y_1185_, v___y_1186_, v___y_1187_, v___y_1188_);
v_res_1190_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1190_, 0, _res.v0);
}
lean_dec(v___y_1188_);
lean_dec_ref(v___y_1187_);
lean_dec(v___y_1186_);
lean_dec_ref(v___y_1185_);
return v_res_1190_;
}
}
static lean_object* _init_l_Lean_getConstInfoCtor___at___00Lean_Meta_mkProjections_spec__1___closed__1(void){
_start:
{
lean_object* v___x_1192_; lean_object* v___x_1193_; 
v___x_1192_ = ((lean_object*)(l_Lean_getConstInfoCtor___at___00Lean_Meta_mkProjections_spec__1___closed__0));
v___x_1193_ = l_Lean_stringToMessageData(v___x_1192_);
return v___x_1193_;
}
}
static lean_object* _init_l_Lean_getConstInfoCtor___at___00Lean_Meta_mkProjections_spec__1___closed__5(void){
_start:
{
lean_object* v___x_1197_; lean_object* v___x_1198_; lean_object* v___x_1199_; lean_object* v___x_1200_; lean_object* v___x_1201_; lean_object* v___x_1202_; 
v___x_1197_ = ((lean_object*)(l_Lean_getConstInfoCtor___at___00Lean_Meta_mkProjections_spec__1___closed__4));
v___x_1198_ = lean_unsigned_to_nat(11u);
v___x_1199_ = lean_unsigned_to_nat(122u);
v___x_1200_ = ((lean_object*)(l_Lean_getConstInfoCtor___at___00Lean_Meta_mkProjections_spec__1___closed__3));
v___x_1201_ = ((lean_object*)(l_Lean_getConstInfoCtor___at___00Lean_Meta_mkProjections_spec__1___closed__2));
v___x_1202_ = l_mkPanicMessageWithDecl(v___x_1201_, v___x_1200_, v___x_1199_, v___x_1198_, v___x_1197_);
return v___x_1202_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_getConstInfoCtor___at___00Lean_Meta_mkProjections_spec__1(lean_object* v_constName_1203_, lean_object* v___y_1204_, lean_object* v___y_1205_, lean_object* v___y_1206_, lean_object* v___y_1207_){
_start:
{
lean_object* v___x_1218_; lean_object* v_env_1219_; uint8_t v___x_1220_; lean_object* v___x_1221_; 
v___x_1218_ = lean_st_ref_get(v___y_1207_);
v_env_1219_ = lean_ctor_get(v___x_1218_, 0);
lean_inc_ref(v_env_1219_);
lean_dec(v___x_1218_);
v___x_1220_ = 0;
v___x_1221_ = l_Lean_Environment_findAsync_x3f(v_env_1219_, v_constName_1203_, v___x_1220_);
lean_dec_ref(v_env_1219_);
if (lean_obj_tag(v___x_1221_) == 1)
{
lean_object* v_val_1222_; uint8_t v_kind_1223_; 
v_val_1222_ = lean_ctor_get(v___x_1221_, 0);
lean_inc(v_val_1222_);
lean_dec_ref_known(v___x_1221_, 1);
v_kind_1223_ = lean_ctor_get_uint8(v_val_1222_, sizeof(void*)*3);
if (v_kind_1223_ == 6)
{
lean_object* v___x_1224_; 
v___x_1224_ = l_Lean_AsyncConstantInfo_toConstantInfo(v_val_1222_);
if (lean_ptr_tag(v___x_1224_) == 6)
{
lean_object* v_val_1225_; uint8_t v_tag_1226_; 
lean_dec(v_constName_1203_);
v_val_1225_ = lean_ctor_get(v___x_1224_, 0);
lean_inc_ref(v_val_1225_);
lean_dec_ref_known(v___x_1224_, 1);
v_tag_1226_ = 0;
struct lean_results_1 _res = {v_val_1225_, v_tag_1226_};
return _res;
}
else
{
lean_object* v___x_1227_; lean_object* v___y_1228_; uint8_t v___y_1229_; 
lean_dec_ref(v___x_1224_);
v___x_1227_ = lean_obj_once(&l_Lean_getConstInfoCtor___at___00Lean_Meta_mkProjections_spec__1___closed__5, &l_Lean_getConstInfoCtor___at___00Lean_Meta_mkProjections_spec__1___closed__5_once, _init_l_Lean_getConstInfoCtor___at___00Lean_Meta_mkProjections_spec__1___closed__5);
{
struct lean_results_1 _res = l_panic___at___00Lean_getConstInfoCtor___at___00Lean_Meta_mkProjections_spec__1_spec__1(v___x_1227_, v___y_1204_, v___y_1205_, v___y_1206_, v___y_1207_);
v___y_1228_ = _res.v0;
v___y_1229_ = _res.v1;
}
if (v___y_1229_ == 0)
{
if (!lean_is_scalar(v___y_1228_))
{
lean_object* v_val_1230_; uint8_t v_tag_1231_; 
lean_dec(v_constName_1203_);
v_val_1230_ = lean_ctor_get(v___y_1228_, 0);
lean_inc(v_val_1230_);
lean_dec_ref_known(v___y_1228_, 1);
v_tag_1231_ = 0;
struct lean_results_1 _res = {v_val_1230_, v_tag_1231_};
return _res;
}
else
{
goto v___jp_1209_;
}
}
else
{
uint8_t v_tag_1232_; 
lean_dec(v_constName_1203_);
v_tag_1232_ = 1;
struct lean_results_1 _res = {v___y_1228_, v_tag_1232_};
return _res;
}
}
}
else
{
lean_dec(v_val_1222_);
goto v___jp_1209_;
}
}
else
{
lean_dec(v___x_1221_);
goto v___jp_1209_;
}
v___jp_1209_:
{
lean_object* v___x_1210_; uint8_t v___x_1211_; lean_object* v___x_1212_; lean_object* v___x_1213_; lean_object* v___x_1214_; lean_object* v___x_1215_; 
v___x_1210_ = lean_obj_once(&l_Lean_Meta_getStructureName___closed__1, &l_Lean_Meta_getStructureName___closed__1_once, _init_l_Lean_Meta_getStructureName___closed__1);
v___x_1211_ = 0;
v___x_1212_ = l_Lean_MessageData_ofConstName(v_constName_1203_, v___x_1211_);
v___x_1213_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1213_, 0, v___x_1210_);
lean_ctor_set(v___x_1213_, 1, v___x_1212_);
v___x_1214_ = lean_obj_once(&l_Lean_getConstInfoCtor___at___00Lean_Meta_mkProjections_spec__1___closed__1, &l_Lean_getConstInfoCtor___at___00Lean_Meta_mkProjections_spec__1___closed__1_once, _init_l_Lean_getConstInfoCtor___at___00Lean_Meta_mkProjections_spec__1___closed__1);
v___x_1215_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1215_, 0, v___x_1213_);
lean_ctor_set(v___x_1215_, 1, v___x_1214_);
return l_Lean_throwError___at___00Lean_Meta_getStructureName_spec__0___redArg(v___x_1215_, v___y_1204_, v___y_1205_, v___y_1206_, v___y_1207_);
}
}
}
LEAN_EXPORT lean_object* l_Lean_getConstInfoCtor___at___00Lean_Meta_mkProjections_spec__1___boxed(lean_object* v_constName_1233_, lean_object* v___y_1234_, lean_object* v___y_1235_, lean_object* v___y_1236_, lean_object* v___y_1237_, lean_object* v___y_1238_){
_start:
{
lean_object* v_res_1239_; 
{
struct lean_results_1 _res = l_Lean_getConstInfoCtor___at___00Lean_Meta_mkProjections_spec__1(v_constName_1233_, v___y_1234_, v___y_1235_, v___y_1236_, v___y_1237_);
v_res_1239_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1239_, 0, _res.v0);
}
lean_dec(v___y_1237_);
lean_dec_ref(v___y_1236_);
lean_dec(v___y_1235_);
lean_dec_ref(v___y_1234_);
return v_res_1239_;
}
}
static lean_object* _init_l_Lean_getConstInfoInduct___at___00Lean_Meta_mkProjections_spec__0___closed__1(void){
_start:
{
lean_object* v___x_1241_; lean_object* v___x_1242_; 
v___x_1241_ = ((lean_object*)(l_Lean_getConstInfoInduct___at___00Lean_Meta_mkProjections_spec__0___closed__0));
v___x_1242_ = l_Lean_stringToMessageData(v___x_1241_);
return v___x_1242_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_getConstInfoInduct___at___00Lean_Meta_mkProjections_spec__0(lean_object* v_constName_1243_, lean_object* v___y_1244_, lean_object* v___y_1245_, lean_object* v___y_1246_, lean_object* v___y_1247_){
_start:
{
lean_object* v___x_1249_; lean_object* v_env_1250_; lean_object* v___x_1251_; 
v___x_1249_ = lean_st_ref_get(v___y_1247_);
v_env_1250_ = lean_ctor_get(v___x_1249_, 0);
lean_inc_ref(v_env_1250_);
lean_dec(v___x_1249_);
v___x_1251_ = l_Lean_isInductiveCore_x3f(v_env_1250_, v_constName_1243_);
lean_dec_ref(v_env_1250_);
if (!lean_is_scalar(v___x_1251_))
{
lean_object* v_val_1260_; uint8_t v_tag_1261_; 
lean_dec(v_constName_1243_);
v_val_1260_ = lean_ctor_get(v___x_1251_, 0);
lean_inc(v_val_1260_);
lean_dec_ref_known(v___x_1251_, 1);
v_tag_1261_ = 0;
struct lean_results_1 _res = {v_val_1260_, v_tag_1261_};
return _res;
}
else
{
lean_object* v___x_1252_; uint8_t v___x_1253_; lean_object* v___x_1254_; lean_object* v___x_1255_; lean_object* v___x_1256_; lean_object* v___x_1257_; 
v___x_1252_ = lean_obj_once(&l_Lean_Meta_getStructureName___closed__1, &l_Lean_Meta_getStructureName___closed__1_once, _init_l_Lean_Meta_getStructureName___closed__1);
v___x_1253_ = 0;
v___x_1254_ = l_Lean_MessageData_ofConstName(v_constName_1243_, v___x_1253_);
v___x_1255_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1255_, 0, v___x_1252_);
lean_ctor_set(v___x_1255_, 1, v___x_1254_);
v___x_1256_ = lean_obj_once(&l_Lean_getConstInfoInduct___at___00Lean_Meta_mkProjections_spec__0___closed__1, &l_Lean_getConstInfoInduct___at___00Lean_Meta_mkProjections_spec__0___closed__1_once, _init_l_Lean_getConstInfoInduct___at___00Lean_Meta_mkProjections_spec__0___closed__1);
v___x_1257_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1257_, 0, v___x_1255_);
lean_ctor_set(v___x_1257_, 1, v___x_1256_);
return l_Lean_throwError___at___00Lean_Meta_getStructureName_spec__0___redArg(v___x_1257_, v___y_1244_, v___y_1245_, v___y_1246_, v___y_1247_);
}
}
}
LEAN_EXPORT lean_object* l_Lean_getConstInfoInduct___at___00Lean_Meta_mkProjections_spec__0___boxed(lean_object* v_constName_1262_, lean_object* v___y_1263_, lean_object* v___y_1264_, lean_object* v___y_1265_, lean_object* v___y_1266_, lean_object* v___y_1267_){
_start:
{
lean_object* v_res_1268_; 
{
struct lean_results_1 _res = l_Lean_getConstInfoInduct___at___00Lean_Meta_mkProjections_spec__0(v_constName_1262_, v___y_1263_, v___y_1264_, v___y_1265_, v___y_1266_);
v_res_1268_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1268_, 0, _res.v0);
}
lean_dec(v___y_1266_);
lean_dec_ref(v___y_1265_);
lean_dec(v___y_1264_);
lean_dec_ref(v___y_1263_);
return v_res_1268_;
}
}
static lean_object* _init_l_Lean_Meta_mkProjections___lam__2___closed__1(void){
_start:
{
lean_object* v___x_1270_; lean_object* v___x_1271_; 
v___x_1270_ = ((lean_object*)(l_Lean_Meta_mkProjections___lam__2___closed__0));
v___x_1271_ = l_Lean_stringToMessageData(v___x_1270_);
return v___x_1271_;
}
}
static lean_object* _init_l_Lean_Meta_mkProjections___lam__2___closed__3(void){
_start:
{
lean_object* v___x_1273_; lean_object* v___x_1274_; 
v___x_1273_ = ((lean_object*)(l_Lean_Meta_mkProjections___lam__2___closed__2));
v___x_1274_ = l_Lean_stringToMessageData(v___x_1273_);
return v___x_1274_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_mkProjections___lam__2(lean_object* v_n_1275_, lean_object* v___x_1276_, uint8_t v_instImplicit_1277_, lean_object* v_projDecls_1278_, lean_object* v___y_1279_, lean_object* v___y_1280_, lean_object* v___y_1281_, lean_object* v___y_1282_){
_start:
{
lean_object* v___y_1284_; uint8_t v___y_1285_; 
lean_inc(v_n_1275_);
{
struct lean_results_1 _res = l_Lean_getConstInfoInduct___at___00Lean_Meta_mkProjections_spec__0(v_n_1275_, v___y_1279_, v___y_1280_, v___y_1281_, v___y_1282_);
v___y_1284_ = _res.v0;
v___y_1285_ = _res.v1;
}
if (v___y_1285_ == 0)
{
lean_object* v___y_1287_; lean_object* v___y_1288_; lean_object* v___y_1289_; lean_object* v___y_1290_; lean_object* v___x_1313_; lean_object* v___x_1314_; uint8_t v___x_1315_; 
v___x_1313_ = l_Lean_InductiveVal_numCtors(v___y_1284_);
v___x_1314_ = lean_unsigned_to_nat(1u);
v___x_1315_ = lean_nat_dec_eq(v___x_1313_, v___x_1314_);
lean_dec(v___x_1313_);
if (v___x_1315_ == 0)
{
lean_object* v___x_1316_; lean_object* v___x_1317_; lean_object* v___x_1318_; lean_object* v___x_1319_; lean_object* v___x_1320_; 
lean_dec(v___y_1284_);
lean_dec_ref(v_projDecls_1278_);
v___x_1316_ = lean_obj_once(&l_Lean_Meta_mkProjections___lam__2___closed__1, &l_Lean_Meta_mkProjections___lam__2___closed__1_once, _init_l_Lean_Meta_mkProjections___lam__2___closed__1);
v___x_1317_ = l_Lean_MessageData_ofConstName(v_n_1275_, v___x_1315_);
v___x_1318_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1318_, 0, v___x_1316_);
lean_ctor_set(v___x_1318_, 1, v___x_1317_);
v___x_1319_ = lean_obj_once(&l_Lean_Meta_mkProjections___lam__2___closed__3, &l_Lean_Meta_mkProjections___lam__2___closed__3_once, _init_l_Lean_Meta_mkProjections___lam__2___closed__3);
v___x_1320_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1320_, 0, v___x_1318_);
lean_ctor_set(v___x_1320_, 1, v___x_1319_);
return l_Lean_throwError___at___00Lean_Meta_getStructureName_spec__0___redArg(v___x_1320_, v___y_1279_, v___y_1280_, v___y_1281_, v___y_1282_);
}
else
{
v___y_1287_ = v___y_1279_;
v___y_1288_ = v___y_1280_;
v___y_1289_ = v___y_1281_;
v___y_1290_ = v___y_1282_;
goto v___jp_1286_;
}
v___jp_1286_:
{
lean_object* v_toConstantVal_1291_; lean_object* v_numParams_1292_; lean_object* v_ctors_1293_; lean_object* v___x_1294_; lean_object* v___y_1295_; uint8_t v___y_1296_; 
v_toConstantVal_1291_ = lean_ctor_get(v___y_1284_, 0);
lean_inc_ref(v_toConstantVal_1291_);
v_numParams_1292_ = lean_ctor_get(v___y_1284_, 1);
lean_inc(v_numParams_1292_);
v_ctors_1293_ = lean_ctor_get(v___y_1284_, 4);
lean_inc(v_ctors_1293_);
lean_dec(v___y_1284_);
v___x_1294_ = l_List_head_x21___redArg(v___x_1276_, v_ctors_1293_);
lean_dec(v_ctors_1293_);
{
struct lean_results_1 _res = l_Lean_getConstInfoCtor___at___00Lean_Meta_mkProjections_spec__1(v___x_1294_, v___y_1287_, v___y_1288_, v___y_1289_, v___y_1290_);
v___y_1295_ = _res.v0;
v___y_1296_ = _res.v1;
}
if (v___y_1296_ == 0)
{
lean_object* v_levelParams_1297_; lean_object* v_type_1298_; lean_object* v___y_1299_; uint8_t v___y_1300_; 
v_levelParams_1297_ = lean_ctor_get(v_toConstantVal_1291_, 1);
lean_inc(v_levelParams_1297_);
v_type_1298_ = lean_ctor_get(v_toConstantVal_1291_, 2);
lean_inc_ref(v_type_1298_);
lean_dec_ref(v_toConstantVal_1291_);
{
struct lean_results_1 _res = l_Lean_Meta_isPropFormerType(v_type_1298_, v___y_1287_, v___y_1288_, v___y_1289_, v___y_1290_);
v___y_1299_ = _res.v0;
v___y_1300_ = _res.v1;
}
if (v___y_1300_ == 0)
{
lean_object* v_toConstantVal_1301_; lean_object* v_type_1302_; lean_object* v___x_1303_; lean_object* v___x_1304_; lean_object* v___x_1305_; lean_object* v___f_1306_; lean_object* v___x_1307_; uint8_t v___x_1308_; 
v_toConstantVal_1301_ = lean_ctor_get(v___y_1295_, 0);
lean_inc_ref(v_toConstantVal_1301_);
lean_dec(v___y_1295_);
v_type_1302_ = lean_ctor_get(v_toConstantVal_1301_, 2);
lean_inc_ref(v_type_1302_);
v___x_1303_ = lean_box(0);
lean_inc(v_levelParams_1297_);
v___x_1304_ = l_List_mapTR_loop___at___00Lean_Meta_mkProjections_spec__2(v_levelParams_1297_, v___x_1303_);
v___x_1305_ = lean_box(v_instImplicit_1277_);
lean_inc(v_numParams_1292_);
v___f_1306_ = lean_alloc_closure((void*)(l_Lean_Meta_mkProjections___lam__1___boxed), 15, 8);
lean_closure_set(v___f_1306_, 0, v___x_1305_);
lean_closure_set(v___f_1306_, 1, v_projDecls_1278_);
lean_closure_set(v___f_1306_, 2, v_toConstantVal_1301_);
lean_closure_set(v___f_1306_, 3, v_numParams_1292_);
lean_closure_set(v___f_1306_, 4, v___x_1304_);
lean_closure_set(v___f_1306_, 5, v_n_1275_);
lean_closure_set(v___f_1306_, 6, v_levelParams_1297_);
lean_closure_set(v___f_1306_, 7, v___y_1299_);
v___x_1307_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1307_, 0, v_numParams_1292_);
v___x_1308_ = 0;
return l_Lean_Meta_forallBoundedTelescope___at___00Lean_Meta_mkProjections_spec__12___redArg(v_type_1302_, v___x_1307_, v___f_1306_, v___x_1308_, v___x_1308_, v___y_1287_, v___y_1288_, v___y_1289_, v___y_1290_);
}
else
{
uint8_t v_tag_1311_; 
lean_dec(v_levelParams_1297_);
lean_dec(v___y_1295_);
lean_dec(v_numParams_1292_);
lean_dec_ref(v_projDecls_1278_);
lean_dec(v_n_1275_);
v_tag_1311_ = 1;
struct lean_results_1 _res = {v___y_1299_, v_tag_1311_};
return _res;
}
}
else
{
uint8_t v_tag_1312_; 
lean_dec(v_numParams_1292_);
lean_dec_ref(v_toConstantVal_1291_);
lean_dec_ref(v_projDecls_1278_);
lean_dec(v_n_1275_);
v_tag_1312_ = 1;
struct lean_results_1 _res = {v___y_1295_, v_tag_1312_};
return _res;
}
}
}
else
{
uint8_t v_tag_1323_; 
lean_dec_ref(v_projDecls_1278_);
lean_dec(v_n_1275_);
v_tag_1323_ = 1;
struct lean_results_1 _res = {v___y_1284_, v_tag_1323_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_mkProjections___lam__2___boxed(lean_object* v_n_1324_, lean_object* v___x_1325_, lean_object* v_instImplicit_1326_, lean_object* v_projDecls_1327_, lean_object* v___y_1328_, lean_object* v___y_1329_, lean_object* v___y_1330_, lean_object* v___y_1331_, lean_object* v___y_1332_){
_start:
{
uint8_t v_instImplicit_boxed_1333_; lean_object* v_res_1334_; 
v_instImplicit_boxed_1333_ = lean_unbox(v_instImplicit_1326_);
{
struct lean_results_1 _res = l_Lean_Meta_mkProjections___lam__2(v_n_1324_, v___x_1325_, v_instImplicit_boxed_1333_, v_projDecls_1327_, v___y_1328_, v___y_1329_, v___y_1330_, v___y_1331_);
v_res_1334_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1334_, 0, _res.v0);
}
lean_dec(v___y_1331_);
lean_dec_ref(v___y_1330_);
lean_dec(v___y_1329_);
lean_dec_ref(v___y_1328_);
lean_dec(v___x_1325_);
return v_res_1334_;
}
}
static lean_object* _init_l_Lean_Meta_mkProjections___closed__0(void){
_start:
{
lean_object* v___x_1335_; lean_object* v___x_1336_; 
v___x_1335_ = lean_obj_once(&l_Lean_PersistentHashMap_empty___at___00Lean_Meta_mkProjections_spec__5___redArg___closed__0, &l_Lean_PersistentHashMap_empty___at___00Lean_Meta_mkProjections_spec__5___redArg___closed__0_once, _init_l_Lean_PersistentHashMap_empty___at___00Lean_Meta_mkProjections_spec__5___redArg___closed__0);
v___x_1336_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1336_, 0, v___x_1335_);
return v___x_1336_;
}
}
static lean_object* _init_l_Lean_Meta_mkProjections___closed__1(void){
_start:
{
lean_object* v___x_1337_; lean_object* v___x_1338_; lean_object* v___x_1339_; 
v___x_1337_ = lean_unsigned_to_nat(32u);
v___x_1338_ = lean_mk_empty_array_with_capacity(v___x_1337_);
v___x_1339_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1339_, 0, v___x_1338_);
return v___x_1339_;
}
}
static lean_object* _init_l_Lean_Meta_mkProjections___closed__2(void){
_start:
{
size_t v___x_1340_; lean_object* v___x_1341_; lean_object* v___x_1342_; lean_object* v___x_1343_; lean_object* v___x_1344_; lean_object* v___x_1345_; 
v___x_1340_ = ((size_t)5ULL);
v___x_1341_ = lean_unsigned_to_nat(0u);
v___x_1342_ = lean_unsigned_to_nat(32u);
v___x_1343_ = lean_mk_empty_array_with_capacity(v___x_1342_);
v___x_1344_ = lean_obj_once(&l_Lean_Meta_mkProjections___closed__1, &l_Lean_Meta_mkProjections___closed__1_once, _init_l_Lean_Meta_mkProjections___closed__1);
v___x_1345_ = lean_alloc_ctor(0, 4, sizeof(size_t)*1);
lean_ctor_set(v___x_1345_, 0, v___x_1344_);
lean_ctor_set(v___x_1345_, 1, v___x_1343_);
lean_ctor_set(v___x_1345_, 2, v___x_1341_);
lean_ctor_set(v___x_1345_, 3, v___x_1341_);
lean_ctor_set_usize(v___x_1345_, 4, v___x_1340_);
return v___x_1345_;
}
}
static lean_object* _init_l_Lean_Meta_mkProjections___closed__3(void){
_start:
{
lean_object* v___x_1346_; lean_object* v___x_1347_; lean_object* v___x_1348_; lean_object* v___x_1349_; 
v___x_1346_ = lean_box(1);
v___x_1347_ = lean_obj_once(&l_Lean_Meta_mkProjections___closed__2, &l_Lean_Meta_mkProjections___closed__2_once, _init_l_Lean_Meta_mkProjections___closed__2);
v___x_1348_ = lean_obj_once(&l_Lean_Meta_mkProjections___closed__0, &l_Lean_Meta_mkProjections___closed__0_once, _init_l_Lean_Meta_mkProjections___closed__0);
v___x_1349_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_1349_, 0, v___x_1348_);
lean_ctor_set(v___x_1349_, 1, v___x_1347_);
lean_ctor_set(v___x_1349_, 2, v___x_1346_);
return v___x_1349_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_mkProjections(lean_object* v_n_1352_, lean_object* v_projDecls_1353_, uint8_t v_instImplicit_1354_, lean_object* v_a_1355_, lean_object* v_a_1356_, lean_object* v_a_1357_, lean_object* v_a_1358_){
_start:
{
lean_object* v___x_1360_; lean_object* v___x_1361_; lean_object* v___f_1362_; lean_object* v___x_1363_; lean_object* v___x_1364_; 
v___x_1360_ = lean_box(0);
v___x_1361_ = lean_box(v_instImplicit_1354_);
v___f_1362_ = lean_alloc_closure((void*)(l_Lean_Meta_mkProjections___lam__2___boxed), 9, 4);
lean_closure_set(v___f_1362_, 0, v_n_1352_);
lean_closure_set(v___f_1362_, 1, v___x_1360_);
lean_closure_set(v___f_1362_, 2, v___x_1361_);
lean_closure_set(v___f_1362_, 3, v_projDecls_1353_);
v___x_1363_ = lean_obj_once(&l_Lean_Meta_mkProjections___closed__3, &l_Lean_Meta_mkProjections___closed__3_once, _init_l_Lean_Meta_mkProjections___closed__3);
v___x_1364_ = ((lean_object*)(l_Lean_Meta_mkProjections___closed__4));
return l_Lean_Meta_withLCtx___at___00Lean_Meta_mkProjections_spec__13___redArg(v___x_1363_, v___x_1364_, v___f_1362_, v_a_1355_, v_a_1356_, v_a_1357_, v_a_1358_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_mkProjections___boxed(lean_object* v_n_1367_, lean_object* v_projDecls_1368_, lean_object* v_instImplicit_1369_, lean_object* v_a_1370_, lean_object* v_a_1371_, lean_object* v_a_1372_, lean_object* v_a_1373_, lean_object* v_a_1374_){
_start:
{
uint8_t v_instImplicit_boxed_1375_; lean_object* v_res_1376_; 
v_instImplicit_boxed_1375_ = lean_unbox(v_instImplicit_1369_);
{
struct lean_results_1 _res = l_Lean_Meta_mkProjections(v_n_1367_, v_projDecls_1368_, v_instImplicit_boxed_1375_, v_a_1370_, v_a_1371_, v_a_1372_, v_a_1373_);
v_res_1376_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1376_, 0, _res.v0);
}
lean_dec(v_a_1373_);
lean_dec_ref(v_a_1372_);
lean_dec(v_a_1371_);
lean_dec_ref(v_a_1370_);
return v_res_1376_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_mkProjections_spec__3(uint8_t v_instImplicit_1377_, lean_object* v_as_1378_, size_t v_sz_1379_, size_t v_i_1380_, lean_object* v_b_1381_, lean_object* v___y_1382_, lean_object* v___y_1383_, lean_object* v___y_1384_, lean_object* v___y_1385_){
_start:
{
return l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_mkProjections_spec__3___redArg(v_instImplicit_1377_, v_as_1378_, v_sz_1379_, v_i_1380_, v_b_1381_, v___y_1382_, v___y_1384_, v___y_1385_);
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_mkProjections_spec__3___boxed(lean_object* v_instImplicit_1389_, lean_object* v_as_1390_, lean_object* v_sz_1391_, lean_object* v_i_1392_, lean_object* v_b_1393_, lean_object* v___y_1394_, lean_object* v___y_1395_, lean_object* v___y_1396_, lean_object* v___y_1397_, lean_object* v___y_1398_){
_start:
{
uint8_t v_instImplicit_boxed_1399_; size_t v_sz_boxed_1400_; size_t v_i_boxed_1401_; lean_object* v_res_1402_; 
v_instImplicit_boxed_1399_ = lean_unbox(v_instImplicit_1389_);
v_sz_boxed_1400_ = lean_unbox_usize(v_sz_1391_);
lean_dec(v_sz_1391_);
v_i_boxed_1401_ = lean_unbox_usize(v_i_1392_);
lean_dec(v_i_1392_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_mkProjections_spec__3(v_instImplicit_boxed_1399_, v_as_1390_, v_sz_boxed_1400_, v_i_boxed_1401_, v_b_1393_, v___y_1394_, v___y_1395_, v___y_1396_, v___y_1397_);
v_res_1402_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1402_, 0, _res.v0);
}
lean_dec(v___y_1397_);
lean_dec_ref(v___y_1396_);
lean_dec(v___y_1395_);
lean_dec_ref(v___y_1394_);
lean_dec_ref(v_as_1390_);
return v_res_1402_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_Meta_mkProjections_spec__4_spec__5(lean_object* v_00_u03b2_1403_){
_start:
{
lean_object* v___x_1404_; 
v___x_1404_ = lean_obj_once(&l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_mkProjections_spec__9_spec__12___redArg___closed__2, &l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_mkProjections_spec__9_spec__12___redArg___closed__2_once, _init_l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_mkProjections_spec__9_spec__12___redArg___closed__2);
return v___x_1404_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedBudgetedCache_default___at___00Lean_Meta_mkProjections_spec__4___redArg(){
_start:
{
lean_object* v___x_1406_; 
v___x_1406_ = lean_obj_once(&l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_mkProjections_spec__9_spec__12___redArg___closed__2, &l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_mkProjections_spec__9_spec__12___redArg___closed__2_once, _init_l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_mkProjections_spec__9_spec__12___redArg___closed__2);
return v___x_1406_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedBudgetedCache_default___at___00Lean_Meta_mkProjections_spec__4___redArg___boxed(lean_object* v___dummy_1407_){
_start:
{
lean_object* v_res_1408_; 
v_res_1408_ = l_Lean_instInhabitedBudgetedCache_default___at___00Lean_Meta_mkProjections_spec__4___redArg();
return v_res_1408_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedBudgetedCache_default___at___00Lean_Meta_mkProjections_spec__4(lean_object* v_00_u03b2_1409_){
_start:
{
lean_object* v___x_1410_; 
v___x_1410_ = lean_obj_once(&l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_mkProjections_spec__9_spec__12___redArg___closed__2, &l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_mkProjections_spec__9_spec__12___redArg___closed__2_once, _init_l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_mkProjections_spec__9_spec__12___redArg___closed__2);
return v___x_1410_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwErrorAt___at___00Lean_Meta_mkProjections_spec__8(lean_object* v_00_u03b1_1411_, lean_object* v_ref_1412_, lean_object* v_msg_1413_, lean_object* v___y_1414_, lean_object* v___y_1415_, lean_object* v___y_1416_, lean_object* v___y_1417_){
_start:
{
return l_Lean_throwErrorAt___at___00Lean_Meta_mkProjections_spec__8___redArg(v_ref_1412_, v_msg_1413_, v___y_1414_, v___y_1415_, v___y_1416_, v___y_1417_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwErrorAt___at___00Lean_Meta_mkProjections_spec__8___boxed(lean_object* v_00_u03b1_1421_, lean_object* v_ref_1422_, lean_object* v_msg_1423_, lean_object* v___y_1424_, lean_object* v___y_1425_, lean_object* v___y_1426_, lean_object* v___y_1427_, lean_object* v___y_1428_){
_start:
{
lean_object* v_res_1429_; 
{
struct lean_results_1 _res = l_Lean_throwErrorAt___at___00Lean_Meta_mkProjections_spec__8(v_00_u03b1_1421_, v_ref_1422_, v_msg_1423_, v___y_1424_, v___y_1425_, v___y_1426_, v___y_1427_);
v_res_1429_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1429_, 0, _res.v0);
}
lean_dec(v___y_1427_);
lean_dec_ref(v___y_1426_);
lean_dec(v___y_1425_);
lean_dec_ref(v___y_1424_);
lean_dec(v_ref_1422_);
return v_res_1429_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_withoutExporting___at___00Lean_Meta_mkProjections_spec__9(lean_object* v_00_u03b1_1430_, lean_object* v_x_1431_, uint8_t v_when_1432_, lean_object* v___y_1433_, lean_object* v___y_1434_, lean_object* v___y_1435_, lean_object* v___y_1436_){
_start:
{
return l_Lean_withoutExporting___at___00Lean_Meta_mkProjections_spec__9___redArg(v_x_1431_, v_when_1432_, v___y_1433_, v___y_1434_, v___y_1435_, v___y_1436_);
}
}
LEAN_EXPORT lean_object* l_Lean_withoutExporting___at___00Lean_Meta_mkProjections_spec__9___boxed(lean_object* v_00_u03b1_1440_, lean_object* v_x_1441_, lean_object* v_when_1442_, lean_object* v___y_1443_, lean_object* v___y_1444_, lean_object* v___y_1445_, lean_object* v___y_1446_, lean_object* v___y_1447_){
_start:
{
uint8_t v_when_boxed_1448_; lean_object* v_res_1449_; 
v_when_boxed_1448_ = lean_unbox(v_when_1442_);
{
struct lean_results_1 _res = l_Lean_withoutExporting___at___00Lean_Meta_mkProjections_spec__9(v_00_u03b1_1440_, v_x_1441_, v_when_boxed_1448_, v___y_1443_, v___y_1444_, v___y_1445_, v___y_1446_);
v_res_1449_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1449_, 0, _res.v0);
}
lean_dec(v___y_1446_);
lean_dec_ref(v___y_1445_);
lean_dec(v___y_1444_);
lean_dec_ref(v___y_1443_);
return v_res_1449_;
}
}
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_mkProjections_spec__10(lean_object* v_upperBound_1450_, lean_object* v_projDecls_1451_, lean_object* v___x_1452_, lean_object* v___x_1453_, uint8_t v_instImplicit_1454_, lean_object* v___x_1455_, lean_object* v_params_1456_, lean_object* v_self_1457_, lean_object* v_a_1458_, lean_object* v___x_1459_, lean_object* v_n_1460_, lean_object* v___x_1461_, uint8_t v_a_1462_, lean_object* v_inst_1463_, lean_object* v_R_1464_, lean_object* v_a_1465_, lean_object* v_b_1466_, lean_object* v_c_1467_, lean_object* v___y_1468_, lean_object* v___y_1469_, lean_object* v___y_1470_, lean_object* v___y_1471_){
_start:
{
return l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_mkProjections_spec__10___redArg(v_upperBound_1450_, v_projDecls_1451_, v___x_1452_, v___x_1453_, v_instImplicit_1454_, v___x_1455_, v_params_1456_, v_self_1457_, v_a_1458_, v___x_1459_, v_n_1460_, v___x_1461_, v_a_1462_, v_a_1465_, v_b_1466_, v___y_1468_, v___y_1469_, v___y_1470_, v___y_1471_);
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_mkProjections_spec__10___boxed(lean_object** _args){
lean_object* v_upperBound_1475_ = _args[0];
lean_object* v_projDecls_1476_ = _args[1];
lean_object* v___x_1477_ = _args[2];
lean_object* v___x_1478_ = _args[3];
lean_object* v_instImplicit_1479_ = _args[4];
lean_object* v___x_1480_ = _args[5];
lean_object* v_params_1481_ = _args[6];
lean_object* v_self_1482_ = _args[7];
lean_object* v_a_1483_ = _args[8];
lean_object* v___x_1484_ = _args[9];
lean_object* v_n_1485_ = _args[10];
lean_object* v___x_1486_ = _args[11];
lean_object* v_a_1487_ = _args[12];
lean_object* v_inst_1488_ = _args[13];
lean_object* v_R_1489_ = _args[14];
lean_object* v_a_1490_ = _args[15];
lean_object* v_b_1491_ = _args[16];
lean_object* v_c_1492_ = _args[17];
lean_object* v___y_1493_ = _args[18];
lean_object* v___y_1494_ = _args[19];
lean_object* v___y_1495_ = _args[20];
lean_object* v___y_1496_ = _args[21];
lean_object* v___y_1497_ = _args[22];
_start:
{
uint8_t v_instImplicit_boxed_1498_; uint8_t v_a_17813__boxed_1499_; lean_object* v_res_1500_; 
v_instImplicit_boxed_1498_ = lean_unbox(v_instImplicit_1479_);
v_a_17813__boxed_1499_ = lean_unbox(v_a_1487_);
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_mkProjections_spec__10(v_upperBound_1475_, v_projDecls_1476_, v___x_1477_, v___x_1478_, v_instImplicit_boxed_1498_, v___x_1480_, v_params_1481_, v_self_1482_, v_a_1483_, v___x_1484_, v_n_1485_, v___x_1486_, v_a_17813__boxed_1499_, v_inst_1488_, v_R_1489_, v_a_1490_, v_b_1491_, v_c_1492_, v___y_1493_, v___y_1494_, v___y_1495_, v___y_1496_);
v_res_1500_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1500_, 0, _res.v0);
}
lean_dec(v___y_1496_);
lean_dec_ref(v___y_1495_);
lean_dec(v___y_1494_);
lean_dec_ref(v___y_1493_);
lean_dec_ref(v_projDecls_1476_);
lean_dec(v_upperBound_1475_);
return v_res_1500_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00Lean_Meta_mkProjections_spec__7_spec__9(lean_object* v_declName_1501_, uint8_t v_s_1502_, lean_object* v___y_1503_, lean_object* v___y_1504_, lean_object* v___y_1505_, lean_object* v___y_1506_){
_start:
{
return l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00Lean_Meta_mkProjections_spec__7_spec__9___redArg(v_declName_1501_, v_s_1502_, v___y_1504_, v___y_1506_);
}
}
LEAN_EXPORT lean_object* l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00Lean_Meta_mkProjections_spec__7_spec__9___boxed(lean_object* v_declName_1510_, lean_object* v_s_1511_, lean_object* v___y_1512_, lean_object* v___y_1513_, lean_object* v___y_1514_, lean_object* v___y_1515_, lean_object* v___y_1516_){
_start:
{
uint8_t v_s_boxed_1517_; lean_object* v_res_1518_; 
v_s_boxed_1517_ = lean_unbox(v_s_1511_);
{
struct lean_results_1 _res = l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00Lean_Meta_mkProjections_spec__7_spec__9(v_declName_1510_, v_s_boxed_1517_, v___y_1512_, v___y_1513_, v___y_1514_, v___y_1515_);
v_res_1518_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1518_, 0, _res.v0);
}
lean_dec(v___y_1515_);
lean_dec_ref(v___y_1514_);
lean_dec(v___y_1513_);
lean_dec_ref(v___y_1512_);
return v_res_1518_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_mkProjections_spec__9_spec__12(lean_object* v_00_u03b1_1519_, lean_object* v_x_1520_, uint8_t v_isExporting_1521_, lean_object* v___y_1522_, lean_object* v___y_1523_, lean_object* v___y_1524_, lean_object* v___y_1525_){
_start:
{
return l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_mkProjections_spec__9_spec__12___redArg(v_x_1520_, v_isExporting_1521_, v___y_1522_, v___y_1523_, v___y_1524_, v___y_1525_);
}
}
LEAN_EXPORT lean_object* l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_mkProjections_spec__9_spec__12___boxed(lean_object* v_00_u03b1_1529_, lean_object* v_x_1530_, lean_object* v_isExporting_1531_, lean_object* v___y_1532_, lean_object* v___y_1533_, lean_object* v___y_1534_, lean_object* v___y_1535_, lean_object* v___y_1536_){
_start:
{
uint8_t v_isExporting_boxed_1537_; lean_object* v_res_1538_; 
v_isExporting_boxed_1537_ = lean_unbox(v_isExporting_1531_);
{
struct lean_results_1 _res = l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_mkProjections_spec__9_spec__12(v_00_u03b1_1529_, v_x_1530_, v_isExporting_boxed_1537_, v___y_1532_, v___y_1533_, v___y_1534_, v___y_1535_);
v_res_1538_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1538_, 0, _res.v0);
}
lean_dec(v___y_1535_);
lean_dec_ref(v___y_1534_);
lean_dec(v___y_1533_);
lean_dec_ref(v___y_1532_);
return v_res_1538_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withNewMCtxDepth___at___00__private_Lean_Meta_Structure_0__Lean_Meta_etaStruct_x3f_sameParams_spec__1___redArg(lean_object* v_k_1539_, uint8_t v_allowLevelAssignments_1540_, lean_object* v___y_1541_, lean_object* v___y_1542_, lean_object* v___y_1543_, lean_object* v___y_1544_){
_start:
{
lean_object* v___y_1546_; uint8_t v___y_1547_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Basic_0__Lean_Meta_withNewMCtxDepthImp(lean_box(0), v_allowLevelAssignments_1540_, v_k_1539_, v___y_1541_, v___y_1542_, v___y_1543_, v___y_1544_);
v___y_1546_ = _res.v0;
v___y_1547_ = _res.v1;
}
if (v___y_1547_ == 0)
{
uint8_t v_tag_1548_; 
v_tag_1548_ = 0;
struct lean_results_1 _res = {v___y_1546_, v_tag_1548_};
return _res;
}
else
{
uint8_t v_tag_1549_; 
v_tag_1549_ = 1;
struct lean_results_1 _res = {v___y_1546_, v_tag_1549_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withNewMCtxDepth___at___00__private_Lean_Meta_Structure_0__Lean_Meta_etaStruct_x3f_sameParams_spec__1___redArg___boxed(lean_object* v_k_1550_, lean_object* v_allowLevelAssignments_1551_, lean_object* v___y_1552_, lean_object* v___y_1553_, lean_object* v___y_1554_, lean_object* v___y_1555_, lean_object* v___y_1556_){
_start:
{
uint8_t v_allowLevelAssignments_boxed_1557_; lean_object* v_res_1558_; 
v_allowLevelAssignments_boxed_1557_ = lean_unbox(v_allowLevelAssignments_1551_);
{
struct lean_results_1 _res = l_Lean_Meta_withNewMCtxDepth___at___00__private_Lean_Meta_Structure_0__Lean_Meta_etaStruct_x3f_sameParams_spec__1___redArg(v_k_1550_, v_allowLevelAssignments_boxed_1557_, v___y_1552_, v___y_1553_, v___y_1554_, v___y_1555_);
v_res_1558_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1558_, 0, _res.v0);
}
lean_dec(v___y_1555_);
lean_dec_ref(v___y_1554_);
lean_dec(v___y_1553_);
lean_dec_ref(v___y_1552_);
return v_res_1558_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withNewMCtxDepth___at___00__private_Lean_Meta_Structure_0__Lean_Meta_etaStruct_x3f_sameParams_spec__1(lean_object* v_00_u03b1_1559_, lean_object* v_k_1560_, uint8_t v_allowLevelAssignments_1561_, lean_object* v___y_1562_, lean_object* v___y_1563_, lean_object* v___y_1564_, lean_object* v___y_1565_){
_start:
{
return l_Lean_Meta_withNewMCtxDepth___at___00__private_Lean_Meta_Structure_0__Lean_Meta_etaStruct_x3f_sameParams_spec__1___redArg(v_k_1560_, v_allowLevelAssignments_1561_, v___y_1562_, v___y_1563_, v___y_1564_, v___y_1565_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withNewMCtxDepth___at___00__private_Lean_Meta_Structure_0__Lean_Meta_etaStruct_x3f_sameParams_spec__1___boxed(lean_object* v_00_u03b1_1569_, lean_object* v_k_1570_, lean_object* v_allowLevelAssignments_1571_, lean_object* v___y_1572_, lean_object* v___y_1573_, lean_object* v___y_1574_, lean_object* v___y_1575_, lean_object* v___y_1576_){
_start:
{
uint8_t v_allowLevelAssignments_boxed_1577_; lean_object* v_res_1578_; 
v_allowLevelAssignments_boxed_1577_ = lean_unbox(v_allowLevelAssignments_1571_);
{
struct lean_results_1 _res = l_Lean_Meta_withNewMCtxDepth___at___00__private_Lean_Meta_Structure_0__Lean_Meta_etaStruct_x3f_sameParams_spec__1(v_00_u03b1_1569_, v_k_1570_, v_allowLevelAssignments_boxed_1577_, v___y_1572_, v___y_1573_, v___y_1574_, v___y_1575_);
v_res_1578_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1578_, 0, _res.v0);
}
lean_dec(v___y_1575_);
lean_dec_ref(v___y_1574_);
lean_dec(v___y_1573_);
lean_dec_ref(v___y_1572_);
return v_res_1578_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Structure_0__Lean_Meta_etaStruct_x3f_sameParams_spec__0(lean_object* v_as_1579_, size_t v_sz_1580_, size_t v_i_1581_, lean_object* v_b_1582_, lean_object* v___y_1583_, lean_object* v___y_1584_, lean_object* v___y_1585_, lean_object* v___y_1586_){
_start:
{
uint8_t v___x_1588_; 
v___x_1588_ = lean_usize_dec_lt(v_i_1581_, v_sz_1580_);
if (v___x_1588_ == 0)
{
uint8_t v_tag_1589_; 
v_tag_1589_ = 0;
struct lean_results_1 _res = {v_b_1582_, v_tag_1589_};
return _res;
}
else
{
lean_object* v_snd_1590_; lean_object* v___x_1592_; uint8_t v_isShared_1593_; uint8_t v_isSharedCheck_1633_; 
v_snd_1590_ = lean_ctor_get(v_b_1582_, 1);
v_isSharedCheck_1633_ = !lean_is_exclusive(v_b_1582_);
if (v_isSharedCheck_1633_ == 0)
{
lean_object* v_unused_1634_; 
v_unused_1634_ = lean_ctor_get(v_b_1582_, 0);
lean_dec(v_unused_1634_);
v___x_1592_ = v_b_1582_;
v_isShared_1593_ = v_isSharedCheck_1633_;
goto v_resetjp_1591_;
}
else
{
lean_inc(v_snd_1590_);
lean_dec(v_b_1582_);
v___x_1592_ = lean_box(0);
v_isShared_1593_ = v_isSharedCheck_1633_;
goto v_resetjp_1591_;
}
v_resetjp_1591_:
{
lean_object* v_array_1594_; lean_object* v_start_1595_; lean_object* v_stop_1596_; lean_object* v___x_1597_; uint8_t v___x_1598_; 
v_array_1594_ = lean_ctor_get(v_snd_1590_, 0);
v_start_1595_ = lean_ctor_get(v_snd_1590_, 1);
v_stop_1596_ = lean_ctor_get(v_snd_1590_, 2);
v___x_1597_ = lean_box(0);
v___x_1598_ = lean_nat_dec_lt(v_start_1595_, v_stop_1596_);
if (v___x_1598_ == 0)
{
lean_object* v___x_1600_; 
if (v_isShared_1593_ == 0)
{
lean_ctor_set(v___x_1592_, 0, v___x_1597_);
v___x_1600_ = v___x_1592_;
goto v_reusejp_1599_;
}
else
{
lean_object* v_reuseFailAlloc_1602_; 
v_reuseFailAlloc_1602_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1602_, 0, v___x_1597_);
lean_ctor_set(v_reuseFailAlloc_1602_, 1, v_snd_1590_);
v___x_1600_ = v_reuseFailAlloc_1602_;
goto v_reusejp_1599_;
}
v_reusejp_1599_:
{
uint8_t v_tag_1601_; 
v_tag_1601_ = 0;
struct lean_results_1 _res = {v___x_1600_, v_tag_1601_};
return _res;
}
}
else
{
lean_object* v___x_1604_; uint8_t v_isShared_1605_; uint8_t v_isSharedCheck_1629_; 
lean_inc(v_stop_1596_);
lean_inc(v_start_1595_);
lean_inc_ref(v_array_1594_);
v_isSharedCheck_1629_ = !lean_is_exclusive(v_snd_1590_);
if (v_isSharedCheck_1629_ == 0)
{
lean_object* v_unused_1630_; lean_object* v_unused_1631_; lean_object* v_unused_1632_; 
v_unused_1630_ = lean_ctor_get(v_snd_1590_, 2);
lean_dec(v_unused_1630_);
v_unused_1631_ = lean_ctor_get(v_snd_1590_, 1);
lean_dec(v_unused_1631_);
v_unused_1632_ = lean_ctor_get(v_snd_1590_, 0);
lean_dec(v_unused_1632_);
v___x_1604_ = v_snd_1590_;
v_isShared_1605_ = v_isSharedCheck_1629_;
goto v_resetjp_1603_;
}
else
{
lean_dec(v_snd_1590_);
v___x_1604_ = lean_box(0);
v_isShared_1605_ = v_isSharedCheck_1629_;
goto v_resetjp_1603_;
}
v_resetjp_1603_:
{
lean_object* v_a_1606_; lean_object* v___x_1607_; lean_object* v___x_1608_; lean_object* v___x_1609_; lean_object* v___x_1611_; 
v_a_1606_ = lean_array_uget_borrowed(v_as_1579_, v_i_1581_);
v___x_1607_ = lean_array_fget(v_array_1594_, v_start_1595_);
v___x_1608_ = lean_unsigned_to_nat(1u);
v___x_1609_ = lean_nat_add(v_start_1595_, v___x_1608_);
lean_dec(v_start_1595_);
if (v_isShared_1605_ == 0)
{
lean_ctor_set(v___x_1604_, 1, v___x_1609_);
v___x_1611_ = v___x_1604_;
goto v_reusejp_1610_;
}
else
{
lean_object* v_reuseFailAlloc_1628_; 
v_reuseFailAlloc_1628_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_1628_, 0, v_array_1594_);
lean_ctor_set(v_reuseFailAlloc_1628_, 1, v___x_1609_);
lean_ctor_set(v_reuseFailAlloc_1628_, 2, v_stop_1596_);
v___x_1611_ = v_reuseFailAlloc_1628_;
goto v_reusejp_1610_;
}
v_reusejp_1610_:
{
lean_object* v___y_1612_; uint8_t v___y_1613_; 
lean_inc(v_a_1606_);
{
struct lean_results_1 _res = l_Lean_Meta_isExprDefEqGuarded(v_a_1606_, v___x_1607_, v___y_1583_, v___y_1584_, v___y_1585_, v___y_1586_);
v___y_1612_ = _res.v0;
v___y_1613_ = _res.v1;
}
if (v___y_1613_ == 0)
{
uint8_t v___x_1614_; 
v___x_1614_ = lean_unbox(v___y_1612_);
if (v___x_1614_ == 0)
{
lean_object* v___x_1615_; lean_object* v___x_1617_; 
v___x_1615_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1615_, 0, v___y_1612_);
if (v_isShared_1593_ == 0)
{
lean_ctor_set(v___x_1592_, 1, v___x_1611_);
lean_ctor_set(v___x_1592_, 0, v___x_1615_);
v___x_1617_ = v___x_1592_;
goto v_reusejp_1616_;
}
else
{
lean_object* v_reuseFailAlloc_1619_; 
v_reuseFailAlloc_1619_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1619_, 0, v___x_1615_);
lean_ctor_set(v_reuseFailAlloc_1619_, 1, v___x_1611_);
v___x_1617_ = v_reuseFailAlloc_1619_;
goto v_reusejp_1616_;
}
v_reusejp_1616_:
{
uint8_t v_tag_1618_; 
v_tag_1618_ = 0;
struct lean_results_1 _res = {v___x_1617_, v_tag_1618_};
return _res;
}
}
else
{
lean_object* v___x_1621_; 
lean_dec(v___y_1612_);
if (v_isShared_1593_ == 0)
{
lean_ctor_set(v___x_1592_, 1, v___x_1611_);
lean_ctor_set(v___x_1592_, 0, v___x_1597_);
v___x_1621_ = v___x_1592_;
goto v_reusejp_1620_;
}
else
{
lean_object* v_reuseFailAlloc_1626_; 
v_reuseFailAlloc_1626_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1626_, 0, v___x_1597_);
lean_ctor_set(v_reuseFailAlloc_1626_, 1, v___x_1611_);
v___x_1621_ = v_reuseFailAlloc_1626_;
goto v_reusejp_1620_;
}
v_reusejp_1620_:
{
size_t v___x_1622_; size_t v___x_1623_; 
v___x_1622_ = ((size_t)1ULL);
v___x_1623_ = lean_usize_add(v_i_1581_, v___x_1622_);
v_i_1581_ = v___x_1623_;
v_b_1582_ = v___x_1621_;
goto _start;
}
}
}
else
{
uint8_t v_tag_1627_; 
lean_dec_ref(v___x_1611_);
lean_del_object(v___x_1592_);
v_tag_1627_ = 1;
struct lean_results_1 _res = {v___y_1612_, v_tag_1627_};
return _res;
}
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Structure_0__Lean_Meta_etaStruct_x3f_sameParams_spec__0___boxed(lean_object* v_as_1635_, lean_object* v_sz_1636_, lean_object* v_i_1637_, lean_object* v_b_1638_, lean_object* v___y_1639_, lean_object* v___y_1640_, lean_object* v___y_1641_, lean_object* v___y_1642_, lean_object* v___y_1643_){
_start:
{
size_t v_sz_boxed_1644_; size_t v_i_boxed_1645_; lean_object* v_res_1646_; 
v_sz_boxed_1644_ = lean_unbox_usize(v_sz_1636_);
lean_dec(v_sz_1636_);
v_i_boxed_1645_ = lean_unbox_usize(v_i_1637_);
lean_dec(v_i_1637_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Structure_0__Lean_Meta_etaStruct_x3f_sameParams_spec__0(v_as_1635_, v_sz_boxed_1644_, v_i_boxed_1645_, v_b_1638_, v___y_1639_, v___y_1640_, v___y_1641_, v___y_1642_);
v_res_1646_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1646_, 0, _res.v0);
}
lean_dec(v___y_1642_);
lean_dec_ref(v___y_1641_);
lean_dec(v___y_1640_);
lean_dec_ref(v___y_1639_);
lean_dec_ref(v_as_1635_);
return v_res_1646_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Structure_0__Lean_Meta_etaStruct_x3f_sameParams___lam__0(uint8_t v___x_1647_, lean_object* v_params2_1648_, lean_object* v___x_1649_, lean_object* v_params1_1650_, uint8_t v___x_1651_, lean_object* v___y_1652_, lean_object* v___y_1653_, lean_object* v___y_1654_, lean_object* v___y_1655_){
_start:
{
if (v___x_1647_ == 0)
{
uint8_t v_tag_1657_; lean_object* v___x_1658_; 
lean_dec(v___x_1649_);
lean_dec_ref(v_params2_1648_);
v_tag_1657_ = 0;
v___x_1658_ = lean_box(v___x_1647_);
struct lean_results_1 _res = {v___x_1658_, v_tag_1657_};
return _res;
}
else
{
lean_object* v___x_1659_; lean_object* v___x_1660_; lean_object* v___x_1661_; lean_object* v___x_1662_; size_t v_sz_1663_; size_t v___x_1664_; lean_object* v___y_1665_; uint8_t v___y_1666_; 
v___x_1659_ = lean_unsigned_to_nat(0u);
v___x_1660_ = l_Array_toSubarray___redArg(v_params2_1648_, v___x_1659_, v___x_1649_);
v___x_1661_ = lean_box(0);
v___x_1662_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1662_, 0, v___x_1661_);
lean_ctor_set(v___x_1662_, 1, v___x_1660_);
v_sz_1663_ = lean_array_size(v_params1_1650_);
v___x_1664_ = ((size_t)0ULL);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Structure_0__Lean_Meta_etaStruct_x3f_sameParams_spec__0(v_params1_1650_, v_sz_1663_, v___x_1664_, v___x_1662_, v___y_1652_, v___y_1653_, v___y_1654_, v___y_1655_);
v___y_1665_ = _res.v0;
v___y_1666_ = _res.v1;
}
if (v___y_1666_ == 0)
{
lean_object* v_fst_1667_; 
v_fst_1667_ = lean_ctor_get(v___y_1665_, 0);
lean_inc(v_fst_1667_);
lean_dec(v___y_1665_);
if (!lean_is_scalar(v_fst_1667_))
{
lean_object* v_val_1670_; uint8_t v_tag_1671_; 
v_val_1670_ = lean_ctor_get(v_fst_1667_, 0);
lean_inc(v_val_1670_);
lean_dec_ref_known(v_fst_1667_, 1);
v_tag_1671_ = 0;
struct lean_results_1 _res = {v_val_1670_, v_tag_1671_};
return _res;
}
else
{
uint8_t v_tag_1668_; lean_object* v___x_1669_; 
v_tag_1668_ = 0;
v___x_1669_ = lean_box(v___x_1651_);
struct lean_results_1 _res = {v___x_1669_, v_tag_1668_};
return _res;
}
}
else
{
uint8_t v_tag_1672_; 
v_tag_1672_ = 1;
struct lean_results_1 _res = {v___y_1665_, v_tag_1672_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Structure_0__Lean_Meta_etaStruct_x3f_sameParams___lam__0___boxed(lean_object* v___x_1673_, lean_object* v_params2_1674_, lean_object* v___x_1675_, lean_object* v_params1_1676_, lean_object* v___x_1677_, lean_object* v___y_1678_, lean_object* v___y_1679_, lean_object* v___y_1680_, lean_object* v___y_1681_, lean_object* v___y_1682_){
_start:
{
uint8_t v___x_1360__boxed_1683_; uint8_t v___x_1362__boxed_1684_; lean_object* v_res_1685_; 
v___x_1360__boxed_1683_ = lean_unbox(v___x_1673_);
v___x_1362__boxed_1684_ = lean_unbox(v___x_1677_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Structure_0__Lean_Meta_etaStruct_x3f_sameParams___lam__0(v___x_1360__boxed_1683_, v_params2_1674_, v___x_1675_, v_params1_1676_, v___x_1362__boxed_1684_, v___y_1678_, v___y_1679_, v___y_1680_, v___y_1681_);
v_res_1685_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1685_, 0, _res.v0);
}
lean_dec(v___y_1681_);
lean_dec_ref(v___y_1680_);
lean_dec(v___y_1679_);
lean_dec_ref(v___y_1678_);
lean_dec_ref(v_params1_1676_);
return v_res_1685_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Structure_0__Lean_Meta_etaStruct_x3f_sameParams(lean_object* v_params1_1686_, lean_object* v_params2_1687_, lean_object* v_a_1688_, lean_object* v_a_1689_, lean_object* v_a_1690_, lean_object* v_a_1691_){
_start:
{
lean_object* v___x_1693_; lean_object* v___x_1694_; uint8_t v___x_1695_; uint8_t v___x_1696_; lean_object* v___x_1697_; lean_object* v___x_1698_; lean_object* v___y_1699_; uint8_t v___x_1700_; 
v___x_1693_ = lean_array_get_size(v_params1_1686_);
v___x_1694_ = lean_array_get_size(v_params2_1687_);
v___x_1695_ = lean_nat_dec_eq(v___x_1693_, v___x_1694_);
v___x_1696_ = 1;
v___x_1697_ = lean_box(v___x_1695_);
v___x_1698_ = lean_box(v___x_1696_);
v___y_1699_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Structure_0__Lean_Meta_etaStruct_x3f_sameParams___lam__0___boxed), 10, 5);
lean_closure_set(v___y_1699_, 0, v___x_1697_);
lean_closure_set(v___y_1699_, 1, v_params2_1687_);
lean_closure_set(v___y_1699_, 2, v___x_1694_);
lean_closure_set(v___y_1699_, 3, v_params1_1686_);
lean_closure_set(v___y_1699_, 4, v___x_1698_);
v___x_1700_ = 0;
return l_Lean_Meta_withNewMCtxDepth___at___00__private_Lean_Meta_Structure_0__Lean_Meta_etaStruct_x3f_sameParams_spec__1___redArg(v___y_1699_, v___x_1700_, v_a_1688_, v_a_1689_, v_a_1690_, v_a_1691_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Structure_0__Lean_Meta_etaStruct_x3f_sameParams___boxed(lean_object* v_params1_1703_, lean_object* v_params2_1704_, lean_object* v_a_1705_, lean_object* v_a_1706_, lean_object* v_a_1707_, lean_object* v_a_1708_, lean_object* v_a_1709_){
_start:
{
lean_object* v_res_1710_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Structure_0__Lean_Meta_etaStruct_x3f_sameParams(v_params1_1703_, v_params2_1704_, v_a_1705_, v_a_1706_, v_a_1707_, v_a_1708_);
v_res_1710_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1710_, 0, _res.v0);
}
lean_dec(v_a_1708_);
lean_dec_ref(v_a_1707_);
lean_dec(v_a_1706_);
lean_dec_ref(v_a_1705_);
return v_res_1710_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_getProjectionFnInfo_x3f___at___00__private_Lean_Meta_Structure_0__Lean_Meta_etaStruct_x3f_getProjectedExpr_spec__0___redArg(lean_object* v_declName_1711_, lean_object* v___y_1712_){
_start:
{
lean_object* v___x_1714_; lean_object* v_env_1715_; lean_object* v___x_1716_; uint8_t v_tag_1717_; 
v___x_1714_ = lean_st_ref_get(v___y_1712_);
v_env_1715_ = lean_ctor_get(v___x_1714_, 0);
lean_inc_ref(v_env_1715_);
lean_dec(v___x_1714_);
v___x_1716_ = l_Lean_Environment_getProjectionFnInfo_x3f(v_env_1715_, v_declName_1711_);
lean_dec_ref(v_env_1715_);
v_tag_1717_ = 0;
struct lean_results_1 _res = {v___x_1716_, v_tag_1717_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_getProjectionFnInfo_x3f___at___00__private_Lean_Meta_Structure_0__Lean_Meta_etaStruct_x3f_getProjectedExpr_spec__0___redArg___boxed(lean_object* v_declName_1718_, lean_object* v___y_1719_, lean_object* v___y_1720_){
_start:
{
lean_object* v_res_1721_; 
{
struct lean_results_1 _res = l_Lean_getProjectionFnInfo_x3f___at___00__private_Lean_Meta_Structure_0__Lean_Meta_etaStruct_x3f_getProjectedExpr_spec__0___redArg(v_declName_1718_, v___y_1719_);
v_res_1721_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1721_, 0, _res.v0);
}
lean_dec(v___y_1719_);
return v_res_1721_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_getProjectionFnInfo_x3f___at___00__private_Lean_Meta_Structure_0__Lean_Meta_etaStruct_x3f_getProjectedExpr_spec__0(lean_object* v_declName_1722_, lean_object* v___y_1723_, lean_object* v___y_1724_, lean_object* v___y_1725_, lean_object* v___y_1726_){
_start:
{
return l_Lean_getProjectionFnInfo_x3f___at___00__private_Lean_Meta_Structure_0__Lean_Meta_etaStruct_x3f_getProjectedExpr_spec__0___redArg(v_declName_1722_, v___y_1726_);
}
}
LEAN_EXPORT lean_object* l_Lean_getProjectionFnInfo_x3f___at___00__private_Lean_Meta_Structure_0__Lean_Meta_etaStruct_x3f_getProjectedExpr_spec__0___boxed(lean_object* v_declName_1730_, lean_object* v___y_1731_, lean_object* v___y_1732_, lean_object* v___y_1733_, lean_object* v___y_1734_, lean_object* v___y_1735_){
_start:
{
lean_object* v_res_1736_; 
{
struct lean_results_1 _res = l_Lean_getProjectionFnInfo_x3f___at___00__private_Lean_Meta_Structure_0__Lean_Meta_etaStruct_x3f_getProjectedExpr_spec__0(v_declName_1730_, v___y_1731_, v___y_1732_, v___y_1733_, v___y_1734_);
v_res_1736_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1736_, 0, _res.v0);
}
lean_dec(v___y_1734_);
lean_dec_ref(v___y_1733_);
lean_dec(v___y_1732_);
lean_dec_ref(v___y_1731_);
return v_res_1736_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Structure_0__Lean_Meta_etaStruct_x3f_getProjectedExpr(lean_object* v_ctor_1739_, lean_object* v_induct_1740_, lean_object* v_params_1741_, lean_object* v_idx_1742_, lean_object* v_e_1743_, lean_object* v_x_x3f_1744_, lean_object* v_a_1745_, lean_object* v_a_1746_, lean_object* v_a_1747_, lean_object* v_a_1748_){
_start:
{
if (lean_ptr_tag(v_e_1743_) == 11)
{
lean_object* v_typeName_1756_; lean_object* v_idx_1757_; lean_object* v_struct_1758_; lean_object* v___y_1760_; uint8_t v___x_1780_; 
v_typeName_1756_ = lean_ctor_get(v_e_1743_, 0);
v_idx_1757_ = lean_ctor_get(v_e_1743_, 1);
v_struct_1758_ = lean_ctor_get(v_e_1743_, 2);
lean_inc_ref(v_struct_1758_);
v___x_1780_ = lean_nat_dec_eq(v_idx_1757_, v_idx_1742_);
if (v___x_1780_ == 0)
{
lean_dec_ref(v_struct_1758_);
lean_dec_ref_known(v_e_1743_, 3);
lean_dec_ref(v_params_1741_);
goto v___jp_1750_;
}
else
{
uint8_t v___x_1781_; 
v___x_1781_ = lean_name_eq(v_induct_1740_, v_typeName_1756_);
if (v___x_1781_ == 0)
{
lean_dec_ref(v_struct_1758_);
lean_dec_ref_known(v_e_1743_, 3);
lean_dec_ref(v_params_1741_);
goto v___jp_1750_;
}
else
{
if (!lean_is_scalar(v_x_x3f_1744_))
{
lean_object* v_val_1782_; uint8_t v___x_1783_; 
v_val_1782_ = lean_ctor_get(v_x_x3f_1744_, 0);
v___x_1783_ = lean_expr_eqv(v_val_1782_, v_struct_1758_);
if (v___x_1783_ == 0)
{
lean_dec_ref(v_struct_1758_);
lean_dec_ref_known(v_e_1743_, 3);
lean_dec_ref(v_params_1741_);
goto v___jp_1750_;
}
else
{
goto v___jp_1767_;
}
}
else
{
goto v___jp_1767_;
}
}
}
v___jp_1759_:
{
lean_object* v___y_1761_; uint8_t v___y_1762_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Structure_0__Lean_Meta_etaStruct_x3f_sameParams(v_params_1741_, v___y_1760_, v_a_1745_, v_a_1746_, v_a_1747_, v_a_1748_);
v___y_1761_ = _res.v0;
v___y_1762_ = _res.v1;
}
if (v___y_1762_ == 0)
{
uint8_t v___x_1763_; 
v___x_1763_ = lean_unbox(v___y_1761_);
lean_dec(v___y_1761_);
if (v___x_1763_ == 0)
{
lean_dec_ref(v_struct_1758_);
goto v___jp_1750_;
}
else
{
lean_object* v___x_1764_; uint8_t v_tag_1765_; 
v___x_1764_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1764_, 0, v_struct_1758_);
v_tag_1765_ = 0;
struct lean_results_1 _res = {v___x_1764_, v_tag_1765_};
return _res;
}
}
else
{
uint8_t v_tag_1766_; 
lean_dec_ref(v_struct_1758_);
v_tag_1766_ = 1;
struct lean_results_1 _res = {v___y_1761_, v_tag_1766_};
return _res;
}
}
v___jp_1767_:
{
lean_object* v___x_1768_; 
v___x_1768_ = lean_infer_type(v_e_1743_, v_a_1745_, v_a_1746_, v_a_1747_, v_a_1748_);
if (lean_ptr_tag(v___x_1768_) == 0)
{
lean_object* v_a_1769_; lean_object* v___x_1770_; 
v_a_1769_ = lean_ctor_get(v___x_1768_, 0);
lean_inc(v_a_1769_);
lean_dec_ref_known(v___x_1768_, 1);
v___x_1770_ = lean_whnf(v_a_1769_, v_a_1745_, v_a_1746_, v_a_1747_, v_a_1748_);
if (lean_ptr_tag(v___x_1770_) == 0)
{
lean_object* v_a_1771_; uint8_t v___x_1772_; 
v_a_1771_ = lean_ctor_get(v___x_1770_, 0);
lean_inc(v_a_1771_);
lean_dec_ref_known(v___x_1770_, 1);
v___x_1772_ = l_Lean_Expr_isApp(v_a_1771_);
if (v___x_1772_ == 0)
{
lean_object* v___x_1773_; 
lean_dec(v_a_1771_);
v___x_1773_ = ((lean_object*)(l___private_Lean_Meta_Structure_0__Lean_Meta_etaStruct_x3f_getProjectedExpr___closed__0));
v___y_1760_ = v___x_1773_;
goto v___jp_1759_;
}
else
{
lean_object* v___x_1774_; lean_object* v___x_1775_; 
v___x_1774_ = l_Lean_Expr_getAppNumArgs(v_a_1771_);
v___x_1775_ = l___private_Lean_Expr_0__Lean_Expr_getAppArgsAux(v___x_1774_, v_a_1771_);
lean_dec(v_a_1771_);
lean_dec(v___x_1774_);
v___y_1760_ = v___x_1775_;
goto v___jp_1759_;
}
}
else
{
lean_object* v_a_1776_; uint8_t v_tag_1777_; 
lean_dec_ref(v_struct_1758_);
lean_dec_ref(v_params_1741_);
v_a_1776_ = lean_ctor_get(v___x_1770_, 0);
lean_inc(v_a_1776_);
lean_dec_ref_known(v___x_1770_, 1);
v_tag_1777_ = 1;
struct lean_results_1 _res = {v_a_1776_, v_tag_1777_};
return _res;
}
}
else
{
lean_object* v_a_1778_; uint8_t v_tag_1779_; 
lean_dec_ref(v_struct_1758_);
lean_dec_ref(v_params_1741_);
v_a_1778_ = lean_ctor_get(v___x_1768_, 0);
lean_inc(v_a_1778_);
lean_dec_ref_known(v___x_1768_, 1);
v_tag_1779_ = 1;
struct lean_results_1 _res = {v_a_1778_, v_tag_1779_};
return _res;
}
}
}
else
{
lean_object* v___x_1784_; 
v___x_1784_ = l_Lean_Expr_getAppFn(v_e_1743_);
if (lean_ptr_tag(v___x_1784_) == 4)
{
lean_object* v_declName_1785_; lean_object* v___y_1786_; uint8_t v___y_1787_; 
v_declName_1785_ = lean_ctor_get(v___x_1784_, 0);
lean_inc(v_declName_1785_);
lean_dec_ref_known(v___x_1784_, 2);
{
struct lean_results_1 _res = l_Lean_getProjectionFnInfo_x3f___at___00__private_Lean_Meta_Structure_0__Lean_Meta_etaStruct_x3f_getProjectedExpr_spec__0___redArg(v_declName_1785_, v_a_1748_);
v___y_1786_ = _res.v0;
v___y_1787_ = _res.v1;
}
if (lean_obj_tag(v___y_1786_) == 1)
{
lean_object* v_val_1788_; lean_object* v___x_1790_; uint8_t v_isShared_1791_; uint8_t v_isSharedCheck_1820_; 
v_val_1788_ = lean_ctor_get(v___y_1786_, 0);
v_isSharedCheck_1820_ = !lean_is_exclusive(v___y_1786_);
if (v_isSharedCheck_1820_ == 0)
{
v___x_1790_ = v___y_1786_;
v_isShared_1791_ = v_isSharedCheck_1820_;
goto v_resetjp_1789_;
}
else
{
lean_inc(v_val_1788_);
lean_dec(v___y_1786_);
v___x_1790_ = lean_box(0);
v_isShared_1791_ = v_isSharedCheck_1820_;
goto v_resetjp_1789_;
}
v_resetjp_1789_:
{
lean_object* v_ctorName_1792_; lean_object* v_numParams_1793_; lean_object* v_i_1794_; uint8_t v___x_1795_; 
v_ctorName_1792_ = lean_ctor_get(v_val_1788_, 0);
lean_inc(v_ctorName_1792_);
v_numParams_1793_ = lean_ctor_get(v_val_1788_, 1);
lean_inc(v_numParams_1793_);
v_i_1794_ = lean_ctor_get(v_val_1788_, 2);
lean_inc(v_i_1794_);
lean_dec(v_val_1788_);
v___x_1795_ = lean_name_eq(v_ctorName_1792_, v_ctor_1739_);
lean_dec(v_ctorName_1792_);
if (v___x_1795_ == 0)
{
lean_dec(v_i_1794_);
lean_dec(v_numParams_1793_);
lean_del_object(v___x_1790_);
lean_dec_ref(v_e_1743_);
lean_dec_ref(v_params_1741_);
goto v___jp_1753_;
}
else
{
uint8_t v___x_1796_; 
v___x_1796_ = lean_nat_dec_eq(v_i_1794_, v_idx_1742_);
lean_dec(v_i_1794_);
if (v___x_1796_ == 0)
{
lean_dec(v_numParams_1793_);
lean_del_object(v___x_1790_);
lean_dec_ref(v_e_1743_);
lean_dec_ref(v_params_1741_);
goto v___jp_1753_;
}
else
{
lean_object* v___x_1797_; lean_object* v___x_1798_; lean_object* v___x_1799_; uint8_t v___x_1800_; 
v___x_1797_ = l_Lean_Expr_getAppNumArgs(v_e_1743_);
v___x_1798_ = lean_unsigned_to_nat(1u);
v___x_1799_ = lean_nat_add(v_numParams_1793_, v___x_1798_);
lean_dec(v_numParams_1793_);
v___x_1800_ = lean_nat_dec_eq(v___x_1797_, v___x_1799_);
lean_dec(v___x_1799_);
lean_dec(v___x_1797_);
if (v___x_1800_ == 0)
{
lean_del_object(v___x_1790_);
lean_dec_ref(v_e_1743_);
lean_dec_ref(v_params_1741_);
goto v___jp_1753_;
}
else
{
lean_object* v___x_1801_; lean_object* v___y_1803_; 
v___x_1801_ = l_Lean_Expr_appArg_x21(v_e_1743_);
if (!lean_is_scalar(v_x_x3f_1744_))
{
lean_object* v_val_1818_; uint8_t v___x_1819_; 
v_val_1818_ = lean_ctor_get(v_x_x3f_1744_, 0);
v___x_1819_ = lean_expr_eqv(v_val_1818_, v___x_1801_);
if (v___x_1819_ == 0)
{
lean_dec_ref(v___x_1801_);
lean_del_object(v___x_1790_);
lean_dec_ref(v_e_1743_);
lean_dec_ref(v_params_1741_);
goto v___jp_1753_;
}
else
{
goto v___jp_1812_;
}
}
else
{
goto v___jp_1812_;
}
v___jp_1802_:
{
lean_object* v___y_1804_; uint8_t v___y_1805_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Structure_0__Lean_Meta_etaStruct_x3f_sameParams(v_params_1741_, v___y_1803_, v_a_1745_, v_a_1746_, v_a_1747_, v_a_1748_);
v___y_1804_ = _res.v0;
v___y_1805_ = _res.v1;
}
if (v___y_1805_ == 0)
{
uint8_t v___x_1806_; 
v___x_1806_ = lean_unbox(v___y_1804_);
lean_dec(v___y_1804_);
if (v___x_1806_ == 0)
{
lean_dec_ref(v___x_1801_);
lean_del_object(v___x_1790_);
goto v___jp_1753_;
}
else
{
lean_object* v___x_1808_; 
if (v_isShared_1791_ == 0)
{
lean_ctor_set(v___x_1790_, 0, v___x_1801_);
v___x_1808_ = v___x_1790_;
goto v_reusejp_1807_;
}
else
{
lean_object* v_reuseFailAlloc_1810_; 
v_reuseFailAlloc_1810_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1810_, 0, v___x_1801_);
v___x_1808_ = v_reuseFailAlloc_1810_;
goto v_reusejp_1807_;
}
v_reusejp_1807_:
{
uint8_t v_tag_1809_; 
v_tag_1809_ = 0;
struct lean_results_1 _res = {v___x_1808_, v_tag_1809_};
return _res;
}
}
}
else
{
uint8_t v_tag_1811_; 
lean_dec_ref(v___x_1801_);
lean_del_object(v___x_1790_);
v_tag_1811_ = 1;
struct lean_results_1 _res = {v___y_1804_, v_tag_1811_};
return _res;
}
}
v___jp_1812_:
{
lean_object* v___x_1813_; uint8_t v___x_1814_; 
v___x_1813_ = l_Lean_Expr_appFn_x21(v_e_1743_);
lean_dec_ref(v_e_1743_);
v___x_1814_ = l_Lean_Expr_isApp(v___x_1813_);
if (v___x_1814_ == 0)
{
lean_object* v___x_1815_; 
lean_dec_ref(v___x_1813_);
v___x_1815_ = ((lean_object*)(l___private_Lean_Meta_Structure_0__Lean_Meta_etaStruct_x3f_getProjectedExpr___closed__0));
v___y_1803_ = v___x_1815_;
goto v___jp_1802_;
}
else
{
lean_object* v___x_1816_; lean_object* v___x_1817_; 
v___x_1816_ = l_Lean_Expr_getAppNumArgs(v___x_1813_);
v___x_1817_ = l___private_Lean_Expr_0__Lean_Expr_getAppArgsAux(v___x_1816_, v___x_1813_);
lean_dec_ref(v___x_1813_);
lean_dec(v___x_1816_);
v___y_1803_ = v___x_1817_;
goto v___jp_1802_;
}
}
}
}
}
}
}
else
{
lean_dec(v___y_1786_);
lean_dec_ref(v_e_1743_);
lean_dec_ref(v_params_1741_);
goto v___jp_1753_;
}
}
else
{
lean_dec_ref(v___x_1784_);
lean_dec_ref(v_e_1743_);
lean_dec_ref(v_params_1741_);
goto v___jp_1753_;
}
}
v___jp_1750_:
{
lean_object* v___x_1751_; uint8_t v_tag_1752_; 
v___x_1751_ = lean_box(0);
v_tag_1752_ = 0;
struct lean_results_1 _res = {v___x_1751_, v_tag_1752_};
return _res;
}
v___jp_1753_:
{
lean_object* v___x_1754_; uint8_t v_tag_1755_; 
v___x_1754_ = lean_box(0);
v_tag_1755_ = 0;
struct lean_results_1 _res = {v___x_1754_, v_tag_1755_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Structure_0__Lean_Meta_etaStruct_x3f_getProjectedExpr___boxed(lean_object* v_ctor_1821_, lean_object* v_induct_1822_, lean_object* v_params_1823_, lean_object* v_idx_1824_, lean_object* v_e_1825_, lean_object* v_x_x3f_1826_, lean_object* v_a_1827_, lean_object* v_a_1828_, lean_object* v_a_1829_, lean_object* v_a_1830_, lean_object* v_a_1831_){
_start:
{
lean_object* v_res_1832_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Structure_0__Lean_Meta_etaStruct_x3f_getProjectedExpr(v_ctor_1821_, v_induct_1822_, v_params_1823_, v_idx_1824_, v_e_1825_, v_x_x3f_1826_, v_a_1827_, v_a_1828_, v_a_1829_, v_a_1830_);
v_res_1832_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1832_, 0, _res.v0);
}
lean_dec(v_a_1830_);
lean_dec_ref(v_a_1829_);
lean_dec(v_a_1828_);
lean_dec_ref(v_a_1827_);
lean_dec(v_x_x3f_1826_);
lean_dec(v_idx_1824_);
lean_dec(v_induct_1822_);
lean_dec(v_ctor_1821_);
return v_res_1832_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_isCtor_x3f___at___00Lean_Meta_etaStruct_x3f_spec__0(lean_object* v_constName_1833_, lean_object* v___y_1834_, lean_object* v___y_1835_, lean_object* v___y_1836_, lean_object* v___y_1837_){
_start:
{
lean_object* v___x_1839_; lean_object* v_env_1843_; uint8_t v___x_1844_; lean_object* v___x_1845_; 
v___x_1839_ = lean_st_ref_get(v___y_1837_);
v_env_1843_ = lean_ctor_get(v___x_1839_, 0);
lean_inc_ref(v_env_1843_);
lean_dec(v___x_1839_);
v___x_1844_ = 0;
v___x_1845_ = l_Lean_Environment_findAsync_x3f(v_env_1843_, v_constName_1833_, v___x_1844_);
lean_dec_ref(v_env_1843_);
if (lean_obj_tag(v___x_1845_) == 1)
{
lean_object* v_val_1846_; lean_object* v___x_1848_; uint8_t v_isShared_1849_; uint8_t v_isSharedCheck_1860_; 
v_val_1846_ = lean_ctor_get(v___x_1845_, 0);
v_isSharedCheck_1860_ = !lean_is_exclusive(v___x_1845_);
if (v_isSharedCheck_1860_ == 0)
{
v___x_1848_ = v___x_1845_;
v_isShared_1849_ = v_isSharedCheck_1860_;
goto v_resetjp_1847_;
}
else
{
lean_inc(v_val_1846_);
lean_dec(v___x_1845_);
v___x_1848_ = lean_box(0);
v_isShared_1849_ = v_isSharedCheck_1860_;
goto v_resetjp_1847_;
}
v_resetjp_1847_:
{
uint8_t v_kind_1850_; 
v_kind_1850_ = lean_ctor_get_uint8(v_val_1846_, sizeof(void*)*3);
if (v_kind_1850_ == 6)
{
lean_object* v___x_1851_; 
v___x_1851_ = l_Lean_AsyncConstantInfo_toConstantInfo(v_val_1846_);
if (lean_ptr_tag(v___x_1851_) == 6)
{
lean_object* v_val_1852_; lean_object* v___x_1854_; 
v_val_1852_ = lean_ctor_get(v___x_1851_, 0);
lean_inc_ref(v_val_1852_);
lean_dec_ref_known(v___x_1851_, 1);
if (v_isShared_1849_ == 0)
{
lean_ctor_set(v___x_1848_, 0, v_val_1852_);
v___x_1854_ = v___x_1848_;
goto v_reusejp_1853_;
}
else
{
lean_object* v_reuseFailAlloc_1856_; 
v_reuseFailAlloc_1856_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1856_, 0, v_val_1852_);
v___x_1854_ = v_reuseFailAlloc_1856_;
goto v_reusejp_1853_;
}
v_reusejp_1853_:
{
uint8_t v_tag_1855_; 
v_tag_1855_ = 0;
struct lean_results_1 _res = {v___x_1854_, v_tag_1855_};
return _res;
}
}
else
{
lean_object* v___x_1857_; 
lean_dec_ref(v___x_1851_);
lean_del_object(v___x_1848_);
v___x_1857_ = lean_obj_once(&l_Lean_getConstInfoCtor___at___00Lean_Meta_mkProjections_spec__1___closed__5, &l_Lean_getConstInfoCtor___at___00Lean_Meta_mkProjections_spec__1___closed__5_once, _init_l_Lean_getConstInfoCtor___at___00Lean_Meta_mkProjections_spec__1___closed__5);
return l_panic___at___00Lean_getConstInfoCtor___at___00Lean_Meta_mkProjections_spec__1_spec__1(v___x_1857_, v___y_1834_, v___y_1835_, v___y_1836_, v___y_1837_);
}
}
else
{
lean_del_object(v___x_1848_);
lean_dec(v_val_1846_);
goto v___jp_1840_;
}
}
}
else
{
lean_dec(v___x_1845_);
goto v___jp_1840_;
}
v___jp_1840_:
{
lean_object* v___x_1841_; uint8_t v_tag_1842_; 
v___x_1841_ = lean_box(0);
v_tag_1842_ = 0;
struct lean_results_1 _res = {v___x_1841_, v_tag_1842_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_isCtor_x3f___at___00Lean_Meta_etaStruct_x3f_spec__0___boxed(lean_object* v_constName_1861_, lean_object* v___y_1862_, lean_object* v___y_1863_, lean_object* v___y_1864_, lean_object* v___y_1865_, lean_object* v___y_1866_){
_start:
{
lean_object* v_res_1867_; 
{
struct lean_results_1 _res = l_Lean_isCtor_x3f___at___00Lean_Meta_etaStruct_x3f_spec__0(v_constName_1861_, v___y_1862_, v___y_1863_, v___y_1864_, v___y_1865_);
v_res_1867_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1867_, 0, _res.v0);
}
lean_dec(v___y_1865_);
lean_dec_ref(v___y_1864_);
lean_dec(v___y_1863_);
lean_dec_ref(v___y_1862_);
lean_dec(v_constName_1861_);
return v_res_1867_;
}
}
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_etaStruct_x3f_spec__1___redArg(lean_object* v_upperBound_1876_, lean_object* v___x_1877_, lean_object* v___y_1878_, lean_object* v_declName_1879_, lean_object* v___x_1880_, lean_object* v___x_1881_, lean_object* v_a_1882_, lean_object* v_val_1883_, lean_object* v_a_1884_, lean_object* v_b_1885_, lean_object* v___y_1886_, lean_object* v___y_1887_, lean_object* v___y_1888_, lean_object* v___y_1889_){
_start:
{
uint8_t v___x_1891_; 
v___x_1891_ = lean_nat_dec_lt(v_a_1884_, v_upperBound_1876_);
if (v___x_1891_ == 0)
{
uint8_t v_tag_1892_; 
lean_dec(v_a_1884_);
lean_dec_ref(v___x_1881_);
v_tag_1892_ = 0;
struct lean_results_1 _res = {v_b_1885_, v_tag_1892_};
return _res;
}
else
{
lean_object* v___x_1893_; lean_object* v___x_1894_; lean_object* v___x_1895_; lean_object* v___x_1896_; lean_object* v___y_1897_; uint8_t v___y_1898_; 
lean_dec_ref(v_b_1885_);
v___x_1893_ = l_Lean_instInhabitedExpr;
v___x_1894_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_etaStruct_x3f_spec__1___redArg___closed__0));
v___x_1895_ = lean_nat_add(v___x_1877_, v_a_1884_);
v___x_1896_ = lean_array_get_borrowed(v___x_1893_, v___y_1878_, v___x_1895_);
lean_dec(v___x_1895_);
lean_inc(v___x_1896_);
lean_inc_ref(v___x_1881_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Structure_0__Lean_Meta_etaStruct_x3f_getProjectedExpr(v_declName_1879_, v___x_1880_, v___x_1881_, v_a_1884_, v___x_1896_, v_a_1882_, v___y_1886_, v___y_1887_, v___y_1888_, v___y_1889_);
v___y_1897_ = _res.v0;
v___y_1898_ = _res.v1;
}
if (v___y_1898_ == 0)
{
if (lean_obj_tag(v___y_1897_) == 1)
{
lean_object* v_val_1899_; uint8_t v___x_1900_; 
v_val_1899_ = lean_ctor_get(v___y_1897_, 0);
lean_inc(v_val_1899_);
lean_dec_ref_known(v___y_1897_, 1);
v___x_1900_ = lean_expr_eqv(v_val_1899_, v_val_1883_);
lean_dec(v_val_1899_);
if (v___x_1900_ == 0)
{
lean_object* v___x_1901_; uint8_t v_tag_1902_; 
lean_dec(v_a_1884_);
lean_dec_ref(v___x_1881_);
v___x_1901_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_etaStruct_x3f_spec__1___redArg___closed__2));
v_tag_1902_ = 0;
struct lean_results_1 _res = {v___x_1901_, v_tag_1902_};
return _res;
}
else
{
lean_object* v___x_1903_; lean_object* v___x_1904_; 
v___x_1903_ = lean_unsigned_to_nat(1u);
v___x_1904_ = lean_nat_add(v_a_1884_, v___x_1903_);
lean_dec(v_a_1884_);
v_a_1884_ = v___x_1904_;
v_b_1885_ = v___x_1894_;
goto _start;
}
}
else
{
lean_object* v___x_1907_; uint8_t v_tag_1908_; 
lean_dec(v___y_1897_);
lean_dec(v_a_1884_);
lean_dec_ref(v___x_1881_);
v___x_1907_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_etaStruct_x3f_spec__1___redArg___closed__2));
v_tag_1908_ = 0;
struct lean_results_1 _res = {v___x_1907_, v_tag_1908_};
return _res;
}
}
else
{
uint8_t v_tag_1909_; 
lean_dec(v_a_1884_);
lean_dec_ref(v___x_1881_);
v_tag_1909_ = 1;
struct lean_results_1 _res = {v___y_1897_, v_tag_1909_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_etaStruct_x3f_spec__1___redArg___boxed(lean_object* v_upperBound_1910_, lean_object* v___x_1911_, lean_object* v___y_1912_, lean_object* v_declName_1913_, lean_object* v___x_1914_, lean_object* v___x_1915_, lean_object* v_a_1916_, lean_object* v_val_1917_, lean_object* v_a_1918_, lean_object* v_b_1919_, lean_object* v___y_1920_, lean_object* v___y_1921_, lean_object* v___y_1922_, lean_object* v___y_1923_, lean_object* v___y_1924_){
_start:
{
lean_object* v_res_1925_; 
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_etaStruct_x3f_spec__1___redArg(v_upperBound_1910_, v___x_1911_, v___y_1912_, v_declName_1913_, v___x_1914_, v___x_1915_, v_a_1916_, v_val_1917_, v_a_1918_, v_b_1919_, v___y_1920_, v___y_1921_, v___y_1922_, v___y_1923_);
v_res_1925_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1925_, 0, _res.v0);
}
lean_dec(v___y_1923_);
lean_dec_ref(v___y_1922_);
lean_dec(v___y_1921_);
lean_dec_ref(v___y_1920_);
lean_dec_ref(v_val_1917_);
lean_dec(v_a_1916_);
lean_dec(v___x_1914_);
lean_dec(v_declName_1913_);
lean_dec_ref(v___y_1912_);
lean_dec(v___x_1911_);
lean_dec(v_upperBound_1910_);
return v_res_1925_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_etaStruct_x3f(lean_object* v_e_1926_, lean_object* v_p_1927_, lean_object* v_a_1928_, lean_object* v_a_1929_, lean_object* v_a_1930_, lean_object* v_a_1931_){
_start:
{
lean_object* v___x_1933_; 
v___x_1933_ = l_Lean_Expr_getAppFn(v_e_1926_);
if (lean_ptr_tag(v___x_1933_) == 4)
{
lean_object* v_declName_1934_; lean_object* v___x_1935_; lean_object* v___y_1936_; uint8_t v___y_1937_; 
v_declName_1934_ = lean_ctor_get(v___x_1933_, 0);
lean_inc(v_declName_1934_);
lean_dec_ref_known(v___x_1933_, 2);
v___x_1935_ = l_Lean_instInhabitedExpr;
{
struct lean_results_1 _res = l_Lean_isCtor_x3f___at___00Lean_Meta_etaStruct_x3f_spec__0(v_declName_1934_, v_a_1928_, v_a_1929_, v_a_1930_, v_a_1931_);
v___y_1936_ = _res.v0;
v___y_1937_ = _res.v1;
}
if (v___y_1937_ == 0)
{
if (lean_obj_tag(v___y_1936_) == 1)
{
lean_object* v_val_1941_; lean_object* v_induct_1942_; lean_object* v_numParams_1943_; lean_object* v_numFields_1944_; lean_object* v___x_1945_; uint8_t v___x_1946_; 
v_val_1941_ = lean_ctor_get(v___y_1936_, 0);
lean_inc(v_val_1941_);
lean_dec_ref_known(v___y_1936_, 1);
v_induct_1942_ = lean_ctor_get(v_val_1941_, 1);
lean_inc_n(v_induct_1942_, 2);
v_numParams_1943_ = lean_ctor_get(v_val_1941_, 3);
lean_inc(v_numParams_1943_);
v_numFields_1944_ = lean_ctor_get(v_val_1941_, 4);
lean_inc(v_numFields_1944_);
lean_dec(v_val_1941_);
v___x_1945_ = lean_apply_1(v_p_1927_, v_induct_1942_);
v___x_1946_ = lean_unbox(v___x_1945_);
if (v___x_1946_ == 0)
{
lean_object* v___x_1947_; uint8_t v_tag_1948_; 
lean_dec(v_numFields_1944_);
lean_dec(v_numParams_1943_);
lean_dec(v_induct_1942_);
lean_dec(v_declName_1934_);
v___x_1947_ = lean_box(0);
v_tag_1948_ = 0;
struct lean_results_1 _res = {v___x_1947_, v_tag_1948_};
return _res;
}
else
{
lean_object* v___x_1949_; lean_object* v___y_1951_; uint8_t v___x_1968_; 
v___x_1949_ = lean_unsigned_to_nat(0u);
v___x_1968_ = lean_nat_dec_lt(v___x_1949_, v_numFields_1944_);
if (v___x_1968_ == 0)
{
lean_dec(v_numFields_1944_);
lean_dec(v_numParams_1943_);
lean_dec(v_induct_1942_);
lean_dec(v_declName_1934_);
goto v___jp_1938_;
}
else
{
lean_object* v___x_1969_; lean_object* v___x_1970_; uint8_t v___x_1971_; 
v___x_1969_ = l_Lean_Expr_getAppNumArgs(v_e_1926_);
v___x_1970_ = lean_nat_add(v_numParams_1943_, v_numFields_1944_);
v___x_1971_ = lean_nat_dec_eq(v___x_1969_, v___x_1970_);
lean_dec(v___x_1970_);
if (v___x_1971_ == 0)
{
lean_dec(v___x_1969_);
lean_dec(v_numFields_1944_);
lean_dec(v_numParams_1943_);
lean_dec(v_induct_1942_);
lean_dec(v_declName_1934_);
goto v___jp_1938_;
}
else
{
uint8_t v___x_1972_; 
v___x_1972_ = l_Lean_Expr_isApp(v_e_1926_);
if (v___x_1972_ == 0)
{
lean_object* v___x_1973_; 
lean_dec(v___x_1969_);
v___x_1973_ = ((lean_object*)(l___private_Lean_Meta_Structure_0__Lean_Meta_etaStruct_x3f_getProjectedExpr___closed__0));
v___y_1951_ = v___x_1973_;
goto v___jp_1950_;
}
else
{
lean_object* v___x_1974_; 
v___x_1974_ = l___private_Lean_Expr_0__Lean_Expr_getAppArgsAux(v___x_1969_, v_e_1926_);
lean_dec(v___x_1969_);
v___y_1951_ = v___x_1974_;
goto v___jp_1950_;
}
}
}
v___jp_1950_:
{
lean_object* v___x_1952_; lean_object* v___x_1953_; lean_object* v___x_1954_; lean_object* v___y_1955_; uint8_t v___y_1956_; 
lean_inc(v_numParams_1943_);
v___x_1952_ = l_Array_extract___redArg(v___y_1951_, v___x_1949_, v_numParams_1943_);
v___x_1953_ = lean_array_get_borrowed(v___x_1935_, v___y_1951_, v_numParams_1943_);
v___x_1954_ = lean_box(0);
lean_inc(v___x_1953_);
lean_inc_ref(v___x_1952_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Structure_0__Lean_Meta_etaStruct_x3f_getProjectedExpr(v_declName_1934_, v_induct_1942_, v___x_1952_, v___x_1949_, v___x_1953_, v___x_1954_, v_a_1928_, v_a_1929_, v_a_1930_, v_a_1931_);
v___y_1955_ = _res.v0;
v___y_1956_ = _res.v1;
}
if (v___y_1956_ == 0)
{
if (lean_obj_tag(v___y_1955_) == 1)
{
lean_object* v_val_1957_; lean_object* v___x_1958_; lean_object* v___x_1959_; lean_object* v___y_1960_; uint8_t v___y_1961_; 
v_val_1957_ = lean_ctor_get(v___y_1955_, 0);
v___x_1958_ = lean_unsigned_to_nat(1u);
v___x_1959_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_etaStruct_x3f_spec__1___redArg___closed__0));
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_etaStruct_x3f_spec__1___redArg(v_numFields_1944_, v_numParams_1943_, v___y_1951_, v_declName_1934_, v_induct_1942_, v___x_1952_, v___y_1955_, v_val_1957_, v___x_1958_, v___x_1959_, v_a_1928_, v_a_1929_, v_a_1930_, v_a_1931_);
v___y_1960_ = _res.v0;
v___y_1961_ = _res.v1;
}
lean_dec(v_induct_1942_);
lean_dec(v_declName_1934_);
lean_dec_ref(v___y_1951_);
lean_dec(v_numParams_1943_);
lean_dec(v_numFields_1944_);
if (v___y_1961_ == 0)
{
lean_object* v_fst_1962_; 
v_fst_1962_ = lean_ctor_get(v___y_1960_, 0);
lean_inc(v_fst_1962_);
lean_dec(v___y_1960_);
if (!lean_is_scalar(v_fst_1962_))
{
lean_object* v_val_1964_; uint8_t v_tag_1965_; 
lean_dec_ref_known(v___y_1955_, 1);
v_val_1964_ = lean_ctor_get(v_fst_1962_, 0);
lean_inc(v_val_1964_);
lean_dec_ref_known(v_fst_1962_, 1);
v_tag_1965_ = 0;
struct lean_results_1 _res = {v_val_1964_, v_tag_1965_};
return _res;
}
else
{
uint8_t v_tag_1963_; 
v_tag_1963_ = 0;
struct lean_results_1 _res = {v___y_1955_, v_tag_1963_};
return _res;
}
}
else
{
uint8_t v_tag_1966_; 
lean_dec_ref_known(v___y_1955_, 1);
v_tag_1966_ = 1;
struct lean_results_1 _res = {v___y_1960_, v_tag_1966_};
return _res;
}
}
else
{
uint8_t v_tag_1967_; 
lean_dec(v___y_1955_);
lean_dec_ref(v___x_1952_);
lean_dec_ref(v___y_1951_);
lean_dec(v_numFields_1944_);
lean_dec(v_numParams_1943_);
lean_dec(v_induct_1942_);
lean_dec(v_declName_1934_);
v_tag_1967_ = 0;
struct lean_results_1 _res = {v___x_1954_, v_tag_1967_};
return _res;
}
}
else
{
lean_dec_ref(v___x_1952_);
lean_dec_ref(v___y_1951_);
lean_dec(v_numFields_1944_);
lean_dec(v_numParams_1943_);
lean_dec(v_induct_1942_);
lean_dec(v_declName_1934_);
struct lean_results_1 _res = {v___y_1955_, v___y_1956_};
return _res;
}
}
}
}
else
{
lean_object* v___x_1975_; uint8_t v_tag_1976_; 
lean_dec(v___y_1936_);
lean_dec(v_declName_1934_);
lean_dec_ref(v_p_1927_);
v___x_1975_ = lean_box(0);
v_tag_1976_ = 0;
struct lean_results_1 _res = {v___x_1975_, v_tag_1976_};
return _res;
}
v___jp_1938_:
{
lean_object* v___x_1939_; uint8_t v_tag_1940_; 
v___x_1939_ = lean_box(0);
v_tag_1940_ = 0;
struct lean_results_1 _res = {v___x_1939_, v_tag_1940_};
return _res;
}
}
else
{
uint8_t v_tag_1977_; 
lean_dec(v_declName_1934_);
lean_dec_ref(v_p_1927_);
v_tag_1977_ = 1;
struct lean_results_1 _res = {v___y_1936_, v_tag_1977_};
return _res;
}
}
else
{
lean_object* v___x_1978_; uint8_t v_tag_1979_; 
lean_dec_ref(v___x_1933_);
lean_dec_ref(v_p_1927_);
v___x_1978_ = lean_box(0);
v_tag_1979_ = 0;
struct lean_results_1 _res = {v___x_1978_, v_tag_1979_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_etaStruct_x3f___boxed(lean_object* v_e_1980_, lean_object* v_p_1981_, lean_object* v_a_1982_, lean_object* v_a_1983_, lean_object* v_a_1984_, lean_object* v_a_1985_, lean_object* v_a_1986_){
_start:
{
lean_object* v_res_1987_; 
{
struct lean_results_1 _res = l_Lean_Meta_etaStruct_x3f(v_e_1980_, v_p_1981_, v_a_1982_, v_a_1983_, v_a_1984_, v_a_1985_);
v_res_1987_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1987_, 0, _res.v0);
}
lean_dec(v_a_1985_);
lean_dec_ref(v_a_1984_);
lean_dec(v_a_1983_);
lean_dec_ref(v_a_1982_);
lean_dec_ref(v_e_1980_);
return v_res_1987_;
}
}
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_etaStruct_x3f_spec__1(lean_object* v_upperBound_1988_, lean_object* v___x_1989_, lean_object* v___y_1990_, lean_object* v_declName_1991_, lean_object* v___x_1992_, lean_object* v___x_1993_, lean_object* v_a_1994_, lean_object* v_val_1995_, lean_object* v_inst_1996_, lean_object* v_R_1997_, lean_object* v_a_1998_, lean_object* v_b_1999_, lean_object* v_c_2000_, lean_object* v___y_2001_, lean_object* v___y_2002_, lean_object* v___y_2003_, lean_object* v___y_2004_){
_start:
{
return l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_etaStruct_x3f_spec__1___redArg(v_upperBound_1988_, v___x_1989_, v___y_1990_, v_declName_1991_, v___x_1992_, v___x_1993_, v_a_1994_, v_val_1995_, v_a_1998_, v_b_1999_, v___y_2001_, v___y_2002_, v___y_2003_, v___y_2004_);
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_etaStruct_x3f_spec__1___boxed(lean_object** _args){
lean_object* v_upperBound_2008_ = _args[0];
lean_object* v___x_2009_ = _args[1];
lean_object* v___y_2010_ = _args[2];
lean_object* v_declName_2011_ = _args[3];
lean_object* v___x_2012_ = _args[4];
lean_object* v___x_2013_ = _args[5];
lean_object* v_a_2014_ = _args[6];
lean_object* v_val_2015_ = _args[7];
lean_object* v_inst_2016_ = _args[8];
lean_object* v_R_2017_ = _args[9];
lean_object* v_a_2018_ = _args[10];
lean_object* v_b_2019_ = _args[11];
lean_object* v_c_2020_ = _args[12];
lean_object* v___y_2021_ = _args[13];
lean_object* v___y_2022_ = _args[14];
lean_object* v___y_2023_ = _args[15];
lean_object* v___y_2024_ = _args[16];
lean_object* v___y_2025_ = _args[17];
_start:
{
lean_object* v_res_2026_; 
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_etaStruct_x3f_spec__1(v_upperBound_2008_, v___x_2009_, v___y_2010_, v_declName_2011_, v___x_2012_, v___x_2013_, v_a_2014_, v_val_2015_, v_inst_2016_, v_R_2017_, v_a_2018_, v_b_2019_, v_c_2020_, v___y_2021_, v___y_2022_, v___y_2023_, v___y_2024_);
v_res_2026_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2026_, 0, _res.v0);
}
lean_dec(v___y_2024_);
lean_dec_ref(v___y_2023_);
lean_dec(v___y_2022_);
lean_dec_ref(v___y_2021_);
lean_dec_ref(v_val_2015_);
lean_dec(v_a_2014_);
lean_dec(v___x_2012_);
lean_dec(v_declName_2011_);
lean_dec_ref(v___y_2010_);
lean_dec(v___x_2009_);
lean_dec(v_upperBound_2008_);
return v_res_2026_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_instantiateMVars___at___00Lean_Meta_etaStructReduce_spec__0___redArg(lean_object* v_e_2027_, lean_object* v___y_2028_){
_start:
{
uint8_t v___x_2030_; 
v___x_2030_ = l_Lean_Expr_hasMVar(v_e_2027_);
if (v___x_2030_ == 0)
{
uint8_t v_tag_2031_; 
v_tag_2031_ = 0;
struct lean_results_1 _res = {v_e_2027_, v_tag_2031_};
return _res;
}
else
{
lean_object* v___x_2032_; lean_object* v_mctx_2033_; lean_object* v___x_2034_; lean_object* v_fst_2035_; lean_object* v_snd_2036_; lean_object* v___x_2037_; lean_object* v_cache_2038_; lean_object* v_zetaDeltaFVarIds_2039_; lean_object* v_postponed_2040_; lean_object* v_diag_2041_; lean_object* v___x_2043_; uint8_t v_isShared_2044_; uint8_t v_isSharedCheck_2050_; 
v___x_2032_ = lean_st_ref_get(v___y_2028_);
v_mctx_2033_ = lean_ctor_get(v___x_2032_, 0);
lean_inc_ref(v_mctx_2033_);
lean_dec(v___x_2032_);
v___x_2034_ = l_Lean_instantiateExprMVars___at___00Lean_instantiateMVarsCore_spec__0(v_e_2027_, v_mctx_2033_);
v_fst_2035_ = lean_ctor_get(v___x_2034_, 0);
lean_inc(v_fst_2035_);
v_snd_2036_ = lean_ctor_get(v___x_2034_, 1);
lean_inc(v_snd_2036_);
lean_dec_ref(v___x_2034_);
v___x_2037_ = lean_st_ref_take(v___y_2028_);
v_cache_2038_ = lean_ctor_get(v___x_2037_, 1);
v_zetaDeltaFVarIds_2039_ = lean_ctor_get(v___x_2037_, 2);
v_postponed_2040_ = lean_ctor_get(v___x_2037_, 3);
v_diag_2041_ = lean_ctor_get(v___x_2037_, 4);
v_isSharedCheck_2050_ = !lean_is_exclusive(v___x_2037_);
if (v_isSharedCheck_2050_ == 0)
{
lean_object* v_unused_2051_; 
v_unused_2051_ = lean_ctor_get(v___x_2037_, 0);
lean_dec(v_unused_2051_);
v___x_2043_ = v___x_2037_;
v_isShared_2044_ = v_isSharedCheck_2050_;
goto v_resetjp_2042_;
}
else
{
lean_inc(v_diag_2041_);
lean_inc(v_postponed_2040_);
lean_inc(v_zetaDeltaFVarIds_2039_);
lean_inc(v_cache_2038_);
lean_dec(v___x_2037_);
v___x_2043_ = lean_box(0);
v_isShared_2044_ = v_isSharedCheck_2050_;
goto v_resetjp_2042_;
}
v_resetjp_2042_:
{
lean_object* v___x_2046_; 
if (v_isShared_2044_ == 0)
{
lean_ctor_set(v___x_2043_, 0, v_snd_2036_);
v___x_2046_ = v___x_2043_;
goto v_reusejp_2045_;
}
else
{
lean_object* v_reuseFailAlloc_2049_; 
v_reuseFailAlloc_2049_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2049_, 0, v_snd_2036_);
lean_ctor_set(v_reuseFailAlloc_2049_, 1, v_cache_2038_);
lean_ctor_set(v_reuseFailAlloc_2049_, 2, v_zetaDeltaFVarIds_2039_);
lean_ctor_set(v_reuseFailAlloc_2049_, 3, v_postponed_2040_);
lean_ctor_set(v_reuseFailAlloc_2049_, 4, v_diag_2041_);
v___x_2046_ = v_reuseFailAlloc_2049_;
goto v_reusejp_2045_;
}
v_reusejp_2045_:
{
lean_object* v___x_2047_; uint8_t v_tag_2048_; 
v___x_2047_ = lean_st_ref_put(v___y_2028_, v___x_2046_);
v_tag_2048_ = 0;
struct lean_results_1 _res = {v_fst_2035_, v_tag_2048_};
return _res;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00Lean_Meta_etaStructReduce_spec__0___redArg___boxed(lean_object* v_e_2052_, lean_object* v___y_2053_, lean_object* v___y_2054_){
_start:
{
lean_object* v_res_2055_; 
{
struct lean_results_1 _res = l_Lean_instantiateMVars___at___00Lean_Meta_etaStructReduce_spec__0___redArg(v_e_2052_, v___y_2053_);
v_res_2055_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2055_, 0, _res.v0);
}
lean_dec(v___y_2053_);
return v_res_2055_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_instantiateMVars___at___00Lean_Meta_etaStructReduce_spec__0(lean_object* v_e_2056_, lean_object* v___y_2057_, lean_object* v___y_2058_, lean_object* v___y_2059_, lean_object* v___y_2060_){
_start:
{
return l_Lean_instantiateMVars___at___00Lean_Meta_etaStructReduce_spec__0___redArg(v_e_2056_, v___y_2058_);
}
}
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00Lean_Meta_etaStructReduce_spec__0___boxed(lean_object* v_e_2064_, lean_object* v___y_2065_, lean_object* v___y_2066_, lean_object* v___y_2067_, lean_object* v___y_2068_, lean_object* v___y_2069_){
_start:
{
lean_object* v_res_2070_; 
{
struct lean_results_1 _res = l_Lean_instantiateMVars___at___00Lean_Meta_etaStructReduce_spec__0(v_e_2064_, v___y_2065_, v___y_2066_, v___y_2067_, v___y_2068_);
v_res_2070_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2070_, 0, _res.v0);
}
lean_dec(v___y_2068_);
lean_dec_ref(v___y_2067_);
lean_dec(v___y_2066_);
lean_dec_ref(v___y_2065_);
return v_res_2070_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_etaStructReduce___lam__0(lean_object* v_x_2073_, lean_object* v___y_2074_, lean_object* v___y_2075_, lean_object* v___y_2076_, lean_object* v___y_2077_){
_start:
{
lean_object* v___x_2079_; uint8_t v_tag_2080_; 
v___x_2079_ = ((lean_object*)(l_Lean_Meta_etaStructReduce___lam__0___closed__0));
v_tag_2080_ = 0;
struct lean_results_1 _res = {v___x_2079_, v_tag_2080_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_etaStructReduce___lam__0___boxed(lean_object* v_x_2081_, lean_object* v___y_2082_, lean_object* v___y_2083_, lean_object* v___y_2084_, lean_object* v___y_2085_, lean_object* v___y_2086_){
_start:
{
lean_object* v_res_2087_; 
{
struct lean_results_1 _res = l_Lean_Meta_etaStructReduce___lam__0(v_x_2081_, v___y_2082_, v___y_2083_, v___y_2084_, v___y_2085_);
v_res_2087_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2087_, 0, _res.v0);
}
lean_dec(v___y_2085_);
lean_dec_ref(v___y_2084_);
lean_dec(v___y_2083_);
lean_dec_ref(v___y_2082_);
lean_dec_ref(v_x_2081_);
return v_res_2087_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_etaStructReduce___lam__1(lean_object* v_p_2088_, lean_object* v_e_2089_, lean_object* v___y_2090_, lean_object* v___y_2091_, lean_object* v___y_2092_, lean_object* v___y_2093_){
_start:
{
lean_object* v___y_2095_; uint8_t v___y_2096_; 
{
struct lean_results_1 _res = l_Lean_Meta_etaStruct_x3f(v_e_2089_, v_p_2088_, v___y_2090_, v___y_2091_, v___y_2092_, v___y_2093_);
v___y_2095_ = _res.v0;
v___y_2096_ = _res.v1;
}
if (v___y_2096_ == 0)
{
if (lean_obj_tag(v___y_2095_) == 1)
{
lean_object* v_val_2097_; lean_object* v___x_2099_; uint8_t v_isShared_2100_; uint8_t v_isSharedCheck_2105_; 
v_val_2097_ = lean_ctor_get(v___y_2095_, 0);
v_isSharedCheck_2105_ = !lean_is_exclusive(v___y_2095_);
if (v_isSharedCheck_2105_ == 0)
{
v___x_2099_ = v___y_2095_;
v_isShared_2100_ = v_isSharedCheck_2105_;
goto v_resetjp_2098_;
}
else
{
lean_inc(v_val_2097_);
lean_dec(v___y_2095_);
v___x_2099_ = lean_box(0);
v_isShared_2100_ = v_isSharedCheck_2105_;
goto v_resetjp_2098_;
}
v_resetjp_2098_:
{
lean_object* v___x_2102_; 
if (v_isShared_2100_ == 0)
{
lean_ctor_set_tag(v___x_2099_, 0);
v___x_2102_ = v___x_2099_;
goto v_reusejp_2101_;
}
else
{
lean_object* v_reuseFailAlloc_2104_; 
v_reuseFailAlloc_2104_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2104_, 0, v_val_2097_);
v___x_2102_ = v_reuseFailAlloc_2104_;
goto v_reusejp_2101_;
}
v_reusejp_2101_:
{
uint8_t v_tag_2103_; 
v_tag_2103_ = 0;
struct lean_results_1 _res = {v___x_2102_, v_tag_2103_};
return _res;
}
}
}
else
{
lean_object* v___x_2106_; uint8_t v_tag_2107_; 
lean_dec(v___y_2095_);
v___x_2106_ = ((lean_object*)(l_Lean_Meta_etaStructReduce___lam__0___closed__0));
v_tag_2107_ = 0;
struct lean_results_1 _res = {v___x_2106_, v_tag_2107_};
return _res;
}
}
else
{
uint8_t v_tag_2108_; 
v_tag_2108_ = 1;
struct lean_results_1 _res = {v___y_2095_, v_tag_2108_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_etaStructReduce___lam__1___boxed(lean_object* v_p_2109_, lean_object* v_e_2110_, lean_object* v___y_2111_, lean_object* v___y_2112_, lean_object* v___y_2113_, lean_object* v___y_2114_, lean_object* v___y_2115_){
_start:
{
lean_object* v_res_2116_; 
{
struct lean_results_1 _res = l_Lean_Meta_etaStructReduce___lam__1(v_p_2109_, v_e_2110_, v___y_2111_, v___y_2112_, v___y_2113_, v___y_2114_);
v_res_2116_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2116_, 0, _res.v0);
}
lean_dec(v___y_2114_);
lean_dec_ref(v___y_2113_);
lean_dec(v___y_2112_);
lean_dec_ref(v___y_2111_);
lean_dec_ref(v_e_2110_);
return v_res_2116_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1___lam__0(lean_object* v_00_u03b1_2117_, lean_object* v_x_2118_, lean_object* v___y_2119_, lean_object* v___y_2120_, lean_object* v___y_2121_, lean_object* v___y_2122_){
_start:
{
lean_object* v___x_2124_; uint8_t v_tag_2125_; 
v___x_2124_ = lean_apply_1(v_x_2118_, lean_box(0));
v_tag_2125_ = 0;
struct lean_results_1 _res = {v___x_2124_, v_tag_2125_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1___lam__0___boxed(lean_object* v_00_u03b1_2126_, lean_object* v_x_2127_, lean_object* v___y_2128_, lean_object* v___y_2129_, lean_object* v___y_2130_, lean_object* v___y_2131_, lean_object* v___y_2132_){
_start:
{
lean_object* v_res_2133_; 
{
struct lean_results_1 _res = l_Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1___lam__0(v_00_u03b1_2126_, v_x_2127_, v___y_2128_, v___y_2129_, v___y_2130_, v___y_2131_);
v_res_2133_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2133_, 0, _res.v0);
}
lean_dec(v___y_2131_);
lean_dec_ref(v___y_2130_);
lean_dec(v___y_2129_);
lean_dec_ref(v___y_2128_);
return v_res_2133_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1_spec__1_spec__10_spec__17___redArg(lean_object* v_a_2134_, lean_object* v_b_2135_, lean_object* v_x_2136_){
_start:
{
if (!lean_is_scalar(v_x_2136_))
{
lean_object* v_key_2137_; lean_object* v_value_2138_; lean_object* v_tail_2139_; lean_object* v___x_2141_; uint8_t v_isShared_2142_; uint8_t v_isSharedCheck_2151_; 
v_key_2137_ = lean_ctor_get(v_x_2136_, 0);
v_value_2138_ = lean_ctor_get(v_x_2136_, 1);
v_tail_2139_ = lean_ctor_get(v_x_2136_, 2);
v_isSharedCheck_2151_ = !lean_is_exclusive(v_x_2136_);
if (v_isSharedCheck_2151_ == 0)
{
v___x_2141_ = v_x_2136_;
v_isShared_2142_ = v_isSharedCheck_2151_;
goto v_resetjp_2140_;
}
else
{
lean_inc(v_tail_2139_);
lean_inc(v_value_2138_);
lean_inc(v_key_2137_);
lean_dec(v_x_2136_);
v___x_2141_ = lean_box(0);
v_isShared_2142_ = v_isSharedCheck_2151_;
goto v_resetjp_2140_;
}
v_resetjp_2140_:
{
uint8_t v___x_2143_; 
v___x_2143_ = l_Lean_ExprStructEq_beq(v_key_2137_, v_a_2134_);
if (v___x_2143_ == 0)
{
lean_object* v___x_2144_; lean_object* v___x_2146_; 
v___x_2144_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1_spec__1_spec__10_spec__17___redArg(v_a_2134_, v_b_2135_, v_tail_2139_);
if (v_isShared_2142_ == 0)
{
lean_ctor_set(v___x_2141_, 2, v___x_2144_);
v___x_2146_ = v___x_2141_;
goto v_reusejp_2145_;
}
else
{
lean_object* v_reuseFailAlloc_2147_; 
v_reuseFailAlloc_2147_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_2147_, 0, v_key_2137_);
lean_ctor_set(v_reuseFailAlloc_2147_, 1, v_value_2138_);
lean_ctor_set(v_reuseFailAlloc_2147_, 2, v___x_2144_);
v___x_2146_ = v_reuseFailAlloc_2147_;
goto v_reusejp_2145_;
}
v_reusejp_2145_:
{
return v___x_2146_;
}
}
else
{
lean_object* v___x_2149_; 
lean_dec(v_value_2138_);
lean_dec(v_key_2137_);
if (v_isShared_2142_ == 0)
{
lean_ctor_set(v___x_2141_, 1, v_b_2135_);
lean_ctor_set(v___x_2141_, 0, v_a_2134_);
v___x_2149_ = v___x_2141_;
goto v_reusejp_2148_;
}
else
{
lean_object* v_reuseFailAlloc_2150_; 
v_reuseFailAlloc_2150_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_2150_, 0, v_a_2134_);
lean_ctor_set(v_reuseFailAlloc_2150_, 1, v_b_2135_);
lean_ctor_set(v_reuseFailAlloc_2150_, 2, v_tail_2139_);
v___x_2149_ = v_reuseFailAlloc_2150_;
goto v_reusejp_2148_;
}
v_reusejp_2148_:
{
return v___x_2149_;
}
}
}
}
else
{
lean_dec(v_b_2135_);
lean_dec_ref(v_a_2134_);
return v_x_2136_;
}
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1_spec__1_spec__10_spec__15___redArg(lean_object* v_a_2152_, lean_object* v_x_2153_){
_start:
{
if (!lean_is_scalar(v_x_2153_))
{
lean_object* v_key_2155_; lean_object* v_tail_2156_; uint8_t v___x_2157_; 
v_key_2155_ = lean_ctor_get(v_x_2153_, 0);
v_tail_2156_ = lean_ctor_get(v_x_2153_, 2);
v___x_2157_ = l_Lean_ExprStructEq_beq(v_key_2155_, v_a_2152_);
if (v___x_2157_ == 0)
{
v_x_2153_ = v_tail_2156_;
goto _start;
}
else
{
return v___x_2157_;
}
}
else
{
uint8_t v___x_2154_; 
v___x_2154_ = 0;
return v___x_2154_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1_spec__1_spec__10_spec__15___redArg___boxed(lean_object* v_a_2159_, lean_object* v_x_2160_){
_start:
{
uint8_t v_res_2161_; lean_object* v_r_2162_; 
v_res_2161_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1_spec__1_spec__10_spec__15___redArg(v_a_2159_, v_x_2160_);
lean_dec(v_x_2160_);
lean_dec_ref(v_a_2159_);
v_r_2162_ = lean_box(v_res_2161_);
return v_r_2162_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1_spec__1_spec__10_spec__16_spec__17_spec__18___redArg(lean_object* v_x_2163_, lean_object* v_x_2164_){
_start:
{
if (!lean_is_scalar(v_x_2164_))
{
lean_object* v_key_2165_; lean_object* v_value_2166_; lean_object* v_tail_2167_; lean_object* v___x_2169_; uint8_t v_isShared_2170_; uint8_t v_isSharedCheck_2190_; 
v_key_2165_ = lean_ctor_get(v_x_2164_, 0);
v_value_2166_ = lean_ctor_get(v_x_2164_, 1);
v_tail_2167_ = lean_ctor_get(v_x_2164_, 2);
v_isSharedCheck_2190_ = !lean_is_exclusive(v_x_2164_);
if (v_isSharedCheck_2190_ == 0)
{
v___x_2169_ = v_x_2164_;
v_isShared_2170_ = v_isSharedCheck_2190_;
goto v_resetjp_2168_;
}
else
{
lean_inc(v_tail_2167_);
lean_inc(v_value_2166_);
lean_inc(v_key_2165_);
lean_dec(v_x_2164_);
v___x_2169_ = lean_box(0);
v_isShared_2170_ = v_isSharedCheck_2190_;
goto v_resetjp_2168_;
}
v_resetjp_2168_:
{
lean_object* v___x_2171_; uint64_t v___x_2172_; uint64_t v___x_2173_; uint64_t v___x_2174_; uint64_t v_fold_2175_; uint64_t v___x_2176_; uint64_t v___x_2177_; uint64_t v___x_2178_; size_t v___x_2179_; size_t v___x_2180_; size_t v___x_2181_; size_t v___x_2182_; size_t v___x_2183_; lean_object* v___x_2184_; lean_object* v___x_2186_; 
v___x_2171_ = lean_array_get_size(v_x_2163_);
v___x_2172_ = l_Lean_ExprStructEq_hash(v_key_2165_);
v___x_2173_ = 32ULL;
v___x_2174_ = lean_uint64_shift_right(v___x_2172_, v___x_2173_);
v_fold_2175_ = lean_uint64_xor(v___x_2172_, v___x_2174_);
v___x_2176_ = 16ULL;
v___x_2177_ = lean_uint64_shift_right(v_fold_2175_, v___x_2176_);
v___x_2178_ = lean_uint64_xor(v_fold_2175_, v___x_2177_);
v___x_2179_ = lean_uint64_to_usize(v___x_2178_);
v___x_2180_ = lean_usize_of_nat(v___x_2171_);
v___x_2181_ = ((size_t)1ULL);
v___x_2182_ = lean_usize_sub(v___x_2180_, v___x_2181_);
v___x_2183_ = lean_usize_land(v___x_2179_, v___x_2182_);
v___x_2184_ = lean_array_uget_borrowed(v_x_2163_, v___x_2183_);
lean_inc(v___x_2184_);
if (v_isShared_2170_ == 0)
{
lean_ctor_set(v___x_2169_, 2, v___x_2184_);
v___x_2186_ = v___x_2169_;
goto v_reusejp_2185_;
}
else
{
lean_object* v_reuseFailAlloc_2189_; 
v_reuseFailAlloc_2189_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_2189_, 0, v_key_2165_);
lean_ctor_set(v_reuseFailAlloc_2189_, 1, v_value_2166_);
lean_ctor_set(v_reuseFailAlloc_2189_, 2, v___x_2184_);
v___x_2186_ = v_reuseFailAlloc_2189_;
goto v_reusejp_2185_;
}
v_reusejp_2185_:
{
lean_object* v___x_2187_; 
v___x_2187_ = lean_array_uset(v_x_2163_, v___x_2183_, v___x_2186_);
v_x_2163_ = v___x_2187_;
v_x_2164_ = v_tail_2167_;
goto _start;
}
}
}
else
{
return v_x_2163_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1_spec__1_spec__10_spec__16_spec__17___redArg(lean_object* v_i_2191_, lean_object* v_source_2192_, lean_object* v_target_2193_){
_start:
{
lean_object* v___x_2194_; uint8_t v___x_2195_; 
v___x_2194_ = lean_array_get_size(v_source_2192_);
v___x_2195_ = lean_nat_dec_lt(v_i_2191_, v___x_2194_);
if (v___x_2195_ == 0)
{
lean_dec_ref(v_source_2192_);
lean_dec(v_i_2191_);
return v_target_2193_;
}
else
{
lean_object* v_xs_2196_; lean_object* v_es_2197_; lean_object* v___x_2198_; lean_object* v_source_2199_; lean_object* v_target_2200_; lean_object* v___x_2201_; lean_object* v___x_2202_; 
v_xs_2196_ = lean_ensure_exclusive_array(v_source_2192_);
v_es_2197_ = lean_array_fget_borrowed(v_xs_2196_, v_i_2191_);
v___x_2198_ = lean_box(0);
v_source_2199_ = lean_array_fset_exclusive_no_dec(v_xs_2196_, v_i_2191_, v___x_2198_);
v_target_2200_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1_spec__1_spec__10_spec__16_spec__17_spec__18___redArg(v_target_2193_, v_es_2197_);
v___x_2201_ = lean_unsigned_to_nat(1u);
v___x_2202_ = lean_nat_add(v_i_2191_, v___x_2201_);
lean_dec(v_i_2191_);
v_i_2191_ = v___x_2202_;
v_source_2192_ = v_source_2199_;
v_target_2193_ = v_target_2200_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1_spec__1_spec__10_spec__16___redArg(lean_object* v_data_2204_){
_start:
{
lean_object* v___x_2205_; lean_object* v___x_2206_; lean_object* v_nbuckets_2207_; lean_object* v___x_2208_; lean_object* v___x_2209_; lean_object* v___x_2210_; lean_object* v___x_2211_; lean_object* v___x_2212_; 
v___x_2205_ = lean_array_get_size(v_data_2204_);
v___x_2206_ = lean_unsigned_to_nat(2u);
v_nbuckets_2207_ = lean_nat_mul(v___x_2205_, v___x_2206_);
v___x_2208_ = lean_unsigned_to_nat(0u);
v___x_2209_ = lean_box(0);
v___x_2210_ = lean_mk_array(v_nbuckets_2207_, v___x_2209_);
v___x_2211_ = lean_array_propagate_mark(v_data_2204_, v___x_2210_);
v___x_2212_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1_spec__1_spec__10_spec__16_spec__17___redArg(v___x_2208_, v_data_2204_, v___x_2211_);
return v___x_2212_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1_spec__1_spec__10___redArg(lean_object* v_m_2213_, lean_object* v_a_2214_, lean_object* v_b_2215_){
_start:
{
lean_object* v_size_2216_; lean_object* v_buckets_2217_; lean_object* v___x_2219_; uint8_t v_isShared_2220_; uint8_t v_isSharedCheck_2260_; 
v_size_2216_ = lean_ctor_get(v_m_2213_, 0);
v_buckets_2217_ = lean_ctor_get(v_m_2213_, 1);
v_isSharedCheck_2260_ = !lean_is_exclusive(v_m_2213_);
if (v_isSharedCheck_2260_ == 0)
{
v___x_2219_ = v_m_2213_;
v_isShared_2220_ = v_isSharedCheck_2260_;
goto v_resetjp_2218_;
}
else
{
lean_inc(v_buckets_2217_);
lean_inc(v_size_2216_);
lean_dec(v_m_2213_);
v___x_2219_ = lean_box(0);
v_isShared_2220_ = v_isSharedCheck_2260_;
goto v_resetjp_2218_;
}
v_resetjp_2218_:
{
lean_object* v___x_2221_; uint64_t v___x_2222_; uint64_t v___x_2223_; uint64_t v___x_2224_; uint64_t v_fold_2225_; uint64_t v___x_2226_; uint64_t v___x_2227_; uint64_t v___x_2228_; size_t v___x_2229_; size_t v___x_2230_; size_t v___x_2231_; size_t v___x_2232_; size_t v___x_2233_; lean_object* v_bkt_2234_; uint8_t v___x_2235_; 
v___x_2221_ = lean_array_get_size(v_buckets_2217_);
v___x_2222_ = l_Lean_ExprStructEq_hash(v_a_2214_);
v___x_2223_ = 32ULL;
v___x_2224_ = lean_uint64_shift_right(v___x_2222_, v___x_2223_);
v_fold_2225_ = lean_uint64_xor(v___x_2222_, v___x_2224_);
v___x_2226_ = 16ULL;
v___x_2227_ = lean_uint64_shift_right(v_fold_2225_, v___x_2226_);
v___x_2228_ = lean_uint64_xor(v_fold_2225_, v___x_2227_);
v___x_2229_ = lean_uint64_to_usize(v___x_2228_);
v___x_2230_ = lean_usize_of_nat(v___x_2221_);
v___x_2231_ = ((size_t)1ULL);
v___x_2232_ = lean_usize_sub(v___x_2230_, v___x_2231_);
v___x_2233_ = lean_usize_land(v___x_2229_, v___x_2232_);
v_bkt_2234_ = lean_array_uget_borrowed(v_buckets_2217_, v___x_2233_);
v___x_2235_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1_spec__1_spec__10_spec__15___redArg(v_a_2214_, v_bkt_2234_);
if (v___x_2235_ == 0)
{
lean_object* v___x_2236_; lean_object* v_size_x27_2237_; lean_object* v___x_2238_; lean_object* v_buckets_x27_2239_; lean_object* v___x_2240_; lean_object* v___x_2241_; lean_object* v___x_2242_; lean_object* v___x_2243_; lean_object* v___x_2244_; uint8_t v___x_2245_; 
v___x_2236_ = lean_unsigned_to_nat(1u);
v_size_x27_2237_ = lean_nat_add(v_size_2216_, v___x_2236_);
lean_dec(v_size_2216_);
lean_inc(v_bkt_2234_);
v___x_2238_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_2238_, 0, v_a_2214_);
lean_ctor_set(v___x_2238_, 1, v_b_2215_);
lean_ctor_set(v___x_2238_, 2, v_bkt_2234_);
v_buckets_x27_2239_ = lean_array_uset(v_buckets_2217_, v___x_2233_, v___x_2238_);
v___x_2240_ = lean_unsigned_to_nat(4u);
v___x_2241_ = lean_nat_mul(v_size_x27_2237_, v___x_2240_);
v___x_2242_ = lean_unsigned_to_nat(3u);
v___x_2243_ = lean_nat_div(v___x_2241_, v___x_2242_);
lean_dec(v___x_2241_);
v___x_2244_ = lean_array_get_size(v_buckets_x27_2239_);
v___x_2245_ = lean_nat_dec_le(v___x_2243_, v___x_2244_);
lean_dec(v___x_2243_);
if (v___x_2245_ == 0)
{
lean_object* v_val_2246_; lean_object* v___x_2248_; 
v_val_2246_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1_spec__1_spec__10_spec__16___redArg(v_buckets_x27_2239_);
if (v_isShared_2220_ == 0)
{
lean_ctor_set(v___x_2219_, 1, v_val_2246_);
lean_ctor_set(v___x_2219_, 0, v_size_x27_2237_);
v___x_2248_ = v___x_2219_;
goto v_reusejp_2247_;
}
else
{
lean_object* v_reuseFailAlloc_2249_; 
v_reuseFailAlloc_2249_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2249_, 0, v_size_x27_2237_);
lean_ctor_set(v_reuseFailAlloc_2249_, 1, v_val_2246_);
v___x_2248_ = v_reuseFailAlloc_2249_;
goto v_reusejp_2247_;
}
v_reusejp_2247_:
{
return v___x_2248_;
}
}
else
{
lean_object* v___x_2251_; 
if (v_isShared_2220_ == 0)
{
lean_ctor_set(v___x_2219_, 1, v_buckets_x27_2239_);
lean_ctor_set(v___x_2219_, 0, v_size_x27_2237_);
v___x_2251_ = v___x_2219_;
goto v_reusejp_2250_;
}
else
{
lean_object* v_reuseFailAlloc_2252_; 
v_reuseFailAlloc_2252_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2252_, 0, v_size_x27_2237_);
lean_ctor_set(v_reuseFailAlloc_2252_, 1, v_buckets_x27_2239_);
v___x_2251_ = v_reuseFailAlloc_2252_;
goto v_reusejp_2250_;
}
v_reusejp_2250_:
{
return v___x_2251_;
}
}
}
else
{
lean_object* v___x_2253_; lean_object* v_buckets_x27_2254_; lean_object* v___x_2255_; lean_object* v___x_2256_; lean_object* v___x_2258_; 
lean_inc(v_bkt_2234_);
v___x_2253_ = lean_box(0);
v_buckets_x27_2254_ = lean_array_uset(v_buckets_2217_, v___x_2233_, v___x_2253_);
v___x_2255_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1_spec__1_spec__10_spec__17___redArg(v_a_2214_, v_b_2215_, v_bkt_2234_);
v___x_2256_ = lean_array_uset(v_buckets_x27_2254_, v___x_2233_, v___x_2255_);
if (v_isShared_2220_ == 0)
{
lean_ctor_set(v___x_2219_, 1, v___x_2256_);
v___x_2258_ = v___x_2219_;
goto v_reusejp_2257_;
}
else
{
lean_object* v_reuseFailAlloc_2259_; 
v_reuseFailAlloc_2259_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2259_, 0, v_size_2216_);
lean_ctor_set(v_reuseFailAlloc_2259_, 1, v___x_2256_);
v___x_2258_ = v_reuseFailAlloc_2259_;
goto v_reusejp_2257_;
}
v_reusejp_2257_:
{
return v___x_2258_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1_spec__1___lam__2(lean_object* v_a_2261_, lean_object* v_e_2262_, lean_object* v_a_2263_){
_start:
{
lean_object* v___x_2265_; lean_object* v___x_2266_; lean_object* v___x_2267_; lean_object* v___x_2268_; 
v___x_2265_ = lean_st_ref_take(v_a_2261_);
v___x_2266_ = lean_box(0);
v___x_2267_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1_spec__1_spec__10___redArg(v___x_2265_, v_e_2262_, v_a_2263_);
v___x_2268_ = lean_st_ref_put(v_a_2261_, v___x_2267_);
return v___x_2266_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1_spec__1___lam__2___boxed(lean_object* v_a_2269_, lean_object* v_e_2270_, lean_object* v_a_2271_, lean_object* v___y_2272_){
_start:
{
lean_object* v_res_2273_; 
v_res_2273_ = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1_spec__1___lam__2(v_a_2269_, v_e_2270_, v_a_2271_);
lean_dec(v_a_2269_);
return v_res_2273_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1_spec__1___lam__0(lean_object* v_00_u03b1_2274_, lean_object* v_x_2275_, lean_object* v___y_2276_, lean_object* v___y_2277_, lean_object* v___y_2278_, lean_object* v___y_2279_){
_start:
{
lean_object* v___x_2281_; uint8_t v_tag_2282_; 
v___x_2281_ = lean_apply_1(v_x_2275_, lean_box(0));
v_tag_2282_ = 0;
struct lean_results_1 _res = {v___x_2281_, v_tag_2282_};
return _res;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1_spec__1___lam__0___boxed(lean_object* v_00_u03b1_2283_, lean_object* v_x_2284_, lean_object* v___y_2285_, lean_object* v___y_2286_, lean_object* v___y_2287_, lean_object* v___y_2288_, lean_object* v___y_2289_){
_start:
{
lean_object* v_res_2290_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1_spec__1___lam__0(v_00_u03b1_2283_, v_x_2284_, v___y_2285_, v___y_2286_, v___y_2287_, v___y_2288_);
v_res_2290_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2290_, 0, _res.v0);
}
lean_dec(v___y_2288_);
lean_dec_ref(v___y_2287_);
lean_dec(v___y_2286_);
lean_dec_ref(v___y_2285_);
return v_res_2290_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitForall___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1_spec__1_spec__6_spec__8___redArg___lam__0(lean_object* v_k_2291_, lean_object* v___y_2292_, lean_object* v_b_2293_, lean_object* v___y_2294_, lean_object* v___y_2295_, lean_object* v___y_2296_, lean_object* v___y_2297_){
_start:
{
lean_object* v___x_2299_; 
lean_inc(v___y_2297_);
lean_inc_ref(v___y_2296_);
lean_inc(v___y_2295_);
lean_inc_ref(v___y_2294_);
lean_inc(v___y_2292_);
v___x_2299_ = lean_apply_7(v_k_2291_, v_b_2293_, v___y_2292_, v___y_2294_, v___y_2295_, v___y_2296_, v___y_2297_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_2299_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_2299_);
lean_dec_ref(v___x_2299_);
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitForall___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1_spec__1_spec__6_spec__8___redArg___lam__0___boxed(lean_object* v_k_2300_, lean_object* v___y_2301_, lean_object* v_b_2302_, lean_object* v___y_2303_, lean_object* v___y_2304_, lean_object* v___y_2305_, lean_object* v___y_2306_, lean_object* v___y_2307_){
_start:
{
lean_object* v_res_2308_; 
{
struct lean_results_1 _res = l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitForall___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1_spec__1_spec__6_spec__8___redArg___lam__0(v_k_2300_, v___y_2301_, v_b_2302_, v___y_2303_, v___y_2304_, v___y_2305_, v___y_2306_);
v_res_2308_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2308_, 0, _res.v0);
}
lean_dec(v___y_2306_);
lean_dec_ref(v___y_2305_);
lean_dec(v___y_2304_);
lean_dec_ref(v___y_2303_);
lean_dec(v___y_2301_);
return v_res_2308_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitForall___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1_spec__1_spec__6_spec__8___redArg(lean_object* v_name_2309_, uint8_t v_bi_2310_, lean_object* v_type_2311_, lean_object* v_k_2312_, uint8_t v_kind_2313_, lean_object* v___y_2314_, lean_object* v___y_2315_, lean_object* v___y_2316_, lean_object* v___y_2317_, lean_object* v___y_2318_){
_start:
{
lean_object* v___f_2320_; lean_object* v___y_2321_; uint8_t v___y_2322_; 
lean_inc(v___y_2314_);
v___f_2320_ = lean_alloc_closure((void*)(l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitForall___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1_spec__1_spec__6_spec__8___redArg___lam__0___boxed), 8, 2);
lean_closure_set(v___f_2320_, 0, v_k_2312_);
lean_closure_set(v___f_2320_, 1, v___y_2314_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalDeclImp(lean_box(0), v_name_2309_, v_bi_2310_, v_type_2311_, v___f_2320_, v_kind_2313_, v___y_2315_, v___y_2316_, v___y_2317_, v___y_2318_);
v___y_2321_ = _res.v0;
v___y_2322_ = _res.v1;
}
if (v___y_2322_ == 0)
{
struct lean_results_1 _res = {v___y_2321_, v___y_2322_};
return _res;
}
else
{
uint8_t v_tag_2323_; 
v_tag_2323_ = 1;
struct lean_results_1 _res = {v___y_2321_, v_tag_2323_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitForall___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1_spec__1_spec__6_spec__8___redArg___boxed(lean_object* v_name_2324_, lean_object* v_bi_2325_, lean_object* v_type_2326_, lean_object* v_k_2327_, lean_object* v_kind_2328_, lean_object* v___y_2329_, lean_object* v___y_2330_, lean_object* v___y_2331_, lean_object* v___y_2332_, lean_object* v___y_2333_, lean_object* v___y_2334_){
_start:
{
uint8_t v_bi_boxed_2335_; uint8_t v_kind_boxed_2336_; lean_object* v_res_2337_; 
v_bi_boxed_2335_ = lean_unbox(v_bi_2325_);
v_kind_boxed_2336_ = lean_unbox(v_kind_2328_);
{
struct lean_results_1 _res = l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitForall___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1_spec__1_spec__6_spec__8___redArg(v_name_2324_, v_bi_boxed_2335_, v_type_2326_, v_k_2327_, v_kind_boxed_2336_, v___y_2329_, v___y_2330_, v___y_2331_, v___y_2332_, v___y_2333_);
v_res_2337_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2337_, 0, _res.v0);
}
lean_dec(v___y_2333_);
lean_dec_ref(v___y_2332_);
lean_dec(v___y_2331_);
lean_dec_ref(v___y_2330_);
lean_dec(v___y_2329_);
return v_res_2337_;
}
}
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1_spec__1_spec__5___redArg___lam__2(lean_object* v___x_2338_, lean_object* v___y_2339_, lean_object* v___y_2340_, lean_object* v___y_2341_, lean_object* v___y_2342_){
_start:
{
uint8_t v_tag_2344_; 
v_tag_2344_ = 0;
struct lean_results_1 _res = {v___x_2338_, v_tag_2344_};
return _res;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1_spec__1_spec__5___redArg___lam__2___boxed(lean_object* v___x_2345_, lean_object* v___y_2346_, lean_object* v___y_2347_, lean_object* v___y_2348_, lean_object* v___y_2349_, lean_object* v___y_2350_){
_start:
{
lean_object* v_res_2351_; 
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1_spec__1_spec__5___redArg___lam__2(v___x_2345_, v___y_2346_, v___y_2347_, v___y_2348_, v___y_2349_);
v_res_2351_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2351_, 0, _res.v0);
}
lean_dec(v___y_2349_);
lean_dec_ref(v___y_2348_);
lean_dec(v___y_2347_);
lean_dec_ref(v___y_2346_);
return v_res_2351_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLetDecl___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLet___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1_spec__1_spec__8_spec__11___redArg(lean_object* v_name_2352_, lean_object* v_type_2353_, lean_object* v_val_2354_, lean_object* v_k_2355_, uint8_t v_nondep_2356_, uint8_t v_kind_2357_, lean_object* v___y_2358_, lean_object* v___y_2359_, lean_object* v___y_2360_, lean_object* v___y_2361_, lean_object* v___y_2362_){
_start:
{
lean_object* v___f_2364_; lean_object* v___y_2365_; uint8_t v___y_2366_; 
lean_inc(v___y_2358_);
v___f_2364_ = lean_alloc_closure((void*)(l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitForall___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1_spec__1_spec__6_spec__8___redArg___lam__0___boxed), 8, 2);
lean_closure_set(v___f_2364_, 0, v_k_2355_);
lean_closure_set(v___f_2364_, 1, v___y_2358_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Basic_0__Lean_Meta_withLetDeclImp(lean_box(0), v_name_2352_, v_type_2353_, v_val_2354_, v___f_2364_, v_nondep_2356_, v_kind_2357_, v___y_2359_, v___y_2360_, v___y_2361_, v___y_2362_);
v___y_2365_ = _res.v0;
v___y_2366_ = _res.v1;
}
if (v___y_2366_ == 0)
{
struct lean_results_1 _res = {v___y_2365_, v___y_2366_};
return _res;
}
else
{
uint8_t v_tag_2367_; 
v_tag_2367_ = 1;
struct lean_results_1 _res = {v___y_2365_, v_tag_2367_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLetDecl___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLet___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1_spec__1_spec__8_spec__11___redArg___boxed(lean_object* v_name_2368_, lean_object* v_type_2369_, lean_object* v_val_2370_, lean_object* v_k_2371_, lean_object* v_nondep_2372_, lean_object* v_kind_2373_, lean_object* v___y_2374_, lean_object* v___y_2375_, lean_object* v___y_2376_, lean_object* v___y_2377_, lean_object* v___y_2378_, lean_object* v___y_2379_){
_start:
{
uint8_t v_nondep_boxed_2380_; uint8_t v_kind_boxed_2381_; lean_object* v_res_2382_; 
v_nondep_boxed_2380_ = lean_unbox(v_nondep_2372_);
v_kind_boxed_2381_ = lean_unbox(v_kind_2373_);
{
struct lean_results_1 _res = l_Lean_Meta_withLetDecl___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLet___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1_spec__1_spec__8_spec__11___redArg(v_name_2368_, v_type_2369_, v_val_2370_, v_k_2371_, v_nondep_boxed_2380_, v_kind_boxed_2381_, v___y_2374_, v___y_2375_, v___y_2376_, v___y_2377_, v___y_2378_);
v_res_2382_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2382_, 0, _res.v0);
}
lean_dec(v___y_2378_);
lean_dec_ref(v___y_2377_);
lean_dec(v___y_2376_);
lean_dec_ref(v___y_2375_);
lean_dec(v___y_2374_);
return v_res_2382_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1_spec__1_spec__2_spec__3___redArg(lean_object* v_a_2383_, lean_object* v_x_2384_){
_start:
{
if (!lean_is_scalar(v_x_2384_))
{
lean_object* v_key_2386_; lean_object* v_value_2387_; lean_object* v_tail_2388_; uint8_t v___x_2389_; 
v_key_2386_ = lean_ctor_get(v_x_2384_, 0);
v_value_2387_ = lean_ctor_get(v_x_2384_, 1);
v_tail_2388_ = lean_ctor_get(v_x_2384_, 2);
v___x_2389_ = l_Lean_ExprStructEq_beq(v_key_2386_, v_a_2383_);
if (v___x_2389_ == 0)
{
v_x_2384_ = v_tail_2388_;
goto _start;
}
else
{
lean_object* v___x_2391_; 
lean_inc(v_value_2387_);
v___x_2391_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2391_, 0, v_value_2387_);
return v___x_2391_;
}
}
else
{
lean_object* v___x_2385_; 
v___x_2385_ = lean_box(0);
return v___x_2385_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1_spec__1_spec__2_spec__3___redArg___boxed(lean_object* v_a_2392_, lean_object* v_x_2393_){
_start:
{
lean_object* v_res_2394_; 
v_res_2394_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1_spec__1_spec__2_spec__3___redArg(v_a_2392_, v_x_2393_);
lean_dec(v_x_2393_);
lean_dec_ref(v_a_2392_);
return v_res_2394_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1_spec__1_spec__2___redArg(lean_object* v_m_2395_, lean_object* v_a_2396_){
_start:
{
lean_object* v_buckets_2397_; lean_object* v___x_2398_; uint64_t v___x_2399_; uint64_t v___x_2400_; uint64_t v___x_2401_; uint64_t v_fold_2402_; uint64_t v___x_2403_; uint64_t v___x_2404_; uint64_t v___x_2405_; size_t v___x_2406_; size_t v___x_2407_; size_t v___x_2408_; size_t v___x_2409_; size_t v___x_2410_; lean_object* v___x_2411_; lean_object* v___x_2412_; 
v_buckets_2397_ = lean_ctor_get(v_m_2395_, 1);
v___x_2398_ = lean_array_get_size(v_buckets_2397_);
v___x_2399_ = l_Lean_ExprStructEq_hash(v_a_2396_);
v___x_2400_ = 32ULL;
v___x_2401_ = lean_uint64_shift_right(v___x_2399_, v___x_2400_);
v_fold_2402_ = lean_uint64_xor(v___x_2399_, v___x_2401_);
v___x_2403_ = 16ULL;
v___x_2404_ = lean_uint64_shift_right(v_fold_2402_, v___x_2403_);
v___x_2405_ = lean_uint64_xor(v_fold_2402_, v___x_2404_);
v___x_2406_ = lean_uint64_to_usize(v___x_2405_);
v___x_2407_ = lean_usize_of_nat(v___x_2398_);
v___x_2408_ = ((size_t)1ULL);
v___x_2409_ = lean_usize_sub(v___x_2407_, v___x_2408_);
v___x_2410_ = lean_usize_land(v___x_2406_, v___x_2409_);
v___x_2411_ = lean_array_uget_borrowed(v_buckets_2397_, v___x_2410_);
v___x_2412_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1_spec__1_spec__2_spec__3___redArg(v_a_2396_, v___x_2411_);
return v___x_2412_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1_spec__1_spec__2___redArg___boxed(lean_object* v_m_2413_, lean_object* v_a_2414_){
_start:
{
lean_object* v_res_2415_; 
v_res_2415_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1_spec__1_spec__2___redArg(v_m_2413_, v_a_2414_);
lean_dec_ref(v_a_2414_);
lean_dec_ref(v_m_2413_);
return v_res_2415_;
}
}
static lean_object* _init_l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1_spec__1_spec__9_spec__13___redArg___closed__3(void){
_start:
{
lean_object* v___x_2421_; lean_object* v___x_2422_; 
v___x_2421_ = l_Lean_maxRecDepthErrorMessage;
v___x_2422_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_2422_, 0, v___x_2421_);
return v___x_2422_;
}
}
static lean_object* _init_l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1_spec__1_spec__9_spec__13___redArg___closed__4(void){
_start:
{
lean_object* v___x_2423_; lean_object* v___x_2424_; 
v___x_2423_ = lean_obj_once(&l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1_spec__1_spec__9_spec__13___redArg___closed__3, &l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1_spec__1_spec__9_spec__13___redArg___closed__3_once, _init_l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1_spec__1_spec__9_spec__13___redArg___closed__3);
v___x_2424_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2424_, 0, v___x_2423_);
return v___x_2424_;
}
}
static lean_object* _init_l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1_spec__1_spec__9_spec__13___redArg___closed__5(void){
_start:
{
lean_object* v___x_2425_; lean_object* v___x_2426_; lean_object* v___x_2427_; 
v___x_2425_ = lean_obj_once(&l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1_spec__1_spec__9_spec__13___redArg___closed__4, &l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1_spec__1_spec__9_spec__13___redArg___closed__4_once, _init_l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1_spec__1_spec__9_spec__13___redArg___closed__4);
v___x_2426_ = ((lean_object*)(l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1_spec__1_spec__9_spec__13___redArg___closed__2));
v___x_2427_ = lean_alloc_ctor(9, 2, 0);
lean_ctor_set(v___x_2427_, 0, v___x_2426_);
lean_ctor_set(v___x_2427_, 1, v___x_2425_);
return v___x_2427_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1_spec__1_spec__9_spec__13___redArg(lean_object* v_ref_2428_){
_start:
{
lean_object* v___x_2430_; lean_object* v___x_2431_; uint8_t v_tag_2432_; 
v___x_2430_ = lean_obj_once(&l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1_spec__1_spec__9_spec__13___redArg___closed__5, &l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1_spec__1_spec__9_spec__13___redArg___closed__5_once, _init_l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1_spec__1_spec__9_spec__13___redArg___closed__5);
v___x_2431_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2431_, 0, v_ref_2428_);
lean_ctor_set(v___x_2431_, 1, v___x_2430_);
v_tag_2432_ = 1;
struct lean_results_1 _res = {v___x_2431_, v_tag_2432_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1_spec__1_spec__9_spec__13___redArg___boxed(lean_object* v_ref_2433_, lean_object* v___y_2434_){
_start:
{
lean_object* v_res_2435_; 
{
struct lean_results_1 _res = l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1_spec__1_spec__9_spec__13___redArg(v_ref_2433_);
v_res_2435_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2435_, 0, _res.v0);
}
return v_res_2435_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1_spec__1_spec__9___redArg(lean_object* v_x_2436_, lean_object* v___y_2437_, lean_object* v___y_2438_, lean_object* v___y_2439_, lean_object* v___y_2440_, lean_object* v___y_2441_){
_start:
{
lean_object* v___y_2444_; lean_object* v_toCold_2447_; lean_object* v_currRecDepth_2448_; lean_object* v_ref_2449_; uint16_t v_optionFlags_2450_; uint8_t v_suppressElabErrors_2451_; uint8_t v_checkDeprecated_2452_; uint8_t v_isRecordingDeps_2453_; lean_object* v_maxRecDepth_2459_; lean_object* v___x_2460_; uint8_t v___x_2461_; 
v_toCold_2447_ = lean_ctor_get(v___y_2440_, 0);
v_currRecDepth_2448_ = lean_ctor_get(v___y_2440_, 1);
v_ref_2449_ = lean_ctor_get(v___y_2440_, 2);
v_optionFlags_2450_ = lean_ctor_get_uint16(v___y_2440_, sizeof(void*)*3);
v_suppressElabErrors_2451_ = lean_ctor_get_uint8(v___y_2440_, sizeof(void*)*3 + 2);
v_checkDeprecated_2452_ = lean_ctor_get_uint8(v___y_2440_, sizeof(void*)*3 + 3);
v_isRecordingDeps_2453_ = lean_ctor_get_uint8(v___y_2440_, sizeof(void*)*3 + 4);
v_maxRecDepth_2459_ = lean_ctor_get(v_toCold_2447_, 3);
v___x_2460_ = lean_unsigned_to_nat(0u);
v___x_2461_ = lean_nat_dec_eq(v_maxRecDepth_2459_, v___x_2460_);
if (v___x_2461_ == 0)
{
uint8_t v___x_2462_; 
v___x_2462_ = lean_nat_dec_eq(v_currRecDepth_2448_, v_maxRecDepth_2459_);
if (v___x_2462_ == 0)
{
goto v___jp_2454_;
}
else
{
lean_object* v___x_2463_; 
lean_dec_ref(v_x_2436_);
lean_inc(v_ref_2449_);
{
struct lean_results_1 _res = l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1_spec__1_spec__9_spec__13___redArg(v_ref_2449_);
v___x_2463_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_2463_, 0, _res.v0);
}
v___y_2444_ = v___x_2463_;
goto v___jp_2443_;
}
}
else
{
goto v___jp_2454_;
}
v___jp_2443_:
{
if (lean_ptr_tag(v___y_2444_) == 0)
{
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___y_2444_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___y_2444_);
lean_dec_ref(v___y_2444_);
return _res;
}
else
{
lean_object* v_a_2445_; uint8_t v_tag_2446_; 
v_a_2445_ = lean_ctor_get(v___y_2444_, 0);
lean_inc(v_a_2445_);
lean_dec_ref_known(v___y_2444_, 1);
v_tag_2446_ = 1;
struct lean_results_1 _res = {v_a_2445_, v_tag_2446_};
return _res;
}
}
v___jp_2454_:
{
lean_object* v___x_2455_; lean_object* v___x_2456_; lean_object* v___x_2457_; lean_object* v___x_2458_; 
v___x_2455_ = lean_unsigned_to_nat(1u);
v___x_2456_ = lean_nat_add(v_currRecDepth_2448_, v___x_2455_);
lean_inc(v_ref_2449_);
lean_inc_ref(v_toCold_2447_);
v___x_2457_ = lean_alloc_ctor(0, 3, 5);
lean_ctor_set(v___x_2457_, 0, v_toCold_2447_);
lean_ctor_set(v___x_2457_, 1, v___x_2456_);
lean_ctor_set(v___x_2457_, 2, v_ref_2449_);
lean_ctor_set_uint16(v___x_2457_, sizeof(void*)*3, v_optionFlags_2450_);
lean_ctor_set_uint8(v___x_2457_, sizeof(void*)*3 + 2, v_suppressElabErrors_2451_);
lean_ctor_set_uint8(v___x_2457_, sizeof(void*)*3 + 3, v_checkDeprecated_2452_);
lean_ctor_set_uint8(v___x_2457_, sizeof(void*)*3 + 4, v_isRecordingDeps_2453_);
lean_inc(v___y_2441_);
lean_inc(v___y_2439_);
lean_inc_ref(v___y_2438_);
lean_inc(v___y_2437_);
v___x_2458_ = lean_apply_6(v_x_2436_, v___y_2437_, v___y_2438_, v___y_2439_, v___x_2457_, v___y_2441_, lean_box(0));
v___y_2444_ = v___x_2458_;
goto v___jp_2443_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1_spec__1_spec__9___redArg___boxed(lean_object* v_x_2464_, lean_object* v___y_2465_, lean_object* v___y_2466_, lean_object* v___y_2467_, lean_object* v___y_2468_, lean_object* v___y_2469_, lean_object* v___y_2470_){
_start:
{
lean_object* v_res_2471_; 
{
struct lean_results_1 _res = l_Lean_Meta_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1_spec__1_spec__9___redArg(v_x_2464_, v___y_2465_, v___y_2466_, v___y_2467_, v___y_2468_, v___y_2469_);
v_res_2471_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2471_, 0, _res.v0);
}
lean_dec(v___y_2469_);
lean_dec_ref(v___y_2468_);
lean_dec(v___y_2467_);
lean_dec_ref(v___y_2466_);
lean_dec(v___y_2465_);
return v_res_2471_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitForall___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1_spec__1_spec__6___lam__0___boxed(lean_object* v_fvars_2472_, lean_object* v_pre_2473_, lean_object* v_post_2474_, lean_object* v_usedLetOnly_2475_, lean_object* v_skipConstInApp_2476_, lean_object* v_skipInstances_2477_, lean_object* v_body_2478_, lean_object* v_x_2479_, lean_object* v___y_2480_, lean_object* v___y_2481_, lean_object* v___y_2482_, lean_object* v___y_2483_, lean_object* v___y_2484_, lean_object* v___y_2485_){
_start:
{
uint8_t v_usedLetOnly_boxed_2486_; uint8_t v_skipConstInApp_boxed_2487_; uint8_t v_skipInstances_boxed_2488_; lean_object* v_res_2489_; 
v_usedLetOnly_boxed_2486_ = lean_unbox(v_usedLetOnly_2475_);
v_skipConstInApp_boxed_2487_ = lean_unbox(v_skipConstInApp_2476_);
v_skipInstances_boxed_2488_ = lean_unbox(v_skipInstances_2477_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitForall___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1_spec__1_spec__6___lam__0(v_fvars_2472_, v_pre_2473_, v_post_2474_, v_usedLetOnly_boxed_2486_, v_skipConstInApp_boxed_2487_, v_skipInstances_boxed_2488_, v_body_2478_, v_x_2479_, v___y_2480_, v___y_2481_, v___y_2482_, v___y_2483_, v___y_2484_);
v_res_2489_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2489_, 0, _res.v0);
}
lean_dec(v___y_2484_);
lean_dec_ref(v___y_2483_);
lean_dec(v___y_2482_);
lean_dec_ref(v___y_2481_);
lean_dec(v___y_2480_);
return v_res_2489_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1_spec__1_spec__3(lean_object* v_pre_2491_, lean_object* v_post_2492_, uint8_t v_usedLetOnly_2493_, uint8_t v_skipConstInApp_2494_, uint8_t v_skipInstances_2495_, size_t v_sz_2496_, size_t v_i_2497_, lean_object* v_bs_2498_, lean_object* v___y_2499_, lean_object* v___y_2500_, lean_object* v___y_2501_, lean_object* v___y_2502_, lean_object* v___y_2503_){
_start:
{
uint8_t v___x_2505_; 
v___x_2505_ = lean_usize_dec_lt(v_i_2497_, v_sz_2496_);
if (v___x_2505_ == 0)
{
uint8_t v_tag_2506_; 
lean_dec_ref(v_post_2492_);
lean_dec_ref(v_pre_2491_);
v_tag_2506_ = 0;
struct lean_results_1 _res = {v_bs_2498_, v_tag_2506_};
return _res;
}
else
{
lean_object* v_v_2507_; lean_object* v___x_2508_; lean_object* v_bs_x27_2509_; lean_object* v___y_2510_; uint8_t v___y_2511_; 
v_v_2507_ = lean_array_uget(v_bs_2498_, v_i_2497_);
v___x_2508_ = lean_unsigned_to_nat(0u);
v_bs_x27_2509_ = lean_array_uset(v_bs_2498_, v_i_2497_, v___x_2508_);
lean_inc_ref(v_post_2492_);
lean_inc_ref(v_pre_2491_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1_spec__1(v_pre_2491_, v_post_2492_, v_usedLetOnly_2493_, v_skipConstInApp_2494_, v_skipInstances_2495_, v_v_2507_, v___y_2499_, v___y_2500_, v___y_2501_, v___y_2502_, v___y_2503_);
v___y_2510_ = _res.v0;
v___y_2511_ = _res.v1;
}
if (v___y_2511_ == 0)
{
size_t v___x_2512_; size_t v___x_2513_; lean_object* v___x_2514_; 
v___x_2512_ = ((size_t)1ULL);
v___x_2513_ = lean_usize_add(v_i_2497_, v___x_2512_);
v___x_2514_ = lean_array_uset(v_bs_x27_2509_, v_i_2497_, v___y_2510_);
v_i_2497_ = v___x_2513_;
v_bs_2498_ = v___x_2514_;
goto _start;
}
else
{
uint8_t v_tag_2517_; 
lean_dec_ref(v_bs_x27_2509_);
lean_dec_ref(v_post_2492_);
lean_dec_ref(v_pre_2491_);
v_tag_2517_ = 1;
struct lean_results_1 _res = {v___y_2510_, v_tag_2517_};
return _res;
}
}
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitPost___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1_spec__1_spec__4(lean_object* v_pre_2518_, lean_object* v_post_2519_, uint8_t v_usedLetOnly_2520_, uint8_t v_skipConstInApp_2521_, uint8_t v_skipInstances_2522_, lean_object* v_e_2523_, lean_object* v_a_2524_, lean_object* v___y_2525_, lean_object* v___y_2526_, lean_object* v___y_2527_, lean_object* v___y_2528_){
_start:
{
lean_object* v___x_2530_; 
lean_inc_ref(v_post_2519_);
lean_inc(v___y_2528_);
lean_inc_ref(v___y_2527_);
lean_inc(v___y_2526_);
lean_inc_ref(v___y_2525_);
lean_inc_ref(v_e_2523_);
v___x_2530_ = lean_apply_6(v_post_2519_, v_e_2523_, v___y_2525_, v___y_2526_, v___y_2527_, v___y_2528_, lean_box(0));
if (lean_ptr_tag(v___x_2530_) == 0)
{
lean_object* v_a_2531_; 
v_a_2531_ = lean_ctor_get(v___x_2530_, 0);
lean_inc(v_a_2531_);
lean_dec_ref_known(v___x_2530_, 1);
switch(lean_obj_tag(v_a_2531_))
{
case 0:
{
lean_object* v_e_2532_; uint8_t v_tag_2533_; 
lean_dec_ref(v_e_2523_);
lean_dec_ref(v_post_2519_);
lean_dec_ref(v_pre_2518_);
v_e_2532_ = lean_ctor_get(v_a_2531_, 0);
lean_inc_ref(v_e_2532_);
lean_dec_ref_known(v_a_2531_, 1);
v_tag_2533_ = 0;
struct lean_results_1 _res = {v_e_2532_, v_tag_2533_};
return _res;
}
case 1:
{
lean_object* v_e_2534_; 
lean_dec_ref(v_e_2523_);
v_e_2534_ = lean_ctor_get(v_a_2531_, 0);
lean_inc_ref(v_e_2534_);
lean_dec_ref_known(v_a_2531_, 1);
return l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1_spec__1(v_pre_2518_, v_post_2519_, v_usedLetOnly_2520_, v_skipConstInApp_2521_, v_skipInstances_2522_, v_e_2534_, v_a_2524_, v___y_2525_, v___y_2526_, v___y_2527_, v___y_2528_);
}
case 2:
{
lean_object* v_e_x3f_2537_; 
lean_dec_ref(v_post_2519_);
lean_dec_ref(v_pre_2518_);
v_e_x3f_2537_ = lean_ctor_get(v_a_2531_, 0);
lean_inc(v_e_x3f_2537_);
lean_dec_ref_known(v_a_2531_, 1);
if (!lean_is_scalar(v_e_x3f_2537_))
{
lean_object* v_val_2539_; uint8_t v_tag_2540_; 
lean_dec_ref(v_e_2523_);
v_val_2539_ = lean_ctor_get(v_e_x3f_2537_, 0);
lean_inc(v_val_2539_);
lean_dec_ref_known(v_e_x3f_2537_, 1);
v_tag_2540_ = 0;
struct lean_results_1 _res = {v_val_2539_, v_tag_2540_};
return _res;
}
else
{
uint8_t v_tag_2538_; 
v_tag_2538_ = 0;
struct lean_results_1 _res = {v_e_2523_, v_tag_2538_};
return _res;
}
}
default: LEAN_UNREACHABLE();
}
}
else
{
lean_object* v_a_2541_; uint8_t v_tag_2542_; 
lean_dec_ref(v_e_2523_);
lean_dec_ref(v_post_2519_);
lean_dec_ref(v_pre_2518_);
v_a_2541_ = lean_ctor_get(v___x_2530_, 0);
lean_inc(v_a_2541_);
lean_dec_ref_known(v___x_2530_, 1);
v_tag_2542_ = 1;
struct lean_results_1 _res = {v_a_2541_, v_tag_2542_};
return _res;
}
}
}
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1_spec__1_spec__5___redArg___lam__0(lean_object* v_pre_2543_, lean_object* v_post_2544_, uint8_t v_usedLetOnly_2545_, uint8_t v_skipConstInApp_2546_, uint8_t v_skipInstances_2547_, lean_object* v___x_2548_, lean_object* v___y_2549_, lean_object* v_b_2550_, lean_object* v_a_2551_, lean_object* v___y_2552_, lean_object* v___y_2553_, lean_object* v___y_2554_, lean_object* v___y_2555_){
_start:
{
lean_object* v___y_2557_; uint8_t v___y_2558_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1_spec__1(v_pre_2543_, v_post_2544_, v_usedLetOnly_2545_, v_skipConstInApp_2546_, v_skipInstances_2547_, v___x_2548_, v___y_2549_, v___y_2552_, v___y_2553_, v___y_2554_, v___y_2555_);
v___y_2557_ = _res.v0;
v___y_2558_ = _res.v1;
}
if (v___y_2558_ == 0)
{
lean_object* v___x_2559_; lean_object* v___x_2560_; uint8_t v_tag_2561_; 
v___x_2559_ = lean_array_fset(v_b_2550_, v_a_2551_, v___y_2557_);
v___x_2560_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2560_, 0, v___x_2559_);
v_tag_2561_ = 0;
struct lean_results_1 _res = {v___x_2560_, v_tag_2561_};
return _res;
}
else
{
uint8_t v_tag_2562_; 
lean_dec_ref(v_b_2550_);
v_tag_2562_ = 1;
struct lean_results_1 _res = {v___y_2557_, v_tag_2562_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1_spec__1_spec__5___redArg___lam__0___boxed(lean_object* v_pre_2563_, lean_object* v_post_2564_, lean_object* v_usedLetOnly_2565_, lean_object* v_skipConstInApp_2566_, lean_object* v_skipInstances_2567_, lean_object* v___x_2568_, lean_object* v___y_2569_, lean_object* v_b_2570_, lean_object* v_a_2571_, lean_object* v___y_2572_, lean_object* v___y_2573_, lean_object* v___y_2574_, lean_object* v___y_2575_, lean_object* v___y_2576_){
_start:
{
uint8_t v_usedLetOnly_boxed_2577_; uint8_t v_skipConstInApp_boxed_2578_; uint8_t v_skipInstances_boxed_2579_; lean_object* v_res_2580_; 
v_usedLetOnly_boxed_2577_ = lean_unbox(v_usedLetOnly_2565_);
v_skipConstInApp_boxed_2578_ = lean_unbox(v_skipConstInApp_2566_);
v_skipInstances_boxed_2579_ = lean_unbox(v_skipInstances_2567_);
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1_spec__1_spec__5___redArg___lam__0(v_pre_2563_, v_post_2564_, v_usedLetOnly_boxed_2577_, v_skipConstInApp_boxed_2578_, v_skipInstances_boxed_2579_, v___x_2568_, v___y_2569_, v_b_2570_, v_a_2571_, v___y_2572_, v___y_2573_, v___y_2574_, v___y_2575_);
v_res_2580_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2580_, 0, _res.v0);
}
lean_dec(v___y_2575_);
lean_dec_ref(v___y_2574_);
lean_dec(v___y_2573_);
lean_dec_ref(v___y_2572_);
lean_dec(v_a_2571_);
lean_dec(v___y_2569_);
return v_res_2580_;
}
}
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1_spec__1_spec__5___redArg(lean_object* v_upperBound_2581_, lean_object* v___x_2582_, lean_object* v_pre_2583_, lean_object* v_post_2584_, uint8_t v_usedLetOnly_2585_, uint8_t v_skipConstInApp_2586_, uint8_t v_skipInstances_2587_, lean_object* v_a_2588_, lean_object* v_b_2589_, lean_object* v___y_2590_, lean_object* v___y_2591_, lean_object* v___y_2592_, lean_object* v___y_2593_, lean_object* v___y_2594_){
_start:
{
lean_object* v___y_2597_; uint8_t v___x_2609_; 
v___x_2609_ = lean_nat_dec_lt(v_a_2588_, v_upperBound_2581_);
if (v___x_2609_ == 0)
{
uint8_t v_tag_2610_; 
lean_dec(v_a_2588_);
lean_dec_ref(v_post_2584_);
lean_dec_ref(v_pre_2583_);
v_tag_2610_ = 0;
struct lean_results_1 _res = {v_b_2589_, v_tag_2610_};
return _res;
}
else
{
lean_object* v___x_2611_; lean_object* v___x_2612_; uint8_t v___x_2613_; 
v___x_2611_ = lean_array_fget_borrowed(v_b_2589_, v_a_2588_);
v___x_2612_ = lean_array_get_size(v___x_2582_);
v___x_2613_ = lean_nat_dec_lt(v_a_2588_, v___x_2612_);
if (v___x_2613_ == 0)
{
lean_object* v___x_2614_; lean_object* v___x_2615_; lean_object* v___x_2616_; lean_object* v___f_2617_; 
lean_inc(v___x_2611_);
v___x_2614_ = lean_box(v_usedLetOnly_2585_);
v___x_2615_ = lean_box(v_skipConstInApp_2586_);
v___x_2616_ = lean_box(v_skipInstances_2587_);
lean_inc(v_a_2588_);
lean_inc(v___y_2590_);
lean_inc_ref(v_post_2584_);
lean_inc_ref(v_pre_2583_);
v___f_2617_ = lean_alloc_closure((void*)(l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1_spec__1_spec__5___redArg___lam__0___boxed), 14, 9);
lean_closure_set(v___f_2617_, 0, v_pre_2583_);
lean_closure_set(v___f_2617_, 1, v_post_2584_);
lean_closure_set(v___f_2617_, 2, v___x_2614_);
lean_closure_set(v___f_2617_, 3, v___x_2615_);
lean_closure_set(v___f_2617_, 4, v___x_2616_);
lean_closure_set(v___f_2617_, 5, v___x_2611_);
lean_closure_set(v___f_2617_, 6, v___y_2590_);
lean_closure_set(v___f_2617_, 7, v_b_2589_);
lean_closure_set(v___f_2617_, 8, v_a_2588_);
v___y_2597_ = v___f_2617_;
goto v___jp_2596_;
}
else
{
lean_object* v___x_2618_; uint8_t v_isInstance_2619_; 
v___x_2618_ = lean_array_fget_borrowed(v___x_2582_, v_a_2588_);
v_isInstance_2619_ = lean_ctor_get_uint8(v___x_2618_, sizeof(void*)*1 + 4);
if (v_isInstance_2619_ == 0)
{
lean_object* v___x_2620_; lean_object* v___x_2621_; lean_object* v___x_2622_; lean_object* v___f_2623_; 
lean_inc(v___x_2611_);
v___x_2620_ = lean_box(v_usedLetOnly_2585_);
v___x_2621_ = lean_box(v_skipConstInApp_2586_);
v___x_2622_ = lean_box(v_skipInstances_2587_);
lean_inc(v_a_2588_);
lean_inc(v___y_2590_);
lean_inc_ref(v_post_2584_);
lean_inc_ref(v_pre_2583_);
v___f_2623_ = lean_alloc_closure((void*)(l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1_spec__1_spec__5___redArg___lam__0___boxed), 14, 9);
lean_closure_set(v___f_2623_, 0, v_pre_2583_);
lean_closure_set(v___f_2623_, 1, v_post_2584_);
lean_closure_set(v___f_2623_, 2, v___x_2620_);
lean_closure_set(v___f_2623_, 3, v___x_2621_);
lean_closure_set(v___f_2623_, 4, v___x_2622_);
lean_closure_set(v___f_2623_, 5, v___x_2611_);
lean_closure_set(v___f_2623_, 6, v___y_2590_);
lean_closure_set(v___f_2623_, 7, v_b_2589_);
lean_closure_set(v___f_2623_, 8, v_a_2588_);
v___y_2597_ = v___f_2623_;
goto v___jp_2596_;
}
else
{
lean_object* v___x_2624_; lean_object* v___f_2625_; 
v___x_2624_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2624_, 0, v_b_2589_);
v___f_2625_ = lean_alloc_closure((void*)(l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1_spec__1_spec__5___redArg___lam__2___boxed), 6, 1);
lean_closure_set(v___f_2625_, 0, v___x_2624_);
v___y_2597_ = v___f_2625_;
goto v___jp_2596_;
}
}
}
v___jp_2596_:
{
lean_object* v___x_2598_; 
lean_inc(v___y_2594_);
lean_inc_ref(v___y_2593_);
lean_inc(v___y_2592_);
lean_inc_ref(v___y_2591_);
v___x_2598_ = lean_apply_5(v___y_2597_, v___y_2591_, v___y_2592_, v___y_2593_, v___y_2594_, lean_box(0));
if (lean_ptr_tag(v___x_2598_) == 0)
{
lean_object* v_a_2599_; 
v_a_2599_ = lean_ctor_get(v___x_2598_, 0);
lean_inc(v_a_2599_);
lean_dec_ref_known(v___x_2598_, 1);
if (lean_obj_tag(v_a_2599_) == 0)
{
lean_object* v_a_2600_; uint8_t v_tag_2601_; 
lean_dec(v_a_2588_);
lean_dec_ref(v_post_2584_);
lean_dec_ref(v_pre_2583_);
v_a_2600_ = lean_ctor_get(v_a_2599_, 0);
lean_inc(v_a_2600_);
lean_dec_ref_known(v_a_2599_, 1);
v_tag_2601_ = 0;
struct lean_results_1 _res = {v_a_2600_, v_tag_2601_};
return _res;
}
else
{
lean_object* v_a_2602_; lean_object* v___x_2603_; lean_object* v___x_2604_; 
v_a_2602_ = lean_ctor_get(v_a_2599_, 0);
lean_inc(v_a_2602_);
lean_dec_ref_known(v_a_2599_, 1);
v___x_2603_ = lean_unsigned_to_nat(1u);
v___x_2604_ = lean_nat_add(v_a_2588_, v___x_2603_);
lean_dec(v_a_2588_);
v_a_2588_ = v___x_2604_;
v_b_2589_ = v_a_2602_;
goto _start;
}
}
else
{
lean_object* v_a_2607_; uint8_t v_tag_2608_; 
lean_dec(v_a_2588_);
lean_dec_ref(v_post_2584_);
lean_dec_ref(v_pre_2583_);
v_a_2607_ = lean_ctor_get(v___x_2598_, 0);
lean_inc(v_a_2607_);
lean_dec_ref_known(v___x_2598_, 1);
v_tag_2608_ = 1;
struct lean_results_1 _res = {v_a_2607_, v_tag_2608_};
return _res;
}
}
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLambda___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1_spec__1_spec__7___lam__0(lean_object* v_fvars_2626_, lean_object* v_pre_2627_, lean_object* v_post_2628_, uint8_t v_usedLetOnly_2629_, uint8_t v_skipConstInApp_2630_, uint8_t v_skipInstances_2631_, lean_object* v_body_2632_, lean_object* v_x_2633_, lean_object* v___y_2634_, lean_object* v___y_2635_, lean_object* v___y_2636_, lean_object* v___y_2637_, lean_object* v___y_2638_){
_start:
{
lean_object* v___x_2640_; 
v___x_2640_ = lean_array_push(v_fvars_2626_, v_x_2633_);
return l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLambda___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1_spec__1_spec__7(v_pre_2627_, v_post_2628_, v_usedLetOnly_2629_, v_skipConstInApp_2630_, v_skipInstances_2631_, v___x_2640_, v_body_2632_, v___y_2634_, v___y_2635_, v___y_2636_, v___y_2637_, v___y_2638_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLambda___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1_spec__1_spec__7___lam__0___boxed(lean_object* v_fvars_2643_, lean_object* v_pre_2644_, lean_object* v_post_2645_, lean_object* v_usedLetOnly_2646_, lean_object* v_skipConstInApp_2647_, lean_object* v_skipInstances_2648_, lean_object* v_body_2649_, lean_object* v_x_2650_, lean_object* v___y_2651_, lean_object* v___y_2652_, lean_object* v___y_2653_, lean_object* v___y_2654_, lean_object* v___y_2655_, lean_object* v___y_2656_){
_start:
{
uint8_t v_usedLetOnly_boxed_2657_; uint8_t v_skipConstInApp_boxed_2658_; uint8_t v_skipInstances_boxed_2659_; lean_object* v_res_2660_; 
v_usedLetOnly_boxed_2657_ = lean_unbox(v_usedLetOnly_2646_);
v_skipConstInApp_boxed_2658_ = lean_unbox(v_skipConstInApp_2647_);
v_skipInstances_boxed_2659_ = lean_unbox(v_skipInstances_2648_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLambda___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1_spec__1_spec__7___lam__0(v_fvars_2643_, v_pre_2644_, v_post_2645_, v_usedLetOnly_boxed_2657_, v_skipConstInApp_boxed_2658_, v_skipInstances_boxed_2659_, v_body_2649_, v_x_2650_, v___y_2651_, v___y_2652_, v___y_2653_, v___y_2654_, v___y_2655_);
v_res_2660_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2660_, 0, _res.v0);
}
lean_dec(v___y_2655_);
lean_dec_ref(v___y_2654_);
lean_dec(v___y_2653_);
lean_dec_ref(v___y_2652_);
lean_dec(v___y_2651_);
return v_res_2660_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLambda___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1_spec__1_spec__7(lean_object* v_pre_2661_, lean_object* v_post_2662_, uint8_t v_usedLetOnly_2663_, uint8_t v_skipConstInApp_2664_, uint8_t v_skipInstances_2665_, lean_object* v_fvars_2666_, lean_object* v_e_2667_, lean_object* v_a_2668_, lean_object* v___y_2669_, lean_object* v___y_2670_, lean_object* v___y_2671_, lean_object* v___y_2672_){
_start:
{
if (lean_ptr_tag(v_e_2667_) == 6)
{
lean_object* v_binderName_2674_; lean_object* v_binderType_2675_; lean_object* v_body_2676_; uint8_t v_binderInfo_2677_; lean_object* v___x_2678_; lean_object* v___x_2679_; lean_object* v___x_2680_; lean_object* v___f_2681_; lean_object* v___x_2682_; lean_object* v___y_2683_; uint8_t v___y_2684_; 
v_binderName_2674_ = lean_ctor_get(v_e_2667_, 0);
lean_inc(v_binderName_2674_);
v_binderType_2675_ = lean_ctor_get(v_e_2667_, 1);
lean_inc_ref(v_binderType_2675_);
v_body_2676_ = lean_ctor_get(v_e_2667_, 2);
lean_inc_ref(v_body_2676_);
v_binderInfo_2677_ = lean_ctor_get_uint8(v_e_2667_, sizeof(void*)*3 + 8);
lean_dec_ref_known(v_e_2667_, 3);
v___x_2678_ = lean_box(v_usedLetOnly_2663_);
v___x_2679_ = lean_box(v_skipConstInApp_2664_);
v___x_2680_ = lean_box(v_skipInstances_2665_);
lean_inc_ref(v_post_2662_);
lean_inc_ref(v_pre_2661_);
lean_inc_ref(v_fvars_2666_);
v___f_2681_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLambda___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1_spec__1_spec__7___lam__0___boxed), 14, 7);
lean_closure_set(v___f_2681_, 0, v_fvars_2666_);
lean_closure_set(v___f_2681_, 1, v_pre_2661_);
lean_closure_set(v___f_2681_, 2, v_post_2662_);
lean_closure_set(v___f_2681_, 3, v___x_2678_);
lean_closure_set(v___f_2681_, 4, v___x_2679_);
lean_closure_set(v___f_2681_, 5, v___x_2680_);
lean_closure_set(v___f_2681_, 6, v_body_2676_);
v___x_2682_ = lean_expr_instantiate_rev(v_binderType_2675_, v_fvars_2666_);
lean_dec_ref(v_fvars_2666_);
lean_dec_ref(v_binderType_2675_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1_spec__1(v_pre_2661_, v_post_2662_, v_usedLetOnly_2663_, v_skipConstInApp_2664_, v_skipInstances_2665_, v___x_2682_, v_a_2668_, v___y_2669_, v___y_2670_, v___y_2671_, v___y_2672_);
v___y_2683_ = _res.v0;
v___y_2684_ = _res.v1;
}
if (v___y_2684_ == 0)
{
uint8_t v___x_2685_; 
v___x_2685_ = 0;
return l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitForall___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1_spec__1_spec__6_spec__8___redArg(v_binderName_2674_, v_binderInfo_2677_, v___y_2683_, v___f_2681_, v___x_2685_, v_a_2668_, v___y_2669_, v___y_2670_, v___y_2671_, v___y_2672_);
}
else
{
lean_dec_ref(v___f_2681_);
lean_dec(v_binderName_2674_);
struct lean_results_1 _res = {v___y_2683_, v___y_2684_};
return _res;
}
}
else
{
lean_object* v___x_2688_; lean_object* v___y_2689_; uint8_t v___y_2690_; 
v___x_2688_ = lean_expr_instantiate_rev(v_e_2667_, v_fvars_2666_);
lean_dec_ref(v_e_2667_);
lean_inc_ref(v_post_2662_);
lean_inc_ref(v_pre_2661_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1_spec__1(v_pre_2661_, v_post_2662_, v_usedLetOnly_2663_, v_skipConstInApp_2664_, v_skipInstances_2665_, v___x_2688_, v_a_2668_, v___y_2669_, v___y_2670_, v___y_2671_, v___y_2672_);
v___y_2689_ = _res.v0;
v___y_2690_ = _res.v1;
}
if (v___y_2690_ == 0)
{
uint8_t v___x_2691_; uint8_t v___x_2692_; uint8_t v___x_2693_; lean_object* v___y_2694_; uint8_t v___y_2695_; 
v___x_2691_ = 0;
v___x_2692_ = 1;
v___x_2693_ = 1;
{
struct lean_results_1 _res = l_Lean_Meta_mkLambdaFVars(v_fvars_2666_, v___y_2689_, v___x_2691_, v_usedLetOnly_2663_, v___x_2691_, v___x_2692_, v___x_2693_, v___y_2669_, v___y_2670_, v___y_2671_, v___y_2672_);
v___y_2694_ = _res.v0;
v___y_2695_ = _res.v1;
}
lean_dec_ref(v_fvars_2666_);
if (v___y_2695_ == 0)
{
return l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitPost___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1_spec__1_spec__4(v_pre_2661_, v_post_2662_, v_usedLetOnly_2663_, v_skipConstInApp_2664_, v_skipInstances_2665_, v___y_2694_, v_a_2668_, v___y_2669_, v___y_2670_, v___y_2671_, v___y_2672_);
}
else
{
lean_dec_ref(v_post_2662_);
lean_dec_ref(v_pre_2661_);
struct lean_results_1 _res = {v___y_2694_, v___y_2695_};
return _res;
}
}
else
{
lean_dec_ref(v_fvars_2666_);
lean_dec_ref(v_post_2662_);
lean_dec_ref(v_pre_2661_);
struct lean_results_1 _res = {v___y_2689_, v___y_2690_};
return _res;
}
}
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLet___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1_spec__1_spec__8___lam__0(lean_object* v_fvars_2698_, lean_object* v_pre_2699_, lean_object* v_post_2700_, uint8_t v_usedLetOnly_2701_, uint8_t v_skipConstInApp_2702_, uint8_t v_skipInstances_2703_, lean_object* v_body_2704_, lean_object* v_x_2705_, lean_object* v___y_2706_, lean_object* v___y_2707_, lean_object* v___y_2708_, lean_object* v___y_2709_, lean_object* v___y_2710_){
_start:
{
lean_object* v___x_2712_; 
v___x_2712_ = lean_array_push(v_fvars_2698_, v_x_2705_);
return l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLet___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1_spec__1_spec__8(v_pre_2699_, v_post_2700_, v_usedLetOnly_2701_, v_skipConstInApp_2702_, v_skipInstances_2703_, v___x_2712_, v_body_2704_, v___y_2706_, v___y_2707_, v___y_2708_, v___y_2709_, v___y_2710_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLet___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1_spec__1_spec__8___lam__0___boxed(lean_object* v_fvars_2715_, lean_object* v_pre_2716_, lean_object* v_post_2717_, lean_object* v_usedLetOnly_2718_, lean_object* v_skipConstInApp_2719_, lean_object* v_skipInstances_2720_, lean_object* v_body_2721_, lean_object* v_x_2722_, lean_object* v___y_2723_, lean_object* v___y_2724_, lean_object* v___y_2725_, lean_object* v___y_2726_, lean_object* v___y_2727_, lean_object* v___y_2728_){
_start:
{
uint8_t v_usedLetOnly_boxed_2729_; uint8_t v_skipConstInApp_boxed_2730_; uint8_t v_skipInstances_boxed_2731_; lean_object* v_res_2732_; 
v_usedLetOnly_boxed_2729_ = lean_unbox(v_usedLetOnly_2718_);
v_skipConstInApp_boxed_2730_ = lean_unbox(v_skipConstInApp_2719_);
v_skipInstances_boxed_2731_ = lean_unbox(v_skipInstances_2720_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLet___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1_spec__1_spec__8___lam__0(v_fvars_2715_, v_pre_2716_, v_post_2717_, v_usedLetOnly_boxed_2729_, v_skipConstInApp_boxed_2730_, v_skipInstances_boxed_2731_, v_body_2721_, v_x_2722_, v___y_2723_, v___y_2724_, v___y_2725_, v___y_2726_, v___y_2727_);
v_res_2732_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2732_, 0, _res.v0);
}
lean_dec(v___y_2727_);
lean_dec_ref(v___y_2726_);
lean_dec(v___y_2725_);
lean_dec_ref(v___y_2724_);
lean_dec(v___y_2723_);
return v_res_2732_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLet___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1_spec__1_spec__8(lean_object* v_pre_2733_, lean_object* v_post_2734_, uint8_t v_usedLetOnly_2735_, uint8_t v_skipConstInApp_2736_, uint8_t v_skipInstances_2737_, lean_object* v_fvars_2738_, lean_object* v_e_2739_, lean_object* v_a_2740_, lean_object* v___y_2741_, lean_object* v___y_2742_, lean_object* v___y_2743_, lean_object* v___y_2744_){
_start:
{
if (lean_ptr_tag(v_e_2739_) == 8)
{
lean_object* v_declName_2746_; lean_object* v_type_2747_; lean_object* v_value_2748_; lean_object* v_body_2749_; uint8_t v_nondep_2750_; lean_object* v___x_2751_; lean_object* v___x_2752_; lean_object* v___x_2753_; lean_object* v___f_2754_; lean_object* v___x_2755_; lean_object* v___y_2756_; uint8_t v___y_2757_; 
v_declName_2746_ = lean_ctor_get(v_e_2739_, 0);
lean_inc(v_declName_2746_);
v_type_2747_ = lean_ctor_get(v_e_2739_, 1);
lean_inc_ref(v_type_2747_);
v_value_2748_ = lean_ctor_get(v_e_2739_, 2);
lean_inc_ref(v_value_2748_);
v_body_2749_ = lean_ctor_get(v_e_2739_, 3);
lean_inc_ref(v_body_2749_);
v_nondep_2750_ = lean_ctor_get_uint8(v_e_2739_, sizeof(void*)*4 + 8);
lean_dec_ref_known(v_e_2739_, 4);
v___x_2751_ = lean_box(v_usedLetOnly_2735_);
v___x_2752_ = lean_box(v_skipConstInApp_2736_);
v___x_2753_ = lean_box(v_skipInstances_2737_);
lean_inc_ref_n(v_post_2734_, 2);
lean_inc_ref_n(v_pre_2733_, 2);
lean_inc_ref(v_fvars_2738_);
v___f_2754_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLet___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1_spec__1_spec__8___lam__0___boxed), 14, 7);
lean_closure_set(v___f_2754_, 0, v_fvars_2738_);
lean_closure_set(v___f_2754_, 1, v_pre_2733_);
lean_closure_set(v___f_2754_, 2, v_post_2734_);
lean_closure_set(v___f_2754_, 3, v___x_2751_);
lean_closure_set(v___f_2754_, 4, v___x_2752_);
lean_closure_set(v___f_2754_, 5, v___x_2753_);
lean_closure_set(v___f_2754_, 6, v_body_2749_);
v___x_2755_ = lean_expr_instantiate_rev(v_type_2747_, v_fvars_2738_);
lean_dec_ref(v_type_2747_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1_spec__1(v_pre_2733_, v_post_2734_, v_usedLetOnly_2735_, v_skipConstInApp_2736_, v_skipInstances_2737_, v___x_2755_, v_a_2740_, v___y_2741_, v___y_2742_, v___y_2743_, v___y_2744_);
v___y_2756_ = _res.v0;
v___y_2757_ = _res.v1;
}
if (v___y_2757_ == 0)
{
lean_object* v___x_2758_; lean_object* v___y_2759_; uint8_t v___y_2760_; 
v___x_2758_ = lean_expr_instantiate_rev(v_value_2748_, v_fvars_2738_);
lean_dec_ref(v_fvars_2738_);
lean_dec_ref(v_value_2748_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1_spec__1(v_pre_2733_, v_post_2734_, v_usedLetOnly_2735_, v_skipConstInApp_2736_, v_skipInstances_2737_, v___x_2758_, v_a_2740_, v___y_2741_, v___y_2742_, v___y_2743_, v___y_2744_);
v___y_2759_ = _res.v0;
v___y_2760_ = _res.v1;
}
if (v___y_2760_ == 0)
{
uint8_t v___x_2761_; 
v___x_2761_ = 0;
return l_Lean_Meta_withLetDecl___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLet___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1_spec__1_spec__8_spec__11___redArg(v_declName_2746_, v___y_2756_, v___y_2759_, v___f_2754_, v_nondep_2750_, v___x_2761_, v_a_2740_, v___y_2741_, v___y_2742_, v___y_2743_, v___y_2744_);
}
else
{
lean_dec(v___y_2756_);
lean_dec_ref(v___f_2754_);
lean_dec(v_declName_2746_);
struct lean_results_1 _res = {v___y_2759_, v___y_2760_};
return _res;
}
}
else
{
lean_dec_ref(v___f_2754_);
lean_dec_ref(v_value_2748_);
lean_dec(v_declName_2746_);
lean_dec_ref(v_fvars_2738_);
lean_dec_ref(v_post_2734_);
lean_dec_ref(v_pre_2733_);
struct lean_results_1 _res = {v___y_2756_, v___y_2757_};
return _res;
}
}
else
{
lean_object* v___x_2764_; lean_object* v___y_2765_; uint8_t v___y_2766_; 
v___x_2764_ = lean_expr_instantiate_rev(v_e_2739_, v_fvars_2738_);
lean_dec_ref(v_e_2739_);
lean_inc_ref(v_post_2734_);
lean_inc_ref(v_pre_2733_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1_spec__1(v_pre_2733_, v_post_2734_, v_usedLetOnly_2735_, v_skipConstInApp_2736_, v_skipInstances_2737_, v___x_2764_, v_a_2740_, v___y_2741_, v___y_2742_, v___y_2743_, v___y_2744_);
v___y_2765_ = _res.v0;
v___y_2766_ = _res.v1;
}
if (v___y_2766_ == 0)
{
uint8_t v___x_2767_; uint8_t v___x_2768_; lean_object* v___y_2769_; uint8_t v___y_2770_; 
v___x_2767_ = 0;
v___x_2768_ = 1;
{
struct lean_results_1 _res = l_Lean_Meta_mkLetFVars(v_fvars_2738_, v___y_2765_, v_usedLetOnly_2735_, v___x_2767_, v___x_2768_, v___y_2741_, v___y_2742_, v___y_2743_, v___y_2744_);
v___y_2769_ = _res.v0;
v___y_2770_ = _res.v1;
}
lean_dec_ref(v_fvars_2738_);
if (v___y_2770_ == 0)
{
return l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitPost___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1_spec__1_spec__4(v_pre_2733_, v_post_2734_, v_usedLetOnly_2735_, v_skipConstInApp_2736_, v_skipInstances_2737_, v___y_2769_, v_a_2740_, v___y_2741_, v___y_2742_, v___y_2743_, v___y_2744_);
}
else
{
lean_dec_ref(v_post_2734_);
lean_dec_ref(v_pre_2733_);
struct lean_results_1 _res = {v___y_2769_, v___y_2770_};
return _res;
}
}
else
{
lean_dec_ref(v_fvars_2738_);
lean_dec_ref(v_post_2734_);
lean_dec_ref(v_pre_2733_);
struct lean_results_1 _res = {v___y_2765_, v___y_2766_};
return _res;
}
}
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1_spec__1___lam__1(uint8_t v_skipInstances_2773_, lean_object* v_pre_2774_, lean_object* v_post_2775_, uint8_t v_usedLetOnly_2776_, uint8_t v_skipConstInApp_2777_, lean_object* v___x_2778_, lean_object* v_e_2779_, lean_object* v___y_2780_, lean_object* v___y_2781_, lean_object* v___y_2782_, lean_object* v___y_2783_, lean_object* v___y_2784_){
_start:
{
lean_object* v___y_2787_; lean_object* v_f_2788_; lean_object* v___y_2789_; lean_object* v___y_2810_; uint8_t v___y_2811_; 
{
struct lean_results_1 _res = l_Lean_Core_checkSystem(v___x_2778_, v___y_2783_, v___y_2784_);
v___y_2810_ = _res.v0;
v___y_2811_ = _res.v1;
}
if (v___y_2811_ == 0)
{
lean_object* v___x_2812_; 
lean_dec(v___y_2810_);
lean_inc_ref(v_pre_2774_);
lean_inc(v___y_2784_);
lean_inc_ref(v___y_2783_);
lean_inc(v___y_2782_);
lean_inc_ref(v___y_2781_);
lean_inc_ref(v_e_2779_);
v___x_2812_ = lean_apply_6(v_pre_2774_, v_e_2779_, v___y_2781_, v___y_2782_, v___y_2783_, v___y_2784_, lean_box(0));
if (lean_ptr_tag(v___x_2812_) == 0)
{
lean_object* v_a_2813_; lean_object* v___y_2815_; lean_object* v___y_2816_; lean_object* v___y_2817_; lean_object* v_f_2821_; lean_object* v_args_2822_; lean_object* v___y_2823_; lean_object* v___y_2826_; 
v_a_2813_ = lean_ctor_get(v___x_2812_, 0);
lean_inc(v_a_2813_);
lean_dec_ref_known(v___x_2812_, 1);
switch(lean_obj_tag(v_a_2813_))
{
case 0:
{
lean_object* v_e_2868_; uint8_t v_tag_2869_; 
lean_dec_ref(v_e_2779_);
lean_dec_ref(v_post_2775_);
lean_dec_ref(v_pre_2774_);
v_e_2868_ = lean_ctor_get(v_a_2813_, 0);
lean_inc_ref(v_e_2868_);
lean_dec_ref_known(v_a_2813_, 1);
v_tag_2869_ = 0;
struct lean_results_1 _res = {v_e_2868_, v_tag_2869_};
return _res;
}
case 1:
{
lean_object* v_e_2870_; 
lean_dec_ref(v_e_2779_);
v_e_2870_ = lean_ctor_get(v_a_2813_, 0);
lean_inc_ref(v_e_2870_);
lean_dec_ref_known(v_a_2813_, 1);
return l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1_spec__1(v_pre_2774_, v_post_2775_, v_usedLetOnly_2776_, v_skipConstInApp_2777_, v_skipInstances_2773_, v_e_2870_, v___y_2780_, v___y_2781_, v___y_2782_, v___y_2783_, v___y_2784_);
}
case 2:
{
lean_object* v_e_x3f_2873_; 
v_e_x3f_2873_ = lean_ctor_get(v_a_2813_, 0);
lean_inc(v_e_x3f_2873_);
lean_dec_ref_known(v_a_2813_, 1);
if (!lean_is_scalar(v_e_x3f_2873_))
{
lean_object* v_val_2874_; 
lean_dec_ref(v_e_2779_);
v_val_2874_ = lean_ctor_get(v_e_x3f_2873_, 0);
lean_inc(v_val_2874_);
lean_dec_ref_known(v_e_x3f_2873_, 1);
v___y_2826_ = v_val_2874_;
goto v___jp_2825_;
}
else
{
v___y_2826_ = v_e_2779_;
goto v___jp_2825_;
}
}
default: LEAN_UNREACHABLE();
}
v___jp_2814_:
{
lean_object* v___y_2818_; uint8_t v___y_2819_; 
lean_inc_ref(v_post_2775_);
lean_inc_ref(v_pre_2774_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1_spec__1(v_pre_2774_, v_post_2775_, v_usedLetOnly_2776_, v_skipConstInApp_2777_, v_skipInstances_2773_, v___y_2816_, v___y_2817_, v___y_2781_, v___y_2782_, v___y_2783_, v___y_2784_);
v___y_2818_ = _res.v0;
v___y_2819_ = _res.v1;
}
if (v___y_2819_ == 0)
{
v___y_2787_ = v___y_2815_;
v_f_2788_ = v___y_2818_;
v___y_2789_ = v___y_2817_;
goto v___jp_2786_;
}
else
{
lean_dec_ref(v___y_2815_);
lean_dec_ref(v_post_2775_);
lean_dec_ref(v_pre_2774_);
struct lean_results_1 _res = {v___y_2818_, v___y_2819_};
return _res;
}
}
v___jp_2820_:
{
if (v_skipConstInApp_2777_ == 0)
{
v___y_2815_ = v_args_2822_;
v___y_2816_ = v_f_2821_;
v___y_2817_ = v___y_2823_;
goto v___jp_2814_;
}
else
{
uint8_t v___x_2824_; 
v___x_2824_ = l_Lean_Expr_isConst(v_f_2821_);
if (v___x_2824_ == 0)
{
v___y_2815_ = v_args_2822_;
v___y_2816_ = v_f_2821_;
v___y_2817_ = v___y_2823_;
goto v___jp_2814_;
}
else
{
v___y_2787_ = v_args_2822_;
v_f_2788_ = v_f_2821_;
v___y_2789_ = v___y_2823_;
goto v___jp_2786_;
}
}
}
v___jp_2825_:
{
switch(lean_ptr_tag(v___y_2826_))
{
case 7:
{
lean_object* v___x_2827_; 
v___x_2827_ = ((lean_object*)(l___private_Lean_Meta_Structure_0__Lean_Meta_etaStruct_x3f_getProjectedExpr___closed__0));
return l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitForall___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1_spec__1_spec__6(v_pre_2774_, v_post_2775_, v_usedLetOnly_2776_, v_skipConstInApp_2777_, v_skipInstances_2773_, v___x_2827_, v___y_2826_, v___y_2780_, v___y_2781_, v___y_2782_, v___y_2783_, v___y_2784_);
}
case 6:
{
lean_object* v___x_2830_; 
v___x_2830_ = ((lean_object*)(l___private_Lean_Meta_Structure_0__Lean_Meta_etaStruct_x3f_getProjectedExpr___closed__0));
return l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLambda___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1_spec__1_spec__7(v_pre_2774_, v_post_2775_, v_usedLetOnly_2776_, v_skipConstInApp_2777_, v_skipInstances_2773_, v___x_2830_, v___y_2826_, v___y_2780_, v___y_2781_, v___y_2782_, v___y_2783_, v___y_2784_);
}
case 8:
{
lean_object* v___x_2833_; 
v___x_2833_ = ((lean_object*)(l___private_Lean_Meta_Structure_0__Lean_Meta_etaStruct_x3f_getProjectedExpr___closed__0));
return l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLet___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1_spec__1_spec__8(v_pre_2774_, v_post_2775_, v_usedLetOnly_2776_, v_skipConstInApp_2777_, v_skipInstances_2773_, v___x_2833_, v___y_2826_, v___y_2780_, v___y_2781_, v___y_2782_, v___y_2783_, v___y_2784_);
}
case 5:
{
lean_object* v___x_2836_; uint8_t v___x_2837_; 
v___x_2836_ = l_Lean_Expr_getAppFn(v___y_2826_);
v___x_2837_ = l_Lean_Expr_isApp(v___y_2826_);
if (v___x_2837_ == 0)
{
lean_object* v___x_2838_; 
lean_dec_ref_known(v___y_2826_, 2);
v___x_2838_ = ((lean_object*)(l___private_Lean_Meta_Structure_0__Lean_Meta_etaStruct_x3f_getProjectedExpr___closed__0));
v_f_2821_ = v___x_2836_;
v_args_2822_ = v___x_2838_;
v___y_2823_ = v___y_2780_;
goto v___jp_2820_;
}
else
{
lean_object* v___x_2839_; lean_object* v___x_2840_; 
v___x_2839_ = l_Lean_Expr_getAppNumArgs(v___y_2826_);
v___x_2840_ = l___private_Lean_Expr_0__Lean_Expr_getAppArgsAux(v___x_2839_, v___y_2826_);
lean_dec_ref_known(v___y_2826_, 2);
lean_dec(v___x_2839_);
v_f_2821_ = v___x_2836_;
v_args_2822_ = v___x_2840_;
v___y_2823_ = v___y_2780_;
goto v___jp_2820_;
}
}
case 10:
{
lean_object* v_data_2841_; lean_object* v_expr_2842_; lean_object* v___y_2843_; uint8_t v___y_2844_; 
v_data_2841_ = lean_ctor_get(v___y_2826_, 0);
v_expr_2842_ = lean_ctor_get(v___y_2826_, 1);
lean_inc_ref(v_expr_2842_);
lean_inc_ref(v_post_2775_);
lean_inc_ref(v_pre_2774_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1_spec__1(v_pre_2774_, v_post_2775_, v_usedLetOnly_2776_, v_skipConstInApp_2777_, v_skipInstances_2773_, v_expr_2842_, v___y_2780_, v___y_2781_, v___y_2782_, v___y_2783_, v___y_2784_);
v___y_2843_ = _res.v0;
v___y_2844_ = _res.v1;
}
if (v___y_2844_ == 0)
{
size_t v___x_2845_; size_t v___x_2846_; uint8_t v___x_2847_; 
v___x_2845_ = lean_ptr_addr(v_expr_2842_);
v___x_2846_ = lean_ptr_addr(v___y_2843_);
v___x_2847_ = lean_usize_dec_eq(v___x_2845_, v___x_2846_);
if (v___x_2847_ == 0)
{
lean_object* v___x_2848_; 
lean_inc(v_data_2841_);
lean_dec_ref_known(v___y_2826_, 2);
v___x_2848_ = l_Lean_Expr_mdata___override(v_data_2841_, v___y_2843_);
return l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitPost___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1_spec__1_spec__4(v_pre_2774_, v_post_2775_, v_usedLetOnly_2776_, v_skipConstInApp_2777_, v_skipInstances_2773_, v___x_2848_, v___y_2780_, v___y_2781_, v___y_2782_, v___y_2783_, v___y_2784_);
}
else
{
lean_dec(v___y_2843_);
return l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitPost___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1_spec__1_spec__4(v_pre_2774_, v_post_2775_, v_usedLetOnly_2776_, v_skipConstInApp_2777_, v_skipInstances_2773_, v___y_2826_, v___y_2780_, v___y_2781_, v___y_2782_, v___y_2783_, v___y_2784_);
}
}
else
{
lean_dec_ref_known(v___y_2826_, 2);
lean_dec_ref(v_post_2775_);
lean_dec_ref(v_pre_2774_);
struct lean_results_1 _res = {v___y_2843_, v___y_2844_};
return _res;
}
}
case 11:
{
lean_object* v_typeName_2853_; lean_object* v_idx_2854_; lean_object* v_struct_2855_; lean_object* v___y_2856_; uint8_t v___y_2857_; 
v_typeName_2853_ = lean_ctor_get(v___y_2826_, 0);
v_idx_2854_ = lean_ctor_get(v___y_2826_, 1);
v_struct_2855_ = lean_ctor_get(v___y_2826_, 2);
lean_inc_ref(v_struct_2855_);
lean_inc_ref(v_post_2775_);
lean_inc_ref(v_pre_2774_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1_spec__1(v_pre_2774_, v_post_2775_, v_usedLetOnly_2776_, v_skipConstInApp_2777_, v_skipInstances_2773_, v_struct_2855_, v___y_2780_, v___y_2781_, v___y_2782_, v___y_2783_, v___y_2784_);
v___y_2856_ = _res.v0;
v___y_2857_ = _res.v1;
}
if (v___y_2857_ == 0)
{
size_t v___x_2858_; size_t v___x_2859_; uint8_t v___x_2860_; 
v___x_2858_ = lean_ptr_addr(v_struct_2855_);
v___x_2859_ = lean_ptr_addr(v___y_2856_);
v___x_2860_ = lean_usize_dec_eq(v___x_2858_, v___x_2859_);
if (v___x_2860_ == 0)
{
lean_object* v___x_2861_; 
lean_inc(v_idx_2854_);
lean_inc(v_typeName_2853_);
lean_dec_ref_known(v___y_2826_, 3);
v___x_2861_ = l_Lean_Expr_proj___override(v_typeName_2853_, v_idx_2854_, v___y_2856_);
return l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitPost___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1_spec__1_spec__4(v_pre_2774_, v_post_2775_, v_usedLetOnly_2776_, v_skipConstInApp_2777_, v_skipInstances_2773_, v___x_2861_, v___y_2780_, v___y_2781_, v___y_2782_, v___y_2783_, v___y_2784_);
}
else
{
lean_dec(v___y_2856_);
return l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitPost___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1_spec__1_spec__4(v_pre_2774_, v_post_2775_, v_usedLetOnly_2776_, v_skipConstInApp_2777_, v_skipInstances_2773_, v___y_2826_, v___y_2780_, v___y_2781_, v___y_2782_, v___y_2783_, v___y_2784_);
}
}
else
{
lean_dec_ref_known(v___y_2826_, 3);
lean_dec_ref(v_post_2775_);
lean_dec_ref(v_pre_2774_);
struct lean_results_1 _res = {v___y_2856_, v___y_2857_};
return _res;
}
}
default: 
{
return l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitPost___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1_spec__1_spec__4(v_pre_2774_, v_post_2775_, v_usedLetOnly_2776_, v_skipConstInApp_2777_, v_skipInstances_2773_, v___y_2826_, v___y_2780_, v___y_2781_, v___y_2782_, v___y_2783_, v___y_2784_);
}
}
}
}
else
{
lean_object* v_a_2875_; uint8_t v_tag_2876_; 
lean_dec_ref(v_e_2779_);
lean_dec_ref(v_post_2775_);
lean_dec_ref(v_pre_2774_);
v_a_2875_ = lean_ctor_get(v___x_2812_, 0);
lean_inc(v_a_2875_);
lean_dec_ref_known(v___x_2812_, 1);
v_tag_2876_ = 1;
struct lean_results_1 _res = {v_a_2875_, v_tag_2876_};
return _res;
}
}
else
{
uint8_t v_tag_2877_; 
lean_dec_ref(v_e_2779_);
lean_dec_ref(v_post_2775_);
lean_dec_ref(v_pre_2774_);
v_tag_2877_ = 1;
struct lean_results_1 _res = {v___y_2810_, v_tag_2877_};
return _res;
}
v___jp_2786_:
{
if (v_skipInstances_2773_ == 0)
{
size_t v_sz_2790_; size_t v___x_2791_; lean_object* v___y_2792_; uint8_t v___y_2793_; 
v_sz_2790_ = lean_array_size(v___y_2787_);
v___x_2791_ = ((size_t)0ULL);
lean_inc_ref(v_post_2775_);
lean_inc_ref(v_pre_2774_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1_spec__1_spec__3(v_pre_2774_, v_post_2775_, v_usedLetOnly_2776_, v_skipConstInApp_2777_, v_skipInstances_2773_, v_sz_2790_, v___x_2791_, v___y_2787_, v___y_2789_, v___y_2781_, v___y_2782_, v___y_2783_, v___y_2784_);
v___y_2792_ = _res.v0;
v___y_2793_ = _res.v1;
}
if (v___y_2793_ == 0)
{
lean_object* v___x_2794_; 
v___x_2794_ = l_Lean_mkAppN(v_f_2788_, v___y_2792_);
lean_dec(v___y_2792_);
return l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitPost___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1_spec__1_spec__4(v_pre_2774_, v_post_2775_, v_usedLetOnly_2776_, v_skipConstInApp_2777_, v_skipInstances_2773_, v___x_2794_, v___y_2789_, v___y_2781_, v___y_2782_, v___y_2783_, v___y_2784_);
}
else
{
uint8_t v_tag_2797_; 
lean_dec_ref(v_f_2788_);
lean_dec_ref(v_post_2775_);
lean_dec_ref(v_pre_2774_);
v_tag_2797_ = 1;
struct lean_results_1 _res = {v___y_2792_, v_tag_2797_};
return _res;
}
}
else
{
lean_object* v___x_2798_; lean_object* v___y_2799_; uint8_t v___y_2800_; 
v___x_2798_ = lean_array_get_size(v___y_2787_);
lean_inc_ref(v_f_2788_);
{
struct lean_results_1 _res = l_Lean_Meta_getFunInfoNArgs(v_f_2788_, v___x_2798_, v___y_2781_, v___y_2782_, v___y_2783_, v___y_2784_);
v___y_2799_ = _res.v0;
v___y_2800_ = _res.v1;
}
if (v___y_2800_ == 0)
{
lean_object* v_paramInfo_2801_; lean_object* v___x_2802_; lean_object* v___y_2803_; uint8_t v___y_2804_; 
v_paramInfo_2801_ = lean_ctor_get(v___y_2799_, 0);
lean_inc_ref(v_paramInfo_2801_);
lean_dec(v___y_2799_);
v___x_2802_ = lean_unsigned_to_nat(0u);
lean_inc_ref(v_post_2775_);
lean_inc_ref(v_pre_2774_);
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1_spec__1_spec__5___redArg(v___x_2798_, v_paramInfo_2801_, v_pre_2774_, v_post_2775_, v_usedLetOnly_2776_, v_skipConstInApp_2777_, v_skipInstances_2773_, v___x_2802_, v___y_2787_, v___y_2789_, v___y_2781_, v___y_2782_, v___y_2783_, v___y_2784_);
v___y_2803_ = _res.v0;
v___y_2804_ = _res.v1;
}
lean_dec_ref(v_paramInfo_2801_);
if (v___y_2804_ == 0)
{
lean_object* v___x_2805_; 
v___x_2805_ = l_Lean_mkAppN(v_f_2788_, v___y_2803_);
lean_dec(v___y_2803_);
return l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitPost___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1_spec__1_spec__4(v_pre_2774_, v_post_2775_, v_usedLetOnly_2776_, v_skipConstInApp_2777_, v_skipInstances_2773_, v___x_2805_, v___y_2789_, v___y_2781_, v___y_2782_, v___y_2783_, v___y_2784_);
}
else
{
uint8_t v_tag_2808_; 
lean_dec_ref(v_f_2788_);
lean_dec_ref(v_post_2775_);
lean_dec_ref(v_pre_2774_);
v_tag_2808_ = 1;
struct lean_results_1 _res = {v___y_2803_, v_tag_2808_};
return _res;
}
}
else
{
uint8_t v_tag_2809_; 
lean_dec_ref(v_f_2788_);
lean_dec_ref(v___y_2787_);
lean_dec_ref(v_post_2775_);
lean_dec_ref(v_pre_2774_);
v_tag_2809_ = 1;
struct lean_results_1 _res = {v___y_2799_, v_tag_2809_};
return _res;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1_spec__1___lam__1___boxed(lean_object* v_skipInstances_2878_, lean_object* v_pre_2879_, lean_object* v_post_2880_, lean_object* v_usedLetOnly_2881_, lean_object* v_skipConstInApp_2882_, lean_object* v___x_2883_, lean_object* v_e_2884_, lean_object* v___y_2885_, lean_object* v___y_2886_, lean_object* v___y_2887_, lean_object* v___y_2888_, lean_object* v___y_2889_, lean_object* v___y_2890_){
_start:
{
uint8_t v_skipInstances_boxed_2891_; uint8_t v_usedLetOnly_boxed_2892_; uint8_t v_skipConstInApp_boxed_2893_; lean_object* v_res_2894_; 
v_skipInstances_boxed_2891_ = lean_unbox(v_skipInstances_2878_);
v_usedLetOnly_boxed_2892_ = lean_unbox(v_usedLetOnly_2881_);
v_skipConstInApp_boxed_2893_ = lean_unbox(v_skipConstInApp_2882_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1_spec__1___lam__1(v_skipInstances_boxed_2891_, v_pre_2879_, v_post_2880_, v_usedLetOnly_boxed_2892_, v_skipConstInApp_boxed_2893_, v___x_2883_, v_e_2884_, v___y_2885_, v___y_2886_, v___y_2887_, v___y_2888_, v___y_2889_);
v_res_2894_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2894_, 0, _res.v0);
}
lean_dec(v___y_2889_);
lean_dec_ref(v___y_2888_);
lean_dec(v___y_2887_);
lean_dec_ref(v___y_2886_);
lean_dec(v___y_2885_);
return v_res_2894_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1_spec__1(lean_object* v_pre_2895_, lean_object* v_post_2896_, uint8_t v_usedLetOnly_2897_, uint8_t v_skipConstInApp_2898_, uint8_t v_skipInstances_2899_, lean_object* v_e_2900_, lean_object* v_a_2901_, lean_object* v___y_2902_, lean_object* v___y_2903_, lean_object* v___y_2904_, lean_object* v___y_2905_){
_start:
{
lean_object* v___x_2907_; lean_object* v___y_2908_; uint8_t v___y_2909_; 
lean_inc(v_a_2901_);
v___x_2907_ = lean_alloc_closure((void*)(l_ST_Prim_Ref_get___boxed), 4, 3);
lean_closure_set(v___x_2907_, 0, lean_box(0));
lean_closure_set(v___x_2907_, 1, lean_box(0));
lean_closure_set(v___x_2907_, 2, v_a_2901_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1_spec__1___lam__0(lean_box(0), v___x_2907_, v___y_2902_, v___y_2903_, v___y_2904_, v___y_2905_);
v___y_2908_ = _res.v0;
v___y_2909_ = _res.v1;
}
if (v___y_2909_ == 0)
{
lean_object* v___x_2910_; 
v___x_2910_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1_spec__1_spec__2___redArg(v___y_2908_, v_e_2900_);
lean_dec(v___y_2908_);
if (!lean_is_scalar(v___x_2910_))
{
lean_object* v_val_2923_; uint8_t v_tag_2924_; 
lean_dec_ref(v_e_2900_);
lean_dec_ref(v_post_2896_);
lean_dec_ref(v_pre_2895_);
v_val_2923_ = lean_ctor_get(v___x_2910_, 0);
lean_inc(v_val_2923_);
lean_dec_ref_known(v___x_2910_, 1);
v_tag_2924_ = 0;
struct lean_results_1 _res = {v_val_2923_, v_tag_2924_};
return _res;
}
else
{
lean_object* v___x_2911_; lean_object* v___x_2912_; lean_object* v___x_2913_; lean_object* v___x_2914_; lean_object* v___f_2915_; lean_object* v___y_2916_; uint8_t v___y_2917_; 
v___x_2911_ = ((lean_object*)(l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1_spec__1___closed__0));
v___x_2912_ = lean_box(v_skipInstances_2899_);
v___x_2913_ = lean_box(v_usedLetOnly_2897_);
v___x_2914_ = lean_box(v_skipConstInApp_2898_);
lean_inc_ref(v_e_2900_);
v___f_2915_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1_spec__1___lam__1___boxed), 13, 7);
lean_closure_set(v___f_2915_, 0, v___x_2912_);
lean_closure_set(v___f_2915_, 1, v_pre_2895_);
lean_closure_set(v___f_2915_, 2, v_post_2896_);
lean_closure_set(v___f_2915_, 3, v___x_2913_);
lean_closure_set(v___f_2915_, 4, v___x_2914_);
lean_closure_set(v___f_2915_, 5, v___x_2911_);
lean_closure_set(v___f_2915_, 6, v_e_2900_);
{
struct lean_results_1 _res = l_Lean_Meta_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1_spec__1_spec__9___redArg(v___f_2915_, v_a_2901_, v___y_2902_, v___y_2903_, v___y_2904_, v___y_2905_);
v___y_2916_ = _res.v0;
v___y_2917_ = _res.v1;
}
if (v___y_2917_ == 0)
{
lean_object* v___f_2918_; lean_object* v___y_2919_; uint8_t v___y_2920_; 
lean_inc(v___y_2916_);
lean_inc(v_a_2901_);
v___f_2918_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1_spec__1___lam__2___boxed), 4, 3);
lean_closure_set(v___f_2918_, 0, v_a_2901_);
lean_closure_set(v___f_2918_, 1, v_e_2900_);
lean_closure_set(v___f_2918_, 2, v___y_2916_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1_spec__1___lam__0(lean_box(0), v___f_2918_, v___y_2902_, v___y_2903_, v___y_2904_, v___y_2905_);
v___y_2919_ = _res.v0;
v___y_2920_ = _res.v1;
}
if (v___y_2920_ == 0)
{
uint8_t v_tag_2921_; 
lean_dec(v___y_2919_);
v_tag_2921_ = 0;
struct lean_results_1 _res = {v___y_2916_, v_tag_2921_};
return _res;
}
else
{
uint8_t v_tag_2922_; 
lean_dec(v___y_2916_);
v_tag_2922_ = 1;
struct lean_results_1 _res = {v___y_2919_, v_tag_2922_};
return _res;
}
}
else
{
lean_dec_ref(v_e_2900_);
struct lean_results_1 _res = {v___y_2916_, v___y_2917_};
return _res;
}
}
}
else
{
uint8_t v_tag_2925_; 
lean_dec_ref(v_e_2900_);
lean_dec_ref(v_post_2896_);
lean_dec_ref(v_pre_2895_);
v_tag_2925_ = 1;
struct lean_results_1 _res = {v___y_2908_, v_tag_2925_};
return _res;
}
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitForall___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1_spec__1_spec__6(lean_object* v_pre_2926_, lean_object* v_post_2927_, uint8_t v_usedLetOnly_2928_, uint8_t v_skipConstInApp_2929_, uint8_t v_skipInstances_2930_, lean_object* v_fvars_2931_, lean_object* v_e_2932_, lean_object* v_a_2933_, lean_object* v___y_2934_, lean_object* v___y_2935_, lean_object* v___y_2936_, lean_object* v___y_2937_){
_start:
{
if (lean_ptr_tag(v_e_2932_) == 7)
{
lean_object* v_binderName_2939_; lean_object* v_binderType_2940_; lean_object* v_body_2941_; uint8_t v_binderInfo_2942_; lean_object* v___x_2943_; lean_object* v___x_2944_; lean_object* v___x_2945_; lean_object* v___f_2946_; lean_object* v___x_2947_; lean_object* v___y_2948_; uint8_t v___y_2949_; 
v_binderName_2939_ = lean_ctor_get(v_e_2932_, 0);
lean_inc(v_binderName_2939_);
v_binderType_2940_ = lean_ctor_get(v_e_2932_, 1);
lean_inc_ref(v_binderType_2940_);
v_body_2941_ = lean_ctor_get(v_e_2932_, 2);
lean_inc_ref(v_body_2941_);
v_binderInfo_2942_ = lean_ctor_get_uint8(v_e_2932_, sizeof(void*)*3 + 8);
lean_dec_ref_known(v_e_2932_, 3);
v___x_2943_ = lean_box(v_usedLetOnly_2928_);
v___x_2944_ = lean_box(v_skipConstInApp_2929_);
v___x_2945_ = lean_box(v_skipInstances_2930_);
lean_inc_ref(v_post_2927_);
lean_inc_ref(v_pre_2926_);
lean_inc_ref(v_fvars_2931_);
v___f_2946_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitForall___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1_spec__1_spec__6___lam__0___boxed), 14, 7);
lean_closure_set(v___f_2946_, 0, v_fvars_2931_);
lean_closure_set(v___f_2946_, 1, v_pre_2926_);
lean_closure_set(v___f_2946_, 2, v_post_2927_);
lean_closure_set(v___f_2946_, 3, v___x_2943_);
lean_closure_set(v___f_2946_, 4, v___x_2944_);
lean_closure_set(v___f_2946_, 5, v___x_2945_);
lean_closure_set(v___f_2946_, 6, v_body_2941_);
v___x_2947_ = lean_expr_instantiate_rev(v_binderType_2940_, v_fvars_2931_);
lean_dec_ref(v_fvars_2931_);
lean_dec_ref(v_binderType_2940_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1_spec__1(v_pre_2926_, v_post_2927_, v_usedLetOnly_2928_, v_skipConstInApp_2929_, v_skipInstances_2930_, v___x_2947_, v_a_2933_, v___y_2934_, v___y_2935_, v___y_2936_, v___y_2937_);
v___y_2948_ = _res.v0;
v___y_2949_ = _res.v1;
}
if (v___y_2949_ == 0)
{
uint8_t v___x_2950_; 
v___x_2950_ = 0;
return l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitForall___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1_spec__1_spec__6_spec__8___redArg(v_binderName_2939_, v_binderInfo_2942_, v___y_2948_, v___f_2946_, v___x_2950_, v_a_2933_, v___y_2934_, v___y_2935_, v___y_2936_, v___y_2937_);
}
else
{
lean_dec_ref(v___f_2946_);
lean_dec(v_binderName_2939_);
struct lean_results_1 _res = {v___y_2948_, v___y_2949_};
return _res;
}
}
else
{
lean_object* v___x_2953_; lean_object* v___y_2954_; uint8_t v___y_2955_; 
v___x_2953_ = lean_expr_instantiate_rev(v_e_2932_, v_fvars_2931_);
lean_dec_ref(v_e_2932_);
lean_inc_ref(v_post_2927_);
lean_inc_ref(v_pre_2926_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1_spec__1(v_pre_2926_, v_post_2927_, v_usedLetOnly_2928_, v_skipConstInApp_2929_, v_skipInstances_2930_, v___x_2953_, v_a_2933_, v___y_2934_, v___y_2935_, v___y_2936_, v___y_2937_);
v___y_2954_ = _res.v0;
v___y_2955_ = _res.v1;
}
if (v___y_2955_ == 0)
{
uint8_t v___x_2956_; uint8_t v___x_2957_; uint8_t v___x_2958_; lean_object* v___y_2959_; uint8_t v___y_2960_; 
v___x_2956_ = 0;
v___x_2957_ = 1;
v___x_2958_ = 1;
{
struct lean_results_1 _res = l_Lean_Meta_mkForallFVars(v_fvars_2931_, v___y_2954_, v___x_2956_, v_usedLetOnly_2928_, v___x_2957_, v___x_2958_, v___y_2934_, v___y_2935_, v___y_2936_, v___y_2937_);
v___y_2959_ = _res.v0;
v___y_2960_ = _res.v1;
}
lean_dec_ref(v_fvars_2931_);
if (v___y_2960_ == 0)
{
return l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitPost___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1_spec__1_spec__4(v_pre_2926_, v_post_2927_, v_usedLetOnly_2928_, v_skipConstInApp_2929_, v_skipInstances_2930_, v___y_2959_, v_a_2933_, v___y_2934_, v___y_2935_, v___y_2936_, v___y_2937_);
}
else
{
lean_dec_ref(v_post_2927_);
lean_dec_ref(v_pre_2926_);
struct lean_results_1 _res = {v___y_2959_, v___y_2960_};
return _res;
}
}
else
{
lean_dec_ref(v_fvars_2931_);
lean_dec_ref(v_post_2927_);
lean_dec_ref(v_pre_2926_);
struct lean_results_1 _res = {v___y_2954_, v___y_2955_};
return _res;
}
}
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitForall___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1_spec__1_spec__6___lam__0(lean_object* v_fvars_2963_, lean_object* v_pre_2964_, lean_object* v_post_2965_, uint8_t v_usedLetOnly_2966_, uint8_t v_skipConstInApp_2967_, uint8_t v_skipInstances_2968_, lean_object* v_body_2969_, lean_object* v_x_2970_, lean_object* v___y_2971_, lean_object* v___y_2972_, lean_object* v___y_2973_, lean_object* v___y_2974_, lean_object* v___y_2975_){
_start:
{
lean_object* v___x_2977_; 
v___x_2977_ = lean_array_push(v_fvars_2963_, v_x_2970_);
return l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitForall___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1_spec__1_spec__6(v_pre_2964_, v_post_2965_, v_usedLetOnly_2966_, v_skipConstInApp_2967_, v_skipInstances_2968_, v___x_2977_, v_body_2969_, v___y_2971_, v___y_2972_, v___y_2973_, v___y_2974_, v___y_2975_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitPost___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1_spec__1_spec__4___boxed(lean_object* v_pre_2980_, lean_object* v_post_2981_, lean_object* v_usedLetOnly_2982_, lean_object* v_skipConstInApp_2983_, lean_object* v_skipInstances_2984_, lean_object* v_e_2985_, lean_object* v_a_2986_, lean_object* v___y_2987_, lean_object* v___y_2988_, lean_object* v___y_2989_, lean_object* v___y_2990_, lean_object* v___y_2991_){
_start:
{
uint8_t v_usedLetOnly_boxed_2992_; uint8_t v_skipConstInApp_boxed_2993_; uint8_t v_skipInstances_boxed_2994_; lean_object* v_res_2995_; 
v_usedLetOnly_boxed_2992_ = lean_unbox(v_usedLetOnly_2982_);
v_skipConstInApp_boxed_2993_ = lean_unbox(v_skipConstInApp_2983_);
v_skipInstances_boxed_2994_ = lean_unbox(v_skipInstances_2984_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitPost___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1_spec__1_spec__4(v_pre_2980_, v_post_2981_, v_usedLetOnly_boxed_2992_, v_skipConstInApp_boxed_2993_, v_skipInstances_boxed_2994_, v_e_2985_, v_a_2986_, v___y_2987_, v___y_2988_, v___y_2989_, v___y_2990_);
v_res_2995_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2995_, 0, _res.v0);
}
lean_dec(v___y_2990_);
lean_dec_ref(v___y_2989_);
lean_dec(v___y_2988_);
lean_dec_ref(v___y_2987_);
lean_dec(v_a_2986_);
return v_res_2995_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1_spec__1_spec__3___boxed(lean_object* v_pre_2996_, lean_object* v_post_2997_, lean_object* v_usedLetOnly_2998_, lean_object* v_skipConstInApp_2999_, lean_object* v_skipInstances_3000_, lean_object* v_sz_3001_, lean_object* v_i_3002_, lean_object* v_bs_3003_, lean_object* v___y_3004_, lean_object* v___y_3005_, lean_object* v___y_3006_, lean_object* v___y_3007_, lean_object* v___y_3008_, lean_object* v___y_3009_){
_start:
{
uint8_t v_usedLetOnly_boxed_3010_; uint8_t v_skipConstInApp_boxed_3011_; uint8_t v_skipInstances_boxed_3012_; size_t v_sz_boxed_3013_; size_t v_i_boxed_3014_; lean_object* v_res_3015_; 
v_usedLetOnly_boxed_3010_ = lean_unbox(v_usedLetOnly_2998_);
v_skipConstInApp_boxed_3011_ = lean_unbox(v_skipConstInApp_2999_);
v_skipInstances_boxed_3012_ = lean_unbox(v_skipInstances_3000_);
v_sz_boxed_3013_ = lean_unbox_usize(v_sz_3001_);
lean_dec(v_sz_3001_);
v_i_boxed_3014_ = lean_unbox_usize(v_i_3002_);
lean_dec(v_i_3002_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1_spec__1_spec__3(v_pre_2996_, v_post_2997_, v_usedLetOnly_boxed_3010_, v_skipConstInApp_boxed_3011_, v_skipInstances_boxed_3012_, v_sz_boxed_3013_, v_i_boxed_3014_, v_bs_3003_, v___y_3004_, v___y_3005_, v___y_3006_, v___y_3007_, v___y_3008_);
v_res_3015_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3015_, 0, _res.v0);
}
lean_dec(v___y_3008_);
lean_dec_ref(v___y_3007_);
lean_dec(v___y_3006_);
lean_dec_ref(v___y_3005_);
lean_dec(v___y_3004_);
return v_res_3015_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1_spec__1___boxed(lean_object* v_pre_3016_, lean_object* v_post_3017_, lean_object* v_usedLetOnly_3018_, lean_object* v_skipConstInApp_3019_, lean_object* v_skipInstances_3020_, lean_object* v_e_3021_, lean_object* v_a_3022_, lean_object* v___y_3023_, lean_object* v___y_3024_, lean_object* v___y_3025_, lean_object* v___y_3026_, lean_object* v___y_3027_){
_start:
{
uint8_t v_usedLetOnly_boxed_3028_; uint8_t v_skipConstInApp_boxed_3029_; uint8_t v_skipInstances_boxed_3030_; lean_object* v_res_3031_; 
v_usedLetOnly_boxed_3028_ = lean_unbox(v_usedLetOnly_3018_);
v_skipConstInApp_boxed_3029_ = lean_unbox(v_skipConstInApp_3019_);
v_skipInstances_boxed_3030_ = lean_unbox(v_skipInstances_3020_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1_spec__1(v_pre_3016_, v_post_3017_, v_usedLetOnly_boxed_3028_, v_skipConstInApp_boxed_3029_, v_skipInstances_boxed_3030_, v_e_3021_, v_a_3022_, v___y_3023_, v___y_3024_, v___y_3025_, v___y_3026_);
v_res_3031_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3031_, 0, _res.v0);
}
lean_dec(v___y_3026_);
lean_dec_ref(v___y_3025_);
lean_dec(v___y_3024_);
lean_dec_ref(v___y_3023_);
lean_dec(v_a_3022_);
return v_res_3031_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitForall___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1_spec__1_spec__6___boxed(lean_object* v_pre_3032_, lean_object* v_post_3033_, lean_object* v_usedLetOnly_3034_, lean_object* v_skipConstInApp_3035_, lean_object* v_skipInstances_3036_, lean_object* v_fvars_3037_, lean_object* v_e_3038_, lean_object* v_a_3039_, lean_object* v___y_3040_, lean_object* v___y_3041_, lean_object* v___y_3042_, lean_object* v___y_3043_, lean_object* v___y_3044_){
_start:
{
uint8_t v_usedLetOnly_boxed_3045_; uint8_t v_skipConstInApp_boxed_3046_; uint8_t v_skipInstances_boxed_3047_; lean_object* v_res_3048_; 
v_usedLetOnly_boxed_3045_ = lean_unbox(v_usedLetOnly_3034_);
v_skipConstInApp_boxed_3046_ = lean_unbox(v_skipConstInApp_3035_);
v_skipInstances_boxed_3047_ = lean_unbox(v_skipInstances_3036_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitForall___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1_spec__1_spec__6(v_pre_3032_, v_post_3033_, v_usedLetOnly_boxed_3045_, v_skipConstInApp_boxed_3046_, v_skipInstances_boxed_3047_, v_fvars_3037_, v_e_3038_, v_a_3039_, v___y_3040_, v___y_3041_, v___y_3042_, v___y_3043_);
v_res_3048_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3048_, 0, _res.v0);
}
lean_dec(v___y_3043_);
lean_dec_ref(v___y_3042_);
lean_dec(v___y_3041_);
lean_dec_ref(v___y_3040_);
lean_dec(v_a_3039_);
return v_res_3048_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLambda___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1_spec__1_spec__7___boxed(lean_object* v_pre_3049_, lean_object* v_post_3050_, lean_object* v_usedLetOnly_3051_, lean_object* v_skipConstInApp_3052_, lean_object* v_skipInstances_3053_, lean_object* v_fvars_3054_, lean_object* v_e_3055_, lean_object* v_a_3056_, lean_object* v___y_3057_, lean_object* v___y_3058_, lean_object* v___y_3059_, lean_object* v___y_3060_, lean_object* v___y_3061_){
_start:
{
uint8_t v_usedLetOnly_boxed_3062_; uint8_t v_skipConstInApp_boxed_3063_; uint8_t v_skipInstances_boxed_3064_; lean_object* v_res_3065_; 
v_usedLetOnly_boxed_3062_ = lean_unbox(v_usedLetOnly_3051_);
v_skipConstInApp_boxed_3063_ = lean_unbox(v_skipConstInApp_3052_);
v_skipInstances_boxed_3064_ = lean_unbox(v_skipInstances_3053_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLambda___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1_spec__1_spec__7(v_pre_3049_, v_post_3050_, v_usedLetOnly_boxed_3062_, v_skipConstInApp_boxed_3063_, v_skipInstances_boxed_3064_, v_fvars_3054_, v_e_3055_, v_a_3056_, v___y_3057_, v___y_3058_, v___y_3059_, v___y_3060_);
v_res_3065_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3065_, 0, _res.v0);
}
lean_dec(v___y_3060_);
lean_dec_ref(v___y_3059_);
lean_dec(v___y_3058_);
lean_dec_ref(v___y_3057_);
lean_dec(v_a_3056_);
return v_res_3065_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLet___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1_spec__1_spec__8___boxed(lean_object* v_pre_3066_, lean_object* v_post_3067_, lean_object* v_usedLetOnly_3068_, lean_object* v_skipConstInApp_3069_, lean_object* v_skipInstances_3070_, lean_object* v_fvars_3071_, lean_object* v_e_3072_, lean_object* v_a_3073_, lean_object* v___y_3074_, lean_object* v___y_3075_, lean_object* v___y_3076_, lean_object* v___y_3077_, lean_object* v___y_3078_){
_start:
{
uint8_t v_usedLetOnly_boxed_3079_; uint8_t v_skipConstInApp_boxed_3080_; uint8_t v_skipInstances_boxed_3081_; lean_object* v_res_3082_; 
v_usedLetOnly_boxed_3079_ = lean_unbox(v_usedLetOnly_3068_);
v_skipConstInApp_boxed_3080_ = lean_unbox(v_skipConstInApp_3069_);
v_skipInstances_boxed_3081_ = lean_unbox(v_skipInstances_3070_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLet___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1_spec__1_spec__8(v_pre_3066_, v_post_3067_, v_usedLetOnly_boxed_3079_, v_skipConstInApp_boxed_3080_, v_skipInstances_boxed_3081_, v_fvars_3071_, v_e_3072_, v_a_3073_, v___y_3074_, v___y_3075_, v___y_3076_, v___y_3077_);
v_res_3082_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3082_, 0, _res.v0);
}
lean_dec(v___y_3077_);
lean_dec_ref(v___y_3076_);
lean_dec(v___y_3075_);
lean_dec_ref(v___y_3074_);
lean_dec(v_a_3073_);
return v_res_3082_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1_spec__1_spec__5___redArg___boxed(lean_object* v_upperBound_3083_, lean_object* v___x_3084_, lean_object* v_pre_3085_, lean_object* v_post_3086_, lean_object* v_usedLetOnly_3087_, lean_object* v_skipConstInApp_3088_, lean_object* v_skipInstances_3089_, lean_object* v_a_3090_, lean_object* v_b_3091_, lean_object* v___y_3092_, lean_object* v___y_3093_, lean_object* v___y_3094_, lean_object* v___y_3095_, lean_object* v___y_3096_, lean_object* v___y_3097_){
_start:
{
uint8_t v_usedLetOnly_boxed_3098_; uint8_t v_skipConstInApp_boxed_3099_; uint8_t v_skipInstances_boxed_3100_; lean_object* v_res_3101_; 
v_usedLetOnly_boxed_3098_ = lean_unbox(v_usedLetOnly_3087_);
v_skipConstInApp_boxed_3099_ = lean_unbox(v_skipConstInApp_3088_);
v_skipInstances_boxed_3100_ = lean_unbox(v_skipInstances_3089_);
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1_spec__1_spec__5___redArg(v_upperBound_3083_, v___x_3084_, v_pre_3085_, v_post_3086_, v_usedLetOnly_boxed_3098_, v_skipConstInApp_boxed_3099_, v_skipInstances_boxed_3100_, v_a_3090_, v_b_3091_, v___y_3092_, v___y_3093_, v___y_3094_, v___y_3095_, v___y_3096_);
v_res_3101_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3101_, 0, _res.v0);
}
lean_dec(v___y_3096_);
lean_dec_ref(v___y_3095_);
lean_dec(v___y_3094_);
lean_dec_ref(v___y_3093_);
lean_dec(v___y_3092_);
lean_dec_ref(v___x_3084_);
lean_dec(v_upperBound_3083_);
return v_res_3101_;
}
}
static lean_object* _init_l_Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1___closed__0(void){
_start:
{
lean_object* v___x_3102_; lean_object* v___x_3103_; lean_object* v___x_3104_; 
v___x_3102_ = lean_box(0);
v___x_3103_ = lean_unsigned_to_nat(16u);
v___x_3104_ = lean_mk_array(v___x_3103_, v___x_3102_);
return v___x_3104_;
}
}
static lean_object* _init_l_Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1___closed__1(void){
_start:
{
lean_object* v___x_3105_; lean_object* v___x_3106_; lean_object* v___x_3107_; 
v___x_3105_ = lean_obj_once(&l_Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1___closed__0, &l_Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1___closed__0_once, _init_l_Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1___closed__0);
v___x_3106_ = lean_unsigned_to_nat(0u);
v___x_3107_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3107_, 0, v___x_3106_);
lean_ctor_set(v___x_3107_, 1, v___x_3105_);
return v___x_3107_;
}
}
static lean_object* _init_l_Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1___closed__2(void){
_start:
{
lean_object* v___x_3108_; lean_object* v___x_3109_; 
v___x_3108_ = lean_obj_once(&l_Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1___closed__1, &l_Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1___closed__1_once, _init_l_Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1___closed__1);
v___x_3109_ = lean_alloc_closure((void*)(l_ST_Prim_mkRef___boxed), 4, 3);
lean_closure_set(v___x_3109_, 0, lean_box(0));
lean_closure_set(v___x_3109_, 1, lean_box(0));
lean_closure_set(v___x_3109_, 2, v___x_3108_);
return v___x_3109_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1(lean_object* v_input_3110_, lean_object* v_pre_3111_, lean_object* v_post_3112_, uint8_t v_usedLetOnly_3113_, uint8_t v_skipConstInApp_3114_, lean_object* v___y_3115_, lean_object* v___y_3116_, lean_object* v___y_3117_, lean_object* v___y_3118_){
_start:
{
uint8_t v___x_3120_; lean_object* v___x_3121_; lean_object* v___y_3122_; uint8_t v___y_3123_; lean_object* v___y_3124_; uint8_t v___y_3125_; 
v___x_3120_ = 0;
v___x_3121_ = lean_obj_once(&l_Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1___closed__2, &l_Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1___closed__2_once, _init_l_Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1___closed__2);
{
struct lean_results_1 _res = l_Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1___lam__0(lean_box(0), v___x_3121_, v___y_3115_, v___y_3116_, v___y_3117_, v___y_3118_);
v___y_3122_ = _res.v0;
v___y_3123_ = _res.v1;
}
{
struct lean_results_1 _res = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1_spec__1(v_pre_3111_, v_post_3112_, v_usedLetOnly_3113_, v_skipConstInApp_3114_, v___x_3120_, v_input_3110_, v___y_3122_, v___y_3115_, v___y_3116_, v___y_3117_, v___y_3118_);
v___y_3124_ = _res.v0;
v___y_3125_ = _res.v1;
}
if (v___y_3125_ == 0)
{
lean_object* v___x_3126_; lean_object* v___y_3127_; uint8_t v___y_3128_; uint8_t v_tag_3129_; 
v___x_3126_ = lean_alloc_closure((void*)(l_ST_Prim_Ref_get___boxed), 4, 3);
lean_closure_set(v___x_3126_, 0, lean_box(0));
lean_closure_set(v___x_3126_, 1, lean_box(0));
lean_closure_set(v___x_3126_, 2, v___y_3122_);
{
struct lean_results_1 _res = l_Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1___lam__0(lean_box(0), v___x_3126_, v___y_3115_, v___y_3116_, v___y_3117_, v___y_3118_);
v___y_3127_ = _res.v0;
v___y_3128_ = _res.v1;
}
lean_dec(v___y_3127_);
v_tag_3129_ = 0;
struct lean_results_1 _res = {v___y_3124_, v_tag_3129_};
return _res;
}
else
{
lean_dec(v___y_3122_);
struct lean_results_1 _res = {v___y_3124_, v___y_3125_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1___boxed(lean_object* v_input_3130_, lean_object* v_pre_3131_, lean_object* v_post_3132_, lean_object* v_usedLetOnly_3133_, lean_object* v_skipConstInApp_3134_, lean_object* v___y_3135_, lean_object* v___y_3136_, lean_object* v___y_3137_, lean_object* v___y_3138_, lean_object* v___y_3139_){
_start:
{
uint8_t v_usedLetOnly_boxed_3140_; uint8_t v_skipConstInApp_boxed_3141_; lean_object* v_res_3142_; 
v_usedLetOnly_boxed_3140_ = lean_unbox(v_usedLetOnly_3133_);
v_skipConstInApp_boxed_3141_ = lean_unbox(v_skipConstInApp_3134_);
{
struct lean_results_1 _res = l_Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1(v_input_3130_, v_pre_3131_, v_post_3132_, v_usedLetOnly_boxed_3140_, v_skipConstInApp_boxed_3141_, v___y_3135_, v___y_3136_, v___y_3137_, v___y_3138_);
v_res_3142_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3142_, 0, _res.v0);
}
lean_dec(v___y_3138_);
lean_dec_ref(v___y_3137_);
lean_dec(v___y_3136_);
lean_dec_ref(v___y_3135_);
return v_res_3142_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_etaStructReduce(lean_object* v_e_3144_, lean_object* v_p_3145_, lean_object* v_a_3146_, lean_object* v_a_3147_, lean_object* v_a_3148_, lean_object* v_a_3149_){
_start:
{
lean_object* v___f_3151_; lean_object* v___f_3152_; lean_object* v___y_3153_; uint8_t v___y_3154_; uint8_t v___x_3155_; 
v___f_3151_ = ((lean_object*)(l_Lean_Meta_etaStructReduce___closed__0));
v___f_3152_ = lean_alloc_closure((void*)(l_Lean_Meta_etaStructReduce___lam__1___boxed), 7, 1);
lean_closure_set(v___f_3152_, 0, v_p_3145_);
{
struct lean_results_1 _res = l_Lean_instantiateMVars___at___00Lean_Meta_etaStructReduce_spec__0___redArg(v_e_3144_, v_a_3147_);
v___y_3153_ = _res.v0;
v___y_3154_ = _res.v1;
}
v___x_3155_ = 0;
return l_Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1(v___y_3153_, v___f_3151_, v___f_3152_, v___x_3155_, v___x_3155_, v_a_3146_, v_a_3147_, v_a_3148_, v_a_3149_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_etaStructReduce___boxed(lean_object* v_e_3158_, lean_object* v_p_3159_, lean_object* v_a_3160_, lean_object* v_a_3161_, lean_object* v_a_3162_, lean_object* v_a_3163_, lean_object* v_a_3164_){
_start:
{
lean_object* v_res_3165_; 
{
struct lean_results_1 _res = l_Lean_Meta_etaStructReduce(v_e_3158_, v_p_3159_, v_a_3160_, v_a_3161_, v_a_3162_, v_a_3163_);
v_res_3165_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3165_, 0, _res.v0);
}
lean_dec(v_a_3163_);
lean_dec_ref(v_a_3162_);
lean_dec(v_a_3161_);
lean_dec_ref(v_a_3160_);
return v_res_3165_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1_spec__1_spec__2(lean_object* v_00_u03b2_3166_, lean_object* v_m_3167_, lean_object* v_a_3168_){
_start:
{
lean_object* v___x_3169_; 
v___x_3169_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1_spec__1_spec__2___redArg(v_m_3167_, v_a_3168_);
return v___x_3169_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1_spec__1_spec__2___boxed(lean_object* v_00_u03b2_3170_, lean_object* v_m_3171_, lean_object* v_a_3172_){
_start:
{
lean_object* v_res_3173_; 
v_res_3173_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1_spec__1_spec__2(v_00_u03b2_3170_, v_m_3171_, v_a_3172_);
lean_dec_ref(v_a_3172_);
lean_dec_ref(v_m_3171_);
return v_res_3173_;
}
}
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1_spec__1_spec__5(lean_object* v_upperBound_3174_, lean_object* v___x_3175_, lean_object* v_pre_3176_, lean_object* v_post_3177_, uint8_t v_usedLetOnly_3178_, uint8_t v_skipConstInApp_3179_, uint8_t v_skipInstances_3180_, lean_object* v___x_3181_, lean_object* v_inst_3182_, lean_object* v_R_3183_, lean_object* v_a_3184_, lean_object* v_b_3185_, lean_object* v_c_3186_, lean_object* v___y_3187_, lean_object* v___y_3188_, lean_object* v___y_3189_, lean_object* v___y_3190_, lean_object* v___y_3191_){
_start:
{
return l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1_spec__1_spec__5___redArg(v_upperBound_3174_, v___x_3175_, v_pre_3176_, v_post_3177_, v_usedLetOnly_3178_, v_skipConstInApp_3179_, v_skipInstances_3180_, v_a_3184_, v_b_3185_, v___y_3187_, v___y_3188_, v___y_3189_, v___y_3190_, v___y_3191_);
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1_spec__1_spec__5___boxed(lean_object** _args){
lean_object* v_upperBound_3195_ = _args[0];
lean_object* v___x_3196_ = _args[1];
lean_object* v_pre_3197_ = _args[2];
lean_object* v_post_3198_ = _args[3];
lean_object* v_usedLetOnly_3199_ = _args[4];
lean_object* v_skipConstInApp_3200_ = _args[5];
lean_object* v_skipInstances_3201_ = _args[6];
lean_object* v___x_3202_ = _args[7];
lean_object* v_inst_3203_ = _args[8];
lean_object* v_R_3204_ = _args[9];
lean_object* v_a_3205_ = _args[10];
lean_object* v_b_3206_ = _args[11];
lean_object* v_c_3207_ = _args[12];
lean_object* v___y_3208_ = _args[13];
lean_object* v___y_3209_ = _args[14];
lean_object* v___y_3210_ = _args[15];
lean_object* v___y_3211_ = _args[16];
lean_object* v___y_3212_ = _args[17];
lean_object* v___y_3213_ = _args[18];
_start:
{
uint8_t v_usedLetOnly_boxed_3214_; uint8_t v_skipConstInApp_boxed_3215_; uint8_t v_skipInstances_boxed_3216_; lean_object* v_res_3217_; 
v_usedLetOnly_boxed_3214_ = lean_unbox(v_usedLetOnly_3199_);
v_skipConstInApp_boxed_3215_ = lean_unbox(v_skipConstInApp_3200_);
v_skipInstances_boxed_3216_ = lean_unbox(v_skipInstances_3201_);
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1_spec__1_spec__5(v_upperBound_3195_, v___x_3196_, v_pre_3197_, v_post_3198_, v_usedLetOnly_boxed_3214_, v_skipConstInApp_boxed_3215_, v_skipInstances_boxed_3216_, v___x_3202_, v_inst_3203_, v_R_3204_, v_a_3205_, v_b_3206_, v_c_3207_, v___y_3208_, v___y_3209_, v___y_3210_, v___y_3211_, v___y_3212_);
v_res_3217_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3217_, 0, _res.v0);
}
lean_dec(v___y_3212_);
lean_dec_ref(v___y_3211_);
lean_dec(v___y_3210_);
lean_dec_ref(v___y_3209_);
lean_dec(v___y_3208_);
lean_dec(v___x_3202_);
lean_dec_ref(v___x_3196_);
lean_dec(v_upperBound_3195_);
return v_res_3217_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitForall___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1_spec__1_spec__6_spec__8(lean_object* v_00_u03b1_3218_, lean_object* v_name_3219_, uint8_t v_bi_3220_, lean_object* v_type_3221_, lean_object* v_k_3222_, uint8_t v_kind_3223_, lean_object* v___y_3224_, lean_object* v___y_3225_, lean_object* v___y_3226_, lean_object* v___y_3227_, lean_object* v___y_3228_){
_start:
{
return l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitForall___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1_spec__1_spec__6_spec__8___redArg(v_name_3219_, v_bi_3220_, v_type_3221_, v_k_3222_, v_kind_3223_, v___y_3224_, v___y_3225_, v___y_3226_, v___y_3227_, v___y_3228_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitForall___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1_spec__1_spec__6_spec__8___boxed(lean_object* v_00_u03b1_3232_, lean_object* v_name_3233_, lean_object* v_bi_3234_, lean_object* v_type_3235_, lean_object* v_k_3236_, lean_object* v_kind_3237_, lean_object* v___y_3238_, lean_object* v___y_3239_, lean_object* v___y_3240_, lean_object* v___y_3241_, lean_object* v___y_3242_, lean_object* v___y_3243_){
_start:
{
uint8_t v_bi_boxed_3244_; uint8_t v_kind_boxed_3245_; lean_object* v_res_3246_; 
v_bi_boxed_3244_ = lean_unbox(v_bi_3234_);
v_kind_boxed_3245_ = lean_unbox(v_kind_3237_);
{
struct lean_results_1 _res = l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitForall___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1_spec__1_spec__6_spec__8(v_00_u03b1_3232_, v_name_3233_, v_bi_boxed_3244_, v_type_3235_, v_k_3236_, v_kind_boxed_3245_, v___y_3238_, v___y_3239_, v___y_3240_, v___y_3241_, v___y_3242_);
v_res_3246_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3246_, 0, _res.v0);
}
lean_dec(v___y_3242_);
lean_dec_ref(v___y_3241_);
lean_dec(v___y_3240_);
lean_dec_ref(v___y_3239_);
lean_dec(v___y_3238_);
return v_res_3246_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLetDecl___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLet___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1_spec__1_spec__8_spec__11(lean_object* v_00_u03b1_3247_, lean_object* v_name_3248_, lean_object* v_type_3249_, lean_object* v_val_3250_, lean_object* v_k_3251_, uint8_t v_nondep_3252_, uint8_t v_kind_3253_, lean_object* v___y_3254_, lean_object* v___y_3255_, lean_object* v___y_3256_, lean_object* v___y_3257_, lean_object* v___y_3258_){
_start:
{
return l_Lean_Meta_withLetDecl___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLet___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1_spec__1_spec__8_spec__11___redArg(v_name_3248_, v_type_3249_, v_val_3250_, v_k_3251_, v_nondep_3252_, v_kind_3253_, v___y_3254_, v___y_3255_, v___y_3256_, v___y_3257_, v___y_3258_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLetDecl___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLet___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1_spec__1_spec__8_spec__11___boxed(lean_object* v_00_u03b1_3262_, lean_object* v_name_3263_, lean_object* v_type_3264_, lean_object* v_val_3265_, lean_object* v_k_3266_, lean_object* v_nondep_3267_, lean_object* v_kind_3268_, lean_object* v___y_3269_, lean_object* v___y_3270_, lean_object* v___y_3271_, lean_object* v___y_3272_, lean_object* v___y_3273_, lean_object* v___y_3274_){
_start:
{
uint8_t v_nondep_boxed_3275_; uint8_t v_kind_boxed_3276_; lean_object* v_res_3277_; 
v_nondep_boxed_3275_ = lean_unbox(v_nondep_3267_);
v_kind_boxed_3276_ = lean_unbox(v_kind_3268_);
{
struct lean_results_1 _res = l_Lean_Meta_withLetDecl___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLet___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1_spec__1_spec__8_spec__11(v_00_u03b1_3262_, v_name_3263_, v_type_3264_, v_val_3265_, v_k_3266_, v_nondep_boxed_3275_, v_kind_boxed_3276_, v___y_3269_, v___y_3270_, v___y_3271_, v___y_3272_, v___y_3273_);
v_res_3277_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3277_, 0, _res.v0);
}
lean_dec(v___y_3273_);
lean_dec_ref(v___y_3272_);
lean_dec(v___y_3271_);
lean_dec_ref(v___y_3270_);
lean_dec(v___y_3269_);
return v_res_3277_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1_spec__1_spec__9_spec__13(lean_object* v_00_u03b1_3278_, lean_object* v_ref_3279_, lean_object* v___y_3280_, lean_object* v___y_3281_, lean_object* v___y_3282_, lean_object* v___y_3283_){
_start:
{
return l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1_spec__1_spec__9_spec__13___redArg(v_ref_3279_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1_spec__1_spec__9_spec__13___boxed(lean_object* v_00_u03b1_3287_, lean_object* v_ref_3288_, lean_object* v___y_3289_, lean_object* v___y_3290_, lean_object* v___y_3291_, lean_object* v___y_3292_, lean_object* v___y_3293_){
_start:
{
lean_object* v_res_3294_; 
{
struct lean_results_1 _res = l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1_spec__1_spec__9_spec__13(v_00_u03b1_3287_, v_ref_3288_, v___y_3289_, v___y_3290_, v___y_3291_, v___y_3292_);
v_res_3294_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3294_, 0, _res.v0);
}
lean_dec(v___y_3292_);
lean_dec_ref(v___y_3291_);
lean_dec(v___y_3290_);
lean_dec_ref(v___y_3289_);
return v_res_3294_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1_spec__1_spec__9(lean_object* v_00_u03b1_3295_, lean_object* v_x_3296_, lean_object* v___y_3297_, lean_object* v___y_3298_, lean_object* v___y_3299_, lean_object* v___y_3300_, lean_object* v___y_3301_){
_start:
{
return l_Lean_Meta_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1_spec__1_spec__9___redArg(v_x_3296_, v___y_3297_, v___y_3298_, v___y_3299_, v___y_3300_, v___y_3301_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1_spec__1_spec__9___boxed(lean_object* v_00_u03b1_3305_, lean_object* v_x_3306_, lean_object* v___y_3307_, lean_object* v___y_3308_, lean_object* v___y_3309_, lean_object* v___y_3310_, lean_object* v___y_3311_, lean_object* v___y_3312_){
_start:
{
lean_object* v_res_3313_; 
{
struct lean_results_1 _res = l_Lean_Meta_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1_spec__1_spec__9(v_00_u03b1_3305_, v_x_3306_, v___y_3307_, v___y_3308_, v___y_3309_, v___y_3310_, v___y_3311_);
v_res_3313_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3313_, 0, _res.v0);
}
lean_dec(v___y_3311_);
lean_dec_ref(v___y_3310_);
lean_dec(v___y_3309_);
lean_dec_ref(v___y_3308_);
lean_dec(v___y_3307_);
return v_res_3313_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1_spec__1_spec__10(lean_object* v_00_u03b2_3314_, lean_object* v_m_3315_, lean_object* v_a_3316_, lean_object* v_b_3317_){
_start:
{
lean_object* v___x_3318_; 
v___x_3318_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1_spec__1_spec__10___redArg(v_m_3315_, v_a_3316_, v_b_3317_);
return v___x_3318_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1_spec__1_spec__2_spec__3(lean_object* v_00_u03b2_3319_, lean_object* v_a_3320_, lean_object* v_x_3321_){
_start:
{
lean_object* v___x_3322_; 
v___x_3322_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1_spec__1_spec__2_spec__3___redArg(v_a_3320_, v_x_3321_);
return v___x_3322_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1_spec__1_spec__2_spec__3___boxed(lean_object* v_00_u03b2_3323_, lean_object* v_a_3324_, lean_object* v_x_3325_){
_start:
{
lean_object* v_res_3326_; 
v_res_3326_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1_spec__1_spec__2_spec__3(v_00_u03b2_3323_, v_a_3324_, v_x_3325_);
lean_dec(v_x_3325_);
lean_dec_ref(v_a_3324_);
return v_res_3326_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1_spec__1_spec__10_spec__15(lean_object* v_00_u03b2_3327_, lean_object* v_a_3328_, lean_object* v_x_3329_){
_start:
{
uint8_t v___x_3330_; 
v___x_3330_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1_spec__1_spec__10_spec__15___redArg(v_a_3328_, v_x_3329_);
return v___x_3330_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1_spec__1_spec__10_spec__15___boxed(lean_object* v_00_u03b2_3331_, lean_object* v_a_3332_, lean_object* v_x_3333_){
_start:
{
uint8_t v_res_3334_; lean_object* v_r_3335_; 
v_res_3334_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1_spec__1_spec__10_spec__15(v_00_u03b2_3331_, v_a_3332_, v_x_3333_);
lean_dec(v_x_3333_);
lean_dec_ref(v_a_3332_);
v_r_3335_ = lean_box(v_res_3334_);
return v_r_3335_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1_spec__1_spec__10_spec__16(lean_object* v_00_u03b2_3336_, lean_object* v_data_3337_){
_start:
{
lean_object* v___x_3338_; 
v___x_3338_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1_spec__1_spec__10_spec__16___redArg(v_data_3337_);
return v___x_3338_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1_spec__1_spec__10_spec__17(lean_object* v_00_u03b2_3339_, lean_object* v_a_3340_, lean_object* v_b_3341_, lean_object* v_x_3342_){
_start:
{
lean_object* v___x_3343_; 
v___x_3343_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1_spec__1_spec__10_spec__17___redArg(v_a_3340_, v_b_3341_, v_x_3342_);
return v___x_3343_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1_spec__1_spec__10_spec__16_spec__17(lean_object* v_00_u03b2_3344_, lean_object* v_i_3345_, lean_object* v_source_3346_, lean_object* v_target_3347_){
_start:
{
lean_object* v___x_3348_; 
v___x_3348_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1_spec__1_spec__10_spec__16_spec__17___redArg(v_i_3345_, v_source_3346_, v_target_3347_);
return v___x_3348_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1_spec__1_spec__10_spec__16_spec__17_spec__18(lean_object* v_00_u03b2_3349_, lean_object* v_x_3350_, lean_object* v_x_3351_){
_start:
{
lean_object* v___x_3352_; 
v___x_3352_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_etaStructReduce_spec__1_spec__1_spec__10_spec__16_spec__17_spec__18___redArg(v_x_3350_, v_x_3351_);
return v___x_3352_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Structure_0__Lean_Meta_instantiateStructDefaultValueFn_x3f_go_x3f___redArg___lam__1(lean_object* v_binderType_3353_, lean_object* v_inst_3354_, lean_object* v_toBind_3355_, lean_object* v___f_3356_, lean_object* v_____do__lift_3357_){
_start:
{
lean_object* v___x_3358_; lean_object* v___x_3359_; lean_object* v___x_3360_; 
v___x_3358_ = lean_alloc_closure((void*)(l_Lean_Meta_isDefEq___boxed), 7, 2);
lean_closure_set(v___x_3358_, 0, v_____do__lift_3357_);
lean_closure_set(v___x_3358_, 1, v_binderType_3353_);
v___x_3359_ = lean_apply_2(v_inst_3354_, lean_box(0), v___x_3358_);
v___x_3360_ = lean_apply_4(v_toBind_3355_, lean_box(0), lean_box(0), v___x_3359_, v___f_3356_);
return v___x_3360_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Structure_0__Lean_Meta_instantiateStructDefaultValueFn_x3f_go_x3f___redArg___lam__0___boxed(lean_object* v_toPure_3361_, lean_object* v_usedFields_3362_, lean_object* v_binderName_3363_, lean_object* v_body_3364_, lean_object* v_val_3365_, lean_object* v_inst_3366_, lean_object* v_inst_3367_, lean_object* v_fieldVal_x3f_3368_, lean_object* v_____do__lift_3369_){
_start:
{
uint8_t v_____do__lift_285__boxed_3370_; lean_object* v_res_3371_; 
v_____do__lift_285__boxed_3370_ = lean_unbox(v_____do__lift_3369_);
v_res_3371_ = l___private_Lean_Meta_Structure_0__Lean_Meta_instantiateStructDefaultValueFn_x3f_go_x3f___redArg___lam__0(v_toPure_3361_, v_usedFields_3362_, v_binderName_3363_, v_body_3364_, v_val_3365_, v_inst_3366_, v_inst_3367_, v_fieldVal_x3f_3368_, v_____do__lift_285__boxed_3370_);
lean_dec_ref(v_val_3365_);
lean_dec_ref(v_body_3364_);
return v_res_3371_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Structure_0__Lean_Meta_instantiateStructDefaultValueFn_x3f_go_x3f___redArg___lam__2(lean_object* v_toPure_3372_, lean_object* v_usedFields_3373_, lean_object* v_binderName_3374_, lean_object* v_body_3375_, lean_object* v_inst_3376_, lean_object* v_inst_3377_, lean_object* v_fieldVal_x3f_3378_, lean_object* v_binderType_3379_, lean_object* v_toBind_3380_, lean_object* v_____x_3381_){
_start:
{
if (lean_obj_tag(v_____x_3381_) == 1)
{
lean_object* v_val_3382_; lean_object* v___f_3383_; lean_object* v___f_3384_; lean_object* v___x_3385_; lean_object* v___x_3386_; lean_object* v___x_3387_; 
v_val_3382_ = lean_ctor_get(v_____x_3381_, 0);
lean_inc_n(v_val_3382_, 2);
lean_dec_ref_known(v_____x_3381_, 1);
lean_inc_n(v_inst_3377_, 2);
v___f_3383_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Structure_0__Lean_Meta_instantiateStructDefaultValueFn_x3f_go_x3f___redArg___lam__0___boxed), 9, 8);
lean_closure_set(v___f_3383_, 0, v_toPure_3372_);
lean_closure_set(v___f_3383_, 1, v_usedFields_3373_);
lean_closure_set(v___f_3383_, 2, v_binderName_3374_);
lean_closure_set(v___f_3383_, 3, v_body_3375_);
lean_closure_set(v___f_3383_, 4, v_val_3382_);
lean_closure_set(v___f_3383_, 5, v_inst_3376_);
lean_closure_set(v___f_3383_, 6, v_inst_3377_);
lean_closure_set(v___f_3383_, 7, v_fieldVal_x3f_3378_);
lean_inc(v_toBind_3380_);
v___f_3384_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Structure_0__Lean_Meta_instantiateStructDefaultValueFn_x3f_go_x3f___redArg___lam__1), 5, 4);
lean_closure_set(v___f_3384_, 0, v_binderType_3379_);
lean_closure_set(v___f_3384_, 1, v_inst_3377_);
lean_closure_set(v___f_3384_, 2, v_toBind_3380_);
lean_closure_set(v___f_3384_, 3, v___f_3383_);
v___x_3385_ = lean_alloc_closure((void*)(l_Lean_Meta_inferType___boxed), 6, 1);
lean_closure_set(v___x_3385_, 0, v_val_3382_);
v___x_3386_ = lean_apply_2(v_inst_3377_, lean_box(0), v___x_3385_);
v___x_3387_ = lean_apply_4(v_toBind_3380_, lean_box(0), lean_box(0), v___x_3386_, v___f_3384_);
return v___x_3387_;
}
else
{
lean_object* v___x_3388_; lean_object* v___x_3389_; 
lean_dec(v_____x_3381_);
lean_dec(v_toBind_3380_);
lean_dec_ref(v_binderType_3379_);
lean_dec(v_fieldVal_x3f_3378_);
lean_dec(v_inst_3377_);
lean_dec_ref(v_inst_3376_);
lean_dec_ref(v_body_3375_);
lean_dec(v_binderName_3374_);
lean_dec(v_usedFields_3373_);
v___x_3388_ = lean_box(0);
v___x_3389_ = lean_apply_2(v_toPure_3372_, lean_box(0), v___x_3388_);
return v___x_3389_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Structure_0__Lean_Meta_instantiateStructDefaultValueFn_x3f_go_x3f___redArg(lean_object* v_inst_3393_, lean_object* v_inst_3394_, lean_object* v_fieldVal_x3f_3395_, lean_object* v_usedFields_3396_, lean_object* v_e_3397_){
_start:
{
lean_object* v_toApplicative_3398_; lean_object* v_toBind_3399_; lean_object* v_toPure_3400_; 
v_toApplicative_3398_ = lean_ctor_get(v_inst_3393_, 0);
v_toBind_3399_ = lean_ctor_get(v_inst_3393_, 1);
v_toPure_3400_ = lean_ctor_get(v_toApplicative_3398_, 1);
lean_inc(v_toPure_3400_);
if (lean_ptr_tag(v_e_3397_) == 6)
{
lean_object* v_binderName_3405_; lean_object* v_binderType_3406_; lean_object* v_body_3407_; lean_object* v___f_3408_; lean_object* v___x_3409_; lean_object* v___x_3410_; 
lean_inc_n(v_toBind_3399_, 2);
v_binderName_3405_ = lean_ctor_get(v_e_3397_, 0);
lean_inc_n(v_binderName_3405_, 2);
v_binderType_3406_ = lean_ctor_get(v_e_3397_, 1);
lean_inc_ref(v_binderType_3406_);
v_body_3407_ = lean_ctor_get(v_e_3397_, 2);
lean_inc_ref(v_body_3407_);
lean_dec_ref_known(v_e_3397_, 3);
lean_inc(v_fieldVal_x3f_3395_);
v___f_3408_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Structure_0__Lean_Meta_instantiateStructDefaultValueFn_x3f_go_x3f___redArg___lam__2), 10, 9);
lean_closure_set(v___f_3408_, 0, v_toPure_3400_);
lean_closure_set(v___f_3408_, 1, v_usedFields_3396_);
lean_closure_set(v___f_3408_, 2, v_binderName_3405_);
lean_closure_set(v___f_3408_, 3, v_body_3407_);
lean_closure_set(v___f_3408_, 4, v_inst_3393_);
lean_closure_set(v___f_3408_, 5, v_inst_3394_);
lean_closure_set(v___f_3408_, 6, v_fieldVal_x3f_3395_);
lean_closure_set(v___f_3408_, 7, v_binderType_3406_);
lean_closure_set(v___f_3408_, 8, v_toBind_3399_);
v___x_3409_ = lean_apply_1(v_fieldVal_x3f_3395_, v_binderName_3405_);
v___x_3410_ = lean_apply_4(v_toBind_3399_, lean_box(0), lean_box(0), v___x_3409_, v___f_3408_);
return v___x_3410_;
}
else
{
lean_object* v___x_3412_; uint8_t v_isShared_3413_; uint8_t v_isSharedCheck_3427_; 
lean_dec(v_fieldVal_x3f_3395_);
lean_dec(v_inst_3394_);
v_isSharedCheck_3427_ = !lean_is_exclusive(v_inst_3393_);
if (v_isSharedCheck_3427_ == 0)
{
lean_object* v_unused_3428_; lean_object* v_unused_3429_; 
v_unused_3428_ = lean_ctor_get(v_inst_3393_, 1);
lean_dec(v_unused_3428_);
v_unused_3429_ = lean_ctor_get(v_inst_3393_, 0);
lean_dec(v_unused_3429_);
v___x_3412_ = v_inst_3393_;
v_isShared_3413_ = v_isSharedCheck_3427_;
goto v_resetjp_3411_;
}
else
{
lean_dec(v_inst_3393_);
v___x_3412_ = lean_box(0);
v_isShared_3413_ = v_isSharedCheck_3427_;
goto v_resetjp_3411_;
}
v_resetjp_3411_:
{
lean_object* v___x_3414_; uint8_t v___x_3415_; 
v___x_3414_ = l_Lean_Expr_cleanupAnnotations(v_e_3397_);
v___x_3415_ = l_Lean_Expr_isApp(v___x_3414_);
if (v___x_3415_ == 0)
{
lean_dec_ref(v___x_3414_);
lean_del_object(v___x_3412_);
goto v___jp_3401_;
}
else
{
lean_object* v___x_3416_; uint8_t v___x_3417_; 
v___x_3416_ = l_Lean_Expr_appFnCleanup___redArg(v___x_3414_);
v___x_3417_ = l_Lean_Expr_isApp(v___x_3416_);
if (v___x_3417_ == 0)
{
lean_dec_ref(v___x_3416_);
lean_dec_ref(v___x_3414_);
lean_del_object(v___x_3412_);
goto v___jp_3401_;
}
else
{
lean_object* v___x_3418_; lean_object* v___x_3419_; uint8_t v___x_3420_; 
v___x_3418_ = l_Lean_Expr_appFnCleanup___redArg(v___x_3416_);
lean_dec_ref(v___x_3416_);
v___x_3419_ = ((lean_object*)(l___private_Lean_Meta_Structure_0__Lean_Meta_instantiateStructDefaultValueFn_x3f_go_x3f___redArg___closed__1));
v___x_3420_ = l_Lean_Expr_isConstOf(v___x_3418_, v___x_3419_);
lean_dec_ref(v___x_3418_);
if (v___x_3420_ == 0)
{
lean_dec_ref(v___x_3414_);
lean_del_object(v___x_3412_);
goto v___jp_3401_;
}
else
{
lean_object* v_arg_3421_; lean_object* v___x_3423_; 
lean_dec_ref(v_e_3397_);
v_arg_3421_ = lean_ctor_get(v___x_3414_, 1);
lean_inc_ref(v_arg_3421_);
lean_dec_ref(v___x_3414_);
if (v_isShared_3413_ == 0)
{
lean_ctor_set(v___x_3412_, 1, v_arg_3421_);
lean_ctor_set(v___x_3412_, 0, v_usedFields_3396_);
v___x_3423_ = v___x_3412_;
goto v_reusejp_3422_;
}
else
{
lean_object* v_reuseFailAlloc_3426_; 
v_reuseFailAlloc_3426_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3426_, 0, v_usedFields_3396_);
lean_ctor_set(v_reuseFailAlloc_3426_, 1, v_arg_3421_);
v___x_3423_ = v_reuseFailAlloc_3426_;
goto v_reusejp_3422_;
}
v_reusejp_3422_:
{
lean_object* v___x_3424_; lean_object* v___x_3425_; 
v___x_3424_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3424_, 0, v___x_3423_);
v___x_3425_ = lean_apply_2(v_toPure_3400_, lean_box(0), v___x_3424_);
return v___x_3425_;
}
}
}
}
}
}
v___jp_3401_:
{
lean_object* v___x_3402_; lean_object* v___x_3403_; lean_object* v___x_3404_; 
v___x_3402_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3402_, 0, v_usedFields_3396_);
lean_ctor_set(v___x_3402_, 1, v_e_3397_);
v___x_3403_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3403_, 0, v___x_3402_);
v___x_3404_ = lean_apply_2(v_toPure_3400_, lean_box(0), v___x_3403_);
return v___x_3404_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Structure_0__Lean_Meta_instantiateStructDefaultValueFn_x3f_go_x3f___redArg___lam__0(lean_object* v_toPure_3430_, lean_object* v_usedFields_3431_, lean_object* v_binderName_3432_, lean_object* v_body_3433_, lean_object* v_val_3434_, lean_object* v_inst_3435_, lean_object* v_inst_3436_, lean_object* v_fieldVal_x3f_3437_, uint8_t v_____do__lift_3438_){
_start:
{
if (v_____do__lift_3438_ == 0)
{
lean_object* v___x_3439_; lean_object* v___x_3440_; 
lean_dec(v_fieldVal_x3f_3437_);
lean_dec(v_inst_3436_);
lean_dec_ref(v_inst_3435_);
lean_dec(v_binderName_3432_);
lean_dec(v_usedFields_3431_);
v___x_3439_ = lean_box(0);
v___x_3440_ = lean_apply_2(v_toPure_3430_, lean_box(0), v___x_3439_);
return v___x_3440_;
}
else
{
lean_object* v___x_3441_; lean_object* v___x_3442_; lean_object* v___x_3443_; 
lean_dec(v_toPure_3430_);
v___x_3441_ = l_Lean_NameSet_insert(v_usedFields_3431_, v_binderName_3432_);
v___x_3442_ = lean_expr_instantiate1(v_body_3433_, v_val_3434_);
v___x_3443_ = l___private_Lean_Meta_Structure_0__Lean_Meta_instantiateStructDefaultValueFn_x3f_go_x3f___redArg(v_inst_3435_, v_inst_3436_, v_fieldVal_x3f_3437_, v___x_3441_, v___x_3442_);
return v___x_3443_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Structure_0__Lean_Meta_instantiateStructDefaultValueFn_x3f_go_x3f(lean_object* v_m_3444_, lean_object* v_inst_3445_, lean_object* v_inst_3446_, lean_object* v_fieldVal_x3f_3447_, lean_object* v_usedFields_3448_, lean_object* v_e_3449_){
_start:
{
lean_object* v___x_3450_; 
v___x_3450_ = l___private_Lean_Meta_Structure_0__Lean_Meta_instantiateStructDefaultValueFn_x3f_go_x3f___redArg(v_inst_3445_, v_inst_3446_, v_fieldVal_x3f_3447_, v_usedFields_3448_, v_e_3449_);
return v___x_3450_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_instantiateStructDefaultValueFn_x3f___redArg___lam__0(lean_object* v_inst_3451_, lean_object* v_inst_3452_, lean_object* v_fieldVal_x3f_3453_, lean_object* v_toPure_3454_, lean_object* v_____s_3455_){
_start:
{
lean_object* v_fst_3456_; 
v_fst_3456_ = lean_ctor_get(v_____s_3455_, 0);
if (!lean_is_scalar(v_fst_3456_))
{
lean_object* v_val_3460_; lean_object* v___x_3461_; 
lean_inc_ref(v_fst_3456_);
lean_dec_ref(v_____s_3455_);
lean_dec(v_fieldVal_x3f_3453_);
lean_dec(v_inst_3452_);
lean_dec_ref(v_inst_3451_);
v_val_3460_ = lean_ctor_get(v_fst_3456_, 0);
lean_inc(v_val_3460_);
lean_dec_ref_known(v_fst_3456_, 1);
v___x_3461_ = lean_apply_2(v_toPure_3454_, lean_box(0), v_val_3460_);
return v___x_3461_;
}
else
{
lean_object* v_snd_3457_; lean_object* v___x_3458_; lean_object* v___x_3459_; 
lean_dec(v_toPure_3454_);
v_snd_3457_ = lean_ctor_get(v_____s_3455_, 1);
lean_inc(v_snd_3457_);
lean_dec_ref(v_____s_3455_);
v___x_3458_ = l_Lean_NameSet_empty;
v___x_3459_ = l___private_Lean_Meta_Structure_0__Lean_Meta_instantiateStructDefaultValueFn_x3f_go_x3f___redArg(v_inst_3451_, v_inst_3452_, v_fieldVal_x3f_3453_, v___x_3458_, v_snd_3457_);
return v___x_3459_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_instantiateStructDefaultValueFn_x3f___redArg___lam__1(lean_object* v_body_3462_, lean_object* v_a_3463_, lean_object* v___x_3464_, lean_object* v_toPure_3465_, lean_object* v_____r_3466_){
_start:
{
lean_object* v___x_3467_; lean_object* v___x_3468_; lean_object* v___x_3469_; lean_object* v___x_3470_; 
v___x_3467_ = lean_expr_instantiate1(v_body_3462_, v_a_3463_);
v___x_3468_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3468_, 0, v___x_3464_);
lean_ctor_set(v___x_3468_, 1, v___x_3467_);
v___x_3469_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3469_, 0, v___x_3468_);
v___x_3470_ = lean_apply_2(v_toPure_3465_, lean_box(0), v___x_3469_);
return v___x_3470_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_instantiateStructDefaultValueFn_x3f___redArg___lam__1___boxed(lean_object* v_body_3471_, lean_object* v_a_3472_, lean_object* v___x_3473_, lean_object* v_toPure_3474_, lean_object* v_____r_3475_){
_start:
{
lean_object* v_res_3476_; 
v_res_3476_ = l_Lean_Meta_instantiateStructDefaultValueFn_x3f___redArg___lam__1(v_body_3471_, v_a_3472_, v___x_3473_, v_toPure_3474_, v_____r_3475_);
lean_dec_ref(v_a_3472_);
lean_dec_ref(v_body_3471_);
return v_res_3476_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_instantiateStructDefaultValueFn_x3f___redArg___lam__2(lean_object* v_snd_3479_, lean_object* v_toPure_3480_, lean_object* v___f_3481_, uint8_t v_____do__lift_3482_){
_start:
{
if (v_____do__lift_3482_ == 0)
{
lean_object* v___x_3483_; lean_object* v___x_3484_; lean_object* v___x_3485_; lean_object* v___x_3486_; 
lean_dec(v___f_3481_);
v___x_3483_ = ((lean_object*)(l_Lean_Meta_instantiateStructDefaultValueFn_x3f___redArg___lam__2___closed__0));
v___x_3484_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3484_, 0, v___x_3483_);
lean_ctor_set(v___x_3484_, 1, v_snd_3479_);
v___x_3485_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3485_, 0, v___x_3484_);
v___x_3486_ = lean_apply_2(v_toPure_3480_, lean_box(0), v___x_3485_);
return v___x_3486_;
}
else
{
lean_object* v___x_3487_; lean_object* v___x_3488_; 
lean_dec(v_toPure_3480_);
lean_dec(v_snd_3479_);
v___x_3487_ = lean_box(0);
v___x_3488_ = lean_apply_1(v___f_3481_, v___x_3487_);
return v___x_3488_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_instantiateStructDefaultValueFn_x3f___redArg___lam__2___boxed(lean_object* v_snd_3489_, lean_object* v_toPure_3490_, lean_object* v___f_3491_, lean_object* v_____do__lift_3492_){
_start:
{
uint8_t v_____do__lift_564__boxed_3493_; lean_object* v_res_3494_; 
v_____do__lift_564__boxed_3493_ = lean_unbox(v_____do__lift_3492_);
v_res_3494_ = l_Lean_Meta_instantiateStructDefaultValueFn_x3f___redArg___lam__2(v_snd_3489_, v_toPure_3490_, v___f_3491_, v_____do__lift_564__boxed_3493_);
return v_res_3494_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_instantiateStructDefaultValueFn_x3f___redArg___lam__3(lean_object* v_binderType_3495_, lean_object* v_inst_3496_, lean_object* v_toBind_3497_, lean_object* v___f_3498_, lean_object* v_____do__lift_3499_){
_start:
{
lean_object* v___x_3500_; lean_object* v___x_3501_; lean_object* v___x_3502_; 
v___x_3500_ = lean_alloc_closure((void*)(l_Lean_Meta_isDefEq___boxed), 7, 2);
lean_closure_set(v___x_3500_, 0, v_____do__lift_3499_);
lean_closure_set(v___x_3500_, 1, v_binderType_3495_);
v___x_3501_ = lean_apply_2(v_inst_3496_, lean_box(0), v___x_3500_);
v___x_3502_ = lean_apply_4(v_toBind_3497_, lean_box(0), lean_box(0), v___x_3501_, v___f_3498_);
return v___x_3502_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_instantiateStructDefaultValueFn_x3f___redArg___lam__4(lean_object* v___x_3503_, lean_object* v_toPure_3504_, lean_object* v_levels_x3f_3505_, lean_object* v_inst_3506_, lean_object* v_toBind_3507_, lean_object* v_a_3508_, lean_object* v_x_3509_, lean_object* v___y_3510_){
_start:
{
lean_object* v_snd_3511_; lean_object* v___x_3513_; uint8_t v_isShared_3514_; uint8_t v_isSharedCheck_3531_; 
v_snd_3511_ = lean_ctor_get(v___y_3510_, 1);
v_isSharedCheck_3531_ = !lean_is_exclusive(v___y_3510_);
if (v_isSharedCheck_3531_ == 0)
{
lean_object* v_unused_3532_; 
v_unused_3532_ = lean_ctor_get(v___y_3510_, 0);
lean_dec(v_unused_3532_);
v___x_3513_ = v___y_3510_;
v_isShared_3514_ = v_isSharedCheck_3531_;
goto v_resetjp_3512_;
}
else
{
lean_inc(v_snd_3511_);
lean_dec(v___y_3510_);
v___x_3513_ = lean_box(0);
v_isShared_3514_ = v_isSharedCheck_3531_;
goto v_resetjp_3512_;
}
v_resetjp_3512_:
{
if (lean_obj_tag(v_snd_3511_) == 6)
{
lean_object* v_binderType_3515_; lean_object* v_body_3516_; lean_object* v___f_3517_; 
lean_del_object(v___x_3513_);
v_binderType_3515_ = lean_ctor_get(v_snd_3511_, 1);
lean_inc_ref(v_binderType_3515_);
v_body_3516_ = lean_ctor_get(v_snd_3511_, 2);
lean_inc(v_toPure_3504_);
lean_inc(v___x_3503_);
lean_inc_ref(v_a_3508_);
lean_inc_ref(v_body_3516_);
v___f_3517_ = lean_alloc_closure((void*)(l_Lean_Meta_instantiateStructDefaultValueFn_x3f___redArg___lam__1___boxed), 5, 4);
lean_closure_set(v___f_3517_, 0, v_body_3516_);
lean_closure_set(v___f_3517_, 1, v_a_3508_);
lean_closure_set(v___f_3517_, 2, v___x_3503_);
lean_closure_set(v___f_3517_, 3, v_toPure_3504_);
if (!lean_is_scalar(v_levels_x3f_3505_))
{
lean_object* v___x_3523_; lean_object* v___x_3524_; 
lean_inc_ref(v_body_3516_);
lean_dec_ref(v___f_3517_);
lean_dec_ref(v_binderType_3515_);
lean_dec_ref_known(v_snd_3511_, 3);
lean_dec(v_toBind_3507_);
lean_dec(v_inst_3506_);
v___x_3523_ = lean_box(0);
v___x_3524_ = l_Lean_Meta_instantiateStructDefaultValueFn_x3f___redArg___lam__1(v_body_3516_, v_a_3508_, v___x_3503_, v_toPure_3504_, v___x_3523_);
lean_dec_ref(v_a_3508_);
lean_dec_ref(v_body_3516_);
return v___x_3524_;
}
else
{
lean_object* v___f_3518_; lean_object* v___f_3519_; lean_object* v___x_3520_; lean_object* v___x_3521_; lean_object* v___x_3522_; 
lean_dec(v___x_3503_);
v___f_3518_ = lean_alloc_closure((void*)(l_Lean_Meta_instantiateStructDefaultValueFn_x3f___redArg___lam__2___boxed), 4, 3);
lean_closure_set(v___f_3518_, 0, v_snd_3511_);
lean_closure_set(v___f_3518_, 1, v_toPure_3504_);
lean_closure_set(v___f_3518_, 2, v___f_3517_);
lean_inc(v_toBind_3507_);
lean_inc(v_inst_3506_);
v___f_3519_ = lean_alloc_closure((void*)(l_Lean_Meta_instantiateStructDefaultValueFn_x3f___redArg___lam__3), 5, 4);
lean_closure_set(v___f_3519_, 0, v_binderType_3515_);
lean_closure_set(v___f_3519_, 1, v_inst_3506_);
lean_closure_set(v___f_3519_, 2, v_toBind_3507_);
lean_closure_set(v___f_3519_, 3, v___f_3518_);
v___x_3520_ = lean_alloc_closure((void*)(l_Lean_Meta_inferType___boxed), 6, 1);
lean_closure_set(v___x_3520_, 0, v_a_3508_);
v___x_3521_ = lean_apply_2(v_inst_3506_, lean_box(0), v___x_3520_);
v___x_3522_ = lean_apply_4(v_toBind_3507_, lean_box(0), lean_box(0), v___x_3521_, v___f_3519_);
return v___x_3522_;
}
}
else
{
lean_object* v___x_3525_; lean_object* v___x_3527_; 
lean_dec_ref(v_a_3508_);
lean_dec(v_toBind_3507_);
lean_dec(v_inst_3506_);
lean_dec(v___x_3503_);
v___x_3525_ = ((lean_object*)(l_Lean_Meta_instantiateStructDefaultValueFn_x3f___redArg___lam__2___closed__0));
if (v_isShared_3514_ == 0)
{
lean_ctor_set(v___x_3513_, 0, v___x_3525_);
v___x_3527_ = v___x_3513_;
goto v_reusejp_3526_;
}
else
{
lean_object* v_reuseFailAlloc_3530_; 
v_reuseFailAlloc_3530_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3530_, 0, v___x_3525_);
lean_ctor_set(v_reuseFailAlloc_3530_, 1, v_snd_3511_);
v___x_3527_ = v_reuseFailAlloc_3530_;
goto v_reusejp_3526_;
}
v_reusejp_3526_:
{
lean_object* v___x_3528_; lean_object* v___x_3529_; 
v___x_3528_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3528_, 0, v___x_3527_);
v___x_3529_ = lean_apply_2(v_toPure_3504_, lean_box(0), v___x_3528_);
return v___x_3529_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_instantiateStructDefaultValueFn_x3f___redArg___lam__4___boxed(lean_object* v___x_3533_, lean_object* v_toPure_3534_, lean_object* v_levels_x3f_3535_, lean_object* v_inst_3536_, lean_object* v_toBind_3537_, lean_object* v_a_3538_, lean_object* v_x_3539_, lean_object* v___y_3540_){
_start:
{
lean_object* v_res_3541_; 
v_res_3541_ = l_Lean_Meta_instantiateStructDefaultValueFn_x3f___redArg___lam__4(v___x_3533_, v_toPure_3534_, v_levels_x3f_3535_, v_inst_3536_, v_toBind_3537_, v_a_3538_, v_x_3539_, v___y_3540_);
lean_dec(v_levels_x3f_3535_);
return v_res_3541_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_instantiateStructDefaultValueFn_x3f___redArg___lam__5(lean_object* v_toPure_3542_, lean_object* v_levels_x3f_3543_, lean_object* v_inst_3544_, lean_object* v_toBind_3545_, lean_object* v_params_3546_, lean_object* v_inst_3547_, lean_object* v___f_3548_, lean_object* v_val_3549_){
_start:
{
lean_object* v___x_3550_; lean_object* v___f_3551_; lean_object* v___x_3552_; size_t v_sz_3553_; size_t v___x_3554_; lean_object* v___x_3555_; lean_object* v___x_3556_; 
v___x_3550_ = lean_box(0);
lean_inc(v_toBind_3545_);
v___f_3551_ = lean_alloc_closure((void*)(l_Lean_Meta_instantiateStructDefaultValueFn_x3f___redArg___lam__4___boxed), 8, 5);
lean_closure_set(v___f_3551_, 0, v___x_3550_);
lean_closure_set(v___f_3551_, 1, v_toPure_3542_);
lean_closure_set(v___f_3551_, 2, v_levels_x3f_3543_);
lean_closure_set(v___f_3551_, 3, v_inst_3544_);
lean_closure_set(v___f_3551_, 4, v_toBind_3545_);
v___x_3552_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3552_, 0, v___x_3550_);
lean_ctor_set(v___x_3552_, 1, v_val_3549_);
v_sz_3553_ = lean_array_size(v_params_3546_);
v___x_3554_ = ((size_t)0ULL);
v___x_3555_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop(lean_box(0), lean_box(0), lean_box(0), v_inst_3547_, v_params_3546_, v___f_3551_, v_sz_3553_, v___x_3554_, v___x_3552_);
v___x_3556_ = lean_apply_4(v_toBind_3545_, lean_box(0), lean_box(0), v___x_3555_, v___f_3548_);
return v___x_3556_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_instantiateStructDefaultValueFn_x3f___redArg___lam__6(lean_object* v_cinfo_3557_, lean_object* v_us_3558_, uint8_t v___x_3559_, lean_object* v___y_3560_, lean_object* v___y_3561_, lean_object* v___y_3562_, lean_object* v___y_3563_){
_start:
{
return l_Lean_Core_instantiateValueLevelParams(v_cinfo_3557_, v_us_3558_, v___x_3559_, v___y_3562_, v___y_3563_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_instantiateStructDefaultValueFn_x3f___redArg___lam__6___boxed(lean_object* v_cinfo_3567_, lean_object* v_us_3568_, lean_object* v___x_3569_, lean_object* v___y_3570_, lean_object* v___y_3571_, lean_object* v___y_3572_, lean_object* v___y_3573_, lean_object* v___y_3574_){
_start:
{
uint8_t v___x_677__boxed_3575_; lean_object* v_res_3576_; 
v___x_677__boxed_3575_ = lean_unbox(v___x_3569_);
{
struct lean_results_1 _res = l_Lean_Meta_instantiateStructDefaultValueFn_x3f___redArg___lam__6(v_cinfo_3567_, v_us_3568_, v___x_677__boxed_3575_, v___y_3570_, v___y_3571_, v___y_3572_, v___y_3573_);
v_res_3576_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3576_, 0, _res.v0);
}
lean_dec(v___y_3573_);
lean_dec_ref(v___y_3572_);
lean_dec(v___y_3571_);
lean_dec_ref(v___y_3570_);
lean_dec_ref(v_cinfo_3567_);
return v_res_3576_;
}
}
static lean_object* _init_l_Lean_Meta_instantiateStructDefaultValueFn_x3f___redArg___lam__7___closed__3(void){
_start:
{
lean_object* v___x_3580_; lean_object* v___x_3581_; lean_object* v___x_3582_; lean_object* v___x_3583_; lean_object* v___x_3584_; lean_object* v___x_3585_; 
v___x_3580_ = ((lean_object*)(l_Lean_Meta_instantiateStructDefaultValueFn_x3f___redArg___lam__7___closed__2));
v___x_3581_ = lean_unsigned_to_nat(2u);
v___x_3582_ = lean_unsigned_to_nat(202u);
v___x_3583_ = ((lean_object*)(l_Lean_Meta_instantiateStructDefaultValueFn_x3f___redArg___lam__7___closed__1));
v___x_3584_ = ((lean_object*)(l_Lean_Meta_instantiateStructDefaultValueFn_x3f___redArg___lam__7___closed__0));
v___x_3585_ = l_mkPanicMessageWithDecl(v___x_3584_, v___x_3583_, v___x_3582_, v___x_3581_, v___x_3580_);
return v___x_3585_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_instantiateStructDefaultValueFn_x3f___redArg___lam__7(lean_object* v_cinfo_3586_, lean_object* v___x_3587_, lean_object* v_inst_3588_, lean_object* v_toBind_3589_, lean_object* v___f_3590_, lean_object* v_us_3591_){
_start:
{
lean_object* v___x_3592_; lean_object* v___x_3593_; lean_object* v___x_3594_; uint8_t v___x_3595_; 
v___x_3592_ = l_List_lengthTR___redArg(v_us_3591_);
v___x_3593_ = l_Lean_ConstantInfo_levelParams(v_cinfo_3586_);
v___x_3594_ = l_List_lengthTR___redArg(v___x_3593_);
lean_dec(v___x_3593_);
v___x_3595_ = lean_nat_dec_eq(v___x_3592_, v___x_3594_);
lean_dec(v___x_3594_);
lean_dec(v___x_3592_);
if (v___x_3595_ == 0)
{
lean_object* v___x_3596_; lean_object* v___x_3597_; 
lean_dec(v_us_3591_);
lean_dec(v___f_3590_);
lean_dec(v_toBind_3589_);
lean_dec(v_inst_3588_);
lean_dec_ref(v_cinfo_3586_);
v___x_3596_ = lean_obj_once(&l_Lean_Meta_instantiateStructDefaultValueFn_x3f___redArg___lam__7___closed__3, &l_Lean_Meta_instantiateStructDefaultValueFn_x3f___redArg___lam__7___closed__3_once, _init_l_Lean_Meta_instantiateStructDefaultValueFn_x3f___redArg___lam__7___closed__3);
v___x_3597_ = l_panic___redArg(v___x_3587_, v___x_3596_);
return v___x_3597_;
}
else
{
uint8_t v___x_3598_; lean_object* v___x_3599_; lean_object* v___f_3600_; lean_object* v___x_3601_; lean_object* v___x_3602_; 
v___x_3598_ = 0;
v___x_3599_ = lean_box(v___x_3598_);
v___f_3600_ = lean_alloc_closure((void*)(l_Lean_Meta_instantiateStructDefaultValueFn_x3f___redArg___lam__6___boxed), 8, 3);
lean_closure_set(v___f_3600_, 0, v_cinfo_3586_);
lean_closure_set(v___f_3600_, 1, v_us_3591_);
lean_closure_set(v___f_3600_, 2, v___x_3599_);
v___x_3601_ = lean_apply_2(v_inst_3588_, lean_box(0), v___f_3600_);
v___x_3602_ = lean_apply_4(v_toBind_3589_, lean_box(0), lean_box(0), v___x_3601_, v___f_3590_);
return v___x_3602_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_instantiateStructDefaultValueFn_x3f___redArg___lam__7___boxed(lean_object* v_cinfo_3603_, lean_object* v___x_3604_, lean_object* v_inst_3605_, lean_object* v_toBind_3606_, lean_object* v___f_3607_, lean_object* v_us_3608_){
_start:
{
lean_object* v_res_3609_; 
v_res_3609_ = l_Lean_Meta_instantiateStructDefaultValueFn_x3f___redArg___lam__7(v_cinfo_3603_, v___x_3604_, v_inst_3605_, v_toBind_3606_, v___f_3607_, v_us_3608_);
lean_dec(v___x_3604_);
return v_res_3609_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_instantiateStructDefaultValueFn_x3f___redArg___lam__8(lean_object* v___x_3610_, lean_object* v_inst_3611_, lean_object* v_toBind_3612_, lean_object* v___f_3613_, lean_object* v_levels_x3f_3614_, lean_object* v_toPure_3615_, lean_object* v_cinfo_3616_){
_start:
{
lean_object* v___f_3617_; 
lean_inc(v_toBind_3612_);
lean_inc(v_inst_3611_);
lean_inc_ref(v_cinfo_3616_);
v___f_3617_ = lean_alloc_closure((void*)(l_Lean_Meta_instantiateStructDefaultValueFn_x3f___redArg___lam__7___boxed), 6, 5);
lean_closure_set(v___f_3617_, 0, v_cinfo_3616_);
lean_closure_set(v___f_3617_, 1, v___x_3610_);
lean_closure_set(v___f_3617_, 2, v_inst_3611_);
lean_closure_set(v___f_3617_, 3, v_toBind_3612_);
lean_closure_set(v___f_3617_, 4, v___f_3613_);
if (!lean_is_scalar(v_levels_x3f_3614_))
{
lean_object* v_val_3621_; lean_object* v___x_3622_; lean_object* v___x_3623_; 
lean_dec_ref(v_cinfo_3616_);
lean_dec(v_inst_3611_);
v_val_3621_ = lean_ctor_get(v_levels_x3f_3614_, 0);
lean_inc(v_val_3621_);
lean_dec_ref_known(v_levels_x3f_3614_, 1);
v___x_3622_ = lean_apply_2(v_toPure_3615_, lean_box(0), v_val_3621_);
v___x_3623_ = lean_apply_4(v_toBind_3612_, lean_box(0), lean_box(0), v___x_3622_, v___f_3617_);
return v___x_3623_;
}
else
{
lean_object* v___x_3618_; lean_object* v___x_3619_; lean_object* v___x_3620_; 
lean_dec(v_toPure_3615_);
v___x_3618_ = lean_alloc_closure((void*)(l_Lean_Meta_mkFreshLevelMVarsFor___boxed), 6, 1);
lean_closure_set(v___x_3618_, 0, v_cinfo_3616_);
v___x_3619_ = lean_apply_2(v_inst_3611_, lean_box(0), v___x_3618_);
v___x_3620_ = lean_apply_4(v_toBind_3612_, lean_box(0), lean_box(0), v___x_3619_, v___f_3617_);
return v___x_3620_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_instantiateStructDefaultValueFn_x3f___redArg(lean_object* v_inst_3624_, lean_object* v_inst_3625_, lean_object* v_inst_3626_, lean_object* v_inst_3627_, lean_object* v_defaultFn_3628_, lean_object* v_levels_x3f_3629_, lean_object* v_params_3630_, lean_object* v_fieldVal_x3f_3631_){
_start:
{
lean_object* v_toApplicative_3632_; lean_object* v_toBind_3633_; lean_object* v_toPure_3634_; lean_object* v___x_3635_; lean_object* v___x_3636_; lean_object* v___f_3637_; lean_object* v___f_3638_; lean_object* v___x_3639_; lean_object* v___f_3640_; lean_object* v___x_3641_; 
v_toApplicative_3632_ = lean_ctor_get(v_inst_3624_, 0);
v_toBind_3633_ = lean_ctor_get(v_inst_3624_, 1);
lean_inc_n(v_toBind_3633_, 3);
v_toPure_3634_ = lean_ctor_get(v_toApplicative_3632_, 1);
lean_inc_n(v_toPure_3634_, 3);
v___x_3635_ = lean_box(0);
lean_inc_ref_n(v_inst_3624_, 3);
v___x_3636_ = l_Lean_getConstInfo___redArg(v_inst_3624_, v_inst_3625_, v_inst_3626_, v_defaultFn_3628_);
lean_inc_n(v_inst_3627_, 2);
v___f_3637_ = lean_alloc_closure((void*)(l_Lean_Meta_instantiateStructDefaultValueFn_x3f___redArg___lam__0), 5, 4);
lean_closure_set(v___f_3637_, 0, v_inst_3624_);
lean_closure_set(v___f_3637_, 1, v_inst_3627_);
lean_closure_set(v___f_3637_, 2, v_fieldVal_x3f_3631_);
lean_closure_set(v___f_3637_, 3, v_toPure_3634_);
lean_inc(v_levels_x3f_3629_);
v___f_3638_ = lean_alloc_closure((void*)(l_Lean_Meta_instantiateStructDefaultValueFn_x3f___redArg___lam__5), 8, 7);
lean_closure_set(v___f_3638_, 0, v_toPure_3634_);
lean_closure_set(v___f_3638_, 1, v_levels_x3f_3629_);
lean_closure_set(v___f_3638_, 2, v_inst_3627_);
lean_closure_set(v___f_3638_, 3, v_toBind_3633_);
lean_closure_set(v___f_3638_, 4, v_params_3630_);
lean_closure_set(v___f_3638_, 5, v_inst_3624_);
lean_closure_set(v___f_3638_, 6, v___f_3637_);
v___x_3639_ = l_instInhabitedOfMonad___redArg(v_inst_3624_, v___x_3635_);
v___f_3640_ = lean_alloc_closure((void*)(l_Lean_Meta_instantiateStructDefaultValueFn_x3f___redArg___lam__8), 7, 6);
lean_closure_set(v___f_3640_, 0, v___x_3639_);
lean_closure_set(v___f_3640_, 1, v_inst_3627_);
lean_closure_set(v___f_3640_, 2, v_toBind_3633_);
lean_closure_set(v___f_3640_, 3, v___f_3638_);
lean_closure_set(v___f_3640_, 4, v_levels_x3f_3629_);
lean_closure_set(v___f_3640_, 5, v_toPure_3634_);
v___x_3641_ = lean_apply_4(v_toBind_3633_, lean_box(0), lean_box(0), v___x_3636_, v___f_3640_);
return v___x_3641_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_instantiateStructDefaultValueFn_x3f(lean_object* v_m_3642_, lean_object* v_inst_3643_, lean_object* v_inst_3644_, lean_object* v_inst_3645_, lean_object* v_inst_3646_, lean_object* v_inst_3647_, lean_object* v_defaultFn_3648_, lean_object* v_levels_x3f_3649_, lean_object* v_params_3650_, lean_object* v_fieldVal_x3f_3651_){
_start:
{
lean_object* v___x_3652_; 
v___x_3652_ = l_Lean_Meta_instantiateStructDefaultValueFn_x3f___redArg(v_inst_3643_, v_inst_3644_, v_inst_3645_, v_inst_3646_, v_defaultFn_3648_, v_levels_x3f_3649_, v_params_3650_, v_fieldVal_x3f_3651_);
return v___x_3652_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_instantiateStructDefaultValueFn_x3f___boxed(lean_object* v_m_3653_, lean_object* v_inst_3654_, lean_object* v_inst_3655_, lean_object* v_inst_3656_, lean_object* v_inst_3657_, lean_object* v_inst_3658_, lean_object* v_defaultFn_3659_, lean_object* v_levels_x3f_3660_, lean_object* v_params_3661_, lean_object* v_fieldVal_x3f_3662_){
_start:
{
lean_object* v_res_3663_; 
v_res_3663_ = l_Lean_Meta_instantiateStructDefaultValueFn_x3f(v_m_3653_, v_inst_3654_, v_inst_3655_, v_inst_3656_, v_inst_3657_, v_inst_3658_, v_defaultFn_3659_, v_levels_x3f_3660_, v_params_3661_, v_fieldVal_x3f_3662_);
lean_dec_ref(v_inst_3658_);
return v_res_3663_;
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
