// Lean compiler output
// Module: Lean.Meta.Tactic.Grind.Util
// Imports: public import Lean.Meta.Tactic.Simp.Simproc import Init.Simproc import Lean.Meta.Tactic.Clear import Lean.Meta.Sym.Util public import Init.Grind.Config import Init.Grind.Util import Lean.Structure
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
struct lean_results_1 {
lean_object* v0;
uint8_t v1;
};
struct lean_results_1 l_Lean_MVarId_clear(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_Exception_isInterrupt(lean_object*);
uint8_t l_Lean_Exception_isRuntime(lean_object*);
struct lean_results_1 l_Lean_FVarId_getDecl___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_LocalDecl_isAuxDecl(lean_object*);
lean_object* l_Lean_LocalDecl_userName(lean_object*);
lean_object* l_Lean_Name_mkStr1(lean_object*);
lean_object* l_Lean_stringToMessageData(lean_object*);
lean_object* l_Lean_MessageData_ofName(lean_object*);
struct lean_results_1 l_Lean_Meta_throwTacticEx___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
lean_object* l_Lean_Expr_cleanupAnnotations(lean_object*);
uint8_t l_Lean_Expr_isApp(lean_object*);
lean_object* l_Lean_Expr_appFnCleanup___redArg(lean_object*);
lean_object* l_Lean_Name_mkStr3(lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_Expr_isConstOf(lean_object*, lean_object*);
lean_object* l_Lean_mkConst(lean_object*, lean_object*);
lean_object* l_Lean_Expr_app___override(lean_object*, lean_object*);
uint8_t l_Lean_Expr_isAppOf(lean_object*, lean_object*);
lean_object* l_Lean_Expr_getAppNumArgs(lean_object*);
uint8_t lean_nat_dec_le(lean_object*, lean_object*);
struct lean_results_1 l___private_Lean_Meta_Basic_0__Lean_Meta_withMVarContextImp(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Core_checkSystem(lean_object*, lean_object*, lean_object*);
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
lean_object* lean_nat_add(lean_object*, lean_object*);
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
extern lean_object* l_Lean_maxRecDepthErrorMessage;
lean_object* l_Lean_Name_mkStr2(lean_object*, lean_object*);
uint8_t l_IO_CancelToken_isSet(lean_object*);
extern lean_object* l_Lean_interruptExceptionId;
lean_object* lean_st_ref_take(lean_object*);
lean_object* lean_array_uset(lean_object*, size_t, lean_object*);
lean_object* lean_nat_mul(lean_object*, lean_object*);
lean_object* lean_nat_div(lean_object*, lean_object*);
lean_object* lean_mk_array(lean_object*, lean_object*);
lean_object* lean_array_propagate_mark(lean_object*, lean_object*);
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
lean_object* lean_ensure_exclusive_array(lean_object*);
lean_object* lean_array_fget_borrowed(lean_object*, lean_object*);
lean_object* lean_array_fset_exclusive_no_dec(lean_object*, lean_object*, lean_object*);
lean_object* lean_st_ref_put(lean_object*, lean_object*);
size_t lean_array_size(lean_object*);
uint8_t lean_usize_dec_lt(size_t, size_t);
lean_object* lean_array_uget(lean_object*, size_t);
size_t lean_usize_add(size_t, size_t);
lean_object* l_Lean_Expr_updateAppN(lean_object*, lean_object*, lean_object*);
size_t lean_ptr_addr(lean_object*);
uint8_t lean_usize_dec_eq(size_t, size_t);
lean_object* l_Lean_Expr_forallE___override(lean_object*, lean_object*, lean_object*, uint8_t);
uint8_t l_Lean_instBEqBinderInfo_beq(uint8_t, uint8_t);
lean_object* l_Lean_Expr_lam___override(lean_object*, lean_object*, lean_object*, uint8_t);
lean_object* l_Lean_Expr_letE___override(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t);
lean_object* l_Lean_Expr_getAppFn(lean_object*);
lean_object* l___private_Lean_Expr_0__Lean_Expr_getAppArgsAux(lean_object*, lean_object*);
lean_object* l_Lean_Expr_mdata___override(lean_object*, lean_object*);
lean_object* l_Lean_Expr_proj___override(lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_instantiateMVarsIfMVarApp___redArg(lean_object*, lean_object*);
lean_object* l_Lean_instInhabitedPersistentArrayNode_default___redArg();
size_t lean_usize_shift_right(size_t, size_t);
lean_object* lean_usize_to_nat(size_t);
lean_object* lean_array_get_borrowed(lean_object*, lean_object*, lean_object*);
size_t lean_usize_shift_left(size_t, size_t);
uint8_t l_Lean_Expr_hasMVar(lean_object*);
lean_object* lean_st_ref_get(lean_object*);
lean_object* l_Lean_instantiateExprMVars___at___00Lean_instantiateMVarsCore_spec__0(lean_object*, lean_object*);
uint8_t l___private_Lean_Data_Name_0__Lean_Name_quickCmpImpl(lean_object*, lean_object*);
lean_object* l_Lean_LocalContext_mkAuxDecl(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(lean_object*, uint8_t);
lean_object* lean_string_append(lean_object*, lean_object*);
lean_object* l_mkPanicMessageWithDecl(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
extern lean_object* l_Lean_instInhabitedLocalContext_default;
lean_object* l_instInhabitedOfMonad___redArg(lean_object*, lean_object*);
lean_object* lean_panic_fn_borrowed(lean_object*, lean_object*);
lean_object* l_Lean_LocalContext_mkLocalDecl(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, uint8_t);
lean_object* l_Lean_LocalContext_mkLetDecl(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, uint8_t);
lean_object* lean_nat_sub(lean_object*, lean_object*);
struct lean_results_1 l_Lean_MVarId_checkNotAssigned(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_MVarId_getTag(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_MVarId_getType(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_mkFreshExprSyntheticOpaqueMVar(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
uint64_t l_Lean_instHashableMVarId_hash(lean_object*);
lean_object* lean_array_fset(lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_instBEqMVarId_beq(lean_object*, lean_object*);
lean_object* l_Lean_PersistentHashMap_mkCollisionNode___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_array_push(lean_object*, lean_object*);
uint8_t lean_usize_dec_le(size_t, size_t);
lean_object* l_Lean_PersistentHashMap_getCollisionNodeSize___redArg(lean_object*);
lean_object* l_Lean_PersistentHashMap_mkEmptyEntries___redArg();
size_t lean_usize_mul(size_t, size_t);
lean_object* l_Lean_Expr_mvarId_x21(lean_object*);
uint8_t l_Lean_LocalDecl_isImplementationDetail(lean_object*);
lean_object* l_Lean_LocalDecl_fvarId(lean_object*);
uint8_t l_List_isEmpty___redArg(lean_object*);
struct lean_results_1 l___private_Lean_Meta_Basic_0__Lean_Meta_lambdaTelescopeImp(lean_object*, lean_object*, uint8_t, uint8_t, uint8_t, uint8_t, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Expr_isMData___boxed(lean_object*);
lean_object* lean_find_expr(lean_object*, lean_object*);
lean_object* l_ST_Prim_mkRef___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_Sym_unfoldReducible___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_Expr_isFalse(lean_object*);
lean_object* l_Lean_mkNot(lean_object*);
struct lean_results_1 l_Lean_mkArrow(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_mkAppB(lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_Expr_hasExprMVar(lean_object*);
struct lean_results_1 l_Lean_Meta_mkForallFVars(lean_object*, lean_object*, uint8_t, uint8_t, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_abstractMVars(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_mkAppN(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Core_betaReduce(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr4(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_PersistentHashMap_mkEmptyEntriesArray___redArg();
uint8_t l_Lean_Expr_isAppOfArity(lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_MVarId_getDecl(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_mkFreshExprMVarAt(lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Sym_foldProjs(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Expr_appFn_x21(lean_object*);
struct lean_results_1 l_Lean_Meta_mkEqRefl(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_mkEq(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_mkExpectedPropHint(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Simp_registerBuiltinDSimproc(lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Simp_Simprocs_add(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_instantiateMVars___at___00Lean_MVarId_ensureNoMVar_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00Lean_MVarId_ensureNoMVar_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_instantiateMVars___at___00Lean_MVarId_ensureNoMVar_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00Lean_MVarId_ensureNoMVar_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_MVarId_ensureNoMVar___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "grind"};
static const lean_object* l_Lean_MVarId_ensureNoMVar___closed__0 = (const lean_object*)&l_Lean_MVarId_ensureNoMVar___closed__0_value;
static const lean_ctor_object l_Lean_MVarId_ensureNoMVar___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_MVarId_ensureNoMVar___closed__0_value),LEAN_SCALAR_PTR_LITERAL(223, 115, 241, 203, 181, 236, 81, 221)}};
static const lean_object* l_Lean_MVarId_ensureNoMVar___closed__1 = (const lean_object*)&l_Lean_MVarId_ensureNoMVar___closed__1_value;
static const lean_string_object l_Lean_MVarId_ensureNoMVar___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 28, .m_capacity = 28, .m_length = 27, .m_data = "goal contains metavariables"};
static const lean_object* l_Lean_MVarId_ensureNoMVar___closed__2 = (const lean_object*)&l_Lean_MVarId_ensureNoMVar___closed__2_value;
static const lean_ctor_object l_Lean_MVarId_ensureNoMVar___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_MVarId_ensureNoMVar___closed__2_value)}};
static const lean_object* l_Lean_MVarId_ensureNoMVar___closed__3 = (const lean_object*)&l_Lean_MVarId_ensureNoMVar___closed__3_value;
static const lean_ctor_object l_Lean_MVarId_ensureNoMVar___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)&l_Lean_MVarId_ensureNoMVar___closed__3_value)}};
static const lean_object* l_Lean_MVarId_ensureNoMVar___closed__4 = (const lean_object*)&l_Lean_MVarId_ensureNoMVar___closed__4_value;
static const lean_ctor_object l_Lean_MVarId_ensureNoMVar___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_MVarId_ensureNoMVar___closed__4_value)}};
static const lean_object* l_Lean_MVarId_ensureNoMVar___closed__5 = (const lean_object*)&l_Lean_MVarId_ensureNoMVar___closed__5_value;
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_ensureNoMVar(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_ensureNoMVar___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_panic___at___00Lean_instantiateLCtxMVars___at___00Lean_MVarId_instantiateGoalMVars_spec__0_spec__1___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_panic___at___00Lean_instantiateLCtxMVars___at___00Lean_MVarId_instantiateGoalMVars_spec__0_spec__1___closed__0;
static const lean_closure_object l_panic___at___00Lean_instantiateLCtxMVars___at___00Lean_MVarId_instantiateGoalMVars_spec__0_spec__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Core_instMonadCoreM___lam__0___boxed, .m_arity = 5, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_panic___at___00Lean_instantiateLCtxMVars___at___00Lean_MVarId_instantiateGoalMVars_spec__0_spec__1___closed__1 = (const lean_object*)&l_panic___at___00Lean_instantiateLCtxMVars___at___00Lean_MVarId_instantiateGoalMVars_spec__0_spec__1___closed__1_value;
static const lean_closure_object l_panic___at___00Lean_instantiateLCtxMVars___at___00Lean_MVarId_instantiateGoalMVars_spec__0_spec__1___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Core_instMonadCoreM___lam__1___boxed, .m_arity = 7, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_panic___at___00Lean_instantiateLCtxMVars___at___00Lean_MVarId_instantiateGoalMVars_spec__0_spec__1___closed__2 = (const lean_object*)&l_panic___at___00Lean_instantiateLCtxMVars___at___00Lean_MVarId_instantiateGoalMVars_spec__0_spec__1___closed__2_value;
static const lean_closure_object l_panic___at___00Lean_instantiateLCtxMVars___at___00Lean_MVarId_instantiateGoalMVars_spec__0_spec__1___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Meta_instMonadMetaM___lam__0___boxed, .m_arity = 7, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_panic___at___00Lean_instantiateLCtxMVars___at___00Lean_MVarId_instantiateGoalMVars_spec__0_spec__1___closed__3 = (const lean_object*)&l_panic___at___00Lean_instantiateLCtxMVars___at___00Lean_MVarId_instantiateGoalMVars_spec__0_spec__1___closed__3_value;
static const lean_closure_object l_panic___at___00Lean_instantiateLCtxMVars___at___00Lean_MVarId_instantiateGoalMVars_spec__0_spec__1___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Meta_instMonadMetaM___lam__1___boxed, .m_arity = 9, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_panic___at___00Lean_instantiateLCtxMVars___at___00Lean_MVarId_instantiateGoalMVars_spec__0_spec__1___closed__4 = (const lean_object*)&l_panic___at___00Lean_instantiateLCtxMVars___at___00Lean_MVarId_instantiateGoalMVars_spec__0_spec__1___closed__4_value;
LEAN_EXPORT struct lean_results_1 l_panic___at___00Lean_instantiateLCtxMVars___at___00Lean_MVarId_instantiateGoalMVars_spec__0_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_panic___at___00Lean_instantiateLCtxMVars___at___00Lean_MVarId_instantiateGoalMVars_spec__0_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_instantiateLCtxMVars___at___00Lean_MVarId_instantiateGoalMVars_spec__0_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_instantiateLCtxMVars___at___00Lean_MVarId_instantiateGoalMVars_spec__0_spec__0___redArg___boxed(lean_object*, lean_object*);
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_foldlM___at___00Lean_LocalContext_foldlM___at___00Lean_instantiateLCtxMVars___at___00Lean_MVarId_instantiateGoalMVars_spec__0_spec__2_spec__3_spec__6___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 20, .m_capacity = 20, .m_length = 19, .m_data = "Lean.MetavarContext"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_foldlM___at___00Lean_LocalContext_foldlM___at___00Lean_instantiateLCtxMVars___at___00Lean_MVarId_instantiateGoalMVars_spec__0_spec__2_spec__3_spec__6___closed__0 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_foldlM___at___00Lean_LocalContext_foldlM___at___00Lean_instantiateLCtxMVars___at___00Lean_MVarId_instantiateGoalMVars_spec__0_spec__2_spec__3_spec__6___closed__0_value;
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_foldlM___at___00Lean_LocalContext_foldlM___at___00Lean_instantiateLCtxMVars___at___00Lean_MVarId_instantiateGoalMVars_spec__0_spec__2_spec__3_spec__6___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 26, .m_capacity = 26, .m_length = 25, .m_data = "Lean.instantiateLCtxMVars"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_foldlM___at___00Lean_LocalContext_foldlM___at___00Lean_instantiateLCtxMVars___at___00Lean_MVarId_instantiateGoalMVars_spec__0_spec__2_spec__3_spec__6___closed__1 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_foldlM___at___00Lean_LocalContext_foldlM___at___00Lean_instantiateLCtxMVars___at___00Lean_MVarId_instantiateGoalMVars_spec__0_spec__2_spec__3_spec__6___closed__1_value;
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_foldlM___at___00Lean_LocalContext_foldlM___at___00Lean_instantiateLCtxMVars___at___00Lean_MVarId_instantiateGoalMVars_spec__0_spec__2_spec__3_spec__6___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 55, .m_capacity = 55, .m_length = 54, .m_data = "Invalid auxiliary declaration found in local context: "};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_foldlM___at___00Lean_LocalContext_foldlM___at___00Lean_instantiateLCtxMVars___at___00Lean_MVarId_instantiateGoalMVars_spec__0_spec__2_spec__3_spec__6___closed__2 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_foldlM___at___00Lean_LocalContext_foldlM___at___00Lean_instantiateLCtxMVars___at___00Lean_MVarId_instantiateGoalMVars_spec__0_spec__2_spec__3_spec__6___closed__2_value;
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_foldlM___at___00Lean_LocalContext_foldlM___at___00Lean_instantiateLCtxMVars___at___00Lean_MVarId_instantiateGoalMVars_spec__0_spec__2_spec__3_spec__6___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 40, .m_capacity = 40, .m_length = 39, .m_data = " does not have an associated full name."};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_foldlM___at___00Lean_LocalContext_foldlM___at___00Lean_instantiateLCtxMVars___at___00Lean_MVarId_instantiateGoalMVars_spec__0_spec__2_spec__3_spec__6___closed__3 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_foldlM___at___00Lean_LocalContext_foldlM___at___00Lean_instantiateLCtxMVars___at___00Lean_MVarId_instantiateGoalMVars_spec__0_spec__2_spec__3_spec__6___closed__3_value;
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_foldlM___at___00Lean_LocalContext_foldlM___at___00Lean_instantiateLCtxMVars___at___00Lean_MVarId_instantiateGoalMVars_spec__0_spec__2_spec__3_spec__6(lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_foldlM___at___00Lean_LocalContext_foldlM___at___00Lean_instantiateLCtxMVars___at___00Lean_MVarId_instantiateGoalMVars_spec__0_spec__2_spec__3_spec__6___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_LocalContext_foldlM___at___00Lean_instantiateLCtxMVars___at___00Lean_MVarId_instantiateGoalMVars_spec__0_spec__2_spec__3_spec__7(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_LocalContext_foldlM___at___00Lean_instantiateLCtxMVars___at___00Lean_MVarId_instantiateGoalMVars_spec__0_spec__2_spec__3_spec__5_spec__7(lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_LocalContext_foldlM___at___00Lean_instantiateLCtxMVars___at___00Lean_MVarId_instantiateGoalMVars_spec__0_spec__2_spec__3_spec__5_spec__7___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_LocalContext_foldlM___at___00Lean_instantiateLCtxMVars___at___00Lean_MVarId_instantiateGoalMVars_spec__0_spec__2_spec__3_spec__7___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_LocalContext_foldlM___at___00Lean_instantiateLCtxMVars___at___00Lean_MVarId_instantiateGoalMVars_spec__0_spec__2_spec__3_spec__5___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_LocalContext_foldlM___at___00Lean_instantiateLCtxMVars___at___00Lean_MVarId_instantiateGoalMVars_spec__0_spec__2_spec__3_spec__5___closed__0;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_LocalContext_foldlM___at___00Lean_instantiateLCtxMVars___at___00Lean_MVarId_instantiateGoalMVars_spec__0_spec__2_spec__3_spec__5(lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_LocalContext_foldlM___at___00Lean_instantiateLCtxMVars___at___00Lean_MVarId_instantiateGoalMVars_spec__0_spec__2_spec__3_spec__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_PersistentArray_foldlM___at___00Lean_LocalContext_foldlM___at___00Lean_instantiateLCtxMVars___at___00Lean_MVarId_instantiateGoalMVars_spec__0_spec__2_spec__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_foldlM___at___00Lean_LocalContext_foldlM___at___00Lean_instantiateLCtxMVars___at___00Lean_MVarId_instantiateGoalMVars_spec__0_spec__2_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_LocalContext_foldlM___at___00Lean_instantiateLCtxMVars___at___00Lean_MVarId_instantiateGoalMVars_spec__0_spec__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_LocalContext_foldlM___at___00Lean_instantiateLCtxMVars___at___00Lean_MVarId_instantiateGoalMVars_spec__0_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_instantiateLCtxMVars___at___00Lean_MVarId_instantiateGoalMVars_spec__0___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_instantiateLCtxMVars___at___00Lean_MVarId_instantiateGoalMVars_spec__0___closed__0;
static lean_once_cell_t l_Lean_instantiateLCtxMVars___at___00Lean_MVarId_instantiateGoalMVars_spec__0___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_instantiateLCtxMVars___at___00Lean_MVarId_instantiateGoalMVars_spec__0___closed__1;
static lean_once_cell_t l_Lean_instantiateLCtxMVars___at___00Lean_MVarId_instantiateGoalMVars_spec__0___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_instantiateLCtxMVars___at___00Lean_MVarId_instantiateGoalMVars_spec__0___closed__2;
static lean_once_cell_t l_Lean_instantiateLCtxMVars___at___00Lean_MVarId_instantiateGoalMVars_spec__0___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_instantiateLCtxMVars___at___00Lean_MVarId_instantiateGoalMVars_spec__0___closed__3;
static lean_once_cell_t l_Lean_instantiateLCtxMVars___at___00Lean_MVarId_instantiateGoalMVars_spec__0___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_instantiateLCtxMVars___at___00Lean_MVarId_instantiateGoalMVars_spec__0___closed__4;
LEAN_EXPORT struct lean_results_1 l_Lean_instantiateLCtxMVars___at___00Lean_MVarId_instantiateGoalMVars_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_instantiateLCtxMVars___at___00Lean_MVarId_instantiateGoalMVars_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_instantiateGoalMVars_spec__1_spec__4_spec__6_spec__10_spec__12___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_instantiateGoalMVars_spec__1_spec__4_spec__6_spec__10___redArg(lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_instantiateGoalMVars_spec__1_spec__4_spec__6___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_instantiateGoalMVars_spec__1_spec__4_spec__6___redArg___closed__0;
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_instantiateGoalMVars_spec__1_spec__4_spec__6___redArg(lean_object*, size_t, size_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_instantiateGoalMVars_spec__1_spec__4_spec__6_spec__11___redArg(size_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_instantiateGoalMVars_spec__1_spec__4_spec__6_spec__11___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_instantiateGoalMVars_spec__1_spec__4_spec__6___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_instantiateGoalMVars_spec__1_spec__4___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_assign___at___00Lean_MVarId_instantiateGoalMVars_spec__1___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_assign___at___00Lean_MVarId_instantiateGoalMVars_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_instantiateGoalMVars(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_instantiateGoalMVars___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_assign___at___00Lean_MVarId_instantiateGoalMVars_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_assign___at___00Lean_MVarId_instantiateGoalMVars_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_instantiateLCtxMVars___at___00Lean_MVarId_instantiateGoalMVars_spec__0_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_instantiateLCtxMVars___at___00Lean_MVarId_instantiateGoalMVars_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_instantiateGoalMVars_spec__1_spec__4(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_instantiateGoalMVars_spec__1_spec__4_spec__6(lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_instantiateGoalMVars_spec__1_spec__4_spec__6___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_instantiateGoalMVars_spec__1_spec__4_spec__6_spec__10(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_instantiateGoalMVars_spec__1_spec__4_spec__6_spec__11(lean_object*, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_instantiateGoalMVars_spec__1_spec__4_spec__6_spec__11___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_instantiateGoalMVars_spec__1_spec__4_spec__6_spec__10_spec__12(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_lambdaTelescope___at___00Lean_MVarId_abstractMVars_spec__0___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_lambdaTelescope___at___00Lean_MVarId_abstractMVars_spec__0___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_lambdaTelescope___at___00Lean_MVarId_abstractMVars_spec__0___redArg(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_lambdaTelescope___at___00Lean_MVarId_abstractMVars_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_lambdaTelescope___at___00Lean_MVarId_abstractMVars_spec__0(lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_lambdaTelescope___at___00Lean_MVarId_abstractMVars_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_withContext___at___00Lean_MVarId_abstractMVars_spec__1___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00Lean_MVarId_abstractMVars_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_withContext___at___00Lean_MVarId_abstractMVars_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00Lean_MVarId_abstractMVars_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_abstractMVars___lam__0(uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_abstractMVars___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_abstractMVars___lam__1(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_abstractMVars___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_abstractMVars(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_abstractMVars___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_transformTarget___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_transformTarget___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_transformTarget(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_transformTarget___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Lean_MVarId_unfoldReducible___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Meta_Sym_unfoldReducible___boxed, .m_arity = 6, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_MVarId_unfoldReducible___closed__0 = (const lean_object*)&l_Lean_MVarId_unfoldReducible___closed__0_value;
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_unfoldReducible(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_unfoldReducible___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_betaReduce___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_betaReduce___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Lean_MVarId_betaReduce___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_MVarId_betaReduce___lam__0___boxed, .m_arity = 6, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_MVarId_betaReduce___closed__0 = (const lean_object*)&l_Lean_MVarId_betaReduce___closed__0_value;
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_betaReduce(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_betaReduce___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_MVarId_byContra_x3f___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "False"};
static const lean_object* l_Lean_MVarId_byContra_x3f___lam__0___closed__0 = (const lean_object*)&l_Lean_MVarId_byContra_x3f___lam__0___closed__0_value;
static const lean_ctor_object l_Lean_MVarId_byContra_x3f___lam__0___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_MVarId_byContra_x3f___lam__0___closed__0_value),LEAN_SCALAR_PTR_LITERAL(227, 122, 176, 177, 50, 175, 152, 12)}};
static const lean_object* l_Lean_MVarId_byContra_x3f___lam__0___closed__1 = (const lean_object*)&l_Lean_MVarId_byContra_x3f___lam__0___closed__1_value;
static lean_once_cell_t l_Lean_MVarId_byContra_x3f___lam__0___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_MVarId_byContra_x3f___lam__0___closed__2;
static const lean_string_object l_Lean_MVarId_byContra_x3f___lam__0___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "Classical"};
static const lean_object* l_Lean_MVarId_byContra_x3f___lam__0___closed__3 = (const lean_object*)&l_Lean_MVarId_byContra_x3f___lam__0___closed__3_value;
static const lean_string_object l_Lean_MVarId_byContra_x3f___lam__0___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 16, .m_capacity = 16, .m_length = 15, .m_data = "byContradiction"};
static const lean_object* l_Lean_MVarId_byContra_x3f___lam__0___closed__4 = (const lean_object*)&l_Lean_MVarId_byContra_x3f___lam__0___closed__4_value;
static const lean_ctor_object l_Lean_MVarId_byContra_x3f___lam__0___closed__5_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_MVarId_byContra_x3f___lam__0___closed__3_value),LEAN_SCALAR_PTR_LITERAL(40, 236, 220, 79, 38, 141, 161, 150)}};
static const lean_ctor_object l_Lean_MVarId_byContra_x3f___lam__0___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_MVarId_byContra_x3f___lam__0___closed__5_value_aux_0),((lean_object*)&l_Lean_MVarId_byContra_x3f___lam__0___closed__4_value),LEAN_SCALAR_PTR_LITERAL(143, 54, 188, 55, 95, 58, 91, 50)}};
static const lean_object* l_Lean_MVarId_byContra_x3f___lam__0___closed__5 = (const lean_object*)&l_Lean_MVarId_byContra_x3f___lam__0___closed__5_value;
static lean_once_cell_t l_Lean_MVarId_byContra_x3f___lam__0___closed__6_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_MVarId_byContra_x3f___lam__0___closed__6;
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_byContra_x3f___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_byContra_x3f___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_MVarId_byContra_x3f___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "by_contra"};
static const lean_object* l_Lean_MVarId_byContra_x3f___closed__0 = (const lean_object*)&l_Lean_MVarId_byContra_x3f___closed__0_value;
static const lean_ctor_object l_Lean_MVarId_byContra_x3f___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_MVarId_ensureNoMVar___closed__0_value),LEAN_SCALAR_PTR_LITERAL(223, 115, 241, 203, 181, 236, 81, 221)}};
static const lean_ctor_object l_Lean_MVarId_byContra_x3f___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_MVarId_byContra_x3f___closed__1_value_aux_0),((lean_object*)&l_Lean_MVarId_byContra_x3f___closed__0_value),LEAN_SCALAR_PTR_LITERAL(149, 137, 84, 152, 220, 16, 123, 158)}};
static const lean_object* l_Lean_MVarId_byContra_x3f___closed__1 = (const lean_object*)&l_Lean_MVarId_byContra_x3f___closed__1_value;
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_byContra_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_byContra_x3f___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_List_forIn_x27_loop___at___00Lean_MVarId_clearImplDetails_spec__1___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 36, .m_capacity = 36, .m_length = 35, .m_data = "the goal mentions the declaration `"};
static const lean_object* l_List_forIn_x27_loop___at___00Lean_MVarId_clearImplDetails_spec__1___redArg___closed__0 = (const lean_object*)&l_List_forIn_x27_loop___at___00Lean_MVarId_clearImplDetails_spec__1___redArg___closed__0_value;
static lean_once_cell_t l_List_forIn_x27_loop___at___00Lean_MVarId_clearImplDetails_spec__1___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_List_forIn_x27_loop___at___00Lean_MVarId_clearImplDetails_spec__1___redArg___closed__1;
static const lean_string_object l_List_forIn_x27_loop___at___00Lean_MVarId_clearImplDetails_spec__1___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 94, .m_capacity = 94, .m_length = 93, .m_data = "`, which is being defined. To avoid circular reasoning, try rewriting the goal to eliminate `"};
static const lean_object* l_List_forIn_x27_loop___at___00Lean_MVarId_clearImplDetails_spec__1___redArg___closed__2 = (const lean_object*)&l_List_forIn_x27_loop___at___00Lean_MVarId_clearImplDetails_spec__1___redArg___closed__2_value;
static lean_once_cell_t l_List_forIn_x27_loop___at___00Lean_MVarId_clearImplDetails_spec__1___redArg___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_List_forIn_x27_loop___at___00Lean_MVarId_clearImplDetails_spec__1___redArg___closed__3;
static const lean_string_object l_List_forIn_x27_loop___at___00Lean_MVarId_clearImplDetails_spec__1___redArg___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 24, .m_capacity = 24, .m_length = 23, .m_data = "` before using `grind`."};
static const lean_object* l_List_forIn_x27_loop___at___00Lean_MVarId_clearImplDetails_spec__1___redArg___closed__4 = (const lean_object*)&l_List_forIn_x27_loop___at___00Lean_MVarId_clearImplDetails_spec__1___redArg___closed__4_value;
static lean_once_cell_t l_List_forIn_x27_loop___at___00Lean_MVarId_clearImplDetails_spec__1___redArg___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_List_forIn_x27_loop___at___00Lean_MVarId_clearImplDetails_spec__1___redArg___closed__5;
LEAN_EXPORT struct lean_results_1 l_List_forIn_x27_loop___at___00Lean_MVarId_clearImplDetails_spec__1___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00Lean_MVarId_clearImplDetails_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_MVarId_clearImplDetails_spec__0_spec__0_spec__2_spec__4___redArg(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_MVarId_clearImplDetails_spec__0_spec__0_spec__2_spec__4___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_MVarId_clearImplDetails_spec__0_spec__0_spec__2(lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_MVarId_clearImplDetails_spec__0_spec__0_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_MVarId_clearImplDetails_spec__0_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_MVarId_clearImplDetails_spec__0_spec__0_spec__1(lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_MVarId_clearImplDetails_spec__0_spec__0_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_MVarId_clearImplDetails_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_MVarId_clearImplDetails_spec__0_spec__1_spec__4___redArg(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_MVarId_clearImplDetails_spec__0_spec__1_spec__4___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_MVarId_clearImplDetails_spec__0_spec__1(lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_MVarId_clearImplDetails_spec__0_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_PersistentArray_forIn___at___00Lean_MVarId_clearImplDetails_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forIn___at___00Lean_MVarId_clearImplDetails_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_clearImplDetails___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_clearImplDetails___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_MVarId_clearImplDetails___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 16, .m_capacity = 16, .m_length = 15, .m_data = "clear_aux_decls"};
static const lean_object* l_Lean_MVarId_clearImplDetails___closed__0 = (const lean_object*)&l_Lean_MVarId_clearImplDetails___closed__0_value;
static const lean_ctor_object l_Lean_MVarId_clearImplDetails___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_MVarId_ensureNoMVar___closed__0_value),LEAN_SCALAR_PTR_LITERAL(223, 115, 241, 203, 181, 236, 81, 221)}};
static const lean_ctor_object l_Lean_MVarId_clearImplDetails___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_MVarId_clearImplDetails___closed__1_value_aux_0),((lean_object*)&l_Lean_MVarId_clearImplDetails___closed__0_value),LEAN_SCALAR_PTR_LITERAL(15, 140, 16, 0, 25, 231, 204, 177)}};
static const lean_object* l_Lean_MVarId_clearImplDetails___closed__1 = (const lean_object*)&l_Lean_MVarId_clearImplDetails___closed__1_value;
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_clearImplDetails(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_clearImplDetails___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_List_forIn_x27_loop___at___00Lean_MVarId_clearImplDetails_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00Lean_MVarId_clearImplDetails_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_MVarId_clearImplDetails_spec__0_spec__1_spec__4(lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_MVarId_clearImplDetails_spec__0_spec__1_spec__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_MVarId_clearImplDetails_spec__0_spec__0_spec__2_spec__4(lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_MVarId_clearImplDetails_spec__0_spec__0_spec__2_spec__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_eraseIrrelevantMData___lam__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_eraseIrrelevantMData___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_eraseIrrelevantMData___lam__1(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_eraseIrrelevantMData___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Core_transform___at___00Lean_Meta_Grind_eraseIrrelevantMData_spec__0___lam__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Core_transform___at___00Lean_Meta_Grind_eraseIrrelevantMData_spec__0___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_Grind_eraseIrrelevantMData_spec__0_spec__0___lam__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_Grind_eraseIrrelevantMData_spec__0_spec__0___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_Grind_eraseIrrelevantMData_spec__0_spec__0_spec__1_spec__2___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_Grind_eraseIrrelevantMData_spec__0_spec__0_spec__1_spec__2___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_Grind_eraseIrrelevantMData_spec__0_spec__0_spec__1___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_Grind_eraseIrrelevantMData_spec__0_spec__0_spec__1___redArg___boxed(lean_object*, lean_object*);
static const lean_string_object l_Lean_throwMaxRecDepthAt___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_Grind_eraseIrrelevantMData_spec__0_spec__0_spec__4_spec__6___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "runtime"};
static const lean_object* l_Lean_throwMaxRecDepthAt___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_Grind_eraseIrrelevantMData_spec__0_spec__0_spec__4_spec__6___redArg___closed__0 = (const lean_object*)&l_Lean_throwMaxRecDepthAt___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_Grind_eraseIrrelevantMData_spec__0_spec__0_spec__4_spec__6___redArg___closed__0_value;
static const lean_string_object l_Lean_throwMaxRecDepthAt___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_Grind_eraseIrrelevantMData_spec__0_spec__0_spec__4_spec__6___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "maxRecDepth"};
static const lean_object* l_Lean_throwMaxRecDepthAt___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_Grind_eraseIrrelevantMData_spec__0_spec__0_spec__4_spec__6___redArg___closed__1 = (const lean_object*)&l_Lean_throwMaxRecDepthAt___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_Grind_eraseIrrelevantMData_spec__0_spec__0_spec__4_spec__6___redArg___closed__1_value;
static const lean_ctor_object l_Lean_throwMaxRecDepthAt___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_Grind_eraseIrrelevantMData_spec__0_spec__0_spec__4_spec__6___redArg___closed__2_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_throwMaxRecDepthAt___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_Grind_eraseIrrelevantMData_spec__0_spec__0_spec__4_spec__6___redArg___closed__0_value),LEAN_SCALAR_PTR_LITERAL(2, 128, 123, 132, 117, 90, 116, 101)}};
static const lean_ctor_object l_Lean_throwMaxRecDepthAt___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_Grind_eraseIrrelevantMData_spec__0_spec__0_spec__4_spec__6___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_throwMaxRecDepthAt___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_Grind_eraseIrrelevantMData_spec__0_spec__0_spec__4_spec__6___redArg___closed__2_value_aux_0),((lean_object*)&l_Lean_throwMaxRecDepthAt___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_Grind_eraseIrrelevantMData_spec__0_spec__0_spec__4_spec__6___redArg___closed__1_value),LEAN_SCALAR_PTR_LITERAL(88, 230, 219, 180, 63, 89, 202, 3)}};
static const lean_object* l_Lean_throwMaxRecDepthAt___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_Grind_eraseIrrelevantMData_spec__0_spec__0_spec__4_spec__6___redArg___closed__2 = (const lean_object*)&l_Lean_throwMaxRecDepthAt___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_Grind_eraseIrrelevantMData_spec__0_spec__0_spec__4_spec__6___redArg___closed__2_value;
static lean_once_cell_t l_Lean_throwMaxRecDepthAt___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_Grind_eraseIrrelevantMData_spec__0_spec__0_spec__4_spec__6___redArg___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_throwMaxRecDepthAt___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_Grind_eraseIrrelevantMData_spec__0_spec__0_spec__4_spec__6___redArg___closed__3;
static lean_once_cell_t l_Lean_throwMaxRecDepthAt___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_Grind_eraseIrrelevantMData_spec__0_spec__0_spec__4_spec__6___redArg___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_throwMaxRecDepthAt___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_Grind_eraseIrrelevantMData_spec__0_spec__0_spec__4_spec__6___redArg___closed__4;
static lean_once_cell_t l_Lean_throwMaxRecDepthAt___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_Grind_eraseIrrelevantMData_spec__0_spec__0_spec__4_spec__6___redArg___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_throwMaxRecDepthAt___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_Grind_eraseIrrelevantMData_spec__0_spec__0_spec__4_spec__6___redArg___closed__5;
LEAN_EXPORT struct lean_results_1 l_Lean_throwMaxRecDepthAt___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_Grind_eraseIrrelevantMData_spec__0_spec__0_spec__4_spec__6___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwMaxRecDepthAt___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_Grind_eraseIrrelevantMData_spec__0_spec__0_spec__4_spec__6___redArg___boxed(lean_object*, lean_object*);
static lean_once_cell_t l_Lean_throwInterruptException___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_Grind_eraseIrrelevantMData_spec__0_spec__0_spec__4_spec__7___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_throwInterruptException___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_Grind_eraseIrrelevantMData_spec__0_spec__0_spec__4_spec__7___redArg___closed__0;
LEAN_EXPORT struct lean_results_1 l_Lean_throwInterruptException___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_Grind_eraseIrrelevantMData_spec__0_spec__0_spec__4_spec__7___redArg();
LEAN_EXPORT lean_object* l_Lean_throwInterruptException___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_Grind_eraseIrrelevantMData_spec__0_spec__0_spec__4_spec__7___redArg___boxed(lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_Grind_eraseIrrelevantMData_spec__0_spec__0_spec__4___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_Grind_eraseIrrelevantMData_spec__0_spec__0_spec__4___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_Grind_eraseIrrelevantMData_spec__0_spec__0_spec__5_spec__10_spec__11_spec__12___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_Grind_eraseIrrelevantMData_spec__0_spec__0_spec__5_spec__10_spec__11___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_Grind_eraseIrrelevantMData_spec__0_spec__0_spec__5_spec__10___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_Grind_eraseIrrelevantMData_spec__0_spec__0_spec__5_spec__11___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_Grind_eraseIrrelevantMData_spec__0_spec__0_spec__5_spec__9___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_Grind_eraseIrrelevantMData_spec__0_spec__0_spec__5_spec__9___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_Grind_eraseIrrelevantMData_spec__0_spec__0_spec__5___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_Grind_eraseIrrelevantMData_spec__0_spec__0___lam__2(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_Grind_eraseIrrelevantMData_spec__0_spec__0___lam__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_Grind_eraseIrrelevantMData_spec__0_spec__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "transform"};
static const lean_object* l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_Grind_eraseIrrelevantMData_spec__0_spec__0___closed__0 = (const lean_object*)&l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_Grind_eraseIrrelevantMData_spec__0_spec__0___closed__0_value;
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_Grind_eraseIrrelevantMData_spec__0_spec__0_spec__3(lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_array_object l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_Grind_eraseIrrelevantMData_spec__0_spec__0___lam__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_Grind_eraseIrrelevantMData_spec__0_spec__0___lam__1___closed__0 = (const lean_object*)&l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_Grind_eraseIrrelevantMData_spec__0_spec__0___lam__1___closed__0_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_Grind_eraseIrrelevantMData_spec__0_spec__0___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_Grind_eraseIrrelevantMData_spec__0_spec__0___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_Grind_eraseIrrelevantMData_spec__0_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit_visitPost___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_Grind_eraseIrrelevantMData_spec__0_spec__0_spec__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit_visitPost___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_Grind_eraseIrrelevantMData_spec__0_spec__0_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_Grind_eraseIrrelevantMData_spec__0_spec__0_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_Grind_eraseIrrelevantMData_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_Core_transform___at___00Lean_Meta_Grind_eraseIrrelevantMData_spec__0___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Core_transform___at___00Lean_Meta_Grind_eraseIrrelevantMData_spec__0___closed__0;
static lean_once_cell_t l_Lean_Core_transform___at___00Lean_Meta_Grind_eraseIrrelevantMData_spec__0___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Core_transform___at___00Lean_Meta_Grind_eraseIrrelevantMData_spec__0___closed__1;
static lean_once_cell_t l_Lean_Core_transform___at___00Lean_Meta_Grind_eraseIrrelevantMData_spec__0___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Core_transform___at___00Lean_Meta_Grind_eraseIrrelevantMData_spec__0___closed__2;
LEAN_EXPORT struct lean_results_1 l_Lean_Core_transform___at___00Lean_Meta_Grind_eraseIrrelevantMData_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Core_transform___at___00Lean_Meta_Grind_eraseIrrelevantMData_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Lean_Meta_Grind_eraseIrrelevantMData___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Expr_isMData___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Meta_Grind_eraseIrrelevantMData___closed__0 = (const lean_object*)&l_Lean_Meta_Grind_eraseIrrelevantMData___closed__0_value;
static const lean_closure_object l_Lean_Meta_Grind_eraseIrrelevantMData___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Meta_Grind_eraseIrrelevantMData___lam__0___boxed, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Meta_Grind_eraseIrrelevantMData___closed__1 = (const lean_object*)&l_Lean_Meta_Grind_eraseIrrelevantMData___closed__1_value;
static const lean_closure_object l_Lean_Meta_Grind_eraseIrrelevantMData___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Meta_Grind_eraseIrrelevantMData___lam__1___boxed, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Meta_Grind_eraseIrrelevantMData___closed__2 = (const lean_object*)&l_Lean_Meta_Grind_eraseIrrelevantMData___closed__2_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_eraseIrrelevantMData(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_eraseIrrelevantMData___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_Grind_eraseIrrelevantMData_spec__0_spec__0_spec__1(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_Grind_eraseIrrelevantMData_spec__0_spec__0_spec__1___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwMaxRecDepthAt___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_Grind_eraseIrrelevantMData_spec__0_spec__0_spec__4_spec__6(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwMaxRecDepthAt___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_Grind_eraseIrrelevantMData_spec__0_spec__0_spec__4_spec__6___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwInterruptException___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_Grind_eraseIrrelevantMData_spec__0_spec__0_spec__4_spec__7(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwInterruptException___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_Grind_eraseIrrelevantMData_spec__0_spec__0_spec__4_spec__7___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_Grind_eraseIrrelevantMData_spec__0_spec__0_spec__4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_Grind_eraseIrrelevantMData_spec__0_spec__0_spec__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_Grind_eraseIrrelevantMData_spec__0_spec__0_spec__5(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_Grind_eraseIrrelevantMData_spec__0_spec__0_spec__1_spec__2(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_Grind_eraseIrrelevantMData_spec__0_spec__0_spec__1_spec__2___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_Grind_eraseIrrelevantMData_spec__0_spec__0_spec__5_spec__9(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_Grind_eraseIrrelevantMData_spec__0_spec__0_spec__5_spec__9___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_Grind_eraseIrrelevantMData_spec__0_spec__0_spec__5_spec__10(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_Grind_eraseIrrelevantMData_spec__0_spec__0_spec__5_spec__11(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_Grind_eraseIrrelevantMData_spec__0_spec__0_spec__5_spec__10_spec__11(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_Grind_eraseIrrelevantMData_spec__0_spec__0_spec__5_spec__10_spec__11_spec__12(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_eraseIrrelevantMData___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_eraseIrrelevantMData___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Lean_MVarId_eraseIrrelevantMData___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_MVarId_eraseIrrelevantMData___lam__0___boxed, .m_arity = 6, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_MVarId_eraseIrrelevantMData___closed__0 = (const lean_object*)&l_Lean_MVarId_eraseIrrelevantMData___closed__0_value;
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_eraseIrrelevantMData(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_eraseIrrelevantMData___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_foldProjs(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_foldProjs___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_grind_normalize(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_normalize___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Meta_Grind_markAsMatchCond___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Lean"};
static const lean_object* l_Lean_Meta_Grind_markAsMatchCond___closed__0 = (const lean_object*)&l_Lean_Meta_Grind_markAsMatchCond___closed__0_value;
static const lean_string_object l_Lean_Meta_Grind_markAsMatchCond___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "Grind"};
static const lean_object* l_Lean_Meta_Grind_markAsMatchCond___closed__1 = (const lean_object*)&l_Lean_Meta_Grind_markAsMatchCond___closed__1_value;
static const lean_string_object l_Lean_Meta_Grind_markAsMatchCond___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "MatchCond"};
static const lean_object* l_Lean_Meta_Grind_markAsMatchCond___closed__2 = (const lean_object*)&l_Lean_Meta_Grind_markAsMatchCond___closed__2_value;
static const lean_ctor_object l_Lean_Meta_Grind_markAsMatchCond___closed__3_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_Grind_markAsMatchCond___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Meta_Grind_markAsMatchCond___closed__3_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Grind_markAsMatchCond___closed__3_value_aux_0),((lean_object*)&l_Lean_Meta_Grind_markAsMatchCond___closed__1_value),LEAN_SCALAR_PTR_LITERAL(116, 4, 170, 185, 29, 24, 60, 188)}};
static const lean_ctor_object l_Lean_Meta_Grind_markAsMatchCond___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Grind_markAsMatchCond___closed__3_value_aux_1),((lean_object*)&l_Lean_Meta_Grind_markAsMatchCond___closed__2_value),LEAN_SCALAR_PTR_LITERAL(109, 233, 187, 249, 156, 65, 204, 232)}};
static const lean_object* l_Lean_Meta_Grind_markAsMatchCond___closed__3 = (const lean_object*)&l_Lean_Meta_Grind_markAsMatchCond___closed__3_value;
static lean_once_cell_t l_Lean_Meta_Grind_markAsMatchCond___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Grind_markAsMatchCond___closed__4;
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_markAsMatchCond(lean_object*);
LEAN_EXPORT uint8_t l_Lean_Meta_Grind_isMatchCond(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_isMatchCond___boxed(lean_object*);
static const lean_string_object l_Lean_Meta_Grind_markAsPreMatchCond___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 13, .m_capacity = 13, .m_length = 12, .m_data = "PreMatchCond"};
static const lean_object* l_Lean_Meta_Grind_markAsPreMatchCond___closed__0 = (const lean_object*)&l_Lean_Meta_Grind_markAsPreMatchCond___closed__0_value;
static const lean_ctor_object l_Lean_Meta_Grind_markAsPreMatchCond___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_Grind_markAsMatchCond___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Meta_Grind_markAsPreMatchCond___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Grind_markAsPreMatchCond___closed__1_value_aux_0),((lean_object*)&l_Lean_Meta_Grind_markAsMatchCond___closed__1_value),LEAN_SCALAR_PTR_LITERAL(116, 4, 170, 185, 29, 24, 60, 188)}};
static const lean_ctor_object l_Lean_Meta_Grind_markAsPreMatchCond___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Grind_markAsPreMatchCond___closed__1_value_aux_1),((lean_object*)&l_Lean_Meta_Grind_markAsPreMatchCond___closed__0_value),LEAN_SCALAR_PTR_LITERAL(215, 220, 208, 216, 173, 156, 210, 29)}};
static const lean_object* l_Lean_Meta_Grind_markAsPreMatchCond___closed__1 = (const lean_object*)&l_Lean_Meta_Grind_markAsPreMatchCond___closed__1_value;
static lean_once_cell_t l_Lean_Meta_Grind_markAsPreMatchCond___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Grind_markAsPreMatchCond___closed__2;
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_markAsPreMatchCond(lean_object*);
LEAN_EXPORT uint8_t l_Lean_Meta_Grind_isPreMatchCond(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_isPreMatchCond___boxed(lean_object*);
static const lean_ctor_object l_Lean_Meta_Grind_reducePreMatchCond___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 2}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l_Lean_Meta_Grind_reducePreMatchCond___redArg___closed__0 = (const lean_object*)&l_Lean_Meta_Grind_reducePreMatchCond___redArg___closed__0_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_reducePreMatchCond___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_reducePreMatchCond___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_reducePreMatchCond(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_reducePreMatchCond___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_Util_0____regBuiltin_Lean_Meta_Grind_reducePreMatchCond_declare__53___closed__0_00___x40_Lean_Meta_Tactic_Grind_Util_2249970803____hygCtx___hyg_11__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Meta"};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Util_0____regBuiltin_Lean_Meta_Grind_reducePreMatchCond_declare__53___closed__0_00___x40_Lean_Meta_Tactic_Grind_Util_2249970803____hygCtx___hyg_11_ = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Util_0____regBuiltin_Lean_Meta_Grind_reducePreMatchCond_declare__53___closed__0_00___x40_Lean_Meta_Tactic_Grind_Util_2249970803____hygCtx___hyg_11__value;
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_Util_0____regBuiltin_Lean_Meta_Grind_reducePreMatchCond_declare__53___closed__1_00___x40_Lean_Meta_Tactic_Grind_Util_2249970803____hygCtx___hyg_11__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 19, .m_capacity = 19, .m_length = 18, .m_data = "reducePreMatchCond"};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Util_0____regBuiltin_Lean_Meta_Grind_reducePreMatchCond_declare__53___closed__1_00___x40_Lean_Meta_Tactic_Grind_Util_2249970803____hygCtx___hyg_11_ = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Util_0____regBuiltin_Lean_Meta_Grind_reducePreMatchCond_declare__53___closed__1_00___x40_Lean_Meta_Tactic_Grind_Util_2249970803____hygCtx___hyg_11__value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Util_0____regBuiltin_Lean_Meta_Grind_reducePreMatchCond_declare__53___closed__2_00___x40_Lean_Meta_Tactic_Grind_Util_2249970803____hygCtx___hyg_11__value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_Grind_markAsMatchCond___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Util_0____regBuiltin_Lean_Meta_Grind_reducePreMatchCond_declare__53___closed__2_00___x40_Lean_Meta_Tactic_Grind_Util_2249970803____hygCtx___hyg_11__value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Util_0____regBuiltin_Lean_Meta_Grind_reducePreMatchCond_declare__53___closed__2_00___x40_Lean_Meta_Tactic_Grind_Util_2249970803____hygCtx___hyg_11__value_aux_0),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Util_0____regBuiltin_Lean_Meta_Grind_reducePreMatchCond_declare__53___closed__0_00___x40_Lean_Meta_Tactic_Grind_Util_2249970803____hygCtx___hyg_11__value),LEAN_SCALAR_PTR_LITERAL(194, 50, 106, 158, 41, 60, 103, 214)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Util_0____regBuiltin_Lean_Meta_Grind_reducePreMatchCond_declare__53___closed__2_00___x40_Lean_Meta_Tactic_Grind_Util_2249970803____hygCtx___hyg_11__value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Util_0____regBuiltin_Lean_Meta_Grind_reducePreMatchCond_declare__53___closed__2_00___x40_Lean_Meta_Tactic_Grind_Util_2249970803____hygCtx___hyg_11__value_aux_1),((lean_object*)&l_Lean_Meta_Grind_markAsMatchCond___closed__1_value),LEAN_SCALAR_PTR_LITERAL(160, 56, 216, 97, 9, 85, 52, 211)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Util_0____regBuiltin_Lean_Meta_Grind_reducePreMatchCond_declare__53___closed__2_00___x40_Lean_Meta_Tactic_Grind_Util_2249970803____hygCtx___hyg_11__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Util_0____regBuiltin_Lean_Meta_Grind_reducePreMatchCond_declare__53___closed__2_00___x40_Lean_Meta_Tactic_Grind_Util_2249970803____hygCtx___hyg_11__value_aux_2),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Util_0____regBuiltin_Lean_Meta_Grind_reducePreMatchCond_declare__53___closed__1_00___x40_Lean_Meta_Tactic_Grind_Util_2249970803____hygCtx___hyg_11__value),LEAN_SCALAR_PTR_LITERAL(150, 224, 247, 141, 87, 215, 99, 116)}};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Util_0____regBuiltin_Lean_Meta_Grind_reducePreMatchCond_declare__53___closed__2_00___x40_Lean_Meta_Tactic_Grind_Util_2249970803____hygCtx___hyg_11_ = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Util_0____regBuiltin_Lean_Meta_Grind_reducePreMatchCond_declare__53___closed__2_00___x40_Lean_Meta_Tactic_Grind_Util_2249970803____hygCtx___hyg_11__value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Util_0____regBuiltin_Lean_Meta_Grind_reducePreMatchCond_declare__53___closed__3_00___x40_Lean_Meta_Tactic_Grind_Util_2249970803____hygCtx___hyg_11__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 4}, .m_objs = {((lean_object*)&l_Lean_Meta_Grind_markAsPreMatchCond___closed__1_value),((lean_object*)(((size_t)(1) << 1) | 1))}};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Util_0____regBuiltin_Lean_Meta_Grind_reducePreMatchCond_declare__53___closed__3_00___x40_Lean_Meta_Tactic_Grind_Util_2249970803____hygCtx___hyg_11_ = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Util_0____regBuiltin_Lean_Meta_Grind_reducePreMatchCond_declare__53___closed__3_00___x40_Lean_Meta_Tactic_Grind_Util_2249970803____hygCtx___hyg_11__value;
static const lean_array_object l___private_Lean_Meta_Tactic_Grind_Util_0____regBuiltin_Lean_Meta_Grind_reducePreMatchCond_declare__53___closed__4_00___x40_Lean_Meta_Tactic_Grind_Util_2249970803____hygCtx___hyg_11__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*2, .m_other = 0, .m_tag = 246}, .m_size = 2, .m_capacity = 2, .m_data = {((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Util_0____regBuiltin_Lean_Meta_Grind_reducePreMatchCond_declare__53___closed__3_00___x40_Lean_Meta_Tactic_Grind_Util_2249970803____hygCtx___hyg_11__value),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Util_0____regBuiltin_Lean_Meta_Grind_reducePreMatchCond_declare__53___closed__4_00___x40_Lean_Meta_Tactic_Grind_Util_2249970803____hygCtx___hyg_11_ = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Util_0____regBuiltin_Lean_Meta_Grind_reducePreMatchCond_declare__53___closed__4_00___x40_Lean_Meta_Tactic_Grind_Util_2249970803____hygCtx___hyg_11__value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Util_0____regBuiltin_Lean_Meta_Grind_reducePreMatchCond_declare__53_00___x40_Lean_Meta_Tactic_Grind_Util_2249970803____hygCtx___hyg_11_();
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Util_0____regBuiltin_Lean_Meta_Grind_reducePreMatchCond_declare__53_00___x40_Lean_Meta_Tactic_Grind_Util_2249970803____hygCtx___hyg_11____boxed(lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_addPreMatchCondSimproc(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_addPreMatchCondSimproc___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_replacePreMatchCond___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_replacePreMatchCond___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_replacePreMatchCond___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_replacePreMatchCond___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Core_transform___at___00Lean_Meta_Grind_replacePreMatchCond_spec__0___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Core_transform___at___00Lean_Meta_Grind_replacePreMatchCond_spec__0___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_Grind_replacePreMatchCond_spec__0_spec__0___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_Grind_replacePreMatchCond_spec__0_spec__0___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_Grind_replacePreMatchCond_spec__0_spec__0_spec__3___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_Grind_replacePreMatchCond_spec__0_spec__0_spec__3___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_Grind_replacePreMatchCond_spec__0_spec__0_spec__2(lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_Grind_replacePreMatchCond_spec__0_spec__0___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_Grind_replacePreMatchCond_spec__0_spec__0___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_Grind_replacePreMatchCond_spec__0_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit_visitPost___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_Grind_replacePreMatchCond_spec__0_spec__0_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit_visitPost___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_Grind_replacePreMatchCond_spec__0_spec__0_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_Grind_replacePreMatchCond_spec__0_spec__0_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_Grind_replacePreMatchCond_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Core_transform___at___00Lean_Meta_Grind_replacePreMatchCond_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Core_transform___at___00Lean_Meta_Grind_replacePreMatchCond_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Lean_Meta_Grind_replacePreMatchCond___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Meta_Grind_isPreMatchCond___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Meta_Grind_replacePreMatchCond___closed__0 = (const lean_object*)&l_Lean_Meta_Grind_replacePreMatchCond___closed__0_value;
static const lean_closure_object l_Lean_Meta_Grind_replacePreMatchCond___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Meta_Grind_replacePreMatchCond___lam__0___boxed, .m_arity = 6, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Meta_Grind_replacePreMatchCond___closed__1 = (const lean_object*)&l_Lean_Meta_Grind_replacePreMatchCond___closed__1_value;
static const lean_closure_object l_Lean_Meta_Grind_replacePreMatchCond___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Meta_Grind_replacePreMatchCond___lam__1___boxed, .m_arity = 6, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Meta_Grind_replacePreMatchCond___closed__2 = (const lean_object*)&l_Lean_Meta_Grind_replacePreMatchCond___closed__2_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_replacePreMatchCond(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_replacePreMatchCond___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_Grind_replacePreMatchCond_spec__0_spec__0_spec__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_Grind_replacePreMatchCond_spec__0_spec__0_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Meta_Grind_isIte___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "ite"};
static const lean_object* l_Lean_Meta_Grind_isIte___closed__0 = (const lean_object*)&l_Lean_Meta_Grind_isIte___closed__0_value;
static const lean_ctor_object l_Lean_Meta_Grind_isIte___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_Grind_isIte___closed__0_value),LEAN_SCALAR_PTR_LITERAL(15, 2, 151, 246, 61, 29, 192, 254)}};
static const lean_object* l_Lean_Meta_Grind_isIte___closed__1 = (const lean_object*)&l_Lean_Meta_Grind_isIte___closed__1_value;
LEAN_EXPORT uint8_t l_Lean_Meta_Grind_isIte(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_isIte___boxed(lean_object*);
static const lean_string_object l_Lean_Meta_Grind_isDIte___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "dite"};
static const lean_object* l_Lean_Meta_Grind_isDIte___closed__0 = (const lean_object*)&l_Lean_Meta_Grind_isDIte___closed__0_value;
static const lean_ctor_object l_Lean_Meta_Grind_isDIte___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_Grind_isDIte___closed__0_value),LEAN_SCALAR_PTR_LITERAL(137, 166, 197, 161, 68, 218, 116, 116)}};
static const lean_object* l_Lean_Meta_Grind_isDIte___closed__1 = (const lean_object*)&l_Lean_Meta_Grind_isDIte___closed__1_value;
LEAN_EXPORT uint8_t l_Lean_Meta_Grind_isDIte(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_isDIte___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_getBinOp(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_getBinOp___boxed(lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_instantiateMVars___at___00Lean_MVarId_ensureNoMVar_spec__0___redArg(lean_object* v_e_1_, lean_object* v___y_2_){
_start:
{
uint8_t v___x_4_; 
v___x_4_ = l_Lean_Expr_hasMVar(v_e_1_);
if (v___x_4_ == 0)
{
uint8_t v_tag_5_; 
v_tag_5_ = 0;
struct lean_results_1 _res = {v_e_1_, v_tag_5_};
return _res;
}
else
{
lean_object* v___x_6_; lean_object* v_mctx_7_; lean_object* v___x_8_; lean_object* v_fst_9_; lean_object* v_snd_10_; lean_object* v___x_11_; lean_object* v_cache_12_; lean_object* v_zetaDeltaFVarIds_13_; lean_object* v_postponed_14_; lean_object* v_diag_15_; lean_object* v___x_17_; uint8_t v_isShared_18_; uint8_t v_isSharedCheck_24_; 
v___x_6_ = lean_st_ref_get(v___y_2_);
v_mctx_7_ = lean_ctor_get(v___x_6_, 0);
lean_inc_ref(v_mctx_7_);
lean_dec(v___x_6_);
v___x_8_ = l_Lean_instantiateExprMVars___at___00Lean_instantiateMVarsCore_spec__0(v_e_1_, v_mctx_7_);
v_fst_9_ = lean_ctor_get(v___x_8_, 0);
lean_inc(v_fst_9_);
v_snd_10_ = lean_ctor_get(v___x_8_, 1);
lean_inc(v_snd_10_);
lean_dec_ref(v___x_8_);
v___x_11_ = lean_st_ref_take(v___y_2_);
v_cache_12_ = lean_ctor_get(v___x_11_, 1);
v_zetaDeltaFVarIds_13_ = lean_ctor_get(v___x_11_, 2);
v_postponed_14_ = lean_ctor_get(v___x_11_, 3);
v_diag_15_ = lean_ctor_get(v___x_11_, 4);
v_isSharedCheck_24_ = !lean_is_exclusive(v___x_11_);
if (v_isSharedCheck_24_ == 0)
{
lean_object* v_unused_25_; 
v_unused_25_ = lean_ctor_get(v___x_11_, 0);
lean_dec(v_unused_25_);
v___x_17_ = v___x_11_;
v_isShared_18_ = v_isSharedCheck_24_;
goto v_resetjp_16_;
}
else
{
lean_inc(v_diag_15_);
lean_inc(v_postponed_14_);
lean_inc(v_zetaDeltaFVarIds_13_);
lean_inc(v_cache_12_);
lean_dec(v___x_11_);
v___x_17_ = lean_box(0);
v_isShared_18_ = v_isSharedCheck_24_;
goto v_resetjp_16_;
}
v_resetjp_16_:
{
lean_object* v___x_20_; 
if (v_isShared_18_ == 0)
{
lean_ctor_set(v___x_17_, 0, v_snd_10_);
v___x_20_ = v___x_17_;
goto v_reusejp_19_;
}
else
{
lean_object* v_reuseFailAlloc_23_; 
v_reuseFailAlloc_23_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_23_, 0, v_snd_10_);
lean_ctor_set(v_reuseFailAlloc_23_, 1, v_cache_12_);
lean_ctor_set(v_reuseFailAlloc_23_, 2, v_zetaDeltaFVarIds_13_);
lean_ctor_set(v_reuseFailAlloc_23_, 3, v_postponed_14_);
lean_ctor_set(v_reuseFailAlloc_23_, 4, v_diag_15_);
v___x_20_ = v_reuseFailAlloc_23_;
goto v_reusejp_19_;
}
v_reusejp_19_:
{
lean_object* v___x_21_; uint8_t v_tag_22_; 
v___x_21_ = lean_st_ref_put(v___y_2_, v___x_20_);
v_tag_22_ = 0;
struct lean_results_1 _res = {v_fst_9_, v_tag_22_};
return _res;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00Lean_MVarId_ensureNoMVar_spec__0___redArg___boxed(lean_object* v_e_26_, lean_object* v___y_27_, lean_object* v___y_28_){
_start:
{
lean_object* v_res_29_; 
{
struct lean_results_1 _res = l_Lean_instantiateMVars___at___00Lean_MVarId_ensureNoMVar_spec__0___redArg(v_e_26_, v___y_27_);
v_res_29_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_29_, 0, _res.v0);
}
lean_dec(v___y_27_);
return v_res_29_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_instantiateMVars___at___00Lean_MVarId_ensureNoMVar_spec__0(lean_object* v_e_30_, lean_object* v___y_31_, lean_object* v___y_32_, lean_object* v___y_33_, lean_object* v___y_34_){
_start:
{
return l_Lean_instantiateMVars___at___00Lean_MVarId_ensureNoMVar_spec__0___redArg(v_e_30_, v___y_32_);
}
}
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00Lean_MVarId_ensureNoMVar_spec__0___boxed(lean_object* v_e_38_, lean_object* v___y_39_, lean_object* v___y_40_, lean_object* v___y_41_, lean_object* v___y_42_, lean_object* v___y_43_){
_start:
{
lean_object* v_res_44_; 
{
struct lean_results_1 _res = l_Lean_instantiateMVars___at___00Lean_MVarId_ensureNoMVar_spec__0(v_e_38_, v___y_39_, v___y_40_, v___y_41_, v___y_42_);
v_res_44_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_44_, 0, _res.v0);
}
lean_dec(v___y_42_);
lean_dec_ref(v___y_41_);
lean_dec(v___y_40_);
lean_dec_ref(v___y_39_);
return v_res_44_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_ensureNoMVar(lean_object* v_mvarId_55_, lean_object* v_a_56_, lean_object* v_a_57_, lean_object* v_a_58_, lean_object* v_a_59_){
_start:
{
lean_object* v___y_61_; uint8_t v___y_62_; 
lean_inc(v_mvarId_55_);
{
struct lean_results_1 _res = l_Lean_MVarId_getType(v_mvarId_55_, v_a_56_, v_a_57_, v_a_58_, v_a_59_);
v___y_61_ = _res.v0;
v___y_62_ = _res.v1;
}
if (v___y_62_ == 0)
{
lean_object* v___y_63_; uint8_t v___y_64_; uint8_t v___x_65_; 
{
struct lean_results_1 _res = l_Lean_instantiateMVars___at___00Lean_MVarId_ensureNoMVar_spec__0___redArg(v___y_61_, v_a_57_);
v___y_63_ = _res.v0;
v___y_64_ = _res.v1;
}
v___x_65_ = l_Lean_Expr_hasExprMVar(v___y_63_);
lean_dec(v___y_63_);
if (v___x_65_ == 0)
{
lean_object* v___x_66_; uint8_t v_tag_67_; 
lean_dec(v_mvarId_55_);
v___x_66_ = lean_box(0);
v_tag_67_ = 0;
struct lean_results_1 _res = {v___x_66_, v_tag_67_};
return _res;
}
else
{
lean_object* v___x_68_; lean_object* v___x_69_; lean_object* v___x_70_; 
v___x_68_ = ((lean_object*)(l_Lean_MVarId_ensureNoMVar___closed__1));
v___x_69_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_69_, 0, v_mvarId_55_);
v___x_70_ = ((lean_object*)(l_Lean_MVarId_ensureNoMVar___closed__5));
return l_Lean_Meta_throwTacticEx___redArg(v___x_68_, v___x_69_, v___x_70_, v_a_56_, v_a_57_, v_a_58_, v_a_59_);
}
}
else
{
uint8_t v_tag_73_; 
lean_dec(v_mvarId_55_);
v_tag_73_ = 1;
struct lean_results_1 _res = {v___y_61_, v_tag_73_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_ensureNoMVar___boxed(lean_object* v_mvarId_74_, lean_object* v_a_75_, lean_object* v_a_76_, lean_object* v_a_77_, lean_object* v_a_78_, lean_object* v_a_79_){
_start:
{
lean_object* v_res_80_; 
{
struct lean_results_1 _res = l_Lean_MVarId_ensureNoMVar(v_mvarId_74_, v_a_75_, v_a_76_, v_a_77_, v_a_78_);
v_res_80_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_80_, 0, _res.v0);
}
lean_dec(v_a_78_);
lean_dec_ref(v_a_77_);
lean_dec(v_a_76_);
lean_dec_ref(v_a_75_);
return v_res_80_;
}
}
static lean_object* _init_l_panic___at___00Lean_instantiateLCtxMVars___at___00Lean_MVarId_instantiateGoalMVars_spec__0_spec__1___closed__0(void){
_start:
{
lean_object* v___x_81_; 
v___x_81_ = l_instMonadEIO___redArg();
return v___x_81_;
}
}
LEAN_EXPORT struct lean_results_1 l_panic___at___00Lean_instantiateLCtxMVars___at___00Lean_MVarId_instantiateGoalMVars_spec__0_spec__1(lean_object* v_msg_86_, lean_object* v___y_87_, lean_object* v___y_88_, lean_object* v___y_89_, lean_object* v___y_90_){
_start:
{
lean_object* v___x_92_; lean_object* v___x_93_; lean_object* v_toApplicative_94_; lean_object* v___x_96_; uint8_t v_isShared_97_; uint8_t v_isSharedCheck_155_; 
v___x_92_ = lean_obj_once(&l_panic___at___00Lean_instantiateLCtxMVars___at___00Lean_MVarId_instantiateGoalMVars_spec__0_spec__1___closed__0, &l_panic___at___00Lean_instantiateLCtxMVars___at___00Lean_MVarId_instantiateGoalMVars_spec__0_spec__1___closed__0_once, _init_l_panic___at___00Lean_instantiateLCtxMVars___at___00Lean_MVarId_instantiateGoalMVars_spec__0_spec__1___closed__0);
v___x_93_ = l_StateRefT_x27_instMonad___redArg(v___x_92_);
v_toApplicative_94_ = lean_ctor_get(v___x_93_, 0);
v_isSharedCheck_155_ = !lean_is_exclusive(v___x_93_);
if (v_isSharedCheck_155_ == 0)
{
lean_object* v_unused_156_; 
v_unused_156_ = lean_ctor_get(v___x_93_, 1);
lean_dec(v_unused_156_);
v___x_96_ = v___x_93_;
v_isShared_97_ = v_isSharedCheck_155_;
goto v_resetjp_95_;
}
else
{
lean_inc(v_toApplicative_94_);
lean_dec(v___x_93_);
v___x_96_ = lean_box(0);
v_isShared_97_ = v_isSharedCheck_155_;
goto v_resetjp_95_;
}
v_resetjp_95_:
{
lean_object* v_toFunctor_98_; lean_object* v_toSeq_99_; lean_object* v_toSeqLeft_100_; lean_object* v_toSeqRight_101_; lean_object* v___x_103_; uint8_t v_isShared_104_; uint8_t v_isSharedCheck_153_; 
v_toFunctor_98_ = lean_ctor_get(v_toApplicative_94_, 0);
v_toSeq_99_ = lean_ctor_get(v_toApplicative_94_, 2);
v_toSeqLeft_100_ = lean_ctor_get(v_toApplicative_94_, 3);
v_toSeqRight_101_ = lean_ctor_get(v_toApplicative_94_, 4);
v_isSharedCheck_153_ = !lean_is_exclusive(v_toApplicative_94_);
if (v_isSharedCheck_153_ == 0)
{
lean_object* v_unused_154_; 
v_unused_154_ = lean_ctor_get(v_toApplicative_94_, 1);
lean_dec(v_unused_154_);
v___x_103_ = v_toApplicative_94_;
v_isShared_104_ = v_isSharedCheck_153_;
goto v_resetjp_102_;
}
else
{
lean_inc(v_toSeqRight_101_);
lean_inc(v_toSeqLeft_100_);
lean_inc(v_toSeq_99_);
lean_inc(v_toFunctor_98_);
lean_dec(v_toApplicative_94_);
v___x_103_ = lean_box(0);
v_isShared_104_ = v_isSharedCheck_153_;
goto v_resetjp_102_;
}
v_resetjp_102_:
{
lean_object* v___f_105_; lean_object* v___f_106_; lean_object* v___f_107_; lean_object* v___f_108_; lean_object* v___x_109_; lean_object* v___f_110_; lean_object* v___f_111_; lean_object* v___f_112_; lean_object* v___x_114_; 
v___f_105_ = ((lean_object*)(l_panic___at___00Lean_instantiateLCtxMVars___at___00Lean_MVarId_instantiateGoalMVars_spec__0_spec__1___closed__1));
v___f_106_ = ((lean_object*)(l_panic___at___00Lean_instantiateLCtxMVars___at___00Lean_MVarId_instantiateGoalMVars_spec__0_spec__1___closed__2));
lean_inc_ref(v_toFunctor_98_);
v___f_107_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__0), 6, 1);
lean_closure_set(v___f_107_, 0, v_toFunctor_98_);
v___f_108_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_108_, 0, v_toFunctor_98_);
v___x_109_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_109_, 0, v___f_107_);
lean_ctor_set(v___x_109_, 1, v___f_108_);
v___f_110_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_110_, 0, v_toSeqRight_101_);
v___f_111_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__3), 6, 1);
lean_closure_set(v___f_111_, 0, v_toSeqLeft_100_);
v___f_112_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__4), 6, 1);
lean_closure_set(v___f_112_, 0, v_toSeq_99_);
if (v_isShared_104_ == 0)
{
lean_ctor_set(v___x_103_, 4, v___f_110_);
lean_ctor_set(v___x_103_, 3, v___f_111_);
lean_ctor_set(v___x_103_, 2, v___f_112_);
lean_ctor_set(v___x_103_, 1, v___f_105_);
lean_ctor_set(v___x_103_, 0, v___x_109_);
v___x_114_ = v___x_103_;
goto v_reusejp_113_;
}
else
{
lean_object* v_reuseFailAlloc_152_; 
v_reuseFailAlloc_152_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_152_, 0, v___x_109_);
lean_ctor_set(v_reuseFailAlloc_152_, 1, v___f_105_);
lean_ctor_set(v_reuseFailAlloc_152_, 2, v___f_112_);
lean_ctor_set(v_reuseFailAlloc_152_, 3, v___f_111_);
lean_ctor_set(v_reuseFailAlloc_152_, 4, v___f_110_);
v___x_114_ = v_reuseFailAlloc_152_;
goto v_reusejp_113_;
}
v_reusejp_113_:
{
lean_object* v___x_116_; 
if (v_isShared_97_ == 0)
{
lean_ctor_set(v___x_96_, 1, v___f_106_);
lean_ctor_set(v___x_96_, 0, v___x_114_);
v___x_116_ = v___x_96_;
goto v_reusejp_115_;
}
else
{
lean_object* v_reuseFailAlloc_151_; 
v_reuseFailAlloc_151_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_151_, 0, v___x_114_);
lean_ctor_set(v_reuseFailAlloc_151_, 1, v___f_106_);
v___x_116_ = v_reuseFailAlloc_151_;
goto v_reusejp_115_;
}
v_reusejp_115_:
{
lean_object* v___x_117_; lean_object* v_toApplicative_118_; lean_object* v___x_120_; uint8_t v_isShared_121_; uint8_t v_isSharedCheck_149_; 
v___x_117_ = l_StateRefT_x27_instMonad___redArg(v___x_116_);
v_toApplicative_118_ = lean_ctor_get(v___x_117_, 0);
v_isSharedCheck_149_ = !lean_is_exclusive(v___x_117_);
if (v_isSharedCheck_149_ == 0)
{
lean_object* v_unused_150_; 
v_unused_150_ = lean_ctor_get(v___x_117_, 1);
lean_dec(v_unused_150_);
v___x_120_ = v___x_117_;
v_isShared_121_ = v_isSharedCheck_149_;
goto v_resetjp_119_;
}
else
{
lean_inc(v_toApplicative_118_);
lean_dec(v___x_117_);
v___x_120_ = lean_box(0);
v_isShared_121_ = v_isSharedCheck_149_;
goto v_resetjp_119_;
}
v_resetjp_119_:
{
lean_object* v_toFunctor_122_; lean_object* v_toSeq_123_; lean_object* v_toSeqLeft_124_; lean_object* v_toSeqRight_125_; lean_object* v___x_127_; uint8_t v_isShared_128_; uint8_t v_isSharedCheck_147_; 
v_toFunctor_122_ = lean_ctor_get(v_toApplicative_118_, 0);
v_toSeq_123_ = lean_ctor_get(v_toApplicative_118_, 2);
v_toSeqLeft_124_ = lean_ctor_get(v_toApplicative_118_, 3);
v_toSeqRight_125_ = lean_ctor_get(v_toApplicative_118_, 4);
v_isSharedCheck_147_ = !lean_is_exclusive(v_toApplicative_118_);
if (v_isSharedCheck_147_ == 0)
{
lean_object* v_unused_148_; 
v_unused_148_ = lean_ctor_get(v_toApplicative_118_, 1);
lean_dec(v_unused_148_);
v___x_127_ = v_toApplicative_118_;
v_isShared_128_ = v_isSharedCheck_147_;
goto v_resetjp_126_;
}
else
{
lean_inc(v_toSeqRight_125_);
lean_inc(v_toSeqLeft_124_);
lean_inc(v_toSeq_123_);
lean_inc(v_toFunctor_122_);
lean_dec(v_toApplicative_118_);
v___x_127_ = lean_box(0);
v_isShared_128_ = v_isSharedCheck_147_;
goto v_resetjp_126_;
}
v_resetjp_126_:
{
lean_object* v___f_129_; lean_object* v___f_130_; lean_object* v___f_131_; lean_object* v___f_132_; lean_object* v___x_133_; lean_object* v___f_134_; lean_object* v___f_135_; lean_object* v___f_136_; lean_object* v___x_138_; 
v___f_129_ = ((lean_object*)(l_panic___at___00Lean_instantiateLCtxMVars___at___00Lean_MVarId_instantiateGoalMVars_spec__0_spec__1___closed__3));
v___f_130_ = ((lean_object*)(l_panic___at___00Lean_instantiateLCtxMVars___at___00Lean_MVarId_instantiateGoalMVars_spec__0_spec__1___closed__4));
lean_inc_ref(v_toFunctor_122_);
v___f_131_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__0), 6, 1);
lean_closure_set(v___f_131_, 0, v_toFunctor_122_);
v___f_132_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_132_, 0, v_toFunctor_122_);
v___x_133_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_133_, 0, v___f_131_);
lean_ctor_set(v___x_133_, 1, v___f_132_);
v___f_134_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_134_, 0, v_toSeqRight_125_);
v___f_135_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__3), 6, 1);
lean_closure_set(v___f_135_, 0, v_toSeqLeft_124_);
v___f_136_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__4), 6, 1);
lean_closure_set(v___f_136_, 0, v_toSeq_123_);
if (v_isShared_128_ == 0)
{
lean_ctor_set(v___x_127_, 4, v___f_134_);
lean_ctor_set(v___x_127_, 3, v___f_135_);
lean_ctor_set(v___x_127_, 2, v___f_136_);
lean_ctor_set(v___x_127_, 1, v___f_129_);
lean_ctor_set(v___x_127_, 0, v___x_133_);
v___x_138_ = v___x_127_;
goto v_reusejp_137_;
}
else
{
lean_object* v_reuseFailAlloc_146_; 
v_reuseFailAlloc_146_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_146_, 0, v___x_133_);
lean_ctor_set(v_reuseFailAlloc_146_, 1, v___f_129_);
lean_ctor_set(v_reuseFailAlloc_146_, 2, v___f_136_);
lean_ctor_set(v_reuseFailAlloc_146_, 3, v___f_135_);
lean_ctor_set(v_reuseFailAlloc_146_, 4, v___f_134_);
v___x_138_ = v_reuseFailAlloc_146_;
goto v_reusejp_137_;
}
v_reusejp_137_:
{
lean_object* v___x_140_; 
if (v_isShared_121_ == 0)
{
lean_ctor_set(v___x_120_, 1, v___f_130_);
lean_ctor_set(v___x_120_, 0, v___x_138_);
v___x_140_ = v___x_120_;
goto v_reusejp_139_;
}
else
{
lean_object* v_reuseFailAlloc_145_; 
v_reuseFailAlloc_145_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_145_, 0, v___x_138_);
lean_ctor_set(v_reuseFailAlloc_145_, 1, v___f_130_);
v___x_140_ = v_reuseFailAlloc_145_;
goto v_reusejp_139_;
}
v_reusejp_139_:
{
lean_object* v___x_141_; lean_object* v___x_142_; lean_object* v___x_1135__overap_143_; lean_object* v___x_144_; 
v___x_141_ = l_Lean_instInhabitedLocalContext_default;
v___x_142_ = l_instInhabitedOfMonad___redArg(v___x_140_, v___x_141_);
v___x_1135__overap_143_ = lean_panic_fn_borrowed(v___x_142_, v_msg_86_);
lean_dec(v___x_142_);
lean_inc(v___y_90_);
lean_inc_ref(v___y_89_);
lean_inc(v___y_88_);
lean_inc_ref(v___y_87_);
v___x_144_ = lean_apply_5(v___x_1135__overap_143_, v___y_87_, v___y_88_, v___y_89_, v___y_90_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_144_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_144_);
lean_dec_ref(v___x_144_);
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
LEAN_EXPORT lean_object* l_panic___at___00Lean_instantiateLCtxMVars___at___00Lean_MVarId_instantiateGoalMVars_spec__0_spec__1___boxed(lean_object* v_msg_157_, lean_object* v___y_158_, lean_object* v___y_159_, lean_object* v___y_160_, lean_object* v___y_161_, lean_object* v___y_162_){
_start:
{
lean_object* v_res_163_; 
{
struct lean_results_1 _res = l_panic___at___00Lean_instantiateLCtxMVars___at___00Lean_MVarId_instantiateGoalMVars_spec__0_spec__1(v_msg_157_, v___y_158_, v___y_159_, v___y_160_, v___y_161_);
v_res_163_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_163_, 0, _res.v0);
}
lean_dec(v___y_161_);
lean_dec_ref(v___y_160_);
lean_dec(v___y_159_);
lean_dec_ref(v___y_158_);
return v_res_163_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_instantiateLCtxMVars___at___00Lean_MVarId_instantiateGoalMVars_spec__0_spec__0___redArg(lean_object* v_t_164_, lean_object* v_k_165_){
_start:
{
if (!lean_is_scalar(v_t_164_))
{
lean_object* v_k_166_; lean_object* v_v_167_; lean_object* v_l_168_; lean_object* v_r_169_; uint8_t v___x_170_; 
v_k_166_ = lean_ctor_get(v_t_164_, 1);
v_v_167_ = lean_ctor_get(v_t_164_, 2);
v_l_168_ = lean_ctor_get(v_t_164_, 3);
v_r_169_ = lean_ctor_get(v_t_164_, 4);
v___x_170_ = l___private_Lean_Data_Name_0__Lean_Name_quickCmpImpl(v_k_165_, v_k_166_);
switch(v___x_170_)
{
case 0:
{
v_t_164_ = v_l_168_;
goto _start;
}
case 1:
{
lean_object* v___x_172_; 
lean_inc(v_v_167_);
v___x_172_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_172_, 0, v_v_167_);
return v___x_172_;
}
case 2:
{
v_t_164_ = v_r_169_;
goto _start;
}
default: LEAN_UNREACHABLE();
}
}
else
{
lean_object* v___x_174_; 
v___x_174_ = lean_box(0);
return v___x_174_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_instantiateLCtxMVars___at___00Lean_MVarId_instantiateGoalMVars_spec__0_spec__0___redArg___boxed(lean_object* v_t_175_, lean_object* v_k_176_){
_start:
{
lean_object* v_res_177_; 
v_res_177_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_instantiateLCtxMVars___at___00Lean_MVarId_instantiateGoalMVars_spec__0_spec__0___redArg(v_t_175_, v_k_176_);
lean_dec(v_k_176_);
lean_dec(v_t_175_);
return v_res_177_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_foldlM___at___00Lean_LocalContext_foldlM___at___00Lean_instantiateLCtxMVars___at___00Lean_MVarId_instantiateGoalMVars_spec__0_spec__2_spec__3_spec__6(lean_object* v_auxDeclToFullName_182_, lean_object* v_as_183_, size_t v_i_184_, size_t v_stop_185_, lean_object* v_b_186_, lean_object* v___y_187_, lean_object* v___y_188_, lean_object* v___y_189_, lean_object* v___y_190_){
_start:
{
lean_object* v_a_193_; uint8_t v___x_198_; 
v___x_198_ = lean_usize_dec_eq(v_i_184_, v_stop_185_);
if (v___x_198_ == 0)
{
lean_object* v___x_199_; 
v___x_199_ = lean_array_uget_borrowed(v_as_183_, v_i_184_);
if (!lean_is_scalar(v___x_199_))
{
lean_object* v_val_200_; 
v_val_200_ = lean_ctor_get(v___x_199_, 0);
if (lean_obj_tag(v_val_200_) == 0)
{
uint8_t v_kind_201_; 
v_kind_201_ = lean_ctor_get_uint8(v_val_200_, sizeof(void*)*4 + 1);
if (v_kind_201_ == 2)
{
lean_object* v_fvarId_202_; lean_object* v_userName_203_; lean_object* v_type_204_; lean_object* v___y_205_; uint8_t v___y_206_; 
v_fvarId_202_ = lean_ctor_get(v_val_200_, 1);
v_userName_203_ = lean_ctor_get(v_val_200_, 2);
v_type_204_ = lean_ctor_get(v_val_200_, 3);
lean_inc_ref(v_type_204_);
{
struct lean_results_1 _res = l_Lean_instantiateMVars___at___00Lean_MVarId_ensureNoMVar_spec__0___redArg(v_type_204_, v___y_188_);
v___y_205_ = _res.v0;
v___y_206_ = _res.v1;
}
if (v___y_206_ == 0)
{
lean_object* v___x_207_; 
v___x_207_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_instantiateLCtxMVars___at___00Lean_MVarId_instantiateGoalMVars_spec__0_spec__0___redArg(v_auxDeclToFullName_182_, v_fvarId_202_);
if (lean_obj_tag(v___x_207_) == 1)
{
lean_object* v_val_208_; lean_object* v___x_209_; 
v_val_208_ = lean_ctor_get(v___x_207_, 0);
lean_inc(v_val_208_);
lean_dec_ref_known(v___x_207_, 1);
lean_inc(v_userName_203_);
lean_inc(v_fvarId_202_);
v___x_209_ = l_Lean_LocalContext_mkAuxDecl(v_b_186_, v_fvarId_202_, v_userName_203_, v___y_205_, v_val_208_);
v_a_193_ = v___x_209_;
goto v___jp_192_;
}
else
{
lean_object* v___x_210_; lean_object* v___x_211_; lean_object* v___x_212_; lean_object* v___x_213_; lean_object* v___x_214_; uint8_t v___x_215_; lean_object* v___x_216_; lean_object* v___x_217_; lean_object* v___x_218_; lean_object* v___x_219_; lean_object* v___x_220_; lean_object* v___y_221_; uint8_t v___y_222_; 
lean_dec(v___x_207_);
lean_dec(v___y_205_);
lean_dec_ref(v_b_186_);
v___x_210_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_foldlM___at___00Lean_LocalContext_foldlM___at___00Lean_instantiateLCtxMVars___at___00Lean_MVarId_instantiateGoalMVars_spec__0_spec__2_spec__3_spec__6___closed__0));
v___x_211_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_foldlM___at___00Lean_LocalContext_foldlM___at___00Lean_instantiateLCtxMVars___at___00Lean_MVarId_instantiateGoalMVars_spec__0_spec__2_spec__3_spec__6___closed__1));
v___x_212_ = lean_unsigned_to_nat(675u);
v___x_213_ = lean_unsigned_to_nat(12u);
v___x_214_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_foldlM___at___00Lean_LocalContext_foldlM___at___00Lean_instantiateLCtxMVars___at___00Lean_MVarId_instantiateGoalMVars_spec__0_spec__2_spec__3_spec__6___closed__2));
v___x_215_ = 1;
lean_inc(v_userName_203_);
v___x_216_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v_userName_203_, v___x_215_);
v___x_217_ = lean_string_append(v___x_214_, v___x_216_);
lean_dec_ref(v___x_216_);
v___x_218_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_foldlM___at___00Lean_LocalContext_foldlM___at___00Lean_instantiateLCtxMVars___at___00Lean_MVarId_instantiateGoalMVars_spec__0_spec__2_spec__3_spec__6___closed__3));
v___x_219_ = lean_string_append(v___x_217_, v___x_218_);
v___x_220_ = l_mkPanicMessageWithDecl(v___x_210_, v___x_211_, v___x_212_, v___x_213_, v___x_219_);
lean_dec_ref(v___x_219_);
{
struct lean_results_1 _res = l_panic___at___00Lean_instantiateLCtxMVars___at___00Lean_MVarId_instantiateGoalMVars_spec__0_spec__1(v___x_220_, v___y_187_, v___y_188_, v___y_189_, v___y_190_);
v___y_221_ = _res.v0;
v___y_222_ = _res.v1;
}
if (v___y_222_ == 0)
{
v_a_193_ = v___y_221_;
goto v___jp_192_;
}
else
{
struct lean_results_1 _res = {v___y_221_, v___y_222_};
return _res;
}
}
}
else
{
uint8_t v_tag_223_; 
lean_dec_ref(v_b_186_);
v_tag_223_ = 1;
struct lean_results_1 _res = {v___y_205_, v_tag_223_};
return _res;
}
}
else
{
lean_object* v_fvarId_224_; lean_object* v_userName_225_; lean_object* v_type_226_; uint8_t v_bi_227_; lean_object* v___y_228_; uint8_t v___y_229_; 
v_fvarId_224_ = lean_ctor_get(v_val_200_, 1);
v_userName_225_ = lean_ctor_get(v_val_200_, 2);
v_type_226_ = lean_ctor_get(v_val_200_, 3);
v_bi_227_ = lean_ctor_get_uint8(v_val_200_, sizeof(void*)*4);
lean_inc_ref(v_type_226_);
{
struct lean_results_1 _res = l_Lean_instantiateMVars___at___00Lean_MVarId_ensureNoMVar_spec__0___redArg(v_type_226_, v___y_188_);
v___y_228_ = _res.v0;
v___y_229_ = _res.v1;
}
if (v___y_229_ == 0)
{
lean_object* v___x_230_; 
lean_inc(v_userName_225_);
lean_inc(v_fvarId_224_);
v___x_230_ = l_Lean_LocalContext_mkLocalDecl(v_b_186_, v_fvarId_224_, v_userName_225_, v___y_228_, v_bi_227_, v_kind_201_);
v_a_193_ = v___x_230_;
goto v___jp_192_;
}
else
{
uint8_t v_tag_231_; 
lean_dec_ref(v_b_186_);
v_tag_231_ = 1;
struct lean_results_1 _res = {v___y_228_, v_tag_231_};
return _res;
}
}
}
else
{
lean_object* v_fvarId_232_; lean_object* v_userName_233_; lean_object* v_type_234_; lean_object* v_value_235_; uint8_t v_nondep_236_; uint8_t v_kind_237_; lean_object* v___y_238_; uint8_t v___y_239_; 
v_fvarId_232_ = lean_ctor_get(v_val_200_, 1);
v_userName_233_ = lean_ctor_get(v_val_200_, 2);
v_type_234_ = lean_ctor_get(v_val_200_, 3);
v_value_235_ = lean_ctor_get(v_val_200_, 4);
v_nondep_236_ = lean_ctor_get_uint8(v_val_200_, sizeof(void*)*5);
v_kind_237_ = lean_ctor_get_uint8(v_val_200_, sizeof(void*)*5 + 1);
lean_inc_ref(v_type_234_);
{
struct lean_results_1 _res = l_Lean_instantiateMVars___at___00Lean_MVarId_ensureNoMVar_spec__0___redArg(v_type_234_, v___y_188_);
v___y_238_ = _res.v0;
v___y_239_ = _res.v1;
}
if (v___y_239_ == 0)
{
lean_object* v___y_240_; uint8_t v___y_241_; 
lean_inc_ref(v_value_235_);
{
struct lean_results_1 _res = l_Lean_instantiateMVars___at___00Lean_MVarId_ensureNoMVar_spec__0___redArg(v_value_235_, v___y_188_);
v___y_240_ = _res.v0;
v___y_241_ = _res.v1;
}
if (v___y_241_ == 0)
{
lean_object* v___x_242_; 
lean_inc(v_userName_233_);
lean_inc(v_fvarId_232_);
v___x_242_ = l_Lean_LocalContext_mkLetDecl(v_b_186_, v_fvarId_232_, v_userName_233_, v___y_238_, v___y_240_, v_nondep_236_, v_kind_237_);
v_a_193_ = v___x_242_;
goto v___jp_192_;
}
else
{
uint8_t v_tag_243_; 
lean_dec(v___y_238_);
lean_dec_ref(v_b_186_);
v_tag_243_ = 1;
struct lean_results_1 _res = {v___y_240_, v_tag_243_};
return _res;
}
}
else
{
uint8_t v_tag_244_; 
lean_dec_ref(v_b_186_);
v_tag_244_ = 1;
struct lean_results_1 _res = {v___y_238_, v_tag_244_};
return _res;
}
}
}
else
{
v_a_193_ = v_b_186_;
goto v___jp_192_;
}
}
else
{
uint8_t v_tag_245_; 
v_tag_245_ = 0;
struct lean_results_1 _res = {v_b_186_, v_tag_245_};
return _res;
}
v___jp_192_:
{
size_t v___x_194_; size_t v___x_195_; 
v___x_194_ = ((size_t)1ULL);
v___x_195_ = lean_usize_add(v_i_184_, v___x_194_);
v_i_184_ = v___x_195_;
v_b_186_ = v_a_193_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_foldlM___at___00Lean_LocalContext_foldlM___at___00Lean_instantiateLCtxMVars___at___00Lean_MVarId_instantiateGoalMVars_spec__0_spec__2_spec__3_spec__6___boxed(lean_object* v_auxDeclToFullName_246_, lean_object* v_as_247_, lean_object* v_i_248_, lean_object* v_stop_249_, lean_object* v_b_250_, lean_object* v___y_251_, lean_object* v___y_252_, lean_object* v___y_253_, lean_object* v___y_254_, lean_object* v___y_255_){
_start:
{
size_t v_i_boxed_256_; size_t v_stop_boxed_257_; lean_object* v_res_258_; 
v_i_boxed_256_ = lean_unbox_usize(v_i_248_);
lean_dec(v_i_248_);
v_stop_boxed_257_ = lean_unbox_usize(v_stop_249_);
lean_dec(v_stop_249_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_foldlM___at___00Lean_LocalContext_foldlM___at___00Lean_instantiateLCtxMVars___at___00Lean_MVarId_instantiateGoalMVars_spec__0_spec__2_spec__3_spec__6(v_auxDeclToFullName_246_, v_as_247_, v_i_boxed_256_, v_stop_boxed_257_, v_b_250_, v___y_251_, v___y_252_, v___y_253_, v___y_254_);
v_res_258_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_258_, 0, _res.v0);
}
lean_dec(v___y_254_);
lean_dec_ref(v___y_253_);
lean_dec(v___y_252_);
lean_dec_ref(v___y_251_);
lean_dec_ref(v_as_247_);
lean_dec(v_auxDeclToFullName_246_);
return v_res_258_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_LocalContext_foldlM___at___00Lean_instantiateLCtxMVars___at___00Lean_MVarId_instantiateGoalMVars_spec__0_spec__2_spec__3_spec__7(lean_object* v_auxDeclToFullName_259_, lean_object* v_x_260_, lean_object* v_x_261_, lean_object* v___y_262_, lean_object* v___y_263_, lean_object* v___y_264_, lean_object* v___y_265_){
_start:
{
if (lean_ptr_tag(v_x_260_) == 0)
{
lean_object* v_cs_267_; lean_object* v___x_268_; lean_object* v___x_269_; uint8_t v___x_270_; 
v_cs_267_ = lean_ctor_get(v_x_260_, 0);
v___x_268_ = lean_unsigned_to_nat(0u);
v___x_269_ = lean_array_get_size(v_cs_267_);
v___x_270_ = lean_nat_dec_lt(v___x_268_, v___x_269_);
if (v___x_270_ == 0)
{
uint8_t v_tag_271_; 
v_tag_271_ = 0;
struct lean_results_1 _res = {v_x_261_, v_tag_271_};
return _res;
}
else
{
size_t v___x_272_; size_t v___x_273_; 
v___x_272_ = ((size_t)0ULL);
v___x_273_ = lean_usize_of_nat(v___x_269_);
return l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_LocalContext_foldlM___at___00Lean_instantiateLCtxMVars___at___00Lean_MVarId_instantiateGoalMVars_spec__0_spec__2_spec__3_spec__5_spec__7(v_auxDeclToFullName_259_, v_cs_267_, v___x_272_, v___x_273_, v_x_261_, v___y_262_, v___y_263_, v___y_264_, v___y_265_);
}
}
else
{
lean_object* v_vs_276_; lean_object* v___x_277_; lean_object* v___x_278_; uint8_t v___x_279_; 
v_vs_276_ = lean_ctor_get(v_x_260_, 0);
v___x_277_ = lean_unsigned_to_nat(0u);
v___x_278_ = lean_array_get_size(v_vs_276_);
v___x_279_ = lean_nat_dec_lt(v___x_277_, v___x_278_);
if (v___x_279_ == 0)
{
uint8_t v_tag_280_; 
v_tag_280_ = 0;
struct lean_results_1 _res = {v_x_261_, v_tag_280_};
return _res;
}
else
{
size_t v___x_281_; size_t v___x_282_; 
v___x_281_ = ((size_t)0ULL);
v___x_282_ = lean_usize_of_nat(v___x_278_);
return l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_foldlM___at___00Lean_LocalContext_foldlM___at___00Lean_instantiateLCtxMVars___at___00Lean_MVarId_instantiateGoalMVars_spec__0_spec__2_spec__3_spec__6(v_auxDeclToFullName_259_, v_vs_276_, v___x_281_, v___x_282_, v_x_261_, v___y_262_, v___y_263_, v___y_264_, v___y_265_);
}
}
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_LocalContext_foldlM___at___00Lean_instantiateLCtxMVars___at___00Lean_MVarId_instantiateGoalMVars_spec__0_spec__2_spec__3_spec__5_spec__7(lean_object* v_auxDeclToFullName_285_, lean_object* v_as_286_, size_t v_i_287_, size_t v_stop_288_, lean_object* v_b_289_, lean_object* v___y_290_, lean_object* v___y_291_, lean_object* v___y_292_, lean_object* v___y_293_){
_start:
{
uint8_t v___x_295_; 
v___x_295_ = lean_usize_dec_eq(v_i_287_, v_stop_288_);
if (v___x_295_ == 0)
{
lean_object* v___x_296_; lean_object* v___y_297_; uint8_t v___y_298_; 
v___x_296_ = lean_array_uget_borrowed(v_as_286_, v_i_287_);
{
struct lean_results_1 _res = l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_LocalContext_foldlM___at___00Lean_instantiateLCtxMVars___at___00Lean_MVarId_instantiateGoalMVars_spec__0_spec__2_spec__3_spec__7(v_auxDeclToFullName_285_, v___x_296_, v_b_289_, v___y_290_, v___y_291_, v___y_292_, v___y_293_);
v___y_297_ = _res.v0;
v___y_298_ = _res.v1;
}
if (v___y_298_ == 0)
{
size_t v___x_299_; size_t v___x_300_; 
v___x_299_ = ((size_t)1ULL);
v___x_300_ = lean_usize_add(v_i_287_, v___x_299_);
v_i_287_ = v___x_300_;
v_b_289_ = v___y_297_;
goto _start;
}
else
{
struct lean_results_1 _res = {v___y_297_, v___y_298_};
return _res;
}
}
else
{
uint8_t v_tag_303_; 
v_tag_303_ = 0;
struct lean_results_1 _res = {v_b_289_, v_tag_303_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_LocalContext_foldlM___at___00Lean_instantiateLCtxMVars___at___00Lean_MVarId_instantiateGoalMVars_spec__0_spec__2_spec__3_spec__5_spec__7___boxed(lean_object* v_auxDeclToFullName_304_, lean_object* v_as_305_, lean_object* v_i_306_, lean_object* v_stop_307_, lean_object* v_b_308_, lean_object* v___y_309_, lean_object* v___y_310_, lean_object* v___y_311_, lean_object* v___y_312_, lean_object* v___y_313_){
_start:
{
size_t v_i_boxed_314_; size_t v_stop_boxed_315_; lean_object* v_res_316_; 
v_i_boxed_314_ = lean_unbox_usize(v_i_306_);
lean_dec(v_i_306_);
v_stop_boxed_315_ = lean_unbox_usize(v_stop_307_);
lean_dec(v_stop_307_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_LocalContext_foldlM___at___00Lean_instantiateLCtxMVars___at___00Lean_MVarId_instantiateGoalMVars_spec__0_spec__2_spec__3_spec__5_spec__7(v_auxDeclToFullName_304_, v_as_305_, v_i_boxed_314_, v_stop_boxed_315_, v_b_308_, v___y_309_, v___y_310_, v___y_311_, v___y_312_);
v_res_316_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_316_, 0, _res.v0);
}
lean_dec(v___y_312_);
lean_dec_ref(v___y_311_);
lean_dec(v___y_310_);
lean_dec_ref(v___y_309_);
lean_dec_ref(v_as_305_);
lean_dec(v_auxDeclToFullName_304_);
return v_res_316_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_LocalContext_foldlM___at___00Lean_instantiateLCtxMVars___at___00Lean_MVarId_instantiateGoalMVars_spec__0_spec__2_spec__3_spec__7___boxed(lean_object* v_auxDeclToFullName_317_, lean_object* v_x_318_, lean_object* v_x_319_, lean_object* v___y_320_, lean_object* v___y_321_, lean_object* v___y_322_, lean_object* v___y_323_, lean_object* v___y_324_){
_start:
{
lean_object* v_res_325_; 
{
struct lean_results_1 _res = l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_LocalContext_foldlM___at___00Lean_instantiateLCtxMVars___at___00Lean_MVarId_instantiateGoalMVars_spec__0_spec__2_spec__3_spec__7(v_auxDeclToFullName_317_, v_x_318_, v_x_319_, v___y_320_, v___y_321_, v___y_322_, v___y_323_);
v_res_325_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_325_, 0, _res.v0);
}
lean_dec(v___y_323_);
lean_dec_ref(v___y_322_);
lean_dec(v___y_321_);
lean_dec_ref(v___y_320_);
lean_dec_ref(v_x_318_);
lean_dec(v_auxDeclToFullName_317_);
return v_res_325_;
}
}
static lean_object* _init_l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_LocalContext_foldlM___at___00Lean_instantiateLCtxMVars___at___00Lean_MVarId_instantiateGoalMVars_spec__0_spec__2_spec__3_spec__5___closed__0(void){
_start:
{
lean_object* v___x_326_; 
v___x_326_ = l_Lean_instInhabitedPersistentArrayNode_default___redArg();
return v___x_326_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_LocalContext_foldlM___at___00Lean_instantiateLCtxMVars___at___00Lean_MVarId_instantiateGoalMVars_spec__0_spec__2_spec__3_spec__5(lean_object* v_auxDeclToFullName_327_, lean_object* v_x_328_, size_t v_x_329_, size_t v_x_330_, lean_object* v_x_331_, lean_object* v___y_332_, lean_object* v___y_333_, lean_object* v___y_334_, lean_object* v___y_335_){
_start:
{
if (lean_ptr_tag(v_x_328_) == 0)
{
lean_object* v_cs_337_; lean_object* v___x_338_; size_t v___x_339_; lean_object* v_j_340_; lean_object* v___x_341_; size_t v___x_342_; size_t v___x_343_; size_t v___x_344_; size_t v___x_345_; size_t v___x_346_; size_t v___x_347_; lean_object* v___y_348_; uint8_t v___y_349_; 
v_cs_337_ = lean_ctor_get(v_x_328_, 0);
v___x_338_ = lean_obj_once(&l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_LocalContext_foldlM___at___00Lean_instantiateLCtxMVars___at___00Lean_MVarId_instantiateGoalMVars_spec__0_spec__2_spec__3_spec__5___closed__0, &l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_LocalContext_foldlM___at___00Lean_instantiateLCtxMVars___at___00Lean_MVarId_instantiateGoalMVars_spec__0_spec__2_spec__3_spec__5___closed__0_once, _init_l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_LocalContext_foldlM___at___00Lean_instantiateLCtxMVars___at___00Lean_MVarId_instantiateGoalMVars_spec__0_spec__2_spec__3_spec__5___closed__0);
v___x_339_ = lean_usize_shift_right(v_x_329_, v_x_330_);
v_j_340_ = lean_usize_to_nat(v___x_339_);
v___x_341_ = lean_array_get_borrowed(v___x_338_, v_cs_337_, v_j_340_);
v___x_342_ = ((size_t)1ULL);
v___x_343_ = lean_usize_shift_left(v___x_342_, v_x_330_);
v___x_344_ = lean_usize_sub(v___x_343_, v___x_342_);
v___x_345_ = lean_usize_land(v_x_329_, v___x_344_);
v___x_346_ = ((size_t)5ULL);
v___x_347_ = lean_usize_sub(v_x_330_, v___x_346_);
{
struct lean_results_1 _res = l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_LocalContext_foldlM___at___00Lean_instantiateLCtxMVars___at___00Lean_MVarId_instantiateGoalMVars_spec__0_spec__2_spec__3_spec__5(v_auxDeclToFullName_327_, v___x_341_, v___x_345_, v___x_347_, v_x_331_, v___y_332_, v___y_333_, v___y_334_, v___y_335_);
v___y_348_ = _res.v0;
v___y_349_ = _res.v1;
}
if (v___y_349_ == 0)
{
lean_object* v___x_350_; lean_object* v___x_351_; lean_object* v___x_352_; uint8_t v___x_353_; 
v___x_350_ = lean_unsigned_to_nat(1u);
v___x_351_ = lean_nat_add(v_j_340_, v___x_350_);
lean_dec(v_j_340_);
v___x_352_ = lean_array_get_size(v_cs_337_);
v___x_353_ = lean_nat_dec_lt(v___x_351_, v___x_352_);
if (v___x_353_ == 0)
{
lean_dec(v___x_351_);
struct lean_results_1 _res = {v___y_348_, v___y_349_};
return _res;
}
else
{
size_t v___x_354_; size_t v___x_355_; 
v___x_354_ = lean_usize_of_nat(v___x_351_);
lean_dec(v___x_351_);
v___x_355_ = lean_usize_of_nat(v___x_352_);
return l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_LocalContext_foldlM___at___00Lean_instantiateLCtxMVars___at___00Lean_MVarId_instantiateGoalMVars_spec__0_spec__2_spec__3_spec__5_spec__7(v_auxDeclToFullName_327_, v_cs_337_, v___x_354_, v___x_355_, v___y_348_, v___y_332_, v___y_333_, v___y_334_, v___y_335_);
}
}
else
{
lean_dec(v_j_340_);
struct lean_results_1 _res = {v___y_348_, v___y_349_};
return _res;
}
}
else
{
lean_object* v_vs_358_; lean_object* v___x_359_; lean_object* v___x_360_; uint8_t v___x_361_; 
v_vs_358_ = lean_ctor_get(v_x_328_, 0);
v___x_359_ = lean_usize_to_nat(v_x_329_);
v___x_360_ = lean_array_get_size(v_vs_358_);
v___x_361_ = lean_nat_dec_lt(v___x_359_, v___x_360_);
if (v___x_361_ == 0)
{
uint8_t v_tag_362_; 
lean_dec(v___x_359_);
v_tag_362_ = 0;
struct lean_results_1 _res = {v_x_331_, v_tag_362_};
return _res;
}
else
{
size_t v___x_363_; size_t v___x_364_; 
v___x_363_ = lean_usize_of_nat(v___x_359_);
lean_dec(v___x_359_);
v___x_364_ = lean_usize_of_nat(v___x_360_);
return l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_foldlM___at___00Lean_LocalContext_foldlM___at___00Lean_instantiateLCtxMVars___at___00Lean_MVarId_instantiateGoalMVars_spec__0_spec__2_spec__3_spec__6(v_auxDeclToFullName_327_, v_vs_358_, v___x_363_, v___x_364_, v_x_331_, v___y_332_, v___y_333_, v___y_334_, v___y_335_);
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_LocalContext_foldlM___at___00Lean_instantiateLCtxMVars___at___00Lean_MVarId_instantiateGoalMVars_spec__0_spec__2_spec__3_spec__5___boxed(lean_object* v_auxDeclToFullName_367_, lean_object* v_x_368_, lean_object* v_x_369_, lean_object* v_x_370_, lean_object* v_x_371_, lean_object* v___y_372_, lean_object* v___y_373_, lean_object* v___y_374_, lean_object* v___y_375_, lean_object* v___y_376_){
_start:
{
size_t v_x_3451__boxed_377_; size_t v_x_3452__boxed_378_; lean_object* v_res_379_; 
v_x_3451__boxed_377_ = lean_unbox_usize(v_x_369_);
lean_dec(v_x_369_);
v_x_3452__boxed_378_ = lean_unbox_usize(v_x_370_);
lean_dec(v_x_370_);
{
struct lean_results_1 _res = l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_LocalContext_foldlM___at___00Lean_instantiateLCtxMVars___at___00Lean_MVarId_instantiateGoalMVars_spec__0_spec__2_spec__3_spec__5(v_auxDeclToFullName_367_, v_x_368_, v_x_3451__boxed_377_, v_x_3452__boxed_378_, v_x_371_, v___y_372_, v___y_373_, v___y_374_, v___y_375_);
v_res_379_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_379_, 0, _res.v0);
}
lean_dec(v___y_375_);
lean_dec_ref(v___y_374_);
lean_dec(v___y_373_);
lean_dec_ref(v___y_372_);
lean_dec_ref(v_x_368_);
lean_dec(v_auxDeclToFullName_367_);
return v_res_379_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_PersistentArray_foldlM___at___00Lean_LocalContext_foldlM___at___00Lean_instantiateLCtxMVars___at___00Lean_MVarId_instantiateGoalMVars_spec__0_spec__2_spec__3(lean_object* v_auxDeclToFullName_380_, lean_object* v_t_381_, lean_object* v_init_382_, lean_object* v_start_383_, lean_object* v___y_384_, lean_object* v___y_385_, lean_object* v___y_386_, lean_object* v___y_387_){
_start:
{
lean_object* v___x_389_; uint8_t v___x_390_; 
v___x_389_ = lean_unsigned_to_nat(0u);
v___x_390_ = lean_nat_dec_eq(v_start_383_, v___x_389_);
if (v___x_390_ == 0)
{
lean_object* v_root_391_; lean_object* v_tail_392_; size_t v_shift_393_; lean_object* v_tailOff_394_; uint8_t v___x_395_; 
v_root_391_ = lean_ctor_get(v_t_381_, 0);
v_tail_392_ = lean_ctor_get(v_t_381_, 1);
v_shift_393_ = lean_ctor_get_usize(v_t_381_, 4);
v_tailOff_394_ = lean_ctor_get(v_t_381_, 3);
v___x_395_ = lean_nat_dec_le(v_tailOff_394_, v_start_383_);
if (v___x_395_ == 0)
{
size_t v___x_396_; lean_object* v___y_397_; uint8_t v___y_398_; 
v___x_396_ = lean_usize_of_nat(v_start_383_);
{
struct lean_results_1 _res = l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_LocalContext_foldlM___at___00Lean_instantiateLCtxMVars___at___00Lean_MVarId_instantiateGoalMVars_spec__0_spec__2_spec__3_spec__5(v_auxDeclToFullName_380_, v_root_391_, v___x_396_, v_shift_393_, v_init_382_, v___y_384_, v___y_385_, v___y_386_, v___y_387_);
v___y_397_ = _res.v0;
v___y_398_ = _res.v1;
}
if (v___y_398_ == 0)
{
lean_object* v___x_399_; uint8_t v___x_400_; 
v___x_399_ = lean_array_get_size(v_tail_392_);
v___x_400_ = lean_nat_dec_lt(v___x_389_, v___x_399_);
if (v___x_400_ == 0)
{
struct lean_results_1 _res = {v___y_397_, v___y_398_};
return _res;
}
else
{
size_t v___x_401_; size_t v___x_402_; 
v___x_401_ = ((size_t)0ULL);
v___x_402_ = lean_usize_of_nat(v___x_399_);
return l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_foldlM___at___00Lean_LocalContext_foldlM___at___00Lean_instantiateLCtxMVars___at___00Lean_MVarId_instantiateGoalMVars_spec__0_spec__2_spec__3_spec__6(v_auxDeclToFullName_380_, v_tail_392_, v___x_401_, v___x_402_, v___y_397_, v___y_384_, v___y_385_, v___y_386_, v___y_387_);
}
}
else
{
struct lean_results_1 _res = {v___y_397_, v___y_398_};
return _res;
}
}
else
{
lean_object* v___x_405_; lean_object* v___x_406_; uint8_t v___x_407_; 
v___x_405_ = lean_nat_sub(v_start_383_, v_tailOff_394_);
v___x_406_ = lean_array_get_size(v_tail_392_);
v___x_407_ = lean_nat_dec_lt(v___x_405_, v___x_406_);
if (v___x_407_ == 0)
{
uint8_t v_tag_408_; 
lean_dec(v___x_405_);
v_tag_408_ = 0;
struct lean_results_1 _res = {v_init_382_, v_tag_408_};
return _res;
}
else
{
size_t v___x_409_; size_t v___x_410_; 
v___x_409_ = lean_usize_of_nat(v___x_405_);
lean_dec(v___x_405_);
v___x_410_ = lean_usize_of_nat(v___x_406_);
return l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_foldlM___at___00Lean_LocalContext_foldlM___at___00Lean_instantiateLCtxMVars___at___00Lean_MVarId_instantiateGoalMVars_spec__0_spec__2_spec__3_spec__6(v_auxDeclToFullName_380_, v_tail_392_, v___x_409_, v___x_410_, v_init_382_, v___y_384_, v___y_385_, v___y_386_, v___y_387_);
}
}
}
else
{
lean_object* v_root_413_; lean_object* v_tail_414_; lean_object* v___y_415_; uint8_t v___y_416_; 
v_root_413_ = lean_ctor_get(v_t_381_, 0);
v_tail_414_ = lean_ctor_get(v_t_381_, 1);
{
struct lean_results_1 _res = l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_LocalContext_foldlM___at___00Lean_instantiateLCtxMVars___at___00Lean_MVarId_instantiateGoalMVars_spec__0_spec__2_spec__3_spec__7(v_auxDeclToFullName_380_, v_root_413_, v_init_382_, v___y_384_, v___y_385_, v___y_386_, v___y_387_);
v___y_415_ = _res.v0;
v___y_416_ = _res.v1;
}
if (v___y_416_ == 0)
{
lean_object* v___x_417_; uint8_t v___x_418_; 
v___x_417_ = lean_array_get_size(v_tail_414_);
v___x_418_ = lean_nat_dec_lt(v___x_389_, v___x_417_);
if (v___x_418_ == 0)
{
struct lean_results_1 _res = {v___y_415_, v___y_416_};
return _res;
}
else
{
size_t v___x_419_; size_t v___x_420_; 
v___x_419_ = ((size_t)0ULL);
v___x_420_ = lean_usize_of_nat(v___x_417_);
return l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_foldlM___at___00Lean_LocalContext_foldlM___at___00Lean_instantiateLCtxMVars___at___00Lean_MVarId_instantiateGoalMVars_spec__0_spec__2_spec__3_spec__6(v_auxDeclToFullName_380_, v_tail_414_, v___x_419_, v___x_420_, v___y_415_, v___y_384_, v___y_385_, v___y_386_, v___y_387_);
}
}
else
{
struct lean_results_1 _res = {v___y_415_, v___y_416_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_foldlM___at___00Lean_LocalContext_foldlM___at___00Lean_instantiateLCtxMVars___at___00Lean_MVarId_instantiateGoalMVars_spec__0_spec__2_spec__3___boxed(lean_object* v_auxDeclToFullName_423_, lean_object* v_t_424_, lean_object* v_init_425_, lean_object* v_start_426_, lean_object* v___y_427_, lean_object* v___y_428_, lean_object* v___y_429_, lean_object* v___y_430_, lean_object* v___y_431_){
_start:
{
lean_object* v_res_432_; 
{
struct lean_results_1 _res = l_Lean_PersistentArray_foldlM___at___00Lean_LocalContext_foldlM___at___00Lean_instantiateLCtxMVars___at___00Lean_MVarId_instantiateGoalMVars_spec__0_spec__2_spec__3(v_auxDeclToFullName_423_, v_t_424_, v_init_425_, v_start_426_, v___y_427_, v___y_428_, v___y_429_, v___y_430_);
v_res_432_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_432_, 0, _res.v0);
}
lean_dec(v___y_430_);
lean_dec_ref(v___y_429_);
lean_dec(v___y_428_);
lean_dec_ref(v___y_427_);
lean_dec(v_start_426_);
lean_dec_ref(v_t_424_);
lean_dec(v_auxDeclToFullName_423_);
return v_res_432_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_LocalContext_foldlM___at___00Lean_instantiateLCtxMVars___at___00Lean_MVarId_instantiateGoalMVars_spec__0_spec__2(lean_object* v_auxDeclToFullName_433_, lean_object* v_lctx_434_, lean_object* v_init_435_, lean_object* v_start_436_, lean_object* v___y_437_, lean_object* v___y_438_, lean_object* v___y_439_, lean_object* v___y_440_){
_start:
{
lean_object* v_decls_442_; 
v_decls_442_ = lean_ctor_get(v_lctx_434_, 1);
return l_Lean_PersistentArray_foldlM___at___00Lean_LocalContext_foldlM___at___00Lean_instantiateLCtxMVars___at___00Lean_MVarId_instantiateGoalMVars_spec__0_spec__2_spec__3(v_auxDeclToFullName_433_, v_decls_442_, v_init_435_, v_start_436_, v___y_437_, v___y_438_, v___y_439_, v___y_440_);
}
}
LEAN_EXPORT lean_object* l_Lean_LocalContext_foldlM___at___00Lean_instantiateLCtxMVars___at___00Lean_MVarId_instantiateGoalMVars_spec__0_spec__2___boxed(lean_object* v_auxDeclToFullName_445_, lean_object* v_lctx_446_, lean_object* v_init_447_, lean_object* v_start_448_, lean_object* v___y_449_, lean_object* v___y_450_, lean_object* v___y_451_, lean_object* v___y_452_, lean_object* v___y_453_){
_start:
{
lean_object* v_res_454_; 
{
struct lean_results_1 _res = l_Lean_LocalContext_foldlM___at___00Lean_instantiateLCtxMVars___at___00Lean_MVarId_instantiateGoalMVars_spec__0_spec__2(v_auxDeclToFullName_445_, v_lctx_446_, v_init_447_, v_start_448_, v___y_449_, v___y_450_, v___y_451_, v___y_452_);
v_res_454_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_454_, 0, _res.v0);
}
lean_dec(v___y_452_);
lean_dec_ref(v___y_451_);
lean_dec(v___y_450_);
lean_dec_ref(v___y_449_);
lean_dec(v_start_448_);
lean_dec_ref(v_lctx_446_);
lean_dec(v_auxDeclToFullName_445_);
return v_res_454_;
}
}
static lean_object* _init_l_Lean_instantiateLCtxMVars___at___00Lean_MVarId_instantiateGoalMVars_spec__0___closed__0(void){
_start:
{
lean_object* v___x_455_; 
v___x_455_ = l_Lean_PersistentHashMap_mkEmptyEntriesArray___redArg();
return v___x_455_;
}
}
static lean_object* _init_l_Lean_instantiateLCtxMVars___at___00Lean_MVarId_instantiateGoalMVars_spec__0___closed__1(void){
_start:
{
lean_object* v___x_456_; lean_object* v___x_457_; 
v___x_456_ = lean_obj_once(&l_Lean_instantiateLCtxMVars___at___00Lean_MVarId_instantiateGoalMVars_spec__0___closed__0, &l_Lean_instantiateLCtxMVars___at___00Lean_MVarId_instantiateGoalMVars_spec__0___closed__0_once, _init_l_Lean_instantiateLCtxMVars___at___00Lean_MVarId_instantiateGoalMVars_spec__0___closed__0);
v___x_457_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_457_, 0, v___x_456_);
return v___x_457_;
}
}
static lean_object* _init_l_Lean_instantiateLCtxMVars___at___00Lean_MVarId_instantiateGoalMVars_spec__0___closed__2(void){
_start:
{
lean_object* v___x_458_; lean_object* v___x_459_; lean_object* v___x_460_; 
v___x_458_ = lean_unsigned_to_nat(32u);
v___x_459_ = lean_mk_empty_array_with_capacity(v___x_458_);
v___x_460_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_460_, 0, v___x_459_);
return v___x_460_;
}
}
static lean_object* _init_l_Lean_instantiateLCtxMVars___at___00Lean_MVarId_instantiateGoalMVars_spec__0___closed__3(void){
_start:
{
size_t v___x_461_; lean_object* v___x_462_; lean_object* v___x_463_; lean_object* v___x_464_; lean_object* v___x_465_; lean_object* v___x_466_; 
v___x_461_ = ((size_t)5ULL);
v___x_462_ = lean_unsigned_to_nat(0u);
v___x_463_ = lean_unsigned_to_nat(32u);
v___x_464_ = lean_mk_empty_array_with_capacity(v___x_463_);
v___x_465_ = lean_obj_once(&l_Lean_instantiateLCtxMVars___at___00Lean_MVarId_instantiateGoalMVars_spec__0___closed__2, &l_Lean_instantiateLCtxMVars___at___00Lean_MVarId_instantiateGoalMVars_spec__0___closed__2_once, _init_l_Lean_instantiateLCtxMVars___at___00Lean_MVarId_instantiateGoalMVars_spec__0___closed__2);
v___x_466_ = lean_alloc_ctor(0, 4, sizeof(size_t)*1);
lean_ctor_set(v___x_466_, 0, v___x_465_);
lean_ctor_set(v___x_466_, 1, v___x_464_);
lean_ctor_set(v___x_466_, 2, v___x_462_);
lean_ctor_set(v___x_466_, 3, v___x_462_);
lean_ctor_set_usize(v___x_466_, 4, v___x_461_);
return v___x_466_;
}
}
static lean_object* _init_l_Lean_instantiateLCtxMVars___at___00Lean_MVarId_instantiateGoalMVars_spec__0___closed__4(void){
_start:
{
lean_object* v___x_467_; lean_object* v___x_468_; lean_object* v___x_469_; lean_object* v___x_470_; 
v___x_467_ = lean_box(1);
v___x_468_ = lean_obj_once(&l_Lean_instantiateLCtxMVars___at___00Lean_MVarId_instantiateGoalMVars_spec__0___closed__3, &l_Lean_instantiateLCtxMVars___at___00Lean_MVarId_instantiateGoalMVars_spec__0___closed__3_once, _init_l_Lean_instantiateLCtxMVars___at___00Lean_MVarId_instantiateGoalMVars_spec__0___closed__3);
v___x_469_ = lean_obj_once(&l_Lean_instantiateLCtxMVars___at___00Lean_MVarId_instantiateGoalMVars_spec__0___closed__1, &l_Lean_instantiateLCtxMVars___at___00Lean_MVarId_instantiateGoalMVars_spec__0___closed__1_once, _init_l_Lean_instantiateLCtxMVars___at___00Lean_MVarId_instantiateGoalMVars_spec__0___closed__1);
v___x_470_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_470_, 0, v___x_469_);
lean_ctor_set(v___x_470_, 1, v___x_468_);
lean_ctor_set(v___x_470_, 2, v___x_467_);
return v___x_470_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_instantiateLCtxMVars___at___00Lean_MVarId_instantiateGoalMVars_spec__0(lean_object* v_lctx_471_, lean_object* v___y_472_, lean_object* v___y_473_, lean_object* v___y_474_, lean_object* v___y_475_){
_start:
{
lean_object* v_auxDeclToFullName_477_; lean_object* v___x_478_; lean_object* v___x_479_; 
v_auxDeclToFullName_477_ = lean_ctor_get(v_lctx_471_, 2);
v___x_478_ = lean_unsigned_to_nat(0u);
v___x_479_ = lean_obj_once(&l_Lean_instantiateLCtxMVars___at___00Lean_MVarId_instantiateGoalMVars_spec__0___closed__4, &l_Lean_instantiateLCtxMVars___at___00Lean_MVarId_instantiateGoalMVars_spec__0___closed__4_once, _init_l_Lean_instantiateLCtxMVars___at___00Lean_MVarId_instantiateGoalMVars_spec__0___closed__4);
return l_Lean_LocalContext_foldlM___at___00Lean_instantiateLCtxMVars___at___00Lean_MVarId_instantiateGoalMVars_spec__0_spec__2(v_auxDeclToFullName_477_, v_lctx_471_, v___x_479_, v___x_478_, v___y_472_, v___y_473_, v___y_474_, v___y_475_);
}
}
LEAN_EXPORT lean_object* l_Lean_instantiateLCtxMVars___at___00Lean_MVarId_instantiateGoalMVars_spec__0___boxed(lean_object* v_lctx_482_, lean_object* v___y_483_, lean_object* v___y_484_, lean_object* v___y_485_, lean_object* v___y_486_, lean_object* v___y_487_){
_start:
{
lean_object* v_res_488_; 
{
struct lean_results_1 _res = l_Lean_instantiateLCtxMVars___at___00Lean_MVarId_instantiateGoalMVars_spec__0(v_lctx_482_, v___y_483_, v___y_484_, v___y_485_, v___y_486_);
v_res_488_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_488_, 0, _res.v0);
}
lean_dec(v___y_486_);
lean_dec_ref(v___y_485_);
lean_dec(v___y_484_);
lean_dec_ref(v___y_483_);
lean_dec_ref(v_lctx_482_);
return v_res_488_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_instantiateGoalMVars_spec__1_spec__4_spec__6_spec__10_spec__12___redArg(lean_object* v_x_489_, lean_object* v_x_490_, lean_object* v_x_491_, lean_object* v_x_492_){
_start:
{
lean_object* v_ks_493_; lean_object* v_vs_494_; lean_object* v___x_496_; uint8_t v_isShared_497_; uint8_t v_isSharedCheck_518_; 
v_ks_493_ = lean_ctor_get(v_x_489_, 0);
v_vs_494_ = lean_ctor_get(v_x_489_, 1);
v_isSharedCheck_518_ = !lean_is_exclusive(v_x_489_);
if (v_isSharedCheck_518_ == 0)
{
v___x_496_ = v_x_489_;
v_isShared_497_ = v_isSharedCheck_518_;
goto v_resetjp_495_;
}
else
{
lean_inc(v_vs_494_);
lean_inc(v_ks_493_);
lean_dec(v_x_489_);
v___x_496_ = lean_box(0);
v_isShared_497_ = v_isSharedCheck_518_;
goto v_resetjp_495_;
}
v_resetjp_495_:
{
lean_object* v___x_498_; uint8_t v___x_499_; 
v___x_498_ = lean_array_get_size(v_ks_493_);
v___x_499_ = lean_nat_dec_lt(v_x_490_, v___x_498_);
if (v___x_499_ == 0)
{
lean_object* v___x_500_; lean_object* v___x_501_; lean_object* v___x_503_; 
lean_dec(v_x_490_);
v___x_500_ = lean_array_push(v_ks_493_, v_x_491_);
v___x_501_ = lean_array_push(v_vs_494_, v_x_492_);
if (v_isShared_497_ == 0)
{
lean_ctor_set(v___x_496_, 1, v___x_501_);
lean_ctor_set(v___x_496_, 0, v___x_500_);
v___x_503_ = v___x_496_;
goto v_reusejp_502_;
}
else
{
lean_object* v_reuseFailAlloc_504_; 
v_reuseFailAlloc_504_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_504_, 0, v___x_500_);
lean_ctor_set(v_reuseFailAlloc_504_, 1, v___x_501_);
v___x_503_ = v_reuseFailAlloc_504_;
goto v_reusejp_502_;
}
v_reusejp_502_:
{
return v___x_503_;
}
}
else
{
lean_object* v_k_x27_505_; uint8_t v___x_506_; 
v_k_x27_505_ = lean_array_fget_borrowed(v_ks_493_, v_x_490_);
v___x_506_ = l_Lean_instBEqMVarId_beq(v_x_491_, v_k_x27_505_);
if (v___x_506_ == 0)
{
lean_object* v___x_508_; 
if (v_isShared_497_ == 0)
{
v___x_508_ = v___x_496_;
goto v_reusejp_507_;
}
else
{
lean_object* v_reuseFailAlloc_512_; 
v_reuseFailAlloc_512_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_512_, 0, v_ks_493_);
lean_ctor_set(v_reuseFailAlloc_512_, 1, v_vs_494_);
v___x_508_ = v_reuseFailAlloc_512_;
goto v_reusejp_507_;
}
v_reusejp_507_:
{
lean_object* v___x_509_; lean_object* v___x_510_; 
v___x_509_ = lean_unsigned_to_nat(1u);
v___x_510_ = lean_nat_add(v_x_490_, v___x_509_);
lean_dec(v_x_490_);
v_x_489_ = v___x_508_;
v_x_490_ = v___x_510_;
goto _start;
}
}
else
{
lean_object* v___x_513_; lean_object* v___x_514_; lean_object* v___x_516_; 
v___x_513_ = lean_array_fset(v_ks_493_, v_x_490_, v_x_491_);
v___x_514_ = lean_array_fset(v_vs_494_, v_x_490_, v_x_492_);
lean_dec(v_x_490_);
if (v_isShared_497_ == 0)
{
lean_ctor_set(v___x_496_, 1, v___x_514_);
lean_ctor_set(v___x_496_, 0, v___x_513_);
v___x_516_ = v___x_496_;
goto v_reusejp_515_;
}
else
{
lean_object* v_reuseFailAlloc_517_; 
v_reuseFailAlloc_517_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_517_, 0, v___x_513_);
lean_ctor_set(v_reuseFailAlloc_517_, 1, v___x_514_);
v___x_516_ = v_reuseFailAlloc_517_;
goto v_reusejp_515_;
}
v_reusejp_515_:
{
return v___x_516_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_instantiateGoalMVars_spec__1_spec__4_spec__6_spec__10___redArg(lean_object* v_n_519_, lean_object* v_k_520_, lean_object* v_v_521_){
_start:
{
lean_object* v___x_522_; lean_object* v___x_523_; 
v___x_522_ = lean_unsigned_to_nat(0u);
v___x_523_ = l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_instantiateGoalMVars_spec__1_spec__4_spec__6_spec__10_spec__12___redArg(v_n_519_, v___x_522_, v_k_520_, v_v_521_);
return v___x_523_;
}
}
static lean_object* _init_l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_instantiateGoalMVars_spec__1_spec__4_spec__6___redArg___closed__0(void){
_start:
{
lean_object* v___x_524_; 
v___x_524_ = l_Lean_PersistentHashMap_mkEmptyEntries___redArg();
return v___x_524_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_instantiateGoalMVars_spec__1_spec__4_spec__6___redArg(lean_object* v_x_525_, size_t v_x_526_, size_t v_x_527_, lean_object* v_x_528_, lean_object* v_x_529_){
_start:
{
if (lean_ptr_tag(v_x_525_) == 0)
{
lean_object* v_es_530_; size_t v___x_531_; size_t v___x_532_; lean_object* v_j_533_; lean_object* v___x_534_; uint8_t v___x_535_; 
v_es_530_ = lean_ctor_get(v_x_525_, 0);
v___x_531_ = ((size_t)31ULL);
v___x_532_ = lean_usize_land(v_x_526_, v___x_531_);
v_j_533_ = lean_usize_to_nat(v___x_532_);
v___x_534_ = lean_array_get_size(v_es_530_);
v___x_535_ = lean_nat_dec_lt(v_j_533_, v___x_534_);
if (v___x_535_ == 0)
{
lean_dec(v_j_533_);
lean_dec(v_x_529_);
lean_dec(v_x_528_);
return v_x_525_;
}
else
{
lean_object* v___x_537_; uint8_t v_isShared_538_; uint8_t v_isSharedCheck_575_; 
lean_inc_ref(v_es_530_);
v_isSharedCheck_575_ = !lean_is_exclusive(v_x_525_);
if (v_isSharedCheck_575_ == 0)
{
lean_object* v_unused_576_; 
v_unused_576_ = lean_ctor_get(v_x_525_, 0);
lean_dec(v_unused_576_);
v___x_537_ = v_x_525_;
v_isShared_538_ = v_isSharedCheck_575_;
goto v_resetjp_536_;
}
else
{
lean_dec(v_x_525_);
v___x_537_ = lean_box(0);
v_isShared_538_ = v_isSharedCheck_575_;
goto v_resetjp_536_;
}
v_resetjp_536_:
{
lean_object* v_xs_539_; lean_object* v_v_540_; lean_object* v___x_541_; lean_object* v_xs_x27_542_; lean_object* v___y_544_; 
v_xs_539_ = lean_ensure_exclusive_array(v_es_530_);
v_v_540_ = lean_array_fget_borrowed(v_xs_539_, v_j_533_);
v___x_541_ = lean_box(0);
v_xs_x27_542_ = lean_array_fset_exclusive_no_dec(v_xs_539_, v_j_533_, v___x_541_);
switch(lean_obj_tag(v_v_540_))
{
case 0:
{
lean_object* v_key_549_; lean_object* v_val_550_; lean_object* v___x_552_; uint8_t v_isShared_553_; uint8_t v_isSharedCheck_560_; 
v_key_549_ = lean_ctor_get(v_v_540_, 0);
v_val_550_ = lean_ctor_get(v_v_540_, 1);
v_isSharedCheck_560_ = !lean_is_exclusive(v_v_540_);
if (v_isSharedCheck_560_ == 0)
{
v___x_552_ = v_v_540_;
v_isShared_553_ = v_isSharedCheck_560_;
goto v_resetjp_551_;
}
else
{
lean_inc(v_val_550_);
lean_inc(v_key_549_);
lean_dec(v_v_540_);
v___x_552_ = lean_box(0);
v_isShared_553_ = v_isSharedCheck_560_;
goto v_resetjp_551_;
}
v_resetjp_551_:
{
uint8_t v___x_554_; 
v___x_554_ = l_Lean_instBEqMVarId_beq(v_x_528_, v_key_549_);
if (v___x_554_ == 0)
{
lean_object* v___x_555_; lean_object* v___x_556_; 
lean_del_object(v___x_552_);
v___x_555_ = l_Lean_PersistentHashMap_mkCollisionNode___redArg(v_key_549_, v_val_550_, v_x_528_, v_x_529_);
v___x_556_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_556_, 0, v___x_555_);
v___y_544_ = v___x_556_;
goto v___jp_543_;
}
else
{
lean_object* v___x_558_; 
lean_dec(v_val_550_);
lean_dec(v_key_549_);
if (v_isShared_553_ == 0)
{
lean_ctor_set(v___x_552_, 1, v_x_529_);
lean_ctor_set(v___x_552_, 0, v_x_528_);
v___x_558_ = v___x_552_;
goto v_reusejp_557_;
}
else
{
lean_object* v_reuseFailAlloc_559_; 
v_reuseFailAlloc_559_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_559_, 0, v_x_528_);
lean_ctor_set(v_reuseFailAlloc_559_, 1, v_x_529_);
v___x_558_ = v_reuseFailAlloc_559_;
goto v_reusejp_557_;
}
v_reusejp_557_:
{
v___y_544_ = v___x_558_;
goto v___jp_543_;
}
}
}
}
case 1:
{
lean_object* v_node_561_; lean_object* v___x_563_; uint8_t v_isShared_564_; uint8_t v_isSharedCheck_573_; 
v_node_561_ = lean_ctor_get(v_v_540_, 0);
v_isSharedCheck_573_ = !lean_is_exclusive(v_v_540_);
if (v_isSharedCheck_573_ == 0)
{
v___x_563_ = v_v_540_;
v_isShared_564_ = v_isSharedCheck_573_;
goto v_resetjp_562_;
}
else
{
lean_inc(v_node_561_);
lean_dec(v_v_540_);
v___x_563_ = lean_box(0);
v_isShared_564_ = v_isSharedCheck_573_;
goto v_resetjp_562_;
}
v_resetjp_562_:
{
size_t v___x_565_; size_t v___x_566_; size_t v___x_567_; size_t v___x_568_; lean_object* v___x_569_; lean_object* v___x_571_; 
v___x_565_ = ((size_t)5ULL);
v___x_566_ = lean_usize_shift_right(v_x_526_, v___x_565_);
v___x_567_ = ((size_t)1ULL);
v___x_568_ = lean_usize_add(v_x_527_, v___x_567_);
v___x_569_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_instantiateGoalMVars_spec__1_spec__4_spec__6___redArg(v_node_561_, v___x_566_, v___x_568_, v_x_528_, v_x_529_);
if (v_isShared_564_ == 0)
{
lean_ctor_set(v___x_563_, 0, v___x_569_);
v___x_571_ = v___x_563_;
goto v_reusejp_570_;
}
else
{
lean_object* v_reuseFailAlloc_572_; 
v_reuseFailAlloc_572_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_572_, 0, v___x_569_);
v___x_571_ = v_reuseFailAlloc_572_;
goto v_reusejp_570_;
}
v_reusejp_570_:
{
v___y_544_ = v___x_571_;
goto v___jp_543_;
}
}
}
case 2:
{
lean_object* v___x_574_; 
v___x_574_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_574_, 0, v_x_528_);
lean_ctor_set(v___x_574_, 1, v_x_529_);
v___y_544_ = v___x_574_;
goto v___jp_543_;
}
default: LEAN_UNREACHABLE();
}
v___jp_543_:
{
lean_object* v___x_545_; lean_object* v___x_547_; 
v___x_545_ = lean_array_fset(v_xs_x27_542_, v_j_533_, v___y_544_);
lean_dec(v_j_533_);
if (v_isShared_538_ == 0)
{
lean_ctor_set(v___x_537_, 0, v___x_545_);
v___x_547_ = v___x_537_;
goto v_reusejp_546_;
}
else
{
lean_object* v_reuseFailAlloc_548_; 
v_reuseFailAlloc_548_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_548_, 0, v___x_545_);
v___x_547_ = v_reuseFailAlloc_548_;
goto v_reusejp_546_;
}
v_reusejp_546_:
{
return v___x_547_;
}
}
}
}
}
else
{
lean_object* v_ks_577_; lean_object* v_vs_578_; lean_object* v___x_580_; uint8_t v_isShared_581_; uint8_t v_isSharedCheck_596_; 
v_ks_577_ = lean_ctor_get(v_x_525_, 0);
v_vs_578_ = lean_ctor_get(v_x_525_, 1);
v_isSharedCheck_596_ = !lean_is_exclusive(v_x_525_);
if (v_isSharedCheck_596_ == 0)
{
v___x_580_ = v_x_525_;
v_isShared_581_ = v_isSharedCheck_596_;
goto v_resetjp_579_;
}
else
{
lean_inc(v_vs_578_);
lean_inc(v_ks_577_);
lean_dec(v_x_525_);
v___x_580_ = lean_box(0);
v_isShared_581_ = v_isSharedCheck_596_;
goto v_resetjp_579_;
}
v_resetjp_579_:
{
lean_object* v___x_583_; 
if (v_isShared_581_ == 0)
{
v___x_583_ = v___x_580_;
goto v_reusejp_582_;
}
else
{
lean_object* v_reuseFailAlloc_595_; 
v_reuseFailAlloc_595_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_595_, 0, v_ks_577_);
lean_ctor_set(v_reuseFailAlloc_595_, 1, v_vs_578_);
v___x_583_ = v_reuseFailAlloc_595_;
goto v_reusejp_582_;
}
v_reusejp_582_:
{
lean_object* v_newNode_584_; size_t v___x_585_; uint8_t v___x_586_; 
v_newNode_584_ = l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_instantiateGoalMVars_spec__1_spec__4_spec__6_spec__10___redArg(v___x_583_, v_x_528_, v_x_529_);
v___x_585_ = ((size_t)7ULL);
v___x_586_ = lean_usize_dec_le(v___x_585_, v_x_527_);
if (v___x_586_ == 0)
{
lean_object* v___x_587_; lean_object* v___x_588_; uint8_t v___x_589_; 
v___x_587_ = l_Lean_PersistentHashMap_getCollisionNodeSize___redArg(v_newNode_584_);
v___x_588_ = lean_unsigned_to_nat(4u);
v___x_589_ = lean_nat_dec_lt(v___x_587_, v___x_588_);
lean_dec(v___x_587_);
if (v___x_589_ == 0)
{
lean_object* v_ks_590_; lean_object* v_vs_591_; lean_object* v___x_592_; lean_object* v___x_593_; lean_object* v___x_594_; 
v_ks_590_ = lean_ctor_get(v_newNode_584_, 0);
lean_inc_ref(v_ks_590_);
v_vs_591_ = lean_ctor_get(v_newNode_584_, 1);
lean_inc_ref(v_vs_591_);
lean_dec_ref(v_newNode_584_);
v___x_592_ = lean_unsigned_to_nat(0u);
v___x_593_ = lean_obj_once(&l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_instantiateGoalMVars_spec__1_spec__4_spec__6___redArg___closed__0, &l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_instantiateGoalMVars_spec__1_spec__4_spec__6___redArg___closed__0_once, _init_l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_instantiateGoalMVars_spec__1_spec__4_spec__6___redArg___closed__0);
v___x_594_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_instantiateGoalMVars_spec__1_spec__4_spec__6_spec__11___redArg(v_x_527_, v_ks_590_, v_vs_591_, v___x_592_, v___x_593_);
lean_dec_ref(v_vs_591_);
lean_dec_ref(v_ks_590_);
return v___x_594_;
}
else
{
return v_newNode_584_;
}
}
else
{
return v_newNode_584_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_instantiateGoalMVars_spec__1_spec__4_spec__6_spec__11___redArg(size_t v_depth_597_, lean_object* v_keys_598_, lean_object* v_vals_599_, lean_object* v_i_600_, lean_object* v_entries_601_){
_start:
{
lean_object* v___x_602_; uint8_t v___x_603_; 
v___x_602_ = lean_array_get_size(v_keys_598_);
v___x_603_ = lean_nat_dec_lt(v_i_600_, v___x_602_);
if (v___x_603_ == 0)
{
lean_dec(v_i_600_);
return v_entries_601_;
}
else
{
lean_object* v_k_604_; lean_object* v_v_605_; uint64_t v___x_606_; size_t v_h_607_; size_t v___x_608_; lean_object* v___x_609_; size_t v___x_610_; size_t v___x_611_; size_t v___x_612_; size_t v_h_613_; lean_object* v___x_614_; lean_object* v___x_615_; 
v_k_604_ = lean_array_fget_borrowed(v_keys_598_, v_i_600_);
v_v_605_ = lean_array_fget_borrowed(v_vals_599_, v_i_600_);
v___x_606_ = l_Lean_instHashableMVarId_hash(v_k_604_);
v_h_607_ = lean_uint64_to_usize(v___x_606_);
v___x_608_ = ((size_t)5ULL);
v___x_609_ = lean_unsigned_to_nat(1u);
v___x_610_ = ((size_t)1ULL);
v___x_611_ = lean_usize_sub(v_depth_597_, v___x_610_);
v___x_612_ = lean_usize_mul(v___x_608_, v___x_611_);
v_h_613_ = lean_usize_shift_right(v_h_607_, v___x_612_);
v___x_614_ = lean_nat_add(v_i_600_, v___x_609_);
lean_dec(v_i_600_);
lean_inc(v_v_605_);
lean_inc(v_k_604_);
v___x_615_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_instantiateGoalMVars_spec__1_spec__4_spec__6___redArg(v_entries_601_, v_h_613_, v_depth_597_, v_k_604_, v_v_605_);
v_i_600_ = v___x_614_;
v_entries_601_ = v___x_615_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_instantiateGoalMVars_spec__1_spec__4_spec__6_spec__11___redArg___boxed(lean_object* v_depth_617_, lean_object* v_keys_618_, lean_object* v_vals_619_, lean_object* v_i_620_, lean_object* v_entries_621_){
_start:
{
size_t v_depth_boxed_622_; lean_object* v_res_623_; 
v_depth_boxed_622_ = lean_unbox_usize(v_depth_617_);
lean_dec(v_depth_617_);
v_res_623_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_instantiateGoalMVars_spec__1_spec__4_spec__6_spec__11___redArg(v_depth_boxed_622_, v_keys_618_, v_vals_619_, v_i_620_, v_entries_621_);
lean_dec_ref(v_vals_619_);
lean_dec_ref(v_keys_618_);
return v_res_623_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_instantiateGoalMVars_spec__1_spec__4_spec__6___redArg___boxed(lean_object* v_x_624_, lean_object* v_x_625_, lean_object* v_x_626_, lean_object* v_x_627_, lean_object* v_x_628_){
_start:
{
size_t v_x_3791__boxed_629_; size_t v_x_3792__boxed_630_; lean_object* v_res_631_; 
v_x_3791__boxed_629_ = lean_unbox_usize(v_x_625_);
lean_dec(v_x_625_);
v_x_3792__boxed_630_ = lean_unbox_usize(v_x_626_);
lean_dec(v_x_626_);
v_res_631_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_instantiateGoalMVars_spec__1_spec__4_spec__6___redArg(v_x_624_, v_x_3791__boxed_629_, v_x_3792__boxed_630_, v_x_627_, v_x_628_);
return v_res_631_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_instantiateGoalMVars_spec__1_spec__4___redArg(lean_object* v_x_632_, lean_object* v_x_633_, lean_object* v_x_634_){
_start:
{
uint64_t v___x_635_; size_t v___x_636_; size_t v___x_637_; lean_object* v___x_638_; 
v___x_635_ = l_Lean_instHashableMVarId_hash(v_x_633_);
v___x_636_ = lean_uint64_to_usize(v___x_635_);
v___x_637_ = ((size_t)1ULL);
v___x_638_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_instantiateGoalMVars_spec__1_spec__4_spec__6___redArg(v_x_632_, v___x_636_, v___x_637_, v_x_633_, v_x_634_);
return v___x_638_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_assign___at___00Lean_MVarId_instantiateGoalMVars_spec__1___redArg(lean_object* v_mvarId_639_, lean_object* v_val_640_, lean_object* v___y_641_){
_start:
{
lean_object* v___x_643_; lean_object* v_mctx_644_; lean_object* v_cache_645_; lean_object* v_zetaDeltaFVarIds_646_; lean_object* v_postponed_647_; lean_object* v_diag_648_; lean_object* v___x_650_; uint8_t v_isShared_651_; uint8_t v_isSharedCheck_677_; 
v___x_643_ = lean_st_ref_take(v___y_641_);
v_mctx_644_ = lean_ctor_get(v___x_643_, 0);
v_cache_645_ = lean_ctor_get(v___x_643_, 1);
v_zetaDeltaFVarIds_646_ = lean_ctor_get(v___x_643_, 2);
v_postponed_647_ = lean_ctor_get(v___x_643_, 3);
v_diag_648_ = lean_ctor_get(v___x_643_, 4);
v_isSharedCheck_677_ = !lean_is_exclusive(v___x_643_);
if (v_isSharedCheck_677_ == 0)
{
v___x_650_ = v___x_643_;
v_isShared_651_ = v_isSharedCheck_677_;
goto v_resetjp_649_;
}
else
{
lean_inc(v_diag_648_);
lean_inc(v_postponed_647_);
lean_inc(v_zetaDeltaFVarIds_646_);
lean_inc(v_cache_645_);
lean_inc(v_mctx_644_);
lean_dec(v___x_643_);
v___x_650_ = lean_box(0);
v_isShared_651_ = v_isSharedCheck_677_;
goto v_resetjp_649_;
}
v_resetjp_649_:
{
lean_object* v_depth_652_; lean_object* v_levelAssignDepth_653_; lean_object* v_lmvarCounter_654_; lean_object* v_mvarCounter_655_; lean_object* v_lDecls_656_; lean_object* v_decls_657_; lean_object* v_userNames_658_; lean_object* v_lAssignment_659_; lean_object* v_eAssignment_660_; lean_object* v_dAssignment_661_; lean_object* v_instanceTypedMVars_662_; lean_object* v___x_664_; uint8_t v_isShared_665_; uint8_t v_isSharedCheck_676_; 
v_depth_652_ = lean_ctor_get(v_mctx_644_, 0);
v_levelAssignDepth_653_ = lean_ctor_get(v_mctx_644_, 1);
v_lmvarCounter_654_ = lean_ctor_get(v_mctx_644_, 2);
v_mvarCounter_655_ = lean_ctor_get(v_mctx_644_, 3);
v_lDecls_656_ = lean_ctor_get(v_mctx_644_, 4);
v_decls_657_ = lean_ctor_get(v_mctx_644_, 5);
v_userNames_658_ = lean_ctor_get(v_mctx_644_, 6);
v_lAssignment_659_ = lean_ctor_get(v_mctx_644_, 7);
v_eAssignment_660_ = lean_ctor_get(v_mctx_644_, 8);
v_dAssignment_661_ = lean_ctor_get(v_mctx_644_, 9);
v_instanceTypedMVars_662_ = lean_ctor_get(v_mctx_644_, 10);
v_isSharedCheck_676_ = !lean_is_exclusive(v_mctx_644_);
if (v_isSharedCheck_676_ == 0)
{
v___x_664_ = v_mctx_644_;
v_isShared_665_ = v_isSharedCheck_676_;
goto v_resetjp_663_;
}
else
{
lean_inc(v_instanceTypedMVars_662_);
lean_inc(v_dAssignment_661_);
lean_inc(v_eAssignment_660_);
lean_inc(v_lAssignment_659_);
lean_inc(v_userNames_658_);
lean_inc(v_decls_657_);
lean_inc(v_lDecls_656_);
lean_inc(v_mvarCounter_655_);
lean_inc(v_lmvarCounter_654_);
lean_inc(v_levelAssignDepth_653_);
lean_inc(v_depth_652_);
lean_dec(v_mctx_644_);
v___x_664_ = lean_box(0);
v_isShared_665_ = v_isSharedCheck_676_;
goto v_resetjp_663_;
}
v_resetjp_663_:
{
lean_object* v___x_666_; lean_object* v___x_667_; lean_object* v___x_669_; 
v___x_666_ = lean_box(0);
v___x_667_ = l_Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_instantiateGoalMVars_spec__1_spec__4___redArg(v_eAssignment_660_, v_mvarId_639_, v_val_640_);
if (v_isShared_665_ == 0)
{
lean_ctor_set(v___x_664_, 8, v___x_667_);
v___x_669_ = v___x_664_;
goto v_reusejp_668_;
}
else
{
lean_object* v_reuseFailAlloc_675_; 
v_reuseFailAlloc_675_ = lean_alloc_ctor(0, 11, 0);
lean_ctor_set(v_reuseFailAlloc_675_, 0, v_depth_652_);
lean_ctor_set(v_reuseFailAlloc_675_, 1, v_levelAssignDepth_653_);
lean_ctor_set(v_reuseFailAlloc_675_, 2, v_lmvarCounter_654_);
lean_ctor_set(v_reuseFailAlloc_675_, 3, v_mvarCounter_655_);
lean_ctor_set(v_reuseFailAlloc_675_, 4, v_lDecls_656_);
lean_ctor_set(v_reuseFailAlloc_675_, 5, v_decls_657_);
lean_ctor_set(v_reuseFailAlloc_675_, 6, v_userNames_658_);
lean_ctor_set(v_reuseFailAlloc_675_, 7, v_lAssignment_659_);
lean_ctor_set(v_reuseFailAlloc_675_, 8, v___x_667_);
lean_ctor_set(v_reuseFailAlloc_675_, 9, v_dAssignment_661_);
lean_ctor_set(v_reuseFailAlloc_675_, 10, v_instanceTypedMVars_662_);
v___x_669_ = v_reuseFailAlloc_675_;
goto v_reusejp_668_;
}
v_reusejp_668_:
{
lean_object* v___x_671_; 
if (v_isShared_651_ == 0)
{
lean_ctor_set(v___x_650_, 0, v___x_669_);
v___x_671_ = v___x_650_;
goto v_reusejp_670_;
}
else
{
lean_object* v_reuseFailAlloc_674_; 
v_reuseFailAlloc_674_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_674_, 0, v___x_669_);
lean_ctor_set(v_reuseFailAlloc_674_, 1, v_cache_645_);
lean_ctor_set(v_reuseFailAlloc_674_, 2, v_zetaDeltaFVarIds_646_);
lean_ctor_set(v_reuseFailAlloc_674_, 3, v_postponed_647_);
lean_ctor_set(v_reuseFailAlloc_674_, 4, v_diag_648_);
v___x_671_ = v_reuseFailAlloc_674_;
goto v_reusejp_670_;
}
v_reusejp_670_:
{
lean_object* v___x_672_; uint8_t v_tag_673_; 
v___x_672_ = lean_st_ref_put(v___y_641_, v___x_671_);
v_tag_673_ = 0;
struct lean_results_1 _res = {v___x_666_, v_tag_673_};
return _res;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_assign___at___00Lean_MVarId_instantiateGoalMVars_spec__1___redArg___boxed(lean_object* v_mvarId_678_, lean_object* v_val_679_, lean_object* v___y_680_, lean_object* v___y_681_){
_start:
{
lean_object* v_res_682_; 
{
struct lean_results_1 _res = l_Lean_MVarId_assign___at___00Lean_MVarId_instantiateGoalMVars_spec__1___redArg(v_mvarId_678_, v_val_679_, v___y_680_);
v_res_682_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_682_, 0, _res.v0);
}
lean_dec(v___y_680_);
return v_res_682_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_instantiateGoalMVars(lean_object* v_mvarId_683_, lean_object* v_a_684_, lean_object* v_a_685_, lean_object* v_a_686_, lean_object* v_a_687_){
_start:
{
lean_object* v___x_689_; lean_object* v___y_690_; uint8_t v___y_691_; 
v___x_689_ = ((lean_object*)(l_Lean_MVarId_ensureNoMVar___closed__1));
lean_inc(v_mvarId_683_);
{
struct lean_results_1 _res = l_Lean_MVarId_checkNotAssigned(v_mvarId_683_, v___x_689_, v_a_684_, v_a_685_, v_a_686_, v_a_687_);
v___y_690_ = _res.v0;
v___y_691_ = _res.v1;
}
if (v___y_691_ == 0)
{
lean_object* v___y_692_; uint8_t v___y_693_; 
lean_dec(v___y_690_);
lean_inc(v_mvarId_683_);
{
struct lean_results_1 _res = l_Lean_MVarId_getDecl(v_mvarId_683_, v_a_684_, v_a_685_, v_a_686_, v_a_687_);
v___y_692_ = _res.v0;
v___y_693_ = _res.v1;
}
if (v___y_693_ == 0)
{
lean_object* v_userName_694_; lean_object* v_lctx_695_; lean_object* v_type_696_; lean_object* v_localInstances_697_; lean_object* v___y_698_; uint8_t v___y_699_; 
v_userName_694_ = lean_ctor_get(v___y_692_, 0);
lean_inc(v_userName_694_);
v_lctx_695_ = lean_ctor_get(v___y_692_, 1);
lean_inc_ref(v_lctx_695_);
v_type_696_ = lean_ctor_get(v___y_692_, 2);
lean_inc_ref(v_type_696_);
v_localInstances_697_ = lean_ctor_get(v___y_692_, 4);
lean_inc_ref(v_localInstances_697_);
lean_dec(v___y_692_);
{
struct lean_results_1 _res = l_Lean_instantiateLCtxMVars___at___00Lean_MVarId_instantiateGoalMVars_spec__0(v_lctx_695_, v_a_684_, v_a_685_, v_a_686_, v_a_687_);
v___y_698_ = _res.v0;
v___y_699_ = _res.v1;
}
lean_dec_ref(v_lctx_695_);
if (v___y_699_ == 0)
{
lean_object* v___y_700_; uint8_t v___y_701_; uint8_t v___x_702_; lean_object* v___x_703_; lean_object* v___y_704_; uint8_t v___y_705_; 
{
struct lean_results_1 _res = l_Lean_instantiateMVars___at___00Lean_MVarId_ensureNoMVar_spec__0___redArg(v_type_696_, v_a_685_);
v___y_700_ = _res.v0;
v___y_701_ = _res.v1;
}
v___x_702_ = 2;
v___x_703_ = lean_unsigned_to_nat(0u);
{
struct lean_results_1 _res = l_Lean_Meta_mkFreshExprMVarAt(v___y_698_, v_localInstances_697_, v___y_700_, v___x_702_, v_userName_694_, v___x_703_, v_a_684_, v_a_685_, v_a_686_, v_a_687_);
v___y_704_ = _res.v0;
v___y_705_ = _res.v1;
}
if (v___y_705_ == 0)
{
lean_object* v___y_706_; uint8_t v___y_707_; lean_object* v___x_708_; uint8_t v_tag_709_; 
lean_inc(v___y_704_);
{
struct lean_results_1 _res = l_Lean_MVarId_assign___at___00Lean_MVarId_instantiateGoalMVars_spec__1___redArg(v_mvarId_683_, v___y_704_, v_a_685_);
v___y_706_ = _res.v0;
v___y_707_ = _res.v1;
}
lean_dec(v___y_706_);
v___x_708_ = l_Lean_Expr_mvarId_x21(v___y_704_);
lean_dec(v___y_704_);
v_tag_709_ = 0;
struct lean_results_1 _res = {v___x_708_, v_tag_709_};
return _res;
}
else
{
uint8_t v_tag_710_; 
lean_dec(v_mvarId_683_);
v_tag_710_ = 1;
struct lean_results_1 _res = {v___y_704_, v_tag_710_};
return _res;
}
}
else
{
uint8_t v_tag_711_; 
lean_dec_ref(v_localInstances_697_);
lean_dec_ref(v_type_696_);
lean_dec(v_userName_694_);
lean_dec(v_mvarId_683_);
v_tag_711_ = 1;
struct lean_results_1 _res = {v___y_698_, v_tag_711_};
return _res;
}
}
else
{
uint8_t v_tag_712_; 
lean_dec(v_mvarId_683_);
v_tag_712_ = 1;
struct lean_results_1 _res = {v___y_692_, v_tag_712_};
return _res;
}
}
else
{
uint8_t v_tag_713_; 
lean_dec(v_mvarId_683_);
v_tag_713_ = 1;
struct lean_results_1 _res = {v___y_690_, v_tag_713_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_instantiateGoalMVars___boxed(lean_object* v_mvarId_714_, lean_object* v_a_715_, lean_object* v_a_716_, lean_object* v_a_717_, lean_object* v_a_718_, lean_object* v_a_719_){
_start:
{
lean_object* v_res_720_; 
{
struct lean_results_1 _res = l_Lean_MVarId_instantiateGoalMVars(v_mvarId_714_, v_a_715_, v_a_716_, v_a_717_, v_a_718_);
v_res_720_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_720_, 0, _res.v0);
}
lean_dec(v_a_718_);
lean_dec_ref(v_a_717_);
lean_dec(v_a_716_);
lean_dec_ref(v_a_715_);
return v_res_720_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_assign___at___00Lean_MVarId_instantiateGoalMVars_spec__1(lean_object* v_mvarId_721_, lean_object* v_val_722_, lean_object* v___y_723_, lean_object* v___y_724_, lean_object* v___y_725_, lean_object* v___y_726_){
_start:
{
return l_Lean_MVarId_assign___at___00Lean_MVarId_instantiateGoalMVars_spec__1___redArg(v_mvarId_721_, v_val_722_, v___y_724_);
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_assign___at___00Lean_MVarId_instantiateGoalMVars_spec__1___boxed(lean_object* v_mvarId_730_, lean_object* v_val_731_, lean_object* v___y_732_, lean_object* v___y_733_, lean_object* v___y_734_, lean_object* v___y_735_, lean_object* v___y_736_){
_start:
{
lean_object* v_res_737_; 
{
struct lean_results_1 _res = l_Lean_MVarId_assign___at___00Lean_MVarId_instantiateGoalMVars_spec__1(v_mvarId_730_, v_val_731_, v___y_732_, v___y_733_, v___y_734_, v___y_735_);
v_res_737_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_737_, 0, _res.v0);
}
lean_dec(v___y_735_);
lean_dec_ref(v___y_734_);
lean_dec(v___y_733_);
lean_dec_ref(v___y_732_);
return v_res_737_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_instantiateLCtxMVars___at___00Lean_MVarId_instantiateGoalMVars_spec__0_spec__0(lean_object* v_00_u03b4_738_, lean_object* v_t_739_, lean_object* v_k_740_){
_start:
{
lean_object* v___x_741_; 
v___x_741_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_instantiateLCtxMVars___at___00Lean_MVarId_instantiateGoalMVars_spec__0_spec__0___redArg(v_t_739_, v_k_740_);
return v___x_741_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_instantiateLCtxMVars___at___00Lean_MVarId_instantiateGoalMVars_spec__0_spec__0___boxed(lean_object* v_00_u03b4_742_, lean_object* v_t_743_, lean_object* v_k_744_){
_start:
{
lean_object* v_res_745_; 
v_res_745_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_instantiateLCtxMVars___at___00Lean_MVarId_instantiateGoalMVars_spec__0_spec__0(v_00_u03b4_742_, v_t_743_, v_k_744_);
lean_dec(v_k_744_);
lean_dec(v_t_743_);
return v_res_745_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_instantiateGoalMVars_spec__1_spec__4(lean_object* v_00_u03b2_746_, lean_object* v_x_747_, lean_object* v_x_748_, lean_object* v_x_749_){
_start:
{
lean_object* v___x_750_; 
v___x_750_ = l_Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_instantiateGoalMVars_spec__1_spec__4___redArg(v_x_747_, v_x_748_, v_x_749_);
return v___x_750_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_instantiateGoalMVars_spec__1_spec__4_spec__6(lean_object* v_00_u03b2_751_, lean_object* v_x_752_, size_t v_x_753_, size_t v_x_754_, lean_object* v_x_755_, lean_object* v_x_756_){
_start:
{
lean_object* v___x_757_; 
v___x_757_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_instantiateGoalMVars_spec__1_spec__4_spec__6___redArg(v_x_752_, v_x_753_, v_x_754_, v_x_755_, v_x_756_);
return v___x_757_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_instantiateGoalMVars_spec__1_spec__4_spec__6___boxed(lean_object* v_00_u03b2_758_, lean_object* v_x_759_, lean_object* v_x_760_, lean_object* v_x_761_, lean_object* v_x_762_, lean_object* v_x_763_){
_start:
{
size_t v_x_4101__boxed_764_; size_t v_x_4102__boxed_765_; lean_object* v_res_766_; 
v_x_4101__boxed_764_ = lean_unbox_usize(v_x_760_);
lean_dec(v_x_760_);
v_x_4102__boxed_765_ = lean_unbox_usize(v_x_761_);
lean_dec(v_x_761_);
v_res_766_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_instantiateGoalMVars_spec__1_spec__4_spec__6(v_00_u03b2_758_, v_x_759_, v_x_4101__boxed_764_, v_x_4102__boxed_765_, v_x_762_, v_x_763_);
return v_res_766_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_instantiateGoalMVars_spec__1_spec__4_spec__6_spec__10(lean_object* v_00_u03b2_767_, lean_object* v_n_768_, lean_object* v_k_769_, lean_object* v_v_770_){
_start:
{
lean_object* v___x_771_; 
v___x_771_ = l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_instantiateGoalMVars_spec__1_spec__4_spec__6_spec__10___redArg(v_n_768_, v_k_769_, v_v_770_);
return v___x_771_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_instantiateGoalMVars_spec__1_spec__4_spec__6_spec__11(lean_object* v_00_u03b2_772_, size_t v_depth_773_, lean_object* v_keys_774_, lean_object* v_vals_775_, lean_object* v_heq_776_, lean_object* v_i_777_, lean_object* v_entries_778_){
_start:
{
lean_object* v___x_779_; 
v___x_779_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_instantiateGoalMVars_spec__1_spec__4_spec__6_spec__11___redArg(v_depth_773_, v_keys_774_, v_vals_775_, v_i_777_, v_entries_778_);
return v___x_779_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_instantiateGoalMVars_spec__1_spec__4_spec__6_spec__11___boxed(lean_object* v_00_u03b2_780_, lean_object* v_depth_781_, lean_object* v_keys_782_, lean_object* v_vals_783_, lean_object* v_heq_784_, lean_object* v_i_785_, lean_object* v_entries_786_){
_start:
{
size_t v_depth_boxed_787_; lean_object* v_res_788_; 
v_depth_boxed_787_ = lean_unbox_usize(v_depth_781_);
lean_dec(v_depth_781_);
v_res_788_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_instantiateGoalMVars_spec__1_spec__4_spec__6_spec__11(v_00_u03b2_780_, v_depth_boxed_787_, v_keys_782_, v_vals_783_, v_heq_784_, v_i_785_, v_entries_786_);
lean_dec_ref(v_vals_783_);
lean_dec_ref(v_keys_782_);
return v_res_788_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_instantiateGoalMVars_spec__1_spec__4_spec__6_spec__10_spec__12(lean_object* v_00_u03b2_789_, lean_object* v_x_790_, lean_object* v_x_791_, lean_object* v_x_792_, lean_object* v_x_793_){
_start:
{
lean_object* v___x_794_; 
v___x_794_ = l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_instantiateGoalMVars_spec__1_spec__4_spec__6_spec__10_spec__12___redArg(v_x_790_, v_x_791_, v_x_792_, v_x_793_);
return v___x_794_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_lambdaTelescope___at___00Lean_MVarId_abstractMVars_spec__0___redArg___lam__0(lean_object* v_k_795_, lean_object* v_b_796_, lean_object* v_c_797_, lean_object* v___y_798_, lean_object* v___y_799_, lean_object* v___y_800_, lean_object* v___y_801_){
_start:
{
lean_object* v___x_803_; 
lean_inc(v___y_801_);
lean_inc_ref(v___y_800_);
lean_inc(v___y_799_);
lean_inc_ref(v___y_798_);
v___x_803_ = lean_apply_7(v_k_795_, v_b_796_, v_c_797_, v___y_798_, v___y_799_, v___y_800_, v___y_801_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_803_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_803_);
lean_dec_ref(v___x_803_);
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_lambdaTelescope___at___00Lean_MVarId_abstractMVars_spec__0___redArg___lam__0___boxed(lean_object* v_k_804_, lean_object* v_b_805_, lean_object* v_c_806_, lean_object* v___y_807_, lean_object* v___y_808_, lean_object* v___y_809_, lean_object* v___y_810_, lean_object* v___y_811_){
_start:
{
lean_object* v_res_812_; 
{
struct lean_results_1 _res = l_Lean_Meta_lambdaTelescope___at___00Lean_MVarId_abstractMVars_spec__0___redArg___lam__0(v_k_804_, v_b_805_, v_c_806_, v___y_807_, v___y_808_, v___y_809_, v___y_810_);
v_res_812_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_812_, 0, _res.v0);
}
lean_dec(v___y_810_);
lean_dec_ref(v___y_809_);
lean_dec(v___y_808_);
lean_dec_ref(v___y_807_);
return v_res_812_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_lambdaTelescope___at___00Lean_MVarId_abstractMVars_spec__0___redArg(lean_object* v_e_813_, lean_object* v_k_814_, uint8_t v_cleanupAnnotations_815_, lean_object* v___y_816_, lean_object* v___y_817_, lean_object* v___y_818_, lean_object* v___y_819_){
_start:
{
lean_object* v___f_821_; uint8_t v___x_822_; uint8_t v___x_823_; lean_object* v___x_824_; lean_object* v___y_825_; uint8_t v___y_826_; 
v___f_821_ = lean_alloc_closure((void*)(l_Lean_Meta_lambdaTelescope___at___00Lean_MVarId_abstractMVars_spec__0___redArg___lam__0___boxed), 8, 1);
lean_closure_set(v___f_821_, 0, v_k_814_);
v___x_822_ = 1;
v___x_823_ = 0;
v___x_824_ = lean_box(0);
{
struct lean_results_1 _res = l___private_Lean_Meta_Basic_0__Lean_Meta_lambdaTelescopeImp(lean_box(0), v_e_813_, v___x_822_, v___x_823_, v___x_822_, v___x_823_, v___x_824_, v___f_821_, v_cleanupAnnotations_815_, v___y_816_, v___y_817_, v___y_818_, v___y_819_);
v___y_825_ = _res.v0;
v___y_826_ = _res.v1;
}
if (v___y_826_ == 0)
{
uint8_t v_tag_827_; 
v_tag_827_ = 0;
struct lean_results_1 _res = {v___y_825_, v_tag_827_};
return _res;
}
else
{
uint8_t v_tag_828_; 
v_tag_828_ = 1;
struct lean_results_1 _res = {v___y_825_, v_tag_828_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_lambdaTelescope___at___00Lean_MVarId_abstractMVars_spec__0___redArg___boxed(lean_object* v_e_829_, lean_object* v_k_830_, lean_object* v_cleanupAnnotations_831_, lean_object* v___y_832_, lean_object* v___y_833_, lean_object* v___y_834_, lean_object* v___y_835_, lean_object* v___y_836_){
_start:
{
uint8_t v_cleanupAnnotations_boxed_837_; lean_object* v_res_838_; 
v_cleanupAnnotations_boxed_837_ = lean_unbox(v_cleanupAnnotations_831_);
{
struct lean_results_1 _res = l_Lean_Meta_lambdaTelescope___at___00Lean_MVarId_abstractMVars_spec__0___redArg(v_e_829_, v_k_830_, v_cleanupAnnotations_boxed_837_, v___y_832_, v___y_833_, v___y_834_, v___y_835_);
v_res_838_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_838_, 0, _res.v0);
}
lean_dec(v___y_835_);
lean_dec_ref(v___y_834_);
lean_dec(v___y_833_);
lean_dec_ref(v___y_832_);
return v_res_838_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_lambdaTelescope___at___00Lean_MVarId_abstractMVars_spec__0(lean_object* v_00_u03b1_839_, lean_object* v_e_840_, lean_object* v_k_841_, uint8_t v_cleanupAnnotations_842_, lean_object* v___y_843_, lean_object* v___y_844_, lean_object* v___y_845_, lean_object* v___y_846_){
_start:
{
return l_Lean_Meta_lambdaTelescope___at___00Lean_MVarId_abstractMVars_spec__0___redArg(v_e_840_, v_k_841_, v_cleanupAnnotations_842_, v___y_843_, v___y_844_, v___y_845_, v___y_846_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_lambdaTelescope___at___00Lean_MVarId_abstractMVars_spec__0___boxed(lean_object* v_00_u03b1_850_, lean_object* v_e_851_, lean_object* v_k_852_, lean_object* v_cleanupAnnotations_853_, lean_object* v___y_854_, lean_object* v___y_855_, lean_object* v___y_856_, lean_object* v___y_857_, lean_object* v___y_858_){
_start:
{
uint8_t v_cleanupAnnotations_boxed_859_; lean_object* v_res_860_; 
v_cleanupAnnotations_boxed_859_ = lean_unbox(v_cleanupAnnotations_853_);
{
struct lean_results_1 _res = l_Lean_Meta_lambdaTelescope___at___00Lean_MVarId_abstractMVars_spec__0(v_00_u03b1_850_, v_e_851_, v_k_852_, v_cleanupAnnotations_boxed_859_, v___y_854_, v___y_855_, v___y_856_, v___y_857_);
v_res_860_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_860_, 0, _res.v0);
}
lean_dec(v___y_857_);
lean_dec_ref(v___y_856_);
lean_dec(v___y_855_);
lean_dec_ref(v___y_854_);
return v_res_860_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_withContext___at___00Lean_MVarId_abstractMVars_spec__1___redArg(lean_object* v_mvarId_861_, lean_object* v_x_862_, lean_object* v___y_863_, lean_object* v___y_864_, lean_object* v___y_865_, lean_object* v___y_866_){
_start:
{
lean_object* v___y_868_; uint8_t v___y_869_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Basic_0__Lean_Meta_withMVarContextImp(lean_box(0), v_mvarId_861_, v_x_862_, v___y_863_, v___y_864_, v___y_865_, v___y_866_);
v___y_868_ = _res.v0;
v___y_869_ = _res.v1;
}
if (v___y_869_ == 0)
{
uint8_t v_tag_870_; 
v_tag_870_ = 0;
struct lean_results_1 _res = {v___y_868_, v_tag_870_};
return _res;
}
else
{
uint8_t v_tag_871_; 
v_tag_871_ = 1;
struct lean_results_1 _res = {v___y_868_, v_tag_871_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00Lean_MVarId_abstractMVars_spec__1___redArg___boxed(lean_object* v_mvarId_872_, lean_object* v_x_873_, lean_object* v___y_874_, lean_object* v___y_875_, lean_object* v___y_876_, lean_object* v___y_877_, lean_object* v___y_878_){
_start:
{
lean_object* v_res_879_; 
{
struct lean_results_1 _res = l_Lean_MVarId_withContext___at___00Lean_MVarId_abstractMVars_spec__1___redArg(v_mvarId_872_, v_x_873_, v___y_874_, v___y_875_, v___y_876_, v___y_877_);
v_res_879_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_879_, 0, _res.v0);
}
lean_dec(v___y_877_);
lean_dec_ref(v___y_876_);
lean_dec(v___y_875_);
lean_dec_ref(v___y_874_);
return v_res_879_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_withContext___at___00Lean_MVarId_abstractMVars_spec__1(lean_object* v_00_u03b1_880_, lean_object* v_mvarId_881_, lean_object* v_x_882_, lean_object* v___y_883_, lean_object* v___y_884_, lean_object* v___y_885_, lean_object* v___y_886_){
_start:
{
return l_Lean_MVarId_withContext___at___00Lean_MVarId_abstractMVars_spec__1___redArg(v_mvarId_881_, v_x_882_, v___y_883_, v___y_884_, v___y_885_, v___y_886_);
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00Lean_MVarId_abstractMVars_spec__1___boxed(lean_object* v_00_u03b1_890_, lean_object* v_mvarId_891_, lean_object* v_x_892_, lean_object* v___y_893_, lean_object* v___y_894_, lean_object* v___y_895_, lean_object* v___y_896_, lean_object* v___y_897_){
_start:
{
lean_object* v_res_898_; 
{
struct lean_results_1 _res = l_Lean_MVarId_withContext___at___00Lean_MVarId_abstractMVars_spec__1(v_00_u03b1_890_, v_mvarId_891_, v_x_892_, v___y_893_, v___y_894_, v___y_895_, v___y_896_);
v_res_898_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_898_, 0, _res.v0);
}
lean_dec(v___y_896_);
lean_dec_ref(v___y_895_);
lean_dec(v___y_894_);
lean_dec_ref(v___y_893_);
return v_res_898_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_abstractMVars___lam__0(uint8_t v___x_899_, uint8_t v___x_900_, lean_object* v_xs_901_, lean_object* v_body_902_, lean_object* v___y_903_, lean_object* v___y_904_, lean_object* v___y_905_, lean_object* v___y_906_){
_start:
{
uint8_t v___x_908_; 
v___x_908_ = 1;
return l_Lean_Meta_mkForallFVars(v_xs_901_, v_body_902_, v___x_899_, v___x_900_, v___x_900_, v___x_908_, v___y_903_, v___y_904_, v___y_905_, v___y_906_);
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_abstractMVars___lam__0___boxed(lean_object* v___x_911_, lean_object* v___x_912_, lean_object* v_xs_913_, lean_object* v_body_914_, lean_object* v___y_915_, lean_object* v___y_916_, lean_object* v___y_917_, lean_object* v___y_918_, lean_object* v___y_919_){
_start:
{
uint8_t v___x_1382__boxed_920_; uint8_t v___x_1383__boxed_921_; lean_object* v_res_922_; 
v___x_1382__boxed_920_ = lean_unbox(v___x_911_);
v___x_1383__boxed_921_ = lean_unbox(v___x_912_);
{
struct lean_results_1 _res = l_Lean_MVarId_abstractMVars___lam__0(v___x_1382__boxed_920_, v___x_1383__boxed_921_, v_xs_913_, v_body_914_, v___y_915_, v___y_916_, v___y_917_, v___y_918_);
v_res_922_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_922_, 0, _res.v0);
}
lean_dec(v___y_918_);
lean_dec_ref(v___y_917_);
lean_dec(v___y_916_);
lean_dec_ref(v___y_915_);
lean_dec_ref(v_xs_913_);
return v_res_922_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_abstractMVars___lam__1(lean_object* v_a_923_, uint8_t v___x_924_, lean_object* v___f_925_, lean_object* v_mvarId_926_, lean_object* v___y_927_, lean_object* v___y_928_, lean_object* v___y_929_, lean_object* v___y_930_){
_start:
{
lean_object* v___y_932_; uint8_t v___y_933_; 
{
struct lean_results_1 _res = l_Lean_Meta_abstractMVars(v_a_923_, v___x_924_, v___y_927_, v___y_928_, v___y_929_, v___y_930_);
v___y_932_ = _res.v0;
v___y_933_ = _res.v1;
}
if (v___y_933_ == 0)
{
lean_object* v_mvars_934_; lean_object* v_expr_935_; lean_object* v___y_936_; uint8_t v___y_937_; 
v_mvars_934_ = lean_ctor_get(v___y_932_, 1);
lean_inc_ref(v_mvars_934_);
v_expr_935_ = lean_ctor_get(v___y_932_, 2);
lean_inc_ref(v_expr_935_);
lean_dec(v___y_932_);
{
struct lean_results_1 _res = l_Lean_Meta_lambdaTelescope___at___00Lean_MVarId_abstractMVars_spec__0___redArg(v_expr_935_, v___f_925_, v___x_924_, v___y_927_, v___y_928_, v___y_929_, v___y_930_);
v___y_936_ = _res.v0;
v___y_937_ = _res.v1;
}
if (v___y_937_ == 0)
{
lean_object* v___y_938_; uint8_t v___y_939_; 
lean_inc(v_mvarId_926_);
{
struct lean_results_1 _res = l_Lean_MVarId_getTag(v_mvarId_926_, v___y_927_, v___y_928_, v___y_929_, v___y_930_);
v___y_938_ = _res.v0;
v___y_939_ = _res.v1;
}
if (v___y_939_ == 0)
{
lean_object* v___y_940_; uint8_t v___y_941_; 
{
struct lean_results_1 _res = l_Lean_Meta_mkFreshExprSyntheticOpaqueMVar(v___y_936_, v___y_938_, v___y_927_, v___y_928_, v___y_929_, v___y_930_);
v___y_940_ = _res.v0;
v___y_941_ = _res.v1;
}
if (v___y_941_ == 0)
{
lean_object* v___x_942_; lean_object* v___y_943_; uint8_t v___y_944_; lean_object* v___x_945_; uint8_t v_tag_946_; 
lean_inc(v___y_940_);
v___x_942_ = l_Lean_mkAppN(v___y_940_, v_mvars_934_);
lean_dec_ref(v_mvars_934_);
{
struct lean_results_1 _res = l_Lean_MVarId_assign___at___00Lean_MVarId_instantiateGoalMVars_spec__1___redArg(v_mvarId_926_, v___x_942_, v___y_928_);
v___y_943_ = _res.v0;
v___y_944_ = _res.v1;
}
lean_dec(v___y_943_);
v___x_945_ = l_Lean_Expr_mvarId_x21(v___y_940_);
lean_dec(v___y_940_);
v_tag_946_ = 0;
struct lean_results_1 _res = {v___x_945_, v_tag_946_};
return _res;
}
else
{
uint8_t v_tag_947_; 
lean_dec_ref(v_mvars_934_);
lean_dec(v_mvarId_926_);
v_tag_947_ = 1;
struct lean_results_1 _res = {v___y_940_, v_tag_947_};
return _res;
}
}
else
{
uint8_t v_tag_948_; 
lean_dec(v___y_936_);
lean_dec_ref(v_mvars_934_);
lean_dec(v_mvarId_926_);
v_tag_948_ = 1;
struct lean_results_1 _res = {v___y_938_, v_tag_948_};
return _res;
}
}
else
{
uint8_t v_tag_949_; 
lean_dec_ref(v_mvars_934_);
lean_dec(v_mvarId_926_);
v_tag_949_ = 1;
struct lean_results_1 _res = {v___y_936_, v_tag_949_};
return _res;
}
}
else
{
uint8_t v_tag_950_; 
lean_dec(v_mvarId_926_);
lean_dec_ref(v___f_925_);
v_tag_950_ = 1;
struct lean_results_1 _res = {v___y_932_, v_tag_950_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_abstractMVars___lam__1___boxed(lean_object* v_a_951_, lean_object* v___x_952_, lean_object* v___f_953_, lean_object* v_mvarId_954_, lean_object* v___y_955_, lean_object* v___y_956_, lean_object* v___y_957_, lean_object* v___y_958_, lean_object* v___y_959_){
_start:
{
uint8_t v___x_1425__boxed_960_; lean_object* v_res_961_; 
v___x_1425__boxed_960_ = lean_unbox(v___x_952_);
{
struct lean_results_1 _res = l_Lean_MVarId_abstractMVars___lam__1(v_a_951_, v___x_1425__boxed_960_, v___f_953_, v_mvarId_954_, v___y_955_, v___y_956_, v___y_957_, v___y_958_);
v_res_961_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_961_, 0, _res.v0);
}
lean_dec(v___y_958_);
lean_dec_ref(v___y_957_);
lean_dec(v___y_956_);
lean_dec_ref(v___y_955_);
return v_res_961_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_abstractMVars(lean_object* v_mvarId_962_, lean_object* v_a_963_, lean_object* v_a_964_, lean_object* v_a_965_, lean_object* v_a_966_){
_start:
{
lean_object* v___x_968_; lean_object* v___y_969_; uint8_t v___y_970_; 
v___x_968_ = ((lean_object*)(l_Lean_MVarId_ensureNoMVar___closed__1));
lean_inc(v_mvarId_962_);
{
struct lean_results_1 _res = l_Lean_MVarId_checkNotAssigned(v_mvarId_962_, v___x_968_, v_a_963_, v_a_964_, v_a_965_, v_a_966_);
v___y_969_ = _res.v0;
v___y_970_ = _res.v1;
}
if (v___y_970_ == 0)
{
lean_object* v___y_971_; uint8_t v___y_972_; 
lean_dec(v___y_969_);
lean_inc(v_mvarId_962_);
{
struct lean_results_1 _res = l_Lean_MVarId_getType(v_mvarId_962_, v_a_963_, v_a_964_, v_a_965_, v_a_966_);
v___y_971_ = _res.v0;
v___y_972_ = _res.v1;
}
if (v___y_972_ == 0)
{
lean_object* v___y_973_; uint8_t v___y_974_; uint8_t v___x_975_; 
{
struct lean_results_1 _res = l_Lean_instantiateMVars___at___00Lean_MVarId_ensureNoMVar_spec__0___redArg(v___y_971_, v_a_964_);
v___y_973_ = _res.v0;
v___y_974_ = _res.v1;
}
v___x_975_ = l_Lean_Expr_hasExprMVar(v___y_973_);
if (v___x_975_ == 0)
{
uint8_t v_tag_976_; 
lean_dec(v___y_973_);
v_tag_976_ = 0;
struct lean_results_1 _res = {v_mvarId_962_, v_tag_976_};
return _res;
}
else
{
uint8_t v___x_977_; lean_object* v___x_978_; lean_object* v___x_979_; lean_object* v___f_980_; lean_object* v___x_981_; lean_object* v___f_982_; 
v___x_977_ = 0;
v___x_978_ = lean_box(v___x_977_);
v___x_979_ = lean_box(v___x_975_);
v___f_980_ = lean_alloc_closure((void*)(l_Lean_MVarId_abstractMVars___lam__0___boxed), 9, 2);
lean_closure_set(v___f_980_, 0, v___x_978_);
lean_closure_set(v___f_980_, 1, v___x_979_);
v___x_981_ = lean_box(v___x_977_);
lean_inc(v_mvarId_962_);
v___f_982_ = lean_alloc_closure((void*)(l_Lean_MVarId_abstractMVars___lam__1___boxed), 9, 4);
lean_closure_set(v___f_982_, 0, v___y_973_);
lean_closure_set(v___f_982_, 1, v___x_981_);
lean_closure_set(v___f_982_, 2, v___f_980_);
lean_closure_set(v___f_982_, 3, v_mvarId_962_);
return l_Lean_MVarId_withContext___at___00Lean_MVarId_abstractMVars_spec__1___redArg(v_mvarId_962_, v___f_982_, v_a_963_, v_a_964_, v_a_965_, v_a_966_);
}
}
else
{
uint8_t v_tag_985_; 
lean_dec(v_mvarId_962_);
v_tag_985_ = 1;
struct lean_results_1 _res = {v___y_971_, v_tag_985_};
return _res;
}
}
else
{
uint8_t v_tag_986_; 
lean_dec(v_mvarId_962_);
v_tag_986_ = 1;
struct lean_results_1 _res = {v___y_969_, v_tag_986_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_abstractMVars___boxed(lean_object* v_mvarId_987_, lean_object* v_a_988_, lean_object* v_a_989_, lean_object* v_a_990_, lean_object* v_a_991_, lean_object* v_a_992_){
_start:
{
lean_object* v_res_993_; 
{
struct lean_results_1 _res = l_Lean_MVarId_abstractMVars(v_mvarId_987_, v_a_988_, v_a_989_, v_a_990_, v_a_991_);
v_res_993_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_993_, 0, _res.v0);
}
lean_dec(v_a_991_);
lean_dec_ref(v_a_990_);
lean_dec(v_a_989_);
lean_dec_ref(v_a_988_);
return v_res_993_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_transformTarget___lam__0(lean_object* v_mvarId_994_, lean_object* v___x_995_, lean_object* v_f_996_, lean_object* v___y_997_, lean_object* v___y_998_, lean_object* v___y_999_, lean_object* v___y_1000_){
_start:
{
lean_object* v___y_1002_; uint8_t v___y_1003_; 
lean_inc(v_mvarId_994_);
{
struct lean_results_1 _res = l_Lean_MVarId_checkNotAssigned(v_mvarId_994_, v___x_995_, v___y_997_, v___y_998_, v___y_999_, v___y_1000_);
v___y_1002_ = _res.v0;
v___y_1003_ = _res.v1;
}
if (v___y_1003_ == 0)
{
lean_object* v___y_1004_; uint8_t v___y_1005_; 
lean_dec(v___y_1002_);
lean_inc(v_mvarId_994_);
{
struct lean_results_1 _res = l_Lean_MVarId_getTag(v_mvarId_994_, v___y_997_, v___y_998_, v___y_999_, v___y_1000_);
v___y_1004_ = _res.v0;
v___y_1005_ = _res.v1;
}
if (v___y_1005_ == 0)
{
lean_object* v___y_1006_; uint8_t v___y_1007_; 
lean_inc(v_mvarId_994_);
{
struct lean_results_1 _res = l_Lean_MVarId_getType(v_mvarId_994_, v___y_997_, v___y_998_, v___y_999_, v___y_1000_);
v___y_1006_ = _res.v0;
v___y_1007_ = _res.v1;
}
if (v___y_1007_ == 0)
{
lean_object* v___x_1008_; 
lean_inc(v___y_1000_);
lean_inc_ref(v___y_999_);
lean_inc(v___y_998_);
lean_inc_ref(v___y_997_);
v___x_1008_ = lean_apply_6(v_f_996_, v___y_1006_, v___y_997_, v___y_998_, v___y_999_, v___y_1000_, lean_box(0));
if (lean_ptr_tag(v___x_1008_) == 0)
{
lean_object* v_a_1009_; lean_object* v___y_1010_; uint8_t v___y_1011_; 
v_a_1009_ = lean_ctor_get(v___x_1008_, 0);
lean_inc(v_a_1009_);
lean_dec_ref_known(v___x_1008_, 1);
{
struct lean_results_1 _res = l_Lean_Meta_mkFreshExprSyntheticOpaqueMVar(v_a_1009_, v___y_1004_, v___y_997_, v___y_998_, v___y_999_, v___y_1000_);
v___y_1010_ = _res.v0;
v___y_1011_ = _res.v1;
}
lean_dec(v___y_1000_);
lean_dec_ref(v___y_999_);
lean_dec_ref(v___y_997_);
if (v___y_1011_ == 0)
{
lean_object* v___y_1012_; uint8_t v___y_1013_; lean_object* v___x_1014_; uint8_t v_tag_1015_; 
lean_inc(v___y_1010_);
{
struct lean_results_1 _res = l_Lean_MVarId_assign___at___00Lean_MVarId_instantiateGoalMVars_spec__1___redArg(v_mvarId_994_, v___y_1010_, v___y_998_);
v___y_1012_ = _res.v0;
v___y_1013_ = _res.v1;
}
lean_dec(v___y_998_);
lean_dec(v___y_1012_);
v___x_1014_ = l_Lean_Expr_mvarId_x21(v___y_1010_);
lean_dec(v___y_1010_);
v_tag_1015_ = 0;
struct lean_results_1 _res = {v___x_1014_, v_tag_1015_};
return _res;
}
else
{
uint8_t v_tag_1016_; 
lean_dec(v___y_998_);
lean_dec(v_mvarId_994_);
v_tag_1016_ = 1;
struct lean_results_1 _res = {v___y_1010_, v_tag_1016_};
return _res;
}
}
else
{
lean_object* v_a_1017_; uint8_t v_tag_1018_; 
lean_dec(v___y_1004_);
lean_dec(v___y_1000_);
lean_dec_ref(v___y_999_);
lean_dec(v___y_998_);
lean_dec_ref(v___y_997_);
lean_dec(v_mvarId_994_);
v_a_1017_ = lean_ctor_get(v___x_1008_, 0);
lean_inc(v_a_1017_);
lean_dec_ref_known(v___x_1008_, 1);
v_tag_1018_ = 1;
struct lean_results_1 _res = {v_a_1017_, v_tag_1018_};
return _res;
}
}
else
{
uint8_t v_tag_1019_; 
lean_dec(v___y_1004_);
lean_dec(v___y_1000_);
lean_dec_ref(v___y_999_);
lean_dec(v___y_998_);
lean_dec_ref(v___y_997_);
lean_dec_ref(v_f_996_);
lean_dec(v_mvarId_994_);
v_tag_1019_ = 1;
struct lean_results_1 _res = {v___y_1006_, v_tag_1019_};
return _res;
}
}
else
{
uint8_t v_tag_1020_; 
lean_dec(v___y_1000_);
lean_dec_ref(v___y_999_);
lean_dec(v___y_998_);
lean_dec_ref(v___y_997_);
lean_dec_ref(v_f_996_);
lean_dec(v_mvarId_994_);
v_tag_1020_ = 1;
struct lean_results_1 _res = {v___y_1004_, v_tag_1020_};
return _res;
}
}
else
{
uint8_t v_tag_1021_; 
lean_dec(v___y_1000_);
lean_dec_ref(v___y_999_);
lean_dec(v___y_998_);
lean_dec_ref(v___y_997_);
lean_dec_ref(v_f_996_);
lean_dec(v_mvarId_994_);
v_tag_1021_ = 1;
struct lean_results_1 _res = {v___y_1002_, v_tag_1021_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_transformTarget___lam__0___boxed(lean_object* v_mvarId_1022_, lean_object* v___x_1023_, lean_object* v_f_1024_, lean_object* v___y_1025_, lean_object* v___y_1026_, lean_object* v___y_1027_, lean_object* v___y_1028_, lean_object* v___y_1029_){
_start:
{
lean_object* v_res_1030_; 
{
struct lean_results_1 _res = l_Lean_MVarId_transformTarget___lam__0(v_mvarId_1022_, v___x_1023_, v_f_1024_, v___y_1025_, v___y_1026_, v___y_1027_, v___y_1028_);
v_res_1030_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1030_, 0, _res.v0);
}
return v_res_1030_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_transformTarget(lean_object* v_mvarId_1031_, lean_object* v_f_1032_, lean_object* v_a_1033_, lean_object* v_a_1034_, lean_object* v_a_1035_, lean_object* v_a_1036_){
_start:
{
lean_object* v___x_1038_; lean_object* v___f_1039_; 
v___x_1038_ = ((lean_object*)(l_Lean_MVarId_ensureNoMVar___closed__1));
lean_inc(v_mvarId_1031_);
v___f_1039_ = lean_alloc_closure((void*)(l_Lean_MVarId_transformTarget___lam__0___boxed), 8, 3);
lean_closure_set(v___f_1039_, 0, v_mvarId_1031_);
lean_closure_set(v___f_1039_, 1, v___x_1038_);
lean_closure_set(v___f_1039_, 2, v_f_1032_);
return l_Lean_MVarId_withContext___at___00Lean_MVarId_abstractMVars_spec__1___redArg(v_mvarId_1031_, v___f_1039_, v_a_1033_, v_a_1034_, v_a_1035_, v_a_1036_);
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_transformTarget___boxed(lean_object* v_mvarId_1042_, lean_object* v_f_1043_, lean_object* v_a_1044_, lean_object* v_a_1045_, lean_object* v_a_1046_, lean_object* v_a_1047_, lean_object* v_a_1048_){
_start:
{
lean_object* v_res_1049_; 
{
struct lean_results_1 _res = l_Lean_MVarId_transformTarget(v_mvarId_1042_, v_f_1043_, v_a_1044_, v_a_1045_, v_a_1046_, v_a_1047_);
v_res_1049_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1049_, 0, _res.v0);
}
lean_dec(v_a_1047_);
lean_dec_ref(v_a_1046_);
lean_dec(v_a_1045_);
lean_dec_ref(v_a_1044_);
return v_res_1049_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_unfoldReducible(lean_object* v_mvarId_1051_, lean_object* v_a_1052_, lean_object* v_a_1053_, lean_object* v_a_1054_, lean_object* v_a_1055_){
_start:
{
lean_object* v___x_1057_; 
v___x_1057_ = ((lean_object*)(l_Lean_MVarId_unfoldReducible___closed__0));
return l_Lean_MVarId_transformTarget(v_mvarId_1051_, v___x_1057_, v_a_1052_, v_a_1053_, v_a_1054_, v_a_1055_);
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_unfoldReducible___boxed(lean_object* v_mvarId_1060_, lean_object* v_a_1061_, lean_object* v_a_1062_, lean_object* v_a_1063_, lean_object* v_a_1064_, lean_object* v_a_1065_){
_start:
{
lean_object* v_res_1066_; 
{
struct lean_results_1 _res = l_Lean_MVarId_unfoldReducible(v_mvarId_1060_, v_a_1061_, v_a_1062_, v_a_1063_, v_a_1064_);
v_res_1066_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1066_, 0, _res.v0);
}
lean_dec(v_a_1064_);
lean_dec_ref(v_a_1063_);
lean_dec(v_a_1062_);
lean_dec_ref(v_a_1061_);
return v_res_1066_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_betaReduce___lam__0(lean_object* v_x_1067_, lean_object* v___y_1068_, lean_object* v___y_1069_, lean_object* v___y_1070_, lean_object* v___y_1071_){
_start:
{
return l_Lean_Core_betaReduce(v_x_1067_, v___y_1070_, v___y_1071_);
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_betaReduce___lam__0___boxed(lean_object* v_x_1075_, lean_object* v___y_1076_, lean_object* v___y_1077_, lean_object* v___y_1078_, lean_object* v___y_1079_, lean_object* v___y_1080_){
_start:
{
lean_object* v_res_1081_; 
{
struct lean_results_1 _res = l_Lean_MVarId_betaReduce___lam__0(v_x_1075_, v___y_1076_, v___y_1077_, v___y_1078_, v___y_1079_);
v_res_1081_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1081_, 0, _res.v0);
}
lean_dec(v___y_1079_);
lean_dec_ref(v___y_1078_);
lean_dec(v___y_1077_);
lean_dec_ref(v___y_1076_);
return v_res_1081_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_betaReduce(lean_object* v_mvarId_1083_, lean_object* v_a_1084_, lean_object* v_a_1085_, lean_object* v_a_1086_, lean_object* v_a_1087_){
_start:
{
lean_object* v___f_1089_; 
v___f_1089_ = ((lean_object*)(l_Lean_MVarId_betaReduce___closed__0));
return l_Lean_MVarId_transformTarget(v_mvarId_1083_, v___f_1089_, v_a_1084_, v_a_1085_, v_a_1086_, v_a_1087_);
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_betaReduce___boxed(lean_object* v_mvarId_1092_, lean_object* v_a_1093_, lean_object* v_a_1094_, lean_object* v_a_1095_, lean_object* v_a_1096_, lean_object* v_a_1097_){
_start:
{
lean_object* v_res_1098_; 
{
struct lean_results_1 _res = l_Lean_MVarId_betaReduce(v_mvarId_1092_, v_a_1093_, v_a_1094_, v_a_1095_, v_a_1096_);
v_res_1098_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1098_, 0, _res.v0);
}
lean_dec(v_a_1096_);
lean_dec_ref(v_a_1095_);
lean_dec(v_a_1094_);
lean_dec_ref(v_a_1093_);
return v_res_1098_;
}
}
static lean_object* _init_l_Lean_MVarId_byContra_x3f___lam__0___closed__2(void){
_start:
{
lean_object* v___x_1102_; lean_object* v___x_1103_; lean_object* v___x_1104_; 
v___x_1102_ = lean_box(0);
v___x_1103_ = ((lean_object*)(l_Lean_MVarId_byContra_x3f___lam__0___closed__1));
v___x_1104_ = l_Lean_mkConst(v___x_1103_, v___x_1102_);
return v___x_1104_;
}
}
static lean_object* _init_l_Lean_MVarId_byContra_x3f___lam__0___closed__6(void){
_start:
{
lean_object* v___x_1110_; lean_object* v___x_1111_; lean_object* v___x_1112_; 
v___x_1110_ = lean_box(0);
v___x_1111_ = ((lean_object*)(l_Lean_MVarId_byContra_x3f___lam__0___closed__5));
v___x_1112_ = l_Lean_mkConst(v___x_1111_, v___x_1110_);
return v___x_1112_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_byContra_x3f___lam__0(lean_object* v_mvarId_1113_, lean_object* v___x_1114_, lean_object* v___y_1115_, lean_object* v___y_1116_, lean_object* v___y_1117_, lean_object* v___y_1118_){
_start:
{
lean_object* v___y_1120_; uint8_t v___y_1121_; 
lean_inc(v_mvarId_1113_);
{
struct lean_results_1 _res = l_Lean_MVarId_checkNotAssigned(v_mvarId_1113_, v___x_1114_, v___y_1115_, v___y_1116_, v___y_1117_, v___y_1118_);
v___y_1120_ = _res.v0;
v___y_1121_ = _res.v1;
}
if (v___y_1121_ == 0)
{
lean_object* v___y_1122_; uint8_t v___y_1123_; 
lean_dec(v___y_1120_);
lean_inc(v_mvarId_1113_);
{
struct lean_results_1 _res = l_Lean_MVarId_getType(v_mvarId_1113_, v___y_1115_, v___y_1116_, v___y_1117_, v___y_1118_);
v___y_1122_ = _res.v0;
v___y_1123_ = _res.v1;
}
if (v___y_1123_ == 0)
{
uint8_t v___x_1124_; 
v___x_1124_ = l_Lean_Expr_isFalse(v___y_1122_);
if (v___x_1124_ == 0)
{
lean_object* v___x_1125_; lean_object* v___x_1126_; lean_object* v___y_1127_; uint8_t v___y_1128_; 
lean_inc(v___y_1122_);
v___x_1125_ = l_Lean_mkNot(v___y_1122_);
v___x_1126_ = lean_obj_once(&l_Lean_MVarId_byContra_x3f___lam__0___closed__2, &l_Lean_MVarId_byContra_x3f___lam__0___closed__2_once, _init_l_Lean_MVarId_byContra_x3f___lam__0___closed__2);
{
struct lean_results_1 _res = l_Lean_mkArrow(v___x_1125_, v___x_1126_, v___y_1117_, v___y_1118_);
v___y_1127_ = _res.v0;
v___y_1128_ = _res.v1;
}
if (v___y_1128_ == 0)
{
lean_object* v___y_1129_; uint8_t v___y_1130_; 
lean_inc(v_mvarId_1113_);
{
struct lean_results_1 _res = l_Lean_MVarId_getTag(v_mvarId_1113_, v___y_1115_, v___y_1116_, v___y_1117_, v___y_1118_);
v___y_1129_ = _res.v0;
v___y_1130_ = _res.v1;
}
if (v___y_1130_ == 0)
{
lean_object* v___y_1131_; uint8_t v___y_1132_; 
{
struct lean_results_1 _res = l_Lean_Meta_mkFreshExprSyntheticOpaqueMVar(v___y_1127_, v___y_1129_, v___y_1115_, v___y_1116_, v___y_1117_, v___y_1118_);
v___y_1131_ = _res.v0;
v___y_1132_ = _res.v1;
}
if (v___y_1132_ == 0)
{
lean_object* v___x_1133_; lean_object* v___x_1134_; lean_object* v___y_1135_; uint8_t v___y_1136_; lean_object* v___x_1137_; lean_object* v___x_1138_; uint8_t v_tag_1139_; 
v___x_1133_ = lean_obj_once(&l_Lean_MVarId_byContra_x3f___lam__0___closed__6, &l_Lean_MVarId_byContra_x3f___lam__0___closed__6_once, _init_l_Lean_MVarId_byContra_x3f___lam__0___closed__6);
lean_inc(v___y_1131_);
v___x_1134_ = l_Lean_mkAppB(v___x_1133_, v___y_1122_, v___y_1131_);
{
struct lean_results_1 _res = l_Lean_MVarId_assign___at___00Lean_MVarId_instantiateGoalMVars_spec__1___redArg(v_mvarId_1113_, v___x_1134_, v___y_1116_);
v___y_1135_ = _res.v0;
v___y_1136_ = _res.v1;
}
lean_dec(v___y_1135_);
v___x_1137_ = l_Lean_Expr_mvarId_x21(v___y_1131_);
lean_dec(v___y_1131_);
v___x_1138_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1138_, 0, v___x_1137_);
v_tag_1139_ = 0;
struct lean_results_1 _res = {v___x_1138_, v_tag_1139_};
return _res;
}
else
{
uint8_t v_tag_1140_; 
lean_dec(v___y_1122_);
lean_dec(v_mvarId_1113_);
v_tag_1140_ = 1;
struct lean_results_1 _res = {v___y_1131_, v_tag_1140_};
return _res;
}
}
else
{
uint8_t v_tag_1141_; 
lean_dec(v___y_1127_);
lean_dec(v___y_1122_);
lean_dec(v_mvarId_1113_);
v_tag_1141_ = 1;
struct lean_results_1 _res = {v___y_1129_, v_tag_1141_};
return _res;
}
}
else
{
uint8_t v_tag_1142_; 
lean_dec(v___y_1122_);
lean_dec(v_mvarId_1113_);
v_tag_1142_ = 1;
struct lean_results_1 _res = {v___y_1127_, v_tag_1142_};
return _res;
}
}
else
{
lean_object* v___x_1143_; uint8_t v_tag_1144_; 
lean_dec(v___y_1122_);
lean_dec(v_mvarId_1113_);
v___x_1143_ = lean_box(0);
v_tag_1144_ = 0;
struct lean_results_1 _res = {v___x_1143_, v_tag_1144_};
return _res;
}
}
else
{
uint8_t v_tag_1145_; 
lean_dec(v_mvarId_1113_);
v_tag_1145_ = 1;
struct lean_results_1 _res = {v___y_1122_, v_tag_1145_};
return _res;
}
}
else
{
uint8_t v_tag_1146_; 
lean_dec(v_mvarId_1113_);
v_tag_1146_ = 1;
struct lean_results_1 _res = {v___y_1120_, v_tag_1146_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_byContra_x3f___lam__0___boxed(lean_object* v_mvarId_1147_, lean_object* v___x_1148_, lean_object* v___y_1149_, lean_object* v___y_1150_, lean_object* v___y_1151_, lean_object* v___y_1152_, lean_object* v___y_1153_){
_start:
{
lean_object* v_res_1154_; 
{
struct lean_results_1 _res = l_Lean_MVarId_byContra_x3f___lam__0(v_mvarId_1147_, v___x_1148_, v___y_1149_, v___y_1150_, v___y_1151_, v___y_1152_);
v_res_1154_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1154_, 0, _res.v0);
}
lean_dec(v___y_1152_);
lean_dec_ref(v___y_1151_);
lean_dec(v___y_1150_);
lean_dec_ref(v___y_1149_);
return v_res_1154_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_byContra_x3f(lean_object* v_mvarId_1159_, lean_object* v_a_1160_, lean_object* v_a_1161_, lean_object* v_a_1162_, lean_object* v_a_1163_){
_start:
{
lean_object* v___x_1165_; lean_object* v___f_1166_; 
v___x_1165_ = ((lean_object*)(l_Lean_MVarId_byContra_x3f___closed__1));
lean_inc(v_mvarId_1159_);
v___f_1166_ = lean_alloc_closure((void*)(l_Lean_MVarId_byContra_x3f___lam__0___boxed), 7, 2);
lean_closure_set(v___f_1166_, 0, v_mvarId_1159_);
lean_closure_set(v___f_1166_, 1, v___x_1165_);
return l_Lean_MVarId_withContext___at___00Lean_MVarId_abstractMVars_spec__1___redArg(v_mvarId_1159_, v___f_1166_, v_a_1160_, v_a_1161_, v_a_1162_, v_a_1163_);
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_byContra_x3f___boxed(lean_object* v_mvarId_1169_, lean_object* v_a_1170_, lean_object* v_a_1171_, lean_object* v_a_1172_, lean_object* v_a_1173_, lean_object* v_a_1174_){
_start:
{
lean_object* v_res_1175_; 
{
struct lean_results_1 _res = l_Lean_MVarId_byContra_x3f(v_mvarId_1169_, v_a_1170_, v_a_1171_, v_a_1172_, v_a_1173_);
v_res_1175_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1175_, 0, _res.v0);
}
lean_dec(v_a_1173_);
lean_dec_ref(v_a_1172_);
lean_dec(v_a_1171_);
lean_dec_ref(v_a_1170_);
return v_res_1175_;
}
}
static lean_object* _init_l_List_forIn_x27_loop___at___00Lean_MVarId_clearImplDetails_spec__1___redArg___closed__1(void){
_start:
{
lean_object* v___x_1177_; lean_object* v___x_1178_; 
v___x_1177_ = ((lean_object*)(l_List_forIn_x27_loop___at___00Lean_MVarId_clearImplDetails_spec__1___redArg___closed__0));
v___x_1178_ = l_Lean_stringToMessageData(v___x_1177_);
return v___x_1178_;
}
}
static lean_object* _init_l_List_forIn_x27_loop___at___00Lean_MVarId_clearImplDetails_spec__1___redArg___closed__3(void){
_start:
{
lean_object* v___x_1180_; lean_object* v___x_1181_; 
v___x_1180_ = ((lean_object*)(l_List_forIn_x27_loop___at___00Lean_MVarId_clearImplDetails_spec__1___redArg___closed__2));
v___x_1181_ = l_Lean_stringToMessageData(v___x_1180_);
return v___x_1181_;
}
}
static lean_object* _init_l_List_forIn_x27_loop___at___00Lean_MVarId_clearImplDetails_spec__1___redArg___closed__5(void){
_start:
{
lean_object* v___x_1183_; lean_object* v___x_1184_; 
v___x_1183_ = ((lean_object*)(l_List_forIn_x27_loop___at___00Lean_MVarId_clearImplDetails_spec__1___redArg___closed__4));
v___x_1184_ = l_Lean_stringToMessageData(v___x_1183_);
return v___x_1184_;
}
}
LEAN_EXPORT struct lean_results_1 l_List_forIn_x27_loop___at___00Lean_MVarId_clearImplDetails_spec__1___redArg(lean_object* v_as_x27_1185_, lean_object* v_b_1186_, lean_object* v___y_1187_, lean_object* v___y_1188_, lean_object* v___y_1189_, lean_object* v___y_1190_){
_start:
{
if (!lean_is_scalar(v_as_x27_1185_))
{
lean_object* v_head_1193_; lean_object* v_tail_1194_; lean_object* v___y_1195_; uint8_t v___y_1196_; 
v_head_1193_ = lean_ctor_get(v_as_x27_1185_, 0);
v_tail_1194_ = lean_ctor_get(v_as_x27_1185_, 1);
lean_inc(v_head_1193_);
lean_inc(v_b_1186_);
{
struct lean_results_1 _res = l_Lean_MVarId_clear(v_b_1186_, v_head_1193_, v___y_1187_, v___y_1188_, v___y_1189_, v___y_1190_);
v___y_1195_ = _res.v0;
v___y_1196_ = _res.v1;
}
if (v___y_1196_ == 0)
{
lean_dec(v_b_1186_);
v_as_x27_1185_ = v_tail_1194_;
v_b_1186_ = v___y_1195_;
goto _start;
}
else
{
uint8_t v___x_1199_; 
v___x_1199_ = l_Lean_Exception_isInterrupt(v___y_1195_);
if (v___x_1199_ == 0)
{
uint8_t v___x_1200_; 
lean_inc(v___y_1195_);
v___x_1200_ = l_Lean_Exception_isRuntime(v___y_1195_);
if (v___x_1200_ == 0)
{
lean_object* v___y_1201_; uint8_t v___y_1202_; 
lean_dec(v___y_1195_);
lean_inc(v_head_1193_);
{
struct lean_results_1 _res = l_Lean_FVarId_getDecl___redArg(v_head_1193_, v___y_1187_, v___y_1189_, v___y_1190_);
v___y_1201_ = _res.v0;
v___y_1202_ = _res.v1;
}
if (v___y_1202_ == 0)
{
uint8_t v___x_1203_; 
v___x_1203_ = l_Lean_LocalDecl_isAuxDecl(v___y_1201_);
if (v___x_1203_ == 0)
{
lean_dec(v___y_1201_);
v_as_x27_1185_ = v_tail_1194_;
goto _start;
}
else
{
lean_object* v___x_1206_; lean_object* v___x_1207_; lean_object* v___x_1208_; lean_object* v___x_1209_; lean_object* v___x_1210_; lean_object* v___x_1211_; lean_object* v___x_1212_; lean_object* v___x_1213_; lean_object* v___x_1214_; lean_object* v___x_1215_; lean_object* v___x_1216_; lean_object* v___x_1217_; lean_object* v___y_1218_; uint8_t v___y_1219_; 
v___x_1206_ = l_Lean_LocalDecl_userName(v___y_1201_);
lean_dec(v___y_1201_);
v___x_1207_ = ((lean_object*)(l_Lean_MVarId_ensureNoMVar___closed__1));
lean_inc(v_b_1186_);
v___x_1208_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1208_, 0, v_b_1186_);
v___x_1209_ = lean_obj_once(&l_List_forIn_x27_loop___at___00Lean_MVarId_clearImplDetails_spec__1___redArg___closed__1, &l_List_forIn_x27_loop___at___00Lean_MVarId_clearImplDetails_spec__1___redArg___closed__1_once, _init_l_List_forIn_x27_loop___at___00Lean_MVarId_clearImplDetails_spec__1___redArg___closed__1);
v___x_1210_ = l_Lean_MessageData_ofName(v___x_1206_);
lean_inc_ref(v___x_1210_);
v___x_1211_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1211_, 0, v___x_1209_);
lean_ctor_set(v___x_1211_, 1, v___x_1210_);
v___x_1212_ = lean_obj_once(&l_List_forIn_x27_loop___at___00Lean_MVarId_clearImplDetails_spec__1___redArg___closed__3, &l_List_forIn_x27_loop___at___00Lean_MVarId_clearImplDetails_spec__1___redArg___closed__3_once, _init_l_List_forIn_x27_loop___at___00Lean_MVarId_clearImplDetails_spec__1___redArg___closed__3);
v___x_1213_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1213_, 0, v___x_1211_);
lean_ctor_set(v___x_1213_, 1, v___x_1212_);
v___x_1214_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1214_, 0, v___x_1213_);
lean_ctor_set(v___x_1214_, 1, v___x_1210_);
v___x_1215_ = lean_obj_once(&l_List_forIn_x27_loop___at___00Lean_MVarId_clearImplDetails_spec__1___redArg___closed__5, &l_List_forIn_x27_loop___at___00Lean_MVarId_clearImplDetails_spec__1___redArg___closed__5_once, _init_l_List_forIn_x27_loop___at___00Lean_MVarId_clearImplDetails_spec__1___redArg___closed__5);
v___x_1216_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1216_, 0, v___x_1214_);
lean_ctor_set(v___x_1216_, 1, v___x_1215_);
v___x_1217_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1217_, 0, v___x_1216_);
{
struct lean_results_1 _res = l_Lean_Meta_throwTacticEx___redArg(v___x_1207_, v___x_1208_, v___x_1217_, v___y_1187_, v___y_1188_, v___y_1189_, v___y_1190_);
v___y_1218_ = _res.v0;
v___y_1219_ = _res.v1;
}
lean_dec_ref_known(v___x_1217_, 1);
if (v___y_1219_ == 0)
{
lean_dec(v___y_1218_);
v_as_x27_1185_ = v_tail_1194_;
goto _start;
}
else
{
uint8_t v_tag_1222_; 
lean_dec(v_b_1186_);
v_tag_1222_ = 1;
struct lean_results_1 _res = {v___y_1218_, v_tag_1222_};
return _res;
}
}
}
else
{
uint8_t v_tag_1223_; 
lean_dec(v_b_1186_);
v_tag_1223_ = 1;
struct lean_results_1 _res = {v___y_1201_, v_tag_1223_};
return _res;
}
}
else
{
lean_dec(v_b_1186_);
struct lean_results_1 _res = {v___y_1195_, v___y_1196_};
return _res;
}
}
else
{
lean_dec(v_b_1186_);
struct lean_results_1 _res = {v___y_1195_, v___y_1196_};
return _res;
}
}
}
else
{
uint8_t v_tag_1192_; 
v_tag_1192_ = 0;
struct lean_results_1 _res = {v_b_1186_, v_tag_1192_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00Lean_MVarId_clearImplDetails_spec__1___redArg___boxed(lean_object* v_as_x27_1224_, lean_object* v_b_1225_, lean_object* v___y_1226_, lean_object* v___y_1227_, lean_object* v___y_1228_, lean_object* v___y_1229_, lean_object* v___y_1230_){
_start:
{
lean_object* v_res_1231_; 
{
struct lean_results_1 _res = l_List_forIn_x27_loop___at___00Lean_MVarId_clearImplDetails_spec__1___redArg(v_as_x27_1224_, v_b_1225_, v___y_1226_, v___y_1227_, v___y_1228_, v___y_1229_);
v_res_1231_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1231_, 0, _res.v0);
}
lean_dec(v___y_1229_);
lean_dec_ref(v___y_1228_);
lean_dec(v___y_1227_);
lean_dec_ref(v___y_1226_);
lean_dec(v_as_x27_1224_);
return v_res_1231_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_MVarId_clearImplDetails_spec__0_spec__0_spec__2_spec__4___redArg(lean_object* v_as_1232_, size_t v_sz_1233_, size_t v_i_1234_, lean_object* v_b_1235_){
_start:
{
uint8_t v___x_1237_; 
v___x_1237_ = lean_usize_dec_lt(v_i_1234_, v_sz_1233_);
if (v___x_1237_ == 0)
{
uint8_t v_tag_1238_; 
v_tag_1238_ = 0;
struct lean_results_1 _res = {v_b_1235_, v_tag_1238_};
return _res;
}
else
{
lean_object* v_snd_1239_; lean_object* v___x_1241_; uint8_t v_isShared_1242_; uint8_t v_isSharedCheck_1258_; 
v_snd_1239_ = lean_ctor_get(v_b_1235_, 1);
v_isSharedCheck_1258_ = !lean_is_exclusive(v_b_1235_);
if (v_isSharedCheck_1258_ == 0)
{
lean_object* v_unused_1259_; 
v_unused_1259_ = lean_ctor_get(v_b_1235_, 0);
lean_dec(v_unused_1259_);
v___x_1241_ = v_b_1235_;
v_isShared_1242_ = v_isSharedCheck_1258_;
goto v_resetjp_1240_;
}
else
{
lean_inc(v_snd_1239_);
lean_dec(v_b_1235_);
v___x_1241_ = lean_box(0);
v_isShared_1242_ = v_isSharedCheck_1258_;
goto v_resetjp_1240_;
}
v_resetjp_1240_:
{
lean_object* v___x_1243_; lean_object* v_a_1245_; lean_object* v_a_1253_; 
v___x_1243_ = lean_box(0);
v_a_1253_ = lean_array_uget_borrowed(v_as_1232_, v_i_1234_);
if (!lean_is_scalar(v_a_1253_))
{
lean_object* v_val_1254_; uint8_t v___x_1255_; 
v_val_1254_ = lean_ctor_get(v_a_1253_, 0);
v___x_1255_ = l_Lean_LocalDecl_isImplementationDetail(v_val_1254_);
if (v___x_1255_ == 0)
{
v_a_1245_ = v_snd_1239_;
goto v___jp_1244_;
}
else
{
lean_object* v___x_1256_; lean_object* v___x_1257_; 
v___x_1256_ = l_Lean_LocalDecl_fvarId(v_val_1254_);
v___x_1257_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1257_, 0, v___x_1256_);
lean_ctor_set(v___x_1257_, 1, v_snd_1239_);
v_a_1245_ = v___x_1257_;
goto v___jp_1244_;
}
}
else
{
v_a_1245_ = v_snd_1239_;
goto v___jp_1244_;
}
v___jp_1244_:
{
lean_object* v___x_1247_; 
if (v_isShared_1242_ == 0)
{
lean_ctor_set(v___x_1241_, 1, v_a_1245_);
lean_ctor_set(v___x_1241_, 0, v___x_1243_);
v___x_1247_ = v___x_1241_;
goto v_reusejp_1246_;
}
else
{
lean_object* v_reuseFailAlloc_1252_; 
v_reuseFailAlloc_1252_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1252_, 0, v___x_1243_);
lean_ctor_set(v_reuseFailAlloc_1252_, 1, v_a_1245_);
v___x_1247_ = v_reuseFailAlloc_1252_;
goto v_reusejp_1246_;
}
v_reusejp_1246_:
{
size_t v___x_1248_; size_t v___x_1249_; 
v___x_1248_ = ((size_t)1ULL);
v___x_1249_ = lean_usize_add(v_i_1234_, v___x_1248_);
v_i_1234_ = v___x_1249_;
v_b_1235_ = v___x_1247_;
goto _start;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_MVarId_clearImplDetails_spec__0_spec__0_spec__2_spec__4___redArg___boxed(lean_object* v_as_1260_, lean_object* v_sz_1261_, lean_object* v_i_1262_, lean_object* v_b_1263_, lean_object* v___y_1264_){
_start:
{
size_t v_sz_boxed_1265_; size_t v_i_boxed_1266_; lean_object* v_res_1267_; 
v_sz_boxed_1265_ = lean_unbox_usize(v_sz_1261_);
lean_dec(v_sz_1261_);
v_i_boxed_1266_ = lean_unbox_usize(v_i_1262_);
lean_dec(v_i_1262_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_MVarId_clearImplDetails_spec__0_spec__0_spec__2_spec__4___redArg(v_as_1260_, v_sz_boxed_1265_, v_i_boxed_1266_, v_b_1263_);
v_res_1267_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1267_, 0, _res.v0);
}
lean_dec_ref(v_as_1260_);
return v_res_1267_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_MVarId_clearImplDetails_spec__0_spec__0_spec__2(lean_object* v_as_1268_, size_t v_sz_1269_, size_t v_i_1270_, lean_object* v_b_1271_, lean_object* v___y_1272_, lean_object* v___y_1273_, lean_object* v___y_1274_, lean_object* v___y_1275_){
_start:
{
uint8_t v___x_1277_; 
v___x_1277_ = lean_usize_dec_lt(v_i_1270_, v_sz_1269_);
if (v___x_1277_ == 0)
{
uint8_t v_tag_1278_; 
v_tag_1278_ = 0;
struct lean_results_1 _res = {v_b_1271_, v_tag_1278_};
return _res;
}
else
{
lean_object* v_snd_1279_; lean_object* v___x_1281_; uint8_t v_isShared_1282_; uint8_t v_isSharedCheck_1298_; 
v_snd_1279_ = lean_ctor_get(v_b_1271_, 1);
v_isSharedCheck_1298_ = !lean_is_exclusive(v_b_1271_);
if (v_isSharedCheck_1298_ == 0)
{
lean_object* v_unused_1299_; 
v_unused_1299_ = lean_ctor_get(v_b_1271_, 0);
lean_dec(v_unused_1299_);
v___x_1281_ = v_b_1271_;
v_isShared_1282_ = v_isSharedCheck_1298_;
goto v_resetjp_1280_;
}
else
{
lean_inc(v_snd_1279_);
lean_dec(v_b_1271_);
v___x_1281_ = lean_box(0);
v_isShared_1282_ = v_isSharedCheck_1298_;
goto v_resetjp_1280_;
}
v_resetjp_1280_:
{
lean_object* v___x_1283_; lean_object* v_a_1285_; lean_object* v_a_1293_; 
v___x_1283_ = lean_box(0);
v_a_1293_ = lean_array_uget_borrowed(v_as_1268_, v_i_1270_);
if (!lean_is_scalar(v_a_1293_))
{
lean_object* v_val_1294_; uint8_t v___x_1295_; 
v_val_1294_ = lean_ctor_get(v_a_1293_, 0);
v___x_1295_ = l_Lean_LocalDecl_isImplementationDetail(v_val_1294_);
if (v___x_1295_ == 0)
{
v_a_1285_ = v_snd_1279_;
goto v___jp_1284_;
}
else
{
lean_object* v___x_1296_; lean_object* v___x_1297_; 
v___x_1296_ = l_Lean_LocalDecl_fvarId(v_val_1294_);
v___x_1297_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1297_, 0, v___x_1296_);
lean_ctor_set(v___x_1297_, 1, v_snd_1279_);
v_a_1285_ = v___x_1297_;
goto v___jp_1284_;
}
}
else
{
v_a_1285_ = v_snd_1279_;
goto v___jp_1284_;
}
v___jp_1284_:
{
lean_object* v___x_1287_; 
if (v_isShared_1282_ == 0)
{
lean_ctor_set(v___x_1281_, 1, v_a_1285_);
lean_ctor_set(v___x_1281_, 0, v___x_1283_);
v___x_1287_ = v___x_1281_;
goto v_reusejp_1286_;
}
else
{
lean_object* v_reuseFailAlloc_1292_; 
v_reuseFailAlloc_1292_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1292_, 0, v___x_1283_);
lean_ctor_set(v_reuseFailAlloc_1292_, 1, v_a_1285_);
v___x_1287_ = v_reuseFailAlloc_1292_;
goto v_reusejp_1286_;
}
v_reusejp_1286_:
{
size_t v___x_1288_; size_t v___x_1289_; 
v___x_1288_ = ((size_t)1ULL);
v___x_1289_ = lean_usize_add(v_i_1270_, v___x_1288_);
return l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_MVarId_clearImplDetails_spec__0_spec__0_spec__2_spec__4___redArg(v_as_1268_, v_sz_1269_, v___x_1289_, v___x_1287_);
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_MVarId_clearImplDetails_spec__0_spec__0_spec__2___boxed(lean_object* v_as_1300_, lean_object* v_sz_1301_, lean_object* v_i_1302_, lean_object* v_b_1303_, lean_object* v___y_1304_, lean_object* v___y_1305_, lean_object* v___y_1306_, lean_object* v___y_1307_, lean_object* v___y_1308_){
_start:
{
size_t v_sz_boxed_1309_; size_t v_i_boxed_1310_; lean_object* v_res_1311_; 
v_sz_boxed_1309_ = lean_unbox_usize(v_sz_1301_);
lean_dec(v_sz_1301_);
v_i_boxed_1310_ = lean_unbox_usize(v_i_1302_);
lean_dec(v_i_1302_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_MVarId_clearImplDetails_spec__0_spec__0_spec__2(v_as_1300_, v_sz_boxed_1309_, v_i_boxed_1310_, v_b_1303_, v___y_1304_, v___y_1305_, v___y_1306_, v___y_1307_);
v_res_1311_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1311_, 0, _res.v0);
}
lean_dec(v___y_1307_);
lean_dec_ref(v___y_1306_);
lean_dec(v___y_1305_);
lean_dec_ref(v___y_1304_);
lean_dec_ref(v_as_1300_);
return v_res_1311_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_MVarId_clearImplDetails_spec__0_spec__0(lean_object* v_init_1312_, lean_object* v_n_1313_, lean_object* v_b_1314_, lean_object* v___y_1315_, lean_object* v___y_1316_, lean_object* v___y_1317_, lean_object* v___y_1318_){
_start:
{
if (lean_ptr_tag(v_n_1313_) == 0)
{
lean_object* v_cs_1320_; lean_object* v___x_1321_; lean_object* v___x_1322_; size_t v_sz_1323_; size_t v___x_1324_; lean_object* v___y_1325_; uint8_t v___y_1326_; 
v_cs_1320_ = lean_ctor_get(v_n_1313_, 0);
v___x_1321_ = lean_box(0);
v___x_1322_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1322_, 0, v___x_1321_);
lean_ctor_set(v___x_1322_, 1, v_b_1314_);
v_sz_1323_ = lean_array_size(v_cs_1320_);
v___x_1324_ = ((size_t)0ULL);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_MVarId_clearImplDetails_spec__0_spec__0_spec__1(v_init_1312_, v_cs_1320_, v_sz_1323_, v___x_1324_, v___x_1322_, v___y_1315_, v___y_1316_, v___y_1317_, v___y_1318_);
v___y_1325_ = _res.v0;
v___y_1326_ = _res.v1;
}
if (v___y_1326_ == 0)
{
lean_object* v_fst_1327_; 
v_fst_1327_ = lean_ctor_get(v___y_1325_, 0);
if (!lean_is_scalar(v_fst_1327_))
{
lean_object* v_val_1331_; uint8_t v_tag_1332_; 
lean_inc_ref(v_fst_1327_);
lean_dec(v___y_1325_);
v_val_1331_ = lean_ctor_get(v_fst_1327_, 0);
lean_inc(v_val_1331_);
lean_dec_ref_known(v_fst_1327_, 1);
v_tag_1332_ = 0;
struct lean_results_1 _res = {v_val_1331_, v_tag_1332_};
return _res;
}
else
{
lean_object* v_snd_1328_; lean_object* v___x_1329_; uint8_t v_tag_1330_; 
v_snd_1328_ = lean_ctor_get(v___y_1325_, 1);
lean_inc(v_snd_1328_);
lean_dec(v___y_1325_);
v___x_1329_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1329_, 0, v_snd_1328_);
v_tag_1330_ = 0;
struct lean_results_1 _res = {v___x_1329_, v_tag_1330_};
return _res;
}
}
else
{
uint8_t v_tag_1333_; 
v_tag_1333_ = 1;
struct lean_results_1 _res = {v___y_1325_, v_tag_1333_};
return _res;
}
}
else
{
lean_object* v_vs_1334_; lean_object* v___x_1335_; lean_object* v___x_1336_; size_t v_sz_1337_; size_t v___x_1338_; lean_object* v___y_1339_; uint8_t v___y_1340_; 
v_vs_1334_ = lean_ctor_get(v_n_1313_, 0);
v___x_1335_ = lean_box(0);
v___x_1336_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1336_, 0, v___x_1335_);
lean_ctor_set(v___x_1336_, 1, v_b_1314_);
v_sz_1337_ = lean_array_size(v_vs_1334_);
v___x_1338_ = ((size_t)0ULL);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_MVarId_clearImplDetails_spec__0_spec__0_spec__2(v_vs_1334_, v_sz_1337_, v___x_1338_, v___x_1336_, v___y_1315_, v___y_1316_, v___y_1317_, v___y_1318_);
v___y_1339_ = _res.v0;
v___y_1340_ = _res.v1;
}
if (v___y_1340_ == 0)
{
lean_object* v_fst_1341_; 
v_fst_1341_ = lean_ctor_get(v___y_1339_, 0);
if (!lean_is_scalar(v_fst_1341_))
{
lean_object* v_val_1345_; uint8_t v_tag_1346_; 
lean_inc_ref(v_fst_1341_);
lean_dec(v___y_1339_);
v_val_1345_ = lean_ctor_get(v_fst_1341_, 0);
lean_inc(v_val_1345_);
lean_dec_ref_known(v_fst_1341_, 1);
v_tag_1346_ = 0;
struct lean_results_1 _res = {v_val_1345_, v_tag_1346_};
return _res;
}
else
{
lean_object* v_snd_1342_; lean_object* v___x_1343_; uint8_t v_tag_1344_; 
v_snd_1342_ = lean_ctor_get(v___y_1339_, 1);
lean_inc(v_snd_1342_);
lean_dec(v___y_1339_);
v___x_1343_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1343_, 0, v_snd_1342_);
v_tag_1344_ = 0;
struct lean_results_1 _res = {v___x_1343_, v_tag_1344_};
return _res;
}
}
else
{
uint8_t v_tag_1347_; 
v_tag_1347_ = 1;
struct lean_results_1 _res = {v___y_1339_, v_tag_1347_};
return _res;
}
}
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_MVarId_clearImplDetails_spec__0_spec__0_spec__1(lean_object* v_init_1348_, lean_object* v_as_1349_, size_t v_sz_1350_, size_t v_i_1351_, lean_object* v_b_1352_, lean_object* v___y_1353_, lean_object* v___y_1354_, lean_object* v___y_1355_, lean_object* v___y_1356_){
_start:
{
uint8_t v___x_1358_; 
v___x_1358_ = lean_usize_dec_lt(v_i_1351_, v_sz_1350_);
if (v___x_1358_ == 0)
{
uint8_t v_tag_1359_; 
v_tag_1359_ = 0;
struct lean_results_1 _res = {v_b_1352_, v_tag_1359_};
return _res;
}
else
{
lean_object* v_snd_1360_; lean_object* v___x_1362_; uint8_t v_isShared_1363_; uint8_t v_isSharedCheck_1382_; 
v_snd_1360_ = lean_ctor_get(v_b_1352_, 1);
v_isSharedCheck_1382_ = !lean_is_exclusive(v_b_1352_);
if (v_isSharedCheck_1382_ == 0)
{
lean_object* v_unused_1383_; 
v_unused_1383_ = lean_ctor_get(v_b_1352_, 0);
lean_dec(v_unused_1383_);
v___x_1362_ = v_b_1352_;
v_isShared_1363_ = v_isSharedCheck_1382_;
goto v_resetjp_1361_;
}
else
{
lean_inc(v_snd_1360_);
lean_dec(v_b_1352_);
v___x_1362_ = lean_box(0);
v_isShared_1363_ = v_isSharedCheck_1382_;
goto v_resetjp_1361_;
}
v_resetjp_1361_:
{
lean_object* v___x_1364_; lean_object* v_a_1365_; lean_object* v___y_1366_; uint8_t v___y_1367_; 
v___x_1364_ = lean_box(0);
v_a_1365_ = lean_array_uget_borrowed(v_as_1349_, v_i_1351_);
lean_inc(v_snd_1360_);
{
struct lean_results_1 _res = l_Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_MVarId_clearImplDetails_spec__0_spec__0(v_init_1348_, v_a_1365_, v_snd_1360_, v___y_1353_, v___y_1354_, v___y_1355_, v___y_1356_);
v___y_1366_ = _res.v0;
v___y_1367_ = _res.v1;
}
if (v___y_1367_ == 0)
{
if (lean_obj_tag(v___y_1366_) == 0)
{
lean_object* v___x_1368_; lean_object* v___x_1370_; 
v___x_1368_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1368_, 0, v___y_1366_);
if (v_isShared_1363_ == 0)
{
lean_ctor_set(v___x_1362_, 0, v___x_1368_);
v___x_1370_ = v___x_1362_;
goto v_reusejp_1369_;
}
else
{
lean_object* v_reuseFailAlloc_1372_; 
v_reuseFailAlloc_1372_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1372_, 0, v___x_1368_);
lean_ctor_set(v_reuseFailAlloc_1372_, 1, v_snd_1360_);
v___x_1370_ = v_reuseFailAlloc_1372_;
goto v_reusejp_1369_;
}
v_reusejp_1369_:
{
uint8_t v_tag_1371_; 
v_tag_1371_ = 0;
struct lean_results_1 _res = {v___x_1370_, v_tag_1371_};
return _res;
}
}
else
{
lean_object* v_a_1373_; lean_object* v___x_1375_; 
lean_dec(v_snd_1360_);
v_a_1373_ = lean_ctor_get(v___y_1366_, 0);
lean_inc(v_a_1373_);
lean_dec_ref_known(v___y_1366_, 1);
if (v_isShared_1363_ == 0)
{
lean_ctor_set(v___x_1362_, 1, v_a_1373_);
lean_ctor_set(v___x_1362_, 0, v___x_1364_);
v___x_1375_ = v___x_1362_;
goto v_reusejp_1374_;
}
else
{
lean_object* v_reuseFailAlloc_1380_; 
v_reuseFailAlloc_1380_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1380_, 0, v___x_1364_);
lean_ctor_set(v_reuseFailAlloc_1380_, 1, v_a_1373_);
v___x_1375_ = v_reuseFailAlloc_1380_;
goto v_reusejp_1374_;
}
v_reusejp_1374_:
{
size_t v___x_1376_; size_t v___x_1377_; 
v___x_1376_ = ((size_t)1ULL);
v___x_1377_ = lean_usize_add(v_i_1351_, v___x_1376_);
v_i_1351_ = v___x_1377_;
v_b_1352_ = v___x_1375_;
goto _start;
}
}
}
else
{
uint8_t v_tag_1381_; 
lean_del_object(v___x_1362_);
lean_dec(v_snd_1360_);
v_tag_1381_ = 1;
struct lean_results_1 _res = {v___y_1366_, v_tag_1381_};
return _res;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_MVarId_clearImplDetails_spec__0_spec__0_spec__1___boxed(lean_object* v_init_1384_, lean_object* v_as_1385_, lean_object* v_sz_1386_, lean_object* v_i_1387_, lean_object* v_b_1388_, lean_object* v___y_1389_, lean_object* v___y_1390_, lean_object* v___y_1391_, lean_object* v___y_1392_, lean_object* v___y_1393_){
_start:
{
size_t v_sz_boxed_1394_; size_t v_i_boxed_1395_; lean_object* v_res_1396_; 
v_sz_boxed_1394_ = lean_unbox_usize(v_sz_1386_);
lean_dec(v_sz_1386_);
v_i_boxed_1395_ = lean_unbox_usize(v_i_1387_);
lean_dec(v_i_1387_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_MVarId_clearImplDetails_spec__0_spec__0_spec__1(v_init_1384_, v_as_1385_, v_sz_boxed_1394_, v_i_boxed_1395_, v_b_1388_, v___y_1389_, v___y_1390_, v___y_1391_, v___y_1392_);
v_res_1396_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1396_, 0, _res.v0);
}
lean_dec(v___y_1392_);
lean_dec_ref(v___y_1391_);
lean_dec(v___y_1390_);
lean_dec_ref(v___y_1389_);
lean_dec_ref(v_as_1385_);
lean_dec(v_init_1384_);
return v_res_1396_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_MVarId_clearImplDetails_spec__0_spec__0___boxed(lean_object* v_init_1397_, lean_object* v_n_1398_, lean_object* v_b_1399_, lean_object* v___y_1400_, lean_object* v___y_1401_, lean_object* v___y_1402_, lean_object* v___y_1403_, lean_object* v___y_1404_){
_start:
{
lean_object* v_res_1405_; 
{
struct lean_results_1 _res = l_Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_MVarId_clearImplDetails_spec__0_spec__0(v_init_1397_, v_n_1398_, v_b_1399_, v___y_1400_, v___y_1401_, v___y_1402_, v___y_1403_);
v_res_1405_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1405_, 0, _res.v0);
}
lean_dec(v___y_1403_);
lean_dec_ref(v___y_1402_);
lean_dec(v___y_1401_);
lean_dec_ref(v___y_1400_);
lean_dec_ref(v_n_1398_);
lean_dec(v_init_1397_);
return v_res_1405_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_MVarId_clearImplDetails_spec__0_spec__1_spec__4___redArg(lean_object* v_as_1406_, size_t v_sz_1407_, size_t v_i_1408_, lean_object* v_b_1409_){
_start:
{
uint8_t v___x_1411_; 
v___x_1411_ = lean_usize_dec_lt(v_i_1408_, v_sz_1407_);
if (v___x_1411_ == 0)
{
uint8_t v_tag_1412_; 
v_tag_1412_ = 0;
struct lean_results_1 _res = {v_b_1409_, v_tag_1412_};
return _res;
}
else
{
lean_object* v_snd_1413_; lean_object* v___x_1415_; uint8_t v_isShared_1416_; uint8_t v_isSharedCheck_1432_; 
v_snd_1413_ = lean_ctor_get(v_b_1409_, 1);
v_isSharedCheck_1432_ = !lean_is_exclusive(v_b_1409_);
if (v_isSharedCheck_1432_ == 0)
{
lean_object* v_unused_1433_; 
v_unused_1433_ = lean_ctor_get(v_b_1409_, 0);
lean_dec(v_unused_1433_);
v___x_1415_ = v_b_1409_;
v_isShared_1416_ = v_isSharedCheck_1432_;
goto v_resetjp_1414_;
}
else
{
lean_inc(v_snd_1413_);
lean_dec(v_b_1409_);
v___x_1415_ = lean_box(0);
v_isShared_1416_ = v_isSharedCheck_1432_;
goto v_resetjp_1414_;
}
v_resetjp_1414_:
{
lean_object* v___x_1417_; lean_object* v_a_1419_; lean_object* v_a_1427_; 
v___x_1417_ = lean_box(0);
v_a_1427_ = lean_array_uget_borrowed(v_as_1406_, v_i_1408_);
if (!lean_is_scalar(v_a_1427_))
{
lean_object* v_val_1428_; uint8_t v___x_1429_; 
v_val_1428_ = lean_ctor_get(v_a_1427_, 0);
v___x_1429_ = l_Lean_LocalDecl_isImplementationDetail(v_val_1428_);
if (v___x_1429_ == 0)
{
v_a_1419_ = v_snd_1413_;
goto v___jp_1418_;
}
else
{
lean_object* v___x_1430_; lean_object* v___x_1431_; 
v___x_1430_ = l_Lean_LocalDecl_fvarId(v_val_1428_);
v___x_1431_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1431_, 0, v___x_1430_);
lean_ctor_set(v___x_1431_, 1, v_snd_1413_);
v_a_1419_ = v___x_1431_;
goto v___jp_1418_;
}
}
else
{
v_a_1419_ = v_snd_1413_;
goto v___jp_1418_;
}
v___jp_1418_:
{
lean_object* v___x_1421_; 
if (v_isShared_1416_ == 0)
{
lean_ctor_set(v___x_1415_, 1, v_a_1419_);
lean_ctor_set(v___x_1415_, 0, v___x_1417_);
v___x_1421_ = v___x_1415_;
goto v_reusejp_1420_;
}
else
{
lean_object* v_reuseFailAlloc_1426_; 
v_reuseFailAlloc_1426_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1426_, 0, v___x_1417_);
lean_ctor_set(v_reuseFailAlloc_1426_, 1, v_a_1419_);
v___x_1421_ = v_reuseFailAlloc_1426_;
goto v_reusejp_1420_;
}
v_reusejp_1420_:
{
size_t v___x_1422_; size_t v___x_1423_; 
v___x_1422_ = ((size_t)1ULL);
v___x_1423_ = lean_usize_add(v_i_1408_, v___x_1422_);
v_i_1408_ = v___x_1423_;
v_b_1409_ = v___x_1421_;
goto _start;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_MVarId_clearImplDetails_spec__0_spec__1_spec__4___redArg___boxed(lean_object* v_as_1434_, lean_object* v_sz_1435_, lean_object* v_i_1436_, lean_object* v_b_1437_, lean_object* v___y_1438_){
_start:
{
size_t v_sz_boxed_1439_; size_t v_i_boxed_1440_; lean_object* v_res_1441_; 
v_sz_boxed_1439_ = lean_unbox_usize(v_sz_1435_);
lean_dec(v_sz_1435_);
v_i_boxed_1440_ = lean_unbox_usize(v_i_1436_);
lean_dec(v_i_1436_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_MVarId_clearImplDetails_spec__0_spec__1_spec__4___redArg(v_as_1434_, v_sz_boxed_1439_, v_i_boxed_1440_, v_b_1437_);
v_res_1441_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1441_, 0, _res.v0);
}
lean_dec_ref(v_as_1434_);
return v_res_1441_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_MVarId_clearImplDetails_spec__0_spec__1(lean_object* v_as_1442_, size_t v_sz_1443_, size_t v_i_1444_, lean_object* v_b_1445_, lean_object* v___y_1446_, lean_object* v___y_1447_, lean_object* v___y_1448_, lean_object* v___y_1449_){
_start:
{
uint8_t v___x_1451_; 
v___x_1451_ = lean_usize_dec_lt(v_i_1444_, v_sz_1443_);
if (v___x_1451_ == 0)
{
uint8_t v_tag_1452_; 
v_tag_1452_ = 0;
struct lean_results_1 _res = {v_b_1445_, v_tag_1452_};
return _res;
}
else
{
lean_object* v_snd_1453_; lean_object* v___x_1455_; uint8_t v_isShared_1456_; uint8_t v_isSharedCheck_1472_; 
v_snd_1453_ = lean_ctor_get(v_b_1445_, 1);
v_isSharedCheck_1472_ = !lean_is_exclusive(v_b_1445_);
if (v_isSharedCheck_1472_ == 0)
{
lean_object* v_unused_1473_; 
v_unused_1473_ = lean_ctor_get(v_b_1445_, 0);
lean_dec(v_unused_1473_);
v___x_1455_ = v_b_1445_;
v_isShared_1456_ = v_isSharedCheck_1472_;
goto v_resetjp_1454_;
}
else
{
lean_inc(v_snd_1453_);
lean_dec(v_b_1445_);
v___x_1455_ = lean_box(0);
v_isShared_1456_ = v_isSharedCheck_1472_;
goto v_resetjp_1454_;
}
v_resetjp_1454_:
{
lean_object* v___x_1457_; lean_object* v_a_1459_; lean_object* v_a_1467_; 
v___x_1457_ = lean_box(0);
v_a_1467_ = lean_array_uget_borrowed(v_as_1442_, v_i_1444_);
if (!lean_is_scalar(v_a_1467_))
{
lean_object* v_val_1468_; uint8_t v___x_1469_; 
v_val_1468_ = lean_ctor_get(v_a_1467_, 0);
v___x_1469_ = l_Lean_LocalDecl_isImplementationDetail(v_val_1468_);
if (v___x_1469_ == 0)
{
v_a_1459_ = v_snd_1453_;
goto v___jp_1458_;
}
else
{
lean_object* v___x_1470_; lean_object* v___x_1471_; 
v___x_1470_ = l_Lean_LocalDecl_fvarId(v_val_1468_);
v___x_1471_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1471_, 0, v___x_1470_);
lean_ctor_set(v___x_1471_, 1, v_snd_1453_);
v_a_1459_ = v___x_1471_;
goto v___jp_1458_;
}
}
else
{
v_a_1459_ = v_snd_1453_;
goto v___jp_1458_;
}
v___jp_1458_:
{
lean_object* v___x_1461_; 
if (v_isShared_1456_ == 0)
{
lean_ctor_set(v___x_1455_, 1, v_a_1459_);
lean_ctor_set(v___x_1455_, 0, v___x_1457_);
v___x_1461_ = v___x_1455_;
goto v_reusejp_1460_;
}
else
{
lean_object* v_reuseFailAlloc_1466_; 
v_reuseFailAlloc_1466_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1466_, 0, v___x_1457_);
lean_ctor_set(v_reuseFailAlloc_1466_, 1, v_a_1459_);
v___x_1461_ = v_reuseFailAlloc_1466_;
goto v_reusejp_1460_;
}
v_reusejp_1460_:
{
size_t v___x_1462_; size_t v___x_1463_; 
v___x_1462_ = ((size_t)1ULL);
v___x_1463_ = lean_usize_add(v_i_1444_, v___x_1462_);
return l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_MVarId_clearImplDetails_spec__0_spec__1_spec__4___redArg(v_as_1442_, v_sz_1443_, v___x_1463_, v___x_1461_);
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_MVarId_clearImplDetails_spec__0_spec__1___boxed(lean_object* v_as_1474_, lean_object* v_sz_1475_, lean_object* v_i_1476_, lean_object* v_b_1477_, lean_object* v___y_1478_, lean_object* v___y_1479_, lean_object* v___y_1480_, lean_object* v___y_1481_, lean_object* v___y_1482_){
_start:
{
size_t v_sz_boxed_1483_; size_t v_i_boxed_1484_; lean_object* v_res_1485_; 
v_sz_boxed_1483_ = lean_unbox_usize(v_sz_1475_);
lean_dec(v_sz_1475_);
v_i_boxed_1484_ = lean_unbox_usize(v_i_1476_);
lean_dec(v_i_1476_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_MVarId_clearImplDetails_spec__0_spec__1(v_as_1474_, v_sz_boxed_1483_, v_i_boxed_1484_, v_b_1477_, v___y_1478_, v___y_1479_, v___y_1480_, v___y_1481_);
v_res_1485_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1485_, 0, _res.v0);
}
lean_dec(v___y_1481_);
lean_dec_ref(v___y_1480_);
lean_dec(v___y_1479_);
lean_dec_ref(v___y_1478_);
lean_dec_ref(v_as_1474_);
return v_res_1485_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_PersistentArray_forIn___at___00Lean_MVarId_clearImplDetails_spec__0(lean_object* v_t_1486_, lean_object* v_init_1487_, lean_object* v___y_1488_, lean_object* v___y_1489_, lean_object* v___y_1490_, lean_object* v___y_1491_){
_start:
{
lean_object* v_root_1493_; lean_object* v_tail_1494_; lean_object* v___y_1495_; uint8_t v___y_1496_; 
v_root_1493_ = lean_ctor_get(v_t_1486_, 0);
v_tail_1494_ = lean_ctor_get(v_t_1486_, 1);
lean_inc(v_init_1487_);
{
struct lean_results_1 _res = l_Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_MVarId_clearImplDetails_spec__0_spec__0(v_init_1487_, v_root_1493_, v_init_1487_, v___y_1488_, v___y_1489_, v___y_1490_, v___y_1491_);
v___y_1495_ = _res.v0;
v___y_1496_ = _res.v1;
}
lean_dec(v_init_1487_);
if (v___y_1496_ == 0)
{
if (lean_obj_tag(v___y_1495_) == 0)
{
lean_object* v_a_1497_; uint8_t v_tag_1498_; 
v_a_1497_ = lean_ctor_get(v___y_1495_, 0);
lean_inc(v_a_1497_);
lean_dec_ref_known(v___y_1495_, 1);
v_tag_1498_ = 0;
struct lean_results_1 _res = {v_a_1497_, v_tag_1498_};
return _res;
}
else
{
lean_object* v_a_1499_; lean_object* v___x_1500_; lean_object* v___x_1501_; size_t v_sz_1502_; size_t v___x_1503_; lean_object* v___y_1504_; uint8_t v___y_1505_; 
v_a_1499_ = lean_ctor_get(v___y_1495_, 0);
lean_inc(v_a_1499_);
lean_dec_ref_known(v___y_1495_, 1);
v___x_1500_ = lean_box(0);
v___x_1501_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1501_, 0, v___x_1500_);
lean_ctor_set(v___x_1501_, 1, v_a_1499_);
v_sz_1502_ = lean_array_size(v_tail_1494_);
v___x_1503_ = ((size_t)0ULL);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_MVarId_clearImplDetails_spec__0_spec__1(v_tail_1494_, v_sz_1502_, v___x_1503_, v___x_1501_, v___y_1488_, v___y_1489_, v___y_1490_, v___y_1491_);
v___y_1504_ = _res.v0;
v___y_1505_ = _res.v1;
}
if (v___y_1505_ == 0)
{
lean_object* v_fst_1506_; 
v_fst_1506_ = lean_ctor_get(v___y_1504_, 0);
if (!lean_is_scalar(v_fst_1506_))
{
lean_object* v_val_1509_; uint8_t v_tag_1510_; 
lean_inc_ref(v_fst_1506_);
lean_dec(v___y_1504_);
v_val_1509_ = lean_ctor_get(v_fst_1506_, 0);
lean_inc(v_val_1509_);
lean_dec_ref_known(v_fst_1506_, 1);
v_tag_1510_ = 0;
struct lean_results_1 _res = {v_val_1509_, v_tag_1510_};
return _res;
}
else
{
lean_object* v_snd_1507_; uint8_t v_tag_1508_; 
v_snd_1507_ = lean_ctor_get(v___y_1504_, 1);
lean_inc(v_snd_1507_);
lean_dec(v___y_1504_);
v_tag_1508_ = 0;
struct lean_results_1 _res = {v_snd_1507_, v_tag_1508_};
return _res;
}
}
else
{
uint8_t v_tag_1511_; 
v_tag_1511_ = 1;
struct lean_results_1 _res = {v___y_1504_, v_tag_1511_};
return _res;
}
}
}
else
{
uint8_t v_tag_1512_; 
v_tag_1512_ = 1;
struct lean_results_1 _res = {v___y_1495_, v_tag_1512_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forIn___at___00Lean_MVarId_clearImplDetails_spec__0___boxed(lean_object* v_t_1513_, lean_object* v_init_1514_, lean_object* v___y_1515_, lean_object* v___y_1516_, lean_object* v___y_1517_, lean_object* v___y_1518_, lean_object* v___y_1519_){
_start:
{
lean_object* v_res_1520_; 
{
struct lean_results_1 _res = l_Lean_PersistentArray_forIn___at___00Lean_MVarId_clearImplDetails_spec__0(v_t_1513_, v_init_1514_, v___y_1515_, v___y_1516_, v___y_1517_, v___y_1518_);
v_res_1520_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1520_, 0, _res.v0);
}
lean_dec(v___y_1518_);
lean_dec_ref(v___y_1517_);
lean_dec(v___y_1516_);
lean_dec_ref(v___y_1515_);
lean_dec_ref(v_t_1513_);
return v_res_1520_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_clearImplDetails___lam__0(lean_object* v_mvarId_1521_, lean_object* v___x_1522_, lean_object* v___y_1523_, lean_object* v___y_1524_, lean_object* v___y_1525_, lean_object* v___y_1526_){
_start:
{
lean_object* v___y_1528_; uint8_t v___y_1529_; 
lean_inc(v_mvarId_1521_);
{
struct lean_results_1 _res = l_Lean_MVarId_checkNotAssigned(v_mvarId_1521_, v___x_1522_, v___y_1523_, v___y_1524_, v___y_1525_, v___y_1526_);
v___y_1528_ = _res.v0;
v___y_1529_ = _res.v1;
}
if (v___y_1529_ == 0)
{
lean_object* v_lctx_1530_; lean_object* v_decls_1531_; lean_object* v___x_1532_; lean_object* v___y_1533_; uint8_t v___y_1534_; 
lean_dec(v___y_1528_);
v_lctx_1530_ = lean_ctor_get(v___y_1523_, 2);
v_decls_1531_ = lean_ctor_get(v_lctx_1530_, 1);
v___x_1532_ = lean_box(0);
{
struct lean_results_1 _res = l_Lean_PersistentArray_forIn___at___00Lean_MVarId_clearImplDetails_spec__0(v_decls_1531_, v___x_1532_, v___y_1523_, v___y_1524_, v___y_1525_, v___y_1526_);
v___y_1533_ = _res.v0;
v___y_1534_ = _res.v1;
}
if (v___y_1534_ == 0)
{
uint8_t v___x_1535_; 
v___x_1535_ = l_List_isEmpty___redArg(v___y_1533_);
if (v___x_1535_ == 0)
{
lean_object* v___y_1536_; uint8_t v___y_1537_; 
{
struct lean_results_1 _res = l_List_forIn_x27_loop___at___00Lean_MVarId_clearImplDetails_spec__1___redArg(v___y_1533_, v_mvarId_1521_, v___y_1523_, v___y_1524_, v___y_1525_, v___y_1526_);
v___y_1536_ = _res.v0;
v___y_1537_ = _res.v1;
}
lean_dec(v___y_1533_);
struct lean_results_1 _res = {v___y_1536_, v___y_1537_};
return _res;
}
else
{
uint8_t v_tag_1538_; 
lean_dec(v___y_1533_);
v_tag_1538_ = 0;
struct lean_results_1 _res = {v_mvarId_1521_, v_tag_1538_};
return _res;
}
}
else
{
uint8_t v_tag_1539_; 
lean_dec(v_mvarId_1521_);
v_tag_1539_ = 1;
struct lean_results_1 _res = {v___y_1533_, v_tag_1539_};
return _res;
}
}
else
{
uint8_t v_tag_1540_; 
lean_dec(v_mvarId_1521_);
v_tag_1540_ = 1;
struct lean_results_1 _res = {v___y_1528_, v_tag_1540_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_clearImplDetails___lam__0___boxed(lean_object* v_mvarId_1541_, lean_object* v___x_1542_, lean_object* v___y_1543_, lean_object* v___y_1544_, lean_object* v___y_1545_, lean_object* v___y_1546_, lean_object* v___y_1547_){
_start:
{
lean_object* v_res_1548_; 
{
struct lean_results_1 _res = l_Lean_MVarId_clearImplDetails___lam__0(v_mvarId_1541_, v___x_1542_, v___y_1543_, v___y_1544_, v___y_1545_, v___y_1546_);
v_res_1548_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1548_, 0, _res.v0);
}
lean_dec(v___y_1546_);
lean_dec_ref(v___y_1545_);
lean_dec(v___y_1544_);
lean_dec_ref(v___y_1543_);
return v_res_1548_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_clearImplDetails(lean_object* v_mvarId_1553_, lean_object* v_a_1554_, lean_object* v_a_1555_, lean_object* v_a_1556_, lean_object* v_a_1557_){
_start:
{
lean_object* v___x_1559_; lean_object* v___f_1560_; 
v___x_1559_ = ((lean_object*)(l_Lean_MVarId_clearImplDetails___closed__1));
lean_inc(v_mvarId_1553_);
v___f_1560_ = lean_alloc_closure((void*)(l_Lean_MVarId_clearImplDetails___lam__0___boxed), 7, 2);
lean_closure_set(v___f_1560_, 0, v_mvarId_1553_);
lean_closure_set(v___f_1560_, 1, v___x_1559_);
return l_Lean_MVarId_withContext___at___00Lean_MVarId_abstractMVars_spec__1___redArg(v_mvarId_1553_, v___f_1560_, v_a_1554_, v_a_1555_, v_a_1556_, v_a_1557_);
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_clearImplDetails___boxed(lean_object* v_mvarId_1563_, lean_object* v_a_1564_, lean_object* v_a_1565_, lean_object* v_a_1566_, lean_object* v_a_1567_, lean_object* v_a_1568_){
_start:
{
lean_object* v_res_1569_; 
{
struct lean_results_1 _res = l_Lean_MVarId_clearImplDetails(v_mvarId_1563_, v_a_1564_, v_a_1565_, v_a_1566_, v_a_1567_);
v_res_1569_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1569_, 0, _res.v0);
}
lean_dec(v_a_1567_);
lean_dec_ref(v_a_1566_);
lean_dec(v_a_1565_);
lean_dec_ref(v_a_1564_);
return v_res_1569_;
}
}
LEAN_EXPORT struct lean_results_1 l_List_forIn_x27_loop___at___00Lean_MVarId_clearImplDetails_spec__1(lean_object* v_as_1570_, lean_object* v_as_x27_1571_, lean_object* v_b_1572_, lean_object* v_a_1573_, lean_object* v___y_1574_, lean_object* v___y_1575_, lean_object* v___y_1576_, lean_object* v___y_1577_){
_start:
{
return l_List_forIn_x27_loop___at___00Lean_MVarId_clearImplDetails_spec__1___redArg(v_as_x27_1571_, v_b_1572_, v___y_1574_, v___y_1575_, v___y_1576_, v___y_1577_);
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00Lean_MVarId_clearImplDetails_spec__1___boxed(lean_object* v_as_1581_, lean_object* v_as_x27_1582_, lean_object* v_b_1583_, lean_object* v_a_1584_, lean_object* v___y_1585_, lean_object* v___y_1586_, lean_object* v___y_1587_, lean_object* v___y_1588_, lean_object* v___y_1589_){
_start:
{
lean_object* v_res_1590_; 
{
struct lean_results_1 _res = l_List_forIn_x27_loop___at___00Lean_MVarId_clearImplDetails_spec__1(v_as_1581_, v_as_x27_1582_, v_b_1583_, v_a_1584_, v___y_1585_, v___y_1586_, v___y_1587_, v___y_1588_);
v_res_1590_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1590_, 0, _res.v0);
}
lean_dec(v___y_1588_);
lean_dec_ref(v___y_1587_);
lean_dec(v___y_1586_);
lean_dec_ref(v___y_1585_);
lean_dec(v_as_x27_1582_);
lean_dec(v_as_1581_);
return v_res_1590_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_MVarId_clearImplDetails_spec__0_spec__1_spec__4(lean_object* v_as_1591_, size_t v_sz_1592_, size_t v_i_1593_, lean_object* v_b_1594_, lean_object* v___y_1595_, lean_object* v___y_1596_, lean_object* v___y_1597_, lean_object* v___y_1598_){
_start:
{
return l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_MVarId_clearImplDetails_spec__0_spec__1_spec__4___redArg(v_as_1591_, v_sz_1592_, v_i_1593_, v_b_1594_);
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_MVarId_clearImplDetails_spec__0_spec__1_spec__4___boxed(lean_object* v_as_1602_, lean_object* v_sz_1603_, lean_object* v_i_1604_, lean_object* v_b_1605_, lean_object* v___y_1606_, lean_object* v___y_1607_, lean_object* v___y_1608_, lean_object* v___y_1609_, lean_object* v___y_1610_){
_start:
{
size_t v_sz_boxed_1611_; size_t v_i_boxed_1612_; lean_object* v_res_1613_; 
v_sz_boxed_1611_ = lean_unbox_usize(v_sz_1603_);
lean_dec(v_sz_1603_);
v_i_boxed_1612_ = lean_unbox_usize(v_i_1604_);
lean_dec(v_i_1604_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_MVarId_clearImplDetails_spec__0_spec__1_spec__4(v_as_1602_, v_sz_boxed_1611_, v_i_boxed_1612_, v_b_1605_, v___y_1606_, v___y_1607_, v___y_1608_, v___y_1609_);
v_res_1613_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1613_, 0, _res.v0);
}
lean_dec(v___y_1609_);
lean_dec_ref(v___y_1608_);
lean_dec(v___y_1607_);
lean_dec_ref(v___y_1606_);
lean_dec_ref(v_as_1602_);
return v_res_1613_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_MVarId_clearImplDetails_spec__0_spec__0_spec__2_spec__4(lean_object* v_as_1614_, size_t v_sz_1615_, size_t v_i_1616_, lean_object* v_b_1617_, lean_object* v___y_1618_, lean_object* v___y_1619_, lean_object* v___y_1620_, lean_object* v___y_1621_){
_start:
{
return l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_MVarId_clearImplDetails_spec__0_spec__0_spec__2_spec__4___redArg(v_as_1614_, v_sz_1615_, v_i_1616_, v_b_1617_);
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_MVarId_clearImplDetails_spec__0_spec__0_spec__2_spec__4___boxed(lean_object* v_as_1625_, lean_object* v_sz_1626_, lean_object* v_i_1627_, lean_object* v_b_1628_, lean_object* v___y_1629_, lean_object* v___y_1630_, lean_object* v___y_1631_, lean_object* v___y_1632_, lean_object* v___y_1633_){
_start:
{
size_t v_sz_boxed_1634_; size_t v_i_boxed_1635_; lean_object* v_res_1636_; 
v_sz_boxed_1634_ = lean_unbox_usize(v_sz_1626_);
lean_dec(v_sz_1626_);
v_i_boxed_1635_ = lean_unbox_usize(v_i_1627_);
lean_dec(v_i_1627_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_MVarId_clearImplDetails_spec__0_spec__0_spec__2_spec__4(v_as_1625_, v_sz_boxed_1634_, v_i_boxed_1635_, v_b_1628_, v___y_1629_, v___y_1630_, v___y_1631_, v___y_1632_);
v_res_1636_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1636_, 0, _res.v0);
}
lean_dec(v___y_1632_);
lean_dec_ref(v___y_1631_);
lean_dec(v___y_1630_);
lean_dec_ref(v___y_1629_);
lean_dec_ref(v_as_1625_);
return v_res_1636_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_eraseIrrelevantMData___lam__0(lean_object* v_e_1637_, lean_object* v___y_1638_, lean_object* v___y_1639_){
_start:
{
switch(lean_ptr_tag(v_e_1637_))
{
case 8:
{
lean_object* v___x_1641_; uint8_t v_tag_1642_; 
v___x_1641_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1641_, 0, v_e_1637_);
v_tag_1642_ = 0;
struct lean_results_1 _res = {v___x_1641_, v_tag_1642_};
return _res;
}
case 6:
{
lean_object* v___x_1643_; uint8_t v_tag_1644_; 
v___x_1643_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1643_, 0, v_e_1637_);
v_tag_1644_ = 0;
struct lean_results_1 _res = {v___x_1643_, v_tag_1644_};
return _res;
}
case 10:
{
lean_object* v_expr_1645_; lean_object* v___x_1646_; uint8_t v_tag_1647_; 
v_expr_1645_ = lean_ctor_get(v_e_1637_, 1);
lean_inc_ref(v_expr_1645_);
lean_dec_ref_known(v_e_1637_, 2);
v___x_1646_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1646_, 0, v_expr_1645_);
v_tag_1647_ = 0;
struct lean_results_1 _res = {v___x_1646_, v_tag_1647_};
return _res;
}
default: 
{
lean_object* v___x_1648_; lean_object* v___x_1649_; uint8_t v_tag_1650_; 
v___x_1648_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1648_, 0, v_e_1637_);
v___x_1649_ = lean_alloc_ctor(2, 1, 0);
lean_ctor_set(v___x_1649_, 0, v___x_1648_);
v_tag_1650_ = 0;
struct lean_results_1 _res = {v___x_1649_, v_tag_1650_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_eraseIrrelevantMData___lam__0___boxed(lean_object* v_e_1651_, lean_object* v___y_1652_, lean_object* v___y_1653_, lean_object* v___y_1654_){
_start:
{
lean_object* v_res_1655_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_eraseIrrelevantMData___lam__0(v_e_1651_, v___y_1652_, v___y_1653_);
v_res_1655_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1655_, 0, _res.v0);
}
lean_dec(v___y_1653_);
lean_dec_ref(v___y_1652_);
return v_res_1655_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_eraseIrrelevantMData___lam__1(lean_object* v_e_1656_, lean_object* v___y_1657_, lean_object* v___y_1658_){
_start:
{
lean_object* v___x_1660_; uint8_t v_tag_1661_; 
v___x_1660_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1660_, 0, v_e_1656_);
v_tag_1661_ = 0;
struct lean_results_1 _res = {v___x_1660_, v_tag_1661_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_eraseIrrelevantMData___lam__1___boxed(lean_object* v_e_1662_, lean_object* v___y_1663_, lean_object* v___y_1664_, lean_object* v___y_1665_){
_start:
{
lean_object* v_res_1666_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_eraseIrrelevantMData___lam__1(v_e_1662_, v___y_1663_, v___y_1664_);
v_res_1666_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1666_, 0, _res.v0);
}
lean_dec(v___y_1664_);
lean_dec_ref(v___y_1663_);
return v_res_1666_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Core_transform___at___00Lean_Meta_Grind_eraseIrrelevantMData_spec__0___lam__0(lean_object* v_00_u03b1_1667_, lean_object* v_x_1668_, lean_object* v___y_1669_, lean_object* v___y_1670_){
_start:
{
lean_object* v___x_1672_; uint8_t v_tag_1673_; 
v___x_1672_ = lean_apply_1(v_x_1668_, lean_box(0));
v_tag_1673_ = 0;
struct lean_results_1 _res = {v___x_1672_, v_tag_1673_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Core_transform___at___00Lean_Meta_Grind_eraseIrrelevantMData_spec__0___lam__0___boxed(lean_object* v_00_u03b1_1674_, lean_object* v_x_1675_, lean_object* v___y_1676_, lean_object* v___y_1677_, lean_object* v___y_1678_){
_start:
{
lean_object* v_res_1679_; 
{
struct lean_results_1 _res = l_Lean_Core_transform___at___00Lean_Meta_Grind_eraseIrrelevantMData_spec__0___lam__0(v_00_u03b1_1674_, v_x_1675_, v___y_1676_, v___y_1677_);
v_res_1679_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1679_, 0, _res.v0);
}
lean_dec(v___y_1677_);
lean_dec_ref(v___y_1676_);
return v_res_1679_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_Grind_eraseIrrelevantMData_spec__0_spec__0___lam__0(lean_object* v_00_u03b1_1680_, lean_object* v_x_1681_, lean_object* v___y_1682_, lean_object* v___y_1683_){
_start:
{
lean_object* v___x_1685_; uint8_t v_tag_1686_; 
v___x_1685_ = lean_apply_1(v_x_1681_, lean_box(0));
v_tag_1686_ = 0;
struct lean_results_1 _res = {v___x_1685_, v_tag_1686_};
return _res;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_Grind_eraseIrrelevantMData_spec__0_spec__0___lam__0___boxed(lean_object* v_00_u03b1_1687_, lean_object* v_x_1688_, lean_object* v___y_1689_, lean_object* v___y_1690_, lean_object* v___y_1691_){
_start:
{
lean_object* v_res_1692_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_Grind_eraseIrrelevantMData_spec__0_spec__0___lam__0(v_00_u03b1_1687_, v_x_1688_, v___y_1689_, v___y_1690_);
v_res_1692_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1692_, 0, _res.v0);
}
lean_dec(v___y_1690_);
lean_dec_ref(v___y_1689_);
return v_res_1692_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_Grind_eraseIrrelevantMData_spec__0_spec__0_spec__1_spec__2___redArg(lean_object* v_a_1693_, lean_object* v_x_1694_){
_start:
{
if (!lean_is_scalar(v_x_1694_))
{
lean_object* v_key_1696_; lean_object* v_value_1697_; lean_object* v_tail_1698_; uint8_t v___x_1699_; 
v_key_1696_ = lean_ctor_get(v_x_1694_, 0);
v_value_1697_ = lean_ctor_get(v_x_1694_, 1);
v_tail_1698_ = lean_ctor_get(v_x_1694_, 2);
v___x_1699_ = l_Lean_ExprStructEq_beq(v_key_1696_, v_a_1693_);
if (v___x_1699_ == 0)
{
v_x_1694_ = v_tail_1698_;
goto _start;
}
else
{
lean_object* v___x_1701_; 
lean_inc(v_value_1697_);
v___x_1701_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1701_, 0, v_value_1697_);
return v___x_1701_;
}
}
else
{
lean_object* v___x_1695_; 
v___x_1695_ = lean_box(0);
return v___x_1695_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_Grind_eraseIrrelevantMData_spec__0_spec__0_spec__1_spec__2___redArg___boxed(lean_object* v_a_1702_, lean_object* v_x_1703_){
_start:
{
lean_object* v_res_1704_; 
v_res_1704_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_Grind_eraseIrrelevantMData_spec__0_spec__0_spec__1_spec__2___redArg(v_a_1702_, v_x_1703_);
lean_dec(v_x_1703_);
lean_dec_ref(v_a_1702_);
return v_res_1704_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_Grind_eraseIrrelevantMData_spec__0_spec__0_spec__1___redArg(lean_object* v_m_1705_, lean_object* v_a_1706_){
_start:
{
lean_object* v_buckets_1707_; lean_object* v___x_1708_; uint64_t v___x_1709_; uint64_t v___x_1710_; uint64_t v___x_1711_; uint64_t v_fold_1712_; uint64_t v___x_1713_; uint64_t v___x_1714_; uint64_t v___x_1715_; size_t v___x_1716_; size_t v___x_1717_; size_t v___x_1718_; size_t v___x_1719_; size_t v___x_1720_; lean_object* v___x_1721_; lean_object* v___x_1722_; 
v_buckets_1707_ = lean_ctor_get(v_m_1705_, 1);
v___x_1708_ = lean_array_get_size(v_buckets_1707_);
v___x_1709_ = l_Lean_ExprStructEq_hash(v_a_1706_);
v___x_1710_ = 32ULL;
v___x_1711_ = lean_uint64_shift_right(v___x_1709_, v___x_1710_);
v_fold_1712_ = lean_uint64_xor(v___x_1709_, v___x_1711_);
v___x_1713_ = 16ULL;
v___x_1714_ = lean_uint64_shift_right(v_fold_1712_, v___x_1713_);
v___x_1715_ = lean_uint64_xor(v_fold_1712_, v___x_1714_);
v___x_1716_ = lean_uint64_to_usize(v___x_1715_);
v___x_1717_ = lean_usize_of_nat(v___x_1708_);
v___x_1718_ = ((size_t)1ULL);
v___x_1719_ = lean_usize_sub(v___x_1717_, v___x_1718_);
v___x_1720_ = lean_usize_land(v___x_1716_, v___x_1719_);
v___x_1721_ = lean_array_uget_borrowed(v_buckets_1707_, v___x_1720_);
v___x_1722_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_Grind_eraseIrrelevantMData_spec__0_spec__0_spec__1_spec__2___redArg(v_a_1706_, v___x_1721_);
return v___x_1722_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_Grind_eraseIrrelevantMData_spec__0_spec__0_spec__1___redArg___boxed(lean_object* v_m_1723_, lean_object* v_a_1724_){
_start:
{
lean_object* v_res_1725_; 
v_res_1725_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_Grind_eraseIrrelevantMData_spec__0_spec__0_spec__1___redArg(v_m_1723_, v_a_1724_);
lean_dec_ref(v_a_1724_);
lean_dec_ref(v_m_1723_);
return v_res_1725_;
}
}
static lean_object* _init_l_Lean_throwMaxRecDepthAt___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_Grind_eraseIrrelevantMData_spec__0_spec__0_spec__4_spec__6___redArg___closed__3(void){
_start:
{
lean_object* v___x_1731_; lean_object* v___x_1732_; 
v___x_1731_ = l_Lean_maxRecDepthErrorMessage;
v___x_1732_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_1732_, 0, v___x_1731_);
return v___x_1732_;
}
}
static lean_object* _init_l_Lean_throwMaxRecDepthAt___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_Grind_eraseIrrelevantMData_spec__0_spec__0_spec__4_spec__6___redArg___closed__4(void){
_start:
{
lean_object* v___x_1733_; lean_object* v___x_1734_; 
v___x_1733_ = lean_obj_once(&l_Lean_throwMaxRecDepthAt___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_Grind_eraseIrrelevantMData_spec__0_spec__0_spec__4_spec__6___redArg___closed__3, &l_Lean_throwMaxRecDepthAt___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_Grind_eraseIrrelevantMData_spec__0_spec__0_spec__4_spec__6___redArg___closed__3_once, _init_l_Lean_throwMaxRecDepthAt___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_Grind_eraseIrrelevantMData_spec__0_spec__0_spec__4_spec__6___redArg___closed__3);
v___x_1734_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1734_, 0, v___x_1733_);
return v___x_1734_;
}
}
static lean_object* _init_l_Lean_throwMaxRecDepthAt___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_Grind_eraseIrrelevantMData_spec__0_spec__0_spec__4_spec__6___redArg___closed__5(void){
_start:
{
lean_object* v___x_1735_; lean_object* v___x_1736_; lean_object* v___x_1737_; 
v___x_1735_ = lean_obj_once(&l_Lean_throwMaxRecDepthAt___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_Grind_eraseIrrelevantMData_spec__0_spec__0_spec__4_spec__6___redArg___closed__4, &l_Lean_throwMaxRecDepthAt___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_Grind_eraseIrrelevantMData_spec__0_spec__0_spec__4_spec__6___redArg___closed__4_once, _init_l_Lean_throwMaxRecDepthAt___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_Grind_eraseIrrelevantMData_spec__0_spec__0_spec__4_spec__6___redArg___closed__4);
v___x_1736_ = ((lean_object*)(l_Lean_throwMaxRecDepthAt___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_Grind_eraseIrrelevantMData_spec__0_spec__0_spec__4_spec__6___redArg___closed__2));
v___x_1737_ = lean_alloc_ctor(9, 2, 0);
lean_ctor_set(v___x_1737_, 0, v___x_1736_);
lean_ctor_set(v___x_1737_, 1, v___x_1735_);
return v___x_1737_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwMaxRecDepthAt___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_Grind_eraseIrrelevantMData_spec__0_spec__0_spec__4_spec__6___redArg(lean_object* v_ref_1738_){
_start:
{
lean_object* v___x_1740_; lean_object* v___x_1741_; uint8_t v_tag_1742_; 
v___x_1740_ = lean_obj_once(&l_Lean_throwMaxRecDepthAt___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_Grind_eraseIrrelevantMData_spec__0_spec__0_spec__4_spec__6___redArg___closed__5, &l_Lean_throwMaxRecDepthAt___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_Grind_eraseIrrelevantMData_spec__0_spec__0_spec__4_spec__6___redArg___closed__5_once, _init_l_Lean_throwMaxRecDepthAt___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_Grind_eraseIrrelevantMData_spec__0_spec__0_spec__4_spec__6___redArg___closed__5);
v___x_1741_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1741_, 0, v_ref_1738_);
lean_ctor_set(v___x_1741_, 1, v___x_1740_);
v_tag_1742_ = 1;
struct lean_results_1 _res = {v___x_1741_, v_tag_1742_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_throwMaxRecDepthAt___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_Grind_eraseIrrelevantMData_spec__0_spec__0_spec__4_spec__6___redArg___boxed(lean_object* v_ref_1743_, lean_object* v___y_1744_){
_start:
{
lean_object* v_res_1745_; 
{
struct lean_results_1 _res = l_Lean_throwMaxRecDepthAt___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_Grind_eraseIrrelevantMData_spec__0_spec__0_spec__4_spec__6___redArg(v_ref_1743_);
v_res_1745_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1745_, 0, _res.v0);
}
return v_res_1745_;
}
}
static lean_object* _init_l_Lean_throwInterruptException___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_Grind_eraseIrrelevantMData_spec__0_spec__0_spec__4_spec__7___redArg___closed__0(void){
_start:
{
lean_object* v___x_1746_; lean_object* v___x_1747_; lean_object* v___x_1748_; 
v___x_1746_ = lean_box(0);
v___x_1747_ = l_Lean_interruptExceptionId;
v___x_1748_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1748_, 0, v___x_1747_);
lean_ctor_set(v___x_1748_, 1, v___x_1746_);
return v___x_1748_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwInterruptException___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_Grind_eraseIrrelevantMData_spec__0_spec__0_spec__4_spec__7___redArg(){
_start:
{
lean_object* v___x_1750_; uint8_t v_tag_1751_; 
v___x_1750_ = lean_obj_once(&l_Lean_throwInterruptException___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_Grind_eraseIrrelevantMData_spec__0_spec__0_spec__4_spec__7___redArg___closed__0, &l_Lean_throwInterruptException___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_Grind_eraseIrrelevantMData_spec__0_spec__0_spec__4_spec__7___redArg___closed__0_once, _init_l_Lean_throwInterruptException___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_Grind_eraseIrrelevantMData_spec__0_spec__0_spec__4_spec__7___redArg___closed__0);
v_tag_1751_ = 1;
struct lean_results_1 _res = {v___x_1750_, v_tag_1751_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_throwInterruptException___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_Grind_eraseIrrelevantMData_spec__0_spec__0_spec__4_spec__7___redArg___boxed(lean_object* v___y_1752_){
_start:
{
lean_object* v_res_1753_; 
{
struct lean_results_1 _res = l_Lean_throwInterruptException___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_Grind_eraseIrrelevantMData_spec__0_spec__0_spec__4_spec__7___redArg();
v_res_1753_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1753_, 0, _res.v0);
}
return v_res_1753_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_Grind_eraseIrrelevantMData_spec__0_spec__0_spec__4___redArg(lean_object* v_x_1754_, lean_object* v___y_1755_, lean_object* v___y_1756_, lean_object* v___y_1757_){
_start:
{
lean_object* v___y_1760_; lean_object* v___y_1764_; uint8_t v___y_1765_; lean_object* v___y_1766_; uint16_t v___y_1767_; lean_object* v___y_1768_; uint8_t v___y_1769_; uint8_t v___y_1770_; lean_object* v_toCold_1775_; lean_object* v_currRecDepth_1776_; lean_object* v_ref_1777_; uint16_t v_optionFlags_1778_; uint8_t v_suppressElabErrors_1779_; uint8_t v_checkDeprecated_1780_; uint8_t v_isRecordingDeps_1781_; lean_object* v_maxRecDepth_1782_; lean_object* v_cancelTk_x3f_1783_; 
v_toCold_1775_ = lean_ctor_get(v___y_1756_, 0);
v_currRecDepth_1776_ = lean_ctor_get(v___y_1756_, 1);
v_ref_1777_ = lean_ctor_get(v___y_1756_, 2);
v_optionFlags_1778_ = lean_ctor_get_uint16(v___y_1756_, sizeof(void*)*3);
v_suppressElabErrors_1779_ = lean_ctor_get_uint8(v___y_1756_, sizeof(void*)*3 + 2);
v_checkDeprecated_1780_ = lean_ctor_get_uint8(v___y_1756_, sizeof(void*)*3 + 3);
v_isRecordingDeps_1781_ = lean_ctor_get_uint8(v___y_1756_, sizeof(void*)*3 + 4);
v_maxRecDepth_1782_ = lean_ctor_get(v_toCold_1775_, 3);
v_cancelTk_x3f_1783_ = lean_ctor_get(v_toCold_1775_, 10);
if (lean_obj_tag(v_cancelTk_x3f_1783_) == 1)
{
lean_object* v_val_1789_; uint8_t v___x_1790_; 
v_val_1789_ = lean_ctor_get(v_cancelTk_x3f_1783_, 0);
v___x_1790_ = l_IO_CancelToken_isSet(v_val_1789_);
if (v___x_1790_ == 0)
{
goto v___jp_1784_;
}
else
{
lean_object* v___y_1791_; uint8_t v___y_1792_; uint8_t v_tag_1793_; 
lean_dec_ref(v_x_1754_);
{
struct lean_results_1 _res = l_Lean_throwInterruptException___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_Grind_eraseIrrelevantMData_spec__0_spec__0_spec__4_spec__7___redArg();
v___y_1791_ = _res.v0;
v___y_1792_ = _res.v1;
}
v_tag_1793_ = 1;
struct lean_results_1 _res = {v___y_1791_, v_tag_1793_};
return _res;
}
}
else
{
goto v___jp_1784_;
}
v___jp_1759_:
{
if (lean_ptr_tag(v___y_1760_) == 0)
{
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___y_1760_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___y_1760_);
lean_dec_ref(v___y_1760_);
return _res;
}
else
{
lean_object* v_a_1761_; uint8_t v_tag_1762_; 
v_a_1761_ = lean_ctor_get(v___y_1760_, 0);
lean_inc(v_a_1761_);
lean_dec_ref_known(v___y_1760_, 1);
v_tag_1762_ = 1;
struct lean_results_1 _res = {v_a_1761_, v_tag_1762_};
return _res;
}
}
v___jp_1763_:
{
lean_object* v___x_1771_; lean_object* v___x_1772_; lean_object* v___x_1773_; lean_object* v___x_1774_; 
v___x_1771_ = lean_unsigned_to_nat(1u);
v___x_1772_ = lean_nat_add(v___y_1766_, v___x_1771_);
lean_inc_ref(v___y_1764_);
v___x_1773_ = lean_alloc_ctor(0, 3, 5);
lean_ctor_set(v___x_1773_, 0, v___y_1764_);
lean_ctor_set(v___x_1773_, 1, v___x_1772_);
lean_ctor_set(v___x_1773_, 2, v___y_1768_);
lean_ctor_set_uint16(v___x_1773_, sizeof(void*)*3, v___y_1767_);
lean_ctor_set_uint8(v___x_1773_, sizeof(void*)*3 + 2, v___y_1765_);
lean_ctor_set_uint8(v___x_1773_, sizeof(void*)*3 + 3, v___y_1769_);
lean_ctor_set_uint8(v___x_1773_, sizeof(void*)*3 + 4, v___y_1770_);
lean_inc(v___y_1757_);
lean_inc(v___y_1755_);
v___x_1774_ = lean_apply_4(v_x_1754_, v___y_1755_, v___x_1773_, v___y_1757_, lean_box(0));
v___y_1760_ = v___x_1774_;
goto v___jp_1759_;
}
v___jp_1784_:
{
lean_object* v___x_1785_; uint8_t v___x_1786_; 
v___x_1785_ = lean_unsigned_to_nat(0u);
v___x_1786_ = lean_nat_dec_eq(v_maxRecDepth_1782_, v___x_1785_);
if (v___x_1786_ == 0)
{
uint8_t v___x_1787_; 
v___x_1787_ = lean_nat_dec_eq(v_currRecDepth_1776_, v_maxRecDepth_1782_);
if (v___x_1787_ == 0)
{
lean_inc(v_ref_1777_);
v___y_1764_ = v_toCold_1775_;
v___y_1765_ = v_suppressElabErrors_1779_;
v___y_1766_ = v_currRecDepth_1776_;
v___y_1767_ = v_optionFlags_1778_;
v___y_1768_ = v_ref_1777_;
v___y_1769_ = v_checkDeprecated_1780_;
v___y_1770_ = v_isRecordingDeps_1781_;
goto v___jp_1763_;
}
else
{
lean_object* v___x_1788_; 
lean_dec_ref(v_x_1754_);
lean_inc(v_ref_1777_);
{
struct lean_results_1 _res = l_Lean_throwMaxRecDepthAt___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_Grind_eraseIrrelevantMData_spec__0_spec__0_spec__4_spec__6___redArg(v_ref_1777_);
v___x_1788_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_1788_, 0, _res.v0);
}
v___y_1760_ = v___x_1788_;
goto v___jp_1759_;
}
}
else
{
lean_inc(v_ref_1777_);
v___y_1764_ = v_toCold_1775_;
v___y_1765_ = v_suppressElabErrors_1779_;
v___y_1766_ = v_currRecDepth_1776_;
v___y_1767_ = v_optionFlags_1778_;
v___y_1768_ = v_ref_1777_;
v___y_1769_ = v_checkDeprecated_1780_;
v___y_1770_ = v_isRecordingDeps_1781_;
goto v___jp_1763_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_Grind_eraseIrrelevantMData_spec__0_spec__0_spec__4___redArg___boxed(lean_object* v_x_1794_, lean_object* v___y_1795_, lean_object* v___y_1796_, lean_object* v___y_1797_, lean_object* v___y_1798_){
_start:
{
lean_object* v_res_1799_; 
{
struct lean_results_1 _res = l_Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_Grind_eraseIrrelevantMData_spec__0_spec__0_spec__4___redArg(v_x_1794_, v___y_1795_, v___y_1796_, v___y_1797_);
v_res_1799_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1799_, 0, _res.v0);
}
lean_dec(v___y_1797_);
lean_dec_ref(v___y_1796_);
lean_dec(v___y_1795_);
return v_res_1799_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_Grind_eraseIrrelevantMData_spec__0_spec__0_spec__5_spec__10_spec__11_spec__12___redArg(lean_object* v_x_1800_, lean_object* v_x_1801_){
_start:
{
if (!lean_is_scalar(v_x_1801_))
{
lean_object* v_key_1802_; lean_object* v_value_1803_; lean_object* v_tail_1804_; lean_object* v___x_1806_; uint8_t v_isShared_1807_; uint8_t v_isSharedCheck_1827_; 
v_key_1802_ = lean_ctor_get(v_x_1801_, 0);
v_value_1803_ = lean_ctor_get(v_x_1801_, 1);
v_tail_1804_ = lean_ctor_get(v_x_1801_, 2);
v_isSharedCheck_1827_ = !lean_is_exclusive(v_x_1801_);
if (v_isSharedCheck_1827_ == 0)
{
v___x_1806_ = v_x_1801_;
v_isShared_1807_ = v_isSharedCheck_1827_;
goto v_resetjp_1805_;
}
else
{
lean_inc(v_tail_1804_);
lean_inc(v_value_1803_);
lean_inc(v_key_1802_);
lean_dec(v_x_1801_);
v___x_1806_ = lean_box(0);
v_isShared_1807_ = v_isSharedCheck_1827_;
goto v_resetjp_1805_;
}
v_resetjp_1805_:
{
lean_object* v___x_1808_; uint64_t v___x_1809_; uint64_t v___x_1810_; uint64_t v___x_1811_; uint64_t v_fold_1812_; uint64_t v___x_1813_; uint64_t v___x_1814_; uint64_t v___x_1815_; size_t v___x_1816_; size_t v___x_1817_; size_t v___x_1818_; size_t v___x_1819_; size_t v___x_1820_; lean_object* v___x_1821_; lean_object* v___x_1823_; 
v___x_1808_ = lean_array_get_size(v_x_1800_);
v___x_1809_ = l_Lean_ExprStructEq_hash(v_key_1802_);
v___x_1810_ = 32ULL;
v___x_1811_ = lean_uint64_shift_right(v___x_1809_, v___x_1810_);
v_fold_1812_ = lean_uint64_xor(v___x_1809_, v___x_1811_);
v___x_1813_ = 16ULL;
v___x_1814_ = lean_uint64_shift_right(v_fold_1812_, v___x_1813_);
v___x_1815_ = lean_uint64_xor(v_fold_1812_, v___x_1814_);
v___x_1816_ = lean_uint64_to_usize(v___x_1815_);
v___x_1817_ = lean_usize_of_nat(v___x_1808_);
v___x_1818_ = ((size_t)1ULL);
v___x_1819_ = lean_usize_sub(v___x_1817_, v___x_1818_);
v___x_1820_ = lean_usize_land(v___x_1816_, v___x_1819_);
v___x_1821_ = lean_array_uget_borrowed(v_x_1800_, v___x_1820_);
lean_inc(v___x_1821_);
if (v_isShared_1807_ == 0)
{
lean_ctor_set(v___x_1806_, 2, v___x_1821_);
v___x_1823_ = v___x_1806_;
goto v_reusejp_1822_;
}
else
{
lean_object* v_reuseFailAlloc_1826_; 
v_reuseFailAlloc_1826_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_1826_, 0, v_key_1802_);
lean_ctor_set(v_reuseFailAlloc_1826_, 1, v_value_1803_);
lean_ctor_set(v_reuseFailAlloc_1826_, 2, v___x_1821_);
v___x_1823_ = v_reuseFailAlloc_1826_;
goto v_reusejp_1822_;
}
v_reusejp_1822_:
{
lean_object* v___x_1824_; 
v___x_1824_ = lean_array_uset(v_x_1800_, v___x_1820_, v___x_1823_);
v_x_1800_ = v___x_1824_;
v_x_1801_ = v_tail_1804_;
goto _start;
}
}
}
else
{
return v_x_1800_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_Grind_eraseIrrelevantMData_spec__0_spec__0_spec__5_spec__10_spec__11___redArg(lean_object* v_i_1828_, lean_object* v_source_1829_, lean_object* v_target_1830_){
_start:
{
lean_object* v___x_1831_; uint8_t v___x_1832_; 
v___x_1831_ = lean_array_get_size(v_source_1829_);
v___x_1832_ = lean_nat_dec_lt(v_i_1828_, v___x_1831_);
if (v___x_1832_ == 0)
{
lean_dec_ref(v_source_1829_);
lean_dec(v_i_1828_);
return v_target_1830_;
}
else
{
lean_object* v_xs_1833_; lean_object* v_es_1834_; lean_object* v___x_1835_; lean_object* v_source_1836_; lean_object* v_target_1837_; lean_object* v___x_1838_; lean_object* v___x_1839_; 
v_xs_1833_ = lean_ensure_exclusive_array(v_source_1829_);
v_es_1834_ = lean_array_fget_borrowed(v_xs_1833_, v_i_1828_);
v___x_1835_ = lean_box(0);
v_source_1836_ = lean_array_fset_exclusive_no_dec(v_xs_1833_, v_i_1828_, v___x_1835_);
v_target_1837_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_Grind_eraseIrrelevantMData_spec__0_spec__0_spec__5_spec__10_spec__11_spec__12___redArg(v_target_1830_, v_es_1834_);
v___x_1838_ = lean_unsigned_to_nat(1u);
v___x_1839_ = lean_nat_add(v_i_1828_, v___x_1838_);
lean_dec(v_i_1828_);
v_i_1828_ = v___x_1839_;
v_source_1829_ = v_source_1836_;
v_target_1830_ = v_target_1837_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_Grind_eraseIrrelevantMData_spec__0_spec__0_spec__5_spec__10___redArg(lean_object* v_data_1841_){
_start:
{
lean_object* v___x_1842_; lean_object* v___x_1843_; lean_object* v_nbuckets_1844_; lean_object* v___x_1845_; lean_object* v___x_1846_; lean_object* v___x_1847_; lean_object* v___x_1848_; lean_object* v___x_1849_; 
v___x_1842_ = lean_array_get_size(v_data_1841_);
v___x_1843_ = lean_unsigned_to_nat(2u);
v_nbuckets_1844_ = lean_nat_mul(v___x_1842_, v___x_1843_);
v___x_1845_ = lean_unsigned_to_nat(0u);
v___x_1846_ = lean_box(0);
v___x_1847_ = lean_mk_array(v_nbuckets_1844_, v___x_1846_);
v___x_1848_ = lean_array_propagate_mark(v_data_1841_, v___x_1847_);
v___x_1849_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_Grind_eraseIrrelevantMData_spec__0_spec__0_spec__5_spec__10_spec__11___redArg(v___x_1845_, v_data_1841_, v___x_1848_);
return v___x_1849_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_Grind_eraseIrrelevantMData_spec__0_spec__0_spec__5_spec__11___redArg(lean_object* v_a_1850_, lean_object* v_b_1851_, lean_object* v_x_1852_){
_start:
{
if (!lean_is_scalar(v_x_1852_))
{
lean_object* v_key_1853_; lean_object* v_value_1854_; lean_object* v_tail_1855_; lean_object* v___x_1857_; uint8_t v_isShared_1858_; uint8_t v_isSharedCheck_1867_; 
v_key_1853_ = lean_ctor_get(v_x_1852_, 0);
v_value_1854_ = lean_ctor_get(v_x_1852_, 1);
v_tail_1855_ = lean_ctor_get(v_x_1852_, 2);
v_isSharedCheck_1867_ = !lean_is_exclusive(v_x_1852_);
if (v_isSharedCheck_1867_ == 0)
{
v___x_1857_ = v_x_1852_;
v_isShared_1858_ = v_isSharedCheck_1867_;
goto v_resetjp_1856_;
}
else
{
lean_inc(v_tail_1855_);
lean_inc(v_value_1854_);
lean_inc(v_key_1853_);
lean_dec(v_x_1852_);
v___x_1857_ = lean_box(0);
v_isShared_1858_ = v_isSharedCheck_1867_;
goto v_resetjp_1856_;
}
v_resetjp_1856_:
{
uint8_t v___x_1859_; 
v___x_1859_ = l_Lean_ExprStructEq_beq(v_key_1853_, v_a_1850_);
if (v___x_1859_ == 0)
{
lean_object* v___x_1860_; lean_object* v___x_1862_; 
v___x_1860_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_Grind_eraseIrrelevantMData_spec__0_spec__0_spec__5_spec__11___redArg(v_a_1850_, v_b_1851_, v_tail_1855_);
if (v_isShared_1858_ == 0)
{
lean_ctor_set(v___x_1857_, 2, v___x_1860_);
v___x_1862_ = v___x_1857_;
goto v_reusejp_1861_;
}
else
{
lean_object* v_reuseFailAlloc_1863_; 
v_reuseFailAlloc_1863_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_1863_, 0, v_key_1853_);
lean_ctor_set(v_reuseFailAlloc_1863_, 1, v_value_1854_);
lean_ctor_set(v_reuseFailAlloc_1863_, 2, v___x_1860_);
v___x_1862_ = v_reuseFailAlloc_1863_;
goto v_reusejp_1861_;
}
v_reusejp_1861_:
{
return v___x_1862_;
}
}
else
{
lean_object* v___x_1865_; 
lean_dec(v_value_1854_);
lean_dec(v_key_1853_);
if (v_isShared_1858_ == 0)
{
lean_ctor_set(v___x_1857_, 1, v_b_1851_);
lean_ctor_set(v___x_1857_, 0, v_a_1850_);
v___x_1865_ = v___x_1857_;
goto v_reusejp_1864_;
}
else
{
lean_object* v_reuseFailAlloc_1866_; 
v_reuseFailAlloc_1866_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_1866_, 0, v_a_1850_);
lean_ctor_set(v_reuseFailAlloc_1866_, 1, v_b_1851_);
lean_ctor_set(v_reuseFailAlloc_1866_, 2, v_tail_1855_);
v___x_1865_ = v_reuseFailAlloc_1866_;
goto v_reusejp_1864_;
}
v_reusejp_1864_:
{
return v___x_1865_;
}
}
}
}
else
{
lean_dec(v_b_1851_);
lean_dec_ref(v_a_1850_);
return v_x_1852_;
}
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_Grind_eraseIrrelevantMData_spec__0_spec__0_spec__5_spec__9___redArg(lean_object* v_a_1868_, lean_object* v_x_1869_){
_start:
{
if (!lean_is_scalar(v_x_1869_))
{
lean_object* v_key_1871_; lean_object* v_tail_1872_; uint8_t v___x_1873_; 
v_key_1871_ = lean_ctor_get(v_x_1869_, 0);
v_tail_1872_ = lean_ctor_get(v_x_1869_, 2);
v___x_1873_ = l_Lean_ExprStructEq_beq(v_key_1871_, v_a_1868_);
if (v___x_1873_ == 0)
{
v_x_1869_ = v_tail_1872_;
goto _start;
}
else
{
return v___x_1873_;
}
}
else
{
uint8_t v___x_1870_; 
v___x_1870_ = 0;
return v___x_1870_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_Grind_eraseIrrelevantMData_spec__0_spec__0_spec__5_spec__9___redArg___boxed(lean_object* v_a_1875_, lean_object* v_x_1876_){
_start:
{
uint8_t v_res_1877_; lean_object* v_r_1878_; 
v_res_1877_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_Grind_eraseIrrelevantMData_spec__0_spec__0_spec__5_spec__9___redArg(v_a_1875_, v_x_1876_);
lean_dec(v_x_1876_);
lean_dec_ref(v_a_1875_);
v_r_1878_ = lean_box(v_res_1877_);
return v_r_1878_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_Grind_eraseIrrelevantMData_spec__0_spec__0_spec__5___redArg(lean_object* v_m_1879_, lean_object* v_a_1880_, lean_object* v_b_1881_){
_start:
{
lean_object* v_size_1882_; lean_object* v_buckets_1883_; lean_object* v___x_1885_; uint8_t v_isShared_1886_; uint8_t v_isSharedCheck_1926_; 
v_size_1882_ = lean_ctor_get(v_m_1879_, 0);
v_buckets_1883_ = lean_ctor_get(v_m_1879_, 1);
v_isSharedCheck_1926_ = !lean_is_exclusive(v_m_1879_);
if (v_isSharedCheck_1926_ == 0)
{
v___x_1885_ = v_m_1879_;
v_isShared_1886_ = v_isSharedCheck_1926_;
goto v_resetjp_1884_;
}
else
{
lean_inc(v_buckets_1883_);
lean_inc(v_size_1882_);
lean_dec(v_m_1879_);
v___x_1885_ = lean_box(0);
v_isShared_1886_ = v_isSharedCheck_1926_;
goto v_resetjp_1884_;
}
v_resetjp_1884_:
{
lean_object* v___x_1887_; uint64_t v___x_1888_; uint64_t v___x_1889_; uint64_t v___x_1890_; uint64_t v_fold_1891_; uint64_t v___x_1892_; uint64_t v___x_1893_; uint64_t v___x_1894_; size_t v___x_1895_; size_t v___x_1896_; size_t v___x_1897_; size_t v___x_1898_; size_t v___x_1899_; lean_object* v_bkt_1900_; uint8_t v___x_1901_; 
v___x_1887_ = lean_array_get_size(v_buckets_1883_);
v___x_1888_ = l_Lean_ExprStructEq_hash(v_a_1880_);
v___x_1889_ = 32ULL;
v___x_1890_ = lean_uint64_shift_right(v___x_1888_, v___x_1889_);
v_fold_1891_ = lean_uint64_xor(v___x_1888_, v___x_1890_);
v___x_1892_ = 16ULL;
v___x_1893_ = lean_uint64_shift_right(v_fold_1891_, v___x_1892_);
v___x_1894_ = lean_uint64_xor(v_fold_1891_, v___x_1893_);
v___x_1895_ = lean_uint64_to_usize(v___x_1894_);
v___x_1896_ = lean_usize_of_nat(v___x_1887_);
v___x_1897_ = ((size_t)1ULL);
v___x_1898_ = lean_usize_sub(v___x_1896_, v___x_1897_);
v___x_1899_ = lean_usize_land(v___x_1895_, v___x_1898_);
v_bkt_1900_ = lean_array_uget_borrowed(v_buckets_1883_, v___x_1899_);
v___x_1901_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_Grind_eraseIrrelevantMData_spec__0_spec__0_spec__5_spec__9___redArg(v_a_1880_, v_bkt_1900_);
if (v___x_1901_ == 0)
{
lean_object* v___x_1902_; lean_object* v_size_x27_1903_; lean_object* v___x_1904_; lean_object* v_buckets_x27_1905_; lean_object* v___x_1906_; lean_object* v___x_1907_; lean_object* v___x_1908_; lean_object* v___x_1909_; lean_object* v___x_1910_; uint8_t v___x_1911_; 
v___x_1902_ = lean_unsigned_to_nat(1u);
v_size_x27_1903_ = lean_nat_add(v_size_1882_, v___x_1902_);
lean_dec(v_size_1882_);
lean_inc(v_bkt_1900_);
v___x_1904_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_1904_, 0, v_a_1880_);
lean_ctor_set(v___x_1904_, 1, v_b_1881_);
lean_ctor_set(v___x_1904_, 2, v_bkt_1900_);
v_buckets_x27_1905_ = lean_array_uset(v_buckets_1883_, v___x_1899_, v___x_1904_);
v___x_1906_ = lean_unsigned_to_nat(4u);
v___x_1907_ = lean_nat_mul(v_size_x27_1903_, v___x_1906_);
v___x_1908_ = lean_unsigned_to_nat(3u);
v___x_1909_ = lean_nat_div(v___x_1907_, v___x_1908_);
lean_dec(v___x_1907_);
v___x_1910_ = lean_array_get_size(v_buckets_x27_1905_);
v___x_1911_ = lean_nat_dec_le(v___x_1909_, v___x_1910_);
lean_dec(v___x_1909_);
if (v___x_1911_ == 0)
{
lean_object* v_val_1912_; lean_object* v___x_1914_; 
v_val_1912_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_Grind_eraseIrrelevantMData_spec__0_spec__0_spec__5_spec__10___redArg(v_buckets_x27_1905_);
if (v_isShared_1886_ == 0)
{
lean_ctor_set(v___x_1885_, 1, v_val_1912_);
lean_ctor_set(v___x_1885_, 0, v_size_x27_1903_);
v___x_1914_ = v___x_1885_;
goto v_reusejp_1913_;
}
else
{
lean_object* v_reuseFailAlloc_1915_; 
v_reuseFailAlloc_1915_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1915_, 0, v_size_x27_1903_);
lean_ctor_set(v_reuseFailAlloc_1915_, 1, v_val_1912_);
v___x_1914_ = v_reuseFailAlloc_1915_;
goto v_reusejp_1913_;
}
v_reusejp_1913_:
{
return v___x_1914_;
}
}
else
{
lean_object* v___x_1917_; 
if (v_isShared_1886_ == 0)
{
lean_ctor_set(v___x_1885_, 1, v_buckets_x27_1905_);
lean_ctor_set(v___x_1885_, 0, v_size_x27_1903_);
v___x_1917_ = v___x_1885_;
goto v_reusejp_1916_;
}
else
{
lean_object* v_reuseFailAlloc_1918_; 
v_reuseFailAlloc_1918_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1918_, 0, v_size_x27_1903_);
lean_ctor_set(v_reuseFailAlloc_1918_, 1, v_buckets_x27_1905_);
v___x_1917_ = v_reuseFailAlloc_1918_;
goto v_reusejp_1916_;
}
v_reusejp_1916_:
{
return v___x_1917_;
}
}
}
else
{
lean_object* v___x_1919_; lean_object* v_buckets_x27_1920_; lean_object* v___x_1921_; lean_object* v___x_1922_; lean_object* v___x_1924_; 
lean_inc(v_bkt_1900_);
v___x_1919_ = lean_box(0);
v_buckets_x27_1920_ = lean_array_uset(v_buckets_1883_, v___x_1899_, v___x_1919_);
v___x_1921_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_Grind_eraseIrrelevantMData_spec__0_spec__0_spec__5_spec__11___redArg(v_a_1880_, v_b_1881_, v_bkt_1900_);
v___x_1922_ = lean_array_uset(v_buckets_x27_1920_, v___x_1899_, v___x_1921_);
if (v_isShared_1886_ == 0)
{
lean_ctor_set(v___x_1885_, 1, v___x_1922_);
v___x_1924_ = v___x_1885_;
goto v_reusejp_1923_;
}
else
{
lean_object* v_reuseFailAlloc_1925_; 
v_reuseFailAlloc_1925_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1925_, 0, v_size_1882_);
lean_ctor_set(v_reuseFailAlloc_1925_, 1, v___x_1922_);
v___x_1924_ = v_reuseFailAlloc_1925_;
goto v_reusejp_1923_;
}
v_reusejp_1923_:
{
return v___x_1924_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_Grind_eraseIrrelevantMData_spec__0_spec__0___lam__2(lean_object* v_a_1927_, lean_object* v_e_1928_, lean_object* v_a_1929_){
_start:
{
lean_object* v___x_1931_; lean_object* v___x_1932_; lean_object* v___x_1933_; lean_object* v___x_1934_; 
v___x_1931_ = lean_st_ref_take(v_a_1927_);
v___x_1932_ = lean_box(0);
v___x_1933_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_Grind_eraseIrrelevantMData_spec__0_spec__0_spec__5___redArg(v___x_1931_, v_e_1928_, v_a_1929_);
v___x_1934_ = lean_st_ref_put(v_a_1927_, v___x_1933_);
return v___x_1932_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_Grind_eraseIrrelevantMData_spec__0_spec__0___lam__2___boxed(lean_object* v_a_1935_, lean_object* v_e_1936_, lean_object* v_a_1937_, lean_object* v___y_1938_){
_start:
{
lean_object* v_res_1939_; 
v_res_1939_ = l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_Grind_eraseIrrelevantMData_spec__0_spec__0___lam__2(v_a_1935_, v_e_1936_, v_a_1937_);
lean_dec(v_a_1935_);
return v_res_1939_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_Grind_eraseIrrelevantMData_spec__0_spec__0_spec__3(lean_object* v_pre_1941_, lean_object* v_post_1942_, size_t v_sz_1943_, size_t v_i_1944_, lean_object* v_bs_1945_, lean_object* v___y_1946_, lean_object* v___y_1947_, lean_object* v___y_1948_){
_start:
{
uint8_t v___x_1950_; 
v___x_1950_ = lean_usize_dec_lt(v_i_1944_, v_sz_1943_);
if (v___x_1950_ == 0)
{
uint8_t v_tag_1951_; 
lean_dec_ref(v_post_1942_);
lean_dec_ref(v_pre_1941_);
v_tag_1951_ = 0;
struct lean_results_1 _res = {v_bs_1945_, v_tag_1951_};
return _res;
}
else
{
lean_object* v_v_1952_; lean_object* v___x_1953_; lean_object* v_bs_x27_1954_; lean_object* v___y_1955_; uint8_t v___y_1956_; 
v_v_1952_ = lean_array_uget(v_bs_1945_, v_i_1944_);
v___x_1953_ = lean_unsigned_to_nat(0u);
v_bs_x27_1954_ = lean_array_uset(v_bs_1945_, v_i_1944_, v___x_1953_);
lean_inc_ref(v_post_1942_);
lean_inc_ref(v_pre_1941_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_Grind_eraseIrrelevantMData_spec__0_spec__0(v_pre_1941_, v_post_1942_, v_v_1952_, v___y_1946_, v___y_1947_, v___y_1948_);
v___y_1955_ = _res.v0;
v___y_1956_ = _res.v1;
}
if (v___y_1956_ == 0)
{
size_t v___x_1957_; size_t v___x_1958_; lean_object* v___x_1959_; 
v___x_1957_ = ((size_t)1ULL);
v___x_1958_ = lean_usize_add(v_i_1944_, v___x_1957_);
v___x_1959_ = lean_array_uset(v_bs_x27_1954_, v_i_1944_, v___y_1955_);
v_i_1944_ = v___x_1958_;
v_bs_1945_ = v___x_1959_;
goto _start;
}
else
{
uint8_t v_tag_1962_; 
lean_dec_ref(v_bs_x27_1954_);
lean_dec_ref(v_post_1942_);
lean_dec_ref(v_pre_1941_);
v_tag_1962_ = 1;
struct lean_results_1 _res = {v___y_1955_, v_tag_1962_};
return _res;
}
}
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_Grind_eraseIrrelevantMData_spec__0_spec__0___lam__1(lean_object* v___x_1965_, lean_object* v_pre_1966_, lean_object* v_e_1967_, lean_object* v_post_1968_, lean_object* v___y_1969_, lean_object* v___y_1970_, lean_object* v___y_1971_){
_start:
{
lean_object* v___y_1973_; uint8_t v___y_1974_; 
{
struct lean_results_1 _res = l_Lean_Core_checkSystem(v___x_1965_, v___y_1970_, v___y_1971_);
v___y_1973_ = _res.v0;
v___y_1974_ = _res.v1;
}
if (v___y_1974_ == 0)
{
lean_object* v___x_1975_; 
lean_dec(v___y_1973_);
lean_inc_ref(v_pre_1966_);
lean_inc(v___y_1971_);
lean_inc_ref(v___y_1970_);
lean_inc_ref(v_e_1967_);
v___x_1975_ = lean_apply_4(v_pre_1966_, v_e_1967_, v___y_1970_, v___y_1971_, lean_box(0));
if (lean_ptr_tag(v___x_1975_) == 0)
{
lean_object* v_a_1976_; lean_object* v___y_1978_; lean_object* v_f_1979_; lean_object* v_args_1980_; lean_object* v___y_1992_; 
v_a_1976_ = lean_ctor_get(v___x_1975_, 0);
lean_inc(v_a_1976_);
lean_dec_ref_known(v___x_1975_, 1);
switch(lean_obj_tag(v_a_1976_))
{
case 0:
{
lean_object* v_e_2108_; uint8_t v_tag_2109_; 
lean_dec_ref(v_post_1968_);
lean_dec_ref(v_e_1967_);
lean_dec_ref(v_pre_1966_);
v_e_2108_ = lean_ctor_get(v_a_1976_, 0);
lean_inc_ref(v_e_2108_);
lean_dec_ref_known(v_a_1976_, 1);
v_tag_2109_ = 0;
struct lean_results_1 _res = {v_e_2108_, v_tag_2109_};
return _res;
}
case 1:
{
lean_object* v_e_2110_; lean_object* v___y_2111_; uint8_t v___y_2112_; 
lean_dec_ref(v_e_1967_);
v_e_2110_ = lean_ctor_get(v_a_1976_, 0);
lean_inc_ref(v_e_2110_);
lean_dec_ref_known(v_a_1976_, 1);
lean_inc_ref(v_post_1968_);
lean_inc_ref(v_pre_1966_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_Grind_eraseIrrelevantMData_spec__0_spec__0(v_pre_1966_, v_post_1968_, v_e_2110_, v___y_1969_, v___y_1970_, v___y_1971_);
v___y_2111_ = _res.v0;
v___y_2112_ = _res.v1;
}
if (v___y_2112_ == 0)
{
return l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit_visitPost___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_Grind_eraseIrrelevantMData_spec__0_spec__0_spec__2(v_pre_1966_, v_post_1968_, v___y_2111_, v___y_1969_, v___y_1970_, v___y_1971_);
}
else
{
lean_dec_ref(v_post_1968_);
lean_dec_ref(v_pre_1966_);
struct lean_results_1 _res = {v___y_2111_, v___y_2112_};
return _res;
}
}
case 2:
{
lean_object* v_e_x3f_2115_; 
v_e_x3f_2115_ = lean_ctor_get(v_a_1976_, 0);
lean_inc(v_e_x3f_2115_);
lean_dec_ref_known(v_a_1976_, 1);
if (!lean_is_scalar(v_e_x3f_2115_))
{
lean_object* v_val_2116_; 
lean_dec_ref(v_e_1967_);
v_val_2116_ = lean_ctor_get(v_e_x3f_2115_, 0);
lean_inc(v_val_2116_);
lean_dec_ref_known(v_e_x3f_2115_, 1);
v___y_1992_ = v_val_2116_;
goto v___jp_1991_;
}
else
{
v___y_1992_ = v_e_1967_;
goto v___jp_1991_;
}
}
default: LEAN_UNREACHABLE();
}
v___jp_1977_:
{
lean_object* v___y_1981_; uint8_t v___y_1982_; 
lean_inc_ref(v_post_1968_);
lean_inc_ref(v_pre_1966_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_Grind_eraseIrrelevantMData_spec__0_spec__0(v_pre_1966_, v_post_1968_, v_f_1979_, v___y_1969_, v___y_1970_, v___y_1971_);
v___y_1981_ = _res.v0;
v___y_1982_ = _res.v1;
}
if (v___y_1982_ == 0)
{
size_t v_sz_1983_; size_t v___x_1984_; lean_object* v___y_1985_; uint8_t v___y_1986_; 
v_sz_1983_ = lean_array_size(v_args_1980_);
v___x_1984_ = ((size_t)0ULL);
lean_inc_ref(v_post_1968_);
lean_inc_ref(v_pre_1966_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_Grind_eraseIrrelevantMData_spec__0_spec__0_spec__3(v_pre_1966_, v_post_1968_, v_sz_1983_, v___x_1984_, v_args_1980_, v___y_1969_, v___y_1970_, v___y_1971_);
v___y_1985_ = _res.v0;
v___y_1986_ = _res.v1;
}
if (v___y_1986_ == 0)
{
lean_object* v___x_1987_; 
v___x_1987_ = l_Lean_Expr_updateAppN(v___y_1978_, v___y_1981_, v___y_1985_);
lean_dec(v___y_1985_);
lean_dec_ref(v___y_1978_);
return l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit_visitPost___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_Grind_eraseIrrelevantMData_spec__0_spec__0_spec__2(v_pre_1966_, v_post_1968_, v___x_1987_, v___y_1969_, v___y_1970_, v___y_1971_);
}
else
{
uint8_t v_tag_1990_; 
lean_dec(v___y_1981_);
lean_dec_ref(v___y_1978_);
lean_dec_ref(v_post_1968_);
lean_dec_ref(v_pre_1966_);
v_tag_1990_ = 1;
struct lean_results_1 _res = {v___y_1985_, v_tag_1990_};
return _res;
}
}
else
{
lean_dec_ref(v_args_1980_);
lean_dec_ref(v___y_1978_);
lean_dec_ref(v_post_1968_);
lean_dec_ref(v_pre_1966_);
struct lean_results_1 _res = {v___y_1981_, v___y_1982_};
return _res;
}
}
v___jp_1991_:
{
switch(lean_ptr_tag(v___y_1992_))
{
case 7:
{
lean_object* v_binderName_1993_; lean_object* v_binderType_1994_; lean_object* v_body_1995_; uint8_t v_binderInfo_1996_; lean_object* v___y_1997_; uint8_t v___y_1998_; 
v_binderName_1993_ = lean_ctor_get(v___y_1992_, 0);
v_binderType_1994_ = lean_ctor_get(v___y_1992_, 1);
v_body_1995_ = lean_ctor_get(v___y_1992_, 2);
v_binderInfo_1996_ = lean_ctor_get_uint8(v___y_1992_, sizeof(void*)*3 + 8);
lean_inc_ref(v_binderType_1994_);
lean_inc_ref(v_post_1968_);
lean_inc_ref(v_pre_1966_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_Grind_eraseIrrelevantMData_spec__0_spec__0(v_pre_1966_, v_post_1968_, v_binderType_1994_, v___y_1969_, v___y_1970_, v___y_1971_);
v___y_1997_ = _res.v0;
v___y_1998_ = _res.v1;
}
if (v___y_1998_ == 0)
{
lean_object* v___y_1999_; uint8_t v___y_2000_; 
lean_inc_ref(v_body_1995_);
lean_inc_ref(v_post_1968_);
lean_inc_ref(v_pre_1966_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_Grind_eraseIrrelevantMData_spec__0_spec__0(v_pre_1966_, v_post_1968_, v_body_1995_, v___y_1969_, v___y_1970_, v___y_1971_);
v___y_1999_ = _res.v0;
v___y_2000_ = _res.v1;
}
if (v___y_2000_ == 0)
{
size_t v___x_2001_; size_t v___x_2002_; uint8_t v___x_2003_; 
v___x_2001_ = lean_ptr_addr(v_binderType_1994_);
v___x_2002_ = lean_ptr_addr(v___y_1997_);
v___x_2003_ = lean_usize_dec_eq(v___x_2001_, v___x_2002_);
if (v___x_2003_ == 0)
{
lean_object* v___x_2004_; 
lean_inc(v_binderName_1993_);
lean_dec_ref_known(v___y_1992_, 3);
v___x_2004_ = l_Lean_Expr_forallE___override(v_binderName_1993_, v___y_1997_, v___y_1999_, v_binderInfo_1996_);
return l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit_visitPost___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_Grind_eraseIrrelevantMData_spec__0_spec__0_spec__2(v_pre_1966_, v_post_1968_, v___x_2004_, v___y_1969_, v___y_1970_, v___y_1971_);
}
else
{
size_t v___x_2007_; size_t v___x_2008_; uint8_t v___x_2009_; 
v___x_2007_ = lean_ptr_addr(v_body_1995_);
v___x_2008_ = lean_ptr_addr(v___y_1999_);
v___x_2009_ = lean_usize_dec_eq(v___x_2007_, v___x_2008_);
if (v___x_2009_ == 0)
{
lean_object* v___x_2010_; 
lean_inc(v_binderName_1993_);
lean_dec_ref_known(v___y_1992_, 3);
v___x_2010_ = l_Lean_Expr_forallE___override(v_binderName_1993_, v___y_1997_, v___y_1999_, v_binderInfo_1996_);
return l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit_visitPost___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_Grind_eraseIrrelevantMData_spec__0_spec__0_spec__2(v_pre_1966_, v_post_1968_, v___x_2010_, v___y_1969_, v___y_1970_, v___y_1971_);
}
else
{
uint8_t v___x_2013_; 
v___x_2013_ = l_Lean_instBEqBinderInfo_beq(v_binderInfo_1996_, v_binderInfo_1996_);
if (v___x_2013_ == 0)
{
lean_object* v___x_2014_; 
lean_inc(v_binderName_1993_);
lean_dec_ref_known(v___y_1992_, 3);
v___x_2014_ = l_Lean_Expr_forallE___override(v_binderName_1993_, v___y_1997_, v___y_1999_, v_binderInfo_1996_);
return l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit_visitPost___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_Grind_eraseIrrelevantMData_spec__0_spec__0_spec__2(v_pre_1966_, v_post_1968_, v___x_2014_, v___y_1969_, v___y_1970_, v___y_1971_);
}
else
{
lean_dec(v___y_1999_);
lean_dec(v___y_1997_);
return l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit_visitPost___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_Grind_eraseIrrelevantMData_spec__0_spec__0_spec__2(v_pre_1966_, v_post_1968_, v___y_1992_, v___y_1969_, v___y_1970_, v___y_1971_);
}
}
}
}
else
{
lean_dec(v___y_1997_);
lean_dec_ref_known(v___y_1992_, 3);
lean_dec_ref(v_post_1968_);
lean_dec_ref(v_pre_1966_);
struct lean_results_1 _res = {v___y_1999_, v___y_2000_};
return _res;
}
}
else
{
lean_dec_ref_known(v___y_1992_, 3);
lean_dec_ref(v_post_1968_);
lean_dec_ref(v_pre_1966_);
struct lean_results_1 _res = {v___y_1997_, v___y_1998_};
return _res;
}
}
case 6:
{
lean_object* v_binderName_2019_; lean_object* v_binderType_2020_; lean_object* v_body_2021_; uint8_t v_binderInfo_2022_; lean_object* v___y_2023_; uint8_t v___y_2024_; 
v_binderName_2019_ = lean_ctor_get(v___y_1992_, 0);
v_binderType_2020_ = lean_ctor_get(v___y_1992_, 1);
v_body_2021_ = lean_ctor_get(v___y_1992_, 2);
v_binderInfo_2022_ = lean_ctor_get_uint8(v___y_1992_, sizeof(void*)*3 + 8);
lean_inc_ref(v_binderType_2020_);
lean_inc_ref(v_post_1968_);
lean_inc_ref(v_pre_1966_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_Grind_eraseIrrelevantMData_spec__0_spec__0(v_pre_1966_, v_post_1968_, v_binderType_2020_, v___y_1969_, v___y_1970_, v___y_1971_);
v___y_2023_ = _res.v0;
v___y_2024_ = _res.v1;
}
if (v___y_2024_ == 0)
{
lean_object* v___y_2025_; uint8_t v___y_2026_; 
lean_inc_ref(v_body_2021_);
lean_inc_ref(v_post_1968_);
lean_inc_ref(v_pre_1966_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_Grind_eraseIrrelevantMData_spec__0_spec__0(v_pre_1966_, v_post_1968_, v_body_2021_, v___y_1969_, v___y_1970_, v___y_1971_);
v___y_2025_ = _res.v0;
v___y_2026_ = _res.v1;
}
if (v___y_2026_ == 0)
{
size_t v___x_2027_; size_t v___x_2028_; uint8_t v___x_2029_; 
v___x_2027_ = lean_ptr_addr(v_binderType_2020_);
v___x_2028_ = lean_ptr_addr(v___y_2023_);
v___x_2029_ = lean_usize_dec_eq(v___x_2027_, v___x_2028_);
if (v___x_2029_ == 0)
{
lean_object* v___x_2030_; 
lean_inc(v_binderName_2019_);
lean_dec_ref_known(v___y_1992_, 3);
v___x_2030_ = l_Lean_Expr_lam___override(v_binderName_2019_, v___y_2023_, v___y_2025_, v_binderInfo_2022_);
return l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit_visitPost___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_Grind_eraseIrrelevantMData_spec__0_spec__0_spec__2(v_pre_1966_, v_post_1968_, v___x_2030_, v___y_1969_, v___y_1970_, v___y_1971_);
}
else
{
size_t v___x_2033_; size_t v___x_2034_; uint8_t v___x_2035_; 
v___x_2033_ = lean_ptr_addr(v_body_2021_);
v___x_2034_ = lean_ptr_addr(v___y_2025_);
v___x_2035_ = lean_usize_dec_eq(v___x_2033_, v___x_2034_);
if (v___x_2035_ == 0)
{
lean_object* v___x_2036_; 
lean_inc(v_binderName_2019_);
lean_dec_ref_known(v___y_1992_, 3);
v___x_2036_ = l_Lean_Expr_lam___override(v_binderName_2019_, v___y_2023_, v___y_2025_, v_binderInfo_2022_);
return l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit_visitPost___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_Grind_eraseIrrelevantMData_spec__0_spec__0_spec__2(v_pre_1966_, v_post_1968_, v___x_2036_, v___y_1969_, v___y_1970_, v___y_1971_);
}
else
{
uint8_t v___x_2039_; 
v___x_2039_ = l_Lean_instBEqBinderInfo_beq(v_binderInfo_2022_, v_binderInfo_2022_);
if (v___x_2039_ == 0)
{
lean_object* v___x_2040_; 
lean_inc(v_binderName_2019_);
lean_dec_ref_known(v___y_1992_, 3);
v___x_2040_ = l_Lean_Expr_lam___override(v_binderName_2019_, v___y_2023_, v___y_2025_, v_binderInfo_2022_);
return l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit_visitPost___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_Grind_eraseIrrelevantMData_spec__0_spec__0_spec__2(v_pre_1966_, v_post_1968_, v___x_2040_, v___y_1969_, v___y_1970_, v___y_1971_);
}
else
{
lean_dec(v___y_2025_);
lean_dec(v___y_2023_);
return l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit_visitPost___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_Grind_eraseIrrelevantMData_spec__0_spec__0_spec__2(v_pre_1966_, v_post_1968_, v___y_1992_, v___y_1969_, v___y_1970_, v___y_1971_);
}
}
}
}
else
{
lean_dec(v___y_2023_);
lean_dec_ref_known(v___y_1992_, 3);
lean_dec_ref(v_post_1968_);
lean_dec_ref(v_pre_1966_);
struct lean_results_1 _res = {v___y_2025_, v___y_2026_};
return _res;
}
}
else
{
lean_dec_ref_known(v___y_1992_, 3);
lean_dec_ref(v_post_1968_);
lean_dec_ref(v_pre_1966_);
struct lean_results_1 _res = {v___y_2023_, v___y_2024_};
return _res;
}
}
case 8:
{
lean_object* v_declName_2045_; lean_object* v_type_2046_; lean_object* v_value_2047_; lean_object* v_body_2048_; uint8_t v_nondep_2049_; lean_object* v___y_2050_; uint8_t v___y_2051_; 
v_declName_2045_ = lean_ctor_get(v___y_1992_, 0);
v_type_2046_ = lean_ctor_get(v___y_1992_, 1);
v_value_2047_ = lean_ctor_get(v___y_1992_, 2);
v_body_2048_ = lean_ctor_get(v___y_1992_, 3);
v_nondep_2049_ = lean_ctor_get_uint8(v___y_1992_, sizeof(void*)*4 + 8);
lean_inc_ref(v_type_2046_);
lean_inc_ref(v_post_1968_);
lean_inc_ref(v_pre_1966_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_Grind_eraseIrrelevantMData_spec__0_spec__0(v_pre_1966_, v_post_1968_, v_type_2046_, v___y_1969_, v___y_1970_, v___y_1971_);
v___y_2050_ = _res.v0;
v___y_2051_ = _res.v1;
}
if (v___y_2051_ == 0)
{
lean_object* v___y_2052_; uint8_t v___y_2053_; 
lean_inc_ref(v_value_2047_);
lean_inc_ref(v_post_1968_);
lean_inc_ref(v_pre_1966_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_Grind_eraseIrrelevantMData_spec__0_spec__0(v_pre_1966_, v_post_1968_, v_value_2047_, v___y_1969_, v___y_1970_, v___y_1971_);
v___y_2052_ = _res.v0;
v___y_2053_ = _res.v1;
}
if (v___y_2053_ == 0)
{
lean_object* v___y_2054_; uint8_t v___y_2055_; 
lean_inc_ref(v_body_2048_);
lean_inc_ref(v_post_1968_);
lean_inc_ref(v_pre_1966_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_Grind_eraseIrrelevantMData_spec__0_spec__0(v_pre_1966_, v_post_1968_, v_body_2048_, v___y_1969_, v___y_1970_, v___y_1971_);
v___y_2054_ = _res.v0;
v___y_2055_ = _res.v1;
}
if (v___y_2055_ == 0)
{
size_t v___x_2056_; size_t v___x_2057_; uint8_t v___x_2058_; 
v___x_2056_ = lean_ptr_addr(v_type_2046_);
v___x_2057_ = lean_ptr_addr(v___y_2050_);
v___x_2058_ = lean_usize_dec_eq(v___x_2056_, v___x_2057_);
if (v___x_2058_ == 0)
{
lean_object* v___x_2059_; 
lean_inc(v_declName_2045_);
lean_dec_ref_known(v___y_1992_, 4);
v___x_2059_ = l_Lean_Expr_letE___override(v_declName_2045_, v___y_2050_, v___y_2052_, v___y_2054_, v_nondep_2049_);
return l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit_visitPost___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_Grind_eraseIrrelevantMData_spec__0_spec__0_spec__2(v_pre_1966_, v_post_1968_, v___x_2059_, v___y_1969_, v___y_1970_, v___y_1971_);
}
else
{
size_t v___x_2062_; size_t v___x_2063_; uint8_t v___x_2064_; 
v___x_2062_ = lean_ptr_addr(v_value_2047_);
v___x_2063_ = lean_ptr_addr(v___y_2052_);
v___x_2064_ = lean_usize_dec_eq(v___x_2062_, v___x_2063_);
if (v___x_2064_ == 0)
{
lean_object* v___x_2065_; 
lean_inc(v_declName_2045_);
lean_dec_ref_known(v___y_1992_, 4);
v___x_2065_ = l_Lean_Expr_letE___override(v_declName_2045_, v___y_2050_, v___y_2052_, v___y_2054_, v_nondep_2049_);
return l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit_visitPost___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_Grind_eraseIrrelevantMData_spec__0_spec__0_spec__2(v_pre_1966_, v_post_1968_, v___x_2065_, v___y_1969_, v___y_1970_, v___y_1971_);
}
else
{
size_t v___x_2068_; size_t v___x_2069_; uint8_t v___x_2070_; 
v___x_2068_ = lean_ptr_addr(v_body_2048_);
v___x_2069_ = lean_ptr_addr(v___y_2054_);
v___x_2070_ = lean_usize_dec_eq(v___x_2068_, v___x_2069_);
if (v___x_2070_ == 0)
{
lean_object* v___x_2071_; 
lean_inc(v_declName_2045_);
lean_dec_ref_known(v___y_1992_, 4);
v___x_2071_ = l_Lean_Expr_letE___override(v_declName_2045_, v___y_2050_, v___y_2052_, v___y_2054_, v_nondep_2049_);
return l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit_visitPost___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_Grind_eraseIrrelevantMData_spec__0_spec__0_spec__2(v_pre_1966_, v_post_1968_, v___x_2071_, v___y_1969_, v___y_1970_, v___y_1971_);
}
else
{
lean_dec(v___y_2054_);
lean_dec(v___y_2052_);
lean_dec(v___y_2050_);
return l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit_visitPost___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_Grind_eraseIrrelevantMData_spec__0_spec__0_spec__2(v_pre_1966_, v_post_1968_, v___y_1992_, v___y_1969_, v___y_1970_, v___y_1971_);
}
}
}
}
else
{
lean_dec(v___y_2052_);
lean_dec(v___y_2050_);
lean_dec_ref_known(v___y_1992_, 4);
lean_dec_ref(v_post_1968_);
lean_dec_ref(v_pre_1966_);
struct lean_results_1 _res = {v___y_2054_, v___y_2055_};
return _res;
}
}
else
{
lean_dec(v___y_2050_);
lean_dec_ref_known(v___y_1992_, 4);
lean_dec_ref(v_post_1968_);
lean_dec_ref(v_pre_1966_);
struct lean_results_1 _res = {v___y_2052_, v___y_2053_};
return _res;
}
}
else
{
lean_dec_ref_known(v___y_1992_, 4);
lean_dec_ref(v_post_1968_);
lean_dec_ref(v_pre_1966_);
struct lean_results_1 _res = {v___y_2050_, v___y_2051_};
return _res;
}
}
case 5:
{
lean_object* v___x_2076_; uint8_t v___x_2077_; 
v___x_2076_ = l_Lean_Expr_getAppFn(v___y_1992_);
v___x_2077_ = l_Lean_Expr_isApp(v___y_1992_);
if (v___x_2077_ == 0)
{
lean_object* v___x_2078_; 
v___x_2078_ = ((lean_object*)(l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_Grind_eraseIrrelevantMData_spec__0_spec__0___lam__1___closed__0));
v___y_1978_ = v___y_1992_;
v_f_1979_ = v___x_2076_;
v_args_1980_ = v___x_2078_;
goto v___jp_1977_;
}
else
{
lean_object* v___x_2079_; lean_object* v___x_2080_; 
v___x_2079_ = l_Lean_Expr_getAppNumArgs(v___y_1992_);
v___x_2080_ = l___private_Lean_Expr_0__Lean_Expr_getAppArgsAux(v___x_2079_, v___y_1992_);
lean_dec(v___x_2079_);
v___y_1978_ = v___y_1992_;
v_f_1979_ = v___x_2076_;
v_args_1980_ = v___x_2080_;
goto v___jp_1977_;
}
}
case 10:
{
lean_object* v_data_2081_; lean_object* v_expr_2082_; lean_object* v___y_2083_; uint8_t v___y_2084_; 
v_data_2081_ = lean_ctor_get(v___y_1992_, 0);
v_expr_2082_ = lean_ctor_get(v___y_1992_, 1);
lean_inc_ref(v_expr_2082_);
lean_inc_ref(v_post_1968_);
lean_inc_ref(v_pre_1966_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_Grind_eraseIrrelevantMData_spec__0_spec__0(v_pre_1966_, v_post_1968_, v_expr_2082_, v___y_1969_, v___y_1970_, v___y_1971_);
v___y_2083_ = _res.v0;
v___y_2084_ = _res.v1;
}
if (v___y_2084_ == 0)
{
size_t v___x_2085_; size_t v___x_2086_; uint8_t v___x_2087_; 
v___x_2085_ = lean_ptr_addr(v_expr_2082_);
v___x_2086_ = lean_ptr_addr(v___y_2083_);
v___x_2087_ = lean_usize_dec_eq(v___x_2085_, v___x_2086_);
if (v___x_2087_ == 0)
{
lean_object* v___x_2088_; 
lean_inc(v_data_2081_);
lean_dec_ref_known(v___y_1992_, 2);
v___x_2088_ = l_Lean_Expr_mdata___override(v_data_2081_, v___y_2083_);
return l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit_visitPost___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_Grind_eraseIrrelevantMData_spec__0_spec__0_spec__2(v_pre_1966_, v_post_1968_, v___x_2088_, v___y_1969_, v___y_1970_, v___y_1971_);
}
else
{
lean_dec(v___y_2083_);
return l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit_visitPost___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_Grind_eraseIrrelevantMData_spec__0_spec__0_spec__2(v_pre_1966_, v_post_1968_, v___y_1992_, v___y_1969_, v___y_1970_, v___y_1971_);
}
}
else
{
lean_dec_ref_known(v___y_1992_, 2);
lean_dec_ref(v_post_1968_);
lean_dec_ref(v_pre_1966_);
struct lean_results_1 _res = {v___y_2083_, v___y_2084_};
return _res;
}
}
case 11:
{
lean_object* v_typeName_2093_; lean_object* v_idx_2094_; lean_object* v_struct_2095_; lean_object* v___y_2096_; uint8_t v___y_2097_; 
v_typeName_2093_ = lean_ctor_get(v___y_1992_, 0);
v_idx_2094_ = lean_ctor_get(v___y_1992_, 1);
v_struct_2095_ = lean_ctor_get(v___y_1992_, 2);
lean_inc_ref(v_struct_2095_);
lean_inc_ref(v_post_1968_);
lean_inc_ref(v_pre_1966_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_Grind_eraseIrrelevantMData_spec__0_spec__0(v_pre_1966_, v_post_1968_, v_struct_2095_, v___y_1969_, v___y_1970_, v___y_1971_);
v___y_2096_ = _res.v0;
v___y_2097_ = _res.v1;
}
if (v___y_2097_ == 0)
{
size_t v___x_2098_; size_t v___x_2099_; uint8_t v___x_2100_; 
v___x_2098_ = lean_ptr_addr(v_struct_2095_);
v___x_2099_ = lean_ptr_addr(v___y_2096_);
v___x_2100_ = lean_usize_dec_eq(v___x_2098_, v___x_2099_);
if (v___x_2100_ == 0)
{
lean_object* v___x_2101_; 
lean_inc(v_idx_2094_);
lean_inc(v_typeName_2093_);
lean_dec_ref_known(v___y_1992_, 3);
v___x_2101_ = l_Lean_Expr_proj___override(v_typeName_2093_, v_idx_2094_, v___y_2096_);
return l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit_visitPost___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_Grind_eraseIrrelevantMData_spec__0_spec__0_spec__2(v_pre_1966_, v_post_1968_, v___x_2101_, v___y_1969_, v___y_1970_, v___y_1971_);
}
else
{
lean_dec(v___y_2096_);
return l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit_visitPost___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_Grind_eraseIrrelevantMData_spec__0_spec__0_spec__2(v_pre_1966_, v_post_1968_, v___y_1992_, v___y_1969_, v___y_1970_, v___y_1971_);
}
}
else
{
lean_dec_ref_known(v___y_1992_, 3);
lean_dec_ref(v_post_1968_);
lean_dec_ref(v_pre_1966_);
struct lean_results_1 _res = {v___y_2096_, v___y_2097_};
return _res;
}
}
default: 
{
return l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit_visitPost___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_Grind_eraseIrrelevantMData_spec__0_spec__0_spec__2(v_pre_1966_, v_post_1968_, v___y_1992_, v___y_1969_, v___y_1970_, v___y_1971_);
}
}
}
}
else
{
lean_object* v_a_2117_; uint8_t v_tag_2118_; 
lean_dec_ref(v_post_1968_);
lean_dec_ref(v_e_1967_);
lean_dec_ref(v_pre_1966_);
v_a_2117_ = lean_ctor_get(v___x_1975_, 0);
lean_inc(v_a_2117_);
lean_dec_ref_known(v___x_1975_, 1);
v_tag_2118_ = 1;
struct lean_results_1 _res = {v_a_2117_, v_tag_2118_};
return _res;
}
}
else
{
uint8_t v_tag_2119_; 
lean_dec_ref(v_post_1968_);
lean_dec_ref(v_e_1967_);
lean_dec_ref(v_pre_1966_);
v_tag_2119_ = 1;
struct lean_results_1 _res = {v___y_1973_, v_tag_2119_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_Grind_eraseIrrelevantMData_spec__0_spec__0___lam__1___boxed(lean_object* v___x_2120_, lean_object* v_pre_2121_, lean_object* v_e_2122_, lean_object* v_post_2123_, lean_object* v___y_2124_, lean_object* v___y_2125_, lean_object* v___y_2126_, lean_object* v___y_2127_){
_start:
{
lean_object* v_res_2128_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_Grind_eraseIrrelevantMData_spec__0_spec__0___lam__1(v___x_2120_, v_pre_2121_, v_e_2122_, v_post_2123_, v___y_2124_, v___y_2125_, v___y_2126_);
v_res_2128_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2128_, 0, _res.v0);
}
lean_dec(v___y_2126_);
lean_dec_ref(v___y_2125_);
lean_dec(v___y_2124_);
return v_res_2128_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_Grind_eraseIrrelevantMData_spec__0_spec__0(lean_object* v_pre_2129_, lean_object* v_post_2130_, lean_object* v_e_2131_, lean_object* v_a_2132_, lean_object* v___y_2133_, lean_object* v___y_2134_){
_start:
{
lean_object* v___x_2136_; lean_object* v___y_2137_; uint8_t v___y_2138_; 
lean_inc(v_a_2132_);
v___x_2136_ = lean_alloc_closure((void*)(l_ST_Prim_Ref_get___boxed), 4, 3);
lean_closure_set(v___x_2136_, 0, lean_box(0));
lean_closure_set(v___x_2136_, 1, lean_box(0));
lean_closure_set(v___x_2136_, 2, v_a_2132_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_Grind_eraseIrrelevantMData_spec__0_spec__0___lam__0(lean_box(0), v___x_2136_, v___y_2133_, v___y_2134_);
v___y_2137_ = _res.v0;
v___y_2138_ = _res.v1;
}
if (v___y_2138_ == 0)
{
lean_object* v___x_2139_; 
v___x_2139_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_Grind_eraseIrrelevantMData_spec__0_spec__0_spec__1___redArg(v___y_2137_, v_e_2131_);
lean_dec(v___y_2137_);
if (!lean_is_scalar(v___x_2139_))
{
lean_object* v_val_2149_; uint8_t v_tag_2150_; 
lean_dec_ref(v_e_2131_);
lean_dec_ref(v_post_2130_);
lean_dec_ref(v_pre_2129_);
v_val_2149_ = lean_ctor_get(v___x_2139_, 0);
lean_inc(v_val_2149_);
lean_dec_ref_known(v___x_2139_, 1);
v_tag_2150_ = 0;
struct lean_results_1 _res = {v_val_2149_, v_tag_2150_};
return _res;
}
else
{
lean_object* v___x_2140_; lean_object* v___f_2141_; lean_object* v___y_2142_; uint8_t v___y_2143_; 
v___x_2140_ = ((lean_object*)(l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_Grind_eraseIrrelevantMData_spec__0_spec__0___closed__0));
lean_inc_ref(v_e_2131_);
v___f_2141_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_Grind_eraseIrrelevantMData_spec__0_spec__0___lam__1___boxed), 8, 4);
lean_closure_set(v___f_2141_, 0, v___x_2140_);
lean_closure_set(v___f_2141_, 1, v_pre_2129_);
lean_closure_set(v___f_2141_, 2, v_e_2131_);
lean_closure_set(v___f_2141_, 3, v_post_2130_);
{
struct lean_results_1 _res = l_Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_Grind_eraseIrrelevantMData_spec__0_spec__0_spec__4___redArg(v___f_2141_, v_a_2132_, v___y_2133_, v___y_2134_);
v___y_2142_ = _res.v0;
v___y_2143_ = _res.v1;
}
if (v___y_2143_ == 0)
{
lean_object* v___f_2144_; lean_object* v___y_2145_; uint8_t v___y_2146_; 
lean_inc(v___y_2142_);
lean_inc(v_a_2132_);
v___f_2144_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_Grind_eraseIrrelevantMData_spec__0_spec__0___lam__2___boxed), 4, 3);
lean_closure_set(v___f_2144_, 0, v_a_2132_);
lean_closure_set(v___f_2144_, 1, v_e_2131_);
lean_closure_set(v___f_2144_, 2, v___y_2142_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_Grind_eraseIrrelevantMData_spec__0_spec__0___lam__0(lean_box(0), v___f_2144_, v___y_2133_, v___y_2134_);
v___y_2145_ = _res.v0;
v___y_2146_ = _res.v1;
}
if (v___y_2146_ == 0)
{
uint8_t v_tag_2147_; 
lean_dec(v___y_2145_);
v_tag_2147_ = 0;
struct lean_results_1 _res = {v___y_2142_, v_tag_2147_};
return _res;
}
else
{
uint8_t v_tag_2148_; 
lean_dec(v___y_2142_);
v_tag_2148_ = 1;
struct lean_results_1 _res = {v___y_2145_, v_tag_2148_};
return _res;
}
}
else
{
lean_dec_ref(v_e_2131_);
struct lean_results_1 _res = {v___y_2142_, v___y_2143_};
return _res;
}
}
}
else
{
uint8_t v_tag_2151_; 
lean_dec_ref(v_e_2131_);
lean_dec_ref(v_post_2130_);
lean_dec_ref(v_pre_2129_);
v_tag_2151_ = 1;
struct lean_results_1 _res = {v___y_2137_, v_tag_2151_};
return _res;
}
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit_visitPost___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_Grind_eraseIrrelevantMData_spec__0_spec__0_spec__2(lean_object* v_pre_2152_, lean_object* v_post_2153_, lean_object* v_e_2154_, lean_object* v_a_2155_, lean_object* v___y_2156_, lean_object* v___y_2157_){
_start:
{
lean_object* v___x_2159_; 
lean_inc_ref(v_post_2153_);
lean_inc(v___y_2157_);
lean_inc_ref(v___y_2156_);
lean_inc_ref(v_e_2154_);
v___x_2159_ = lean_apply_4(v_post_2153_, v_e_2154_, v___y_2156_, v___y_2157_, lean_box(0));
if (lean_ptr_tag(v___x_2159_) == 0)
{
lean_object* v_a_2160_; 
v_a_2160_ = lean_ctor_get(v___x_2159_, 0);
lean_inc(v_a_2160_);
lean_dec_ref_known(v___x_2159_, 1);
switch(lean_obj_tag(v_a_2160_))
{
case 0:
{
lean_object* v_e_2161_; uint8_t v_tag_2162_; 
lean_dec_ref(v_e_2154_);
lean_dec_ref(v_post_2153_);
lean_dec_ref(v_pre_2152_);
v_e_2161_ = lean_ctor_get(v_a_2160_, 0);
lean_inc_ref(v_e_2161_);
lean_dec_ref_known(v_a_2160_, 1);
v_tag_2162_ = 0;
struct lean_results_1 _res = {v_e_2161_, v_tag_2162_};
return _res;
}
case 1:
{
lean_object* v_e_2163_; 
lean_dec_ref(v_e_2154_);
v_e_2163_ = lean_ctor_get(v_a_2160_, 0);
lean_inc_ref(v_e_2163_);
lean_dec_ref_known(v_a_2160_, 1);
return l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_Grind_eraseIrrelevantMData_spec__0_spec__0(v_pre_2152_, v_post_2153_, v_e_2163_, v_a_2155_, v___y_2156_, v___y_2157_);
}
case 2:
{
lean_object* v_e_x3f_2166_; 
lean_dec_ref(v_post_2153_);
lean_dec_ref(v_pre_2152_);
v_e_x3f_2166_ = lean_ctor_get(v_a_2160_, 0);
lean_inc(v_e_x3f_2166_);
lean_dec_ref_known(v_a_2160_, 1);
if (!lean_is_scalar(v_e_x3f_2166_))
{
lean_object* v_val_2168_; uint8_t v_tag_2169_; 
lean_dec_ref(v_e_2154_);
v_val_2168_ = lean_ctor_get(v_e_x3f_2166_, 0);
lean_inc(v_val_2168_);
lean_dec_ref_known(v_e_x3f_2166_, 1);
v_tag_2169_ = 0;
struct lean_results_1 _res = {v_val_2168_, v_tag_2169_};
return _res;
}
else
{
uint8_t v_tag_2167_; 
v_tag_2167_ = 0;
struct lean_results_1 _res = {v_e_2154_, v_tag_2167_};
return _res;
}
}
default: LEAN_UNREACHABLE();
}
}
else
{
lean_object* v_a_2170_; uint8_t v_tag_2171_; 
lean_dec_ref(v_e_2154_);
lean_dec_ref(v_post_2153_);
lean_dec_ref(v_pre_2152_);
v_a_2170_ = lean_ctor_get(v___x_2159_, 0);
lean_inc(v_a_2170_);
lean_dec_ref_known(v___x_2159_, 1);
v_tag_2171_ = 1;
struct lean_results_1 _res = {v_a_2170_, v_tag_2171_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit_visitPost___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_Grind_eraseIrrelevantMData_spec__0_spec__0_spec__2___boxed(lean_object* v_pre_2172_, lean_object* v_post_2173_, lean_object* v_e_2174_, lean_object* v_a_2175_, lean_object* v___y_2176_, lean_object* v___y_2177_, lean_object* v___y_2178_){
_start:
{
lean_object* v_res_2179_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit_visitPost___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_Grind_eraseIrrelevantMData_spec__0_spec__0_spec__2(v_pre_2172_, v_post_2173_, v_e_2174_, v_a_2175_, v___y_2176_, v___y_2177_);
v_res_2179_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2179_, 0, _res.v0);
}
lean_dec(v___y_2177_);
lean_dec_ref(v___y_2176_);
lean_dec(v_a_2175_);
return v_res_2179_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_Grind_eraseIrrelevantMData_spec__0_spec__0_spec__3___boxed(lean_object* v_pre_2180_, lean_object* v_post_2181_, lean_object* v_sz_2182_, lean_object* v_i_2183_, lean_object* v_bs_2184_, lean_object* v___y_2185_, lean_object* v___y_2186_, lean_object* v___y_2187_, lean_object* v___y_2188_){
_start:
{
size_t v_sz_boxed_2189_; size_t v_i_boxed_2190_; lean_object* v_res_2191_; 
v_sz_boxed_2189_ = lean_unbox_usize(v_sz_2182_);
lean_dec(v_sz_2182_);
v_i_boxed_2190_ = lean_unbox_usize(v_i_2183_);
lean_dec(v_i_2183_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_Grind_eraseIrrelevantMData_spec__0_spec__0_spec__3(v_pre_2180_, v_post_2181_, v_sz_boxed_2189_, v_i_boxed_2190_, v_bs_2184_, v___y_2185_, v___y_2186_, v___y_2187_);
v_res_2191_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2191_, 0, _res.v0);
}
lean_dec(v___y_2187_);
lean_dec_ref(v___y_2186_);
lean_dec(v___y_2185_);
return v_res_2191_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_Grind_eraseIrrelevantMData_spec__0_spec__0___boxed(lean_object* v_pre_2192_, lean_object* v_post_2193_, lean_object* v_e_2194_, lean_object* v_a_2195_, lean_object* v___y_2196_, lean_object* v___y_2197_, lean_object* v___y_2198_){
_start:
{
lean_object* v_res_2199_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_Grind_eraseIrrelevantMData_spec__0_spec__0(v_pre_2192_, v_post_2193_, v_e_2194_, v_a_2195_, v___y_2196_, v___y_2197_);
v_res_2199_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2199_, 0, _res.v0);
}
lean_dec(v___y_2197_);
lean_dec_ref(v___y_2196_);
lean_dec(v_a_2195_);
return v_res_2199_;
}
}
static lean_object* _init_l_Lean_Core_transform___at___00Lean_Meta_Grind_eraseIrrelevantMData_spec__0___closed__0(void){
_start:
{
lean_object* v___x_2200_; lean_object* v___x_2201_; lean_object* v___x_2202_; 
v___x_2200_ = lean_box(0);
v___x_2201_ = lean_unsigned_to_nat(16u);
v___x_2202_ = lean_mk_array(v___x_2201_, v___x_2200_);
return v___x_2202_;
}
}
static lean_object* _init_l_Lean_Core_transform___at___00Lean_Meta_Grind_eraseIrrelevantMData_spec__0___closed__1(void){
_start:
{
lean_object* v___x_2203_; lean_object* v___x_2204_; lean_object* v___x_2205_; 
v___x_2203_ = lean_obj_once(&l_Lean_Core_transform___at___00Lean_Meta_Grind_eraseIrrelevantMData_spec__0___closed__0, &l_Lean_Core_transform___at___00Lean_Meta_Grind_eraseIrrelevantMData_spec__0___closed__0_once, _init_l_Lean_Core_transform___at___00Lean_Meta_Grind_eraseIrrelevantMData_spec__0___closed__0);
v___x_2204_ = lean_unsigned_to_nat(0u);
v___x_2205_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2205_, 0, v___x_2204_);
lean_ctor_set(v___x_2205_, 1, v___x_2203_);
return v___x_2205_;
}
}
static lean_object* _init_l_Lean_Core_transform___at___00Lean_Meta_Grind_eraseIrrelevantMData_spec__0___closed__2(void){
_start:
{
lean_object* v___x_2206_; lean_object* v___x_2207_; 
v___x_2206_ = lean_obj_once(&l_Lean_Core_transform___at___00Lean_Meta_Grind_eraseIrrelevantMData_spec__0___closed__1, &l_Lean_Core_transform___at___00Lean_Meta_Grind_eraseIrrelevantMData_spec__0___closed__1_once, _init_l_Lean_Core_transform___at___00Lean_Meta_Grind_eraseIrrelevantMData_spec__0___closed__1);
v___x_2207_ = lean_alloc_closure((void*)(l_ST_Prim_mkRef___boxed), 4, 3);
lean_closure_set(v___x_2207_, 0, lean_box(0));
lean_closure_set(v___x_2207_, 1, lean_box(0));
lean_closure_set(v___x_2207_, 2, v___x_2206_);
return v___x_2207_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Core_transform___at___00Lean_Meta_Grind_eraseIrrelevantMData_spec__0(lean_object* v_input_2208_, lean_object* v_pre_2209_, lean_object* v_post_2210_, lean_object* v___y_2211_, lean_object* v___y_2212_){
_start:
{
lean_object* v___x_2214_; lean_object* v___y_2215_; uint8_t v___y_2216_; lean_object* v___y_2217_; uint8_t v___y_2218_; 
v___x_2214_ = lean_obj_once(&l_Lean_Core_transform___at___00Lean_Meta_Grind_eraseIrrelevantMData_spec__0___closed__2, &l_Lean_Core_transform___at___00Lean_Meta_Grind_eraseIrrelevantMData_spec__0___closed__2_once, _init_l_Lean_Core_transform___at___00Lean_Meta_Grind_eraseIrrelevantMData_spec__0___closed__2);
{
struct lean_results_1 _res = l_Lean_Core_transform___at___00Lean_Meta_Grind_eraseIrrelevantMData_spec__0___lam__0(lean_box(0), v___x_2214_, v___y_2211_, v___y_2212_);
v___y_2215_ = _res.v0;
v___y_2216_ = _res.v1;
}
{
struct lean_results_1 _res = l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_Grind_eraseIrrelevantMData_spec__0_spec__0(v_pre_2209_, v_post_2210_, v_input_2208_, v___y_2215_, v___y_2211_, v___y_2212_);
v___y_2217_ = _res.v0;
v___y_2218_ = _res.v1;
}
if (v___y_2218_ == 0)
{
lean_object* v___x_2219_; lean_object* v___y_2220_; uint8_t v___y_2221_; uint8_t v_tag_2222_; 
v___x_2219_ = lean_alloc_closure((void*)(l_ST_Prim_Ref_get___boxed), 4, 3);
lean_closure_set(v___x_2219_, 0, lean_box(0));
lean_closure_set(v___x_2219_, 1, lean_box(0));
lean_closure_set(v___x_2219_, 2, v___y_2215_);
{
struct lean_results_1 _res = l_Lean_Core_transform___at___00Lean_Meta_Grind_eraseIrrelevantMData_spec__0___lam__0(lean_box(0), v___x_2219_, v___y_2211_, v___y_2212_);
v___y_2220_ = _res.v0;
v___y_2221_ = _res.v1;
}
lean_dec(v___y_2220_);
v_tag_2222_ = 0;
struct lean_results_1 _res = {v___y_2217_, v_tag_2222_};
return _res;
}
else
{
lean_dec(v___y_2215_);
struct lean_results_1 _res = {v___y_2217_, v___y_2218_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Core_transform___at___00Lean_Meta_Grind_eraseIrrelevantMData_spec__0___boxed(lean_object* v_input_2223_, lean_object* v_pre_2224_, lean_object* v_post_2225_, lean_object* v___y_2226_, lean_object* v___y_2227_, lean_object* v___y_2228_){
_start:
{
lean_object* v_res_2229_; 
{
struct lean_results_1 _res = l_Lean_Core_transform___at___00Lean_Meta_Grind_eraseIrrelevantMData_spec__0(v_input_2223_, v_pre_2224_, v_post_2225_, v___y_2226_, v___y_2227_);
v_res_2229_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2229_, 0, _res.v0);
}
lean_dec(v___y_2227_);
lean_dec_ref(v___y_2226_);
return v_res_2229_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_eraseIrrelevantMData(lean_object* v_e_2233_, lean_object* v_a_2234_, lean_object* v_a_2235_){
_start:
{
lean_object* v___f_2237_; lean_object* v___x_2238_; 
v___f_2237_ = ((lean_object*)(l_Lean_Meta_Grind_eraseIrrelevantMData___closed__0));
v___x_2238_ = lean_find_expr(v___f_2237_, v_e_2233_);
if (!lean_is_scalar(v___x_2238_))
{
lean_object* v_pre_2240_; lean_object* v___f_2241_; 
lean_dec_ref_known(v___x_2238_, 1);
v_pre_2240_ = ((lean_object*)(l_Lean_Meta_Grind_eraseIrrelevantMData___closed__1));
v___f_2241_ = ((lean_object*)(l_Lean_Meta_Grind_eraseIrrelevantMData___closed__2));
return l_Lean_Core_transform___at___00Lean_Meta_Grind_eraseIrrelevantMData_spec__0(v_e_2233_, v_pre_2240_, v___f_2241_, v_a_2234_, v_a_2235_);
}
else
{
uint8_t v_tag_2239_; 
v_tag_2239_ = 0;
struct lean_results_1 _res = {v_e_2233_, v_tag_2239_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_eraseIrrelevantMData___boxed(lean_object* v_e_2244_, lean_object* v_a_2245_, lean_object* v_a_2246_, lean_object* v_a_2247_){
_start:
{
lean_object* v_res_2248_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_eraseIrrelevantMData(v_e_2244_, v_a_2245_, v_a_2246_);
v_res_2248_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2248_, 0, _res.v0);
}
lean_dec(v_a_2246_);
lean_dec_ref(v_a_2245_);
return v_res_2248_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_Grind_eraseIrrelevantMData_spec__0_spec__0_spec__1(lean_object* v_00_u03b2_2249_, lean_object* v_m_2250_, lean_object* v_a_2251_){
_start:
{
lean_object* v___x_2252_; 
v___x_2252_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_Grind_eraseIrrelevantMData_spec__0_spec__0_spec__1___redArg(v_m_2250_, v_a_2251_);
return v___x_2252_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_Grind_eraseIrrelevantMData_spec__0_spec__0_spec__1___boxed(lean_object* v_00_u03b2_2253_, lean_object* v_m_2254_, lean_object* v_a_2255_){
_start:
{
lean_object* v_res_2256_; 
v_res_2256_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_Grind_eraseIrrelevantMData_spec__0_spec__0_spec__1(v_00_u03b2_2253_, v_m_2254_, v_a_2255_);
lean_dec_ref(v_a_2255_);
lean_dec_ref(v_m_2254_);
return v_res_2256_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwMaxRecDepthAt___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_Grind_eraseIrrelevantMData_spec__0_spec__0_spec__4_spec__6(lean_object* v_00_u03b1_2257_, lean_object* v_ref_2258_, lean_object* v___y_2259_, lean_object* v___y_2260_){
_start:
{
return l_Lean_throwMaxRecDepthAt___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_Grind_eraseIrrelevantMData_spec__0_spec__0_spec__4_spec__6___redArg(v_ref_2258_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwMaxRecDepthAt___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_Grind_eraseIrrelevantMData_spec__0_spec__0_spec__4_spec__6___boxed(lean_object* v_00_u03b1_2264_, lean_object* v_ref_2265_, lean_object* v___y_2266_, lean_object* v___y_2267_, lean_object* v___y_2268_){
_start:
{
lean_object* v_res_2269_; 
{
struct lean_results_1 _res = l_Lean_throwMaxRecDepthAt___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_Grind_eraseIrrelevantMData_spec__0_spec__0_spec__4_spec__6(v_00_u03b1_2264_, v_ref_2265_, v___y_2266_, v___y_2267_);
v_res_2269_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2269_, 0, _res.v0);
}
lean_dec(v___y_2267_);
lean_dec_ref(v___y_2266_);
return v_res_2269_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwInterruptException___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_Grind_eraseIrrelevantMData_spec__0_spec__0_spec__4_spec__7(lean_object* v_00_u03b1_2270_, lean_object* v___y_2271_, lean_object* v___y_2272_){
_start:
{
return l_Lean_throwInterruptException___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_Grind_eraseIrrelevantMData_spec__0_spec__0_spec__4_spec__7___redArg();
}
}
LEAN_EXPORT lean_object* l_Lean_throwInterruptException___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_Grind_eraseIrrelevantMData_spec__0_spec__0_spec__4_spec__7___boxed(lean_object* v_00_u03b1_2276_, lean_object* v___y_2277_, lean_object* v___y_2278_, lean_object* v___y_2279_){
_start:
{
lean_object* v_res_2280_; 
{
struct lean_results_1 _res = l_Lean_throwInterruptException___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_Grind_eraseIrrelevantMData_spec__0_spec__0_spec__4_spec__7(v_00_u03b1_2276_, v___y_2277_, v___y_2278_);
v_res_2280_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2280_, 0, _res.v0);
}
lean_dec(v___y_2278_);
lean_dec_ref(v___y_2277_);
return v_res_2280_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_Grind_eraseIrrelevantMData_spec__0_spec__0_spec__4(lean_object* v_00_u03b1_2281_, lean_object* v_x_2282_, lean_object* v___y_2283_, lean_object* v___y_2284_, lean_object* v___y_2285_){
_start:
{
return l_Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_Grind_eraseIrrelevantMData_spec__0_spec__0_spec__4___redArg(v_x_2282_, v___y_2283_, v___y_2284_, v___y_2285_);
}
}
LEAN_EXPORT lean_object* l_Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_Grind_eraseIrrelevantMData_spec__0_spec__0_spec__4___boxed(lean_object* v_00_u03b1_2289_, lean_object* v_x_2290_, lean_object* v___y_2291_, lean_object* v___y_2292_, lean_object* v___y_2293_, lean_object* v___y_2294_){
_start:
{
lean_object* v_res_2295_; 
{
struct lean_results_1 _res = l_Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_Grind_eraseIrrelevantMData_spec__0_spec__0_spec__4(v_00_u03b1_2289_, v_x_2290_, v___y_2291_, v___y_2292_, v___y_2293_);
v_res_2295_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2295_, 0, _res.v0);
}
lean_dec(v___y_2293_);
lean_dec_ref(v___y_2292_);
lean_dec(v___y_2291_);
return v_res_2295_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_Grind_eraseIrrelevantMData_spec__0_spec__0_spec__5(lean_object* v_00_u03b2_2296_, lean_object* v_m_2297_, lean_object* v_a_2298_, lean_object* v_b_2299_){
_start:
{
lean_object* v___x_2300_; 
v___x_2300_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_Grind_eraseIrrelevantMData_spec__0_spec__0_spec__5___redArg(v_m_2297_, v_a_2298_, v_b_2299_);
return v___x_2300_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_Grind_eraseIrrelevantMData_spec__0_spec__0_spec__1_spec__2(lean_object* v_00_u03b2_2301_, lean_object* v_a_2302_, lean_object* v_x_2303_){
_start:
{
lean_object* v___x_2304_; 
v___x_2304_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_Grind_eraseIrrelevantMData_spec__0_spec__0_spec__1_spec__2___redArg(v_a_2302_, v_x_2303_);
return v___x_2304_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_Grind_eraseIrrelevantMData_spec__0_spec__0_spec__1_spec__2___boxed(lean_object* v_00_u03b2_2305_, lean_object* v_a_2306_, lean_object* v_x_2307_){
_start:
{
lean_object* v_res_2308_; 
v_res_2308_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_Grind_eraseIrrelevantMData_spec__0_spec__0_spec__1_spec__2(v_00_u03b2_2305_, v_a_2306_, v_x_2307_);
lean_dec(v_x_2307_);
lean_dec_ref(v_a_2306_);
return v_res_2308_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_Grind_eraseIrrelevantMData_spec__0_spec__0_spec__5_spec__9(lean_object* v_00_u03b2_2309_, lean_object* v_a_2310_, lean_object* v_x_2311_){
_start:
{
uint8_t v___x_2312_; 
v___x_2312_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_Grind_eraseIrrelevantMData_spec__0_spec__0_spec__5_spec__9___redArg(v_a_2310_, v_x_2311_);
return v___x_2312_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_Grind_eraseIrrelevantMData_spec__0_spec__0_spec__5_spec__9___boxed(lean_object* v_00_u03b2_2313_, lean_object* v_a_2314_, lean_object* v_x_2315_){
_start:
{
uint8_t v_res_2316_; lean_object* v_r_2317_; 
v_res_2316_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_Grind_eraseIrrelevantMData_spec__0_spec__0_spec__5_spec__9(v_00_u03b2_2313_, v_a_2314_, v_x_2315_);
lean_dec(v_x_2315_);
lean_dec_ref(v_a_2314_);
v_r_2317_ = lean_box(v_res_2316_);
return v_r_2317_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_Grind_eraseIrrelevantMData_spec__0_spec__0_spec__5_spec__10(lean_object* v_00_u03b2_2318_, lean_object* v_data_2319_){
_start:
{
lean_object* v___x_2320_; 
v___x_2320_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_Grind_eraseIrrelevantMData_spec__0_spec__0_spec__5_spec__10___redArg(v_data_2319_);
return v___x_2320_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_Grind_eraseIrrelevantMData_spec__0_spec__0_spec__5_spec__11(lean_object* v_00_u03b2_2321_, lean_object* v_a_2322_, lean_object* v_b_2323_, lean_object* v_x_2324_){
_start:
{
lean_object* v___x_2325_; 
v___x_2325_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_Grind_eraseIrrelevantMData_spec__0_spec__0_spec__5_spec__11___redArg(v_a_2322_, v_b_2323_, v_x_2324_);
return v___x_2325_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_Grind_eraseIrrelevantMData_spec__0_spec__0_spec__5_spec__10_spec__11(lean_object* v_00_u03b2_2326_, lean_object* v_i_2327_, lean_object* v_source_2328_, lean_object* v_target_2329_){
_start:
{
lean_object* v___x_2330_; 
v___x_2330_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_Grind_eraseIrrelevantMData_spec__0_spec__0_spec__5_spec__10_spec__11___redArg(v_i_2327_, v_source_2328_, v_target_2329_);
return v___x_2330_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_Grind_eraseIrrelevantMData_spec__0_spec__0_spec__5_spec__10_spec__11_spec__12(lean_object* v_00_u03b2_2331_, lean_object* v_x_2332_, lean_object* v_x_2333_){
_start:
{
lean_object* v___x_2334_; 
v___x_2334_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_Grind_eraseIrrelevantMData_spec__0_spec__0_spec__5_spec__10_spec__11_spec__12___redArg(v_x_2332_, v_x_2333_);
return v___x_2334_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_eraseIrrelevantMData___lam__0(lean_object* v_e_2335_, lean_object* v___y_2336_, lean_object* v___y_2337_, lean_object* v___y_2338_, lean_object* v___y_2339_){
_start:
{
return l_Lean_Meta_Grind_eraseIrrelevantMData(v_e_2335_, v___y_2338_, v___y_2339_);
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_eraseIrrelevantMData___lam__0___boxed(lean_object* v_e_2343_, lean_object* v___y_2344_, lean_object* v___y_2345_, lean_object* v___y_2346_, lean_object* v___y_2347_, lean_object* v___y_2348_){
_start:
{
lean_object* v_res_2349_; 
{
struct lean_results_1 _res = l_Lean_MVarId_eraseIrrelevantMData___lam__0(v_e_2343_, v___y_2344_, v___y_2345_, v___y_2346_, v___y_2347_);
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
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_eraseIrrelevantMData(lean_object* v_mvarId_2351_, lean_object* v_a_2352_, lean_object* v_a_2353_, lean_object* v_a_2354_, lean_object* v_a_2355_){
_start:
{
lean_object* v___f_2357_; 
v___f_2357_ = ((lean_object*)(l_Lean_MVarId_eraseIrrelevantMData___closed__0));
return l_Lean_MVarId_transformTarget(v_mvarId_2351_, v___f_2357_, v_a_2352_, v_a_2353_, v_a_2354_, v_a_2355_);
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_eraseIrrelevantMData___boxed(lean_object* v_mvarId_2360_, lean_object* v_a_2361_, lean_object* v_a_2362_, lean_object* v_a_2363_, lean_object* v_a_2364_, lean_object* v_a_2365_){
_start:
{
lean_object* v_res_2366_; 
{
struct lean_results_1 _res = l_Lean_MVarId_eraseIrrelevantMData(v_mvarId_2360_, v_a_2361_, v_a_2362_, v_a_2363_, v_a_2364_);
v_res_2366_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2366_, 0, _res.v0);
}
lean_dec(v_a_2364_);
lean_dec_ref(v_a_2363_);
lean_dec(v_a_2362_);
lean_dec_ref(v_a_2361_);
return v_res_2366_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_foldProjs(lean_object* v_e_2367_, lean_object* v_a_2368_, lean_object* v_a_2369_, lean_object* v_a_2370_, lean_object* v_a_2371_){
_start:
{
return l_Lean_Meta_Sym_foldProjs(v_e_2367_, v_a_2368_, v_a_2369_, v_a_2370_, v_a_2371_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_foldProjs___boxed(lean_object* v_e_2375_, lean_object* v_a_2376_, lean_object* v_a_2377_, lean_object* v_a_2378_, lean_object* v_a_2379_, lean_object* v_a_2380_){
_start:
{
lean_object* v_res_2381_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_foldProjs(v_e_2375_, v_a_2376_, v_a_2377_, v_a_2378_, v_a_2379_);
v_res_2381_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2381_, 0, _res.v0);
}
lean_dec(v_a_2379_);
lean_dec_ref(v_a_2378_);
lean_dec(v_a_2377_);
lean_dec_ref(v_a_2376_);
return v_res_2381_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_normalize___boxed(lean_object* v_e_2389_, lean_object* v_config_2390_, lean_object* v_a_2391_, lean_object* v_a_2392_, lean_object* v_a_2393_, lean_object* v_a_2394_, lean_object* v_a_00___x40___internal___hyg_2395_){
_start:
{
lean_object* v_res_2396_; 
v_res_2396_ = lean_grind_normalize(v_e_2389_, v_config_2390_, v_a_2391_, v_a_2392_, v_a_2393_, v_a_2394_);
lean_dec(v_a_2394_);
lean_dec_ref(v_a_2393_);
lean_dec(v_a_2392_);
lean_dec_ref(v_a_2391_);
return v_res_2396_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_markAsMatchCond___closed__4(void){
_start:
{
lean_object* v___x_2404_; lean_object* v___x_2405_; lean_object* v___x_2406_; 
v___x_2404_ = lean_box(0);
v___x_2405_ = ((lean_object*)(l_Lean_Meta_Grind_markAsMatchCond___closed__3));
v___x_2406_ = l_Lean_mkConst(v___x_2405_, v___x_2404_);
return v___x_2406_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_markAsMatchCond(lean_object* v_e_2407_){
_start:
{
lean_object* v___x_2408_; lean_object* v___x_2409_; 
v___x_2408_ = lean_obj_once(&l_Lean_Meta_Grind_markAsMatchCond___closed__4, &l_Lean_Meta_Grind_markAsMatchCond___closed__4_once, _init_l_Lean_Meta_Grind_markAsMatchCond___closed__4);
v___x_2409_ = l_Lean_Expr_app___override(v___x_2408_, v_e_2407_);
return v___x_2409_;
}
}
LEAN_EXPORT uint8_t l_Lean_Meta_Grind_isMatchCond(lean_object* v_e_2410_){
_start:
{
lean_object* v___x_2411_; lean_object* v___x_2412_; uint8_t v___x_2413_; 
v___x_2411_ = ((lean_object*)(l_Lean_Meta_Grind_markAsMatchCond___closed__3));
v___x_2412_ = lean_unsigned_to_nat(1u);
v___x_2413_ = l_Lean_Expr_isAppOfArity(v_e_2410_, v___x_2411_, v___x_2412_);
return v___x_2413_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_isMatchCond___boxed(lean_object* v_e_2414_){
_start:
{
uint8_t v_res_2415_; lean_object* v_r_2416_; 
v_res_2415_ = l_Lean_Meta_Grind_isMatchCond(v_e_2414_);
lean_dec_ref(v_e_2414_);
v_r_2416_ = lean_box(v_res_2415_);
return v_r_2416_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_markAsPreMatchCond___closed__2(void){
_start:
{
lean_object* v___x_2422_; lean_object* v___x_2423_; lean_object* v___x_2424_; 
v___x_2422_ = lean_box(0);
v___x_2423_ = ((lean_object*)(l_Lean_Meta_Grind_markAsPreMatchCond___closed__1));
v___x_2424_ = l_Lean_mkConst(v___x_2423_, v___x_2422_);
return v___x_2424_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_markAsPreMatchCond(lean_object* v_e_2425_){
_start:
{
lean_object* v___x_2426_; lean_object* v___x_2427_; 
v___x_2426_ = lean_obj_once(&l_Lean_Meta_Grind_markAsPreMatchCond___closed__2, &l_Lean_Meta_Grind_markAsPreMatchCond___closed__2_once, _init_l_Lean_Meta_Grind_markAsPreMatchCond___closed__2);
v___x_2427_ = l_Lean_Expr_app___override(v___x_2426_, v_e_2425_);
return v___x_2427_;
}
}
LEAN_EXPORT uint8_t l_Lean_Meta_Grind_isPreMatchCond(lean_object* v_e_2428_){
_start:
{
lean_object* v___x_2429_; lean_object* v___x_2430_; uint8_t v___x_2431_; 
v___x_2429_ = ((lean_object*)(l_Lean_Meta_Grind_markAsPreMatchCond___closed__1));
v___x_2430_ = lean_unsigned_to_nat(1u);
v___x_2431_ = l_Lean_Expr_isAppOfArity(v_e_2428_, v___x_2429_, v___x_2430_);
return v___x_2431_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_isPreMatchCond___boxed(lean_object* v_e_2432_){
_start:
{
uint8_t v_res_2433_; lean_object* v_r_2434_; 
v_res_2433_ = l_Lean_Meta_Grind_isPreMatchCond(v_e_2432_);
lean_dec_ref(v_e_2432_);
v_r_2434_ = lean_box(v_res_2433_);
return v_r_2434_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_reducePreMatchCond___redArg(lean_object* v_e_2437_, lean_object* v_a_2438_){
_start:
{
lean_object* v___y_2443_; uint8_t v___y_2444_; 
lean_inc_ref(v_e_2437_);
{
struct lean_results_1 _res = l_Lean_Meta_instantiateMVarsIfMVarApp___redArg(v_e_2437_, v_a_2438_);
v___y_2443_ = _res.v0;
v___y_2444_ = _res.v1;
}
if (v___y_2444_ == 0)
{
lean_object* v___x_2445_; uint8_t v___x_2446_; 
v___x_2445_ = l_Lean_Expr_cleanupAnnotations(v___y_2443_);
lean_dec(v___y_2443_);
v___x_2446_ = l_Lean_Expr_isApp(v___x_2445_);
if (v___x_2446_ == 0)
{
lean_dec_ref(v___x_2445_);
lean_dec_ref(v_e_2437_);
goto v___jp_2440_;
}
else
{
lean_object* v___x_2447_; lean_object* v___x_2448_; uint8_t v___x_2449_; 
v___x_2447_ = l_Lean_Expr_appFnCleanup___redArg(v___x_2445_);
lean_dec_ref(v___x_2445_);
v___x_2448_ = ((lean_object*)(l_Lean_Meta_Grind_markAsPreMatchCond___closed__1));
v___x_2449_ = l_Lean_Expr_isConstOf(v___x_2447_, v___x_2448_);
lean_dec_ref(v___x_2447_);
if (v___x_2449_ == 0)
{
lean_dec_ref(v_e_2437_);
goto v___jp_2440_;
}
else
{
lean_object* v___x_2450_; uint8_t v_tag_2451_; 
v___x_2450_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2450_, 0, v_e_2437_);
v_tag_2451_ = 0;
struct lean_results_1 _res = {v___x_2450_, v_tag_2451_};
return _res;
}
}
}
else
{
uint8_t v_tag_2452_; 
lean_dec_ref(v_e_2437_);
v_tag_2452_ = 1;
struct lean_results_1 _res = {v___y_2443_, v_tag_2452_};
return _res;
}
v___jp_2440_:
{
lean_object* v___x_2441_; uint8_t v_tag_2442_; 
v___x_2441_ = ((lean_object*)(l_Lean_Meta_Grind_reducePreMatchCond___redArg___closed__0));
v_tag_2442_ = 0;
struct lean_results_1 _res = {v___x_2441_, v_tag_2442_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_reducePreMatchCond___redArg___boxed(lean_object* v_e_2453_, lean_object* v_a_2454_, lean_object* v_a_2455_){
_start:
{
lean_object* v_res_2456_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_reducePreMatchCond___redArg(v_e_2453_, v_a_2454_);
v_res_2456_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2456_, 0, _res.v0);
}
lean_dec(v_a_2454_);
return v_res_2456_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_reducePreMatchCond(lean_object* v_e_2457_, lean_object* v_a_2458_, lean_object* v_a_2459_, lean_object* v_a_2460_, lean_object* v_a_2461_, lean_object* v_a_2462_, lean_object* v_a_2463_, lean_object* v_a_2464_){
_start:
{
return l_Lean_Meta_Grind_reducePreMatchCond___redArg(v_e_2457_, v_a_2462_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_reducePreMatchCond___boxed(lean_object* v_e_2468_, lean_object* v_a_2469_, lean_object* v_a_2470_, lean_object* v_a_2471_, lean_object* v_a_2472_, lean_object* v_a_2473_, lean_object* v_a_2474_, lean_object* v_a_2475_, lean_object* v_a_2476_){
_start:
{
lean_object* v_res_2477_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_reducePreMatchCond(v_e_2468_, v_a_2469_, v_a_2470_, v_a_2471_, v_a_2472_, v_a_2473_, v_a_2474_, v_a_2475_);
v_res_2477_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2477_, 0, _res.v0);
}
lean_dec(v_a_2475_);
lean_dec_ref(v_a_2474_);
lean_dec(v_a_2473_);
lean_dec_ref(v_a_2472_);
lean_dec(v_a_2471_);
lean_dec_ref(v_a_2470_);
lean_dec(v_a_2469_);
return v_res_2477_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Util_0____regBuiltin_Lean_Meta_Grind_reducePreMatchCond_declare__53_00___x40_Lean_Meta_Tactic_Grind_Util_2249970803____hygCtx___hyg_11_(){
_start:
{
lean_object* v___x_2495_; lean_object* v___x_2496_; lean_object* v___x_2497_; 
v___x_2495_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Util_0____regBuiltin_Lean_Meta_Grind_reducePreMatchCond_declare__53___closed__2_00___x40_Lean_Meta_Tactic_Grind_Util_2249970803____hygCtx___hyg_11_));
v___x_2496_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Util_0____regBuiltin_Lean_Meta_Grind_reducePreMatchCond_declare__53___closed__4_00___x40_Lean_Meta_Tactic_Grind_Util_2249970803____hygCtx___hyg_11_));
v___x_2497_ = lean_alloc_closure((void*)(l_Lean_Meta_Grind_reducePreMatchCond___boxed), 9, 0);
return l_Lean_Meta_Simp_registerBuiltinDSimproc(v___x_2495_, v___x_2496_, v___x_2497_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Util_0____regBuiltin_Lean_Meta_Grind_reducePreMatchCond_declare__53_00___x40_Lean_Meta_Tactic_Grind_Util_2249970803____hygCtx___hyg_11____boxed(lean_object* v_a_2500_){
_start:
{
lean_object* v_res_2501_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Util_0____regBuiltin_Lean_Meta_Grind_reducePreMatchCond_declare__53_00___x40_Lean_Meta_Tactic_Grind_Util_2249970803____hygCtx___hyg_11_();
v_res_2501_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2501_, 0, _res.v0);
}
return v_res_2501_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_addPreMatchCondSimproc(lean_object* v_s_2502_, lean_object* v_a_2503_, lean_object* v_a_2504_){
_start:
{
lean_object* v___x_2506_; uint8_t v___x_2507_; 
v___x_2506_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Util_0____regBuiltin_Lean_Meta_Grind_reducePreMatchCond_declare__53___closed__2_00___x40_Lean_Meta_Tactic_Grind_Util_2249970803____hygCtx___hyg_11_));
v___x_2507_ = 0;
return l_Lean_Meta_Simp_Simprocs_add(v_s_2502_, v___x_2506_, v___x_2507_, v_a_2503_, v_a_2504_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_addPreMatchCondSimproc___boxed(lean_object* v_s_2510_, lean_object* v_a_2511_, lean_object* v_a_2512_, lean_object* v_a_2513_){
_start:
{
lean_object* v_res_2514_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_addPreMatchCondSimproc(v_s_2510_, v_a_2511_, v_a_2512_);
v_res_2514_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2514_, 0, _res.v0);
}
lean_dec(v_a_2512_);
lean_dec_ref(v_a_2511_);
return v_res_2514_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_replacePreMatchCond___lam__0(lean_object* v_e_2515_, lean_object* v___y_2516_, lean_object* v___y_2517_, lean_object* v___y_2518_, lean_object* v___y_2519_){
_start:
{
lean_object* v___x_2525_; uint8_t v___x_2526_; 
v___x_2525_ = l_Lean_Expr_cleanupAnnotations(v_e_2515_);
v___x_2526_ = l_Lean_Expr_isApp(v___x_2525_);
if (v___x_2526_ == 0)
{
lean_dec_ref(v___x_2525_);
goto v___jp_2521_;
}
else
{
lean_object* v___x_2527_; lean_object* v___x_2528_; uint8_t v___x_2529_; 
v___x_2527_ = l_Lean_Expr_appFnCleanup___redArg(v___x_2525_);
v___x_2528_ = ((lean_object*)(l_Lean_Meta_Grind_markAsPreMatchCond___closed__1));
v___x_2529_ = l_Lean_Expr_isConstOf(v___x_2527_, v___x_2528_);
lean_dec_ref(v___x_2527_);
if (v___x_2529_ == 0)
{
lean_dec_ref(v___x_2525_);
goto v___jp_2521_;
}
else
{
lean_object* v_arg_2530_; lean_object* v___x_2531_; lean_object* v___x_2532_; lean_object* v___x_2533_; uint8_t v_tag_2534_; 
lean_dec_ref(v_e_2515_);
v_arg_2530_ = lean_ctor_get(v___x_2525_, 1);
lean_inc_ref(v_arg_2530_);
lean_dec_ref(v___x_2525_);
v___x_2531_ = l_Lean_Meta_Grind_markAsMatchCond(v_arg_2530_);
v___x_2532_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2532_, 0, v___x_2531_);
v___x_2533_ = lean_alloc_ctor(2, 1, 0);
lean_ctor_set(v___x_2533_, 0, v___x_2532_);
v_tag_2534_ = 0;
struct lean_results_1 _res = {v___x_2533_, v_tag_2534_};
return _res;
}
}
v___jp_2521_:
{
lean_object* v___x_2522_; lean_object* v___x_2523_; uint8_t v_tag_2524_; 
v___x_2522_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2522_, 0, v_e_2515_);
v___x_2523_ = lean_alloc_ctor(2, 1, 0);
lean_ctor_set(v___x_2523_, 0, v___x_2522_);
v_tag_2524_ = 0;
struct lean_results_1 _res = {v___x_2523_, v_tag_2524_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_replacePreMatchCond___lam__0___boxed(lean_object* v_e_2535_, lean_object* v___y_2536_, lean_object* v___y_2537_, lean_object* v___y_2538_, lean_object* v___y_2539_, lean_object* v___y_2540_){
_start:
{
lean_object* v_res_2541_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_replacePreMatchCond___lam__0(v_e_2535_, v___y_2536_, v___y_2537_, v___y_2538_, v___y_2539_);
v_res_2541_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2541_, 0, _res.v0);
}
lean_dec(v___y_2539_);
lean_dec_ref(v___y_2538_);
lean_dec(v___y_2537_);
lean_dec_ref(v___y_2536_);
return v_res_2541_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_replacePreMatchCond___lam__1(lean_object* v_e_2542_, lean_object* v___y_2543_, lean_object* v___y_2544_, lean_object* v___y_2545_, lean_object* v___y_2546_){
_start:
{
lean_object* v___x_2548_; uint8_t v_tag_2549_; 
v___x_2548_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2548_, 0, v_e_2542_);
v_tag_2549_ = 0;
struct lean_results_1 _res = {v___x_2548_, v_tag_2549_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_replacePreMatchCond___lam__1___boxed(lean_object* v_e_2550_, lean_object* v___y_2551_, lean_object* v___y_2552_, lean_object* v___y_2553_, lean_object* v___y_2554_, lean_object* v___y_2555_){
_start:
{
lean_object* v_res_2556_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_replacePreMatchCond___lam__1(v_e_2550_, v___y_2551_, v___y_2552_, v___y_2553_, v___y_2554_);
v_res_2556_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2556_, 0, _res.v0);
}
lean_dec(v___y_2554_);
lean_dec_ref(v___y_2553_);
lean_dec(v___y_2552_);
lean_dec_ref(v___y_2551_);
return v_res_2556_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Core_transform___at___00Lean_Meta_Grind_replacePreMatchCond_spec__0___lam__0(lean_object* v_00_u03b1_2557_, lean_object* v_x_2558_, lean_object* v___y_2559_, lean_object* v___y_2560_, lean_object* v___y_2561_, lean_object* v___y_2562_){
_start:
{
lean_object* v___x_2564_; uint8_t v_tag_2565_; 
v___x_2564_ = lean_apply_1(v_x_2558_, lean_box(0));
v_tag_2565_ = 0;
struct lean_results_1 _res = {v___x_2564_, v_tag_2565_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Core_transform___at___00Lean_Meta_Grind_replacePreMatchCond_spec__0___lam__0___boxed(lean_object* v_00_u03b1_2566_, lean_object* v_x_2567_, lean_object* v___y_2568_, lean_object* v___y_2569_, lean_object* v___y_2570_, lean_object* v___y_2571_, lean_object* v___y_2572_){
_start:
{
lean_object* v_res_2573_; 
{
struct lean_results_1 _res = l_Lean_Core_transform___at___00Lean_Meta_Grind_replacePreMatchCond_spec__0___lam__0(v_00_u03b1_2566_, v_x_2567_, v___y_2568_, v___y_2569_, v___y_2570_, v___y_2571_);
v_res_2573_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2573_, 0, _res.v0);
}
lean_dec(v___y_2571_);
lean_dec_ref(v___y_2570_);
lean_dec(v___y_2569_);
lean_dec_ref(v___y_2568_);
return v_res_2573_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_Grind_replacePreMatchCond_spec__0_spec__0___lam__0(lean_object* v_00_u03b1_2574_, lean_object* v_x_2575_, lean_object* v___y_2576_, lean_object* v___y_2577_, lean_object* v___y_2578_, lean_object* v___y_2579_){
_start:
{
lean_object* v___x_2581_; uint8_t v_tag_2582_; 
v___x_2581_ = lean_apply_1(v_x_2575_, lean_box(0));
v_tag_2582_ = 0;
struct lean_results_1 _res = {v___x_2581_, v_tag_2582_};
return _res;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_Grind_replacePreMatchCond_spec__0_spec__0___lam__0___boxed(lean_object* v_00_u03b1_2583_, lean_object* v_x_2584_, lean_object* v___y_2585_, lean_object* v___y_2586_, lean_object* v___y_2587_, lean_object* v___y_2588_, lean_object* v___y_2589_){
_start:
{
lean_object* v_res_2590_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_Grind_replacePreMatchCond_spec__0_spec__0___lam__0(v_00_u03b1_2583_, v_x_2584_, v___y_2585_, v___y_2586_, v___y_2587_, v___y_2588_);
v_res_2590_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2590_, 0, _res.v0);
}
lean_dec(v___y_2588_);
lean_dec_ref(v___y_2587_);
lean_dec(v___y_2586_);
lean_dec_ref(v___y_2585_);
return v_res_2590_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_Grind_replacePreMatchCond_spec__0_spec__0_spec__3___redArg(lean_object* v_x_2591_, lean_object* v___y_2592_, lean_object* v___y_2593_, lean_object* v___y_2594_, lean_object* v___y_2595_, lean_object* v___y_2596_){
_start:
{
lean_object* v___y_2599_; uint8_t v___y_2603_; uint8_t v___y_2604_; uint8_t v___y_2605_; lean_object* v___y_2606_; lean_object* v___y_2607_; uint16_t v___y_2608_; lean_object* v___y_2609_; lean_object* v_toCold_2614_; lean_object* v_currRecDepth_2615_; lean_object* v_ref_2616_; uint16_t v_optionFlags_2617_; uint8_t v_suppressElabErrors_2618_; uint8_t v_checkDeprecated_2619_; uint8_t v_isRecordingDeps_2620_; lean_object* v_maxRecDepth_2621_; lean_object* v_cancelTk_x3f_2622_; 
v_toCold_2614_ = lean_ctor_get(v___y_2595_, 0);
v_currRecDepth_2615_ = lean_ctor_get(v___y_2595_, 1);
v_ref_2616_ = lean_ctor_get(v___y_2595_, 2);
v_optionFlags_2617_ = lean_ctor_get_uint16(v___y_2595_, sizeof(void*)*3);
v_suppressElabErrors_2618_ = lean_ctor_get_uint8(v___y_2595_, sizeof(void*)*3 + 2);
v_checkDeprecated_2619_ = lean_ctor_get_uint8(v___y_2595_, sizeof(void*)*3 + 3);
v_isRecordingDeps_2620_ = lean_ctor_get_uint8(v___y_2595_, sizeof(void*)*3 + 4);
v_maxRecDepth_2621_ = lean_ctor_get(v_toCold_2614_, 3);
v_cancelTk_x3f_2622_ = lean_ctor_get(v_toCold_2614_, 10);
if (lean_obj_tag(v_cancelTk_x3f_2622_) == 1)
{
lean_object* v_val_2628_; uint8_t v___x_2629_; 
v_val_2628_ = lean_ctor_get(v_cancelTk_x3f_2622_, 0);
v___x_2629_ = l_IO_CancelToken_isSet(v_val_2628_);
if (v___x_2629_ == 0)
{
goto v___jp_2623_;
}
else
{
lean_object* v___y_2630_; uint8_t v___y_2631_; uint8_t v_tag_2632_; 
lean_dec_ref(v_x_2591_);
{
struct lean_results_1 _res = l_Lean_throwInterruptException___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_Grind_eraseIrrelevantMData_spec__0_spec__0_spec__4_spec__7___redArg();
v___y_2630_ = _res.v0;
v___y_2631_ = _res.v1;
}
v_tag_2632_ = 1;
struct lean_results_1 _res = {v___y_2630_, v_tag_2632_};
return _res;
}
}
else
{
goto v___jp_2623_;
}
v___jp_2598_:
{
if (lean_ptr_tag(v___y_2599_) == 0)
{
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___y_2599_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___y_2599_);
lean_dec_ref(v___y_2599_);
return _res;
}
else
{
lean_object* v_a_2600_; uint8_t v_tag_2601_; 
v_a_2600_ = lean_ctor_get(v___y_2599_, 0);
lean_inc(v_a_2600_);
lean_dec_ref_known(v___y_2599_, 1);
v_tag_2601_ = 1;
struct lean_results_1 _res = {v_a_2600_, v_tag_2601_};
return _res;
}
}
v___jp_2602_:
{
lean_object* v___x_2610_; lean_object* v___x_2611_; lean_object* v___x_2612_; lean_object* v___x_2613_; 
v___x_2610_ = lean_unsigned_to_nat(1u);
v___x_2611_ = lean_nat_add(v___y_2609_, v___x_2610_);
lean_inc_ref(v___y_2606_);
v___x_2612_ = lean_alloc_ctor(0, 3, 5);
lean_ctor_set(v___x_2612_, 0, v___y_2606_);
lean_ctor_set(v___x_2612_, 1, v___x_2611_);
lean_ctor_set(v___x_2612_, 2, v___y_2607_);
lean_ctor_set_uint16(v___x_2612_, sizeof(void*)*3, v___y_2608_);
lean_ctor_set_uint8(v___x_2612_, sizeof(void*)*3 + 2, v___y_2603_);
lean_ctor_set_uint8(v___x_2612_, sizeof(void*)*3 + 3, v___y_2605_);
lean_ctor_set_uint8(v___x_2612_, sizeof(void*)*3 + 4, v___y_2604_);
lean_inc(v___y_2596_);
lean_inc(v___y_2594_);
lean_inc_ref(v___y_2593_);
lean_inc(v___y_2592_);
v___x_2613_ = lean_apply_6(v_x_2591_, v___y_2592_, v___y_2593_, v___y_2594_, v___x_2612_, v___y_2596_, lean_box(0));
v___y_2599_ = v___x_2613_;
goto v___jp_2598_;
}
v___jp_2623_:
{
lean_object* v___x_2624_; uint8_t v___x_2625_; 
v___x_2624_ = lean_unsigned_to_nat(0u);
v___x_2625_ = lean_nat_dec_eq(v_maxRecDepth_2621_, v___x_2624_);
if (v___x_2625_ == 0)
{
uint8_t v___x_2626_; 
v___x_2626_ = lean_nat_dec_eq(v_currRecDepth_2615_, v_maxRecDepth_2621_);
if (v___x_2626_ == 0)
{
lean_inc(v_ref_2616_);
v___y_2603_ = v_suppressElabErrors_2618_;
v___y_2604_ = v_isRecordingDeps_2620_;
v___y_2605_ = v_checkDeprecated_2619_;
v___y_2606_ = v_toCold_2614_;
v___y_2607_ = v_ref_2616_;
v___y_2608_ = v_optionFlags_2617_;
v___y_2609_ = v_currRecDepth_2615_;
goto v___jp_2602_;
}
else
{
lean_object* v___x_2627_; 
lean_dec_ref(v_x_2591_);
lean_inc(v_ref_2616_);
{
struct lean_results_1 _res = l_Lean_throwMaxRecDepthAt___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_Grind_eraseIrrelevantMData_spec__0_spec__0_spec__4_spec__6___redArg(v_ref_2616_);
v___x_2627_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_2627_, 0, _res.v0);
}
v___y_2599_ = v___x_2627_;
goto v___jp_2598_;
}
}
else
{
lean_inc(v_ref_2616_);
v___y_2603_ = v_suppressElabErrors_2618_;
v___y_2604_ = v_isRecordingDeps_2620_;
v___y_2605_ = v_checkDeprecated_2619_;
v___y_2606_ = v_toCold_2614_;
v___y_2607_ = v_ref_2616_;
v___y_2608_ = v_optionFlags_2617_;
v___y_2609_ = v_currRecDepth_2615_;
goto v___jp_2602_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_Grind_replacePreMatchCond_spec__0_spec__0_spec__3___redArg___boxed(lean_object* v_x_2633_, lean_object* v___y_2634_, lean_object* v___y_2635_, lean_object* v___y_2636_, lean_object* v___y_2637_, lean_object* v___y_2638_, lean_object* v___y_2639_){
_start:
{
lean_object* v_res_2640_; 
{
struct lean_results_1 _res = l_Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_Grind_replacePreMatchCond_spec__0_spec__0_spec__3___redArg(v_x_2633_, v___y_2634_, v___y_2635_, v___y_2636_, v___y_2637_, v___y_2638_);
v_res_2640_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2640_, 0, _res.v0);
}
lean_dec(v___y_2638_);
lean_dec_ref(v___y_2637_);
lean_dec(v___y_2636_);
lean_dec_ref(v___y_2635_);
lean_dec(v___y_2634_);
return v_res_2640_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_Grind_replacePreMatchCond_spec__0_spec__0_spec__2(lean_object* v_pre_2641_, lean_object* v_post_2642_, size_t v_sz_2643_, size_t v_i_2644_, lean_object* v_bs_2645_, lean_object* v___y_2646_, lean_object* v___y_2647_, lean_object* v___y_2648_, lean_object* v___y_2649_, lean_object* v___y_2650_){
_start:
{
uint8_t v___x_2652_; 
v___x_2652_ = lean_usize_dec_lt(v_i_2644_, v_sz_2643_);
if (v___x_2652_ == 0)
{
uint8_t v_tag_2653_; 
lean_dec_ref(v_post_2642_);
lean_dec_ref(v_pre_2641_);
v_tag_2653_ = 0;
struct lean_results_1 _res = {v_bs_2645_, v_tag_2653_};
return _res;
}
else
{
lean_object* v_v_2654_; lean_object* v___x_2655_; lean_object* v_bs_x27_2656_; lean_object* v___y_2657_; uint8_t v___y_2658_; 
v_v_2654_ = lean_array_uget(v_bs_2645_, v_i_2644_);
v___x_2655_ = lean_unsigned_to_nat(0u);
v_bs_x27_2656_ = lean_array_uset(v_bs_2645_, v_i_2644_, v___x_2655_);
lean_inc_ref(v_post_2642_);
lean_inc_ref(v_pre_2641_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_Grind_replacePreMatchCond_spec__0_spec__0(v_pre_2641_, v_post_2642_, v_v_2654_, v___y_2646_, v___y_2647_, v___y_2648_, v___y_2649_, v___y_2650_);
v___y_2657_ = _res.v0;
v___y_2658_ = _res.v1;
}
if (v___y_2658_ == 0)
{
size_t v___x_2659_; size_t v___x_2660_; lean_object* v___x_2661_; 
v___x_2659_ = ((size_t)1ULL);
v___x_2660_ = lean_usize_add(v_i_2644_, v___x_2659_);
v___x_2661_ = lean_array_uset(v_bs_x27_2656_, v_i_2644_, v___y_2657_);
v_i_2644_ = v___x_2660_;
v_bs_2645_ = v___x_2661_;
goto _start;
}
else
{
uint8_t v_tag_2664_; 
lean_dec_ref(v_bs_x27_2656_);
lean_dec_ref(v_post_2642_);
lean_dec_ref(v_pre_2641_);
v_tag_2664_ = 1;
struct lean_results_1 _res = {v___y_2657_, v_tag_2664_};
return _res;
}
}
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_Grind_replacePreMatchCond_spec__0_spec__0___lam__1(lean_object* v___x_2665_, lean_object* v_pre_2666_, lean_object* v_e_2667_, lean_object* v_post_2668_, lean_object* v___y_2669_, lean_object* v___y_2670_, lean_object* v___y_2671_, lean_object* v___y_2672_, lean_object* v___y_2673_){
_start:
{
lean_object* v___y_2675_; uint8_t v___y_2676_; 
{
struct lean_results_1 _res = l_Lean_Core_checkSystem(v___x_2665_, v___y_2672_, v___y_2673_);
v___y_2675_ = _res.v0;
v___y_2676_ = _res.v1;
}
if (v___y_2676_ == 0)
{
lean_object* v___x_2677_; 
lean_dec(v___y_2675_);
lean_inc_ref(v_pre_2666_);
lean_inc(v___y_2673_);
lean_inc_ref(v___y_2672_);
lean_inc(v___y_2671_);
lean_inc_ref(v___y_2670_);
lean_inc_ref(v_e_2667_);
v___x_2677_ = lean_apply_6(v_pre_2666_, v_e_2667_, v___y_2670_, v___y_2671_, v___y_2672_, v___y_2673_, lean_box(0));
if (lean_ptr_tag(v___x_2677_) == 0)
{
lean_object* v_a_2678_; lean_object* v___y_2680_; lean_object* v_f_2681_; lean_object* v_args_2682_; lean_object* v___y_2694_; 
v_a_2678_ = lean_ctor_get(v___x_2677_, 0);
lean_inc(v_a_2678_);
lean_dec_ref_known(v___x_2677_, 1);
switch(lean_obj_tag(v_a_2678_))
{
case 0:
{
lean_object* v_e_2810_; uint8_t v_tag_2811_; 
lean_dec_ref(v_post_2668_);
lean_dec_ref(v_e_2667_);
lean_dec_ref(v_pre_2666_);
v_e_2810_ = lean_ctor_get(v_a_2678_, 0);
lean_inc_ref(v_e_2810_);
lean_dec_ref_known(v_a_2678_, 1);
v_tag_2811_ = 0;
struct lean_results_1 _res = {v_e_2810_, v_tag_2811_};
return _res;
}
case 1:
{
lean_object* v_e_2812_; lean_object* v___y_2813_; uint8_t v___y_2814_; 
lean_dec_ref(v_e_2667_);
v_e_2812_ = lean_ctor_get(v_a_2678_, 0);
lean_inc_ref(v_e_2812_);
lean_dec_ref_known(v_a_2678_, 1);
lean_inc_ref(v_post_2668_);
lean_inc_ref(v_pre_2666_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_Grind_replacePreMatchCond_spec__0_spec__0(v_pre_2666_, v_post_2668_, v_e_2812_, v___y_2669_, v___y_2670_, v___y_2671_, v___y_2672_, v___y_2673_);
v___y_2813_ = _res.v0;
v___y_2814_ = _res.v1;
}
if (v___y_2814_ == 0)
{
return l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit_visitPost___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_Grind_replacePreMatchCond_spec__0_spec__0_spec__1(v_pre_2666_, v_post_2668_, v___y_2813_, v___y_2669_, v___y_2670_, v___y_2671_, v___y_2672_, v___y_2673_);
}
else
{
lean_dec_ref(v_post_2668_);
lean_dec_ref(v_pre_2666_);
struct lean_results_1 _res = {v___y_2813_, v___y_2814_};
return _res;
}
}
case 2:
{
lean_object* v_e_x3f_2817_; 
v_e_x3f_2817_ = lean_ctor_get(v_a_2678_, 0);
lean_inc(v_e_x3f_2817_);
lean_dec_ref_known(v_a_2678_, 1);
if (!lean_is_scalar(v_e_x3f_2817_))
{
lean_object* v_val_2818_; 
lean_dec_ref(v_e_2667_);
v_val_2818_ = lean_ctor_get(v_e_x3f_2817_, 0);
lean_inc(v_val_2818_);
lean_dec_ref_known(v_e_x3f_2817_, 1);
v___y_2694_ = v_val_2818_;
goto v___jp_2693_;
}
else
{
v___y_2694_ = v_e_2667_;
goto v___jp_2693_;
}
}
default: LEAN_UNREACHABLE();
}
v___jp_2679_:
{
lean_object* v___y_2683_; uint8_t v___y_2684_; 
lean_inc_ref(v_post_2668_);
lean_inc_ref(v_pre_2666_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_Grind_replacePreMatchCond_spec__0_spec__0(v_pre_2666_, v_post_2668_, v_f_2681_, v___y_2669_, v___y_2670_, v___y_2671_, v___y_2672_, v___y_2673_);
v___y_2683_ = _res.v0;
v___y_2684_ = _res.v1;
}
if (v___y_2684_ == 0)
{
size_t v_sz_2685_; size_t v___x_2686_; lean_object* v___y_2687_; uint8_t v___y_2688_; 
v_sz_2685_ = lean_array_size(v_args_2682_);
v___x_2686_ = ((size_t)0ULL);
lean_inc_ref(v_post_2668_);
lean_inc_ref(v_pre_2666_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_Grind_replacePreMatchCond_spec__0_spec__0_spec__2(v_pre_2666_, v_post_2668_, v_sz_2685_, v___x_2686_, v_args_2682_, v___y_2669_, v___y_2670_, v___y_2671_, v___y_2672_, v___y_2673_);
v___y_2687_ = _res.v0;
v___y_2688_ = _res.v1;
}
if (v___y_2688_ == 0)
{
lean_object* v___x_2689_; 
v___x_2689_ = l_Lean_Expr_updateAppN(v___y_2680_, v___y_2683_, v___y_2687_);
lean_dec(v___y_2687_);
lean_dec_ref(v___y_2680_);
return l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit_visitPost___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_Grind_replacePreMatchCond_spec__0_spec__0_spec__1(v_pre_2666_, v_post_2668_, v___x_2689_, v___y_2669_, v___y_2670_, v___y_2671_, v___y_2672_, v___y_2673_);
}
else
{
uint8_t v_tag_2692_; 
lean_dec(v___y_2683_);
lean_dec_ref(v___y_2680_);
lean_dec_ref(v_post_2668_);
lean_dec_ref(v_pre_2666_);
v_tag_2692_ = 1;
struct lean_results_1 _res = {v___y_2687_, v_tag_2692_};
return _res;
}
}
else
{
lean_dec_ref(v_args_2682_);
lean_dec_ref(v___y_2680_);
lean_dec_ref(v_post_2668_);
lean_dec_ref(v_pre_2666_);
struct lean_results_1 _res = {v___y_2683_, v___y_2684_};
return _res;
}
}
v___jp_2693_:
{
switch(lean_ptr_tag(v___y_2694_))
{
case 7:
{
lean_object* v_binderName_2695_; lean_object* v_binderType_2696_; lean_object* v_body_2697_; uint8_t v_binderInfo_2698_; lean_object* v___y_2699_; uint8_t v___y_2700_; 
v_binderName_2695_ = lean_ctor_get(v___y_2694_, 0);
v_binderType_2696_ = lean_ctor_get(v___y_2694_, 1);
v_body_2697_ = lean_ctor_get(v___y_2694_, 2);
v_binderInfo_2698_ = lean_ctor_get_uint8(v___y_2694_, sizeof(void*)*3 + 8);
lean_inc_ref(v_binderType_2696_);
lean_inc_ref(v_post_2668_);
lean_inc_ref(v_pre_2666_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_Grind_replacePreMatchCond_spec__0_spec__0(v_pre_2666_, v_post_2668_, v_binderType_2696_, v___y_2669_, v___y_2670_, v___y_2671_, v___y_2672_, v___y_2673_);
v___y_2699_ = _res.v0;
v___y_2700_ = _res.v1;
}
if (v___y_2700_ == 0)
{
lean_object* v___y_2701_; uint8_t v___y_2702_; 
lean_inc_ref(v_body_2697_);
lean_inc_ref(v_post_2668_);
lean_inc_ref(v_pre_2666_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_Grind_replacePreMatchCond_spec__0_spec__0(v_pre_2666_, v_post_2668_, v_body_2697_, v___y_2669_, v___y_2670_, v___y_2671_, v___y_2672_, v___y_2673_);
v___y_2701_ = _res.v0;
v___y_2702_ = _res.v1;
}
if (v___y_2702_ == 0)
{
size_t v___x_2703_; size_t v___x_2704_; uint8_t v___x_2705_; 
v___x_2703_ = lean_ptr_addr(v_binderType_2696_);
v___x_2704_ = lean_ptr_addr(v___y_2699_);
v___x_2705_ = lean_usize_dec_eq(v___x_2703_, v___x_2704_);
if (v___x_2705_ == 0)
{
lean_object* v___x_2706_; 
lean_inc(v_binderName_2695_);
lean_dec_ref_known(v___y_2694_, 3);
v___x_2706_ = l_Lean_Expr_forallE___override(v_binderName_2695_, v___y_2699_, v___y_2701_, v_binderInfo_2698_);
return l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit_visitPost___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_Grind_replacePreMatchCond_spec__0_spec__0_spec__1(v_pre_2666_, v_post_2668_, v___x_2706_, v___y_2669_, v___y_2670_, v___y_2671_, v___y_2672_, v___y_2673_);
}
else
{
size_t v___x_2709_; size_t v___x_2710_; uint8_t v___x_2711_; 
v___x_2709_ = lean_ptr_addr(v_body_2697_);
v___x_2710_ = lean_ptr_addr(v___y_2701_);
v___x_2711_ = lean_usize_dec_eq(v___x_2709_, v___x_2710_);
if (v___x_2711_ == 0)
{
lean_object* v___x_2712_; 
lean_inc(v_binderName_2695_);
lean_dec_ref_known(v___y_2694_, 3);
v___x_2712_ = l_Lean_Expr_forallE___override(v_binderName_2695_, v___y_2699_, v___y_2701_, v_binderInfo_2698_);
return l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit_visitPost___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_Grind_replacePreMatchCond_spec__0_spec__0_spec__1(v_pre_2666_, v_post_2668_, v___x_2712_, v___y_2669_, v___y_2670_, v___y_2671_, v___y_2672_, v___y_2673_);
}
else
{
uint8_t v___x_2715_; 
v___x_2715_ = l_Lean_instBEqBinderInfo_beq(v_binderInfo_2698_, v_binderInfo_2698_);
if (v___x_2715_ == 0)
{
lean_object* v___x_2716_; 
lean_inc(v_binderName_2695_);
lean_dec_ref_known(v___y_2694_, 3);
v___x_2716_ = l_Lean_Expr_forallE___override(v_binderName_2695_, v___y_2699_, v___y_2701_, v_binderInfo_2698_);
return l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit_visitPost___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_Grind_replacePreMatchCond_spec__0_spec__0_spec__1(v_pre_2666_, v_post_2668_, v___x_2716_, v___y_2669_, v___y_2670_, v___y_2671_, v___y_2672_, v___y_2673_);
}
else
{
lean_dec(v___y_2701_);
lean_dec(v___y_2699_);
return l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit_visitPost___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_Grind_replacePreMatchCond_spec__0_spec__0_spec__1(v_pre_2666_, v_post_2668_, v___y_2694_, v___y_2669_, v___y_2670_, v___y_2671_, v___y_2672_, v___y_2673_);
}
}
}
}
else
{
lean_dec(v___y_2699_);
lean_dec_ref_known(v___y_2694_, 3);
lean_dec_ref(v_post_2668_);
lean_dec_ref(v_pre_2666_);
struct lean_results_1 _res = {v___y_2701_, v___y_2702_};
return _res;
}
}
else
{
lean_dec_ref_known(v___y_2694_, 3);
lean_dec_ref(v_post_2668_);
lean_dec_ref(v_pre_2666_);
struct lean_results_1 _res = {v___y_2699_, v___y_2700_};
return _res;
}
}
case 6:
{
lean_object* v_binderName_2721_; lean_object* v_binderType_2722_; lean_object* v_body_2723_; uint8_t v_binderInfo_2724_; lean_object* v___y_2725_; uint8_t v___y_2726_; 
v_binderName_2721_ = lean_ctor_get(v___y_2694_, 0);
v_binderType_2722_ = lean_ctor_get(v___y_2694_, 1);
v_body_2723_ = lean_ctor_get(v___y_2694_, 2);
v_binderInfo_2724_ = lean_ctor_get_uint8(v___y_2694_, sizeof(void*)*3 + 8);
lean_inc_ref(v_binderType_2722_);
lean_inc_ref(v_post_2668_);
lean_inc_ref(v_pre_2666_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_Grind_replacePreMatchCond_spec__0_spec__0(v_pre_2666_, v_post_2668_, v_binderType_2722_, v___y_2669_, v___y_2670_, v___y_2671_, v___y_2672_, v___y_2673_);
v___y_2725_ = _res.v0;
v___y_2726_ = _res.v1;
}
if (v___y_2726_ == 0)
{
lean_object* v___y_2727_; uint8_t v___y_2728_; 
lean_inc_ref(v_body_2723_);
lean_inc_ref(v_post_2668_);
lean_inc_ref(v_pre_2666_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_Grind_replacePreMatchCond_spec__0_spec__0(v_pre_2666_, v_post_2668_, v_body_2723_, v___y_2669_, v___y_2670_, v___y_2671_, v___y_2672_, v___y_2673_);
v___y_2727_ = _res.v0;
v___y_2728_ = _res.v1;
}
if (v___y_2728_ == 0)
{
size_t v___x_2729_; size_t v___x_2730_; uint8_t v___x_2731_; 
v___x_2729_ = lean_ptr_addr(v_binderType_2722_);
v___x_2730_ = lean_ptr_addr(v___y_2725_);
v___x_2731_ = lean_usize_dec_eq(v___x_2729_, v___x_2730_);
if (v___x_2731_ == 0)
{
lean_object* v___x_2732_; 
lean_inc(v_binderName_2721_);
lean_dec_ref_known(v___y_2694_, 3);
v___x_2732_ = l_Lean_Expr_lam___override(v_binderName_2721_, v___y_2725_, v___y_2727_, v_binderInfo_2724_);
return l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit_visitPost___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_Grind_replacePreMatchCond_spec__0_spec__0_spec__1(v_pre_2666_, v_post_2668_, v___x_2732_, v___y_2669_, v___y_2670_, v___y_2671_, v___y_2672_, v___y_2673_);
}
else
{
size_t v___x_2735_; size_t v___x_2736_; uint8_t v___x_2737_; 
v___x_2735_ = lean_ptr_addr(v_body_2723_);
v___x_2736_ = lean_ptr_addr(v___y_2727_);
v___x_2737_ = lean_usize_dec_eq(v___x_2735_, v___x_2736_);
if (v___x_2737_ == 0)
{
lean_object* v___x_2738_; 
lean_inc(v_binderName_2721_);
lean_dec_ref_known(v___y_2694_, 3);
v___x_2738_ = l_Lean_Expr_lam___override(v_binderName_2721_, v___y_2725_, v___y_2727_, v_binderInfo_2724_);
return l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit_visitPost___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_Grind_replacePreMatchCond_spec__0_spec__0_spec__1(v_pre_2666_, v_post_2668_, v___x_2738_, v___y_2669_, v___y_2670_, v___y_2671_, v___y_2672_, v___y_2673_);
}
else
{
uint8_t v___x_2741_; 
v___x_2741_ = l_Lean_instBEqBinderInfo_beq(v_binderInfo_2724_, v_binderInfo_2724_);
if (v___x_2741_ == 0)
{
lean_object* v___x_2742_; 
lean_inc(v_binderName_2721_);
lean_dec_ref_known(v___y_2694_, 3);
v___x_2742_ = l_Lean_Expr_lam___override(v_binderName_2721_, v___y_2725_, v___y_2727_, v_binderInfo_2724_);
return l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit_visitPost___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_Grind_replacePreMatchCond_spec__0_spec__0_spec__1(v_pre_2666_, v_post_2668_, v___x_2742_, v___y_2669_, v___y_2670_, v___y_2671_, v___y_2672_, v___y_2673_);
}
else
{
lean_dec(v___y_2727_);
lean_dec(v___y_2725_);
return l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit_visitPost___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_Grind_replacePreMatchCond_spec__0_spec__0_spec__1(v_pre_2666_, v_post_2668_, v___y_2694_, v___y_2669_, v___y_2670_, v___y_2671_, v___y_2672_, v___y_2673_);
}
}
}
}
else
{
lean_dec(v___y_2725_);
lean_dec_ref_known(v___y_2694_, 3);
lean_dec_ref(v_post_2668_);
lean_dec_ref(v_pre_2666_);
struct lean_results_1 _res = {v___y_2727_, v___y_2728_};
return _res;
}
}
else
{
lean_dec_ref_known(v___y_2694_, 3);
lean_dec_ref(v_post_2668_);
lean_dec_ref(v_pre_2666_);
struct lean_results_1 _res = {v___y_2725_, v___y_2726_};
return _res;
}
}
case 8:
{
lean_object* v_declName_2747_; lean_object* v_type_2748_; lean_object* v_value_2749_; lean_object* v_body_2750_; uint8_t v_nondep_2751_; lean_object* v___y_2752_; uint8_t v___y_2753_; 
v_declName_2747_ = lean_ctor_get(v___y_2694_, 0);
v_type_2748_ = lean_ctor_get(v___y_2694_, 1);
v_value_2749_ = lean_ctor_get(v___y_2694_, 2);
v_body_2750_ = lean_ctor_get(v___y_2694_, 3);
v_nondep_2751_ = lean_ctor_get_uint8(v___y_2694_, sizeof(void*)*4 + 8);
lean_inc_ref(v_type_2748_);
lean_inc_ref(v_post_2668_);
lean_inc_ref(v_pre_2666_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_Grind_replacePreMatchCond_spec__0_spec__0(v_pre_2666_, v_post_2668_, v_type_2748_, v___y_2669_, v___y_2670_, v___y_2671_, v___y_2672_, v___y_2673_);
v___y_2752_ = _res.v0;
v___y_2753_ = _res.v1;
}
if (v___y_2753_ == 0)
{
lean_object* v___y_2754_; uint8_t v___y_2755_; 
lean_inc_ref(v_value_2749_);
lean_inc_ref(v_post_2668_);
lean_inc_ref(v_pre_2666_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_Grind_replacePreMatchCond_spec__0_spec__0(v_pre_2666_, v_post_2668_, v_value_2749_, v___y_2669_, v___y_2670_, v___y_2671_, v___y_2672_, v___y_2673_);
v___y_2754_ = _res.v0;
v___y_2755_ = _res.v1;
}
if (v___y_2755_ == 0)
{
lean_object* v___y_2756_; uint8_t v___y_2757_; 
lean_inc_ref(v_body_2750_);
lean_inc_ref(v_post_2668_);
lean_inc_ref(v_pre_2666_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_Grind_replacePreMatchCond_spec__0_spec__0(v_pre_2666_, v_post_2668_, v_body_2750_, v___y_2669_, v___y_2670_, v___y_2671_, v___y_2672_, v___y_2673_);
v___y_2756_ = _res.v0;
v___y_2757_ = _res.v1;
}
if (v___y_2757_ == 0)
{
size_t v___x_2758_; size_t v___x_2759_; uint8_t v___x_2760_; 
v___x_2758_ = lean_ptr_addr(v_type_2748_);
v___x_2759_ = lean_ptr_addr(v___y_2752_);
v___x_2760_ = lean_usize_dec_eq(v___x_2758_, v___x_2759_);
if (v___x_2760_ == 0)
{
lean_object* v___x_2761_; 
lean_inc(v_declName_2747_);
lean_dec_ref_known(v___y_2694_, 4);
v___x_2761_ = l_Lean_Expr_letE___override(v_declName_2747_, v___y_2752_, v___y_2754_, v___y_2756_, v_nondep_2751_);
return l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit_visitPost___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_Grind_replacePreMatchCond_spec__0_spec__0_spec__1(v_pre_2666_, v_post_2668_, v___x_2761_, v___y_2669_, v___y_2670_, v___y_2671_, v___y_2672_, v___y_2673_);
}
else
{
size_t v___x_2764_; size_t v___x_2765_; uint8_t v___x_2766_; 
v___x_2764_ = lean_ptr_addr(v_value_2749_);
v___x_2765_ = lean_ptr_addr(v___y_2754_);
v___x_2766_ = lean_usize_dec_eq(v___x_2764_, v___x_2765_);
if (v___x_2766_ == 0)
{
lean_object* v___x_2767_; 
lean_inc(v_declName_2747_);
lean_dec_ref_known(v___y_2694_, 4);
v___x_2767_ = l_Lean_Expr_letE___override(v_declName_2747_, v___y_2752_, v___y_2754_, v___y_2756_, v_nondep_2751_);
return l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit_visitPost___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_Grind_replacePreMatchCond_spec__0_spec__0_spec__1(v_pre_2666_, v_post_2668_, v___x_2767_, v___y_2669_, v___y_2670_, v___y_2671_, v___y_2672_, v___y_2673_);
}
else
{
size_t v___x_2770_; size_t v___x_2771_; uint8_t v___x_2772_; 
v___x_2770_ = lean_ptr_addr(v_body_2750_);
v___x_2771_ = lean_ptr_addr(v___y_2756_);
v___x_2772_ = lean_usize_dec_eq(v___x_2770_, v___x_2771_);
if (v___x_2772_ == 0)
{
lean_object* v___x_2773_; 
lean_inc(v_declName_2747_);
lean_dec_ref_known(v___y_2694_, 4);
v___x_2773_ = l_Lean_Expr_letE___override(v_declName_2747_, v___y_2752_, v___y_2754_, v___y_2756_, v_nondep_2751_);
return l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit_visitPost___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_Grind_replacePreMatchCond_spec__0_spec__0_spec__1(v_pre_2666_, v_post_2668_, v___x_2773_, v___y_2669_, v___y_2670_, v___y_2671_, v___y_2672_, v___y_2673_);
}
else
{
lean_dec(v___y_2756_);
lean_dec(v___y_2754_);
lean_dec(v___y_2752_);
return l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit_visitPost___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_Grind_replacePreMatchCond_spec__0_spec__0_spec__1(v_pre_2666_, v_post_2668_, v___y_2694_, v___y_2669_, v___y_2670_, v___y_2671_, v___y_2672_, v___y_2673_);
}
}
}
}
else
{
lean_dec(v___y_2754_);
lean_dec(v___y_2752_);
lean_dec_ref_known(v___y_2694_, 4);
lean_dec_ref(v_post_2668_);
lean_dec_ref(v_pre_2666_);
struct lean_results_1 _res = {v___y_2756_, v___y_2757_};
return _res;
}
}
else
{
lean_dec(v___y_2752_);
lean_dec_ref_known(v___y_2694_, 4);
lean_dec_ref(v_post_2668_);
lean_dec_ref(v_pre_2666_);
struct lean_results_1 _res = {v___y_2754_, v___y_2755_};
return _res;
}
}
else
{
lean_dec_ref_known(v___y_2694_, 4);
lean_dec_ref(v_post_2668_);
lean_dec_ref(v_pre_2666_);
struct lean_results_1 _res = {v___y_2752_, v___y_2753_};
return _res;
}
}
case 5:
{
lean_object* v___x_2778_; uint8_t v___x_2779_; 
v___x_2778_ = l_Lean_Expr_getAppFn(v___y_2694_);
v___x_2779_ = l_Lean_Expr_isApp(v___y_2694_);
if (v___x_2779_ == 0)
{
lean_object* v___x_2780_; 
v___x_2780_ = ((lean_object*)(l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_Grind_eraseIrrelevantMData_spec__0_spec__0___lam__1___closed__0));
v___y_2680_ = v___y_2694_;
v_f_2681_ = v___x_2778_;
v_args_2682_ = v___x_2780_;
goto v___jp_2679_;
}
else
{
lean_object* v___x_2781_; lean_object* v___x_2782_; 
v___x_2781_ = l_Lean_Expr_getAppNumArgs(v___y_2694_);
v___x_2782_ = l___private_Lean_Expr_0__Lean_Expr_getAppArgsAux(v___x_2781_, v___y_2694_);
lean_dec(v___x_2781_);
v___y_2680_ = v___y_2694_;
v_f_2681_ = v___x_2778_;
v_args_2682_ = v___x_2782_;
goto v___jp_2679_;
}
}
case 10:
{
lean_object* v_data_2783_; lean_object* v_expr_2784_; lean_object* v___y_2785_; uint8_t v___y_2786_; 
v_data_2783_ = lean_ctor_get(v___y_2694_, 0);
v_expr_2784_ = lean_ctor_get(v___y_2694_, 1);
lean_inc_ref(v_expr_2784_);
lean_inc_ref(v_post_2668_);
lean_inc_ref(v_pre_2666_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_Grind_replacePreMatchCond_spec__0_spec__0(v_pre_2666_, v_post_2668_, v_expr_2784_, v___y_2669_, v___y_2670_, v___y_2671_, v___y_2672_, v___y_2673_);
v___y_2785_ = _res.v0;
v___y_2786_ = _res.v1;
}
if (v___y_2786_ == 0)
{
size_t v___x_2787_; size_t v___x_2788_; uint8_t v___x_2789_; 
v___x_2787_ = lean_ptr_addr(v_expr_2784_);
v___x_2788_ = lean_ptr_addr(v___y_2785_);
v___x_2789_ = lean_usize_dec_eq(v___x_2787_, v___x_2788_);
if (v___x_2789_ == 0)
{
lean_object* v___x_2790_; 
lean_inc(v_data_2783_);
lean_dec_ref_known(v___y_2694_, 2);
v___x_2790_ = l_Lean_Expr_mdata___override(v_data_2783_, v___y_2785_);
return l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit_visitPost___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_Grind_replacePreMatchCond_spec__0_spec__0_spec__1(v_pre_2666_, v_post_2668_, v___x_2790_, v___y_2669_, v___y_2670_, v___y_2671_, v___y_2672_, v___y_2673_);
}
else
{
lean_dec(v___y_2785_);
return l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit_visitPost___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_Grind_replacePreMatchCond_spec__0_spec__0_spec__1(v_pre_2666_, v_post_2668_, v___y_2694_, v___y_2669_, v___y_2670_, v___y_2671_, v___y_2672_, v___y_2673_);
}
}
else
{
lean_dec_ref_known(v___y_2694_, 2);
lean_dec_ref(v_post_2668_);
lean_dec_ref(v_pre_2666_);
struct lean_results_1 _res = {v___y_2785_, v___y_2786_};
return _res;
}
}
case 11:
{
lean_object* v_typeName_2795_; lean_object* v_idx_2796_; lean_object* v_struct_2797_; lean_object* v___y_2798_; uint8_t v___y_2799_; 
v_typeName_2795_ = lean_ctor_get(v___y_2694_, 0);
v_idx_2796_ = lean_ctor_get(v___y_2694_, 1);
v_struct_2797_ = lean_ctor_get(v___y_2694_, 2);
lean_inc_ref(v_struct_2797_);
lean_inc_ref(v_post_2668_);
lean_inc_ref(v_pre_2666_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_Grind_replacePreMatchCond_spec__0_spec__0(v_pre_2666_, v_post_2668_, v_struct_2797_, v___y_2669_, v___y_2670_, v___y_2671_, v___y_2672_, v___y_2673_);
v___y_2798_ = _res.v0;
v___y_2799_ = _res.v1;
}
if (v___y_2799_ == 0)
{
size_t v___x_2800_; size_t v___x_2801_; uint8_t v___x_2802_; 
v___x_2800_ = lean_ptr_addr(v_struct_2797_);
v___x_2801_ = lean_ptr_addr(v___y_2798_);
v___x_2802_ = lean_usize_dec_eq(v___x_2800_, v___x_2801_);
if (v___x_2802_ == 0)
{
lean_object* v___x_2803_; 
lean_inc(v_idx_2796_);
lean_inc(v_typeName_2795_);
lean_dec_ref_known(v___y_2694_, 3);
v___x_2803_ = l_Lean_Expr_proj___override(v_typeName_2795_, v_idx_2796_, v___y_2798_);
return l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit_visitPost___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_Grind_replacePreMatchCond_spec__0_spec__0_spec__1(v_pre_2666_, v_post_2668_, v___x_2803_, v___y_2669_, v___y_2670_, v___y_2671_, v___y_2672_, v___y_2673_);
}
else
{
lean_dec(v___y_2798_);
return l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit_visitPost___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_Grind_replacePreMatchCond_spec__0_spec__0_spec__1(v_pre_2666_, v_post_2668_, v___y_2694_, v___y_2669_, v___y_2670_, v___y_2671_, v___y_2672_, v___y_2673_);
}
}
else
{
lean_dec_ref_known(v___y_2694_, 3);
lean_dec_ref(v_post_2668_);
lean_dec_ref(v_pre_2666_);
struct lean_results_1 _res = {v___y_2798_, v___y_2799_};
return _res;
}
}
default: 
{
return l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit_visitPost___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_Grind_replacePreMatchCond_spec__0_spec__0_spec__1(v_pre_2666_, v_post_2668_, v___y_2694_, v___y_2669_, v___y_2670_, v___y_2671_, v___y_2672_, v___y_2673_);
}
}
}
}
else
{
lean_object* v_a_2819_; uint8_t v_tag_2820_; 
lean_dec_ref(v_post_2668_);
lean_dec_ref(v_e_2667_);
lean_dec_ref(v_pre_2666_);
v_a_2819_ = lean_ctor_get(v___x_2677_, 0);
lean_inc(v_a_2819_);
lean_dec_ref_known(v___x_2677_, 1);
v_tag_2820_ = 1;
struct lean_results_1 _res = {v_a_2819_, v_tag_2820_};
return _res;
}
}
else
{
uint8_t v_tag_2821_; 
lean_dec_ref(v_post_2668_);
lean_dec_ref(v_e_2667_);
lean_dec_ref(v_pre_2666_);
v_tag_2821_ = 1;
struct lean_results_1 _res = {v___y_2675_, v_tag_2821_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_Grind_replacePreMatchCond_spec__0_spec__0___lam__1___boxed(lean_object* v___x_2822_, lean_object* v_pre_2823_, lean_object* v_e_2824_, lean_object* v_post_2825_, lean_object* v___y_2826_, lean_object* v___y_2827_, lean_object* v___y_2828_, lean_object* v___y_2829_, lean_object* v___y_2830_, lean_object* v___y_2831_){
_start:
{
lean_object* v_res_2832_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_Grind_replacePreMatchCond_spec__0_spec__0___lam__1(v___x_2822_, v_pre_2823_, v_e_2824_, v_post_2825_, v___y_2826_, v___y_2827_, v___y_2828_, v___y_2829_, v___y_2830_);
v_res_2832_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2832_, 0, _res.v0);
}
lean_dec(v___y_2830_);
lean_dec_ref(v___y_2829_);
lean_dec(v___y_2828_);
lean_dec_ref(v___y_2827_);
lean_dec(v___y_2826_);
return v_res_2832_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_Grind_replacePreMatchCond_spec__0_spec__0(lean_object* v_pre_2833_, lean_object* v_post_2834_, lean_object* v_e_2835_, lean_object* v_a_2836_, lean_object* v___y_2837_, lean_object* v___y_2838_, lean_object* v___y_2839_, lean_object* v___y_2840_){
_start:
{
lean_object* v___x_2842_; lean_object* v___y_2843_; uint8_t v___y_2844_; 
lean_inc(v_a_2836_);
v___x_2842_ = lean_alloc_closure((void*)(l_ST_Prim_Ref_get___boxed), 4, 3);
lean_closure_set(v___x_2842_, 0, lean_box(0));
lean_closure_set(v___x_2842_, 1, lean_box(0));
lean_closure_set(v___x_2842_, 2, v_a_2836_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_Grind_replacePreMatchCond_spec__0_spec__0___lam__0(lean_box(0), v___x_2842_, v___y_2837_, v___y_2838_, v___y_2839_, v___y_2840_);
v___y_2843_ = _res.v0;
v___y_2844_ = _res.v1;
}
if (v___y_2844_ == 0)
{
lean_object* v___x_2845_; 
v___x_2845_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_Grind_eraseIrrelevantMData_spec__0_spec__0_spec__1___redArg(v___y_2843_, v_e_2835_);
lean_dec(v___y_2843_);
if (!lean_is_scalar(v___x_2845_))
{
lean_object* v_val_2855_; uint8_t v_tag_2856_; 
lean_dec_ref(v_e_2835_);
lean_dec_ref(v_post_2834_);
lean_dec_ref(v_pre_2833_);
v_val_2855_ = lean_ctor_get(v___x_2845_, 0);
lean_inc(v_val_2855_);
lean_dec_ref_known(v___x_2845_, 1);
v_tag_2856_ = 0;
struct lean_results_1 _res = {v_val_2855_, v_tag_2856_};
return _res;
}
else
{
lean_object* v___x_2846_; lean_object* v___f_2847_; lean_object* v___y_2848_; uint8_t v___y_2849_; 
v___x_2846_ = ((lean_object*)(l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_Grind_eraseIrrelevantMData_spec__0_spec__0___closed__0));
lean_inc_ref(v_e_2835_);
v___f_2847_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_Grind_replacePreMatchCond_spec__0_spec__0___lam__1___boxed), 10, 4);
lean_closure_set(v___f_2847_, 0, v___x_2846_);
lean_closure_set(v___f_2847_, 1, v_pre_2833_);
lean_closure_set(v___f_2847_, 2, v_e_2835_);
lean_closure_set(v___f_2847_, 3, v_post_2834_);
{
struct lean_results_1 _res = l_Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_Grind_replacePreMatchCond_spec__0_spec__0_spec__3___redArg(v___f_2847_, v_a_2836_, v___y_2837_, v___y_2838_, v___y_2839_, v___y_2840_);
v___y_2848_ = _res.v0;
v___y_2849_ = _res.v1;
}
if (v___y_2849_ == 0)
{
lean_object* v___f_2850_; lean_object* v___y_2851_; uint8_t v___y_2852_; 
lean_inc(v___y_2848_);
lean_inc(v_a_2836_);
v___f_2850_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_Grind_eraseIrrelevantMData_spec__0_spec__0___lam__2___boxed), 4, 3);
lean_closure_set(v___f_2850_, 0, v_a_2836_);
lean_closure_set(v___f_2850_, 1, v_e_2835_);
lean_closure_set(v___f_2850_, 2, v___y_2848_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_Grind_replacePreMatchCond_spec__0_spec__0___lam__0(lean_box(0), v___f_2850_, v___y_2837_, v___y_2838_, v___y_2839_, v___y_2840_);
v___y_2851_ = _res.v0;
v___y_2852_ = _res.v1;
}
if (v___y_2852_ == 0)
{
uint8_t v_tag_2853_; 
lean_dec(v___y_2851_);
v_tag_2853_ = 0;
struct lean_results_1 _res = {v___y_2848_, v_tag_2853_};
return _res;
}
else
{
uint8_t v_tag_2854_; 
lean_dec(v___y_2848_);
v_tag_2854_ = 1;
struct lean_results_1 _res = {v___y_2851_, v_tag_2854_};
return _res;
}
}
else
{
lean_dec_ref(v_e_2835_);
struct lean_results_1 _res = {v___y_2848_, v___y_2849_};
return _res;
}
}
}
else
{
uint8_t v_tag_2857_; 
lean_dec_ref(v_e_2835_);
lean_dec_ref(v_post_2834_);
lean_dec_ref(v_pre_2833_);
v_tag_2857_ = 1;
struct lean_results_1 _res = {v___y_2843_, v_tag_2857_};
return _res;
}
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit_visitPost___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_Grind_replacePreMatchCond_spec__0_spec__0_spec__1(lean_object* v_pre_2858_, lean_object* v_post_2859_, lean_object* v_e_2860_, lean_object* v_a_2861_, lean_object* v___y_2862_, lean_object* v___y_2863_, lean_object* v___y_2864_, lean_object* v___y_2865_){
_start:
{
lean_object* v___x_2867_; 
lean_inc_ref(v_post_2859_);
lean_inc(v___y_2865_);
lean_inc_ref(v___y_2864_);
lean_inc(v___y_2863_);
lean_inc_ref(v___y_2862_);
lean_inc_ref(v_e_2860_);
v___x_2867_ = lean_apply_6(v_post_2859_, v_e_2860_, v___y_2862_, v___y_2863_, v___y_2864_, v___y_2865_, lean_box(0));
if (lean_ptr_tag(v___x_2867_) == 0)
{
lean_object* v_a_2868_; 
v_a_2868_ = lean_ctor_get(v___x_2867_, 0);
lean_inc(v_a_2868_);
lean_dec_ref_known(v___x_2867_, 1);
switch(lean_obj_tag(v_a_2868_))
{
case 0:
{
lean_object* v_e_2869_; uint8_t v_tag_2870_; 
lean_dec_ref(v_e_2860_);
lean_dec_ref(v_post_2859_);
lean_dec_ref(v_pre_2858_);
v_e_2869_ = lean_ctor_get(v_a_2868_, 0);
lean_inc_ref(v_e_2869_);
lean_dec_ref_known(v_a_2868_, 1);
v_tag_2870_ = 0;
struct lean_results_1 _res = {v_e_2869_, v_tag_2870_};
return _res;
}
case 1:
{
lean_object* v_e_2871_; 
lean_dec_ref(v_e_2860_);
v_e_2871_ = lean_ctor_get(v_a_2868_, 0);
lean_inc_ref(v_e_2871_);
lean_dec_ref_known(v_a_2868_, 1);
return l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_Grind_replacePreMatchCond_spec__0_spec__0(v_pre_2858_, v_post_2859_, v_e_2871_, v_a_2861_, v___y_2862_, v___y_2863_, v___y_2864_, v___y_2865_);
}
case 2:
{
lean_object* v_e_x3f_2874_; 
lean_dec_ref(v_post_2859_);
lean_dec_ref(v_pre_2858_);
v_e_x3f_2874_ = lean_ctor_get(v_a_2868_, 0);
lean_inc(v_e_x3f_2874_);
lean_dec_ref_known(v_a_2868_, 1);
if (!lean_is_scalar(v_e_x3f_2874_))
{
lean_object* v_val_2876_; uint8_t v_tag_2877_; 
lean_dec_ref(v_e_2860_);
v_val_2876_ = lean_ctor_get(v_e_x3f_2874_, 0);
lean_inc(v_val_2876_);
lean_dec_ref_known(v_e_x3f_2874_, 1);
v_tag_2877_ = 0;
struct lean_results_1 _res = {v_val_2876_, v_tag_2877_};
return _res;
}
else
{
uint8_t v_tag_2875_; 
v_tag_2875_ = 0;
struct lean_results_1 _res = {v_e_2860_, v_tag_2875_};
return _res;
}
}
default: LEAN_UNREACHABLE();
}
}
else
{
lean_object* v_a_2878_; uint8_t v_tag_2879_; 
lean_dec_ref(v_e_2860_);
lean_dec_ref(v_post_2859_);
lean_dec_ref(v_pre_2858_);
v_a_2878_ = lean_ctor_get(v___x_2867_, 0);
lean_inc(v_a_2878_);
lean_dec_ref_known(v___x_2867_, 1);
v_tag_2879_ = 1;
struct lean_results_1 _res = {v_a_2878_, v_tag_2879_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit_visitPost___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_Grind_replacePreMatchCond_spec__0_spec__0_spec__1___boxed(lean_object* v_pre_2880_, lean_object* v_post_2881_, lean_object* v_e_2882_, lean_object* v_a_2883_, lean_object* v___y_2884_, lean_object* v___y_2885_, lean_object* v___y_2886_, lean_object* v___y_2887_, lean_object* v___y_2888_){
_start:
{
lean_object* v_res_2889_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit_visitPost___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_Grind_replacePreMatchCond_spec__0_spec__0_spec__1(v_pre_2880_, v_post_2881_, v_e_2882_, v_a_2883_, v___y_2884_, v___y_2885_, v___y_2886_, v___y_2887_);
v_res_2889_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2889_, 0, _res.v0);
}
lean_dec(v___y_2887_);
lean_dec_ref(v___y_2886_);
lean_dec(v___y_2885_);
lean_dec_ref(v___y_2884_);
lean_dec(v_a_2883_);
return v_res_2889_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_Grind_replacePreMatchCond_spec__0_spec__0_spec__2___boxed(lean_object* v_pre_2890_, lean_object* v_post_2891_, lean_object* v_sz_2892_, lean_object* v_i_2893_, lean_object* v_bs_2894_, lean_object* v___y_2895_, lean_object* v___y_2896_, lean_object* v___y_2897_, lean_object* v___y_2898_, lean_object* v___y_2899_, lean_object* v___y_2900_){
_start:
{
size_t v_sz_boxed_2901_; size_t v_i_boxed_2902_; lean_object* v_res_2903_; 
v_sz_boxed_2901_ = lean_unbox_usize(v_sz_2892_);
lean_dec(v_sz_2892_);
v_i_boxed_2902_ = lean_unbox_usize(v_i_2893_);
lean_dec(v_i_2893_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_Grind_replacePreMatchCond_spec__0_spec__0_spec__2(v_pre_2890_, v_post_2891_, v_sz_boxed_2901_, v_i_boxed_2902_, v_bs_2894_, v___y_2895_, v___y_2896_, v___y_2897_, v___y_2898_, v___y_2899_);
v_res_2903_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2903_, 0, _res.v0);
}
lean_dec(v___y_2899_);
lean_dec_ref(v___y_2898_);
lean_dec(v___y_2897_);
lean_dec_ref(v___y_2896_);
lean_dec(v___y_2895_);
return v_res_2903_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_Grind_replacePreMatchCond_spec__0_spec__0___boxed(lean_object* v_pre_2904_, lean_object* v_post_2905_, lean_object* v_e_2906_, lean_object* v_a_2907_, lean_object* v___y_2908_, lean_object* v___y_2909_, lean_object* v___y_2910_, lean_object* v___y_2911_, lean_object* v___y_2912_){
_start:
{
lean_object* v_res_2913_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_Grind_replacePreMatchCond_spec__0_spec__0(v_pre_2904_, v_post_2905_, v_e_2906_, v_a_2907_, v___y_2908_, v___y_2909_, v___y_2910_, v___y_2911_);
v_res_2913_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2913_, 0, _res.v0);
}
lean_dec(v___y_2911_);
lean_dec_ref(v___y_2910_);
lean_dec(v___y_2909_);
lean_dec_ref(v___y_2908_);
lean_dec(v_a_2907_);
return v_res_2913_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Core_transform___at___00Lean_Meta_Grind_replacePreMatchCond_spec__0(lean_object* v_input_2914_, lean_object* v_pre_2915_, lean_object* v_post_2916_, lean_object* v___y_2917_, lean_object* v___y_2918_, lean_object* v___y_2919_, lean_object* v___y_2920_){
_start:
{
lean_object* v___x_2922_; lean_object* v___y_2923_; uint8_t v___y_2924_; lean_object* v___y_2925_; uint8_t v___y_2926_; 
v___x_2922_ = lean_obj_once(&l_Lean_Core_transform___at___00Lean_Meta_Grind_eraseIrrelevantMData_spec__0___closed__2, &l_Lean_Core_transform___at___00Lean_Meta_Grind_eraseIrrelevantMData_spec__0___closed__2_once, _init_l_Lean_Core_transform___at___00Lean_Meta_Grind_eraseIrrelevantMData_spec__0___closed__2);
{
struct lean_results_1 _res = l_Lean_Core_transform___at___00Lean_Meta_Grind_replacePreMatchCond_spec__0___lam__0(lean_box(0), v___x_2922_, v___y_2917_, v___y_2918_, v___y_2919_, v___y_2920_);
v___y_2923_ = _res.v0;
v___y_2924_ = _res.v1;
}
{
struct lean_results_1 _res = l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_Grind_replacePreMatchCond_spec__0_spec__0(v_pre_2915_, v_post_2916_, v_input_2914_, v___y_2923_, v___y_2917_, v___y_2918_, v___y_2919_, v___y_2920_);
v___y_2925_ = _res.v0;
v___y_2926_ = _res.v1;
}
if (v___y_2926_ == 0)
{
lean_object* v___x_2927_; lean_object* v___y_2928_; uint8_t v___y_2929_; uint8_t v_tag_2930_; 
v___x_2927_ = lean_alloc_closure((void*)(l_ST_Prim_Ref_get___boxed), 4, 3);
lean_closure_set(v___x_2927_, 0, lean_box(0));
lean_closure_set(v___x_2927_, 1, lean_box(0));
lean_closure_set(v___x_2927_, 2, v___y_2923_);
{
struct lean_results_1 _res = l_Lean_Core_transform___at___00Lean_Meta_Grind_replacePreMatchCond_spec__0___lam__0(lean_box(0), v___x_2927_, v___y_2917_, v___y_2918_, v___y_2919_, v___y_2920_);
v___y_2928_ = _res.v0;
v___y_2929_ = _res.v1;
}
lean_dec(v___y_2928_);
v_tag_2930_ = 0;
struct lean_results_1 _res = {v___y_2925_, v_tag_2930_};
return _res;
}
else
{
lean_dec(v___y_2923_);
struct lean_results_1 _res = {v___y_2925_, v___y_2926_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Core_transform___at___00Lean_Meta_Grind_replacePreMatchCond_spec__0___boxed(lean_object* v_input_2931_, lean_object* v_pre_2932_, lean_object* v_post_2933_, lean_object* v___y_2934_, lean_object* v___y_2935_, lean_object* v___y_2936_, lean_object* v___y_2937_, lean_object* v___y_2938_){
_start:
{
lean_object* v_res_2939_; 
{
struct lean_results_1 _res = l_Lean_Core_transform___at___00Lean_Meta_Grind_replacePreMatchCond_spec__0(v_input_2931_, v_pre_2932_, v_post_2933_, v___y_2934_, v___y_2935_, v___y_2936_, v___y_2937_);
v_res_2939_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2939_, 0, _res.v0);
}
lean_dec(v___y_2937_);
lean_dec_ref(v___y_2936_);
lean_dec(v___y_2935_);
lean_dec_ref(v___y_2934_);
return v_res_2939_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_replacePreMatchCond(lean_object* v_e_2943_, lean_object* v_a_2944_, lean_object* v_a_2945_, lean_object* v_a_2946_, lean_object* v_a_2947_){
_start:
{
lean_object* v___x_2949_; lean_object* v___x_2950_; 
v___x_2949_ = ((lean_object*)(l_Lean_Meta_Grind_replacePreMatchCond___closed__0));
v___x_2950_ = lean_find_expr(v___x_2949_, v_e_2943_);
if (!lean_is_scalar(v___x_2950_))
{
lean_object* v___x_2955_; uint8_t v_isShared_2956_; uint8_t v_isSharedCheck_2975_; 
v_isSharedCheck_2975_ = !lean_is_exclusive(v___x_2950_);
if (v_isSharedCheck_2975_ == 0)
{
lean_object* v_unused_2976_; 
v_unused_2976_ = lean_ctor_get(v___x_2950_, 0);
lean_dec(v_unused_2976_);
v___x_2955_ = v___x_2950_;
v_isShared_2956_ = v_isSharedCheck_2975_;
goto v_resetjp_2954_;
}
else
{
lean_dec(v___x_2950_);
v___x_2955_ = lean_box(0);
v_isShared_2956_ = v_isSharedCheck_2975_;
goto v_resetjp_2954_;
}
v_resetjp_2954_:
{
lean_object* v_pre_2957_; lean_object* v___f_2958_; uint8_t v___x_2959_; lean_object* v___y_2960_; uint8_t v___y_2961_; 
v_pre_2957_ = ((lean_object*)(l_Lean_Meta_Grind_replacePreMatchCond___closed__1));
v___f_2958_ = ((lean_object*)(l_Lean_Meta_Grind_replacePreMatchCond___closed__2));
v___x_2959_ = 1;
lean_inc_ref(v_e_2943_);
{
struct lean_results_1 _res = l_Lean_Core_transform___at___00Lean_Meta_Grind_replacePreMatchCond_spec__0(v_e_2943_, v_pre_2957_, v___f_2958_, v_a_2944_, v_a_2945_, v_a_2946_, v_a_2947_);
v___y_2960_ = _res.v0;
v___y_2961_ = _res.v1;
}
if (v___y_2961_ == 0)
{
lean_object* v___y_2962_; uint8_t v___y_2963_; 
lean_inc(v___y_2960_);
{
struct lean_results_1 _res = l_Lean_Meta_mkEqRefl(v___y_2960_, v_a_2944_, v_a_2945_, v_a_2946_, v_a_2947_);
v___y_2962_ = _res.v0;
v___y_2963_ = _res.v1;
}
if (v___y_2963_ == 0)
{
lean_object* v___y_2964_; uint8_t v___y_2965_; 
lean_inc(v___y_2960_);
{
struct lean_results_1 _res = l_Lean_Meta_mkEq(v_e_2943_, v___y_2960_, v_a_2944_, v_a_2945_, v_a_2946_, v_a_2947_);
v___y_2964_ = _res.v0;
v___y_2965_ = _res.v1;
}
if (v___y_2965_ == 0)
{
lean_object* v___x_2966_; lean_object* v___x_2968_; 
v___x_2966_ = l_Lean_Meta_mkExpectedPropHint(v___y_2962_, v___y_2964_);
if (v_isShared_2956_ == 0)
{
lean_ctor_set(v___x_2955_, 0, v___x_2966_);
v___x_2968_ = v___x_2955_;
goto v_reusejp_2967_;
}
else
{
lean_object* v_reuseFailAlloc_2971_; 
v_reuseFailAlloc_2971_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2971_, 0, v___x_2966_);
v___x_2968_ = v_reuseFailAlloc_2971_;
goto v_reusejp_2967_;
}
v_reusejp_2967_:
{
lean_object* v___x_2969_; uint8_t v_tag_2970_; 
v___x_2969_ = lean_alloc_ctor(0, 2, 1);
lean_ctor_set(v___x_2969_, 0, v___y_2960_);
lean_ctor_set(v___x_2969_, 1, v___x_2968_);
lean_ctor_set_uint8(v___x_2969_, sizeof(void*)*2, v___x_2959_);
v_tag_2970_ = 0;
struct lean_results_1 _res = {v___x_2969_, v_tag_2970_};
return _res;
}
}
else
{
uint8_t v_tag_2972_; 
lean_dec(v___y_2962_);
lean_dec(v___y_2960_);
lean_del_object(v___x_2955_);
v_tag_2972_ = 1;
struct lean_results_1 _res = {v___y_2964_, v_tag_2972_};
return _res;
}
}
else
{
uint8_t v_tag_2973_; 
lean_dec(v___y_2960_);
lean_del_object(v___x_2955_);
lean_dec_ref(v_e_2943_);
v_tag_2973_ = 1;
struct lean_results_1 _res = {v___y_2962_, v_tag_2973_};
return _res;
}
}
else
{
uint8_t v_tag_2974_; 
lean_del_object(v___x_2955_);
lean_dec_ref(v_e_2943_);
v_tag_2974_ = 1;
struct lean_results_1 _res = {v___y_2960_, v_tag_2974_};
return _res;
}
}
}
else
{
uint8_t v___x_2951_; lean_object* v___x_2952_; uint8_t v_tag_2953_; 
v___x_2951_ = 1;
v___x_2952_ = lean_alloc_ctor(0, 2, 1);
lean_ctor_set(v___x_2952_, 0, v_e_2943_);
lean_ctor_set(v___x_2952_, 1, v___x_2950_);
lean_ctor_set_uint8(v___x_2952_, sizeof(void*)*2, v___x_2951_);
v_tag_2953_ = 0;
struct lean_results_1 _res = {v___x_2952_, v_tag_2953_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_replacePreMatchCond___boxed(lean_object* v_e_2977_, lean_object* v_a_2978_, lean_object* v_a_2979_, lean_object* v_a_2980_, lean_object* v_a_2981_, lean_object* v_a_2982_){
_start:
{
lean_object* v_res_2983_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_replacePreMatchCond(v_e_2977_, v_a_2978_, v_a_2979_, v_a_2980_, v_a_2981_);
v_res_2983_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2983_, 0, _res.v0);
}
lean_dec(v_a_2981_);
lean_dec_ref(v_a_2980_);
lean_dec(v_a_2979_);
lean_dec_ref(v_a_2978_);
return v_res_2983_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_Grind_replacePreMatchCond_spec__0_spec__0_spec__3(lean_object* v_00_u03b1_2984_, lean_object* v_x_2985_, lean_object* v___y_2986_, lean_object* v___y_2987_, lean_object* v___y_2988_, lean_object* v___y_2989_, lean_object* v___y_2990_){
_start:
{
return l_Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_Grind_replacePreMatchCond_spec__0_spec__0_spec__3___redArg(v_x_2985_, v___y_2986_, v___y_2987_, v___y_2988_, v___y_2989_, v___y_2990_);
}
}
LEAN_EXPORT lean_object* l_Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_Grind_replacePreMatchCond_spec__0_spec__0_spec__3___boxed(lean_object* v_00_u03b1_2994_, lean_object* v_x_2995_, lean_object* v___y_2996_, lean_object* v___y_2997_, lean_object* v___y_2998_, lean_object* v___y_2999_, lean_object* v___y_3000_, lean_object* v___y_3001_){
_start:
{
lean_object* v_res_3002_; 
{
struct lean_results_1 _res = l_Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_Grind_replacePreMatchCond_spec__0_spec__0_spec__3(v_00_u03b1_2994_, v_x_2995_, v___y_2996_, v___y_2997_, v___y_2998_, v___y_2999_, v___y_3000_);
v_res_3002_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3002_, 0, _res.v0);
}
lean_dec(v___y_3000_);
lean_dec_ref(v___y_2999_);
lean_dec(v___y_2998_);
lean_dec_ref(v___y_2997_);
lean_dec(v___y_2996_);
return v_res_3002_;
}
}
LEAN_EXPORT uint8_t l_Lean_Meta_Grind_isIte(lean_object* v_e_3006_){
_start:
{
lean_object* v___x_3007_; uint8_t v___x_3008_; 
v___x_3007_ = ((lean_object*)(l_Lean_Meta_Grind_isIte___closed__1));
v___x_3008_ = l_Lean_Expr_isAppOf(v_e_3006_, v___x_3007_);
if (v___x_3008_ == 0)
{
return v___x_3008_;
}
else
{
lean_object* v___x_3009_; lean_object* v___x_3010_; uint8_t v___x_3011_; 
v___x_3009_ = lean_unsigned_to_nat(5u);
v___x_3010_ = l_Lean_Expr_getAppNumArgs(v_e_3006_);
v___x_3011_ = lean_nat_dec_le(v___x_3009_, v___x_3010_);
lean_dec(v___x_3010_);
return v___x_3011_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_isIte___boxed(lean_object* v_e_3012_){
_start:
{
uint8_t v_res_3013_; lean_object* v_r_3014_; 
v_res_3013_ = l_Lean_Meta_Grind_isIte(v_e_3012_);
lean_dec_ref(v_e_3012_);
v_r_3014_ = lean_box(v_res_3013_);
return v_r_3014_;
}
}
LEAN_EXPORT uint8_t l_Lean_Meta_Grind_isDIte(lean_object* v_e_3018_){
_start:
{
lean_object* v___x_3019_; uint8_t v___x_3020_; 
v___x_3019_ = ((lean_object*)(l_Lean_Meta_Grind_isDIte___closed__1));
v___x_3020_ = l_Lean_Expr_isAppOf(v_e_3018_, v___x_3019_);
if (v___x_3020_ == 0)
{
return v___x_3020_;
}
else
{
lean_object* v___x_3021_; lean_object* v___x_3022_; uint8_t v___x_3023_; 
v___x_3021_ = lean_unsigned_to_nat(5u);
v___x_3022_ = l_Lean_Expr_getAppNumArgs(v_e_3018_);
v___x_3023_ = lean_nat_dec_le(v___x_3021_, v___x_3022_);
lean_dec(v___x_3022_);
return v___x_3023_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_isDIte___boxed(lean_object* v_e_3024_){
_start:
{
uint8_t v_res_3025_; lean_object* v_r_3026_; 
v_res_3025_ = l_Lean_Meta_Grind_isDIte(v_e_3024_);
lean_dec_ref(v_e_3024_);
v_r_3026_ = lean_box(v_res_3025_);
return v_r_3026_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_getBinOp(lean_object* v_e_3027_){
_start:
{
uint8_t v___x_3028_; 
v___x_3028_ = l_Lean_Expr_isApp(v_e_3027_);
if (v___x_3028_ == 0)
{
lean_object* v___x_3029_; 
v___x_3029_ = lean_box(0);
return v___x_3029_;
}
else
{
lean_object* v_f_3030_; uint8_t v___x_3031_; 
v_f_3030_ = l_Lean_Expr_appFn_x21(v_e_3027_);
v___x_3031_ = l_Lean_Expr_isApp(v_f_3030_);
if (v___x_3031_ == 0)
{
lean_object* v___x_3032_; 
lean_dec_ref(v_f_3030_);
v___x_3032_ = lean_box(0);
return v___x_3032_;
}
else
{
lean_object* v___x_3033_; lean_object* v___x_3034_; 
v___x_3033_ = l_Lean_Expr_appFn_x21(v_f_3030_);
lean_dec_ref(v_f_3030_);
v___x_3034_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3034_, 0, v___x_3033_);
return v___x_3034_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_getBinOp___boxed(lean_object* v_e_3035_){
_start:
{
lean_object* v_res_3036_; 
v_res_3036_ = l_Lean_Meta_Grind_getBinOp(v_e_3035_);
lean_dec_ref(v_e_3035_);
return v_res_3036_;
}
}
lean_object* runtime_initialize_Lean_Meta_Tactic_Simp_Simproc(uint8_t builtin);
lean_object* runtime_initialize_Init_Simproc(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_Tactic_Clear(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_Sym_Util(uint8_t builtin);
lean_object* runtime_initialize_Init_Grind_Config(uint8_t builtin);
lean_object* runtime_initialize_Init_Grind_Util(uint8_t builtin);
lean_object* runtime_initialize_Lean_Structure(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lean_Meta_Tactic_Grind_Util(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Lean_Meta_Tactic_Simp_Simproc(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Simproc(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Tactic_Clear(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Sym_Util(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Grind_Config(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Grind_Util(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Structure(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Meta_Tactic_Grind_Util_0____regBuiltin_Lean_Meta_Grind_reducePreMatchCond_declare__53_00___x40_Lean_Meta_Tactic_Grind_Util_2249970803____hygCtx___hyg_11____boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lean_Meta_Tactic_Grind_Util(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Lean_Meta_Tactic_Simp_Simproc(uint8_t builtin);
lean_object* initialize_Init_Simproc(uint8_t builtin);
lean_object* initialize_Lean_Meta_Tactic_Clear(uint8_t builtin);
lean_object* initialize_Lean_Meta_Sym_Util(uint8_t builtin);
lean_object* initialize_Init_Grind_Config(uint8_t builtin);
lean_object* initialize_Init_Grind_Util(uint8_t builtin);
lean_object* initialize_Lean_Structure(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lean_Meta_Tactic_Grind_Util(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Lean_Meta_Tactic_Simp_Simproc(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Simproc(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_Tactic_Clear(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_Sym_Util(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Grind_Config(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Grind_Util(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Structure(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Tactic_Grind_Util(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lean_Meta_Tactic_Grind_Util(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lean_Meta_Tactic_Grind_Util(builtin);
}
#ifdef __cplusplus
}
#endif
