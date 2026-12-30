// Lean compiler output
// Module: Lean.Meta.Tactic.Subst
// Imports: public import Lean.Meta.AppBuilder public import Lean.Meta.MatchUtil public import Lean.Meta.Tactic.Assert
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
size_t lean_array_size(lean_object*);
uint8_t lean_usize_dec_lt(size_t, size_t);
lean_object* lean_array_uget_borrowed(lean_object*, size_t);
size_t lean_usize_add(size_t, size_t);
lean_object* lean_array_uget(lean_object*, size_t);
lean_object* l_Lean_LocalDecl_fvarId(lean_object*);
struct lean_results_1 {
lean_object* v0;
uint8_t v1;
};
struct lean_results_1 l_Lean_FVarId_getType___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_matchEq_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_matchHEq_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_LocalDecl_isImplementationDetail(lean_object*);
lean_object* l_Lean_LocalDecl_type(lean_object*);
uint8_t l_Lean_Expr_hasMVar(lean_object*);
lean_object* lean_st_ref_get(lean_object*);
lean_object* l_Lean_instantiateExprMVars___at___00Lean_instantiateMVarsCore_spec__0(lean_object*, lean_object*);
lean_object* lean_st_ref_take(lean_object*);
lean_object* lean_st_ref_put(lean_object*, lean_object*);
uint8_t l_Lean_Expr_isFVar(lean_object*);
lean_object* l_Lean_Expr_fvarId_x21(lean_object*);
uint8_t l_Lean_instBEqFVarId_beq(lean_object*, lean_object*);
lean_object* lean_mk_array(lean_object*, lean_object*);
uint8_t l_Lean_Expr_hasFVar(lean_object*);
lean_object* l___private_Lean_MetavarContext_0__Lean_DependsOn_dep_visit(lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_MVarId_clear(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_MVarId_getTag(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr1(lean_object*);
struct lean_results_1 l_Lean_MVarId_checkNotAssigned(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_FVarId_getDecl___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_stringToMessageData(lean_object*);
lean_object* l_Lean_indentExpr(lean_object*);
struct lean_results_1 l_Lean_Meta_throwTacticEx___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_FVarSubst_insert(lean_object*, lean_object*, lean_object*);
lean_object* lean_array_get_size(lean_object*);
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
lean_object* lean_nat_sub(lean_object*, lean_object*);
lean_object* lean_nat_add(lean_object*, lean_object*);
lean_object* lean_array_get_borrowed(lean_object*, lean_object*, lean_object*);
lean_object* lean_array_fget_borrowed(lean_object*, lean_object*);
lean_object* l_Lean_mkFVar(lean_object*);
struct lean_results_1 l_Lean_Meta_introNCore(lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Name_append(lean_object*, lean_object*);
uint8_t l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(lean_object*, lean_object*, lean_object*);
lean_object* l_Nat_reprFast(lean_object*);
lean_object* l_Lean_Environment_setRecordingDeps(lean_object*, uint8_t);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
lean_object* l_Lean_PersistentArray_push___redArg(lean_object*, lean_object*);
uint64_t l_Lean_instHashableMVarId_hash(lean_object*);
size_t lean_uint64_to_usize(uint64_t);
size_t lean_usize_land(size_t, size_t);
lean_object* lean_usize_to_nat(size_t);
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
lean_object* lean_ensure_exclusive_array(lean_object*);
lean_object* lean_array_fset_exclusive_no_dec(lean_object*, lean_object*, lean_object*);
lean_object* lean_array_fset(lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_instBEqMVarId_beq(lean_object*, lean_object*);
lean_object* l_Lean_PersistentHashMap_mkCollisionNode___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
size_t lean_usize_shift_right(size_t, size_t);
lean_object* lean_array_push(lean_object*, lean_object*);
uint8_t lean_usize_dec_le(size_t, size_t);
lean_object* l_Lean_PersistentHashMap_getCollisionNodeSize___redArg(lean_object*);
lean_object* l_Lean_PersistentHashMap_mkEmptyEntries___redArg();
size_t lean_usize_sub(size_t, size_t);
size_t lean_usize_mul(size_t, size_t);
lean_object* l_Lean_Expr_mvarId_x21(lean_object*);
struct lean_results_1 l_Lean_Meta_mkFreshExprSyntheticOpaqueMVar(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_mkEqNDRec(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_mkEqRec(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_mkEqSymm(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_MVarId_getDecl(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Expr_replaceFVar(lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_mkLambdaFVars(lean_object*, lean_object*, uint8_t, uint8_t, uint8_t, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_mkEqRefl(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_mkEq(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalDeclImp(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_mkPanicMessageWithDecl(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_instInhabitedMetaM___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_panic_fn_borrowed(lean_object*, lean_object*);
struct lean_results_1 l___private_Lean_Meta_Basic_0__Lean_Meta_withMVarContextImp(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_array_get(lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_MVarId_getType(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_array_uset(lean_object*, size_t, lean_object*);
lean_object* lean_array_to_list(lean_object*);
lean_object* l_List_reverse___redArg(lean_object*);
lean_object* l_Lean_MessageData_ofName(lean_object*);
lean_object* l_Lean_MessageData_ofList(lean_object*);
struct lean_results_1 l_Lean_MVarId_revert(lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_MessageData_ofExpr(lean_object*);
lean_object* l_Lean_Name_mkStr3(lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_LocalDecl_isLet(lean_object*, uint8_t);
lean_object* lean_whnf(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_Expr_isAppOfArity(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Expr_appFn_x21(lean_object*);
lean_object* l_Lean_Expr_appArg_x21(lean_object*);
struct lean_results_1 l_Lean_Meta_isExprDefEq(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_mkEqOfHEq(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_LocalDecl_userName(lean_object*);
struct lean_results_1 l_Lean_MVarId_assert(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_intro1Core(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_MVarId_tryClear(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t lean_expr_eqv(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_saveState___redArg(lean_object*, lean_object*);
uint8_t l_Lean_Exception_isInterrupt(lean_object*);
uint8_t l_Lean_Exception_isRuntime(lean_object*);
struct lean_results_1 l_Lean_Meta_SavedState_restore___redArg(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Name_str___override(lean_object*, lean_object*);
lean_object* l_Lean_Name_num___override(lean_object*, lean_object*);
struct lean_results_1 l_Lean_registerTraceClass(lean_object*, uint8_t, lean_object*);
struct lean_results_1 l_Lean_MVarId_getType_x27(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_Expr_hasLooseBVars(lean_object*);
lean_object* l_Lean_Expr_beta(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_getLevel(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_mkConst(lean_object*, lean_object*);
lean_object* l_Lean_mkApp4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
extern lean_object* l_Lean_Meta_FVarSubst_empty;
struct lean_results_1 l_Lean_Meta_instantiateMVarsIfMVarApp___redArg(lean_object*, lean_object*);
lean_object* l_Lean_Expr_cleanupAnnotations(lean_object*);
uint8_t l_Lean_Expr_isApp(lean_object*);
lean_object* l_Lean_Expr_appFnCleanup___redArg(lean_object*);
uint8_t l_Lean_Expr_isConstOf(lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr2(lean_object*, lean_object*);
lean_object* l_Lean_Exception_toMessageData(lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_instantiateMVars___at___00Lean_Meta_substCore_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00Lean_Meta_substCore_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_instantiateMVars___at___00Lean_Meta_substCore_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00Lean_Meta_substCore_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_exprDependsOn___at___00Lean_Meta_substCore_spec__3___redArg___lam__0(lean_object*);
LEAN_EXPORT lean_object* l_Lean_exprDependsOn___at___00Lean_Meta_substCore_spec__3___redArg___lam__0___boxed(lean_object*);
LEAN_EXPORT uint8_t l_Lean_exprDependsOn___at___00Lean_Meta_substCore_spec__3___redArg___lam__1(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_exprDependsOn___at___00Lean_Meta_substCore_spec__3___redArg___lam__1___boxed(lean_object*, lean_object*);
static const lean_closure_object l_Lean_exprDependsOn___at___00Lean_Meta_substCore_spec__3___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_exprDependsOn___at___00Lean_Meta_substCore_spec__3___redArg___lam__0___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_exprDependsOn___at___00Lean_Meta_substCore_spec__3___redArg___closed__0 = (const lean_object*)&l_Lean_exprDependsOn___at___00Lean_Meta_substCore_spec__3___redArg___closed__0_value;
static lean_once_cell_t l_Lean_exprDependsOn___at___00Lean_Meta_substCore_spec__3___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_exprDependsOn___at___00Lean_Meta_substCore_spec__3___redArg___closed__1;
static lean_once_cell_t l_Lean_exprDependsOn___at___00Lean_Meta_substCore_spec__3___redArg___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_exprDependsOn___at___00Lean_Meta_substCore_spec__3___redArg___closed__2;
LEAN_EXPORT struct lean_results_1 l_Lean_exprDependsOn___at___00Lean_Meta_substCore_spec__3___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_exprDependsOn___at___00Lean_Meta_substCore_spec__3___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_exprDependsOn___at___00Lean_Meta_substCore_spec__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_exprDependsOn___at___00Lean_Meta_substCore_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_panic___at___00Lean_Meta_substCore_spec__6___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Meta_instInhabitedMetaM___redArg___lam__0___boxed, .m_arity = 5, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_panic___at___00Lean_Meta_substCore_spec__6___closed__0 = (const lean_object*)&l_panic___at___00Lean_Meta_substCore_spec__6___closed__0_value;
LEAN_EXPORT struct lean_results_1 l_panic___at___00Lean_Meta_substCore_spec__6(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_panic___at___00Lean_Meta_substCore_spec__6___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_withContext___at___00Lean_Meta_substCore_spec__7___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00Lean_Meta_substCore_spec__7___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_withContext___at___00Lean_Meta_substCore_spec__7(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00Lean_Meta_substCore_spec__7___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_substCore___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_substCore___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_substCore_spec__4_spec__5_spec__8_spec__13_spec__14___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_substCore_spec__4_spec__5_spec__8_spec__13___redArg(lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_substCore_spec__4_spec__5_spec__8___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_substCore_spec__4_spec__5_spec__8___redArg___closed__0;
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_substCore_spec__4_spec__5_spec__8___redArg(lean_object*, size_t, size_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_substCore_spec__4_spec__5_spec__8_spec__14___redArg(size_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_substCore_spec__4_spec__5_spec__8_spec__14___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_substCore_spec__4_spec__5_spec__8___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_substCore_spec__4_spec__5___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_assign___at___00Lean_Meta_substCore_spec__4___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_assign___at___00Lean_Meta_substCore_spec__4___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Nat_Control_0__Nat_foldM_loop___at___00Lean_Meta_substCore_spec__1___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Nat_Control_0__Nat_foldM_loop___at___00Lean_Meta_substCore_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00Lean_Meta_substCore_spec__5_spec__7___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00Lean_Meta_substCore_spec__5_spec__7___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00Lean_Meta_substCore_spec__5_spec__7___redArg(lean_object*, uint8_t, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00Lean_Meta_substCore_spec__5_spec__7___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDeclD___at___00Lean_Meta_substCore_spec__5___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDeclD___at___00Lean_Meta_substCore_spec__5___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_addMessageContextFull___at___00Lean_addTrace___at___00Lean_Meta_substCore_spec__2_spec__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_addTrace___at___00Lean_Meta_substCore_spec__2_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_addTrace___at___00Lean_Meta_substCore_spec__2___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 1, .m_capacity = 1, .m_length = 0, .m_data = ""};
static const lean_object* l_Lean_addTrace___at___00Lean_Meta_substCore_spec__2___closed__0 = (const lean_object*)&l_Lean_addTrace___at___00Lean_Meta_substCore_spec__2___closed__0_value;
static const lean_array_object l_Lean_addTrace___at___00Lean_Meta_substCore_spec__2___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_addTrace___at___00Lean_Meta_substCore_spec__2___closed__1 = (const lean_object*)&l_Lean_addTrace___at___00Lean_Meta_substCore_spec__2___closed__1_value;
LEAN_EXPORT struct lean_results_1 l_Lean_addTrace___at___00Lean_Meta_substCore_spec__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00Lean_Meta_substCore_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Meta_substCore___lam__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "trace"};
static const lean_object* l_Lean_Meta_substCore___lam__1___closed__0 = (const lean_object*)&l_Lean_Meta_substCore___lam__1___closed__0_value;
static const lean_ctor_object l_Lean_Meta_substCore___lam__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_substCore___lam__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(212, 145, 141, 177, 67, 149, 127, 197)}};
static const lean_object* l_Lean_Meta_substCore___lam__1___closed__1 = (const lean_object*)&l_Lean_Meta_substCore___lam__1___closed__1_value;
static const lean_string_object l_Lean_Meta_substCore___lam__1___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 18, .m_capacity = 18, .m_length = 17, .m_data = "after intro rest "};
static const lean_object* l_Lean_Meta_substCore___lam__1___closed__2 = (const lean_object*)&l_Lean_Meta_substCore___lam__1___closed__2_value;
static lean_once_cell_t l_Lean_Meta_substCore___lam__1___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_substCore___lam__1___closed__3;
static const lean_string_object l_Lean_Meta_substCore___lam__1___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = " "};
static const lean_object* l_Lean_Meta_substCore___lam__1___closed__4 = (const lean_object*)&l_Lean_Meta_substCore___lam__1___closed__4_value;
static lean_once_cell_t l_Lean_Meta_substCore___lam__1___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_substCore___lam__1___closed__5;
static const lean_string_object l_Lean_Meta_substCore___lam__1___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "_h"};
static const lean_object* l_Lean_Meta_substCore___lam__1___closed__6 = (const lean_object*)&l_Lean_Meta_substCore___lam__1___closed__6_value;
static const lean_ctor_object l_Lean_Meta_substCore___lam__1___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_substCore___lam__1___closed__6_value),LEAN_SCALAR_PTR_LITERAL(32, 79, 207, 54, 208, 114, 216, 130)}};
static const lean_object* l_Lean_Meta_substCore___lam__1___closed__7 = (const lean_object*)&l_Lean_Meta_substCore___lam__1___closed__7_value;
static const lean_string_object l_Lean_Meta_substCore___lam__1___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 23, .m_capacity = 23, .m_length = 22, .m_data = "Lean.Meta.Tactic.Subst"};
static const lean_object* l_Lean_Meta_substCore___lam__1___closed__8 = (const lean_object*)&l_Lean_Meta_substCore___lam__1___closed__8_value;
static const lean_string_object l_Lean_Meta_substCore___lam__1___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 20, .m_capacity = 20, .m_length = 19, .m_data = "Lean.Meta.substCore"};
static const lean_object* l_Lean_Meta_substCore___lam__1___closed__9 = (const lean_object*)&l_Lean_Meta_substCore___lam__1___closed__9_value;
static const lean_string_object l_Lean_Meta_substCore___lam__1___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 34, .m_capacity = 34, .m_length = 33, .m_data = "unreachable code has been reached"};
static const lean_object* l_Lean_Meta_substCore___lam__1___closed__10 = (const lean_object*)&l_Lean_Meta_substCore___lam__1___closed__10_value;
static lean_once_cell_t l_Lean_Meta_substCore___lam__1___closed__11_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_substCore___lam__1___closed__11;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_substCore___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_substCore___lam__1___boxed(lean_object**);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_substCore___lam__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_substCore___lam__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00Lean_Meta_substCore_spec__9(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_substCore_spec__8(size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_substCore_spec__8___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Meta_substCore___lam__3___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "subst"};
static const lean_object* l_Lean_Meta_substCore___lam__3___closed__0 = (const lean_object*)&l_Lean_Meta_substCore___lam__3___closed__0_value;
static const lean_ctor_object l_Lean_Meta_substCore___lam__3___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_substCore___lam__3___closed__0_value),LEAN_SCALAR_PTR_LITERAL(217, 29, 29, 32, 53, 17, 69, 167)}};
static const lean_object* l_Lean_Meta_substCore___lam__3___closed__1 = (const lean_object*)&l_Lean_Meta_substCore___lam__3___closed__1_value;
static const lean_string_object l_Lean_Meta_substCore___lam__3___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 47, .m_capacity = 47, .m_length = 46, .m_data = "invalid equality proof, it is not of the form "};
static const lean_object* l_Lean_Meta_substCore___lam__3___closed__2 = (const lean_object*)&l_Lean_Meta_substCore___lam__3___closed__2_value;
static lean_once_cell_t l_Lean_Meta_substCore___lam__3___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_substCore___lam__3___closed__3;
static const lean_string_object l_Lean_Meta_substCore___lam__3___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 45, .m_capacity = 45, .m_length = 44, .m_data = "\nafter WHNF, variable expected, but obtained"};
static const lean_object* l_Lean_Meta_substCore___lam__3___closed__4 = (const lean_object*)&l_Lean_Meta_substCore___lam__3___closed__4_value;
static lean_once_cell_t l_Lean_Meta_substCore___lam__3___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_substCore___lam__3___closed__5;
static const lean_string_object l_Lean_Meta_substCore___lam__3___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 35, .m_capacity = 35, .m_length = 34, .m_data = "argument must be an equality proof"};
static const lean_object* l_Lean_Meta_substCore___lam__3___closed__6 = (const lean_object*)&l_Lean_Meta_substCore___lam__3___closed__6_value;
static const lean_ctor_object l_Lean_Meta_substCore___lam__3___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_Meta_substCore___lam__3___closed__6_value)}};
static const lean_object* l_Lean_Meta_substCore___lam__3___closed__7 = (const lean_object*)&l_Lean_Meta_substCore___lam__3___closed__7_value;
static const lean_ctor_object l_Lean_Meta_substCore___lam__3___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)&l_Lean_Meta_substCore___lam__3___closed__7_value)}};
static const lean_object* l_Lean_Meta_substCore___lam__3___closed__8 = (const lean_object*)&l_Lean_Meta_substCore___lam__3___closed__8_value;
static const lean_ctor_object l_Lean_Meta_substCore___lam__3___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_substCore___lam__3___closed__8_value)}};
static const lean_object* l_Lean_Meta_substCore___lam__3___closed__9 = (const lean_object*)&l_Lean_Meta_substCore___lam__3___closed__9_value;
static const lean_string_object l_Lean_Meta_substCore___lam__3___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 20, .m_capacity = 20, .m_length = 19, .m_data = "reverted variables "};
static const lean_object* l_Lean_Meta_substCore___lam__3___closed__10 = (const lean_object*)&l_Lean_Meta_substCore___lam__3___closed__10_value;
static lean_once_cell_t l_Lean_Meta_substCore___lam__3___closed__11_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_substCore___lam__3___closed__11;
static const lean_string_object l_Lean_Meta_substCore___lam__3___closed__12_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 13, .m_data = "after intro2 "};
static const lean_object* l_Lean_Meta_substCore___lam__3___closed__12 = (const lean_object*)&l_Lean_Meta_substCore___lam__3___closed__12_value;
static lean_once_cell_t l_Lean_Meta_substCore___lam__3___closed__13_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_substCore___lam__3___closed__13;
static const lean_string_object l_Lean_Meta_substCore___lam__3___closed__14_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 13, .m_data = "after revert "};
static const lean_object* l_Lean_Meta_substCore___lam__3___closed__14 = (const lean_object*)&l_Lean_Meta_substCore___lam__3___closed__14_value;
static lean_once_cell_t l_Lean_Meta_substCore___lam__3___closed__15_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_substCore___lam__3___closed__15;
static const lean_string_object l_Lean_Meta_substCore___lam__3___closed__16_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "'"};
static const lean_object* l_Lean_Meta_substCore___lam__3___closed__16 = (const lean_object*)&l_Lean_Meta_substCore___lam__3___closed__16_value;
static lean_once_cell_t l_Lean_Meta_substCore___lam__3___closed__17_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_substCore___lam__3___closed__17;
static const lean_string_object l_Lean_Meta_substCore___lam__3___closed__18_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "' occurs at"};
static const lean_object* l_Lean_Meta_substCore___lam__3___closed__18 = (const lean_object*)&l_Lean_Meta_substCore___lam__3___closed__18_value;
static lean_once_cell_t l_Lean_Meta_substCore___lam__3___closed__19_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_substCore___lam__3___closed__19;
static const lean_string_object l_Lean_Meta_substCore___lam__3___closed__20_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Meta"};
static const lean_object* l_Lean_Meta_substCore___lam__3___closed__20 = (const lean_object*)&l_Lean_Meta_substCore___lam__3___closed__20_value;
static const lean_string_object l_Lean_Meta_substCore___lam__3___closed__21_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "Tactic"};
static const lean_object* l_Lean_Meta_substCore___lam__3___closed__21 = (const lean_object*)&l_Lean_Meta_substCore___lam__3___closed__21_value;
static const lean_ctor_object l_Lean_Meta_substCore___lam__3___closed__22_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_substCore___lam__3___closed__20_value),LEAN_SCALAR_PTR_LITERAL(211, 174, 49, 251, 64, 24, 251, 1)}};
static const lean_ctor_object l_Lean_Meta_substCore___lam__3___closed__22_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_substCore___lam__3___closed__22_value_aux_0),((lean_object*)&l_Lean_Meta_substCore___lam__3___closed__21_value),LEAN_SCALAR_PTR_LITERAL(194, 95, 140, 15, 16, 100, 236, 219)}};
static const lean_ctor_object l_Lean_Meta_substCore___lam__3___closed__22_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_substCore___lam__3___closed__22_value_aux_1),((lean_object*)&l_Lean_Meta_substCore___lam__3___closed__0_value),LEAN_SCALAR_PTR_LITERAL(60, 247, 229, 3, 213, 123, 220, 1)}};
static const lean_object* l_Lean_Meta_substCore___lam__3___closed__22 = (const lean_object*)&l_Lean_Meta_substCore___lam__3___closed__22_value;
static const lean_closure_object l_Lean_Meta_substCore___lam__3___closed__23_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*1, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Meta_substCore___lam__2___boxed, .m_arity = 6, .m_num_fixed = 1, .m_objs = {((lean_object*)&l_Lean_Meta_substCore___lam__3___closed__22_value)} };
static const lean_object* l_Lean_Meta_substCore___lam__3___closed__23 = (const lean_object*)&l_Lean_Meta_substCore___lam__3___closed__23_value;
static const lean_string_object l_Lean_Meta_substCore___lam__3___closed__24_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 13, .m_data = "substituting "};
static const lean_object* l_Lean_Meta_substCore___lam__3___closed__24 = (const lean_object*)&l_Lean_Meta_substCore___lam__3___closed__24_value;
static lean_once_cell_t l_Lean_Meta_substCore___lam__3___closed__25_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_substCore___lam__3___closed__25;
static const lean_string_object l_Lean_Meta_substCore___lam__3___closed__26_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = " (id: "};
static const lean_object* l_Lean_Meta_substCore___lam__3___closed__26 = (const lean_object*)&l_Lean_Meta_substCore___lam__3___closed__26_value;
static lean_once_cell_t l_Lean_Meta_substCore___lam__3___closed__27_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_substCore___lam__3___closed__27;
static const lean_string_object l_Lean_Meta_substCore___lam__3___closed__28_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = ") with "};
static const lean_object* l_Lean_Meta_substCore___lam__3___closed__28 = (const lean_object*)&l_Lean_Meta_substCore___lam__3___closed__28_value;
static lean_once_cell_t l_Lean_Meta_substCore___lam__3___closed__29_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_substCore___lam__3___closed__29;
static const lean_string_object l_Lean_Meta_substCore___lam__3___closed__30_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "(x = t)"};
static const lean_object* l_Lean_Meta_substCore___lam__3___closed__30 = (const lean_object*)&l_Lean_Meta_substCore___lam__3___closed__30_value;
static const lean_string_object l_Lean_Meta_substCore___lam__3___closed__31_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "(t = x)"};
static const lean_object* l_Lean_Meta_substCore___lam__3___closed__31 = (const lean_object*)&l_Lean_Meta_substCore___lam__3___closed__31_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_substCore___lam__3(lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_substCore___lam__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_substCore(lean_object*, lean_object*, uint8_t, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_substCore___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Nat_Control_0__Nat_foldM_loop___at___00Lean_Meta_substCore_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Nat_Control_0__Nat_foldM_loop___at___00Lean_Meta_substCore_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_assign___at___00Lean_Meta_substCore_spec__4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_assign___at___00Lean_Meta_substCore_spec__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00Lean_Meta_substCore_spec__5_spec__7(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00Lean_Meta_substCore_spec__5_spec__7___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDeclD___at___00Lean_Meta_substCore_spec__5(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDeclD___at___00Lean_Meta_substCore_spec__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_substCore_spec__4_spec__5(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_substCore_spec__4_spec__5_spec__8(lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_substCore_spec__4_spec__5_spec__8___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_substCore_spec__4_spec__5_spec__8_spec__13(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_substCore_spec__4_spec__5_spec__8_spec__14(lean_object*, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_substCore_spec__4_spec__5_spec__8_spec__14___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_substCore_spec__4_spec__5_spec__8_spec__13_spec__14(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Meta_heqToEq___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "HEq"};
static const lean_object* l_Lean_Meta_heqToEq___lam__0___closed__0 = (const lean_object*)&l_Lean_Meta_heqToEq___lam__0___closed__0_value;
static const lean_ctor_object l_Lean_Meta_heqToEq___lam__0___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_heqToEq___lam__0___closed__0_value),LEAN_SCALAR_PTR_LITERAL(67, 180, 169, 191, 74, 196, 152, 188)}};
static const lean_object* l_Lean_Meta_heqToEq___lam__0___closed__1 = (const lean_object*)&l_Lean_Meta_heqToEq___lam__0___closed__1_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_heqToEq___lam__0(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_heqToEq___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_heqToEq(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_heqToEq___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_findSomeM_x3f___at___00Lean_LocalContext_findDeclM_x3f___at___00Lean_Meta_substVar_spec__0_spec__0_spec__2_spec__4___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_findSomeM_x3f___at___00Lean_LocalContext_findDeclM_x3f___at___00Lean_Meta_substVar_spec__0_spec__0_spec__2_spec__4___closed__0 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_findSomeM_x3f___at___00Lean_LocalContext_findDeclM_x3f___at___00Lean_Meta_substVar_spec__0_spec__0_spec__2_spec__4___closed__0_value;
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_findSomeM_x3f___at___00Lean_LocalContext_findDeclM_x3f___at___00Lean_Meta_substVar_spec__0_spec__0_spec__2_spec__4(lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_findSomeM_x3f___at___00Lean_LocalContext_findDeclM_x3f___at___00Lean_Meta_substVar_spec__0_spec__0_spec__2_spec__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_findSomeM_x3f___at___00Lean_LocalContext_findDeclM_x3f___at___00Lean_Meta_substVar_spec__0_spec__0_spec__2(lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_findSomeM_x3f___at___00Lean_LocalContext_findDeclM_x3f___at___00Lean_Meta_substVar_spec__0_spec__0_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_PersistentArray_findSomeMAux___at___00Lean_PersistentArray_findSomeM_x3f___at___00Lean_LocalContext_findDeclM_x3f___at___00Lean_Meta_substVar_spec__0_spec__0_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_findSomeMAux___at___00Lean_PersistentArray_findSomeM_x3f___at___00Lean_LocalContext_findDeclM_x3f___at___00Lean_Meta_substVar_spec__0_spec__0_spec__1_spec__2(lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_findSomeMAux___at___00Lean_PersistentArray_findSomeM_x3f___at___00Lean_LocalContext_findDeclM_x3f___at___00Lean_Meta_substVar_spec__0_spec__0_spec__1_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_findSomeMAux___at___00Lean_PersistentArray_findSomeM_x3f___at___00Lean_LocalContext_findDeclM_x3f___at___00Lean_Meta_substVar_spec__0_spec__0_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_PersistentArray_findSomeM_x3f___at___00Lean_LocalContext_findDeclM_x3f___at___00Lean_Meta_substVar_spec__0_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_findSomeM_x3f___at___00Lean_LocalContext_findDeclM_x3f___at___00Lean_Meta_substVar_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_LocalContext_findDeclM_x3f___at___00Lean_Meta_substVar_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_LocalContext_findDeclM_x3f___at___00Lean_Meta_substVar_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Meta_substVar___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 40, .m_capacity = 40, .m_length = 39, .m_data = "did not find equation for eliminating '"};
static const lean_object* l_Lean_Meta_substVar___lam__0___closed__0 = (const lean_object*)&l_Lean_Meta_substVar___lam__0___closed__0_value;
static lean_once_cell_t l_Lean_Meta_substVar___lam__0___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_substVar___lam__0___closed__1;
static const lean_string_object l_Lean_Meta_substVar___lam__0___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "variable '"};
static const lean_object* l_Lean_Meta_substVar___lam__0___closed__2 = (const lean_object*)&l_Lean_Meta_substVar___lam__0___closed__2_value;
static lean_once_cell_t l_Lean_Meta_substVar___lam__0___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_substVar___lam__0___closed__3;
static const lean_string_object l_Lean_Meta_substVar___lam__0___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 23, .m_capacity = 23, .m_length = 22, .m_data = "' is a let-declaration"};
static const lean_object* l_Lean_Meta_substVar___lam__0___closed__4 = (const lean_object*)&l_Lean_Meta_substVar___lam__0___closed__4_value;
static lean_once_cell_t l_Lean_Meta_substVar___lam__0___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_substVar___lam__0___closed__5;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_substVar___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_substVar___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_substVar(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_substVar___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Meta_substEq___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 65, .m_capacity = 65, .m_length = 64, .m_data = "invalid equality proof, it is not of the form (x = t) or (t = x)"};
static const lean_object* l_Lean_Meta_substEq___lam__0___closed__0 = (const lean_object*)&l_Lean_Meta_substEq___lam__0___closed__0_value;
static lean_once_cell_t l_Lean_Meta_substEq___lam__0___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_substEq___lam__0___closed__1;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_substEq___lam__0(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_substEq___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_substEq(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_substEq___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_subst___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_subst___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_subst(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_subst___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_commitIfNoEx___at___00Lean_Meta_introSubstEq_spec__1___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_commitIfNoEx___at___00Lean_Meta_introSubstEq_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_commitIfNoEx___at___00Lean_Meta_introSubstEq_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_commitIfNoEx___at___00Lean_Meta_introSubstEq_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_Meta_introSubstEq_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Meta_introSubstEq_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Meta_introSubstEq___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 18, .m_capacity = 18, .m_length = 17, .m_data = "not an arrow type"};
static const lean_object* l_Lean_Meta_introSubstEq___lam__0___closed__0 = (const lean_object*)&l_Lean_Meta_introSubstEq___lam__0___closed__0_value;
static lean_once_cell_t l_Lean_Meta_introSubstEq___lam__0___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_introSubstEq___lam__0___closed__1;
static const lean_string_object l_Lean_Meta_introSubstEq___lam__0___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "variable "};
static const lean_object* l_Lean_Meta_introSubstEq___lam__0___closed__2 = (const lean_object*)&l_Lean_Meta_introSubstEq___lam__0___closed__2_value;
static lean_once_cell_t l_Lean_Meta_introSubstEq___lam__0___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_introSubstEq___lam__0___closed__3;
static const lean_string_object l_Lean_Meta_introSubstEq___lam__0___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 26, .m_capacity = 26, .m_length = 25, .m_data = " has forward dependencies"};
static const lean_object* l_Lean_Meta_introSubstEq___lam__0___closed__4 = (const lean_object*)&l_Lean_Meta_introSubstEq___lam__0___closed__4_value;
static lean_once_cell_t l_Lean_Meta_introSubstEq___lam__0___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_introSubstEq___lam__0___closed__5;
static const lean_string_object l_Lean_Meta_introSubstEq___lam__0___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 33, .m_capacity = 33, .m_length = 32, .m_data = "equality rhs not a free variable"};
static const lean_object* l_Lean_Meta_introSubstEq___lam__0___closed__6 = (const lean_object*)&l_Lean_Meta_introSubstEq___lam__0___closed__6_value;
static lean_once_cell_t l_Lean_Meta_introSubstEq___lam__0___closed__7_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_introSubstEq___lam__0___closed__7;
static const lean_string_object l_Lean_Meta_introSubstEq___lam__0___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 16, .m_capacity = 16, .m_length = 15, .m_data = "not an equality"};
static const lean_object* l_Lean_Meta_introSubstEq___lam__0___closed__8 = (const lean_object*)&l_Lean_Meta_introSubstEq___lam__0___closed__8_value;
static lean_once_cell_t l_Lean_Meta_introSubstEq___lam__0___closed__9_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_introSubstEq___lam__0___closed__9;
static const lean_string_object l_Lean_Meta_introSubstEq___lam__0___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "Eq"};
static const lean_object* l_Lean_Meta_introSubstEq___lam__0___closed__10 = (const lean_object*)&l_Lean_Meta_introSubstEq___lam__0___closed__10_value;
static const lean_ctor_object l_Lean_Meta_introSubstEq___lam__0___closed__11_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_introSubstEq___lam__0___closed__10_value),LEAN_SCALAR_PTR_LITERAL(143, 37, 101, 248, 9, 246, 191, 223)}};
static const lean_object* l_Lean_Meta_introSubstEq___lam__0___closed__11 = (const lean_object*)&l_Lean_Meta_introSubstEq___lam__0___closed__11_value;
static const lean_string_object l_Lean_Meta_introSubstEq___lam__0___closed__12_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "homo_ndrec"};
static const lean_object* l_Lean_Meta_introSubstEq___lam__0___closed__12 = (const lean_object*)&l_Lean_Meta_introSubstEq___lam__0___closed__12_value;
static const lean_ctor_object l_Lean_Meta_introSubstEq___lam__0___closed__13_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_heqToEq___lam__0___closed__0_value),LEAN_SCALAR_PTR_LITERAL(67, 180, 169, 191, 74, 196, 152, 188)}};
static const lean_ctor_object l_Lean_Meta_introSubstEq___lam__0___closed__13_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_introSubstEq___lam__0___closed__13_value_aux_0),((lean_object*)&l_Lean_Meta_introSubstEq___lam__0___closed__12_value),LEAN_SCALAR_PTR_LITERAL(48, 43, 236, 51, 159, 219, 21, 78)}};
static const lean_object* l_Lean_Meta_introSubstEq___lam__0___closed__13 = (const lean_object*)&l_Lean_Meta_introSubstEq___lam__0___closed__13_value;
static const lean_string_object l_Lean_Meta_introSubstEq___lam__0___closed__14_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 16, .m_capacity = 16, .m_length = 15, .m_data = "homo_ndrec_symm"};
static const lean_object* l_Lean_Meta_introSubstEq___lam__0___closed__14 = (const lean_object*)&l_Lean_Meta_introSubstEq___lam__0___closed__14_value;
static const lean_ctor_object l_Lean_Meta_introSubstEq___lam__0___closed__15_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_heqToEq___lam__0___closed__0_value),LEAN_SCALAR_PTR_LITERAL(67, 180, 169, 191, 74, 196, 152, 188)}};
static const lean_ctor_object l_Lean_Meta_introSubstEq___lam__0___closed__15_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_introSubstEq___lam__0___closed__15_value_aux_0),((lean_object*)&l_Lean_Meta_introSubstEq___lam__0___closed__14_value),LEAN_SCALAR_PTR_LITERAL(50, 157, 119, 52, 76, 119, 237, 183)}};
static const lean_object* l_Lean_Meta_introSubstEq___lam__0___closed__15 = (const lean_object*)&l_Lean_Meta_introSubstEq___lam__0___closed__15_value;
static const lean_string_object l_Lean_Meta_introSubstEq___lam__0___closed__16_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 43, .m_capacity = 43, .m_length = 42, .m_data = "hetereogenenous equality isn't homogeneous"};
static const lean_object* l_Lean_Meta_introSubstEq___lam__0___closed__16 = (const lean_object*)&l_Lean_Meta_introSubstEq___lam__0___closed__16_value;
static lean_once_cell_t l_Lean_Meta_introSubstEq___lam__0___closed__17_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_introSubstEq___lam__0___closed__17;
static const lean_string_object l_Lean_Meta_introSubstEq___lam__0___closed__18_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "ndrec"};
static const lean_object* l_Lean_Meta_introSubstEq___lam__0___closed__18 = (const lean_object*)&l_Lean_Meta_introSubstEq___lam__0___closed__18_value;
static const lean_ctor_object l_Lean_Meta_introSubstEq___lam__0___closed__19_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_introSubstEq___lam__0___closed__10_value),LEAN_SCALAR_PTR_LITERAL(143, 37, 101, 248, 9, 246, 191, 223)}};
static const lean_ctor_object l_Lean_Meta_introSubstEq___lam__0___closed__19_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_introSubstEq___lam__0___closed__19_value_aux_0),((lean_object*)&l_Lean_Meta_introSubstEq___lam__0___closed__18_value),LEAN_SCALAR_PTR_LITERAL(115, 164, 251, 202, 217, 58, 77, 179)}};
static const lean_object* l_Lean_Meta_introSubstEq___lam__0___closed__19 = (const lean_object*)&l_Lean_Meta_introSubstEq___lam__0___closed__19_value;
static const lean_string_object l_Lean_Meta_introSubstEq___lam__0___closed__20_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "ndrec_symm"};
static const lean_object* l_Lean_Meta_introSubstEq___lam__0___closed__20 = (const lean_object*)&l_Lean_Meta_introSubstEq___lam__0___closed__20_value;
static const lean_ctor_object l_Lean_Meta_introSubstEq___lam__0___closed__21_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_introSubstEq___lam__0___closed__10_value),LEAN_SCALAR_PTR_LITERAL(143, 37, 101, 248, 9, 246, 191, 223)}};
static const lean_ctor_object l_Lean_Meta_introSubstEq___lam__0___closed__21_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_introSubstEq___lam__0___closed__21_value_aux_0),((lean_object*)&l_Lean_Meta_introSubstEq___lam__0___closed__20_value),LEAN_SCALAR_PTR_LITERAL(71, 160, 179, 99, 219, 64, 47, 167)}};
static const lean_object* l_Lean_Meta_introSubstEq___lam__0___closed__21 = (const lean_object*)&l_Lean_Meta_introSubstEq___lam__0___closed__21_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_introSubstEq___lam__0(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_introSubstEq___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00Lean_Meta_introSubstEq_spec__2_spec__2_spec__3_spec__4___redArg(lean_object*, lean_object*, uint8_t, size_t);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00Lean_Meta_introSubstEq_spec__2_spec__2_spec__3_spec__4___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00Lean_Meta_introSubstEq_spec__2_spec__2_spec__3___redArg(lean_object*, size_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00Lean_Meta_introSubstEq_spec__2_spec__2_spec__3___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00Lean_Meta_introSubstEq_spec__2_spec__2___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00Lean_Meta_introSubstEq_spec__2_spec__2___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_isAssigned___at___00Lean_Meta_introSubstEq_spec__2___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_isAssigned___at___00Lean_Meta_introSubstEq_spec__2___redArg___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Meta_introSubstEq___lam__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 28, .m_capacity = 28, .m_length = 27, .m_data = "introSubstEq: now assigned\?"};
static const lean_object* l_Lean_Meta_introSubstEq___lam__1___closed__0 = (const lean_object*)&l_Lean_Meta_introSubstEq___lam__1___closed__0_value;
static lean_once_cell_t l_Lean_Meta_introSubstEq___lam__1___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_introSubstEq___lam__1___closed__1;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_introSubstEq___lam__1(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_introSubstEq___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Meta_introSubstEq___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 13, .m_capacity = 13, .m_length = 12, .m_data = "introSubstEq"};
static const lean_object* l_Lean_Meta_introSubstEq___closed__0 = (const lean_object*)&l_Lean_Meta_introSubstEq___closed__0_value;
static const lean_ctor_object l_Lean_Meta_introSubstEq___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_introSubstEq___closed__0_value),LEAN_SCALAR_PTR_LITERAL(184, 191, 181, 66, 111, 91, 242, 60)}};
static const lean_object* l_Lean_Meta_introSubstEq___closed__1 = (const lean_object*)&l_Lean_Meta_introSubstEq___closed__1_value;
static lean_once_cell_t l_Lean_Meta_introSubstEq___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_introSubstEq___closed__2;
static const lean_string_object l_Lean_Meta_introSubstEq___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 36, .m_capacity = 36, .m_length = 35, .m_data = "introSubstEq falling back to intro\n"};
static const lean_object* l_Lean_Meta_introSubstEq___closed__3 = (const lean_object*)&l_Lean_Meta_introSubstEq___closed__3_value;
static lean_once_cell_t l_Lean_Meta_introSubstEq___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_introSubstEq___closed__4;
static const lean_string_object l_Lean_Meta_introSubstEq___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "\n"};
static const lean_object* l_Lean_Meta_introSubstEq___closed__5 = (const lean_object*)&l_Lean_Meta_introSubstEq___closed__5_value;
static lean_once_cell_t l_Lean_Meta_introSubstEq___closed__6_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_introSubstEq___closed__6;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_introSubstEq(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_introSubstEq___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_Meta_introSubstEq_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Meta_introSubstEq_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_isAssigned___at___00Lean_Meta_introSubstEq_spec__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_isAssigned___at___00Lean_Meta_introSubstEq_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00Lean_Meta_introSubstEq_spec__2_spec__2(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00Lean_Meta_introSubstEq_spec__2_spec__2___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00Lean_Meta_introSubstEq_spec__2_spec__2_spec__3(lean_object*, lean_object*, size_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00Lean_Meta_introSubstEq_spec__2_spec__2_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00Lean_Meta_introSubstEq_spec__2_spec__2_spec__3_spec__4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, size_t);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00Lean_Meta_introSubstEq_spec__2_spec__2_spec__3_spec__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_observing_x3f___at___00Lean_Meta_substVar_x3f_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_observing_x3f___at___00Lean_Meta_substVar_x3f_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_observing_x3f___at___00Lean_Meta_substVar_x3f_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_observing_x3f___at___00Lean_Meta_substVar_x3f_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_substVar_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_substVar_x3f___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_subst_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_subst_x3f___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_substCore_x3f(lean_object*, lean_object*, uint8_t, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_substCore_x3f___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_trySubstVar(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_trySubstVar___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_trySubst(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_trySubst___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_substSomeVar_x3f_spec__0_spec__0_spec__2_spec__3___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_substSomeVar_x3f_spec__0_spec__0_spec__2_spec__3___closed__0 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_substSomeVar_x3f_spec__0_spec__0_spec__2_spec__3___closed__0_value;
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_substSomeVar_x3f_spec__0_spec__0_spec__2_spec__3(lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_substSomeVar_x3f_spec__0_spec__0_spec__2_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_substSomeVar_x3f_spec__0_spec__0_spec__2(lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_substSomeVar_x3f_spec__0_spec__0_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_substSomeVar_x3f_spec__0_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_substSomeVar_x3f_spec__0_spec__0_spec__1(lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_substSomeVar_x3f_spec__0_spec__0_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_substSomeVar_x3f_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_substSomeVar_x3f_spec__0_spec__1_spec__4___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_substSomeVar_x3f_spec__0_spec__1_spec__4___closed__0 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_substSomeVar_x3f_spec__0_spec__1_spec__4___closed__0_value;
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_substSomeVar_x3f_spec__0_spec__1_spec__4(lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_substSomeVar_x3f_spec__0_spec__1_spec__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_substSomeVar_x3f_spec__0_spec__1(lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_substSomeVar_x3f_spec__0_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_PersistentArray_forIn___at___00Lean_Meta_substSomeVar_x3f_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forIn___at___00Lean_Meta_substSomeVar_x3f_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_ctor_object l_Lean_Meta_substSomeVar_x3f___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l_Lean_Meta_substSomeVar_x3f___lam__0___closed__0 = (const lean_object*)&l_Lean_Meta_substSomeVar_x3f___lam__0___closed__0_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_substSomeVar_x3f___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_substSomeVar_x3f___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_substSomeVar_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_substSomeVar_x3f___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_substVars(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_substVars___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Meta_Tactic_Subst_0__Lean_Meta_initFn___closed__0_00___x40_Lean_Meta_Tactic_Subst_1630641459____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "_private"};
static const lean_object* l___private_Lean_Meta_Tactic_Subst_0__Lean_Meta_initFn___closed__0_00___x40_Lean_Meta_Tactic_Subst_1630641459____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Tactic_Subst_0__Lean_Meta_initFn___closed__0_00___x40_Lean_Meta_Tactic_Subst_1630641459____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Subst_0__Lean_Meta_initFn___closed__1_00___x40_Lean_Meta_Tactic_Subst_1630641459____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Subst_0__Lean_Meta_initFn___closed__0_00___x40_Lean_Meta_Tactic_Subst_1630641459____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(103, 214, 75, 80, 34, 198, 193, 153)}};
static const lean_object* l___private_Lean_Meta_Tactic_Subst_0__Lean_Meta_initFn___closed__1_00___x40_Lean_Meta_Tactic_Subst_1630641459____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Tactic_Subst_0__Lean_Meta_initFn___closed__1_00___x40_Lean_Meta_Tactic_Subst_1630641459____hygCtx___hyg_2__value;
static const lean_string_object l___private_Lean_Meta_Tactic_Subst_0__Lean_Meta_initFn___closed__2_00___x40_Lean_Meta_Tactic_Subst_1630641459____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Lean"};
static const lean_object* l___private_Lean_Meta_Tactic_Subst_0__Lean_Meta_initFn___closed__2_00___x40_Lean_Meta_Tactic_Subst_1630641459____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Tactic_Subst_0__Lean_Meta_initFn___closed__2_00___x40_Lean_Meta_Tactic_Subst_1630641459____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Subst_0__Lean_Meta_initFn___closed__3_00___x40_Lean_Meta_Tactic_Subst_1630641459____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Subst_0__Lean_Meta_initFn___closed__1_00___x40_Lean_Meta_Tactic_Subst_1630641459____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Meta_Tactic_Subst_0__Lean_Meta_initFn___closed__2_00___x40_Lean_Meta_Tactic_Subst_1630641459____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(90, 18, 126, 130, 18, 214, 172, 143)}};
static const lean_object* l___private_Lean_Meta_Tactic_Subst_0__Lean_Meta_initFn___closed__3_00___x40_Lean_Meta_Tactic_Subst_1630641459____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Tactic_Subst_0__Lean_Meta_initFn___closed__3_00___x40_Lean_Meta_Tactic_Subst_1630641459____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Subst_0__Lean_Meta_initFn___closed__4_00___x40_Lean_Meta_Tactic_Subst_1630641459____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Subst_0__Lean_Meta_initFn___closed__3_00___x40_Lean_Meta_Tactic_Subst_1630641459____hygCtx___hyg_2__value),((lean_object*)&l_Lean_Meta_substCore___lam__3___closed__20_value),LEAN_SCALAR_PTR_LITERAL(30, 196, 118, 96, 111, 225, 34, 188)}};
static const lean_object* l___private_Lean_Meta_Tactic_Subst_0__Lean_Meta_initFn___closed__4_00___x40_Lean_Meta_Tactic_Subst_1630641459____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Tactic_Subst_0__Lean_Meta_initFn___closed__4_00___x40_Lean_Meta_Tactic_Subst_1630641459____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Subst_0__Lean_Meta_initFn___closed__5_00___x40_Lean_Meta_Tactic_Subst_1630641459____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Subst_0__Lean_Meta_initFn___closed__4_00___x40_Lean_Meta_Tactic_Subst_1630641459____hygCtx___hyg_2__value),((lean_object*)&l_Lean_Meta_substCore___lam__3___closed__21_value),LEAN_SCALAR_PTR_LITERAL(195, 68, 87, 56, 63, 220, 109, 253)}};
static const lean_object* l___private_Lean_Meta_Tactic_Subst_0__Lean_Meta_initFn___closed__5_00___x40_Lean_Meta_Tactic_Subst_1630641459____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Tactic_Subst_0__Lean_Meta_initFn___closed__5_00___x40_Lean_Meta_Tactic_Subst_1630641459____hygCtx___hyg_2__value;
static const lean_string_object l___private_Lean_Meta_Tactic_Subst_0__Lean_Meta_initFn___closed__6_00___x40_Lean_Meta_Tactic_Subst_1630641459____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "Subst"};
static const lean_object* l___private_Lean_Meta_Tactic_Subst_0__Lean_Meta_initFn___closed__6_00___x40_Lean_Meta_Tactic_Subst_1630641459____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Tactic_Subst_0__Lean_Meta_initFn___closed__6_00___x40_Lean_Meta_Tactic_Subst_1630641459____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Subst_0__Lean_Meta_initFn___closed__7_00___x40_Lean_Meta_Tactic_Subst_1630641459____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Subst_0__Lean_Meta_initFn___closed__5_00___x40_Lean_Meta_Tactic_Subst_1630641459____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Meta_Tactic_Subst_0__Lean_Meta_initFn___closed__6_00___x40_Lean_Meta_Tactic_Subst_1630641459____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(99, 155, 87, 188, 107, 213, 207, 175)}};
static const lean_object* l___private_Lean_Meta_Tactic_Subst_0__Lean_Meta_initFn___closed__7_00___x40_Lean_Meta_Tactic_Subst_1630641459____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Tactic_Subst_0__Lean_Meta_initFn___closed__7_00___x40_Lean_Meta_Tactic_Subst_1630641459____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Subst_0__Lean_Meta_initFn___closed__8_00___x40_Lean_Meta_Tactic_Subst_1630641459____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 2}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Subst_0__Lean_Meta_initFn___closed__7_00___x40_Lean_Meta_Tactic_Subst_1630641459____hygCtx___hyg_2__value),((lean_object*)(((size_t)(0) << 1) | 1)),LEAN_SCALAR_PTR_LITERAL(46, 207, 184, 108, 123, 194, 122, 15)}};
static const lean_object* l___private_Lean_Meta_Tactic_Subst_0__Lean_Meta_initFn___closed__8_00___x40_Lean_Meta_Tactic_Subst_1630641459____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Tactic_Subst_0__Lean_Meta_initFn___closed__8_00___x40_Lean_Meta_Tactic_Subst_1630641459____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Subst_0__Lean_Meta_initFn___closed__9_00___x40_Lean_Meta_Tactic_Subst_1630641459____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Subst_0__Lean_Meta_initFn___closed__8_00___x40_Lean_Meta_Tactic_Subst_1630641459____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Meta_Tactic_Subst_0__Lean_Meta_initFn___closed__2_00___x40_Lean_Meta_Tactic_Subst_1630641459____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(87, 208, 80, 10, 197, 128, 95, 79)}};
static const lean_object* l___private_Lean_Meta_Tactic_Subst_0__Lean_Meta_initFn___closed__9_00___x40_Lean_Meta_Tactic_Subst_1630641459____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Tactic_Subst_0__Lean_Meta_initFn___closed__9_00___x40_Lean_Meta_Tactic_Subst_1630641459____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Subst_0__Lean_Meta_initFn___closed__10_00___x40_Lean_Meta_Tactic_Subst_1630641459____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Subst_0__Lean_Meta_initFn___closed__9_00___x40_Lean_Meta_Tactic_Subst_1630641459____hygCtx___hyg_2__value),((lean_object*)&l_Lean_Meta_substCore___lam__3___closed__20_value),LEAN_SCALAR_PTR_LITERAL(7, 62, 56, 132, 111, 90, 85, 225)}};
static const lean_object* l___private_Lean_Meta_Tactic_Subst_0__Lean_Meta_initFn___closed__10_00___x40_Lean_Meta_Tactic_Subst_1630641459____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Tactic_Subst_0__Lean_Meta_initFn___closed__10_00___x40_Lean_Meta_Tactic_Subst_1630641459____hygCtx___hyg_2__value;
static const lean_string_object l___private_Lean_Meta_Tactic_Subst_0__Lean_Meta_initFn___closed__11_00___x40_Lean_Meta_Tactic_Subst_1630641459____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "initFn"};
static const lean_object* l___private_Lean_Meta_Tactic_Subst_0__Lean_Meta_initFn___closed__11_00___x40_Lean_Meta_Tactic_Subst_1630641459____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Tactic_Subst_0__Lean_Meta_initFn___closed__11_00___x40_Lean_Meta_Tactic_Subst_1630641459____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Subst_0__Lean_Meta_initFn___closed__12_00___x40_Lean_Meta_Tactic_Subst_1630641459____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Subst_0__Lean_Meta_initFn___closed__10_00___x40_Lean_Meta_Tactic_Subst_1630641459____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Meta_Tactic_Subst_0__Lean_Meta_initFn___closed__11_00___x40_Lean_Meta_Tactic_Subst_1630641459____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(182, 144, 37, 101, 63, 174, 15, 237)}};
static const lean_object* l___private_Lean_Meta_Tactic_Subst_0__Lean_Meta_initFn___closed__12_00___x40_Lean_Meta_Tactic_Subst_1630641459____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Tactic_Subst_0__Lean_Meta_initFn___closed__12_00___x40_Lean_Meta_Tactic_Subst_1630641459____hygCtx___hyg_2__value;
static const lean_string_object l___private_Lean_Meta_Tactic_Subst_0__Lean_Meta_initFn___closed__13_00___x40_Lean_Meta_Tactic_Subst_1630641459____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "_@"};
static const lean_object* l___private_Lean_Meta_Tactic_Subst_0__Lean_Meta_initFn___closed__13_00___x40_Lean_Meta_Tactic_Subst_1630641459____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Tactic_Subst_0__Lean_Meta_initFn___closed__13_00___x40_Lean_Meta_Tactic_Subst_1630641459____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Subst_0__Lean_Meta_initFn___closed__14_00___x40_Lean_Meta_Tactic_Subst_1630641459____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Subst_0__Lean_Meta_initFn___closed__12_00___x40_Lean_Meta_Tactic_Subst_1630641459____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Meta_Tactic_Subst_0__Lean_Meta_initFn___closed__13_00___x40_Lean_Meta_Tactic_Subst_1630641459____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(135, 83, 107, 230, 66, 113, 62, 91)}};
static const lean_object* l___private_Lean_Meta_Tactic_Subst_0__Lean_Meta_initFn___closed__14_00___x40_Lean_Meta_Tactic_Subst_1630641459____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Tactic_Subst_0__Lean_Meta_initFn___closed__14_00___x40_Lean_Meta_Tactic_Subst_1630641459____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Subst_0__Lean_Meta_initFn___closed__15_00___x40_Lean_Meta_Tactic_Subst_1630641459____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Subst_0__Lean_Meta_initFn___closed__14_00___x40_Lean_Meta_Tactic_Subst_1630641459____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Meta_Tactic_Subst_0__Lean_Meta_initFn___closed__2_00___x40_Lean_Meta_Tactic_Subst_1630641459____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(250, 5, 105, 244, 179, 13, 109, 21)}};
static const lean_object* l___private_Lean_Meta_Tactic_Subst_0__Lean_Meta_initFn___closed__15_00___x40_Lean_Meta_Tactic_Subst_1630641459____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Tactic_Subst_0__Lean_Meta_initFn___closed__15_00___x40_Lean_Meta_Tactic_Subst_1630641459____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Subst_0__Lean_Meta_initFn___closed__16_00___x40_Lean_Meta_Tactic_Subst_1630641459____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Subst_0__Lean_Meta_initFn___closed__15_00___x40_Lean_Meta_Tactic_Subst_1630641459____hygCtx___hyg_2__value),((lean_object*)&l_Lean_Meta_substCore___lam__3___closed__20_value),LEAN_SCALAR_PTR_LITERAL(254, 30, 149, 183, 84, 179, 28, 215)}};
static const lean_object* l___private_Lean_Meta_Tactic_Subst_0__Lean_Meta_initFn___closed__16_00___x40_Lean_Meta_Tactic_Subst_1630641459____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Tactic_Subst_0__Lean_Meta_initFn___closed__16_00___x40_Lean_Meta_Tactic_Subst_1630641459____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Subst_0__Lean_Meta_initFn___closed__17_00___x40_Lean_Meta_Tactic_Subst_1630641459____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Subst_0__Lean_Meta_initFn___closed__16_00___x40_Lean_Meta_Tactic_Subst_1630641459____hygCtx___hyg_2__value),((lean_object*)&l_Lean_Meta_substCore___lam__3___closed__21_value),LEAN_SCALAR_PTR_LITERAL(99, 160, 169, 64, 171, 126, 88, 158)}};
static const lean_object* l___private_Lean_Meta_Tactic_Subst_0__Lean_Meta_initFn___closed__17_00___x40_Lean_Meta_Tactic_Subst_1630641459____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Tactic_Subst_0__Lean_Meta_initFn___closed__17_00___x40_Lean_Meta_Tactic_Subst_1630641459____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Subst_0__Lean_Meta_initFn___closed__18_00___x40_Lean_Meta_Tactic_Subst_1630641459____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Subst_0__Lean_Meta_initFn___closed__17_00___x40_Lean_Meta_Tactic_Subst_1630641459____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Meta_Tactic_Subst_0__Lean_Meta_initFn___closed__6_00___x40_Lean_Meta_Tactic_Subst_1630641459____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(131, 140, 20, 111, 56, 127, 145, 46)}};
static const lean_object* l___private_Lean_Meta_Tactic_Subst_0__Lean_Meta_initFn___closed__18_00___x40_Lean_Meta_Tactic_Subst_1630641459____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Tactic_Subst_0__Lean_Meta_initFn___closed__18_00___x40_Lean_Meta_Tactic_Subst_1630641459____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Subst_0__Lean_Meta_initFn___closed__19_00___x40_Lean_Meta_Tactic_Subst_1630641459____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 2}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Subst_0__Lean_Meta_initFn___closed__18_00___x40_Lean_Meta_Tactic_Subst_1630641459____hygCtx___hyg_2__value),((lean_object*)(((size_t)(1630641459) << 1) | 1)),LEAN_SCALAR_PTR_LITERAL(162, 248, 22, 106, 83, 230, 167, 13)}};
static const lean_object* l___private_Lean_Meta_Tactic_Subst_0__Lean_Meta_initFn___closed__19_00___x40_Lean_Meta_Tactic_Subst_1630641459____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Tactic_Subst_0__Lean_Meta_initFn___closed__19_00___x40_Lean_Meta_Tactic_Subst_1630641459____hygCtx___hyg_2__value;
static const lean_string_object l___private_Lean_Meta_Tactic_Subst_0__Lean_Meta_initFn___closed__20_00___x40_Lean_Meta_Tactic_Subst_1630641459____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "_hygCtx"};
static const lean_object* l___private_Lean_Meta_Tactic_Subst_0__Lean_Meta_initFn___closed__20_00___x40_Lean_Meta_Tactic_Subst_1630641459____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Tactic_Subst_0__Lean_Meta_initFn___closed__20_00___x40_Lean_Meta_Tactic_Subst_1630641459____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Subst_0__Lean_Meta_initFn___closed__21_00___x40_Lean_Meta_Tactic_Subst_1630641459____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Subst_0__Lean_Meta_initFn___closed__19_00___x40_Lean_Meta_Tactic_Subst_1630641459____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Meta_Tactic_Subst_0__Lean_Meta_initFn___closed__20_00___x40_Lean_Meta_Tactic_Subst_1630641459____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(141, 29, 223, 229, 152, 3, 25, 165)}};
static const lean_object* l___private_Lean_Meta_Tactic_Subst_0__Lean_Meta_initFn___closed__21_00___x40_Lean_Meta_Tactic_Subst_1630641459____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Tactic_Subst_0__Lean_Meta_initFn___closed__21_00___x40_Lean_Meta_Tactic_Subst_1630641459____hygCtx___hyg_2__value;
static const lean_string_object l___private_Lean_Meta_Tactic_Subst_0__Lean_Meta_initFn___closed__22_00___x40_Lean_Meta_Tactic_Subst_1630641459____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "_hyg"};
static const lean_object* l___private_Lean_Meta_Tactic_Subst_0__Lean_Meta_initFn___closed__22_00___x40_Lean_Meta_Tactic_Subst_1630641459____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Tactic_Subst_0__Lean_Meta_initFn___closed__22_00___x40_Lean_Meta_Tactic_Subst_1630641459____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Subst_0__Lean_Meta_initFn___closed__23_00___x40_Lean_Meta_Tactic_Subst_1630641459____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Subst_0__Lean_Meta_initFn___closed__21_00___x40_Lean_Meta_Tactic_Subst_1630641459____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Meta_Tactic_Subst_0__Lean_Meta_initFn___closed__22_00___x40_Lean_Meta_Tactic_Subst_1630641459____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(77, 203, 155, 156, 13, 176, 49, 33)}};
static const lean_object* l___private_Lean_Meta_Tactic_Subst_0__Lean_Meta_initFn___closed__23_00___x40_Lean_Meta_Tactic_Subst_1630641459____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Tactic_Subst_0__Lean_Meta_initFn___closed__23_00___x40_Lean_Meta_Tactic_Subst_1630641459____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Subst_0__Lean_Meta_initFn___closed__24_00___x40_Lean_Meta_Tactic_Subst_1630641459____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 2}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Subst_0__Lean_Meta_initFn___closed__23_00___x40_Lean_Meta_Tactic_Subst_1630641459____hygCtx___hyg_2__value),((lean_object*)(((size_t)(2) << 1) | 1)),LEAN_SCALAR_PTR_LITERAL(224, 94, 43, 255, 16, 68, 129, 142)}};
static const lean_object* l___private_Lean_Meta_Tactic_Subst_0__Lean_Meta_initFn___closed__24_00___x40_Lean_Meta_Tactic_Subst_1630641459____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Tactic_Subst_0__Lean_Meta_initFn___closed__24_00___x40_Lean_Meta_Tactic_Subst_1630641459____hygCtx___hyg_2__value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Subst_0__Lean_Meta_initFn_00___x40_Lean_Meta_Tactic_Subst_1630641459____hygCtx___hyg_2_();
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Subst_0__Lean_Meta_initFn_00___x40_Lean_Meta_Tactic_Subst_1630641459____hygCtx___hyg_2____boxed(lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_instantiateMVars___at___00Lean_Meta_substCore_spec__0___redArg(lean_object* v_e_1_, lean_object* v___y_2_){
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
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00Lean_Meta_substCore_spec__0___redArg___boxed(lean_object* v_e_26_, lean_object* v___y_27_, lean_object* v___y_28_){
_start:
{
lean_object* v_res_29_; 
{
struct lean_results_1 _res = l_Lean_instantiateMVars___at___00Lean_Meta_substCore_spec__0___redArg(v_e_26_, v___y_27_);
v_res_29_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_29_, 0, _res.v0);
}
lean_dec(v___y_27_);
return v_res_29_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_instantiateMVars___at___00Lean_Meta_substCore_spec__0(lean_object* v_e_30_, lean_object* v___y_31_, lean_object* v___y_32_, lean_object* v___y_33_, lean_object* v___y_34_){
_start:
{
return l_Lean_instantiateMVars___at___00Lean_Meta_substCore_spec__0___redArg(v_e_30_, v___y_32_);
}
}
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00Lean_Meta_substCore_spec__0___boxed(lean_object* v_e_38_, lean_object* v___y_39_, lean_object* v___y_40_, lean_object* v___y_41_, lean_object* v___y_42_, lean_object* v___y_43_){
_start:
{
lean_object* v_res_44_; 
{
struct lean_results_1 _res = l_Lean_instantiateMVars___at___00Lean_Meta_substCore_spec__0(v_e_38_, v___y_39_, v___y_40_, v___y_41_, v___y_42_);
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
LEAN_EXPORT uint8_t l_Lean_exprDependsOn___at___00Lean_Meta_substCore_spec__3___redArg___lam__0(lean_object* v_x_45_){
_start:
{
uint8_t v___x_46_; 
v___x_46_ = 0;
return v___x_46_;
}
}
LEAN_EXPORT lean_object* l_Lean_exprDependsOn___at___00Lean_Meta_substCore_spec__3___redArg___lam__0___boxed(lean_object* v_x_47_){
_start:
{
uint8_t v_res_48_; lean_object* v_r_49_; 
v_res_48_ = l_Lean_exprDependsOn___at___00Lean_Meta_substCore_spec__3___redArg___lam__0(v_x_47_);
lean_dec(v_x_47_);
v_r_49_ = lean_box(v_res_48_);
return v_r_49_;
}
}
LEAN_EXPORT uint8_t l_Lean_exprDependsOn___at___00Lean_Meta_substCore_spec__3___redArg___lam__1(lean_object* v_fvarId_50_, lean_object* v_x_51_){
_start:
{
uint8_t v___x_52_; 
v___x_52_ = l_Lean_instBEqFVarId_beq(v_fvarId_50_, v_x_51_);
return v___x_52_;
}
}
LEAN_EXPORT lean_object* l_Lean_exprDependsOn___at___00Lean_Meta_substCore_spec__3___redArg___lam__1___boxed(lean_object* v_fvarId_53_, lean_object* v_x_54_){
_start:
{
uint8_t v_res_55_; lean_object* v_r_56_; 
v_res_55_ = l_Lean_exprDependsOn___at___00Lean_Meta_substCore_spec__3___redArg___lam__1(v_fvarId_53_, v_x_54_);
lean_dec(v_x_54_);
lean_dec(v_fvarId_53_);
v_r_56_ = lean_box(v_res_55_);
return v_r_56_;
}
}
static lean_object* _init_l_Lean_exprDependsOn___at___00Lean_Meta_substCore_spec__3___redArg___closed__1(void){
_start:
{
lean_object* v___x_58_; lean_object* v___x_59_; lean_object* v___x_60_; 
v___x_58_ = lean_box(0);
v___x_59_ = lean_unsigned_to_nat(16u);
v___x_60_ = lean_mk_array(v___x_59_, v___x_58_);
return v___x_60_;
}
}
static lean_object* _init_l_Lean_exprDependsOn___at___00Lean_Meta_substCore_spec__3___redArg___closed__2(void){
_start:
{
lean_object* v___x_61_; lean_object* v___x_62_; lean_object* v___x_63_; 
v___x_61_ = lean_obj_once(&l_Lean_exprDependsOn___at___00Lean_Meta_substCore_spec__3___redArg___closed__1, &l_Lean_exprDependsOn___at___00Lean_Meta_substCore_spec__3___redArg___closed__1_once, _init_l_Lean_exprDependsOn___at___00Lean_Meta_substCore_spec__3___redArg___closed__1);
v___x_62_ = lean_unsigned_to_nat(0u);
v___x_63_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_63_, 0, v___x_62_);
lean_ctor_set(v___x_63_, 1, v___x_61_);
return v___x_63_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_exprDependsOn___at___00Lean_Meta_substCore_spec__3___redArg(lean_object* v_e_64_, lean_object* v_fvarId_65_, lean_object* v___y_66_){
_start:
{
lean_object* v___f_68_; lean_object* v___f_69_; lean_object* v___x_70_; uint8_t v_fst_72_; lean_object* v_mctx_73_; lean_object* v___y_91_; lean_object* v_mctx_96_; lean_object* v___x_97_; lean_object* v___x_98_; uint8_t v___x_99_; 
v___f_68_ = ((lean_object*)(l_Lean_exprDependsOn___at___00Lean_Meta_substCore_spec__3___redArg___closed__0));
v___f_69_ = lean_alloc_closure((void*)(l_Lean_exprDependsOn___at___00Lean_Meta_substCore_spec__3___redArg___lam__1___boxed), 2, 1);
lean_closure_set(v___f_69_, 0, v_fvarId_65_);
v___x_70_ = lean_st_ref_get(v___y_66_);
v_mctx_96_ = lean_ctor_get(v___x_70_, 0);
lean_inc_ref_n(v_mctx_96_, 2);
lean_dec(v___x_70_);
v___x_97_ = lean_obj_once(&l_Lean_exprDependsOn___at___00Lean_Meta_substCore_spec__3___redArg___closed__2, &l_Lean_exprDependsOn___at___00Lean_Meta_substCore_spec__3___redArg___closed__2_once, _init_l_Lean_exprDependsOn___at___00Lean_Meta_substCore_spec__3___redArg___closed__2);
v___x_98_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_98_, 0, v___x_97_);
lean_ctor_set(v___x_98_, 1, v_mctx_96_);
v___x_99_ = l_Lean_Expr_hasFVar(v_e_64_);
if (v___x_99_ == 0)
{
uint8_t v___x_100_; 
v___x_100_ = l_Lean_Expr_hasMVar(v_e_64_);
if (v___x_100_ == 0)
{
lean_dec_ref_known(v___x_98_, 2);
lean_dec_ref(v___f_69_);
lean_dec_ref(v_e_64_);
v_fst_72_ = v___x_100_;
v_mctx_73_ = v_mctx_96_;
goto v___jp_71_;
}
else
{
lean_object* v___x_101_; 
lean_dec_ref(v_mctx_96_);
v___x_101_ = l___private_Lean_MetavarContext_0__Lean_DependsOn_dep_visit(v___f_69_, v___f_68_, v_e_64_, v___x_98_);
v___y_91_ = v___x_101_;
goto v___jp_90_;
}
}
else
{
lean_object* v___x_102_; 
lean_dec_ref(v_mctx_96_);
v___x_102_ = l___private_Lean_MetavarContext_0__Lean_DependsOn_dep_visit(v___f_69_, v___f_68_, v_e_64_, v___x_98_);
v___y_91_ = v___x_102_;
goto v___jp_90_;
}
v___jp_71_:
{
lean_object* v___x_74_; lean_object* v_cache_75_; lean_object* v_zetaDeltaFVarIds_76_; lean_object* v_postponed_77_; lean_object* v_diag_78_; lean_object* v___x_80_; uint8_t v_isShared_81_; uint8_t v_isSharedCheck_88_; 
v___x_74_ = lean_st_ref_take(v___y_66_);
v_cache_75_ = lean_ctor_get(v___x_74_, 1);
v_zetaDeltaFVarIds_76_ = lean_ctor_get(v___x_74_, 2);
v_postponed_77_ = lean_ctor_get(v___x_74_, 3);
v_diag_78_ = lean_ctor_get(v___x_74_, 4);
v_isSharedCheck_88_ = !lean_is_exclusive(v___x_74_);
if (v_isSharedCheck_88_ == 0)
{
lean_object* v_unused_89_; 
v_unused_89_ = lean_ctor_get(v___x_74_, 0);
lean_dec(v_unused_89_);
v___x_80_ = v___x_74_;
v_isShared_81_ = v_isSharedCheck_88_;
goto v_resetjp_79_;
}
else
{
lean_inc(v_diag_78_);
lean_inc(v_postponed_77_);
lean_inc(v_zetaDeltaFVarIds_76_);
lean_inc(v_cache_75_);
lean_dec(v___x_74_);
v___x_80_ = lean_box(0);
v_isShared_81_ = v_isSharedCheck_88_;
goto v_resetjp_79_;
}
v_resetjp_79_:
{
lean_object* v___x_83_; 
if (v_isShared_81_ == 0)
{
lean_ctor_set(v___x_80_, 0, v_mctx_73_);
v___x_83_ = v___x_80_;
goto v_reusejp_82_;
}
else
{
lean_object* v_reuseFailAlloc_87_; 
v_reuseFailAlloc_87_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_87_, 0, v_mctx_73_);
lean_ctor_set(v_reuseFailAlloc_87_, 1, v_cache_75_);
lean_ctor_set(v_reuseFailAlloc_87_, 2, v_zetaDeltaFVarIds_76_);
lean_ctor_set(v_reuseFailAlloc_87_, 3, v_postponed_77_);
lean_ctor_set(v_reuseFailAlloc_87_, 4, v_diag_78_);
v___x_83_ = v_reuseFailAlloc_87_;
goto v_reusejp_82_;
}
v_reusejp_82_:
{
lean_object* v___x_84_; uint8_t v_tag_85_; lean_object* v___x_86_; 
v___x_84_ = lean_st_ref_put(v___y_66_, v___x_83_);
v_tag_85_ = 0;
v___x_86_ = lean_box(v_fst_72_);
struct lean_results_1 _res = {v___x_86_, v_tag_85_};
return _res;
}
}
}
v___jp_90_:
{
lean_object* v_snd_92_; lean_object* v_fst_93_; lean_object* v_mctx_94_; uint8_t v___x_95_; 
v_snd_92_ = lean_ctor_get(v___y_91_, 1);
lean_inc(v_snd_92_);
v_fst_93_ = lean_ctor_get(v___y_91_, 0);
lean_inc(v_fst_93_);
lean_dec_ref(v___y_91_);
v_mctx_94_ = lean_ctor_get(v_snd_92_, 1);
lean_inc_ref(v_mctx_94_);
lean_dec(v_snd_92_);
v___x_95_ = lean_unbox(v_fst_93_);
lean_dec(v_fst_93_);
v_fst_72_ = v___x_95_;
v_mctx_73_ = v_mctx_94_;
goto v___jp_71_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_exprDependsOn___at___00Lean_Meta_substCore_spec__3___redArg___boxed(lean_object* v_e_103_, lean_object* v_fvarId_104_, lean_object* v___y_105_, lean_object* v___y_106_){
_start:
{
lean_object* v_res_107_; 
{
struct lean_results_1 _res = l_Lean_exprDependsOn___at___00Lean_Meta_substCore_spec__3___redArg(v_e_103_, v_fvarId_104_, v___y_105_);
v_res_107_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_107_, 0, _res.v0);
}
lean_dec(v___y_105_);
return v_res_107_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_exprDependsOn___at___00Lean_Meta_substCore_spec__3(lean_object* v_e_108_, lean_object* v_fvarId_109_, lean_object* v___y_110_, lean_object* v___y_111_, lean_object* v___y_112_, lean_object* v___y_113_){
_start:
{
return l_Lean_exprDependsOn___at___00Lean_Meta_substCore_spec__3___redArg(v_e_108_, v_fvarId_109_, v___y_111_);
}
}
LEAN_EXPORT lean_object* l_Lean_exprDependsOn___at___00Lean_Meta_substCore_spec__3___boxed(lean_object* v_e_117_, lean_object* v_fvarId_118_, lean_object* v___y_119_, lean_object* v___y_120_, lean_object* v___y_121_, lean_object* v___y_122_, lean_object* v___y_123_){
_start:
{
lean_object* v_res_124_; 
{
struct lean_results_1 _res = l_Lean_exprDependsOn___at___00Lean_Meta_substCore_spec__3(v_e_117_, v_fvarId_118_, v___y_119_, v___y_120_, v___y_121_, v___y_122_);
v_res_124_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_124_, 0, _res.v0);
}
lean_dec(v___y_122_);
lean_dec_ref(v___y_121_);
lean_dec(v___y_120_);
lean_dec_ref(v___y_119_);
return v_res_124_;
}
}
LEAN_EXPORT struct lean_results_1 l_panic___at___00Lean_Meta_substCore_spec__6(lean_object* v_msg_126_, lean_object* v___y_127_, lean_object* v___y_128_, lean_object* v___y_129_, lean_object* v___y_130_){
_start:
{
lean_object* v___f_132_; lean_object* v___x_23547__overap_133_; lean_object* v___x_134_; 
v___f_132_ = ((lean_object*)(l_panic___at___00Lean_Meta_substCore_spec__6___closed__0));
v___x_23547__overap_133_ = lean_panic_fn_borrowed(v___f_132_, v_msg_126_);
lean_inc(v___y_130_);
lean_inc_ref(v___y_129_);
lean_inc(v___y_128_);
lean_inc_ref(v___y_127_);
v___x_134_ = lean_apply_5(v___x_23547__overap_133_, v___y_127_, v___y_128_, v___y_129_, v___y_130_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_134_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_134_);
lean_dec_ref(v___x_134_);
return _res;
}
}
LEAN_EXPORT lean_object* l_panic___at___00Lean_Meta_substCore_spec__6___boxed(lean_object* v_msg_135_, lean_object* v___y_136_, lean_object* v___y_137_, lean_object* v___y_138_, lean_object* v___y_139_, lean_object* v___y_140_){
_start:
{
lean_object* v_res_141_; 
{
struct lean_results_1 _res = l_panic___at___00Lean_Meta_substCore_spec__6(v_msg_135_, v___y_136_, v___y_137_, v___y_138_, v___y_139_);
v_res_141_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_141_, 0, _res.v0);
}
lean_dec(v___y_139_);
lean_dec_ref(v___y_138_);
lean_dec(v___y_137_);
lean_dec_ref(v___y_136_);
return v_res_141_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_withContext___at___00Lean_Meta_substCore_spec__7___redArg(lean_object* v_mvarId_142_, lean_object* v_x_143_, lean_object* v___y_144_, lean_object* v___y_145_, lean_object* v___y_146_, lean_object* v___y_147_){
_start:
{
lean_object* v___y_149_; uint8_t v___y_150_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Basic_0__Lean_Meta_withMVarContextImp(lean_box(0), v_mvarId_142_, v_x_143_, v___y_144_, v___y_145_, v___y_146_, v___y_147_);
v___y_149_ = _res.v0;
v___y_150_ = _res.v1;
}
if (v___y_150_ == 0)
{
uint8_t v_tag_151_; 
v_tag_151_ = 0;
struct lean_results_1 _res = {v___y_149_, v_tag_151_};
return _res;
}
else
{
uint8_t v_tag_152_; 
v_tag_152_ = 1;
struct lean_results_1 _res = {v___y_149_, v_tag_152_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00Lean_Meta_substCore_spec__7___redArg___boxed(lean_object* v_mvarId_153_, lean_object* v_x_154_, lean_object* v___y_155_, lean_object* v___y_156_, lean_object* v___y_157_, lean_object* v___y_158_, lean_object* v___y_159_){
_start:
{
lean_object* v_res_160_; 
{
struct lean_results_1 _res = l_Lean_MVarId_withContext___at___00Lean_Meta_substCore_spec__7___redArg(v_mvarId_153_, v_x_154_, v___y_155_, v___y_156_, v___y_157_, v___y_158_);
v_res_160_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_160_, 0, _res.v0);
}
lean_dec(v___y_158_);
lean_dec_ref(v___y_157_);
lean_dec(v___y_156_);
lean_dec_ref(v___y_155_);
return v_res_160_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_withContext___at___00Lean_Meta_substCore_spec__7(lean_object* v_00_u03b1_161_, lean_object* v_mvarId_162_, lean_object* v_x_163_, lean_object* v___y_164_, lean_object* v___y_165_, lean_object* v___y_166_, lean_object* v___y_167_){
_start:
{
return l_Lean_MVarId_withContext___at___00Lean_Meta_substCore_spec__7___redArg(v_mvarId_162_, v_x_163_, v___y_164_, v___y_165_, v___y_166_, v___y_167_);
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00Lean_Meta_substCore_spec__7___boxed(lean_object* v_00_u03b1_171_, lean_object* v_mvarId_172_, lean_object* v_x_173_, lean_object* v___y_174_, lean_object* v___y_175_, lean_object* v___y_176_, lean_object* v___y_177_, lean_object* v___y_178_){
_start:
{
lean_object* v_res_179_; 
{
struct lean_results_1 _res = l_Lean_MVarId_withContext___at___00Lean_Meta_substCore_spec__7(v_00_u03b1_171_, v_mvarId_172_, v_x_173_, v___y_174_, v___y_175_, v___y_176_, v___y_177_);
v_res_179_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_179_, 0, _res.v0);
}
lean_dec(v___y_177_);
lean_dec_ref(v___y_176_);
lean_dec(v___y_175_);
lean_dec_ref(v___y_174_);
return v_res_179_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_substCore___lam__0(lean_object* v_type_180_, lean_object* v___x_181_, lean_object* v___x_182_, lean_object* v___x_183_, uint8_t v___x_184_, uint8_t v___x_185_, lean_object* v_hAux_186_, lean_object* v___y_187_, lean_object* v___y_188_, lean_object* v___y_189_, lean_object* v___y_190_){
_start:
{
lean_object* v___y_192_; uint8_t v___y_193_; 
lean_inc_ref(v_hAux_186_);
{
struct lean_results_1 _res = l_Lean_Meta_mkEqSymm(v_hAux_186_, v___y_187_, v___y_188_, v___y_189_, v___y_190_);
v___y_192_ = _res.v0;
v___y_193_ = _res.v1;
}
if (v___y_193_ == 0)
{
lean_object* v___x_194_; lean_object* v___x_195_; lean_object* v___x_196_; lean_object* v___x_197_; uint8_t v___x_198_; lean_object* v___y_199_; uint8_t v___y_200_; 
v___x_194_ = l_Lean_Expr_replaceFVar(v_type_180_, v___x_181_, v___y_192_);
lean_dec(v___y_192_);
v___x_195_ = lean_mk_empty_array_with_capacity(v___x_182_);
v___x_196_ = lean_array_push(v___x_195_, v___x_183_);
v___x_197_ = lean_array_push(v___x_196_, v_hAux_186_);
v___x_198_ = 1;
{
struct lean_results_1 _res = l_Lean_Meta_mkLambdaFVars(v___x_197_, v___x_194_, v___x_184_, v___x_185_, v___x_184_, v___x_185_, v___x_198_, v___y_187_, v___y_188_, v___y_189_, v___y_190_);
v___y_199_ = _res.v0;
v___y_200_ = _res.v1;
}
lean_dec_ref(v___x_197_);
struct lean_results_1 _res = {v___y_199_, v___y_200_};
return _res;
}
else
{
lean_dec_ref(v_hAux_186_);
lean_dec_ref(v___x_183_);
lean_dec_ref(v___x_181_);
struct lean_results_1 _res = {v___y_192_, v___y_193_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_substCore___lam__0___boxed(lean_object* v_type_201_, lean_object* v___x_202_, lean_object* v___x_203_, lean_object* v___x_204_, lean_object* v___x_205_, lean_object* v___x_206_, lean_object* v_hAux_207_, lean_object* v___y_208_, lean_object* v___y_209_, lean_object* v___y_210_, lean_object* v___y_211_, lean_object* v___y_212_){
_start:
{
uint8_t v___x_25600__boxed_213_; uint8_t v___x_25601__boxed_214_; lean_object* v_res_215_; 
v___x_25600__boxed_213_ = lean_unbox(v___x_205_);
v___x_25601__boxed_214_ = lean_unbox(v___x_206_);
{
struct lean_results_1 _res = l_Lean_Meta_substCore___lam__0(v_type_201_, v___x_202_, v___x_203_, v___x_204_, v___x_25600__boxed_213_, v___x_25601__boxed_214_, v_hAux_207_, v___y_208_, v___y_209_, v___y_210_, v___y_211_);
v_res_215_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_215_, 0, _res.v0);
}
lean_dec(v___y_211_);
lean_dec_ref(v___y_210_);
lean_dec(v___y_209_);
lean_dec_ref(v___y_208_);
lean_dec(v___x_203_);
lean_dec_ref(v_type_201_);
return v_res_215_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_substCore_spec__4_spec__5_spec__8_spec__13_spec__14___redArg(lean_object* v_x_216_, lean_object* v_x_217_, lean_object* v_x_218_, lean_object* v_x_219_){
_start:
{
lean_object* v_ks_220_; lean_object* v_vs_221_; lean_object* v___x_223_; uint8_t v_isShared_224_; uint8_t v_isSharedCheck_245_; 
v_ks_220_ = lean_ctor_get(v_x_216_, 0);
v_vs_221_ = lean_ctor_get(v_x_216_, 1);
v_isSharedCheck_245_ = !lean_is_exclusive(v_x_216_);
if (v_isSharedCheck_245_ == 0)
{
v___x_223_ = v_x_216_;
v_isShared_224_ = v_isSharedCheck_245_;
goto v_resetjp_222_;
}
else
{
lean_inc(v_vs_221_);
lean_inc(v_ks_220_);
lean_dec(v_x_216_);
v___x_223_ = lean_box(0);
v_isShared_224_ = v_isSharedCheck_245_;
goto v_resetjp_222_;
}
v_resetjp_222_:
{
lean_object* v___x_225_; uint8_t v___x_226_; 
v___x_225_ = lean_array_get_size(v_ks_220_);
v___x_226_ = lean_nat_dec_lt(v_x_217_, v___x_225_);
if (v___x_226_ == 0)
{
lean_object* v___x_227_; lean_object* v___x_228_; lean_object* v___x_230_; 
lean_dec(v_x_217_);
v___x_227_ = lean_array_push(v_ks_220_, v_x_218_);
v___x_228_ = lean_array_push(v_vs_221_, v_x_219_);
if (v_isShared_224_ == 0)
{
lean_ctor_set(v___x_223_, 1, v___x_228_);
lean_ctor_set(v___x_223_, 0, v___x_227_);
v___x_230_ = v___x_223_;
goto v_reusejp_229_;
}
else
{
lean_object* v_reuseFailAlloc_231_; 
v_reuseFailAlloc_231_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_231_, 0, v___x_227_);
lean_ctor_set(v_reuseFailAlloc_231_, 1, v___x_228_);
v___x_230_ = v_reuseFailAlloc_231_;
goto v_reusejp_229_;
}
v_reusejp_229_:
{
return v___x_230_;
}
}
else
{
lean_object* v_k_x27_232_; uint8_t v___x_233_; 
v_k_x27_232_ = lean_array_fget_borrowed(v_ks_220_, v_x_217_);
v___x_233_ = l_Lean_instBEqMVarId_beq(v_x_218_, v_k_x27_232_);
if (v___x_233_ == 0)
{
lean_object* v___x_235_; 
if (v_isShared_224_ == 0)
{
v___x_235_ = v___x_223_;
goto v_reusejp_234_;
}
else
{
lean_object* v_reuseFailAlloc_239_; 
v_reuseFailAlloc_239_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_239_, 0, v_ks_220_);
lean_ctor_set(v_reuseFailAlloc_239_, 1, v_vs_221_);
v___x_235_ = v_reuseFailAlloc_239_;
goto v_reusejp_234_;
}
v_reusejp_234_:
{
lean_object* v___x_236_; lean_object* v___x_237_; 
v___x_236_ = lean_unsigned_to_nat(1u);
v___x_237_ = lean_nat_add(v_x_217_, v___x_236_);
lean_dec(v_x_217_);
v_x_216_ = v___x_235_;
v_x_217_ = v___x_237_;
goto _start;
}
}
else
{
lean_object* v___x_240_; lean_object* v___x_241_; lean_object* v___x_243_; 
v___x_240_ = lean_array_fset(v_ks_220_, v_x_217_, v_x_218_);
v___x_241_ = lean_array_fset(v_vs_221_, v_x_217_, v_x_219_);
lean_dec(v_x_217_);
if (v_isShared_224_ == 0)
{
lean_ctor_set(v___x_223_, 1, v___x_241_);
lean_ctor_set(v___x_223_, 0, v___x_240_);
v___x_243_ = v___x_223_;
goto v_reusejp_242_;
}
else
{
lean_object* v_reuseFailAlloc_244_; 
v_reuseFailAlloc_244_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_244_, 0, v___x_240_);
lean_ctor_set(v_reuseFailAlloc_244_, 1, v___x_241_);
v___x_243_ = v_reuseFailAlloc_244_;
goto v_reusejp_242_;
}
v_reusejp_242_:
{
return v___x_243_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_substCore_spec__4_spec__5_spec__8_spec__13___redArg(lean_object* v_n_246_, lean_object* v_k_247_, lean_object* v_v_248_){
_start:
{
lean_object* v___x_249_; lean_object* v___x_250_; 
v___x_249_ = lean_unsigned_to_nat(0u);
v___x_250_ = l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_substCore_spec__4_spec__5_spec__8_spec__13_spec__14___redArg(v_n_246_, v___x_249_, v_k_247_, v_v_248_);
return v___x_250_;
}
}
static lean_object* _init_l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_substCore_spec__4_spec__5_spec__8___redArg___closed__0(void){
_start:
{
lean_object* v___x_251_; 
v___x_251_ = l_Lean_PersistentHashMap_mkEmptyEntries___redArg();
return v___x_251_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_substCore_spec__4_spec__5_spec__8___redArg(lean_object* v_x_252_, size_t v_x_253_, size_t v_x_254_, lean_object* v_x_255_, lean_object* v_x_256_){
_start:
{
if (lean_ptr_tag(v_x_252_) == 0)
{
lean_object* v_es_257_; size_t v___x_258_; size_t v___x_259_; lean_object* v_j_260_; lean_object* v___x_261_; uint8_t v___x_262_; 
v_es_257_ = lean_ctor_get(v_x_252_, 0);
v___x_258_ = ((size_t)31ULL);
v___x_259_ = lean_usize_land(v_x_253_, v___x_258_);
v_j_260_ = lean_usize_to_nat(v___x_259_);
v___x_261_ = lean_array_get_size(v_es_257_);
v___x_262_ = lean_nat_dec_lt(v_j_260_, v___x_261_);
if (v___x_262_ == 0)
{
lean_dec(v_j_260_);
lean_dec(v_x_256_);
lean_dec(v_x_255_);
return v_x_252_;
}
else
{
lean_object* v___x_264_; uint8_t v_isShared_265_; uint8_t v_isSharedCheck_302_; 
lean_inc_ref(v_es_257_);
v_isSharedCheck_302_ = !lean_is_exclusive(v_x_252_);
if (v_isSharedCheck_302_ == 0)
{
lean_object* v_unused_303_; 
v_unused_303_ = lean_ctor_get(v_x_252_, 0);
lean_dec(v_unused_303_);
v___x_264_ = v_x_252_;
v_isShared_265_ = v_isSharedCheck_302_;
goto v_resetjp_263_;
}
else
{
lean_dec(v_x_252_);
v___x_264_ = lean_box(0);
v_isShared_265_ = v_isSharedCheck_302_;
goto v_resetjp_263_;
}
v_resetjp_263_:
{
lean_object* v_xs_266_; lean_object* v_v_267_; lean_object* v___x_268_; lean_object* v_xs_x27_269_; lean_object* v___y_271_; 
v_xs_266_ = lean_ensure_exclusive_array(v_es_257_);
v_v_267_ = lean_array_fget_borrowed(v_xs_266_, v_j_260_);
v___x_268_ = lean_box(0);
v_xs_x27_269_ = lean_array_fset_exclusive_no_dec(v_xs_266_, v_j_260_, v___x_268_);
switch(lean_obj_tag(v_v_267_))
{
case 0:
{
lean_object* v_key_276_; lean_object* v_val_277_; lean_object* v___x_279_; uint8_t v_isShared_280_; uint8_t v_isSharedCheck_287_; 
v_key_276_ = lean_ctor_get(v_v_267_, 0);
v_val_277_ = lean_ctor_get(v_v_267_, 1);
v_isSharedCheck_287_ = !lean_is_exclusive(v_v_267_);
if (v_isSharedCheck_287_ == 0)
{
v___x_279_ = v_v_267_;
v_isShared_280_ = v_isSharedCheck_287_;
goto v_resetjp_278_;
}
else
{
lean_inc(v_val_277_);
lean_inc(v_key_276_);
lean_dec(v_v_267_);
v___x_279_ = lean_box(0);
v_isShared_280_ = v_isSharedCheck_287_;
goto v_resetjp_278_;
}
v_resetjp_278_:
{
uint8_t v___x_281_; 
v___x_281_ = l_Lean_instBEqMVarId_beq(v_x_255_, v_key_276_);
if (v___x_281_ == 0)
{
lean_object* v___x_282_; lean_object* v___x_283_; 
lean_del_object(v___x_279_);
v___x_282_ = l_Lean_PersistentHashMap_mkCollisionNode___redArg(v_key_276_, v_val_277_, v_x_255_, v_x_256_);
v___x_283_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_283_, 0, v___x_282_);
v___y_271_ = v___x_283_;
goto v___jp_270_;
}
else
{
lean_object* v___x_285_; 
lean_dec(v_val_277_);
lean_dec(v_key_276_);
if (v_isShared_280_ == 0)
{
lean_ctor_set(v___x_279_, 1, v_x_256_);
lean_ctor_set(v___x_279_, 0, v_x_255_);
v___x_285_ = v___x_279_;
goto v_reusejp_284_;
}
else
{
lean_object* v_reuseFailAlloc_286_; 
v_reuseFailAlloc_286_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_286_, 0, v_x_255_);
lean_ctor_set(v_reuseFailAlloc_286_, 1, v_x_256_);
v___x_285_ = v_reuseFailAlloc_286_;
goto v_reusejp_284_;
}
v_reusejp_284_:
{
v___y_271_ = v___x_285_;
goto v___jp_270_;
}
}
}
}
case 1:
{
lean_object* v_node_288_; lean_object* v___x_290_; uint8_t v_isShared_291_; uint8_t v_isSharedCheck_300_; 
v_node_288_ = lean_ctor_get(v_v_267_, 0);
v_isSharedCheck_300_ = !lean_is_exclusive(v_v_267_);
if (v_isSharedCheck_300_ == 0)
{
v___x_290_ = v_v_267_;
v_isShared_291_ = v_isSharedCheck_300_;
goto v_resetjp_289_;
}
else
{
lean_inc(v_node_288_);
lean_dec(v_v_267_);
v___x_290_ = lean_box(0);
v_isShared_291_ = v_isSharedCheck_300_;
goto v_resetjp_289_;
}
v_resetjp_289_:
{
size_t v___x_292_; size_t v___x_293_; size_t v___x_294_; size_t v___x_295_; lean_object* v___x_296_; lean_object* v___x_298_; 
v___x_292_ = ((size_t)5ULL);
v___x_293_ = lean_usize_shift_right(v_x_253_, v___x_292_);
v___x_294_ = ((size_t)1ULL);
v___x_295_ = lean_usize_add(v_x_254_, v___x_294_);
v___x_296_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_substCore_spec__4_spec__5_spec__8___redArg(v_node_288_, v___x_293_, v___x_295_, v_x_255_, v_x_256_);
if (v_isShared_291_ == 0)
{
lean_ctor_set(v___x_290_, 0, v___x_296_);
v___x_298_ = v___x_290_;
goto v_reusejp_297_;
}
else
{
lean_object* v_reuseFailAlloc_299_; 
v_reuseFailAlloc_299_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_299_, 0, v___x_296_);
v___x_298_ = v_reuseFailAlloc_299_;
goto v_reusejp_297_;
}
v_reusejp_297_:
{
v___y_271_ = v___x_298_;
goto v___jp_270_;
}
}
}
case 2:
{
lean_object* v___x_301_; 
v___x_301_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_301_, 0, v_x_255_);
lean_ctor_set(v___x_301_, 1, v_x_256_);
v___y_271_ = v___x_301_;
goto v___jp_270_;
}
default: LEAN_UNREACHABLE();
}
v___jp_270_:
{
lean_object* v___x_272_; lean_object* v___x_274_; 
v___x_272_ = lean_array_fset(v_xs_x27_269_, v_j_260_, v___y_271_);
lean_dec(v_j_260_);
if (v_isShared_265_ == 0)
{
lean_ctor_set(v___x_264_, 0, v___x_272_);
v___x_274_ = v___x_264_;
goto v_reusejp_273_;
}
else
{
lean_object* v_reuseFailAlloc_275_; 
v_reuseFailAlloc_275_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_275_, 0, v___x_272_);
v___x_274_ = v_reuseFailAlloc_275_;
goto v_reusejp_273_;
}
v_reusejp_273_:
{
return v___x_274_;
}
}
}
}
}
else
{
lean_object* v_ks_304_; lean_object* v_vs_305_; lean_object* v___x_307_; uint8_t v_isShared_308_; uint8_t v_isSharedCheck_323_; 
v_ks_304_ = lean_ctor_get(v_x_252_, 0);
v_vs_305_ = lean_ctor_get(v_x_252_, 1);
v_isSharedCheck_323_ = !lean_is_exclusive(v_x_252_);
if (v_isSharedCheck_323_ == 0)
{
v___x_307_ = v_x_252_;
v_isShared_308_ = v_isSharedCheck_323_;
goto v_resetjp_306_;
}
else
{
lean_inc(v_vs_305_);
lean_inc(v_ks_304_);
lean_dec(v_x_252_);
v___x_307_ = lean_box(0);
v_isShared_308_ = v_isSharedCheck_323_;
goto v_resetjp_306_;
}
v_resetjp_306_:
{
lean_object* v___x_310_; 
if (v_isShared_308_ == 0)
{
v___x_310_ = v___x_307_;
goto v_reusejp_309_;
}
else
{
lean_object* v_reuseFailAlloc_322_; 
v_reuseFailAlloc_322_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_322_, 0, v_ks_304_);
lean_ctor_set(v_reuseFailAlloc_322_, 1, v_vs_305_);
v___x_310_ = v_reuseFailAlloc_322_;
goto v_reusejp_309_;
}
v_reusejp_309_:
{
lean_object* v_newNode_311_; size_t v___x_312_; uint8_t v___x_313_; 
v_newNode_311_ = l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_substCore_spec__4_spec__5_spec__8_spec__13___redArg(v___x_310_, v_x_255_, v_x_256_);
v___x_312_ = ((size_t)7ULL);
v___x_313_ = lean_usize_dec_le(v___x_312_, v_x_254_);
if (v___x_313_ == 0)
{
lean_object* v___x_314_; lean_object* v___x_315_; uint8_t v___x_316_; 
v___x_314_ = l_Lean_PersistentHashMap_getCollisionNodeSize___redArg(v_newNode_311_);
v___x_315_ = lean_unsigned_to_nat(4u);
v___x_316_ = lean_nat_dec_lt(v___x_314_, v___x_315_);
lean_dec(v___x_314_);
if (v___x_316_ == 0)
{
lean_object* v_ks_317_; lean_object* v_vs_318_; lean_object* v___x_319_; lean_object* v___x_320_; lean_object* v___x_321_; 
v_ks_317_ = lean_ctor_get(v_newNode_311_, 0);
lean_inc_ref(v_ks_317_);
v_vs_318_ = lean_ctor_get(v_newNode_311_, 1);
lean_inc_ref(v_vs_318_);
lean_dec_ref(v_newNode_311_);
v___x_319_ = lean_unsigned_to_nat(0u);
v___x_320_ = lean_obj_once(&l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_substCore_spec__4_spec__5_spec__8___redArg___closed__0, &l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_substCore_spec__4_spec__5_spec__8___redArg___closed__0_once, _init_l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_substCore_spec__4_spec__5_spec__8___redArg___closed__0);
v___x_321_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_substCore_spec__4_spec__5_spec__8_spec__14___redArg(v_x_254_, v_ks_317_, v_vs_318_, v___x_319_, v___x_320_);
lean_dec_ref(v_vs_318_);
lean_dec_ref(v_ks_317_);
return v___x_321_;
}
else
{
return v_newNode_311_;
}
}
else
{
return v_newNode_311_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_substCore_spec__4_spec__5_spec__8_spec__14___redArg(size_t v_depth_324_, lean_object* v_keys_325_, lean_object* v_vals_326_, lean_object* v_i_327_, lean_object* v_entries_328_){
_start:
{
lean_object* v___x_329_; uint8_t v___x_330_; 
v___x_329_ = lean_array_get_size(v_keys_325_);
v___x_330_ = lean_nat_dec_lt(v_i_327_, v___x_329_);
if (v___x_330_ == 0)
{
lean_dec(v_i_327_);
return v_entries_328_;
}
else
{
lean_object* v_k_331_; lean_object* v_v_332_; uint64_t v___x_333_; size_t v_h_334_; size_t v___x_335_; lean_object* v___x_336_; size_t v___x_337_; size_t v___x_338_; size_t v___x_339_; size_t v_h_340_; lean_object* v___x_341_; lean_object* v___x_342_; 
v_k_331_ = lean_array_fget_borrowed(v_keys_325_, v_i_327_);
v_v_332_ = lean_array_fget_borrowed(v_vals_326_, v_i_327_);
v___x_333_ = l_Lean_instHashableMVarId_hash(v_k_331_);
v_h_334_ = lean_uint64_to_usize(v___x_333_);
v___x_335_ = ((size_t)5ULL);
v___x_336_ = lean_unsigned_to_nat(1u);
v___x_337_ = ((size_t)1ULL);
v___x_338_ = lean_usize_sub(v_depth_324_, v___x_337_);
v___x_339_ = lean_usize_mul(v___x_335_, v___x_338_);
v_h_340_ = lean_usize_shift_right(v_h_334_, v___x_339_);
v___x_341_ = lean_nat_add(v_i_327_, v___x_336_);
lean_dec(v_i_327_);
lean_inc(v_v_332_);
lean_inc(v_k_331_);
v___x_342_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_substCore_spec__4_spec__5_spec__8___redArg(v_entries_328_, v_h_340_, v_depth_324_, v_k_331_, v_v_332_);
v_i_327_ = v___x_341_;
v_entries_328_ = v___x_342_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_substCore_spec__4_spec__5_spec__8_spec__14___redArg___boxed(lean_object* v_depth_344_, lean_object* v_keys_345_, lean_object* v_vals_346_, lean_object* v_i_347_, lean_object* v_entries_348_){
_start:
{
size_t v_depth_boxed_349_; lean_object* v_res_350_; 
v_depth_boxed_349_ = lean_unbox_usize(v_depth_344_);
lean_dec(v_depth_344_);
v_res_350_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_substCore_spec__4_spec__5_spec__8_spec__14___redArg(v_depth_boxed_349_, v_keys_345_, v_vals_346_, v_i_347_, v_entries_348_);
lean_dec_ref(v_vals_346_);
lean_dec_ref(v_keys_345_);
return v_res_350_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_substCore_spec__4_spec__5_spec__8___redArg___boxed(lean_object* v_x_351_, lean_object* v_x_352_, lean_object* v_x_353_, lean_object* v_x_354_, lean_object* v_x_355_){
_start:
{
size_t v_x_25722__boxed_356_; size_t v_x_25723__boxed_357_; lean_object* v_res_358_; 
v_x_25722__boxed_356_ = lean_unbox_usize(v_x_352_);
lean_dec(v_x_352_);
v_x_25723__boxed_357_ = lean_unbox_usize(v_x_353_);
lean_dec(v_x_353_);
v_res_358_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_substCore_spec__4_spec__5_spec__8___redArg(v_x_351_, v_x_25722__boxed_356_, v_x_25723__boxed_357_, v_x_354_, v_x_355_);
return v_res_358_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_substCore_spec__4_spec__5___redArg(lean_object* v_x_359_, lean_object* v_x_360_, lean_object* v_x_361_){
_start:
{
uint64_t v___x_362_; size_t v___x_363_; size_t v___x_364_; lean_object* v___x_365_; 
v___x_362_ = l_Lean_instHashableMVarId_hash(v_x_360_);
v___x_363_ = lean_uint64_to_usize(v___x_362_);
v___x_364_ = ((size_t)1ULL);
v___x_365_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_substCore_spec__4_spec__5_spec__8___redArg(v_x_359_, v___x_363_, v___x_364_, v_x_360_, v_x_361_);
return v___x_365_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_assign___at___00Lean_Meta_substCore_spec__4___redArg(lean_object* v_mvarId_366_, lean_object* v_val_367_, lean_object* v___y_368_){
_start:
{
lean_object* v___x_370_; lean_object* v_mctx_371_; lean_object* v_cache_372_; lean_object* v_zetaDeltaFVarIds_373_; lean_object* v_postponed_374_; lean_object* v_diag_375_; lean_object* v___x_377_; uint8_t v_isShared_378_; uint8_t v_isSharedCheck_404_; 
v___x_370_ = lean_st_ref_take(v___y_368_);
v_mctx_371_ = lean_ctor_get(v___x_370_, 0);
v_cache_372_ = lean_ctor_get(v___x_370_, 1);
v_zetaDeltaFVarIds_373_ = lean_ctor_get(v___x_370_, 2);
v_postponed_374_ = lean_ctor_get(v___x_370_, 3);
v_diag_375_ = lean_ctor_get(v___x_370_, 4);
v_isSharedCheck_404_ = !lean_is_exclusive(v___x_370_);
if (v_isSharedCheck_404_ == 0)
{
v___x_377_ = v___x_370_;
v_isShared_378_ = v_isSharedCheck_404_;
goto v_resetjp_376_;
}
else
{
lean_inc(v_diag_375_);
lean_inc(v_postponed_374_);
lean_inc(v_zetaDeltaFVarIds_373_);
lean_inc(v_cache_372_);
lean_inc(v_mctx_371_);
lean_dec(v___x_370_);
v___x_377_ = lean_box(0);
v_isShared_378_ = v_isSharedCheck_404_;
goto v_resetjp_376_;
}
v_resetjp_376_:
{
lean_object* v_depth_379_; lean_object* v_levelAssignDepth_380_; lean_object* v_lmvarCounter_381_; lean_object* v_mvarCounter_382_; lean_object* v_lDecls_383_; lean_object* v_decls_384_; lean_object* v_userNames_385_; lean_object* v_lAssignment_386_; lean_object* v_eAssignment_387_; lean_object* v_dAssignment_388_; lean_object* v_instanceTypedMVars_389_; lean_object* v___x_391_; uint8_t v_isShared_392_; uint8_t v_isSharedCheck_403_; 
v_depth_379_ = lean_ctor_get(v_mctx_371_, 0);
v_levelAssignDepth_380_ = lean_ctor_get(v_mctx_371_, 1);
v_lmvarCounter_381_ = lean_ctor_get(v_mctx_371_, 2);
v_mvarCounter_382_ = lean_ctor_get(v_mctx_371_, 3);
v_lDecls_383_ = lean_ctor_get(v_mctx_371_, 4);
v_decls_384_ = lean_ctor_get(v_mctx_371_, 5);
v_userNames_385_ = lean_ctor_get(v_mctx_371_, 6);
v_lAssignment_386_ = lean_ctor_get(v_mctx_371_, 7);
v_eAssignment_387_ = lean_ctor_get(v_mctx_371_, 8);
v_dAssignment_388_ = lean_ctor_get(v_mctx_371_, 9);
v_instanceTypedMVars_389_ = lean_ctor_get(v_mctx_371_, 10);
v_isSharedCheck_403_ = !lean_is_exclusive(v_mctx_371_);
if (v_isSharedCheck_403_ == 0)
{
v___x_391_ = v_mctx_371_;
v_isShared_392_ = v_isSharedCheck_403_;
goto v_resetjp_390_;
}
else
{
lean_inc(v_instanceTypedMVars_389_);
lean_inc(v_dAssignment_388_);
lean_inc(v_eAssignment_387_);
lean_inc(v_lAssignment_386_);
lean_inc(v_userNames_385_);
lean_inc(v_decls_384_);
lean_inc(v_lDecls_383_);
lean_inc(v_mvarCounter_382_);
lean_inc(v_lmvarCounter_381_);
lean_inc(v_levelAssignDepth_380_);
lean_inc(v_depth_379_);
lean_dec(v_mctx_371_);
v___x_391_ = lean_box(0);
v_isShared_392_ = v_isSharedCheck_403_;
goto v_resetjp_390_;
}
v_resetjp_390_:
{
lean_object* v___x_393_; lean_object* v___x_394_; lean_object* v___x_396_; 
v___x_393_ = lean_box(0);
v___x_394_ = l_Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_substCore_spec__4_spec__5___redArg(v_eAssignment_387_, v_mvarId_366_, v_val_367_);
if (v_isShared_392_ == 0)
{
lean_ctor_set(v___x_391_, 8, v___x_394_);
v___x_396_ = v___x_391_;
goto v_reusejp_395_;
}
else
{
lean_object* v_reuseFailAlloc_402_; 
v_reuseFailAlloc_402_ = lean_alloc_ctor(0, 11, 0);
lean_ctor_set(v_reuseFailAlloc_402_, 0, v_depth_379_);
lean_ctor_set(v_reuseFailAlloc_402_, 1, v_levelAssignDepth_380_);
lean_ctor_set(v_reuseFailAlloc_402_, 2, v_lmvarCounter_381_);
lean_ctor_set(v_reuseFailAlloc_402_, 3, v_mvarCounter_382_);
lean_ctor_set(v_reuseFailAlloc_402_, 4, v_lDecls_383_);
lean_ctor_set(v_reuseFailAlloc_402_, 5, v_decls_384_);
lean_ctor_set(v_reuseFailAlloc_402_, 6, v_userNames_385_);
lean_ctor_set(v_reuseFailAlloc_402_, 7, v_lAssignment_386_);
lean_ctor_set(v_reuseFailAlloc_402_, 8, v___x_394_);
lean_ctor_set(v_reuseFailAlloc_402_, 9, v_dAssignment_388_);
lean_ctor_set(v_reuseFailAlloc_402_, 10, v_instanceTypedMVars_389_);
v___x_396_ = v_reuseFailAlloc_402_;
goto v_reusejp_395_;
}
v_reusejp_395_:
{
lean_object* v___x_398_; 
if (v_isShared_378_ == 0)
{
lean_ctor_set(v___x_377_, 0, v___x_396_);
v___x_398_ = v___x_377_;
goto v_reusejp_397_;
}
else
{
lean_object* v_reuseFailAlloc_401_; 
v_reuseFailAlloc_401_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_401_, 0, v___x_396_);
lean_ctor_set(v_reuseFailAlloc_401_, 1, v_cache_372_);
lean_ctor_set(v_reuseFailAlloc_401_, 2, v_zetaDeltaFVarIds_373_);
lean_ctor_set(v_reuseFailAlloc_401_, 3, v_postponed_374_);
lean_ctor_set(v_reuseFailAlloc_401_, 4, v_diag_375_);
v___x_398_ = v_reuseFailAlloc_401_;
goto v_reusejp_397_;
}
v_reusejp_397_:
{
lean_object* v___x_399_; uint8_t v_tag_400_; 
v___x_399_ = lean_st_ref_put(v___y_368_, v___x_398_);
v_tag_400_ = 0;
struct lean_results_1 _res = {v___x_393_, v_tag_400_};
return _res;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_assign___at___00Lean_Meta_substCore_spec__4___redArg___boxed(lean_object* v_mvarId_405_, lean_object* v_val_406_, lean_object* v___y_407_, lean_object* v___y_408_){
_start:
{
lean_object* v_res_409_; 
{
struct lean_results_1 _res = l_Lean_MVarId_assign___at___00Lean_Meta_substCore_spec__4___redArg(v_mvarId_405_, v_val_406_, v___y_407_);
v_res_409_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_409_, 0, _res.v0);
}
lean_dec(v___y_407_);
return v_res_409_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Nat_Control_0__Nat_foldM_loop___at___00Lean_Meta_substCore_spec__1___redArg(lean_object* v_fst_410_, lean_object* v_fst_411_, lean_object* v_n_412_, lean_object* v_i_413_, lean_object* v_a_414_){
_start:
{
lean_object* v_zero_416_; uint8_t v_isZero_417_; 
v_zero_416_ = lean_unsigned_to_nat(0u);
v_isZero_417_ = lean_nat_dec_eq(v_i_413_, v_zero_416_);
if (v_isZero_417_ == 1)
{
uint8_t v_tag_418_; 
lean_dec(v_i_413_);
v_tag_418_ = 0;
struct lean_results_1 _res = {v_a_414_, v_tag_418_};
return _res;
}
else
{
lean_object* v___x_419_; lean_object* v___x_420_; lean_object* v_one_421_; lean_object* v_n_422_; lean_object* v___x_423_; lean_object* v___x_424_; lean_object* v___x_425_; lean_object* v___x_426_; lean_object* v___x_427_; lean_object* v___x_428_; lean_object* v___x_429_; 
v___x_419_ = lean_unsigned_to_nat(2u);
v___x_420_ = lean_box(0);
v_one_421_ = lean_unsigned_to_nat(1u);
v_n_422_ = lean_nat_sub(v_i_413_, v_one_421_);
lean_dec(v_i_413_);
v___x_423_ = lean_nat_sub(v_n_412_, v_n_422_);
v___x_424_ = lean_nat_sub(v___x_423_, v_one_421_);
lean_dec(v___x_423_);
v___x_425_ = lean_nat_add(v___x_424_, v___x_419_);
v___x_426_ = lean_array_get_borrowed(v___x_420_, v_fst_410_, v___x_425_);
lean_dec(v___x_425_);
v___x_427_ = lean_array_fget_borrowed(v_fst_411_, v___x_424_);
lean_dec(v___x_424_);
lean_inc(v___x_427_);
v___x_428_ = l_Lean_mkFVar(v___x_427_);
lean_inc(v___x_426_);
v___x_429_ = l_Lean_Meta_FVarSubst_insert(v_a_414_, v___x_426_, v___x_428_);
v_i_413_ = v_n_422_;
v_a_414_ = v___x_429_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Nat_Control_0__Nat_foldM_loop___at___00Lean_Meta_substCore_spec__1___redArg___boxed(lean_object* v_fst_432_, lean_object* v_fst_433_, lean_object* v_n_434_, lean_object* v_i_435_, lean_object* v_a_436_, lean_object* v___y_437_){
_start:
{
lean_object* v_res_438_; 
{
struct lean_results_1 _res = l___private_Init_Data_Nat_Control_0__Nat_foldM_loop___at___00Lean_Meta_substCore_spec__1___redArg(v_fst_432_, v_fst_433_, v_n_434_, v_i_435_, v_a_436_);
v_res_438_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_438_, 0, _res.v0);
}
lean_dec(v_n_434_);
lean_dec_ref(v_fst_433_);
lean_dec_ref(v_fst_432_);
return v_res_438_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00Lean_Meta_substCore_spec__5_spec__7___redArg___lam__0(lean_object* v_k_439_, lean_object* v_b_440_, lean_object* v___y_441_, lean_object* v___y_442_, lean_object* v___y_443_, lean_object* v___y_444_){
_start:
{
lean_object* v___x_446_; 
lean_inc(v___y_444_);
lean_inc_ref(v___y_443_);
lean_inc(v___y_442_);
lean_inc_ref(v___y_441_);
v___x_446_ = lean_apply_6(v_k_439_, v_b_440_, v___y_441_, v___y_442_, v___y_443_, v___y_444_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_446_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_446_);
lean_dec_ref(v___x_446_);
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00Lean_Meta_substCore_spec__5_spec__7___redArg___lam__0___boxed(lean_object* v_k_447_, lean_object* v_b_448_, lean_object* v___y_449_, lean_object* v___y_450_, lean_object* v___y_451_, lean_object* v___y_452_, lean_object* v___y_453_){
_start:
{
lean_object* v_res_454_; 
{
struct lean_results_1 _res = l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00Lean_Meta_substCore_spec__5_spec__7___redArg___lam__0(v_k_447_, v_b_448_, v___y_449_, v___y_450_, v___y_451_, v___y_452_);
v_res_454_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_454_, 0, _res.v0);
}
lean_dec(v___y_452_);
lean_dec_ref(v___y_451_);
lean_dec(v___y_450_);
lean_dec_ref(v___y_449_);
return v_res_454_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00Lean_Meta_substCore_spec__5_spec__7___redArg(lean_object* v_name_455_, uint8_t v_bi_456_, lean_object* v_type_457_, lean_object* v_k_458_, uint8_t v_kind_459_, lean_object* v___y_460_, lean_object* v___y_461_, lean_object* v___y_462_, lean_object* v___y_463_){
_start:
{
lean_object* v___f_465_; lean_object* v___y_466_; uint8_t v___y_467_; 
v___f_465_ = lean_alloc_closure((void*)(l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00Lean_Meta_substCore_spec__5_spec__7___redArg___lam__0___boxed), 7, 1);
lean_closure_set(v___f_465_, 0, v_k_458_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalDeclImp(lean_box(0), v_name_455_, v_bi_456_, v_type_457_, v___f_465_, v_kind_459_, v___y_460_, v___y_461_, v___y_462_, v___y_463_);
v___y_466_ = _res.v0;
v___y_467_ = _res.v1;
}
if (v___y_467_ == 0)
{
uint8_t v_tag_468_; 
v_tag_468_ = 0;
struct lean_results_1 _res = {v___y_466_, v_tag_468_};
return _res;
}
else
{
uint8_t v_tag_469_; 
v_tag_469_ = 1;
struct lean_results_1 _res = {v___y_466_, v_tag_469_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00Lean_Meta_substCore_spec__5_spec__7___redArg___boxed(lean_object* v_name_470_, lean_object* v_bi_471_, lean_object* v_type_472_, lean_object* v_k_473_, lean_object* v_kind_474_, lean_object* v___y_475_, lean_object* v___y_476_, lean_object* v___y_477_, lean_object* v___y_478_, lean_object* v___y_479_){
_start:
{
uint8_t v_bi_boxed_480_; uint8_t v_kind_boxed_481_; lean_object* v_res_482_; 
v_bi_boxed_480_ = lean_unbox(v_bi_471_);
v_kind_boxed_481_ = lean_unbox(v_kind_474_);
{
struct lean_results_1 _res = l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00Lean_Meta_substCore_spec__5_spec__7___redArg(v_name_470_, v_bi_boxed_480_, v_type_472_, v_k_473_, v_kind_boxed_481_, v___y_475_, v___y_476_, v___y_477_, v___y_478_);
v_res_482_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_482_, 0, _res.v0);
}
lean_dec(v___y_478_);
lean_dec_ref(v___y_477_);
lean_dec(v___y_476_);
lean_dec_ref(v___y_475_);
return v_res_482_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDeclD___at___00Lean_Meta_substCore_spec__5___redArg(lean_object* v_name_483_, lean_object* v_type_484_, lean_object* v_k_485_, lean_object* v___y_486_, lean_object* v___y_487_, lean_object* v___y_488_, lean_object* v___y_489_){
_start:
{
uint8_t v___x_491_; uint8_t v___x_492_; 
v___x_491_ = 0;
v___x_492_ = 0;
return l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00Lean_Meta_substCore_spec__5_spec__7___redArg(v_name_483_, v___x_491_, v_type_484_, v_k_485_, v___x_492_, v___y_486_, v___y_487_, v___y_488_, v___y_489_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDeclD___at___00Lean_Meta_substCore_spec__5___redArg___boxed(lean_object* v_name_495_, lean_object* v_type_496_, lean_object* v_k_497_, lean_object* v___y_498_, lean_object* v___y_499_, lean_object* v___y_500_, lean_object* v___y_501_, lean_object* v___y_502_){
_start:
{
lean_object* v_res_503_; 
{
struct lean_results_1 _res = l_Lean_Meta_withLocalDeclD___at___00Lean_Meta_substCore_spec__5___redArg(v_name_495_, v_type_496_, v_k_497_, v___y_498_, v___y_499_, v___y_500_, v___y_501_);
v_res_503_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_503_, 0, _res.v0);
}
lean_dec(v___y_501_);
lean_dec_ref(v___y_500_);
lean_dec(v___y_499_);
lean_dec_ref(v___y_498_);
return v_res_503_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_addMessageContextFull___at___00Lean_addTrace___at___00Lean_Meta_substCore_spec__2_spec__2(lean_object* v_msgData_504_, lean_object* v___y_505_, lean_object* v___y_506_, lean_object* v___y_507_, lean_object* v___y_508_){
_start:
{
lean_object* v___x_510_; lean_object* v_env_511_; uint8_t v___x_512_; lean_object* v_env_513_; lean_object* v___x_514_; lean_object* v_toCold_515_; lean_object* v_mctx_516_; lean_object* v_lctx_517_; lean_object* v_options_518_; lean_object* v___x_519_; lean_object* v___x_520_; uint8_t v_tag_521_; 
v___x_510_ = lean_st_ref_get(v___y_508_);
v_env_511_ = lean_ctor_get(v___x_510_, 0);
lean_inc_ref(v_env_511_);
lean_dec(v___x_510_);
v___x_512_ = 0;
v_env_513_ = l_Lean_Environment_setRecordingDeps(v_env_511_, v___x_512_);
v___x_514_ = lean_st_ref_get(v___y_506_);
v_toCold_515_ = lean_ctor_get(v___y_507_, 0);
v_mctx_516_ = lean_ctor_get(v___x_514_, 0);
lean_inc_ref(v_mctx_516_);
lean_dec(v___x_514_);
v_lctx_517_ = lean_ctor_get(v___y_505_, 2);
v_options_518_ = lean_ctor_get(v_toCold_515_, 2);
lean_inc_ref(v_options_518_);
lean_inc_ref(v_lctx_517_);
v___x_519_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_519_, 0, v_env_513_);
lean_ctor_set(v___x_519_, 1, v_mctx_516_);
lean_ctor_set(v___x_519_, 2, v_lctx_517_);
lean_ctor_set(v___x_519_, 3, v_options_518_);
v___x_520_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_520_, 0, v___x_519_);
lean_ctor_set(v___x_520_, 1, v_msgData_504_);
v_tag_521_ = 0;
struct lean_results_1 _res = {v___x_520_, v_tag_521_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_addTrace___at___00Lean_Meta_substCore_spec__2_spec__2___boxed(lean_object* v_msgData_522_, lean_object* v___y_523_, lean_object* v___y_524_, lean_object* v___y_525_, lean_object* v___y_526_, lean_object* v___y_527_){
_start:
{
lean_object* v_res_528_; 
{
struct lean_results_1 _res = l_Lean_addMessageContextFull___at___00Lean_addTrace___at___00Lean_Meta_substCore_spec__2_spec__2(v_msgData_522_, v___y_523_, v___y_524_, v___y_525_, v___y_526_);
v_res_528_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_528_, 0, _res.v0);
}
lean_dec(v___y_526_);
lean_dec_ref(v___y_525_);
lean_dec(v___y_524_);
lean_dec_ref(v___y_523_);
return v_res_528_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_addTrace___at___00Lean_Meta_substCore_spec__2(lean_object* v_cls_532_, lean_object* v_msg_533_, lean_object* v___y_534_, lean_object* v___y_535_, lean_object* v___y_536_, lean_object* v___y_537_){
_start:
{
lean_object* v_ref_539_; lean_object* v___y_540_; uint8_t v___y_541_; lean_object* v___x_542_; lean_object* v_traceState_543_; lean_object* v_env_544_; lean_object* v_nextMacroScope_545_; lean_object* v_ngen_546_; lean_object* v_auxDeclNGen_547_; lean_object* v_cache_548_; lean_object* v_recordedDeps_549_; lean_object* v_messages_550_; lean_object* v_infoState_551_; lean_object* v_snapshotTasks_552_; lean_object* v___x_554_; uint8_t v_isShared_555_; uint8_t v_isSharedCheck_580_; 
v_ref_539_ = lean_ctor_get(v___y_536_, 2);
{
struct lean_results_1 _res = l_Lean_addMessageContextFull___at___00Lean_addTrace___at___00Lean_Meta_substCore_spec__2_spec__2(v_msg_533_, v___y_534_, v___y_535_, v___y_536_, v___y_537_);
v___y_540_ = _res.v0;
v___y_541_ = _res.v1;
}
v___x_542_ = lean_st_ref_take(v___y_537_);
v_traceState_543_ = lean_ctor_get(v___x_542_, 4);
v_env_544_ = lean_ctor_get(v___x_542_, 0);
v_nextMacroScope_545_ = lean_ctor_get(v___x_542_, 1);
v_ngen_546_ = lean_ctor_get(v___x_542_, 2);
v_auxDeclNGen_547_ = lean_ctor_get(v___x_542_, 3);
v_cache_548_ = lean_ctor_get(v___x_542_, 5);
v_recordedDeps_549_ = lean_ctor_get(v___x_542_, 6);
v_messages_550_ = lean_ctor_get(v___x_542_, 7);
v_infoState_551_ = lean_ctor_get(v___x_542_, 8);
v_snapshotTasks_552_ = lean_ctor_get(v___x_542_, 9);
v_isSharedCheck_580_ = !lean_is_exclusive(v___x_542_);
if (v_isSharedCheck_580_ == 0)
{
v___x_554_ = v___x_542_;
v_isShared_555_ = v_isSharedCheck_580_;
goto v_resetjp_553_;
}
else
{
lean_inc(v_snapshotTasks_552_);
lean_inc(v_infoState_551_);
lean_inc(v_messages_550_);
lean_inc(v_recordedDeps_549_);
lean_inc(v_cache_548_);
lean_inc(v_traceState_543_);
lean_inc(v_auxDeclNGen_547_);
lean_inc(v_ngen_546_);
lean_inc(v_nextMacroScope_545_);
lean_inc(v_env_544_);
lean_dec(v___x_542_);
v___x_554_ = lean_box(0);
v_isShared_555_ = v_isSharedCheck_580_;
goto v_resetjp_553_;
}
v_resetjp_553_:
{
uint64_t v_tid_556_; lean_object* v_traces_557_; lean_object* v___x_559_; uint8_t v_isShared_560_; uint8_t v_isSharedCheck_579_; 
v_tid_556_ = lean_ctor_get_uint64(v_traceState_543_, sizeof(void*)*1);
v_traces_557_ = lean_ctor_get(v_traceState_543_, 0);
v_isSharedCheck_579_ = !lean_is_exclusive(v_traceState_543_);
if (v_isSharedCheck_579_ == 0)
{
v___x_559_ = v_traceState_543_;
v_isShared_560_ = v_isSharedCheck_579_;
goto v_resetjp_558_;
}
else
{
lean_inc(v_traces_557_);
lean_dec(v_traceState_543_);
v___x_559_ = lean_box(0);
v_isShared_560_ = v_isSharedCheck_579_;
goto v_resetjp_558_;
}
v_resetjp_558_:
{
lean_object* v___x_561_; lean_object* v___x_562_; double v___x_563_; uint8_t v___x_564_; lean_object* v___x_565_; lean_object* v___x_566_; lean_object* v___x_567_; lean_object* v___x_568_; lean_object* v___x_569_; lean_object* v___x_570_; lean_object* v___x_572_; 
v___x_561_ = lean_box(0);
v___x_562_ = lean_box(0);
v___x_563_ = lean_float_of_bits(0ULL);
v___x_564_ = 0;
v___x_565_ = ((lean_object*)(l_Lean_addTrace___at___00Lean_Meta_substCore_spec__2___closed__0));
v___x_566_ = lean_alloc_ctor(0, 3, 17);
lean_ctor_set(v___x_566_, 0, v_cls_532_);
lean_ctor_set(v___x_566_, 1, v___x_562_);
lean_ctor_set(v___x_566_, 2, v___x_565_);
lean_ctor_set_float(v___x_566_, sizeof(void*)*3, v___x_563_);
lean_ctor_set_float(v___x_566_, sizeof(void*)*3 + 8, v___x_563_);
lean_ctor_set_uint8(v___x_566_, sizeof(void*)*3 + 16, v___x_564_);
v___x_567_ = ((lean_object*)(l_Lean_addTrace___at___00Lean_Meta_substCore_spec__2___closed__1));
v___x_568_ = lean_alloc_ctor(10, 3, 0);
lean_ctor_set(v___x_568_, 0, v___x_566_);
lean_ctor_set(v___x_568_, 1, v___y_540_);
lean_ctor_set(v___x_568_, 2, v___x_567_);
lean_inc(v_ref_539_);
v___x_569_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_569_, 0, v_ref_539_);
lean_ctor_set(v___x_569_, 1, v___x_568_);
v___x_570_ = l_Lean_PersistentArray_push___redArg(v_traces_557_, v___x_569_);
if (v_isShared_560_ == 0)
{
lean_ctor_set(v___x_559_, 0, v___x_570_);
v___x_572_ = v___x_559_;
goto v_reusejp_571_;
}
else
{
lean_object* v_reuseFailAlloc_578_; 
v_reuseFailAlloc_578_ = lean_alloc_ctor(0, 1, 8);
lean_ctor_set(v_reuseFailAlloc_578_, 0, v___x_570_);
lean_ctor_set_uint64(v_reuseFailAlloc_578_, sizeof(void*)*1, v_tid_556_);
v___x_572_ = v_reuseFailAlloc_578_;
goto v_reusejp_571_;
}
v_reusejp_571_:
{
lean_object* v___x_574_; 
if (v_isShared_555_ == 0)
{
lean_ctor_set(v___x_554_, 4, v___x_572_);
v___x_574_ = v___x_554_;
goto v_reusejp_573_;
}
else
{
lean_object* v_reuseFailAlloc_577_; 
v_reuseFailAlloc_577_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_577_, 0, v_env_544_);
lean_ctor_set(v_reuseFailAlloc_577_, 1, v_nextMacroScope_545_);
lean_ctor_set(v_reuseFailAlloc_577_, 2, v_ngen_546_);
lean_ctor_set(v_reuseFailAlloc_577_, 3, v_auxDeclNGen_547_);
lean_ctor_set(v_reuseFailAlloc_577_, 4, v___x_572_);
lean_ctor_set(v_reuseFailAlloc_577_, 5, v_cache_548_);
lean_ctor_set(v_reuseFailAlloc_577_, 6, v_recordedDeps_549_);
lean_ctor_set(v_reuseFailAlloc_577_, 7, v_messages_550_);
lean_ctor_set(v_reuseFailAlloc_577_, 8, v_infoState_551_);
lean_ctor_set(v_reuseFailAlloc_577_, 9, v_snapshotTasks_552_);
v___x_574_ = v_reuseFailAlloc_577_;
goto v_reusejp_573_;
}
v_reusejp_573_:
{
lean_object* v___x_575_; uint8_t v_tag_576_; 
v___x_575_ = lean_st_ref_put(v___y_537_, v___x_574_);
v_tag_576_ = 0;
struct lean_results_1 _res = {v___x_561_, v_tag_576_};
return _res;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00Lean_Meta_substCore_spec__2___boxed(lean_object* v_cls_581_, lean_object* v_msg_582_, lean_object* v___y_583_, lean_object* v___y_584_, lean_object* v___y_585_, lean_object* v___y_586_, lean_object* v___y_587_){
_start:
{
lean_object* v_res_588_; 
{
struct lean_results_1 _res = l_Lean_addTrace___at___00Lean_Meta_substCore_spec__2(v_cls_581_, v_msg_582_, v___y_583_, v___y_584_, v___y_585_, v___y_586_);
v_res_588_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_588_, 0, _res.v0);
}
lean_dec(v___y_586_);
lean_dec_ref(v___y_585_);
lean_dec(v___y_584_);
lean_dec_ref(v___y_583_);
return v_res_588_;
}
}
static lean_object* _init_l_Lean_Meta_substCore___lam__1___closed__3(void){
_start:
{
lean_object* v___x_593_; lean_object* v___x_594_; 
v___x_593_ = ((lean_object*)(l_Lean_Meta_substCore___lam__1___closed__2));
v___x_594_ = l_Lean_stringToMessageData(v___x_593_);
return v___x_594_;
}
}
static lean_object* _init_l_Lean_Meta_substCore___lam__1___closed__5(void){
_start:
{
lean_object* v___x_596_; lean_object* v___x_597_; 
v___x_596_ = ((lean_object*)(l_Lean_Meta_substCore___lam__1___closed__4));
v___x_597_ = l_Lean_stringToMessageData(v___x_596_);
return v___x_597_;
}
}
static lean_object* _init_l_Lean_Meta_substCore___lam__1___closed__11(void){
_start:
{
lean_object* v___x_604_; lean_object* v___x_605_; lean_object* v___x_606_; lean_object* v___x_607_; lean_object* v___x_608_; lean_object* v___x_609_; 
v___x_604_ = ((lean_object*)(l_Lean_Meta_substCore___lam__1___closed__10));
v___x_605_ = lean_unsigned_to_nat(22u);
v___x_606_ = lean_unsigned_to_nat(64u);
v___x_607_ = ((lean_object*)(l_Lean_Meta_substCore___lam__1___closed__9));
v___x_608_ = ((lean_object*)(l_Lean_Meta_substCore___lam__1___closed__8));
v___x_609_ = l_mkPanicMessageWithDecl(v___x_608_, v___x_607_, v___x_606_, v___x_605_, v___x_604_);
return v___x_609_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_substCore___lam__1(lean_object* v_fvarId_610_, lean_object* v_hFVarId_611_, lean_object* v___x_612_, lean_object* v_fst_613_, lean_object* v_fvarSubst_614_, uint8_t v_clearH_615_, lean_object* v___x_616_, lean_object* v___x_617_, lean_object* v___x_618_, uint8_t v_skip_619_, uint8_t v___x_620_, lean_object* v___x_621_, lean_object* v_snd_622_, lean_object* v___x_623_, lean_object* v___x_624_, lean_object* v_a_625_, uint8_t v_symm_626_, uint8_t v___x_627_, lean_object* v___x_628_, lean_object* v___y_629_, lean_object* v___y_630_, lean_object* v___y_631_, lean_object* v___y_632_){
_start:
{
lean_object* v___y_635_; lean_object* v___y_636_; lean_object* v___y_637_; lean_object* v___y_643_; lean_object* v___y_644_; lean_object* v___y_645_; lean_object* v___y_650_; lean_object* v_mvarId_651_; lean_object* v___y_652_; lean_object* v___y_653_; lean_object* v___y_654_; lean_object* v___y_655_; lean_object* v___y_691_; lean_object* v___y_692_; lean_object* v_newVal_693_; lean_object* v___y_694_; lean_object* v___y_695_; lean_object* v___y_696_; lean_object* v___y_697_; lean_object* v___y_708_; lean_object* v___y_709_; uint8_t v___y_710_; lean_object* v___y_711_; lean_object* v_major_712_; lean_object* v___y_713_; lean_object* v___y_714_; lean_object* v___y_715_; lean_object* v___y_716_; uint8_t v___y_727_; lean_object* v___y_728_; lean_object* v_motive_729_; lean_object* v_newType_730_; lean_object* v___y_734_; uint8_t v___y_735_; 
lean_inc(v_snd_622_);
{
struct lean_results_1 _res = l_Lean_MVarId_getDecl(v_snd_622_, v___y_629_, v___y_630_, v___y_631_, v___y_632_);
v___y_734_ = _res.v0;
v___y_735_ = _res.v1;
}
if (v___y_735_ == 0)
{
lean_object* v_type_736_; lean_object* v___x_737_; lean_object* v___x_738_; lean_object* v___f_739_; lean_object* v___y_740_; uint8_t v___y_741_; 
v_type_736_ = lean_ctor_get(v___y_734_, 2);
lean_inc_ref_n(v_type_736_, 2);
lean_dec(v___y_734_);
v___x_737_ = lean_box(v___x_627_);
v___x_738_ = lean_box(v___x_620_);
lean_inc_ref(v___x_616_);
lean_inc(v___x_617_);
lean_inc_ref(v___x_612_);
v___f_739_ = lean_alloc_closure((void*)(l_Lean_Meta_substCore___lam__0___boxed), 12, 6);
lean_closure_set(v___f_739_, 0, v_type_736_);
lean_closure_set(v___f_739_, 1, v___x_612_);
lean_closure_set(v___f_739_, 2, v___x_617_);
lean_closure_set(v___f_739_, 3, v___x_616_);
lean_closure_set(v___f_739_, 4, v___x_737_);
lean_closure_set(v___f_739_, 5, v___x_738_);
lean_inc(v___x_623_);
{
struct lean_results_1 _res = l_Lean_FVarId_getDecl___redArg(v___x_623_, v___y_629_, v___y_631_, v___y_632_);
v___y_740_ = _res.v0;
v___y_741_ = _res.v1;
}
if (v___y_741_ == 0)
{
lean_object* v___x_742_; lean_object* v___y_743_; uint8_t v___y_744_; 
v___x_742_ = l_Lean_LocalDecl_type(v___y_740_);
lean_dec(v___y_740_);
{
struct lean_results_1 _res = l_Lean_Meta_matchEq_x3f(v___x_742_, v___y_629_, v___y_630_, v___y_631_, v___y_632_);
v___y_743_ = _res.v0;
v___y_744_ = _res.v1;
}
if (v___y_744_ == 0)
{
lean_object* v___y_746_; 
if (!lean_is_scalar(v___y_743_))
{
lean_object* v_val_784_; lean_object* v_snd_785_; 
v_val_784_ = lean_ctor_get(v___y_743_, 0);
lean_inc(v_val_784_);
lean_dec_ref_known(v___y_743_, 1);
v_snd_785_ = lean_ctor_get(v_val_784_, 1);
lean_inc(v_snd_785_);
lean_dec(v_val_784_);
if (v_symm_626_ == 0)
{
lean_object* v_snd_786_; 
v_snd_786_ = lean_ctor_get(v_snd_785_, 1);
lean_inc(v_snd_786_);
lean_dec(v_snd_785_);
v___y_746_ = v_snd_786_;
goto v___jp_745_;
}
else
{
lean_object* v_fst_787_; 
v_fst_787_ = lean_ctor_get(v_snd_785_, 0);
lean_inc(v_fst_787_);
lean_dec(v_snd_785_);
v___y_746_ = v_fst_787_;
goto v___jp_745_;
}
}
else
{
lean_object* v___x_781_; 
lean_dec_ref(v___f_739_);
lean_dec_ref(v_type_736_);
lean_dec(v_a_625_);
lean_dec(v___x_624_);
lean_dec(v___x_623_);
lean_dec(v_snd_622_);
lean_dec(v___x_621_);
lean_dec(v___x_618_);
lean_dec(v___x_617_);
lean_dec_ref(v___x_616_);
lean_dec(v_fvarSubst_614_);
lean_dec_ref(v___x_612_);
lean_dec(v_hFVarId_611_);
lean_dec(v_fvarId_610_);
v___x_781_ = lean_obj_once(&l_Lean_Meta_substCore___lam__1___closed__11, &l_Lean_Meta_substCore___lam__1___closed__11_once, _init_l_Lean_Meta_substCore___lam__1___closed__11);
return l_panic___at___00Lean_Meta_substCore_spec__6(v___x_781_, v___y_629_, v___y_630_, v___y_631_, v___y_632_);
}
v___jp_745_:
{
lean_object* v___y_747_; uint8_t v___y_748_; lean_object* v___y_749_; uint8_t v___y_750_; uint8_t v___x_751_; 
{
struct lean_results_1 _res = l_Lean_instantiateMVars___at___00Lean_Meta_substCore_spec__0___redArg(v___y_746_, v___y_630_);
v___y_747_ = _res.v0;
v___y_748_ = _res.v1;
}
lean_inc(v___x_623_);
lean_inc_ref(v_type_736_);
{
struct lean_results_1 _res = l_Lean_exprDependsOn___at___00Lean_Meta_substCore_spec__3___redArg(v_type_736_, v___x_623_, v___y_630_);
v___y_749_ = _res.v0;
v___y_750_ = _res.v1;
}
v___x_751_ = lean_unbox(v___y_749_);
if (v___x_751_ == 0)
{
lean_object* v___x_752_; lean_object* v___x_753_; uint8_t v___x_754_; lean_object* v___y_755_; uint8_t v___y_756_; 
lean_dec_ref(v___f_739_);
v___x_752_ = lean_mk_empty_array_with_capacity(v___x_628_);
lean_inc_ref(v___x_616_);
v___x_753_ = lean_array_push(v___x_752_, v___x_616_);
v___x_754_ = 1;
lean_inc_ref(v_type_736_);
{
struct lean_results_1 _res = l_Lean_Meta_mkLambdaFVars(v___x_753_, v_type_736_, v___x_627_, v___x_620_, v___x_627_, v___x_620_, v___x_754_, v___y_629_, v___y_630_, v___y_631_, v___y_632_);
v___y_755_ = _res.v0;
v___y_756_ = _res.v1;
}
lean_dec_ref(v___x_753_);
if (v___y_756_ == 0)
{
lean_object* v___x_757_; uint8_t v___x_758_; 
lean_inc_ref(v___x_616_);
v___x_757_ = l_Lean_Expr_replaceFVar(v_type_736_, v___x_616_, v___y_747_);
lean_dec_ref(v_type_736_);
v___x_758_ = lean_unbox(v___y_749_);
lean_dec(v___y_749_);
v___y_727_ = v___x_758_;
v___y_728_ = v___y_747_;
v_motive_729_ = v___y_755_;
v_newType_730_ = v___x_757_;
goto v___jp_726_;
}
else
{
uint8_t v_tag_759_; 
lean_dec(v___y_749_);
lean_dec(v___y_747_);
lean_dec_ref(v_type_736_);
lean_dec(v_a_625_);
lean_dec(v___x_624_);
lean_dec(v___x_623_);
lean_dec(v_snd_622_);
lean_dec(v___x_621_);
lean_dec(v___x_618_);
lean_dec(v___x_617_);
lean_dec_ref(v___x_616_);
lean_dec(v_fvarSubst_614_);
lean_dec_ref(v___x_612_);
lean_dec(v_hFVarId_611_);
lean_dec(v_fvarId_610_);
v_tag_759_ = 1;
struct lean_results_1 _res = {v___y_755_, v_tag_759_};
return _res;
}
}
else
{
lean_object* v___x_760_; lean_object* v___y_761_; uint8_t v___y_762_; 
lean_inc_ref(v___x_616_);
v___x_760_ = l_Lean_Expr_replaceFVar(v_type_736_, v___x_616_, v___y_747_);
lean_inc(v___y_747_);
{
struct lean_results_1 _res = l_Lean_Meta_mkEqRefl(v___y_747_, v___y_629_, v___y_630_, v___y_631_, v___y_632_);
v___y_761_ = _res.v0;
v___y_762_ = _res.v1;
}
if (v___y_762_ == 0)
{
lean_object* v___x_763_; 
lean_inc_ref(v___x_612_);
v___x_763_ = l_Lean_Expr_replaceFVar(v___x_760_, v___x_612_, v___y_761_);
lean_dec(v___y_761_);
lean_dec_ref(v___x_760_);
if (v_symm_626_ == 0)
{
lean_object* v___y_764_; uint8_t v___y_765_; 
lean_dec_ref(v_type_736_);
lean_inc_ref(v___x_616_);
lean_inc(v___y_747_);
{
struct lean_results_1 _res = l_Lean_Meta_mkEq(v___y_747_, v___x_616_, v___y_629_, v___y_630_, v___y_631_, v___y_632_);
v___y_764_ = _res.v0;
v___y_765_ = _res.v1;
}
if (v___y_765_ == 0)
{
lean_object* v___x_766_; lean_object* v___y_767_; uint8_t v___y_768_; 
v___x_766_ = ((lean_object*)(l_Lean_Meta_substCore___lam__1___closed__7));
{
struct lean_results_1 _res = l_Lean_Meta_withLocalDeclD___at___00Lean_Meta_substCore_spec__5___redArg(v___x_766_, v___y_764_, v___f_739_, v___y_629_, v___y_630_, v___y_631_, v___y_632_);
v___y_767_ = _res.v0;
v___y_768_ = _res.v1;
}
if (v___y_768_ == 0)
{
uint8_t v___x_769_; 
v___x_769_ = lean_unbox(v___y_749_);
lean_dec(v___y_749_);
v___y_727_ = v___x_769_;
v___y_728_ = v___y_747_;
v_motive_729_ = v___y_767_;
v_newType_730_ = v___x_763_;
goto v___jp_726_;
}
else
{
uint8_t v_tag_770_; 
lean_dec_ref(v___x_763_);
lean_dec(v___y_749_);
lean_dec(v___y_747_);
lean_dec(v_a_625_);
lean_dec(v___x_624_);
lean_dec(v___x_623_);
lean_dec(v_snd_622_);
lean_dec(v___x_621_);
lean_dec(v___x_618_);
lean_dec(v___x_617_);
lean_dec_ref(v___x_616_);
lean_dec(v_fvarSubst_614_);
lean_dec_ref(v___x_612_);
lean_dec(v_hFVarId_611_);
lean_dec(v_fvarId_610_);
v_tag_770_ = 1;
struct lean_results_1 _res = {v___y_767_, v_tag_770_};
return _res;
}
}
else
{
uint8_t v_tag_771_; 
lean_dec_ref(v___x_763_);
lean_dec(v___y_749_);
lean_dec(v___y_747_);
lean_dec_ref(v___f_739_);
lean_dec(v_a_625_);
lean_dec(v___x_624_);
lean_dec(v___x_623_);
lean_dec(v_snd_622_);
lean_dec(v___x_621_);
lean_dec(v___x_618_);
lean_dec(v___x_617_);
lean_dec_ref(v___x_616_);
lean_dec(v_fvarSubst_614_);
lean_dec_ref(v___x_612_);
lean_dec(v_hFVarId_611_);
lean_dec(v_fvarId_610_);
v_tag_771_ = 1;
struct lean_results_1 _res = {v___y_764_, v_tag_771_};
return _res;
}
}
else
{
lean_object* v___x_772_; lean_object* v___x_773_; lean_object* v___x_774_; uint8_t v___x_775_; lean_object* v___y_776_; uint8_t v___y_777_; 
lean_dec_ref(v___f_739_);
v___x_772_ = lean_mk_empty_array_with_capacity(v___x_617_);
lean_inc_ref(v___x_616_);
v___x_773_ = lean_array_push(v___x_772_, v___x_616_);
lean_inc_ref(v___x_612_);
v___x_774_ = lean_array_push(v___x_773_, v___x_612_);
v___x_775_ = 1;
{
struct lean_results_1 _res = l_Lean_Meta_mkLambdaFVars(v___x_774_, v_type_736_, v___x_627_, v___x_620_, v___x_627_, v___x_620_, v___x_775_, v___y_629_, v___y_630_, v___y_631_, v___y_632_);
v___y_776_ = _res.v0;
v___y_777_ = _res.v1;
}
lean_dec_ref(v___x_774_);
if (v___y_777_ == 0)
{
uint8_t v___x_778_; 
v___x_778_ = lean_unbox(v___y_749_);
lean_dec(v___y_749_);
v___y_727_ = v___x_778_;
v___y_728_ = v___y_747_;
v_motive_729_ = v___y_776_;
v_newType_730_ = v___x_763_;
goto v___jp_726_;
}
else
{
uint8_t v_tag_779_; 
lean_dec_ref(v___x_763_);
lean_dec(v___y_749_);
lean_dec(v___y_747_);
lean_dec(v_a_625_);
lean_dec(v___x_624_);
lean_dec(v___x_623_);
lean_dec(v_snd_622_);
lean_dec(v___x_621_);
lean_dec(v___x_618_);
lean_dec(v___x_617_);
lean_dec_ref(v___x_616_);
lean_dec(v_fvarSubst_614_);
lean_dec_ref(v___x_612_);
lean_dec(v_hFVarId_611_);
lean_dec(v_fvarId_610_);
v_tag_779_ = 1;
struct lean_results_1 _res = {v___y_776_, v_tag_779_};
return _res;
}
}
}
else
{
uint8_t v_tag_780_; 
lean_dec_ref(v___x_760_);
lean_dec(v___y_749_);
lean_dec(v___y_747_);
lean_dec_ref(v___f_739_);
lean_dec_ref(v_type_736_);
lean_dec(v_a_625_);
lean_dec(v___x_624_);
lean_dec(v___x_623_);
lean_dec(v_snd_622_);
lean_dec(v___x_621_);
lean_dec(v___x_618_);
lean_dec(v___x_617_);
lean_dec_ref(v___x_616_);
lean_dec(v_fvarSubst_614_);
lean_dec_ref(v___x_612_);
lean_dec(v_hFVarId_611_);
lean_dec(v_fvarId_610_);
v_tag_780_ = 1;
struct lean_results_1 _res = {v___y_761_, v_tag_780_};
return _res;
}
}
}
}
else
{
uint8_t v_tag_788_; 
lean_dec_ref(v___f_739_);
lean_dec_ref(v_type_736_);
lean_dec(v_a_625_);
lean_dec(v___x_624_);
lean_dec(v___x_623_);
lean_dec(v_snd_622_);
lean_dec(v___x_621_);
lean_dec(v___x_618_);
lean_dec(v___x_617_);
lean_dec_ref(v___x_616_);
lean_dec(v_fvarSubst_614_);
lean_dec_ref(v___x_612_);
lean_dec(v_hFVarId_611_);
lean_dec(v_fvarId_610_);
v_tag_788_ = 1;
struct lean_results_1 _res = {v___y_743_, v_tag_788_};
return _res;
}
}
else
{
uint8_t v_tag_789_; 
lean_dec_ref(v___f_739_);
lean_dec_ref(v_type_736_);
lean_dec(v_a_625_);
lean_dec(v___x_624_);
lean_dec(v___x_623_);
lean_dec(v_snd_622_);
lean_dec(v___x_621_);
lean_dec(v___x_618_);
lean_dec(v___x_617_);
lean_dec_ref(v___x_616_);
lean_dec(v_fvarSubst_614_);
lean_dec_ref(v___x_612_);
lean_dec(v_hFVarId_611_);
lean_dec(v_fvarId_610_);
v_tag_789_ = 1;
struct lean_results_1 _res = {v___y_740_, v_tag_789_};
return _res;
}
}
else
{
uint8_t v_tag_790_; 
lean_dec(v_a_625_);
lean_dec(v___x_624_);
lean_dec(v___x_623_);
lean_dec(v_snd_622_);
lean_dec(v___x_621_);
lean_dec(v___x_618_);
lean_dec(v___x_617_);
lean_dec_ref(v___x_616_);
lean_dec(v_fvarSubst_614_);
lean_dec_ref(v___x_612_);
lean_dec(v_hFVarId_611_);
lean_dec(v_fvarId_610_);
v_tag_790_ = 1;
struct lean_results_1 _res = {v___y_734_, v_tag_790_};
return _res;
}
v___jp_634_:
{
lean_object* v___x_638_; lean_object* v___x_639_; lean_object* v___x_640_; uint8_t v_tag_641_; 
v___x_638_ = l_Lean_Meta_FVarSubst_insert(v___y_635_, v_fvarId_610_, v___y_637_);
v___x_639_ = l_Lean_Meta_FVarSubst_insert(v___x_638_, v_hFVarId_611_, v___x_612_);
v___x_640_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_640_, 0, v___x_639_);
lean_ctor_set(v___x_640_, 1, v___y_636_);
v_tag_641_ = 0;
struct lean_results_1 _res = {v___x_640_, v_tag_641_};
return _res;
}
v___jp_642_:
{
lean_object* v___x_646_; lean_object* v___y_647_; uint8_t v___y_648_; 
v___x_646_ = lean_array_get_size(v___y_644_);
{
struct lean_results_1 _res = l___private_Init_Data_Nat_Control_0__Nat_foldM_loop___at___00Lean_Meta_substCore_spec__1___redArg(v_fst_613_, v___y_644_, v___x_646_, v___x_646_, v_fvarSubst_614_);
v___y_647_ = _res.v0;
v___y_648_ = _res.v1;
}
lean_dec_ref(v___y_644_);
if (v_clearH_615_ == 0)
{
lean_dec_ref(v___y_645_);
v___y_635_ = v___y_647_;
v___y_636_ = v___y_643_;
v___y_637_ = v___x_616_;
goto v___jp_634_;
}
else
{
lean_dec_ref(v___x_616_);
v___y_635_ = v___y_647_;
v___y_636_ = v___y_643_;
v___y_637_ = v___y_645_;
goto v___jp_634_;
}
}
v___jp_649_:
{
lean_object* v___x_656_; lean_object* v___x_657_; lean_object* v___y_658_; uint8_t v___y_659_; 
v___x_656_ = lean_array_get_size(v_fst_613_);
v___x_657_ = lean_nat_sub(v___x_656_, v___x_617_);
lean_dec(v___x_617_);
lean_inc(v___x_657_);
{
struct lean_results_1 _res = l_Lean_Meta_introNCore(v_mvarId_651_, v___x_657_, v___x_618_, v_skip_619_, v___x_620_, v___y_652_, v___y_653_, v___y_654_, v___y_655_);
v___y_658_ = _res.v0;
v___y_659_ = _res.v1;
}
if (v___y_659_ == 0)
{
lean_object* v_toCold_660_; lean_object* v_options_661_; uint8_t v_hasTrace_662_; 
v_toCold_660_ = lean_ctor_get(v___y_654_, 0);
v_options_661_ = lean_ctor_get(v_toCold_660_, 2);
v_hasTrace_662_ = lean_ctor_get_uint8(v_options_661_, sizeof(void*)*1);
if (v_hasTrace_662_ == 0)
{
lean_object* v_fst_663_; lean_object* v_snd_664_; 
lean_dec(v___x_657_);
lean_dec(v___x_621_);
v_fst_663_ = lean_ctor_get(v___y_658_, 0);
lean_inc(v_fst_663_);
v_snd_664_ = lean_ctor_get(v___y_658_, 1);
lean_inc(v_snd_664_);
lean_dec(v___y_658_);
v___y_643_ = v_snd_664_;
v___y_644_ = v_fst_663_;
v___y_645_ = v___y_650_;
goto v___jp_642_;
}
else
{
lean_object* v_fst_665_; lean_object* v_snd_666_; lean_object* v___x_668_; uint8_t v_isShared_669_; uint8_t v_isSharedCheck_688_; 
v_fst_665_ = lean_ctor_get(v___y_658_, 0);
v_snd_666_ = lean_ctor_get(v___y_658_, 1);
v_isSharedCheck_688_ = !lean_is_exclusive(v___y_658_);
if (v_isSharedCheck_688_ == 0)
{
v___x_668_ = v___y_658_;
v_isShared_669_ = v_isSharedCheck_688_;
goto v_resetjp_667_;
}
else
{
lean_inc(v_snd_666_);
lean_inc(v_fst_665_);
lean_dec(v___y_658_);
v___x_668_ = lean_box(0);
v_isShared_669_ = v_isSharedCheck_688_;
goto v_resetjp_667_;
}
v_resetjp_667_:
{
lean_object* v_inheritedTraceOptions_670_; lean_object* v___x_671_; lean_object* v___x_672_; uint8_t v___x_673_; 
v_inheritedTraceOptions_670_ = lean_ctor_get(v_toCold_660_, 11);
v___x_671_ = ((lean_object*)(l_Lean_Meta_substCore___lam__1___closed__1));
lean_inc(v___x_621_);
v___x_672_ = l_Lean_Name_append(v___x_671_, v___x_621_);
v___x_673_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_670_, v_options_661_, v___x_672_);
lean_dec(v___x_672_);
if (v___x_673_ == 0)
{
lean_del_object(v___x_668_);
lean_dec(v___x_657_);
lean_dec(v___x_621_);
v___y_643_ = v_snd_666_;
v___y_644_ = v_fst_665_;
v___y_645_ = v___y_650_;
goto v___jp_642_;
}
else
{
lean_object* v___x_674_; lean_object* v___x_675_; lean_object* v___x_676_; lean_object* v___x_677_; lean_object* v___x_679_; 
v___x_674_ = lean_obj_once(&l_Lean_Meta_substCore___lam__1___closed__3, &l_Lean_Meta_substCore___lam__1___closed__3_once, _init_l_Lean_Meta_substCore___lam__1___closed__3);
v___x_675_ = l_Nat_reprFast(v___x_657_);
lean_dec(v___x_657_);
v___x_676_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_676_, 0, v___x_675_);
v___x_677_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_677_, 0, v___x_676_);
if (v_isShared_669_ == 0)
{
lean_ctor_set_tag(v___x_668_, 8);
lean_ctor_set(v___x_668_, 1, v___x_677_);
lean_ctor_set(v___x_668_, 0, v___x_674_);
v___x_679_ = v___x_668_;
goto v_reusejp_678_;
}
else
{
lean_object* v_reuseFailAlloc_687_; 
v_reuseFailAlloc_687_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v_reuseFailAlloc_687_, 0, v___x_674_);
lean_ctor_set(v_reuseFailAlloc_687_, 1, v___x_677_);
v___x_679_ = v_reuseFailAlloc_687_;
goto v_reusejp_678_;
}
v_reusejp_678_:
{
lean_object* v___x_680_; lean_object* v___x_681_; lean_object* v___x_682_; lean_object* v___x_683_; lean_object* v___y_684_; uint8_t v___y_685_; 
v___x_680_ = lean_obj_once(&l_Lean_Meta_substCore___lam__1___closed__5, &l_Lean_Meta_substCore___lam__1___closed__5_once, _init_l_Lean_Meta_substCore___lam__1___closed__5);
v___x_681_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_681_, 0, v___x_679_);
lean_ctor_set(v___x_681_, 1, v___x_680_);
lean_inc(v_snd_666_);
v___x_682_ = lean_alloc_ctor(2, 1, 0);
lean_ctor_set(v___x_682_, 0, v_snd_666_);
v___x_683_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_683_, 0, v___x_681_);
lean_ctor_set(v___x_683_, 1, v___x_682_);
{
struct lean_results_1 _res = l_Lean_addTrace___at___00Lean_Meta_substCore_spec__2(v___x_621_, v___x_683_, v___y_652_, v___y_653_, v___y_654_, v___y_655_);
v___y_684_ = _res.v0;
v___y_685_ = _res.v1;
}
if (v___y_685_ == 0)
{
lean_dec(v___y_684_);
v___y_643_ = v_snd_666_;
v___y_644_ = v_fst_665_;
v___y_645_ = v___y_650_;
goto v___jp_642_;
}
else
{
uint8_t v_tag_686_; 
lean_dec(v_snd_666_);
lean_dec(v_fst_665_);
lean_dec_ref(v___y_650_);
lean_dec_ref(v___x_616_);
lean_dec(v_fvarSubst_614_);
lean_dec_ref(v___x_612_);
lean_dec(v_hFVarId_611_);
lean_dec(v_fvarId_610_);
v_tag_686_ = 1;
struct lean_results_1 _res = {v___y_684_, v_tag_686_};
return _res;
}
}
}
}
}
}
else
{
uint8_t v_tag_689_; 
lean_dec(v___x_657_);
lean_dec_ref(v___y_650_);
lean_dec(v___x_621_);
lean_dec_ref(v___x_616_);
lean_dec(v_fvarSubst_614_);
lean_dec_ref(v___x_612_);
lean_dec(v_hFVarId_611_);
lean_dec(v_fvarId_610_);
v_tag_689_ = 1;
struct lean_results_1 _res = {v___y_658_, v_tag_689_};
return _res;
}
}
v___jp_690_:
{
lean_object* v___y_698_; uint8_t v___y_699_; lean_object* v___x_700_; 
{
struct lean_results_1 _res = l_Lean_MVarId_assign___at___00Lean_Meta_substCore_spec__4___redArg(v_snd_622_, v_newVal_693_, v___y_695_);
v___y_698_ = _res.v0;
v___y_699_ = _res.v1;
}
lean_dec(v___y_698_);
v___x_700_ = l_Lean_Expr_mvarId_x21(v___y_691_);
lean_dec_ref(v___y_691_);
if (v_clearH_615_ == 0)
{
lean_dec(v___x_624_);
lean_dec(v___x_623_);
v___y_650_ = v___y_692_;
v_mvarId_651_ = v___x_700_;
v___y_652_ = v___y_694_;
v___y_653_ = v___y_695_;
v___y_654_ = v___y_696_;
v___y_655_ = v___y_697_;
goto v___jp_649_;
}
else
{
lean_object* v___y_701_; uint8_t v___y_702_; 
{
struct lean_results_1 _res = l_Lean_MVarId_clear(v___x_700_, v___x_623_, v___y_694_, v___y_695_, v___y_696_, v___y_697_);
v___y_701_ = _res.v0;
v___y_702_ = _res.v1;
}
if (v___y_702_ == 0)
{
lean_object* v___y_703_; uint8_t v___y_704_; 
{
struct lean_results_1 _res = l_Lean_MVarId_clear(v___y_701_, v___x_624_, v___y_694_, v___y_695_, v___y_696_, v___y_697_);
v___y_703_ = _res.v0;
v___y_704_ = _res.v1;
}
if (v___y_704_ == 0)
{
v___y_650_ = v___y_692_;
v_mvarId_651_ = v___y_703_;
v___y_652_ = v___y_694_;
v___y_653_ = v___y_695_;
v___y_654_ = v___y_696_;
v___y_655_ = v___y_697_;
goto v___jp_649_;
}
else
{
uint8_t v_tag_705_; 
lean_dec_ref(v___y_692_);
lean_dec(v___x_621_);
lean_dec(v___x_618_);
lean_dec(v___x_617_);
lean_dec_ref(v___x_616_);
lean_dec(v_fvarSubst_614_);
lean_dec_ref(v___x_612_);
lean_dec(v_hFVarId_611_);
lean_dec(v_fvarId_610_);
v_tag_705_ = 1;
struct lean_results_1 _res = {v___y_703_, v_tag_705_};
return _res;
}
}
else
{
uint8_t v_tag_706_; 
lean_dec_ref(v___y_692_);
lean_dec(v___x_624_);
lean_dec(v___x_621_);
lean_dec(v___x_618_);
lean_dec(v___x_617_);
lean_dec_ref(v___x_616_);
lean_dec(v_fvarSubst_614_);
lean_dec_ref(v___x_612_);
lean_dec(v_hFVarId_611_);
lean_dec(v_fvarId_610_);
v_tag_706_ = 1;
struct lean_results_1 _res = {v___y_701_, v_tag_706_};
return _res;
}
}
}
v___jp_707_:
{
lean_object* v___y_717_; uint8_t v___y_718_; 
{
struct lean_results_1 _res = l_Lean_Meta_mkFreshExprSyntheticOpaqueMVar(v___y_708_, v_a_625_, v___y_713_, v___y_714_, v___y_715_, v___y_716_);
v___y_717_ = _res.v0;
v___y_718_ = _res.v1;
}
if (v___y_718_ == 0)
{
if (v___y_710_ == 0)
{
lean_object* v___y_719_; uint8_t v___y_720_; 
lean_inc(v___y_717_);
{
struct lean_results_1 _res = l_Lean_Meta_mkEqNDRec(v___y_709_, v___y_717_, v_major_712_, v___y_713_, v___y_714_, v___y_715_, v___y_716_);
v___y_719_ = _res.v0;
v___y_720_ = _res.v1;
}
if (v___y_720_ == 0)
{
v___y_691_ = v___y_717_;
v___y_692_ = v___y_711_;
v_newVal_693_ = v___y_719_;
v___y_694_ = v___y_713_;
v___y_695_ = v___y_714_;
v___y_696_ = v___y_715_;
v___y_697_ = v___y_716_;
goto v___jp_690_;
}
else
{
uint8_t v_tag_721_; 
lean_dec(v___y_717_);
lean_dec_ref(v___y_711_);
lean_dec(v___x_624_);
lean_dec(v___x_623_);
lean_dec(v_snd_622_);
lean_dec(v___x_621_);
lean_dec(v___x_618_);
lean_dec(v___x_617_);
lean_dec_ref(v___x_616_);
lean_dec(v_fvarSubst_614_);
lean_dec_ref(v___x_612_);
lean_dec(v_hFVarId_611_);
lean_dec(v_fvarId_610_);
v_tag_721_ = 1;
struct lean_results_1 _res = {v___y_719_, v_tag_721_};
return _res;
}
}
else
{
lean_object* v___y_722_; uint8_t v___y_723_; 
lean_inc(v___y_717_);
{
struct lean_results_1 _res = l_Lean_Meta_mkEqRec(v___y_709_, v___y_717_, v_major_712_, v___y_713_, v___y_714_, v___y_715_, v___y_716_);
v___y_722_ = _res.v0;
v___y_723_ = _res.v1;
}
if (v___y_723_ == 0)
{
v___y_691_ = v___y_717_;
v___y_692_ = v___y_711_;
v_newVal_693_ = v___y_722_;
v___y_694_ = v___y_713_;
v___y_695_ = v___y_714_;
v___y_696_ = v___y_715_;
v___y_697_ = v___y_716_;
goto v___jp_690_;
}
else
{
uint8_t v_tag_724_; 
lean_dec(v___y_717_);
lean_dec_ref(v___y_711_);
lean_dec(v___x_624_);
lean_dec(v___x_623_);
lean_dec(v_snd_622_);
lean_dec(v___x_621_);
lean_dec(v___x_618_);
lean_dec(v___x_617_);
lean_dec_ref(v___x_616_);
lean_dec(v_fvarSubst_614_);
lean_dec_ref(v___x_612_);
lean_dec(v_hFVarId_611_);
lean_dec(v_fvarId_610_);
v_tag_724_ = 1;
struct lean_results_1 _res = {v___y_722_, v_tag_724_};
return _res;
}
}
}
else
{
uint8_t v_tag_725_; 
lean_dec_ref(v_major_712_);
lean_dec_ref(v___y_711_);
lean_dec_ref(v___y_709_);
lean_dec(v___x_624_);
lean_dec(v___x_623_);
lean_dec(v_snd_622_);
lean_dec(v___x_621_);
lean_dec(v___x_618_);
lean_dec(v___x_617_);
lean_dec_ref(v___x_616_);
lean_dec(v_fvarSubst_614_);
lean_dec_ref(v___x_612_);
lean_dec(v_hFVarId_611_);
lean_dec(v_fvarId_610_);
v_tag_725_ = 1;
struct lean_results_1 _res = {v___y_717_, v_tag_725_};
return _res;
}
}
v___jp_726_:
{
if (v_symm_626_ == 0)
{
lean_object* v___y_731_; uint8_t v___y_732_; 
lean_inc_ref(v___x_612_);
{
struct lean_results_1 _res = l_Lean_Meta_mkEqSymm(v___x_612_, v___y_629_, v___y_630_, v___y_631_, v___y_632_);
v___y_731_ = _res.v0;
v___y_732_ = _res.v1;
}
if (v___y_732_ == 0)
{
v___y_708_ = v_newType_730_;
v___y_709_ = v_motive_729_;
v___y_710_ = v___y_727_;
v___y_711_ = v___y_728_;
v_major_712_ = v___y_731_;
v___y_713_ = v___y_629_;
v___y_714_ = v___y_630_;
v___y_715_ = v___y_631_;
v___y_716_ = v___y_632_;
goto v___jp_707_;
}
else
{
uint8_t v_tag_733_; 
lean_dec_ref(v_newType_730_);
lean_dec_ref(v_motive_729_);
lean_dec_ref(v___y_728_);
lean_dec(v_a_625_);
lean_dec(v___x_624_);
lean_dec(v___x_623_);
lean_dec(v_snd_622_);
lean_dec(v___x_621_);
lean_dec(v___x_618_);
lean_dec(v___x_617_);
lean_dec_ref(v___x_616_);
lean_dec(v_fvarSubst_614_);
lean_dec_ref(v___x_612_);
lean_dec(v_hFVarId_611_);
lean_dec(v_fvarId_610_);
v_tag_733_ = 1;
struct lean_results_1 _res = {v___y_731_, v_tag_733_};
return _res;
}
}
else
{
lean_inc_ref(v___x_612_);
v___y_708_ = v_newType_730_;
v___y_709_ = v_motive_729_;
v___y_710_ = v___y_727_;
v___y_711_ = v___y_728_;
v_major_712_ = v___x_612_;
v___y_713_ = v___y_629_;
v___y_714_ = v___y_630_;
v___y_715_ = v___y_631_;
v___y_716_ = v___y_632_;
goto v___jp_707_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_substCore___lam__1___boxed(lean_object** _args){
lean_object* v_fvarId_791_ = _args[0];
lean_object* v_hFVarId_792_ = _args[1];
lean_object* v___x_793_ = _args[2];
lean_object* v_fst_794_ = _args[3];
lean_object* v_fvarSubst_795_ = _args[4];
lean_object* v_clearH_796_ = _args[5];
lean_object* v___x_797_ = _args[6];
lean_object* v___x_798_ = _args[7];
lean_object* v___x_799_ = _args[8];
lean_object* v_skip_800_ = _args[9];
lean_object* v___x_801_ = _args[10];
lean_object* v___x_802_ = _args[11];
lean_object* v_snd_803_ = _args[12];
lean_object* v___x_804_ = _args[13];
lean_object* v___x_805_ = _args[14];
lean_object* v_a_806_ = _args[15];
lean_object* v_symm_807_ = _args[16];
lean_object* v___x_808_ = _args[17];
lean_object* v___x_809_ = _args[18];
lean_object* v___y_810_ = _args[19];
lean_object* v___y_811_ = _args[20];
lean_object* v___y_812_ = _args[21];
lean_object* v___y_813_ = _args[22];
lean_object* v___y_814_ = _args[23];
_start:
{
uint8_t v_clearH_boxed_815_; uint8_t v_skip_boxed_816_; uint8_t v___x_26266__boxed_817_; uint8_t v_symm_boxed_818_; uint8_t v___x_26272__boxed_819_; lean_object* v_res_820_; 
v_clearH_boxed_815_ = lean_unbox(v_clearH_796_);
v_skip_boxed_816_ = lean_unbox(v_skip_800_);
v___x_26266__boxed_817_ = lean_unbox(v___x_801_);
v_symm_boxed_818_ = lean_unbox(v_symm_807_);
v___x_26272__boxed_819_ = lean_unbox(v___x_808_);
{
struct lean_results_1 _res = l_Lean_Meta_substCore___lam__1(v_fvarId_791_, v_hFVarId_792_, v___x_793_, v_fst_794_, v_fvarSubst_795_, v_clearH_boxed_815_, v___x_797_, v___x_798_, v___x_799_, v_skip_boxed_816_, v___x_26266__boxed_817_, v___x_802_, v_snd_803_, v___x_804_, v___x_805_, v_a_806_, v_symm_boxed_818_, v___x_26272__boxed_819_, v___x_809_, v___y_810_, v___y_811_, v___y_812_, v___y_813_);
v_res_820_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_820_, 0, _res.v0);
}
lean_dec(v___y_813_);
lean_dec_ref(v___y_812_);
lean_dec(v___y_811_);
lean_dec_ref(v___y_810_);
lean_dec(v___x_809_);
lean_dec_ref(v_fst_794_);
return v_res_820_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_substCore___lam__2(lean_object* v___x_821_, lean_object* v___y_822_, lean_object* v___y_823_, lean_object* v___y_824_, lean_object* v___y_825_){
_start:
{
lean_object* v_toCold_827_; lean_object* v_options_828_; uint8_t v_hasTrace_829_; 
v_toCold_827_ = lean_ctor_get(v___y_824_, 0);
v_options_828_ = lean_ctor_get(v_toCold_827_, 2);
v_hasTrace_829_ = lean_ctor_get_uint8(v_options_828_, sizeof(void*)*1);
if (v_hasTrace_829_ == 0)
{
uint8_t v_tag_830_; lean_object* v___x_831_; 
lean_dec(v___x_821_);
v_tag_830_ = 0;
v___x_831_ = lean_box(v_hasTrace_829_);
struct lean_results_1 _res = {v___x_831_, v_tag_830_};
return _res;
}
else
{
lean_object* v_inheritedTraceOptions_832_; lean_object* v___x_833_; lean_object* v___x_834_; uint8_t v___x_835_; uint8_t v_tag_836_; lean_object* v___x_837_; 
v_inheritedTraceOptions_832_ = lean_ctor_get(v_toCold_827_, 11);
v___x_833_ = ((lean_object*)(l_Lean_Meta_substCore___lam__1___closed__1));
v___x_834_ = l_Lean_Name_append(v___x_833_, v___x_821_);
v___x_835_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_832_, v_options_828_, v___x_834_);
lean_dec(v___x_834_);
v_tag_836_ = 0;
v___x_837_ = lean_box(v___x_835_);
struct lean_results_1 _res = {v___x_837_, v_tag_836_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_substCore___lam__2___boxed(lean_object* v___x_838_, lean_object* v___y_839_, lean_object* v___y_840_, lean_object* v___y_841_, lean_object* v___y_842_, lean_object* v___y_843_){
_start:
{
lean_object* v_res_844_; 
{
struct lean_results_1 _res = l_Lean_Meta_substCore___lam__2(v___x_838_, v___y_839_, v___y_840_, v___y_841_, v___y_842_);
v_res_844_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_844_, 0, _res.v0);
}
lean_dec(v___y_842_);
lean_dec_ref(v___y_841_);
lean_dec(v___y_840_);
lean_dec_ref(v___y_839_);
return v_res_844_;
}
}
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00Lean_Meta_substCore_spec__9(lean_object* v_a_845_, lean_object* v_a_846_){
_start:
{
if (!lean_is_scalar(v_a_845_))
{
lean_object* v_head_848_; lean_object* v_tail_849_; lean_object* v___x_851_; uint8_t v_isShared_852_; uint8_t v_isSharedCheck_858_; 
v_head_848_ = lean_ctor_get(v_a_845_, 0);
v_tail_849_ = lean_ctor_get(v_a_845_, 1);
v_isSharedCheck_858_ = !lean_is_exclusive(v_a_845_);
if (v_isSharedCheck_858_ == 0)
{
v___x_851_ = v_a_845_;
v_isShared_852_ = v_isSharedCheck_858_;
goto v_resetjp_850_;
}
else
{
lean_inc(v_tail_849_);
lean_inc(v_head_848_);
lean_dec(v_a_845_);
v___x_851_ = lean_box(0);
v_isShared_852_ = v_isSharedCheck_858_;
goto v_resetjp_850_;
}
v_resetjp_850_:
{
lean_object* v___x_853_; lean_object* v___x_855_; 
v___x_853_ = l_Lean_MessageData_ofName(v_head_848_);
if (v_isShared_852_ == 0)
{
lean_ctor_set(v___x_851_, 1, v_a_846_);
lean_ctor_set(v___x_851_, 0, v___x_853_);
v___x_855_ = v___x_851_;
goto v_reusejp_854_;
}
else
{
lean_object* v_reuseFailAlloc_857_; 
v_reuseFailAlloc_857_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_857_, 0, v___x_853_);
lean_ctor_set(v_reuseFailAlloc_857_, 1, v_a_846_);
v___x_855_ = v_reuseFailAlloc_857_;
goto v_reusejp_854_;
}
v_reusejp_854_:
{
v_a_845_ = v_tail_849_;
v_a_846_ = v___x_855_;
goto _start;
}
}
}
else
{
lean_object* v___x_847_; 
v___x_847_ = l_List_reverse___redArg(v_a_846_);
return v___x_847_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_substCore_spec__8(size_t v_sz_859_, size_t v_i_860_, lean_object* v_bs_861_){
_start:
{
uint8_t v___x_862_; 
v___x_862_ = lean_usize_dec_lt(v_i_860_, v_sz_859_);
if (v___x_862_ == 0)
{
return v_bs_861_;
}
else
{
lean_object* v_v_863_; lean_object* v___x_864_; lean_object* v_bs_x27_865_; size_t v___x_866_; size_t v___x_867_; lean_object* v___x_868_; 
v_v_863_ = lean_array_uget(v_bs_861_, v_i_860_);
v___x_864_ = lean_unsigned_to_nat(0u);
v_bs_x27_865_ = lean_array_uset(v_bs_861_, v_i_860_, v___x_864_);
v___x_866_ = ((size_t)1ULL);
v___x_867_ = lean_usize_add(v_i_860_, v___x_866_);
v___x_868_ = lean_array_uset(v_bs_x27_865_, v_i_860_, v_v_863_);
v_i_860_ = v___x_867_;
v_bs_861_ = v___x_868_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_substCore_spec__8___boxed(lean_object* v_sz_870_, lean_object* v_i_871_, lean_object* v_bs_872_){
_start:
{
size_t v_sz_boxed_873_; size_t v_i_boxed_874_; lean_object* v_res_875_; 
v_sz_boxed_873_ = lean_unbox_usize(v_sz_870_);
lean_dec(v_sz_870_);
v_i_boxed_874_ = lean_unbox_usize(v_i_871_);
lean_dec(v_i_871_);
v_res_875_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_substCore_spec__8(v_sz_boxed_873_, v_i_boxed_874_, v_bs_872_);
return v_res_875_;
}
}
static lean_object* _init_l_Lean_Meta_substCore___lam__3___closed__3(void){
_start:
{
lean_object* v___x_880_; lean_object* v___x_881_; 
v___x_880_ = ((lean_object*)(l_Lean_Meta_substCore___lam__3___closed__2));
v___x_881_ = l_Lean_stringToMessageData(v___x_880_);
return v___x_881_;
}
}
static lean_object* _init_l_Lean_Meta_substCore___lam__3___closed__5(void){
_start:
{
lean_object* v___x_883_; lean_object* v___x_884_; 
v___x_883_ = ((lean_object*)(l_Lean_Meta_substCore___lam__3___closed__4));
v___x_884_ = l_Lean_stringToMessageData(v___x_883_);
return v___x_884_;
}
}
static lean_object* _init_l_Lean_Meta_substCore___lam__3___closed__11(void){
_start:
{
lean_object* v___x_893_; lean_object* v___x_894_; 
v___x_893_ = ((lean_object*)(l_Lean_Meta_substCore___lam__3___closed__10));
v___x_894_ = l_Lean_stringToMessageData(v___x_893_);
return v___x_894_;
}
}
static lean_object* _init_l_Lean_Meta_substCore___lam__3___closed__13(void){
_start:
{
lean_object* v___x_896_; lean_object* v___x_897_; 
v___x_896_ = ((lean_object*)(l_Lean_Meta_substCore___lam__3___closed__12));
v___x_897_ = l_Lean_stringToMessageData(v___x_896_);
return v___x_897_;
}
}
static lean_object* _init_l_Lean_Meta_substCore___lam__3___closed__15(void){
_start:
{
lean_object* v___x_899_; lean_object* v___x_900_; 
v___x_899_ = ((lean_object*)(l_Lean_Meta_substCore___lam__3___closed__14));
v___x_900_ = l_Lean_stringToMessageData(v___x_899_);
return v___x_900_;
}
}
static lean_object* _init_l_Lean_Meta_substCore___lam__3___closed__17(void){
_start:
{
lean_object* v___x_902_; lean_object* v___x_903_; 
v___x_902_ = ((lean_object*)(l_Lean_Meta_substCore___lam__3___closed__16));
v___x_903_ = l_Lean_stringToMessageData(v___x_902_);
return v___x_903_;
}
}
static lean_object* _init_l_Lean_Meta_substCore___lam__3___closed__19(void){
_start:
{
lean_object* v___x_905_; lean_object* v___x_906_; 
v___x_905_ = ((lean_object*)(l_Lean_Meta_substCore___lam__3___closed__18));
v___x_906_ = l_Lean_stringToMessageData(v___x_905_);
return v___x_906_;
}
}
static lean_object* _init_l_Lean_Meta_substCore___lam__3___closed__25(void){
_start:
{
lean_object* v___x_916_; lean_object* v___x_917_; 
v___x_916_ = ((lean_object*)(l_Lean_Meta_substCore___lam__3___closed__24));
v___x_917_ = l_Lean_stringToMessageData(v___x_916_);
return v___x_917_;
}
}
static lean_object* _init_l_Lean_Meta_substCore___lam__3___closed__27(void){
_start:
{
lean_object* v___x_919_; lean_object* v___x_920_; 
v___x_919_ = ((lean_object*)(l_Lean_Meta_substCore___lam__3___closed__26));
v___x_920_ = l_Lean_stringToMessageData(v___x_919_);
return v___x_920_;
}
}
static lean_object* _init_l_Lean_Meta_substCore___lam__3___closed__29(void){
_start:
{
lean_object* v___x_922_; lean_object* v___x_923_; 
v___x_922_ = ((lean_object*)(l_Lean_Meta_substCore___lam__3___closed__28));
v___x_923_ = l_Lean_stringToMessageData(v___x_922_);
return v___x_923_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_substCore___lam__3(lean_object* v_mvarId_926_, lean_object* v_hFVarId_927_, lean_object* v___x_928_, uint8_t v_clearH_929_, lean_object* v_fvarSubst_930_, uint8_t v_symm_931_, uint8_t v_tryToSkip_932_, lean_object* v___y_933_, lean_object* v___y_934_, lean_object* v___y_935_, lean_object* v___y_936_){
_start:
{
lean_object* v___y_939_; lean_object* v___y_940_; lean_object* v___y_941_; lean_object* v___y_942_; lean_object* v___y_943_; lean_object* v___y_944_; lean_object* v___y_945_; lean_object* v___y_956_; uint8_t v___y_957_; 
lean_inc(v_mvarId_926_);
{
struct lean_results_1 _res = l_Lean_MVarId_getTag(v_mvarId_926_, v___y_933_, v___y_934_, v___y_935_, v___y_936_);
v___y_956_ = _res.v0;
v___y_957_ = _res.v1;
}
if (v___y_957_ == 0)
{
lean_object* v___x_958_; lean_object* v___y_959_; uint8_t v___y_960_; 
v___x_958_ = ((lean_object*)(l_Lean_Meta_substCore___lam__3___closed__1));
lean_inc(v_mvarId_926_);
{
struct lean_results_1 _res = l_Lean_MVarId_checkNotAssigned(v_mvarId_926_, v___x_958_, v___y_933_, v___y_934_, v___y_935_, v___y_936_);
v___y_959_ = _res.v0;
v___y_960_ = _res.v1;
}
if (v___y_960_ == 0)
{
lean_object* v___y_961_; uint8_t v___y_962_; 
lean_dec(v___y_959_);
lean_inc(v_hFVarId_927_);
{
struct lean_results_1 _res = l_Lean_FVarId_getDecl___redArg(v_hFVarId_927_, v___y_933_, v___y_935_, v___y_936_);
v___y_961_ = _res.v0;
v___y_962_ = _res.v1;
}
if (v___y_962_ == 0)
{
lean_object* v___x_963_; lean_object* v___y_965_; lean_object* v___y_966_; lean_object* v___y_980_; uint8_t v___y_981_; 
v___x_963_ = l_Lean_LocalDecl_type(v___y_961_);
lean_dec(v___y_961_);
lean_inc_ref(v___x_963_);
{
struct lean_results_1 _res = l_Lean_Meta_matchEq_x3f(v___x_963_, v___y_933_, v___y_934_, v___y_935_, v___y_936_);
v___y_980_ = _res.v0;
v___y_981_ = _res.v1;
}
if (v___y_981_ == 0)
{
if (!lean_is_scalar(v___y_980_))
{
lean_object* v_val_986_; lean_object* v___x_988_; uint8_t v_isShared_989_; uint8_t v_isSharedCheck_1248_; 
v_val_986_ = lean_ctor_get(v___y_980_, 0);
v_isSharedCheck_1248_ = !lean_is_exclusive(v___y_980_);
if (v_isSharedCheck_1248_ == 0)
{
v___x_988_ = v___y_980_;
v_isShared_989_ = v_isSharedCheck_1248_;
goto v_resetjp_987_;
}
else
{
lean_inc(v_val_986_);
lean_dec(v___y_980_);
v___x_988_ = lean_box(0);
v_isShared_989_ = v_isSharedCheck_1248_;
goto v_resetjp_987_;
}
v_resetjp_987_:
{
lean_object* v_snd_990_; lean_object* v___x_992_; uint8_t v_isShared_993_; uint8_t v_isSharedCheck_1246_; 
v_snd_990_ = lean_ctor_get(v_val_986_, 1);
v_isSharedCheck_1246_ = !lean_is_exclusive(v_val_986_);
if (v_isSharedCheck_1246_ == 0)
{
lean_object* v_unused_1247_; 
v_unused_1247_ = lean_ctor_get(v_val_986_, 0);
lean_dec(v_unused_1247_);
v___x_992_ = v_val_986_;
v_isShared_993_ = v_isSharedCheck_1246_;
goto v_resetjp_991_;
}
else
{
lean_inc(v_snd_990_);
lean_dec(v_val_986_);
v___x_992_ = lean_box(0);
v_isShared_993_ = v_isSharedCheck_1246_;
goto v_resetjp_991_;
}
v_resetjp_991_:
{
lean_object* v_fst_994_; lean_object* v_snd_995_; lean_object* v___x_997_; uint8_t v_isShared_998_; uint8_t v_isSharedCheck_1245_; 
v_fst_994_ = lean_ctor_get(v_snd_990_, 0);
v_snd_995_ = lean_ctor_get(v_snd_990_, 1);
v_isSharedCheck_1245_ = !lean_is_exclusive(v_snd_990_);
if (v_isSharedCheck_1245_ == 0)
{
v___x_997_ = v_snd_990_;
v_isShared_998_ = v_isSharedCheck_1245_;
goto v_resetjp_996_;
}
else
{
lean_inc(v_snd_995_);
lean_inc(v_fst_994_);
lean_dec(v_snd_990_);
v___x_997_ = lean_box(0);
v_isShared_998_ = v_isSharedCheck_1245_;
goto v_resetjp_996_;
}
v_resetjp_996_:
{
uint8_t v___x_999_; lean_object* v___y_1001_; lean_object* v___y_1002_; uint8_t v___y_1003_; lean_object* v___y_1004_; lean_object* v___y_1005_; lean_object* v___y_1006_; lean_object* v___y_1007_; lean_object* v___y_1008_; lean_object* v___y_1009_; lean_object* v___y_1010_; lean_object* v___y_1011_; lean_object* v___y_1012_; lean_object* v___y_1013_; lean_object* v___y_1014_; lean_object* v___y_1015_; lean_object* v___y_1016_; lean_object* v___y_1017_; uint8_t v_skip_1018_; lean_object* v___y_1028_; uint8_t v___y_1029_; lean_object* v___y_1030_; lean_object* v___y_1031_; lean_object* v___y_1032_; lean_object* v___y_1033_; lean_object* v___y_1034_; uint8_t v___y_1035_; lean_object* v___y_1036_; lean_object* v___y_1037_; lean_object* v___y_1038_; lean_object* v___y_1039_; lean_object* v___y_1040_; lean_object* v___y_1041_; lean_object* v___y_1042_; lean_object* v___y_1043_; lean_object* v___y_1062_; uint8_t v___y_1063_; lean_object* v___y_1064_; lean_object* v___y_1065_; lean_object* v___y_1066_; lean_object* v___y_1067_; lean_object* v___y_1068_; lean_object* v___y_1069_; lean_object* v___y_1070_; uint8_t v___y_1071_; lean_object* v___y_1072_; lean_object* v___y_1073_; lean_object* v___y_1074_; lean_object* v___y_1075_; lean_object* v___y_1076_; lean_object* v___y_1077_; lean_object* v___y_1078_; lean_object* v___y_1099_; lean_object* v___y_1100_; uint8_t v___y_1101_; lean_object* v___y_1102_; lean_object* v___y_1103_; lean_object* v___y_1104_; lean_object* v___y_1105_; uint8_t v___y_1106_; lean_object* v___y_1107_; lean_object* v___y_1108_; lean_object* v___y_1109_; lean_object* v___y_1110_; lean_object* v___y_1111_; lean_object* v___y_1112_; lean_object* v___y_1143_; lean_object* v___y_1144_; lean_object* v___y_1145_; lean_object* v___y_1146_; lean_object* v___y_1147_; lean_object* v___y_1148_; lean_object* v___y_1149_; lean_object* v___y_1150_; lean_object* v___y_1151_; lean_object* v___y_1186_; lean_object* v___y_1187_; lean_object* v___y_1188_; lean_object* v___y_1189_; lean_object* v___y_1190_; lean_object* v___y_1191_; lean_object* v___y_1192_; lean_object* v___y_1193_; lean_object* v___y_1194_; lean_object* v___y_1215_; lean_object* v___y_1216_; lean_object* v___y_1242_; 
v___x_999_ = 1;
if (v_symm_931_ == 0)
{
lean_inc(v_fst_994_);
v___y_1242_ = v_fst_994_;
goto v___jp_1241_;
}
else
{
lean_inc(v_snd_995_);
v___y_1242_ = v_snd_995_;
goto v___jp_1241_;
}
v___jp_1000_:
{
lean_object* v___x_1019_; lean_object* v___x_1020_; lean_object* v___x_1021_; lean_object* v___x_1022_; lean_object* v___x_1023_; lean_object* v___f_1024_; lean_object* v___y_1025_; uint8_t v___y_1026_; 
v___x_1019_ = lean_box(v_clearH_929_);
v___x_1020_ = lean_box(v_skip_1018_);
v___x_1021_ = lean_box(v___x_999_);
v___x_1022_ = lean_box(v_symm_931_);
v___x_1023_ = lean_box(v___y_1003_);
v___f_1024_ = lean_alloc_closure((void*)(l_Lean_Meta_substCore___lam__1___boxed), 24, 19);
lean_closure_set(v___f_1024_, 0, v___y_1014_);
lean_closure_set(v___f_1024_, 1, v_hFVarId_927_);
lean_closure_set(v___f_1024_, 2, v___y_1004_);
lean_closure_set(v___f_1024_, 3, v___y_1012_);
lean_closure_set(v___f_1024_, 4, v_fvarSubst_930_);
lean_closure_set(v___f_1024_, 5, v___x_1019_);
lean_closure_set(v___f_1024_, 6, v___y_1013_);
lean_closure_set(v___f_1024_, 7, v___y_1009_);
lean_closure_set(v___f_1024_, 8, v___y_1015_);
lean_closure_set(v___f_1024_, 9, v___x_1020_);
lean_closure_set(v___f_1024_, 10, v___x_1021_);
lean_closure_set(v___f_1024_, 11, v___y_1006_);
lean_closure_set(v___f_1024_, 12, v___y_1017_);
lean_closure_set(v___f_1024_, 13, v___y_1016_);
lean_closure_set(v___f_1024_, 14, v___y_1001_);
lean_closure_set(v___f_1024_, 15, v___y_956_);
lean_closure_set(v___f_1024_, 16, v___x_1022_);
lean_closure_set(v___f_1024_, 17, v___x_1023_);
lean_closure_set(v___f_1024_, 18, v___y_1007_);
{
struct lean_results_1 _res = l_Lean_MVarId_withContext___at___00Lean_Meta_substCore_spec__7___redArg(v___y_1002_, v___f_1024_, v___y_1010_, v___y_1005_, v___y_1011_, v___y_1008_);
v___y_1025_ = _res.v0;
v___y_1026_ = _res.v1;
}
lean_dec(v___y_1008_);
lean_dec_ref(v___y_1011_);
lean_dec(v___y_1005_);
lean_dec_ref(v___y_1010_);
struct lean_results_1 _res = {v___y_1025_, v___y_1026_};
return _res;
}
v___jp_1027_:
{
lean_object* v___x_1044_; lean_object* v___x_1045_; lean_object* v___x_1046_; lean_object* v___x_1047_; lean_object* v___x_1048_; lean_object* v___x_1049_; 
v___x_1044_ = lean_unsigned_to_nat(0u);
v___x_1045_ = lean_array_get(v___x_928_, v___y_1037_, v___x_1044_);
lean_inc(v___x_1045_);
v___x_1046_ = l_Lean_mkFVar(v___x_1045_);
v___x_1047_ = lean_unsigned_to_nat(1u);
v___x_1048_ = lean_array_get(v___x_928_, v___y_1037_, v___x_1047_);
lean_dec_ref(v___y_1037_);
lean_inc(v___x_1048_);
v___x_1049_ = l_Lean_mkFVar(v___x_1048_);
if (v_tryToSkip_932_ == 0)
{
lean_dec_ref(v___y_1039_);
lean_dec(v___y_1038_);
v___y_1001_ = v___x_1045_;
v___y_1002_ = v___y_1036_;
v___y_1003_ = v___y_1029_;
v___y_1004_ = v___x_1049_;
v___y_1005_ = v___y_1041_;
v___y_1006_ = v___y_1033_;
v___y_1007_ = v___x_1047_;
v___y_1008_ = v___y_1043_;
v___y_1009_ = v___y_1028_;
v___y_1010_ = v___y_1040_;
v___y_1011_ = v___y_1042_;
v___y_1012_ = v___y_1030_;
v___y_1013_ = v___x_1046_;
v___y_1014_ = v___y_1032_;
v___y_1015_ = v___y_1031_;
v___y_1016_ = v___x_1048_;
v___y_1017_ = v___y_1034_;
v_skip_1018_ = v___y_1035_;
goto v___jp_1000_;
}
else
{
lean_object* v___x_1050_; uint8_t v___x_1051_; 
v___x_1050_ = lean_array_get_size(v___y_1039_);
lean_dec_ref(v___y_1039_);
v___x_1051_ = lean_nat_dec_eq(v___x_1050_, v___y_1038_);
lean_dec(v___y_1038_);
if (v___x_1051_ == 0)
{
v___y_1001_ = v___x_1045_;
v___y_1002_ = v___y_1036_;
v___y_1003_ = v___y_1029_;
v___y_1004_ = v___x_1049_;
v___y_1005_ = v___y_1041_;
v___y_1006_ = v___y_1033_;
v___y_1007_ = v___x_1047_;
v___y_1008_ = v___y_1043_;
v___y_1009_ = v___y_1028_;
v___y_1010_ = v___y_1040_;
v___y_1011_ = v___y_1042_;
v___y_1012_ = v___y_1030_;
v___y_1013_ = v___x_1046_;
v___y_1014_ = v___y_1032_;
v___y_1015_ = v___y_1031_;
v___y_1016_ = v___x_1048_;
v___y_1017_ = v___y_1034_;
v_skip_1018_ = v___y_1035_;
goto v___jp_1000_;
}
else
{
lean_object* v___y_1052_; uint8_t v___y_1053_; 
lean_inc(v___y_1036_);
{
struct lean_results_1 _res = l_Lean_MVarId_getType(v___y_1036_, v___y_1040_, v___y_1041_, v___y_1042_, v___y_1043_);
v___y_1052_ = _res.v0;
v___y_1053_ = _res.v1;
}
if (v___y_1053_ == 0)
{
lean_object* v___y_1054_; uint8_t v___y_1055_; uint8_t v___x_1056_; 
lean_inc(v___x_1045_);
lean_inc(v___y_1052_);
{
struct lean_results_1 _res = l_Lean_exprDependsOn___at___00Lean_Meta_substCore_spec__3___redArg(v___y_1052_, v___x_1045_, v___y_1041_);
v___y_1054_ = _res.v0;
v___y_1055_ = _res.v1;
}
v___x_1056_ = lean_unbox(v___y_1054_);
lean_dec(v___y_1054_);
if (v___x_1056_ == 0)
{
lean_object* v___y_1057_; uint8_t v___y_1058_; uint8_t v___x_1059_; 
lean_inc(v___x_1048_);
{
struct lean_results_1 _res = l_Lean_exprDependsOn___at___00Lean_Meta_substCore_spec__3___redArg(v___y_1052_, v___x_1048_, v___y_1041_);
v___y_1057_ = _res.v0;
v___y_1058_ = _res.v1;
}
v___x_1059_ = lean_unbox(v___y_1057_);
lean_dec(v___y_1057_);
if (v___x_1059_ == 0)
{
lean_dec_ref(v___x_1049_);
lean_dec_ref(v___x_1046_);
lean_dec(v___y_1034_);
lean_dec(v___y_1033_);
lean_dec(v___y_1032_);
lean_dec(v___y_1031_);
lean_dec_ref(v___y_1030_);
lean_dec(v___y_1028_);
lean_dec(v___y_956_);
lean_dec(v_hFVarId_927_);
v___y_939_ = v___x_1045_;
v___y_940_ = v___y_1036_;
v___y_941_ = v___y_1040_;
v___y_942_ = v___y_1042_;
v___y_943_ = v___y_1041_;
v___y_944_ = v___x_1048_;
v___y_945_ = v___y_1043_;
goto v___jp_938_;
}
else
{
v___y_1001_ = v___x_1045_;
v___y_1002_ = v___y_1036_;
v___y_1003_ = v___y_1029_;
v___y_1004_ = v___x_1049_;
v___y_1005_ = v___y_1041_;
v___y_1006_ = v___y_1033_;
v___y_1007_ = v___x_1047_;
v___y_1008_ = v___y_1043_;
v___y_1009_ = v___y_1028_;
v___y_1010_ = v___y_1040_;
v___y_1011_ = v___y_1042_;
v___y_1012_ = v___y_1030_;
v___y_1013_ = v___x_1046_;
v___y_1014_ = v___y_1032_;
v___y_1015_ = v___y_1031_;
v___y_1016_ = v___x_1048_;
v___y_1017_ = v___y_1034_;
v_skip_1018_ = v___y_1035_;
goto v___jp_1000_;
}
}
else
{
lean_dec(v___y_1052_);
v___y_1001_ = v___x_1045_;
v___y_1002_ = v___y_1036_;
v___y_1003_ = v___y_1029_;
v___y_1004_ = v___x_1049_;
v___y_1005_ = v___y_1041_;
v___y_1006_ = v___y_1033_;
v___y_1007_ = v___x_1047_;
v___y_1008_ = v___y_1043_;
v___y_1009_ = v___y_1028_;
v___y_1010_ = v___y_1040_;
v___y_1011_ = v___y_1042_;
v___y_1012_ = v___y_1030_;
v___y_1013_ = v___x_1046_;
v___y_1014_ = v___y_1032_;
v___y_1015_ = v___y_1031_;
v___y_1016_ = v___x_1048_;
v___y_1017_ = v___y_1034_;
v_skip_1018_ = v___y_1035_;
goto v___jp_1000_;
}
}
else
{
uint8_t v_tag_1060_; 
lean_dec_ref(v___x_1049_);
lean_dec(v___x_1048_);
lean_dec_ref(v___x_1046_);
lean_dec(v___x_1045_);
lean_dec(v___y_1043_);
lean_dec_ref(v___y_1042_);
lean_dec(v___y_1041_);
lean_dec_ref(v___y_1040_);
lean_dec(v___y_1036_);
lean_dec(v___y_1034_);
lean_dec(v___y_1033_);
lean_dec(v___y_1032_);
lean_dec(v___y_1031_);
lean_dec_ref(v___y_1030_);
lean_dec(v___y_1028_);
lean_dec(v___y_956_);
lean_dec(v_fvarSubst_930_);
lean_dec(v_hFVarId_927_);
v_tag_1060_ = 1;
struct lean_results_1 _res = {v___y_1052_, v_tag_1060_};
return _res;
}
}
}
}
v___jp_1061_:
{
lean_object* v___x_1079_; 
lean_inc_ref(v___y_1070_);
lean_inc(v___y_1078_);
lean_inc_ref(v___y_1077_);
lean_inc(v___y_1076_);
lean_inc_ref(v___y_1075_);
v___x_1079_ = lean_apply_5(v___y_1070_, v___y_1075_, v___y_1076_, v___y_1077_, v___y_1078_, lean_box(0));
if (lean_ptr_tag(v___x_1079_) == 0)
{
lean_object* v_a_1080_; uint8_t v___x_1081_; 
v_a_1080_ = lean_ctor_get(v___x_1079_, 0);
lean_inc(v_a_1080_);
lean_dec_ref_known(v___x_1079_, 1);
v___x_1081_ = lean_unbox(v_a_1080_);
lean_dec(v_a_1080_);
if (v___x_1081_ == 0)
{
lean_dec(v___y_1073_);
lean_del_object(v___x_997_);
lean_inc(v___y_1069_);
v___y_1028_ = v___y_1062_;
v___y_1029_ = v___y_1063_;
v___y_1030_ = v___y_1065_;
v___y_1031_ = v___y_1067_;
v___y_1032_ = v___y_1066_;
v___y_1033_ = v___y_1068_;
v___y_1034_ = v___y_1069_;
v___y_1035_ = v___y_1071_;
v___y_1036_ = v___y_1069_;
v___y_1037_ = v___y_1064_;
v___y_1038_ = v___y_1072_;
v___y_1039_ = v___y_1074_;
v___y_1040_ = v___y_1075_;
v___y_1041_ = v___y_1076_;
v___y_1042_ = v___y_1077_;
v___y_1043_ = v___y_1078_;
goto v___jp_1027_;
}
else
{
lean_object* v___x_1082_; size_t v_sz_1083_; size_t v___x_1084_; lean_object* v___x_1085_; lean_object* v___x_1086_; lean_object* v___x_1087_; lean_object* v___x_1088_; lean_object* v___x_1089_; lean_object* v___x_1091_; 
v___x_1082_ = lean_obj_once(&l_Lean_Meta_substCore___lam__3___closed__11, &l_Lean_Meta_substCore___lam__3___closed__11_once, _init_l_Lean_Meta_substCore___lam__3___closed__11);
v_sz_1083_ = lean_array_size(v___y_1074_);
v___x_1084_ = ((size_t)0ULL);
lean_inc_ref(v___y_1074_);
v___x_1085_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_substCore_spec__8(v_sz_1083_, v___x_1084_, v___y_1074_);
v___x_1086_ = lean_array_to_list(v___x_1085_);
v___x_1087_ = lean_box(0);
v___x_1088_ = l_List_mapTR_loop___at___00Lean_Meta_substCore_spec__9(v___x_1086_, v___x_1087_);
v___x_1089_ = l_Lean_MessageData_ofList(v___x_1088_);
if (v_isShared_998_ == 0)
{
lean_ctor_set_tag(v___x_997_, 8);
lean_ctor_set(v___x_997_, 1, v___x_1089_);
lean_ctor_set(v___x_997_, 0, v___x_1082_);
v___x_1091_ = v___x_997_;
goto v_reusejp_1090_;
}
else
{
lean_object* v_reuseFailAlloc_1095_; 
v_reuseFailAlloc_1095_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1095_, 0, v___x_1082_);
lean_ctor_set(v_reuseFailAlloc_1095_, 1, v___x_1089_);
v___x_1091_ = v_reuseFailAlloc_1095_;
goto v_reusejp_1090_;
}
v_reusejp_1090_:
{
lean_object* v___y_1092_; uint8_t v___y_1093_; 
{
struct lean_results_1 _res = l_Lean_addTrace___at___00Lean_Meta_substCore_spec__2(v___y_1073_, v___x_1091_, v___y_1075_, v___y_1076_, v___y_1077_, v___y_1078_);
v___y_1092_ = _res.v0;
v___y_1093_ = _res.v1;
}
if (v___y_1093_ == 0)
{
lean_dec(v___y_1092_);
lean_inc(v___y_1069_);
v___y_1028_ = v___y_1062_;
v___y_1029_ = v___y_1063_;
v___y_1030_ = v___y_1065_;
v___y_1031_ = v___y_1067_;
v___y_1032_ = v___y_1066_;
v___y_1033_ = v___y_1068_;
v___y_1034_ = v___y_1069_;
v___y_1035_ = v___y_1071_;
v___y_1036_ = v___y_1069_;
v___y_1037_ = v___y_1064_;
v___y_1038_ = v___y_1072_;
v___y_1039_ = v___y_1074_;
v___y_1040_ = v___y_1075_;
v___y_1041_ = v___y_1076_;
v___y_1042_ = v___y_1077_;
v___y_1043_ = v___y_1078_;
goto v___jp_1027_;
}
else
{
uint8_t v_tag_1094_; 
lean_dec(v___y_1078_);
lean_dec_ref(v___y_1077_);
lean_dec(v___y_1076_);
lean_dec_ref(v___y_1075_);
lean_dec_ref(v___y_1074_);
lean_dec(v___y_1072_);
lean_dec(v___y_1069_);
lean_dec(v___y_1068_);
lean_dec(v___y_1067_);
lean_dec(v___y_1066_);
lean_dec_ref(v___y_1065_);
lean_dec_ref(v___y_1064_);
lean_dec(v___y_1062_);
lean_dec(v___y_956_);
lean_dec(v_fvarSubst_930_);
lean_dec(v_hFVarId_927_);
v_tag_1094_ = 1;
struct lean_results_1 _res = {v___y_1092_, v_tag_1094_};
return _res;
}
}
}
}
else
{
lean_object* v_a_1096_; uint8_t v_tag_1097_; 
lean_dec(v___y_1078_);
lean_dec_ref(v___y_1077_);
lean_dec(v___y_1076_);
lean_dec_ref(v___y_1075_);
lean_dec_ref(v___y_1074_);
lean_dec(v___y_1073_);
lean_dec(v___y_1072_);
lean_dec(v___y_1069_);
lean_dec(v___y_1068_);
lean_dec(v___y_1067_);
lean_dec(v___y_1066_);
lean_dec_ref(v___y_1065_);
lean_dec_ref(v___y_1064_);
lean_dec(v___y_1062_);
lean_del_object(v___x_997_);
lean_dec(v___y_956_);
lean_dec(v_fvarSubst_930_);
lean_dec(v_hFVarId_927_);
v_a_1096_ = lean_ctor_get(v___x_1079_, 0);
lean_inc(v_a_1096_);
lean_dec_ref_known(v___x_1079_, 1);
v_tag_1097_ = 1;
struct lean_results_1 _res = {v_a_1096_, v_tag_1097_};
return _res;
}
}
v___jp_1098_:
{
lean_object* v___x_1113_; lean_object* v___y_1114_; uint8_t v___y_1115_; 
v___x_1113_ = lean_box(0);
lean_inc(v___y_1107_);
{
struct lean_results_1 _res = l_Lean_Meta_introNCore(v___y_1100_, v___y_1107_, v___x_1113_, v___y_1106_, v___x_999_, v___y_1109_, v___y_1110_, v___y_1111_, v___y_1112_);
v___y_1114_ = _res.v0;
v___y_1115_ = _res.v1;
}
if (v___y_1115_ == 0)
{
lean_object* v_fst_1116_; lean_object* v_snd_1117_; lean_object* v___x_1119_; uint8_t v_isShared_1120_; uint8_t v_isSharedCheck_1140_; 
v_fst_1116_ = lean_ctor_get(v___y_1114_, 0);
v_snd_1117_ = lean_ctor_get(v___y_1114_, 1);
v_isSharedCheck_1140_ = !lean_is_exclusive(v___y_1114_);
if (v_isSharedCheck_1140_ == 0)
{
v___x_1119_ = v___y_1114_;
v_isShared_1120_ = v_isSharedCheck_1140_;
goto v_resetjp_1118_;
}
else
{
lean_inc(v_snd_1117_);
lean_inc(v_fst_1116_);
lean_dec(v___y_1114_);
v___x_1119_ = lean_box(0);
v_isShared_1120_ = v_isSharedCheck_1140_;
goto v_resetjp_1118_;
}
v_resetjp_1118_:
{
lean_object* v___x_1121_; 
lean_inc_ref(v___y_1105_);
lean_inc(v___y_1112_);
lean_inc_ref(v___y_1111_);
lean_inc(v___y_1110_);
lean_inc_ref(v___y_1109_);
v___x_1121_ = lean_apply_5(v___y_1105_, v___y_1109_, v___y_1110_, v___y_1111_, v___y_1112_, lean_box(0));
if (lean_ptr_tag(v___x_1121_) == 0)
{
lean_object* v_a_1122_; lean_object* v___x_1124_; uint8_t v_isShared_1125_; uint8_t v_isSharedCheck_1137_; 
v_a_1122_ = lean_ctor_get(v___x_1121_, 0);
v_isSharedCheck_1137_ = !lean_is_exclusive(v___x_1121_);
if (v_isSharedCheck_1137_ == 0)
{
v___x_1124_ = v___x_1121_;
v_isShared_1125_ = v_isSharedCheck_1137_;
goto v_resetjp_1123_;
}
else
{
lean_inc(v_a_1122_);
lean_dec(v___x_1121_);
v___x_1124_ = lean_box(0);
v_isShared_1125_ = v_isSharedCheck_1137_;
goto v_resetjp_1123_;
}
v_resetjp_1123_:
{
uint8_t v___x_1126_; 
v___x_1126_ = lean_unbox(v_a_1122_);
lean_dec(v_a_1122_);
if (v___x_1126_ == 0)
{
lean_del_object(v___x_1124_);
lean_del_object(v___x_1119_);
lean_inc_ref(v___y_1102_);
v___y_1062_ = v___y_1099_;
v___y_1063_ = v___y_1101_;
v___y_1064_ = v_fst_1116_;
v___y_1065_ = v___y_1102_;
v___y_1066_ = v___y_1103_;
v___y_1067_ = v___x_1113_;
v___y_1068_ = v___y_1104_;
v___y_1069_ = v_snd_1117_;
v___y_1070_ = v___y_1105_;
v___y_1071_ = v___y_1106_;
v___y_1072_ = v___y_1107_;
v___y_1073_ = v___y_1108_;
v___y_1074_ = v___y_1102_;
v___y_1075_ = v___y_1109_;
v___y_1076_ = v___y_1110_;
v___y_1077_ = v___y_1111_;
v___y_1078_ = v___y_1112_;
goto v___jp_1061_;
}
else
{
lean_object* v___x_1127_; lean_object* v___x_1129_; 
v___x_1127_ = lean_obj_once(&l_Lean_Meta_substCore___lam__3___closed__13, &l_Lean_Meta_substCore___lam__3___closed__13_once, _init_l_Lean_Meta_substCore___lam__3___closed__13);
lean_inc(v_snd_1117_);
if (v_isShared_1125_ == 0)
{
lean_ctor_set_tag(v___x_1124_, 2);
lean_ctor_set(v___x_1124_, 0, v_snd_1117_);
v___x_1129_ = v___x_1124_;
goto v_reusejp_1128_;
}
else
{
lean_object* v_reuseFailAlloc_1136_; 
v_reuseFailAlloc_1136_ = lean_alloc_ctor(2, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1136_, 0, v_snd_1117_);
v___x_1129_ = v_reuseFailAlloc_1136_;
goto v_reusejp_1128_;
}
v_reusejp_1128_:
{
lean_object* v___x_1131_; 
if (v_isShared_1120_ == 0)
{
lean_ctor_set_tag(v___x_1119_, 8);
lean_ctor_set(v___x_1119_, 1, v___x_1129_);
lean_ctor_set(v___x_1119_, 0, v___x_1127_);
v___x_1131_ = v___x_1119_;
goto v_reusejp_1130_;
}
else
{
lean_object* v_reuseFailAlloc_1135_; 
v_reuseFailAlloc_1135_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1135_, 0, v___x_1127_);
lean_ctor_set(v_reuseFailAlloc_1135_, 1, v___x_1129_);
v___x_1131_ = v_reuseFailAlloc_1135_;
goto v_reusejp_1130_;
}
v_reusejp_1130_:
{
lean_object* v___y_1132_; uint8_t v___y_1133_; 
lean_inc(v___y_1108_);
{
struct lean_results_1 _res = l_Lean_addTrace___at___00Lean_Meta_substCore_spec__2(v___y_1108_, v___x_1131_, v___y_1109_, v___y_1110_, v___y_1111_, v___y_1112_);
v___y_1132_ = _res.v0;
v___y_1133_ = _res.v1;
}
if (v___y_1133_ == 0)
{
lean_dec(v___y_1132_);
lean_inc_ref(v___y_1102_);
v___y_1062_ = v___y_1099_;
v___y_1063_ = v___y_1101_;
v___y_1064_ = v_fst_1116_;
v___y_1065_ = v___y_1102_;
v___y_1066_ = v___y_1103_;
v___y_1067_ = v___x_1113_;
v___y_1068_ = v___y_1104_;
v___y_1069_ = v_snd_1117_;
v___y_1070_ = v___y_1105_;
v___y_1071_ = v___y_1106_;
v___y_1072_ = v___y_1107_;
v___y_1073_ = v___y_1108_;
v___y_1074_ = v___y_1102_;
v___y_1075_ = v___y_1109_;
v___y_1076_ = v___y_1110_;
v___y_1077_ = v___y_1111_;
v___y_1078_ = v___y_1112_;
goto v___jp_1061_;
}
else
{
uint8_t v_tag_1134_; 
lean_dec(v_snd_1117_);
lean_dec(v_fst_1116_);
lean_dec(v___y_1112_);
lean_dec_ref(v___y_1111_);
lean_dec(v___y_1110_);
lean_dec_ref(v___y_1109_);
lean_dec(v___y_1108_);
lean_dec(v___y_1107_);
lean_dec(v___y_1104_);
lean_dec(v___y_1103_);
lean_dec_ref(v___y_1102_);
lean_dec(v___y_1099_);
lean_del_object(v___x_997_);
lean_dec(v___y_956_);
lean_dec(v_fvarSubst_930_);
lean_dec(v_hFVarId_927_);
v_tag_1134_ = 1;
struct lean_results_1 _res = {v___y_1132_, v_tag_1134_};
return _res;
}
}
}
}
}
}
else
{
lean_object* v_a_1138_; uint8_t v_tag_1139_; 
lean_del_object(v___x_1119_);
lean_dec(v_snd_1117_);
lean_dec(v_fst_1116_);
lean_dec(v___y_1112_);
lean_dec_ref(v___y_1111_);
lean_dec(v___y_1110_);
lean_dec_ref(v___y_1109_);
lean_dec(v___y_1108_);
lean_dec(v___y_1107_);
lean_dec(v___y_1104_);
lean_dec(v___y_1103_);
lean_dec_ref(v___y_1102_);
lean_dec(v___y_1099_);
lean_del_object(v___x_997_);
lean_dec(v___y_956_);
lean_dec(v_fvarSubst_930_);
lean_dec(v_hFVarId_927_);
v_a_1138_ = lean_ctor_get(v___x_1121_, 0);
lean_inc(v_a_1138_);
lean_dec_ref_known(v___x_1121_, 1);
v_tag_1139_ = 1;
struct lean_results_1 _res = {v_a_1138_, v_tag_1139_};
return _res;
}
}
}
else
{
uint8_t v_tag_1141_; 
lean_dec(v___y_1112_);
lean_dec_ref(v___y_1111_);
lean_dec(v___y_1110_);
lean_dec_ref(v___y_1109_);
lean_dec(v___y_1108_);
lean_dec(v___y_1107_);
lean_dec(v___y_1104_);
lean_dec(v___y_1103_);
lean_dec_ref(v___y_1102_);
lean_dec(v___y_1099_);
lean_del_object(v___x_997_);
lean_dec(v___y_956_);
lean_dec(v_fvarSubst_930_);
lean_dec(v_hFVarId_927_);
v_tag_1141_ = 1;
struct lean_results_1 _res = {v___y_1114_, v_tag_1141_};
return _res;
}
}
v___jp_1142_:
{
lean_object* v___x_1152_; lean_object* v___x_1153_; lean_object* v___x_1154_; lean_object* v___x_1155_; uint8_t v___x_1156_; lean_object* v___y_1157_; uint8_t v___y_1158_; 
v___x_1152_ = lean_unsigned_to_nat(2u);
v___x_1153_ = lean_mk_empty_array_with_capacity(v___x_1152_);
v___x_1154_ = lean_array_push(v___x_1153_, v___y_1145_);
lean_inc(v_hFVarId_927_);
v___x_1155_ = lean_array_push(v___x_1154_, v_hFVarId_927_);
v___x_1156_ = 0;
{
struct lean_results_1 _res = l_Lean_MVarId_revert(v_mvarId_926_, v___x_1155_, v___x_999_, v___x_1156_, v___y_1148_, v___y_1149_, v___y_1150_, v___y_1151_);
v___y_1157_ = _res.v0;
v___y_1158_ = _res.v1;
}
if (v___y_1158_ == 0)
{
lean_object* v_fst_1159_; lean_object* v_snd_1160_; lean_object* v___x_1162_; uint8_t v_isShared_1163_; uint8_t v_isSharedCheck_1183_; 
v_fst_1159_ = lean_ctor_get(v___y_1157_, 0);
v_snd_1160_ = lean_ctor_get(v___y_1157_, 1);
v_isSharedCheck_1183_ = !lean_is_exclusive(v___y_1157_);
if (v_isSharedCheck_1183_ == 0)
{
v___x_1162_ = v___y_1157_;
v_isShared_1163_ = v_isSharedCheck_1183_;
goto v_resetjp_1161_;
}
else
{
lean_inc(v_snd_1160_);
lean_inc(v_fst_1159_);
lean_dec(v___y_1157_);
v___x_1162_ = lean_box(0);
v_isShared_1163_ = v_isSharedCheck_1183_;
goto v_resetjp_1161_;
}
v_resetjp_1161_:
{
lean_object* v___x_1164_; 
lean_inc_ref(v___y_1146_);
lean_inc(v___y_1151_);
lean_inc_ref(v___y_1150_);
lean_inc(v___y_1149_);
lean_inc_ref(v___y_1148_);
v___x_1164_ = lean_apply_5(v___y_1146_, v___y_1148_, v___y_1149_, v___y_1150_, v___y_1151_, lean_box(0));
if (lean_ptr_tag(v___x_1164_) == 0)
{
lean_object* v_a_1165_; lean_object* v___x_1167_; uint8_t v_isShared_1168_; uint8_t v_isSharedCheck_1180_; 
v_a_1165_ = lean_ctor_get(v___x_1164_, 0);
v_isSharedCheck_1180_ = !lean_is_exclusive(v___x_1164_);
if (v_isSharedCheck_1180_ == 0)
{
v___x_1167_ = v___x_1164_;
v_isShared_1168_ = v_isSharedCheck_1180_;
goto v_resetjp_1166_;
}
else
{
lean_inc(v_a_1165_);
lean_dec(v___x_1164_);
v___x_1167_ = lean_box(0);
v_isShared_1168_ = v_isSharedCheck_1180_;
goto v_resetjp_1166_;
}
v_resetjp_1166_:
{
uint8_t v___x_1169_; 
v___x_1169_ = lean_unbox(v_a_1165_);
lean_dec(v_a_1165_);
if (v___x_1169_ == 0)
{
lean_del_object(v___x_1167_);
lean_del_object(v___x_1162_);
v___y_1099_ = v___x_1152_;
v___y_1100_ = v_snd_1160_;
v___y_1101_ = v___x_1156_;
v___y_1102_ = v_fst_1159_;
v___y_1103_ = v___y_1143_;
v___y_1104_ = v___y_1144_;
v___y_1105_ = v___y_1146_;
v___y_1106_ = v___x_1156_;
v___y_1107_ = v___x_1152_;
v___y_1108_ = v___y_1147_;
v___y_1109_ = v___y_1148_;
v___y_1110_ = v___y_1149_;
v___y_1111_ = v___y_1150_;
v___y_1112_ = v___y_1151_;
goto v___jp_1098_;
}
else
{
lean_object* v___x_1170_; lean_object* v___x_1172_; 
v___x_1170_ = lean_obj_once(&l_Lean_Meta_substCore___lam__3___closed__15, &l_Lean_Meta_substCore___lam__3___closed__15_once, _init_l_Lean_Meta_substCore___lam__3___closed__15);
lean_inc(v_snd_1160_);
if (v_isShared_1168_ == 0)
{
lean_ctor_set_tag(v___x_1167_, 2);
lean_ctor_set(v___x_1167_, 0, v_snd_1160_);
v___x_1172_ = v___x_1167_;
goto v_reusejp_1171_;
}
else
{
lean_object* v_reuseFailAlloc_1179_; 
v_reuseFailAlloc_1179_ = lean_alloc_ctor(2, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1179_, 0, v_snd_1160_);
v___x_1172_ = v_reuseFailAlloc_1179_;
goto v_reusejp_1171_;
}
v_reusejp_1171_:
{
lean_object* v___x_1174_; 
if (v_isShared_1163_ == 0)
{
lean_ctor_set_tag(v___x_1162_, 8);
lean_ctor_set(v___x_1162_, 1, v___x_1172_);
lean_ctor_set(v___x_1162_, 0, v___x_1170_);
v___x_1174_ = v___x_1162_;
goto v_reusejp_1173_;
}
else
{
lean_object* v_reuseFailAlloc_1178_; 
v_reuseFailAlloc_1178_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1178_, 0, v___x_1170_);
lean_ctor_set(v_reuseFailAlloc_1178_, 1, v___x_1172_);
v___x_1174_ = v_reuseFailAlloc_1178_;
goto v_reusejp_1173_;
}
v_reusejp_1173_:
{
lean_object* v___y_1175_; uint8_t v___y_1176_; 
lean_inc(v___y_1147_);
{
struct lean_results_1 _res = l_Lean_addTrace___at___00Lean_Meta_substCore_spec__2(v___y_1147_, v___x_1174_, v___y_1148_, v___y_1149_, v___y_1150_, v___y_1151_);
v___y_1175_ = _res.v0;
v___y_1176_ = _res.v1;
}
if (v___y_1176_ == 0)
{
lean_dec(v___y_1175_);
v___y_1099_ = v___x_1152_;
v___y_1100_ = v_snd_1160_;
v___y_1101_ = v___x_1156_;
v___y_1102_ = v_fst_1159_;
v___y_1103_ = v___y_1143_;
v___y_1104_ = v___y_1144_;
v___y_1105_ = v___y_1146_;
v___y_1106_ = v___x_1156_;
v___y_1107_ = v___x_1152_;
v___y_1108_ = v___y_1147_;
v___y_1109_ = v___y_1148_;
v___y_1110_ = v___y_1149_;
v___y_1111_ = v___y_1150_;
v___y_1112_ = v___y_1151_;
goto v___jp_1098_;
}
else
{
uint8_t v_tag_1177_; 
lean_dec(v_snd_1160_);
lean_dec(v_fst_1159_);
lean_dec(v___y_1151_);
lean_dec_ref(v___y_1150_);
lean_dec(v___y_1149_);
lean_dec_ref(v___y_1148_);
lean_dec(v___y_1147_);
lean_dec(v___y_1144_);
lean_dec(v___y_1143_);
lean_del_object(v___x_997_);
lean_dec(v___y_956_);
lean_dec(v_fvarSubst_930_);
lean_dec(v_hFVarId_927_);
v_tag_1177_ = 1;
struct lean_results_1 _res = {v___y_1175_, v_tag_1177_};
return _res;
}
}
}
}
}
}
else
{
lean_object* v_a_1181_; uint8_t v_tag_1182_; 
lean_del_object(v___x_1162_);
lean_dec(v_snd_1160_);
lean_dec(v_fst_1159_);
lean_dec(v___y_1151_);
lean_dec_ref(v___y_1150_);
lean_dec(v___y_1149_);
lean_dec_ref(v___y_1148_);
lean_dec(v___y_1147_);
lean_dec(v___y_1144_);
lean_dec(v___y_1143_);
lean_del_object(v___x_997_);
lean_dec(v___y_956_);
lean_dec(v_fvarSubst_930_);
lean_dec(v_hFVarId_927_);
v_a_1181_ = lean_ctor_get(v___x_1164_, 0);
lean_inc(v_a_1181_);
lean_dec_ref_known(v___x_1164_, 1);
v_tag_1182_ = 1;
struct lean_results_1 _res = {v_a_1181_, v_tag_1182_};
return _res;
}
}
}
else
{
uint8_t v_tag_1184_; 
lean_dec(v___y_1151_);
lean_dec_ref(v___y_1150_);
lean_dec(v___y_1149_);
lean_dec_ref(v___y_1148_);
lean_dec(v___y_1147_);
lean_dec(v___y_1144_);
lean_dec(v___y_1143_);
lean_del_object(v___x_997_);
lean_dec(v___y_956_);
lean_dec(v_fvarSubst_930_);
lean_dec(v_hFVarId_927_);
v_tag_1184_ = 1;
struct lean_results_1 _res = {v___y_1157_, v_tag_1184_};
return _res;
}
}
v___jp_1185_:
{
lean_object* v___y_1195_; uint8_t v___y_1196_; uint8_t v___x_1197_; 
lean_inc(v___y_1186_);
lean_inc_ref(v___y_1188_);
{
struct lean_results_1 _res = l_Lean_exprDependsOn___at___00Lean_Meta_substCore_spec__3___redArg(v___y_1188_, v___y_1186_, v___y_1192_);
v___y_1195_ = _res.v0;
v___y_1196_ = _res.v1;
}
v___x_1197_ = lean_unbox(v___y_1195_);
lean_dec(v___y_1195_);
if (v___x_1197_ == 0)
{
lean_dec_ref(v___y_1190_);
lean_dec_ref(v___y_1188_);
lean_del_object(v___x_992_);
lean_del_object(v___x_988_);
lean_inc(v___y_1187_);
lean_inc(v___y_1186_);
v___y_1143_ = v___y_1186_;
v___y_1144_ = v___y_1187_;
v___y_1145_ = v___y_1186_;
v___y_1146_ = v___y_1189_;
v___y_1147_ = v___y_1187_;
v___y_1148_ = v___y_1191_;
v___y_1149_ = v___y_1192_;
v___y_1150_ = v___y_1193_;
v___y_1151_ = v___y_1194_;
goto v___jp_1142_;
}
else
{
lean_object* v___x_1199_; 
lean_inc(v_mvarId_926_);
if (v_isShared_989_ == 0)
{
lean_ctor_set(v___x_988_, 0, v_mvarId_926_);
v___x_1199_ = v___x_988_;
goto v_reusejp_1198_;
}
else
{
lean_object* v_reuseFailAlloc_1213_; 
v_reuseFailAlloc_1213_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1213_, 0, v_mvarId_926_);
v___x_1199_ = v_reuseFailAlloc_1213_;
goto v_reusejp_1198_;
}
v_reusejp_1198_:
{
lean_object* v___x_1200_; lean_object* v___x_1201_; lean_object* v___x_1203_; 
v___x_1200_ = lean_obj_once(&l_Lean_Meta_substCore___lam__3___closed__17, &l_Lean_Meta_substCore___lam__3___closed__17_once, _init_l_Lean_Meta_substCore___lam__3___closed__17);
v___x_1201_ = l_Lean_MessageData_ofExpr(v___y_1190_);
if (v_isShared_993_ == 0)
{
lean_ctor_set_tag(v___x_992_, 8);
lean_ctor_set(v___x_992_, 1, v___x_1201_);
lean_ctor_set(v___x_992_, 0, v___x_1200_);
v___x_1203_ = v___x_992_;
goto v_reusejp_1202_;
}
else
{
lean_object* v_reuseFailAlloc_1212_; 
v_reuseFailAlloc_1212_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1212_, 0, v___x_1200_);
lean_ctor_set(v_reuseFailAlloc_1212_, 1, v___x_1201_);
v___x_1203_ = v_reuseFailAlloc_1212_;
goto v_reusejp_1202_;
}
v_reusejp_1202_:
{
lean_object* v___x_1204_; lean_object* v___x_1205_; lean_object* v___x_1206_; lean_object* v___x_1207_; lean_object* v___x_1208_; lean_object* v___y_1209_; uint8_t v___y_1210_; 
v___x_1204_ = lean_obj_once(&l_Lean_Meta_substCore___lam__3___closed__19, &l_Lean_Meta_substCore___lam__3___closed__19_once, _init_l_Lean_Meta_substCore___lam__3___closed__19);
v___x_1205_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1205_, 0, v___x_1203_);
lean_ctor_set(v___x_1205_, 1, v___x_1204_);
v___x_1206_ = l_Lean_indentExpr(v___y_1188_);
v___x_1207_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1207_, 0, v___x_1205_);
lean_ctor_set(v___x_1207_, 1, v___x_1206_);
v___x_1208_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1208_, 0, v___x_1207_);
{
struct lean_results_1 _res = l_Lean_Meta_throwTacticEx___redArg(v___x_958_, v___x_1199_, v___x_1208_, v___y_1191_, v___y_1192_, v___y_1193_, v___y_1194_);
v___y_1209_ = _res.v0;
v___y_1210_ = _res.v1;
}
lean_dec_ref_known(v___x_1208_, 1);
if (v___y_1210_ == 0)
{
lean_dec(v___y_1209_);
lean_inc(v___y_1187_);
lean_inc(v___y_1186_);
v___y_1143_ = v___y_1186_;
v___y_1144_ = v___y_1187_;
v___y_1145_ = v___y_1186_;
v___y_1146_ = v___y_1189_;
v___y_1147_ = v___y_1187_;
v___y_1148_ = v___y_1191_;
v___y_1149_ = v___y_1192_;
v___y_1150_ = v___y_1193_;
v___y_1151_ = v___y_1194_;
goto v___jp_1142_;
}
else
{
uint8_t v_tag_1211_; 
lean_dec(v___y_1194_);
lean_dec_ref(v___y_1193_);
lean_dec(v___y_1192_);
lean_dec_ref(v___y_1191_);
lean_dec(v___y_1187_);
lean_dec(v___y_1186_);
lean_del_object(v___x_997_);
lean_dec(v___y_956_);
lean_dec(v_fvarSubst_930_);
lean_dec(v_hFVarId_927_);
lean_dec(v_mvarId_926_);
v_tag_1211_ = 1;
struct lean_results_1 _res = {v___y_1209_, v_tag_1211_};
return _res;
}
}
}
}
}
v___jp_1214_:
{
lean_object* v___y_1217_; uint8_t v___y_1218_; 
{
struct lean_results_1 _res = l_Lean_instantiateMVars___at___00Lean_Meta_substCore_spec__0___redArg(v___y_1216_, v___y_934_);
v___y_1217_ = _res.v0;
v___y_1218_ = _res.v1;
}
if (lean_ptr_tag(v___y_1215_) == 1)
{
lean_object* v_fvarId_1219_; lean_object* v___x_1220_; lean_object* v___f_1221_; lean_object* v___y_1222_; uint8_t v___y_1223_; uint8_t v___x_1224_; 
lean_dec_ref(v___x_963_);
v_fvarId_1219_ = lean_ctor_get(v___y_1215_, 0);
lean_inc(v_fvarId_1219_);
v___x_1220_ = ((lean_object*)(l_Lean_Meta_substCore___lam__3___closed__22));
v___f_1221_ = ((lean_object*)(l_Lean_Meta_substCore___lam__3___closed__23));
{
struct lean_results_1 _res = l_Lean_Meta_substCore___lam__2(v___x_1220_, v___y_933_, v___y_934_, v___y_935_, v___y_936_);
v___y_1222_ = _res.v0;
v___y_1223_ = _res.v1;
}
v___x_1224_ = lean_unbox(v___y_1222_);
lean_dec(v___y_1222_);
if (v___x_1224_ == 0)
{
v___y_1186_ = v_fvarId_1219_;
v___y_1187_ = v___x_1220_;
v___y_1188_ = v___y_1217_;
v___y_1189_ = v___f_1221_;
v___y_1190_ = v___y_1215_;
v___y_1191_ = v___y_933_;
v___y_1192_ = v___y_934_;
v___y_1193_ = v___y_935_;
v___y_1194_ = v___y_936_;
goto v___jp_1185_;
}
else
{
lean_object* v___x_1225_; lean_object* v___x_1226_; lean_object* v___x_1227_; lean_object* v___x_1228_; lean_object* v___x_1229_; lean_object* v___x_1230_; lean_object* v___x_1231_; lean_object* v___x_1232_; lean_object* v___x_1233_; lean_object* v___x_1234_; lean_object* v___x_1235_; lean_object* v___y_1236_; uint8_t v___y_1237_; 
v___x_1225_ = lean_obj_once(&l_Lean_Meta_substCore___lam__3___closed__25, &l_Lean_Meta_substCore___lam__3___closed__25_once, _init_l_Lean_Meta_substCore___lam__3___closed__25);
lean_inc_ref(v___y_1215_);
v___x_1226_ = l_Lean_MessageData_ofExpr(v___y_1215_);
v___x_1227_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1227_, 0, v___x_1225_);
lean_ctor_set(v___x_1227_, 1, v___x_1226_);
v___x_1228_ = lean_obj_once(&l_Lean_Meta_substCore___lam__3___closed__27, &l_Lean_Meta_substCore___lam__3___closed__27_once, _init_l_Lean_Meta_substCore___lam__3___closed__27);
v___x_1229_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1229_, 0, v___x_1227_);
lean_ctor_set(v___x_1229_, 1, v___x_1228_);
lean_inc(v_fvarId_1219_);
v___x_1230_ = l_Lean_MessageData_ofName(v_fvarId_1219_);
v___x_1231_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1231_, 0, v___x_1229_);
lean_ctor_set(v___x_1231_, 1, v___x_1230_);
v___x_1232_ = lean_obj_once(&l_Lean_Meta_substCore___lam__3___closed__29, &l_Lean_Meta_substCore___lam__3___closed__29_once, _init_l_Lean_Meta_substCore___lam__3___closed__29);
v___x_1233_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1233_, 0, v___x_1231_);
lean_ctor_set(v___x_1233_, 1, v___x_1232_);
lean_inc(v___y_1217_);
v___x_1234_ = l_Lean_MessageData_ofExpr(v___y_1217_);
v___x_1235_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1235_, 0, v___x_1233_);
lean_ctor_set(v___x_1235_, 1, v___x_1234_);
{
struct lean_results_1 _res = l_Lean_addTrace___at___00Lean_Meta_substCore_spec__2(v___x_1220_, v___x_1235_, v___y_933_, v___y_934_, v___y_935_, v___y_936_);
v___y_1236_ = _res.v0;
v___y_1237_ = _res.v1;
}
if (v___y_1237_ == 0)
{
lean_dec(v___y_1236_);
v___y_1186_ = v_fvarId_1219_;
v___y_1187_ = v___x_1220_;
v___y_1188_ = v___y_1217_;
v___y_1189_ = v___f_1221_;
v___y_1190_ = v___y_1215_;
v___y_1191_ = v___y_933_;
v___y_1192_ = v___y_934_;
v___y_1193_ = v___y_935_;
v___y_1194_ = v___y_936_;
goto v___jp_1185_;
}
else
{
uint8_t v_tag_1238_; 
lean_dec(v_fvarId_1219_);
lean_dec_ref_known(v___y_1215_, 1);
lean_dec(v___y_1217_);
lean_del_object(v___x_997_);
lean_del_object(v___x_992_);
lean_del_object(v___x_988_);
lean_dec(v___y_956_);
lean_dec(v___y_936_);
lean_dec_ref(v___y_935_);
lean_dec(v___y_934_);
lean_dec_ref(v___y_933_);
lean_dec(v_fvarSubst_930_);
lean_dec(v_hFVarId_927_);
lean_dec(v_mvarId_926_);
v_tag_1238_ = 1;
struct lean_results_1 _res = {v___y_1236_, v_tag_1238_};
return _res;
}
}
}
else
{
lean_dec(v___y_1217_);
lean_del_object(v___x_997_);
lean_del_object(v___x_992_);
lean_del_object(v___x_988_);
lean_dec(v___y_956_);
lean_dec(v_fvarSubst_930_);
lean_dec(v_hFVarId_927_);
if (v_symm_931_ == 0)
{
lean_object* v___x_1239_; 
v___x_1239_ = ((lean_object*)(l_Lean_Meta_substCore___lam__3___closed__30));
v___y_965_ = v___y_1215_;
v___y_966_ = v___x_1239_;
goto v___jp_964_;
}
else
{
lean_object* v___x_1240_; 
v___x_1240_ = ((lean_object*)(l_Lean_Meta_substCore___lam__3___closed__31));
v___y_965_ = v___y_1215_;
v___y_966_ = v___x_1240_;
goto v___jp_964_;
}
}
}
v___jp_1241_:
{
lean_object* v___y_1243_; uint8_t v___y_1244_; 
{
struct lean_results_1 _res = l_Lean_instantiateMVars___at___00Lean_Meta_substCore_spec__0___redArg(v___y_1242_, v___y_934_);
v___y_1243_ = _res.v0;
v___y_1244_ = _res.v1;
}
if (v_symm_931_ == 0)
{
lean_dec(v_fst_994_);
v___y_1215_ = v___y_1243_;
v___y_1216_ = v_snd_995_;
goto v___jp_1214_;
}
else
{
lean_dec(v_snd_995_);
v___y_1215_ = v___y_1243_;
v___y_1216_ = v_fst_994_;
goto v___jp_1214_;
}
}
}
}
}
}
else
{
lean_object* v___x_982_; lean_object* v___x_983_; lean_object* v___y_984_; uint8_t v___y_985_; 
lean_dec_ref(v___x_963_);
lean_dec(v___y_956_);
lean_dec(v_fvarSubst_930_);
lean_dec(v_hFVarId_927_);
v___x_982_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_982_, 0, v_mvarId_926_);
v___x_983_ = ((lean_object*)(l_Lean_Meta_substCore___lam__3___closed__9));
{
struct lean_results_1 _res = l_Lean_Meta_throwTacticEx___redArg(v___x_958_, v___x_982_, v___x_983_, v___y_933_, v___y_934_, v___y_935_, v___y_936_);
v___y_984_ = _res.v0;
v___y_985_ = _res.v1;
}
lean_dec(v___y_936_);
lean_dec_ref(v___y_935_);
lean_dec(v___y_934_);
lean_dec_ref(v___y_933_);
struct lean_results_1 _res = {v___y_984_, v___y_985_};
return _res;
}
}
else
{
uint8_t v_tag_1249_; 
lean_dec_ref(v___x_963_);
lean_dec(v___y_956_);
lean_dec(v___y_936_);
lean_dec_ref(v___y_935_);
lean_dec(v___y_934_);
lean_dec_ref(v___y_933_);
lean_dec(v_fvarSubst_930_);
lean_dec(v_hFVarId_927_);
lean_dec(v_mvarId_926_);
v_tag_1249_ = 1;
struct lean_results_1 _res = {v___y_980_, v_tag_1249_};
return _res;
}
v___jp_964_:
{
lean_object* v___x_967_; lean_object* v___x_968_; lean_object* v___x_969_; lean_object* v___x_970_; lean_object* v___x_971_; lean_object* v___x_972_; lean_object* v___x_973_; lean_object* v___x_974_; lean_object* v___x_975_; lean_object* v___x_976_; lean_object* v___x_977_; lean_object* v___y_978_; uint8_t v___y_979_; 
v___x_967_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_967_, 0, v_mvarId_926_);
v___x_968_ = lean_obj_once(&l_Lean_Meta_substCore___lam__3___closed__3, &l_Lean_Meta_substCore___lam__3___closed__3_once, _init_l_Lean_Meta_substCore___lam__3___closed__3);
lean_inc_ref(v___y_966_);
v___x_969_ = l_Lean_stringToMessageData(v___y_966_);
v___x_970_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_970_, 0, v___x_968_);
lean_ctor_set(v___x_970_, 1, v___x_969_);
v___x_971_ = l_Lean_indentExpr(v___x_963_);
v___x_972_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_972_, 0, v___x_970_);
lean_ctor_set(v___x_972_, 1, v___x_971_);
v___x_973_ = lean_obj_once(&l_Lean_Meta_substCore___lam__3___closed__5, &l_Lean_Meta_substCore___lam__3___closed__5_once, _init_l_Lean_Meta_substCore___lam__3___closed__5);
v___x_974_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_974_, 0, v___x_972_);
lean_ctor_set(v___x_974_, 1, v___x_973_);
v___x_975_ = l_Lean_indentExpr(v___y_965_);
v___x_976_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_976_, 0, v___x_974_);
lean_ctor_set(v___x_976_, 1, v___x_975_);
v___x_977_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_977_, 0, v___x_976_);
{
struct lean_results_1 _res = l_Lean_Meta_throwTacticEx___redArg(v___x_958_, v___x_967_, v___x_977_, v___y_933_, v___y_934_, v___y_935_, v___y_936_);
v___y_978_ = _res.v0;
v___y_979_ = _res.v1;
}
lean_dec(v___y_936_);
lean_dec_ref(v___y_935_);
lean_dec(v___y_934_);
lean_dec_ref(v___y_933_);
lean_dec_ref_known(v___x_977_, 1);
struct lean_results_1 _res = {v___y_978_, v___y_979_};
return _res;
}
}
else
{
uint8_t v_tag_1250_; 
lean_dec(v___y_956_);
lean_dec(v___y_936_);
lean_dec_ref(v___y_935_);
lean_dec(v___y_934_);
lean_dec_ref(v___y_933_);
lean_dec(v_fvarSubst_930_);
lean_dec(v_hFVarId_927_);
lean_dec(v_mvarId_926_);
v_tag_1250_ = 1;
struct lean_results_1 _res = {v___y_961_, v_tag_1250_};
return _res;
}
}
else
{
uint8_t v_tag_1251_; 
lean_dec(v___y_956_);
lean_dec(v___y_936_);
lean_dec_ref(v___y_935_);
lean_dec(v___y_934_);
lean_dec_ref(v___y_933_);
lean_dec(v_fvarSubst_930_);
lean_dec(v_hFVarId_927_);
lean_dec(v_mvarId_926_);
v_tag_1251_ = 1;
struct lean_results_1 _res = {v___y_959_, v_tag_1251_};
return _res;
}
}
else
{
uint8_t v_tag_1252_; 
lean_dec(v___y_936_);
lean_dec_ref(v___y_935_);
lean_dec(v___y_934_);
lean_dec_ref(v___y_933_);
lean_dec(v_fvarSubst_930_);
lean_dec(v_hFVarId_927_);
lean_dec(v_mvarId_926_);
v_tag_1252_ = 1;
struct lean_results_1 _res = {v___y_956_, v_tag_1252_};
return _res;
}
v___jp_938_:
{
if (v_clearH_929_ == 0)
{
lean_object* v___x_946_; uint8_t v_tag_947_; 
lean_dec(v___y_945_);
lean_dec(v___y_944_);
lean_dec(v___y_943_);
lean_dec_ref(v___y_942_);
lean_dec_ref(v___y_941_);
lean_dec(v___y_939_);
v___x_946_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_946_, 0, v_fvarSubst_930_);
lean_ctor_set(v___x_946_, 1, v___y_940_);
v_tag_947_ = 0;
struct lean_results_1 _res = {v___x_946_, v_tag_947_};
return _res;
}
else
{
lean_object* v___y_948_; uint8_t v___y_949_; 
{
struct lean_results_1 _res = l_Lean_MVarId_clear(v___y_940_, v___y_944_, v___y_941_, v___y_943_, v___y_942_, v___y_945_);
v___y_948_ = _res.v0;
v___y_949_ = _res.v1;
}
if (v___y_949_ == 0)
{
lean_object* v___y_950_; uint8_t v___y_951_; 
{
struct lean_results_1 _res = l_Lean_MVarId_clear(v___y_948_, v___y_939_, v___y_941_, v___y_943_, v___y_942_, v___y_945_);
v___y_950_ = _res.v0;
v___y_951_ = _res.v1;
}
lean_dec(v___y_945_);
lean_dec_ref(v___y_942_);
lean_dec(v___y_943_);
lean_dec_ref(v___y_941_);
if (v___y_951_ == 0)
{
lean_object* v___x_952_; uint8_t v_tag_953_; 
v___x_952_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_952_, 0, v_fvarSubst_930_);
lean_ctor_set(v___x_952_, 1, v___y_950_);
v_tag_953_ = 0;
struct lean_results_1 _res = {v___x_952_, v_tag_953_};
return _res;
}
else
{
uint8_t v_tag_954_; 
lean_dec(v_fvarSubst_930_);
v_tag_954_ = 1;
struct lean_results_1 _res = {v___y_950_, v_tag_954_};
return _res;
}
}
else
{
uint8_t v_tag_955_; 
lean_dec(v___y_945_);
lean_dec(v___y_943_);
lean_dec_ref(v___y_942_);
lean_dec_ref(v___y_941_);
lean_dec(v___y_939_);
lean_dec(v_fvarSubst_930_);
v_tag_955_ = 1;
struct lean_results_1 _res = {v___y_948_, v_tag_955_};
return _res;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_substCore___lam__3___boxed(lean_object* v_mvarId_1253_, lean_object* v_hFVarId_1254_, lean_object* v___x_1255_, lean_object* v_clearH_1256_, lean_object* v_fvarSubst_1257_, lean_object* v_symm_1258_, lean_object* v_tryToSkip_1259_, lean_object* v___y_1260_, lean_object* v___y_1261_, lean_object* v___y_1262_, lean_object* v___y_1263_, lean_object* v___y_1264_){
_start:
{
uint8_t v_clearH_boxed_1265_; uint8_t v_symm_boxed_1266_; uint8_t v_tryToSkip_boxed_1267_; lean_object* v_res_1268_; 
v_clearH_boxed_1265_ = lean_unbox(v_clearH_1256_);
v_symm_boxed_1266_ = lean_unbox(v_symm_1258_);
v_tryToSkip_boxed_1267_ = lean_unbox(v_tryToSkip_1259_);
{
struct lean_results_1 _res = l_Lean_Meta_substCore___lam__3(v_mvarId_1253_, v_hFVarId_1254_, v___x_1255_, v_clearH_boxed_1265_, v_fvarSubst_1257_, v_symm_boxed_1266_, v_tryToSkip_boxed_1267_, v___y_1260_, v___y_1261_, v___y_1262_, v___y_1263_);
v_res_1268_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1268_, 0, _res.v0);
}
lean_dec(v___x_1255_);
return v_res_1268_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_substCore(lean_object* v_mvarId_1269_, lean_object* v_hFVarId_1270_, uint8_t v_symm_1271_, lean_object* v_fvarSubst_1272_, uint8_t v_clearH_1273_, uint8_t v_tryToSkip_1274_, lean_object* v_a_1275_, lean_object* v_a_1276_, lean_object* v_a_1277_, lean_object* v_a_1278_){
_start:
{
lean_object* v___x_1280_; lean_object* v___x_1281_; lean_object* v___x_1282_; lean_object* v___x_1283_; lean_object* v___f_1284_; 
v___x_1280_ = lean_box(0);
v___x_1281_ = lean_box(v_clearH_1273_);
v___x_1282_ = lean_box(v_symm_1271_);
v___x_1283_ = lean_box(v_tryToSkip_1274_);
lean_inc(v_mvarId_1269_);
v___f_1284_ = lean_alloc_closure((void*)(l_Lean_Meta_substCore___lam__3___boxed), 12, 7);
lean_closure_set(v___f_1284_, 0, v_mvarId_1269_);
lean_closure_set(v___f_1284_, 1, v_hFVarId_1270_);
lean_closure_set(v___f_1284_, 2, v___x_1280_);
lean_closure_set(v___f_1284_, 3, v___x_1281_);
lean_closure_set(v___f_1284_, 4, v_fvarSubst_1272_);
lean_closure_set(v___f_1284_, 5, v___x_1282_);
lean_closure_set(v___f_1284_, 6, v___x_1283_);
return l_Lean_MVarId_withContext___at___00Lean_Meta_substCore_spec__7___redArg(v_mvarId_1269_, v___f_1284_, v_a_1275_, v_a_1276_, v_a_1277_, v_a_1278_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_substCore___boxed(lean_object* v_mvarId_1287_, lean_object* v_hFVarId_1288_, lean_object* v_symm_1289_, lean_object* v_fvarSubst_1290_, lean_object* v_clearH_1291_, lean_object* v_tryToSkip_1292_, lean_object* v_a_1293_, lean_object* v_a_1294_, lean_object* v_a_1295_, lean_object* v_a_1296_, lean_object* v_a_1297_){
_start:
{
uint8_t v_symm_boxed_1298_; uint8_t v_clearH_boxed_1299_; uint8_t v_tryToSkip_boxed_1300_; lean_object* v_res_1301_; 
v_symm_boxed_1298_ = lean_unbox(v_symm_1289_);
v_clearH_boxed_1299_ = lean_unbox(v_clearH_1291_);
v_tryToSkip_boxed_1300_ = lean_unbox(v_tryToSkip_1292_);
{
struct lean_results_1 _res = l_Lean_Meta_substCore(v_mvarId_1287_, v_hFVarId_1288_, v_symm_boxed_1298_, v_fvarSubst_1290_, v_clearH_boxed_1299_, v_tryToSkip_boxed_1300_, v_a_1293_, v_a_1294_, v_a_1295_, v_a_1296_);
v_res_1301_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1301_, 0, _res.v0);
}
lean_dec(v_a_1296_);
lean_dec_ref(v_a_1295_);
lean_dec(v_a_1294_);
lean_dec_ref(v_a_1293_);
return v_res_1301_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Nat_Control_0__Nat_foldM_loop___at___00Lean_Meta_substCore_spec__1(lean_object* v_fst_1302_, lean_object* v_fst_1303_, lean_object* v_n_1304_, lean_object* v_i_1305_, lean_object* v_a_1306_, lean_object* v_a_1307_, lean_object* v___y_1308_, lean_object* v___y_1309_, lean_object* v___y_1310_, lean_object* v___y_1311_){
_start:
{
return l___private_Init_Data_Nat_Control_0__Nat_foldM_loop___at___00Lean_Meta_substCore_spec__1___redArg(v_fst_1302_, v_fst_1303_, v_n_1304_, v_i_1305_, v_a_1307_);
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Nat_Control_0__Nat_foldM_loop___at___00Lean_Meta_substCore_spec__1___boxed(lean_object* v_fst_1315_, lean_object* v_fst_1316_, lean_object* v_n_1317_, lean_object* v_i_1318_, lean_object* v_a_1319_, lean_object* v_a_1320_, lean_object* v___y_1321_, lean_object* v___y_1322_, lean_object* v___y_1323_, lean_object* v___y_1324_, lean_object* v___y_1325_){
_start:
{
lean_object* v_res_1326_; 
{
struct lean_results_1 _res = l___private_Init_Data_Nat_Control_0__Nat_foldM_loop___at___00Lean_Meta_substCore_spec__1(v_fst_1315_, v_fst_1316_, v_n_1317_, v_i_1318_, v_a_1319_, v_a_1320_, v___y_1321_, v___y_1322_, v___y_1323_, v___y_1324_);
v_res_1326_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1326_, 0, _res.v0);
}
lean_dec(v___y_1324_);
lean_dec_ref(v___y_1323_);
lean_dec(v___y_1322_);
lean_dec_ref(v___y_1321_);
lean_dec(v_n_1317_);
lean_dec_ref(v_fst_1316_);
lean_dec_ref(v_fst_1315_);
return v_res_1326_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_assign___at___00Lean_Meta_substCore_spec__4(lean_object* v_mvarId_1327_, lean_object* v_val_1328_, lean_object* v___y_1329_, lean_object* v___y_1330_, lean_object* v___y_1331_, lean_object* v___y_1332_){
_start:
{
return l_Lean_MVarId_assign___at___00Lean_Meta_substCore_spec__4___redArg(v_mvarId_1327_, v_val_1328_, v___y_1330_);
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_assign___at___00Lean_Meta_substCore_spec__4___boxed(lean_object* v_mvarId_1336_, lean_object* v_val_1337_, lean_object* v___y_1338_, lean_object* v___y_1339_, lean_object* v___y_1340_, lean_object* v___y_1341_, lean_object* v___y_1342_){
_start:
{
lean_object* v_res_1343_; 
{
struct lean_results_1 _res = l_Lean_MVarId_assign___at___00Lean_Meta_substCore_spec__4(v_mvarId_1336_, v_val_1337_, v___y_1338_, v___y_1339_, v___y_1340_, v___y_1341_);
v_res_1343_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1343_, 0, _res.v0);
}
lean_dec(v___y_1341_);
lean_dec_ref(v___y_1340_);
lean_dec(v___y_1339_);
lean_dec_ref(v___y_1338_);
return v_res_1343_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00Lean_Meta_substCore_spec__5_spec__7(lean_object* v_00_u03b1_1344_, lean_object* v_name_1345_, uint8_t v_bi_1346_, lean_object* v_type_1347_, lean_object* v_k_1348_, uint8_t v_kind_1349_, lean_object* v___y_1350_, lean_object* v___y_1351_, lean_object* v___y_1352_, lean_object* v___y_1353_){
_start:
{
return l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00Lean_Meta_substCore_spec__5_spec__7___redArg(v_name_1345_, v_bi_1346_, v_type_1347_, v_k_1348_, v_kind_1349_, v___y_1350_, v___y_1351_, v___y_1352_, v___y_1353_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00Lean_Meta_substCore_spec__5_spec__7___boxed(lean_object* v_00_u03b1_1357_, lean_object* v_name_1358_, lean_object* v_bi_1359_, lean_object* v_type_1360_, lean_object* v_k_1361_, lean_object* v_kind_1362_, lean_object* v___y_1363_, lean_object* v___y_1364_, lean_object* v___y_1365_, lean_object* v___y_1366_, lean_object* v___y_1367_){
_start:
{
uint8_t v_bi_boxed_1368_; uint8_t v_kind_boxed_1369_; lean_object* v_res_1370_; 
v_bi_boxed_1368_ = lean_unbox(v_bi_1359_);
v_kind_boxed_1369_ = lean_unbox(v_kind_1362_);
{
struct lean_results_1 _res = l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00Lean_Meta_substCore_spec__5_spec__7(v_00_u03b1_1357_, v_name_1358_, v_bi_boxed_1368_, v_type_1360_, v_k_1361_, v_kind_boxed_1369_, v___y_1363_, v___y_1364_, v___y_1365_, v___y_1366_);
v_res_1370_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1370_, 0, _res.v0);
}
lean_dec(v___y_1366_);
lean_dec_ref(v___y_1365_);
lean_dec(v___y_1364_);
lean_dec_ref(v___y_1363_);
return v_res_1370_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDeclD___at___00Lean_Meta_substCore_spec__5(lean_object* v_00_u03b1_1371_, lean_object* v_name_1372_, lean_object* v_type_1373_, lean_object* v_k_1374_, lean_object* v___y_1375_, lean_object* v___y_1376_, lean_object* v___y_1377_, lean_object* v___y_1378_){
_start:
{
return l_Lean_Meta_withLocalDeclD___at___00Lean_Meta_substCore_spec__5___redArg(v_name_1372_, v_type_1373_, v_k_1374_, v___y_1375_, v___y_1376_, v___y_1377_, v___y_1378_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDeclD___at___00Lean_Meta_substCore_spec__5___boxed(lean_object* v_00_u03b1_1382_, lean_object* v_name_1383_, lean_object* v_type_1384_, lean_object* v_k_1385_, lean_object* v___y_1386_, lean_object* v___y_1387_, lean_object* v___y_1388_, lean_object* v___y_1389_, lean_object* v___y_1390_){
_start:
{
lean_object* v_res_1391_; 
{
struct lean_results_1 _res = l_Lean_Meta_withLocalDeclD___at___00Lean_Meta_substCore_spec__5(v_00_u03b1_1382_, v_name_1383_, v_type_1384_, v_k_1385_, v___y_1386_, v___y_1387_, v___y_1388_, v___y_1389_);
v_res_1391_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1391_, 0, _res.v0);
}
lean_dec(v___y_1389_);
lean_dec_ref(v___y_1388_);
lean_dec(v___y_1387_);
lean_dec_ref(v___y_1386_);
return v_res_1391_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_substCore_spec__4_spec__5(lean_object* v_00_u03b2_1392_, lean_object* v_x_1393_, lean_object* v_x_1394_, lean_object* v_x_1395_){
_start:
{
lean_object* v___x_1396_; 
v___x_1396_ = l_Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_substCore_spec__4_spec__5___redArg(v_x_1393_, v_x_1394_, v_x_1395_);
return v___x_1396_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_substCore_spec__4_spec__5_spec__8(lean_object* v_00_u03b2_1397_, lean_object* v_x_1398_, size_t v_x_1399_, size_t v_x_1400_, lean_object* v_x_1401_, lean_object* v_x_1402_){
_start:
{
lean_object* v___x_1403_; 
v___x_1403_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_substCore_spec__4_spec__5_spec__8___redArg(v_x_1398_, v_x_1399_, v_x_1400_, v_x_1401_, v_x_1402_);
return v___x_1403_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_substCore_spec__4_spec__5_spec__8___boxed(lean_object* v_00_u03b2_1404_, lean_object* v_x_1405_, lean_object* v_x_1406_, lean_object* v_x_1407_, lean_object* v_x_1408_, lean_object* v_x_1409_){
_start:
{
size_t v_x_27742__boxed_1410_; size_t v_x_27743__boxed_1411_; lean_object* v_res_1412_; 
v_x_27742__boxed_1410_ = lean_unbox_usize(v_x_1406_);
lean_dec(v_x_1406_);
v_x_27743__boxed_1411_ = lean_unbox_usize(v_x_1407_);
lean_dec(v_x_1407_);
v_res_1412_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_substCore_spec__4_spec__5_spec__8(v_00_u03b2_1404_, v_x_1405_, v_x_27742__boxed_1410_, v_x_27743__boxed_1411_, v_x_1408_, v_x_1409_);
return v_res_1412_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_substCore_spec__4_spec__5_spec__8_spec__13(lean_object* v_00_u03b2_1413_, lean_object* v_n_1414_, lean_object* v_k_1415_, lean_object* v_v_1416_){
_start:
{
lean_object* v___x_1417_; 
v___x_1417_ = l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_substCore_spec__4_spec__5_spec__8_spec__13___redArg(v_n_1414_, v_k_1415_, v_v_1416_);
return v___x_1417_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_substCore_spec__4_spec__5_spec__8_spec__14(lean_object* v_00_u03b2_1418_, size_t v_depth_1419_, lean_object* v_keys_1420_, lean_object* v_vals_1421_, lean_object* v_heq_1422_, lean_object* v_i_1423_, lean_object* v_entries_1424_){
_start:
{
lean_object* v___x_1425_; 
v___x_1425_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_substCore_spec__4_spec__5_spec__8_spec__14___redArg(v_depth_1419_, v_keys_1420_, v_vals_1421_, v_i_1423_, v_entries_1424_);
return v___x_1425_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_substCore_spec__4_spec__5_spec__8_spec__14___boxed(lean_object* v_00_u03b2_1426_, lean_object* v_depth_1427_, lean_object* v_keys_1428_, lean_object* v_vals_1429_, lean_object* v_heq_1430_, lean_object* v_i_1431_, lean_object* v_entries_1432_){
_start:
{
size_t v_depth_boxed_1433_; lean_object* v_res_1434_; 
v_depth_boxed_1433_ = lean_unbox_usize(v_depth_1427_);
lean_dec(v_depth_1427_);
v_res_1434_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_substCore_spec__4_spec__5_spec__8_spec__14(v_00_u03b2_1426_, v_depth_boxed_1433_, v_keys_1428_, v_vals_1429_, v_heq_1430_, v_i_1431_, v_entries_1432_);
lean_dec_ref(v_vals_1429_);
lean_dec_ref(v_keys_1428_);
return v_res_1434_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_substCore_spec__4_spec__5_spec__8_spec__13_spec__14(lean_object* v_00_u03b2_1435_, lean_object* v_x_1436_, lean_object* v_x_1437_, lean_object* v_x_1438_, lean_object* v_x_1439_){
_start:
{
lean_object* v___x_1440_; 
v___x_1440_ = l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_substCore_spec__4_spec__5_spec__8_spec__13_spec__14___redArg(v_x_1436_, v_x_1437_, v_x_1438_, v_x_1439_);
return v___x_1440_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_heqToEq___lam__0(lean_object* v_fvarId_1444_, lean_object* v_mvarId_1445_, uint8_t v_tryToClear_1446_, lean_object* v___y_1447_, lean_object* v___y_1448_, lean_object* v___y_1449_, lean_object* v___y_1450_){
_start:
{
lean_object* v___y_1452_; uint8_t v___y_1453_; 
lean_inc(v_fvarId_1444_);
{
struct lean_results_1 _res = l_Lean_FVarId_getDecl___redArg(v_fvarId_1444_, v___y_1447_, v___y_1449_, v___y_1450_);
v___y_1452_ = _res.v0;
v___y_1453_ = _res.v1;
}
if (v___y_1453_ == 0)
{
lean_object* v___x_1454_; lean_object* v___x_1455_; 
v___x_1454_ = l_Lean_LocalDecl_type(v___y_1452_);
v___x_1455_ = lean_whnf(v___x_1454_, v___y_1447_, v___y_1448_, v___y_1449_, v___y_1450_);
if (lean_ptr_tag(v___x_1455_) == 0)
{
lean_object* v_a_1456_; lean_object* v___x_1457_; lean_object* v___x_1458_; uint8_t v___x_1459_; 
v_a_1456_ = lean_ctor_get(v___x_1455_, 0);
lean_inc(v_a_1456_);
lean_dec_ref_known(v___x_1455_, 1);
v___x_1457_ = ((lean_object*)(l_Lean_Meta_heqToEq___lam__0___closed__1));
v___x_1458_ = lean_unsigned_to_nat(4u);
v___x_1459_ = l_Lean_Expr_isAppOfArity(v_a_1456_, v___x_1457_, v___x_1458_);
if (v___x_1459_ == 0)
{
lean_object* v___x_1460_; uint8_t v_tag_1461_; 
lean_dec(v_a_1456_);
lean_dec(v___y_1452_);
v___x_1460_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1460_, 0, v_fvarId_1444_);
lean_ctor_set(v___x_1460_, 1, v_mvarId_1445_);
v_tag_1461_ = 0;
struct lean_results_1 _res = {v___x_1460_, v_tag_1461_};
return _res;
}
else
{
lean_object* v___x_1462_; lean_object* v___x_1463_; lean_object* v___x_1464_; lean_object* v___x_1465_; lean_object* v___x_1466_; lean_object* v___x_1467_; lean_object* v___x_1468_; lean_object* v___y_1469_; uint8_t v___y_1470_; 
v___x_1462_ = l_Lean_Expr_appFn_x21(v_a_1456_);
v___x_1463_ = l_Lean_Expr_appFn_x21(v___x_1462_);
v___x_1464_ = l_Lean_Expr_appFn_x21(v___x_1463_);
v___x_1465_ = l_Lean_Expr_appArg_x21(v___x_1464_);
lean_dec_ref(v___x_1464_);
v___x_1466_ = l_Lean_Expr_appArg_x21(v___x_1463_);
lean_dec_ref(v___x_1463_);
v___x_1467_ = l_Lean_Expr_appArg_x21(v___x_1462_);
lean_dec_ref(v___x_1462_);
v___x_1468_ = l_Lean_Expr_appArg_x21(v_a_1456_);
lean_dec(v_a_1456_);
{
struct lean_results_1 _res = l_Lean_Meta_isExprDefEq(v___x_1465_, v___x_1467_, v___y_1447_, v___y_1448_, v___y_1449_, v___y_1450_);
v___y_1469_ = _res.v0;
v___y_1470_ = _res.v1;
}
if (v___y_1470_ == 0)
{
uint8_t v___x_1471_; 
v___x_1471_ = lean_unbox(v___y_1469_);
if (v___x_1471_ == 0)
{
lean_object* v___x_1472_; uint8_t v_tag_1473_; 
lean_dec(v___y_1469_);
lean_dec_ref(v___x_1468_);
lean_dec_ref(v___x_1466_);
lean_dec(v___y_1452_);
v___x_1472_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1472_, 0, v_fvarId_1444_);
lean_ctor_set(v___x_1472_, 1, v_mvarId_1445_);
v_tag_1473_ = 0;
struct lean_results_1 _res = {v___x_1472_, v_tag_1473_};
return _res;
}
else
{
lean_object* v___x_1474_; lean_object* v___y_1475_; uint8_t v___y_1476_; 
lean_inc(v_fvarId_1444_);
v___x_1474_ = l_Lean_mkFVar(v_fvarId_1444_);
{
struct lean_results_1 _res = l_Lean_Meta_mkEqOfHEq(v___x_1474_, v___x_1459_, v___y_1447_, v___y_1448_, v___y_1449_, v___y_1450_);
v___y_1475_ = _res.v0;
v___y_1476_ = _res.v1;
}
if (v___y_1476_ == 0)
{
lean_object* v___y_1477_; uint8_t v___y_1478_; 
{
struct lean_results_1 _res = l_Lean_Meta_mkEq(v___x_1466_, v___x_1468_, v___y_1447_, v___y_1448_, v___y_1449_, v___y_1450_);
v___y_1477_ = _res.v0;
v___y_1478_ = _res.v1;
}
if (v___y_1478_ == 0)
{
lean_object* v___x_1479_; lean_object* v___y_1480_; uint8_t v___y_1481_; 
v___x_1479_ = l_Lean_LocalDecl_userName(v___y_1452_);
lean_dec(v___y_1452_);
{
struct lean_results_1 _res = l_Lean_MVarId_assert(v_mvarId_1445_, v___x_1479_, v___y_1477_, v___y_1475_, v___y_1447_, v___y_1448_, v___y_1449_, v___y_1450_);
v___y_1480_ = _res.v0;
v___y_1481_ = _res.v1;
}
if (v___y_1481_ == 0)
{
if (v_tryToClear_1446_ == 0)
{
uint8_t v___x_1482_; 
lean_dec(v_fvarId_1444_);
v___x_1482_ = lean_unbox(v___y_1469_);
lean_dec(v___y_1469_);
return l_Lean_Meta_intro1Core(v___y_1480_, v___x_1482_, v___y_1447_, v___y_1448_, v___y_1449_, v___y_1450_);
}
else
{
lean_object* v___y_1485_; uint8_t v___y_1486_; 
{
struct lean_results_1 _res = l_Lean_MVarId_tryClear(v___y_1480_, v_fvarId_1444_, v___y_1447_, v___y_1448_, v___y_1449_, v___y_1450_);
v___y_1485_ = _res.v0;
v___y_1486_ = _res.v1;
}
if (v___y_1486_ == 0)
{
uint8_t v___x_1487_; 
v___x_1487_ = lean_unbox(v___y_1469_);
lean_dec(v___y_1469_);
return l_Lean_Meta_intro1Core(v___y_1485_, v___x_1487_, v___y_1447_, v___y_1448_, v___y_1449_, v___y_1450_);
}
else
{
uint8_t v_tag_1490_; 
lean_dec(v___y_1469_);
v_tag_1490_ = 1;
struct lean_results_1 _res = {v___y_1485_, v_tag_1490_};
return _res;
}
}
}
else
{
uint8_t v_tag_1491_; 
lean_dec(v___y_1469_);
lean_dec(v_fvarId_1444_);
v_tag_1491_ = 1;
struct lean_results_1 _res = {v___y_1480_, v_tag_1491_};
return _res;
}
}
else
{
uint8_t v_tag_1492_; 
lean_dec(v___y_1475_);
lean_dec(v___y_1469_);
lean_dec(v___y_1452_);
lean_dec(v_mvarId_1445_);
lean_dec(v_fvarId_1444_);
v_tag_1492_ = 1;
struct lean_results_1 _res = {v___y_1477_, v_tag_1492_};
return _res;
}
}
else
{
uint8_t v_tag_1493_; 
lean_dec(v___y_1469_);
lean_dec_ref(v___x_1468_);
lean_dec_ref(v___x_1466_);
lean_dec(v___y_1452_);
lean_dec(v_mvarId_1445_);
lean_dec(v_fvarId_1444_);
v_tag_1493_ = 1;
struct lean_results_1 _res = {v___y_1475_, v_tag_1493_};
return _res;
}
}
}
else
{
uint8_t v_tag_1494_; 
lean_dec_ref(v___x_1468_);
lean_dec_ref(v___x_1466_);
lean_dec(v___y_1452_);
lean_dec(v_mvarId_1445_);
lean_dec(v_fvarId_1444_);
v_tag_1494_ = 1;
struct lean_results_1 _res = {v___y_1469_, v_tag_1494_};
return _res;
}
}
}
else
{
lean_object* v_a_1495_; uint8_t v_tag_1496_; 
lean_dec(v___y_1452_);
lean_dec(v_mvarId_1445_);
lean_dec(v_fvarId_1444_);
v_a_1495_ = lean_ctor_get(v___x_1455_, 0);
lean_inc(v_a_1495_);
lean_dec_ref_known(v___x_1455_, 1);
v_tag_1496_ = 1;
struct lean_results_1 _res = {v_a_1495_, v_tag_1496_};
return _res;
}
}
else
{
uint8_t v_tag_1497_; 
lean_dec(v_mvarId_1445_);
lean_dec(v_fvarId_1444_);
v_tag_1497_ = 1;
struct lean_results_1 _res = {v___y_1452_, v_tag_1497_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_heqToEq___lam__0___boxed(lean_object* v_fvarId_1498_, lean_object* v_mvarId_1499_, lean_object* v_tryToClear_1500_, lean_object* v___y_1501_, lean_object* v___y_1502_, lean_object* v___y_1503_, lean_object* v___y_1504_, lean_object* v___y_1505_){
_start:
{
uint8_t v_tryToClear_boxed_1506_; lean_object* v_res_1507_; 
v_tryToClear_boxed_1506_ = lean_unbox(v_tryToClear_1500_);
{
struct lean_results_1 _res = l_Lean_Meta_heqToEq___lam__0(v_fvarId_1498_, v_mvarId_1499_, v_tryToClear_boxed_1506_, v___y_1501_, v___y_1502_, v___y_1503_, v___y_1504_);
v_res_1507_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1507_, 0, _res.v0);
}
lean_dec(v___y_1504_);
lean_dec_ref(v___y_1503_);
lean_dec(v___y_1502_);
lean_dec_ref(v___y_1501_);
return v_res_1507_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_heqToEq(lean_object* v_mvarId_1508_, lean_object* v_fvarId_1509_, uint8_t v_tryToClear_1510_, lean_object* v_a_1511_, lean_object* v_a_1512_, lean_object* v_a_1513_, lean_object* v_a_1514_){
_start:
{
lean_object* v___x_1516_; lean_object* v___f_1517_; 
v___x_1516_ = lean_box(v_tryToClear_1510_);
lean_inc(v_mvarId_1508_);
v___f_1517_ = lean_alloc_closure((void*)(l_Lean_Meta_heqToEq___lam__0___boxed), 8, 3);
lean_closure_set(v___f_1517_, 0, v_fvarId_1509_);
lean_closure_set(v___f_1517_, 1, v_mvarId_1508_);
lean_closure_set(v___f_1517_, 2, v___x_1516_);
return l_Lean_MVarId_withContext___at___00Lean_Meta_substCore_spec__7___redArg(v_mvarId_1508_, v___f_1517_, v_a_1511_, v_a_1512_, v_a_1513_, v_a_1514_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_heqToEq___boxed(lean_object* v_mvarId_1520_, lean_object* v_fvarId_1521_, lean_object* v_tryToClear_1522_, lean_object* v_a_1523_, lean_object* v_a_1524_, lean_object* v_a_1525_, lean_object* v_a_1526_, lean_object* v_a_1527_){
_start:
{
uint8_t v_tryToClear_boxed_1528_; lean_object* v_res_1529_; 
v_tryToClear_boxed_1528_ = lean_unbox(v_tryToClear_1522_);
{
struct lean_results_1 _res = l_Lean_Meta_heqToEq(v_mvarId_1520_, v_fvarId_1521_, v_tryToClear_boxed_1528_, v_a_1523_, v_a_1524_, v_a_1525_, v_a_1526_);
v_res_1529_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1529_, 0, _res.v0);
}
lean_dec(v_a_1526_);
lean_dec_ref(v_a_1525_);
lean_dec(v_a_1524_);
lean_dec_ref(v_a_1523_);
return v_res_1529_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_findSomeM_x3f___at___00Lean_LocalContext_findDeclM_x3f___at___00Lean_Meta_substVar_spec__0_spec__0_spec__2_spec__4(lean_object* v_x_1533_, lean_object* v_as_1534_, size_t v_sz_1535_, size_t v_i_1536_, lean_object* v_b_1537_, lean_object* v___y_1538_, lean_object* v___y_1539_, lean_object* v___y_1540_, lean_object* v___y_1541_){
_start:
{
lean_object* v_a_1544_; uint8_t v___x_1549_; 
v___x_1549_ = lean_usize_dec_lt(v_i_1536_, v_sz_1535_);
if (v___x_1549_ == 0)
{
uint8_t v_tag_1550_; 
lean_dec(v_x_1533_);
v_tag_1550_ = 0;
struct lean_results_1 _res = {v_b_1537_, v_tag_1550_};
return _res;
}
else
{
lean_object* v___x_1551_; lean_object* v_a_1553_; lean_object* v___x_1557_; lean_object* v_a_1558_; 
lean_dec_ref(v_b_1537_);
v___x_1551_ = lean_box(0);
v___x_1557_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_findSomeM_x3f___at___00Lean_LocalContext_findDeclM_x3f___at___00Lean_Meta_substVar_spec__0_spec__0_spec__2_spec__4___closed__0));
v_a_1558_ = lean_array_uget(v_as_1534_, v_i_1536_);
if (!lean_is_scalar(v_a_1558_))
{
lean_object* v_val_1559_; lean_object* v___x_1561_; uint8_t v_isShared_1562_; uint8_t v_isSharedCheck_1623_; 
v_val_1559_ = lean_ctor_get(v_a_1558_, 0);
v_isSharedCheck_1623_ = !lean_is_exclusive(v_a_1558_);
if (v_isSharedCheck_1623_ == 0)
{
v___x_1561_ = v_a_1558_;
v_isShared_1562_ = v_isSharedCheck_1623_;
goto v_resetjp_1560_;
}
else
{
lean_inc(v_val_1559_);
lean_dec(v_a_1558_);
v___x_1561_ = lean_box(0);
v_isShared_1562_ = v_isSharedCheck_1623_;
goto v_resetjp_1560_;
}
v_resetjp_1560_:
{
uint8_t v___x_1563_; 
v___x_1563_ = l_Lean_LocalDecl_isImplementationDetail(v_val_1559_);
if (v___x_1563_ == 0)
{
lean_object* v___x_1564_; lean_object* v___y_1565_; uint8_t v___y_1566_; 
v___x_1564_ = l_Lean_LocalDecl_type(v_val_1559_);
{
struct lean_results_1 _res = l_Lean_Meta_matchEq_x3f(v___x_1564_, v___y_1538_, v___y_1539_, v___y_1540_, v___y_1541_);
v___y_1565_ = _res.v0;
v___y_1566_ = _res.v1;
}
if (v___y_1566_ == 0)
{
if (lean_obj_tag(v___y_1565_) == 1)
{
lean_object* v_val_1567_; lean_object* v___x_1569_; uint8_t v_isShared_1570_; uint8_t v_isSharedCheck_1621_; 
v_val_1567_ = lean_ctor_get(v___y_1565_, 0);
v_isSharedCheck_1621_ = !lean_is_exclusive(v___y_1565_);
if (v_isSharedCheck_1621_ == 0)
{
v___x_1569_ = v___y_1565_;
v_isShared_1570_ = v_isSharedCheck_1621_;
goto v_resetjp_1568_;
}
else
{
lean_inc(v_val_1567_);
lean_dec(v___y_1565_);
v___x_1569_ = lean_box(0);
v_isShared_1570_ = v_isSharedCheck_1621_;
goto v_resetjp_1568_;
}
v_resetjp_1568_:
{
lean_object* v_snd_1571_; lean_object* v___x_1573_; uint8_t v_isShared_1574_; uint8_t v_isSharedCheck_1619_; 
v_snd_1571_ = lean_ctor_get(v_val_1567_, 1);
v_isSharedCheck_1619_ = !lean_is_exclusive(v_val_1567_);
if (v_isSharedCheck_1619_ == 0)
{
lean_object* v_unused_1620_; 
v_unused_1620_ = lean_ctor_get(v_val_1567_, 0);
lean_dec(v_unused_1620_);
v___x_1573_ = v_val_1567_;
v_isShared_1574_ = v_isSharedCheck_1619_;
goto v_resetjp_1572_;
}
else
{
lean_inc(v_snd_1571_);
lean_dec(v_val_1567_);
v___x_1573_ = lean_box(0);
v_isShared_1574_ = v_isSharedCheck_1619_;
goto v_resetjp_1572_;
}
v_resetjp_1572_:
{
lean_object* v_fst_1575_; lean_object* v_snd_1576_; lean_object* v___x_1578_; uint8_t v_isShared_1579_; uint8_t v_isSharedCheck_1618_; 
v_fst_1575_ = lean_ctor_get(v_snd_1571_, 0);
v_snd_1576_ = lean_ctor_get(v_snd_1571_, 1);
v_isSharedCheck_1618_ = !lean_is_exclusive(v_snd_1571_);
if (v_isSharedCheck_1618_ == 0)
{
v___x_1578_ = v_snd_1571_;
v_isShared_1579_ = v_isSharedCheck_1618_;
goto v_resetjp_1577_;
}
else
{
lean_inc(v_snd_1576_);
lean_inc(v_fst_1575_);
lean_dec(v_snd_1571_);
v___x_1578_ = lean_box(0);
v_isShared_1579_ = v_isSharedCheck_1618_;
goto v_resetjp_1577_;
}
v_resetjp_1577_:
{
lean_object* v___y_1580_; uint8_t v___y_1581_; 
{
struct lean_results_1 _res = l_Lean_instantiateMVars___at___00Lean_Meta_substCore_spec__0___redArg(v_fst_1575_, v___y_1539_);
v___y_1580_ = _res.v0;
v___y_1581_ = _res.v1;
}
if (v___y_1581_ == 0)
{
lean_object* v___y_1582_; uint8_t v___y_1583_; 
{
struct lean_results_1 _res = l_Lean_instantiateMVars___at___00Lean_Meta_substCore_spec__0___redArg(v_snd_1576_, v___y_1539_);
v___y_1582_ = _res.v0;
v___y_1583_ = _res.v1;
}
if (v___y_1583_ == 0)
{
lean_object* v___y_1585_; uint8_t v___x_1601_; 
v___x_1601_ = l_Lean_Expr_isFVar(v___y_1582_);
if (v___x_1601_ == 0)
{
lean_del_object(v___x_1573_);
lean_del_object(v___x_1561_);
v___y_1585_ = v___y_1539_;
goto v___jp_1584_;
}
else
{
lean_object* v___x_1602_; uint8_t v___x_1603_; 
v___x_1602_ = l_Lean_Expr_fvarId_x21(v___y_1582_);
v___x_1603_ = l_Lean_instBEqFVarId_beq(v___x_1602_, v_x_1533_);
lean_dec(v___x_1602_);
if (v___x_1603_ == 0)
{
lean_del_object(v___x_1573_);
lean_del_object(v___x_1561_);
v___y_1585_ = v___y_1539_;
goto v___jp_1584_;
}
else
{
lean_object* v___y_1604_; uint8_t v___y_1605_; 
lean_inc(v_x_1533_);
lean_inc(v___y_1580_);
{
struct lean_results_1 _res = l_Lean_exprDependsOn___at___00Lean_Meta_substCore_spec__3___redArg(v___y_1580_, v_x_1533_, v___y_1539_);
v___y_1604_ = _res.v0;
v___y_1605_ = _res.v1;
}
if (v___y_1605_ == 0)
{
uint8_t v___x_1606_; 
v___x_1606_ = lean_unbox(v___y_1604_);
lean_dec(v___y_1604_);
if (v___x_1606_ == 0)
{
lean_object* v___x_1607_; lean_object* v___x_1608_; lean_object* v___x_1610_; 
lean_dec(v___y_1582_);
lean_dec(v___y_1580_);
lean_del_object(v___x_1578_);
lean_del_object(v___x_1569_);
lean_dec(v_x_1533_);
v___x_1607_ = l_Lean_LocalDecl_fvarId(v_val_1559_);
lean_dec(v_val_1559_);
v___x_1608_ = lean_box(v___x_1549_);
if (v_isShared_1574_ == 0)
{
lean_ctor_set(v___x_1573_, 1, v___x_1608_);
lean_ctor_set(v___x_1573_, 0, v___x_1607_);
v___x_1610_ = v___x_1573_;
goto v_reusejp_1609_;
}
else
{
lean_object* v_reuseFailAlloc_1614_; 
v_reuseFailAlloc_1614_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1614_, 0, v___x_1607_);
lean_ctor_set(v_reuseFailAlloc_1614_, 1, v___x_1608_);
v___x_1610_ = v_reuseFailAlloc_1614_;
goto v_reusejp_1609_;
}
v_reusejp_1609_:
{
lean_object* v___x_1612_; 
if (v_isShared_1562_ == 0)
{
lean_ctor_set(v___x_1561_, 0, v___x_1610_);
v___x_1612_ = v___x_1561_;
goto v_reusejp_1611_;
}
else
{
lean_object* v_reuseFailAlloc_1613_; 
v_reuseFailAlloc_1613_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1613_, 0, v___x_1610_);
v___x_1612_ = v_reuseFailAlloc_1613_;
goto v_reusejp_1611_;
}
v_reusejp_1611_:
{
v_a_1553_ = v___x_1612_;
goto v___jp_1552_;
}
}
}
else
{
lean_del_object(v___x_1573_);
lean_del_object(v___x_1561_);
v___y_1585_ = v___y_1539_;
goto v___jp_1584_;
}
}
else
{
uint8_t v_tag_1615_; 
lean_dec(v___y_1582_);
lean_dec(v___y_1580_);
lean_del_object(v___x_1578_);
lean_del_object(v___x_1573_);
lean_del_object(v___x_1569_);
lean_del_object(v___x_1561_);
lean_dec(v_val_1559_);
lean_dec(v_x_1533_);
v_tag_1615_ = 1;
struct lean_results_1 _res = {v___y_1604_, v_tag_1615_};
return _res;
}
}
}
v___jp_1584_:
{
uint8_t v___x_1586_; 
v___x_1586_ = l_Lean_Expr_isFVar(v___y_1580_);
if (v___x_1586_ == 0)
{
lean_dec(v___y_1582_);
lean_dec(v___y_1580_);
lean_del_object(v___x_1578_);
lean_del_object(v___x_1569_);
lean_dec(v_val_1559_);
v_a_1544_ = v___x_1557_;
goto v___jp_1543_;
}
else
{
lean_object* v___x_1587_; uint8_t v___x_1588_; 
v___x_1587_ = l_Lean_Expr_fvarId_x21(v___y_1580_);
lean_dec(v___y_1580_);
v___x_1588_ = l_Lean_instBEqFVarId_beq(v___x_1587_, v_x_1533_);
lean_dec(v___x_1587_);
if (v___x_1588_ == 0)
{
lean_dec(v___y_1582_);
lean_del_object(v___x_1578_);
lean_del_object(v___x_1569_);
lean_dec(v_val_1559_);
v_a_1544_ = v___x_1557_;
goto v___jp_1543_;
}
else
{
lean_object* v___y_1589_; uint8_t v___y_1590_; 
lean_inc(v_x_1533_);
{
struct lean_results_1 _res = l_Lean_exprDependsOn___at___00Lean_Meta_substCore_spec__3___redArg(v___y_1582_, v_x_1533_, v___y_1585_);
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
lean_object* v___x_1592_; lean_object* v___x_1593_; lean_object* v___x_1595_; 
lean_dec(v_x_1533_);
v___x_1592_ = l_Lean_LocalDecl_fvarId(v_val_1559_);
lean_dec(v_val_1559_);
v___x_1593_ = lean_box(v___x_1563_);
if (v_isShared_1579_ == 0)
{
lean_ctor_set(v___x_1578_, 1, v___x_1593_);
lean_ctor_set(v___x_1578_, 0, v___x_1592_);
v___x_1595_ = v___x_1578_;
goto v_reusejp_1594_;
}
else
{
lean_object* v_reuseFailAlloc_1599_; 
v_reuseFailAlloc_1599_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1599_, 0, v___x_1592_);
lean_ctor_set(v_reuseFailAlloc_1599_, 1, v___x_1593_);
v___x_1595_ = v_reuseFailAlloc_1599_;
goto v_reusejp_1594_;
}
v_reusejp_1594_:
{
lean_object* v___x_1597_; 
if (v_isShared_1570_ == 0)
{
lean_ctor_set(v___x_1569_, 0, v___x_1595_);
v___x_1597_ = v___x_1569_;
goto v_reusejp_1596_;
}
else
{
lean_object* v_reuseFailAlloc_1598_; 
v_reuseFailAlloc_1598_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1598_, 0, v___x_1595_);
v___x_1597_ = v_reuseFailAlloc_1598_;
goto v_reusejp_1596_;
}
v_reusejp_1596_:
{
v_a_1553_ = v___x_1597_;
goto v___jp_1552_;
}
}
}
else
{
lean_del_object(v___x_1578_);
lean_del_object(v___x_1569_);
lean_dec(v_val_1559_);
v_a_1544_ = v___x_1557_;
goto v___jp_1543_;
}
}
else
{
uint8_t v_tag_1600_; 
lean_del_object(v___x_1578_);
lean_del_object(v___x_1569_);
lean_dec(v_val_1559_);
lean_dec(v_x_1533_);
v_tag_1600_ = 1;
struct lean_results_1 _res = {v___y_1589_, v_tag_1600_};
return _res;
}
}
}
}
}
else
{
uint8_t v_tag_1616_; 
lean_dec(v___y_1580_);
lean_del_object(v___x_1578_);
lean_del_object(v___x_1573_);
lean_del_object(v___x_1569_);
lean_del_object(v___x_1561_);
lean_dec(v_val_1559_);
lean_dec(v_x_1533_);
v_tag_1616_ = 1;
struct lean_results_1 _res = {v___y_1582_, v_tag_1616_};
return _res;
}
}
else
{
uint8_t v_tag_1617_; 
lean_del_object(v___x_1578_);
lean_dec(v_snd_1576_);
lean_del_object(v___x_1573_);
lean_del_object(v___x_1569_);
lean_del_object(v___x_1561_);
lean_dec(v_val_1559_);
lean_dec(v_x_1533_);
v_tag_1617_ = 1;
struct lean_results_1 _res = {v___y_1580_, v_tag_1617_};
return _res;
}
}
}
}
}
else
{
lean_dec(v___y_1565_);
lean_del_object(v___x_1561_);
lean_dec(v_val_1559_);
v_a_1544_ = v___x_1557_;
goto v___jp_1543_;
}
}
else
{
uint8_t v_tag_1622_; 
lean_del_object(v___x_1561_);
lean_dec(v_val_1559_);
lean_dec(v_x_1533_);
v_tag_1622_ = 1;
struct lean_results_1 _res = {v___y_1565_, v_tag_1622_};
return _res;
}
}
else
{
lean_del_object(v___x_1561_);
lean_dec(v_val_1559_);
v_a_1544_ = v___x_1557_;
goto v___jp_1543_;
}
}
}
else
{
v_a_1544_ = v___x_1557_;
goto v___jp_1543_;
}
v___jp_1552_:
{
lean_object* v___x_1554_; lean_object* v___x_1555_; uint8_t v_tag_1556_; 
v___x_1554_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1554_, 0, v_a_1553_);
v___x_1555_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1555_, 0, v___x_1554_);
lean_ctor_set(v___x_1555_, 1, v___x_1551_);
v_tag_1556_ = 0;
struct lean_results_1 _res = {v___x_1555_, v_tag_1556_};
return _res;
}
}
v___jp_1543_:
{
size_t v___x_1545_; size_t v___x_1546_; 
v___x_1545_ = ((size_t)1ULL);
v___x_1546_ = lean_usize_add(v_i_1536_, v___x_1545_);
lean_inc_ref(v_a_1544_);
v_i_1536_ = v___x_1546_;
v_b_1537_ = v_a_1544_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_findSomeM_x3f___at___00Lean_LocalContext_findDeclM_x3f___at___00Lean_Meta_substVar_spec__0_spec__0_spec__2_spec__4___boxed(lean_object* v_x_1624_, lean_object* v_as_1625_, lean_object* v_sz_1626_, lean_object* v_i_1627_, lean_object* v_b_1628_, lean_object* v___y_1629_, lean_object* v___y_1630_, lean_object* v___y_1631_, lean_object* v___y_1632_, lean_object* v___y_1633_){
_start:
{
size_t v_sz_boxed_1634_; size_t v_i_boxed_1635_; lean_object* v_res_1636_; 
v_sz_boxed_1634_ = lean_unbox_usize(v_sz_1626_);
lean_dec(v_sz_1626_);
v_i_boxed_1635_ = lean_unbox_usize(v_i_1627_);
lean_dec(v_i_1627_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_findSomeM_x3f___at___00Lean_LocalContext_findDeclM_x3f___at___00Lean_Meta_substVar_spec__0_spec__0_spec__2_spec__4(v_x_1624_, v_as_1625_, v_sz_boxed_1634_, v_i_boxed_1635_, v_b_1628_, v___y_1629_, v___y_1630_, v___y_1631_, v___y_1632_);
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
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_findSomeM_x3f___at___00Lean_LocalContext_findDeclM_x3f___at___00Lean_Meta_substVar_spec__0_spec__0_spec__2(lean_object* v_x_1637_, lean_object* v_as_1638_, size_t v_sz_1639_, size_t v_i_1640_, lean_object* v_b_1641_, lean_object* v___y_1642_, lean_object* v___y_1643_, lean_object* v___y_1644_, lean_object* v___y_1645_){
_start:
{
lean_object* v_a_1648_; uint8_t v___x_1653_; 
v___x_1653_ = lean_usize_dec_lt(v_i_1640_, v_sz_1639_);
if (v___x_1653_ == 0)
{
uint8_t v_tag_1654_; 
lean_dec(v_x_1637_);
v_tag_1654_ = 0;
struct lean_results_1 _res = {v_b_1641_, v_tag_1654_};
return _res;
}
else
{
lean_object* v___x_1655_; lean_object* v_a_1657_; lean_object* v___x_1661_; lean_object* v_a_1662_; 
lean_dec_ref(v_b_1641_);
v___x_1655_ = lean_box(0);
v___x_1661_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_findSomeM_x3f___at___00Lean_LocalContext_findDeclM_x3f___at___00Lean_Meta_substVar_spec__0_spec__0_spec__2_spec__4___closed__0));
v_a_1662_ = lean_array_uget(v_as_1638_, v_i_1640_);
if (!lean_is_scalar(v_a_1662_))
{
lean_object* v_val_1663_; lean_object* v___x_1665_; uint8_t v_isShared_1666_; uint8_t v_isSharedCheck_1727_; 
v_val_1663_ = lean_ctor_get(v_a_1662_, 0);
v_isSharedCheck_1727_ = !lean_is_exclusive(v_a_1662_);
if (v_isSharedCheck_1727_ == 0)
{
v___x_1665_ = v_a_1662_;
v_isShared_1666_ = v_isSharedCheck_1727_;
goto v_resetjp_1664_;
}
else
{
lean_inc(v_val_1663_);
lean_dec(v_a_1662_);
v___x_1665_ = lean_box(0);
v_isShared_1666_ = v_isSharedCheck_1727_;
goto v_resetjp_1664_;
}
v_resetjp_1664_:
{
uint8_t v___x_1667_; 
v___x_1667_ = l_Lean_LocalDecl_isImplementationDetail(v_val_1663_);
if (v___x_1667_ == 0)
{
lean_object* v___x_1668_; lean_object* v___y_1669_; uint8_t v___y_1670_; 
v___x_1668_ = l_Lean_LocalDecl_type(v_val_1663_);
{
struct lean_results_1 _res = l_Lean_Meta_matchEq_x3f(v___x_1668_, v___y_1642_, v___y_1643_, v___y_1644_, v___y_1645_);
v___y_1669_ = _res.v0;
v___y_1670_ = _res.v1;
}
if (v___y_1670_ == 0)
{
if (lean_obj_tag(v___y_1669_) == 1)
{
lean_object* v_val_1671_; lean_object* v___x_1673_; uint8_t v_isShared_1674_; uint8_t v_isSharedCheck_1725_; 
v_val_1671_ = lean_ctor_get(v___y_1669_, 0);
v_isSharedCheck_1725_ = !lean_is_exclusive(v___y_1669_);
if (v_isSharedCheck_1725_ == 0)
{
v___x_1673_ = v___y_1669_;
v_isShared_1674_ = v_isSharedCheck_1725_;
goto v_resetjp_1672_;
}
else
{
lean_inc(v_val_1671_);
lean_dec(v___y_1669_);
v___x_1673_ = lean_box(0);
v_isShared_1674_ = v_isSharedCheck_1725_;
goto v_resetjp_1672_;
}
v_resetjp_1672_:
{
lean_object* v_snd_1675_; lean_object* v___x_1677_; uint8_t v_isShared_1678_; uint8_t v_isSharedCheck_1723_; 
v_snd_1675_ = lean_ctor_get(v_val_1671_, 1);
v_isSharedCheck_1723_ = !lean_is_exclusive(v_val_1671_);
if (v_isSharedCheck_1723_ == 0)
{
lean_object* v_unused_1724_; 
v_unused_1724_ = lean_ctor_get(v_val_1671_, 0);
lean_dec(v_unused_1724_);
v___x_1677_ = v_val_1671_;
v_isShared_1678_ = v_isSharedCheck_1723_;
goto v_resetjp_1676_;
}
else
{
lean_inc(v_snd_1675_);
lean_dec(v_val_1671_);
v___x_1677_ = lean_box(0);
v_isShared_1678_ = v_isSharedCheck_1723_;
goto v_resetjp_1676_;
}
v_resetjp_1676_:
{
lean_object* v_fst_1679_; lean_object* v_snd_1680_; lean_object* v___x_1682_; uint8_t v_isShared_1683_; uint8_t v_isSharedCheck_1722_; 
v_fst_1679_ = lean_ctor_get(v_snd_1675_, 0);
v_snd_1680_ = lean_ctor_get(v_snd_1675_, 1);
v_isSharedCheck_1722_ = !lean_is_exclusive(v_snd_1675_);
if (v_isSharedCheck_1722_ == 0)
{
v___x_1682_ = v_snd_1675_;
v_isShared_1683_ = v_isSharedCheck_1722_;
goto v_resetjp_1681_;
}
else
{
lean_inc(v_snd_1680_);
lean_inc(v_fst_1679_);
lean_dec(v_snd_1675_);
v___x_1682_ = lean_box(0);
v_isShared_1683_ = v_isSharedCheck_1722_;
goto v_resetjp_1681_;
}
v_resetjp_1681_:
{
lean_object* v___y_1684_; uint8_t v___y_1685_; 
{
struct lean_results_1 _res = l_Lean_instantiateMVars___at___00Lean_Meta_substCore_spec__0___redArg(v_fst_1679_, v___y_1643_);
v___y_1684_ = _res.v0;
v___y_1685_ = _res.v1;
}
if (v___y_1685_ == 0)
{
lean_object* v___y_1686_; uint8_t v___y_1687_; 
{
struct lean_results_1 _res = l_Lean_instantiateMVars___at___00Lean_Meta_substCore_spec__0___redArg(v_snd_1680_, v___y_1643_);
v___y_1686_ = _res.v0;
v___y_1687_ = _res.v1;
}
if (v___y_1687_ == 0)
{
lean_object* v___y_1689_; uint8_t v___x_1705_; 
v___x_1705_ = l_Lean_Expr_isFVar(v___y_1686_);
if (v___x_1705_ == 0)
{
lean_del_object(v___x_1677_);
lean_del_object(v___x_1665_);
v___y_1689_ = v___y_1643_;
goto v___jp_1688_;
}
else
{
lean_object* v___x_1706_; uint8_t v___x_1707_; 
v___x_1706_ = l_Lean_Expr_fvarId_x21(v___y_1686_);
v___x_1707_ = l_Lean_instBEqFVarId_beq(v___x_1706_, v_x_1637_);
lean_dec(v___x_1706_);
if (v___x_1707_ == 0)
{
lean_del_object(v___x_1677_);
lean_del_object(v___x_1665_);
v___y_1689_ = v___y_1643_;
goto v___jp_1688_;
}
else
{
lean_object* v___y_1708_; uint8_t v___y_1709_; 
lean_inc(v_x_1637_);
lean_inc(v___y_1684_);
{
struct lean_results_1 _res = l_Lean_exprDependsOn___at___00Lean_Meta_substCore_spec__3___redArg(v___y_1684_, v_x_1637_, v___y_1643_);
v___y_1708_ = _res.v0;
v___y_1709_ = _res.v1;
}
if (v___y_1709_ == 0)
{
uint8_t v___x_1710_; 
v___x_1710_ = lean_unbox(v___y_1708_);
lean_dec(v___y_1708_);
if (v___x_1710_ == 0)
{
lean_object* v___x_1711_; lean_object* v___x_1712_; lean_object* v___x_1714_; 
lean_dec(v___y_1686_);
lean_dec(v___y_1684_);
lean_del_object(v___x_1682_);
lean_del_object(v___x_1673_);
lean_dec(v_x_1637_);
v___x_1711_ = l_Lean_LocalDecl_fvarId(v_val_1663_);
lean_dec(v_val_1663_);
v___x_1712_ = lean_box(v___x_1653_);
if (v_isShared_1678_ == 0)
{
lean_ctor_set(v___x_1677_, 1, v___x_1712_);
lean_ctor_set(v___x_1677_, 0, v___x_1711_);
v___x_1714_ = v___x_1677_;
goto v_reusejp_1713_;
}
else
{
lean_object* v_reuseFailAlloc_1718_; 
v_reuseFailAlloc_1718_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1718_, 0, v___x_1711_);
lean_ctor_set(v_reuseFailAlloc_1718_, 1, v___x_1712_);
v___x_1714_ = v_reuseFailAlloc_1718_;
goto v_reusejp_1713_;
}
v_reusejp_1713_:
{
lean_object* v___x_1716_; 
if (v_isShared_1666_ == 0)
{
lean_ctor_set(v___x_1665_, 0, v___x_1714_);
v___x_1716_ = v___x_1665_;
goto v_reusejp_1715_;
}
else
{
lean_object* v_reuseFailAlloc_1717_; 
v_reuseFailAlloc_1717_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1717_, 0, v___x_1714_);
v___x_1716_ = v_reuseFailAlloc_1717_;
goto v_reusejp_1715_;
}
v_reusejp_1715_:
{
v_a_1657_ = v___x_1716_;
goto v___jp_1656_;
}
}
}
else
{
lean_del_object(v___x_1677_);
lean_del_object(v___x_1665_);
v___y_1689_ = v___y_1643_;
goto v___jp_1688_;
}
}
else
{
uint8_t v_tag_1719_; 
lean_dec(v___y_1686_);
lean_dec(v___y_1684_);
lean_del_object(v___x_1682_);
lean_del_object(v___x_1677_);
lean_del_object(v___x_1673_);
lean_del_object(v___x_1665_);
lean_dec(v_val_1663_);
lean_dec(v_x_1637_);
v_tag_1719_ = 1;
struct lean_results_1 _res = {v___y_1708_, v_tag_1719_};
return _res;
}
}
}
v___jp_1688_:
{
uint8_t v___x_1690_; 
v___x_1690_ = l_Lean_Expr_isFVar(v___y_1684_);
if (v___x_1690_ == 0)
{
lean_dec(v___y_1686_);
lean_dec(v___y_1684_);
lean_del_object(v___x_1682_);
lean_del_object(v___x_1673_);
lean_dec(v_val_1663_);
v_a_1648_ = v___x_1661_;
goto v___jp_1647_;
}
else
{
lean_object* v___x_1691_; uint8_t v___x_1692_; 
v___x_1691_ = l_Lean_Expr_fvarId_x21(v___y_1684_);
lean_dec(v___y_1684_);
v___x_1692_ = l_Lean_instBEqFVarId_beq(v___x_1691_, v_x_1637_);
lean_dec(v___x_1691_);
if (v___x_1692_ == 0)
{
lean_dec(v___y_1686_);
lean_del_object(v___x_1682_);
lean_del_object(v___x_1673_);
lean_dec(v_val_1663_);
v_a_1648_ = v___x_1661_;
goto v___jp_1647_;
}
else
{
lean_object* v___y_1693_; uint8_t v___y_1694_; 
lean_inc(v_x_1637_);
{
struct lean_results_1 _res = l_Lean_exprDependsOn___at___00Lean_Meta_substCore_spec__3___redArg(v___y_1686_, v_x_1637_, v___y_1689_);
v___y_1693_ = _res.v0;
v___y_1694_ = _res.v1;
}
if (v___y_1694_ == 0)
{
uint8_t v___x_1695_; 
v___x_1695_ = lean_unbox(v___y_1693_);
lean_dec(v___y_1693_);
if (v___x_1695_ == 0)
{
lean_object* v___x_1696_; lean_object* v___x_1697_; lean_object* v___x_1699_; 
lean_dec(v_x_1637_);
v___x_1696_ = l_Lean_LocalDecl_fvarId(v_val_1663_);
lean_dec(v_val_1663_);
v___x_1697_ = lean_box(v___x_1667_);
if (v_isShared_1683_ == 0)
{
lean_ctor_set(v___x_1682_, 1, v___x_1697_);
lean_ctor_set(v___x_1682_, 0, v___x_1696_);
v___x_1699_ = v___x_1682_;
goto v_reusejp_1698_;
}
else
{
lean_object* v_reuseFailAlloc_1703_; 
v_reuseFailAlloc_1703_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1703_, 0, v___x_1696_);
lean_ctor_set(v_reuseFailAlloc_1703_, 1, v___x_1697_);
v___x_1699_ = v_reuseFailAlloc_1703_;
goto v_reusejp_1698_;
}
v_reusejp_1698_:
{
lean_object* v___x_1701_; 
if (v_isShared_1674_ == 0)
{
lean_ctor_set(v___x_1673_, 0, v___x_1699_);
v___x_1701_ = v___x_1673_;
goto v_reusejp_1700_;
}
else
{
lean_object* v_reuseFailAlloc_1702_; 
v_reuseFailAlloc_1702_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1702_, 0, v___x_1699_);
v___x_1701_ = v_reuseFailAlloc_1702_;
goto v_reusejp_1700_;
}
v_reusejp_1700_:
{
v_a_1657_ = v___x_1701_;
goto v___jp_1656_;
}
}
}
else
{
lean_del_object(v___x_1682_);
lean_del_object(v___x_1673_);
lean_dec(v_val_1663_);
v_a_1648_ = v___x_1661_;
goto v___jp_1647_;
}
}
else
{
uint8_t v_tag_1704_; 
lean_del_object(v___x_1682_);
lean_del_object(v___x_1673_);
lean_dec(v_val_1663_);
lean_dec(v_x_1637_);
v_tag_1704_ = 1;
struct lean_results_1 _res = {v___y_1693_, v_tag_1704_};
return _res;
}
}
}
}
}
else
{
uint8_t v_tag_1720_; 
lean_dec(v___y_1684_);
lean_del_object(v___x_1682_);
lean_del_object(v___x_1677_);
lean_del_object(v___x_1673_);
lean_del_object(v___x_1665_);
lean_dec(v_val_1663_);
lean_dec(v_x_1637_);
v_tag_1720_ = 1;
struct lean_results_1 _res = {v___y_1686_, v_tag_1720_};
return _res;
}
}
else
{
uint8_t v_tag_1721_; 
lean_del_object(v___x_1682_);
lean_dec(v_snd_1680_);
lean_del_object(v___x_1677_);
lean_del_object(v___x_1673_);
lean_del_object(v___x_1665_);
lean_dec(v_val_1663_);
lean_dec(v_x_1637_);
v_tag_1721_ = 1;
struct lean_results_1 _res = {v___y_1684_, v_tag_1721_};
return _res;
}
}
}
}
}
else
{
lean_dec(v___y_1669_);
lean_del_object(v___x_1665_);
lean_dec(v_val_1663_);
v_a_1648_ = v___x_1661_;
goto v___jp_1647_;
}
}
else
{
uint8_t v_tag_1726_; 
lean_del_object(v___x_1665_);
lean_dec(v_val_1663_);
lean_dec(v_x_1637_);
v_tag_1726_ = 1;
struct lean_results_1 _res = {v___y_1669_, v_tag_1726_};
return _res;
}
}
else
{
lean_del_object(v___x_1665_);
lean_dec(v_val_1663_);
v_a_1648_ = v___x_1661_;
goto v___jp_1647_;
}
}
}
else
{
v_a_1648_ = v___x_1661_;
goto v___jp_1647_;
}
v___jp_1656_:
{
lean_object* v___x_1658_; lean_object* v___x_1659_; uint8_t v_tag_1660_; 
v___x_1658_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1658_, 0, v_a_1657_);
v___x_1659_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1659_, 0, v___x_1658_);
lean_ctor_set(v___x_1659_, 1, v___x_1655_);
v_tag_1660_ = 0;
struct lean_results_1 _res = {v___x_1659_, v_tag_1660_};
return _res;
}
}
v___jp_1647_:
{
size_t v___x_1649_; size_t v___x_1650_; 
v___x_1649_ = ((size_t)1ULL);
v___x_1650_ = lean_usize_add(v_i_1640_, v___x_1649_);
lean_inc_ref(v_a_1648_);
return l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_findSomeM_x3f___at___00Lean_LocalContext_findDeclM_x3f___at___00Lean_Meta_substVar_spec__0_spec__0_spec__2_spec__4(v_x_1637_, v_as_1638_, v_sz_1639_, v___x_1650_, v_a_1648_, v___y_1642_, v___y_1643_, v___y_1644_, v___y_1645_);
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_findSomeM_x3f___at___00Lean_LocalContext_findDeclM_x3f___at___00Lean_Meta_substVar_spec__0_spec__0_spec__2___boxed(lean_object* v_x_1728_, lean_object* v_as_1729_, lean_object* v_sz_1730_, lean_object* v_i_1731_, lean_object* v_b_1732_, lean_object* v___y_1733_, lean_object* v___y_1734_, lean_object* v___y_1735_, lean_object* v___y_1736_, lean_object* v___y_1737_){
_start:
{
size_t v_sz_boxed_1738_; size_t v_i_boxed_1739_; lean_object* v_res_1740_; 
v_sz_boxed_1738_ = lean_unbox_usize(v_sz_1730_);
lean_dec(v_sz_1730_);
v_i_boxed_1739_ = lean_unbox_usize(v_i_1731_);
lean_dec(v_i_1731_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_findSomeM_x3f___at___00Lean_LocalContext_findDeclM_x3f___at___00Lean_Meta_substVar_spec__0_spec__0_spec__2(v_x_1728_, v_as_1729_, v_sz_boxed_1738_, v_i_boxed_1739_, v_b_1732_, v___y_1733_, v___y_1734_, v___y_1735_, v___y_1736_);
v_res_1740_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1740_, 0, _res.v0);
}
lean_dec(v___y_1736_);
lean_dec_ref(v___y_1735_);
lean_dec(v___y_1734_);
lean_dec_ref(v___y_1733_);
lean_dec_ref(v_as_1729_);
return v_res_1740_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_PersistentArray_findSomeMAux___at___00Lean_PersistentArray_findSomeM_x3f___at___00Lean_LocalContext_findDeclM_x3f___at___00Lean_Meta_substVar_spec__0_spec__0_spec__1(lean_object* v_x_1741_, lean_object* v_x_1742_, lean_object* v___y_1743_, lean_object* v___y_1744_, lean_object* v___y_1745_, lean_object* v___y_1746_){
_start:
{
if (lean_ptr_tag(v_x_1742_) == 0)
{
lean_object* v_cs_1748_; lean_object* v___x_1749_; lean_object* v___x_1750_; size_t v_sz_1751_; size_t v___x_1752_; lean_object* v___y_1753_; uint8_t v___y_1754_; 
v_cs_1748_ = lean_ctor_get(v_x_1742_, 0);
v___x_1749_ = lean_box(0);
v___x_1750_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_findSomeM_x3f___at___00Lean_LocalContext_findDeclM_x3f___at___00Lean_Meta_substVar_spec__0_spec__0_spec__2_spec__4___closed__0));
v_sz_1751_ = lean_array_size(v_cs_1748_);
v___x_1752_ = ((size_t)0ULL);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_findSomeMAux___at___00Lean_PersistentArray_findSomeM_x3f___at___00Lean_LocalContext_findDeclM_x3f___at___00Lean_Meta_substVar_spec__0_spec__0_spec__1_spec__2(v_x_1741_, v_cs_1748_, v_sz_1751_, v___x_1752_, v___x_1750_, v___y_1743_, v___y_1744_, v___y_1745_, v___y_1746_);
v___y_1753_ = _res.v0;
v___y_1754_ = _res.v1;
}
if (v___y_1754_ == 0)
{
lean_object* v_fst_1755_; 
v_fst_1755_ = lean_ctor_get(v___y_1753_, 0);
lean_inc(v_fst_1755_);
lean_dec(v___y_1753_);
if (!lean_is_scalar(v_fst_1755_))
{
lean_object* v_val_1757_; uint8_t v_tag_1758_; 
v_val_1757_ = lean_ctor_get(v_fst_1755_, 0);
lean_inc(v_val_1757_);
lean_dec_ref_known(v_fst_1755_, 1);
v_tag_1758_ = 0;
struct lean_results_1 _res = {v_val_1757_, v_tag_1758_};
return _res;
}
else
{
uint8_t v_tag_1756_; 
v_tag_1756_ = 0;
struct lean_results_1 _res = {v___x_1749_, v_tag_1756_};
return _res;
}
}
else
{
uint8_t v_tag_1759_; 
v_tag_1759_ = 1;
struct lean_results_1 _res = {v___y_1753_, v_tag_1759_};
return _res;
}
}
else
{
lean_object* v_vs_1760_; lean_object* v___x_1761_; lean_object* v___x_1762_; size_t v_sz_1763_; size_t v___x_1764_; lean_object* v___y_1765_; uint8_t v___y_1766_; 
v_vs_1760_ = lean_ctor_get(v_x_1742_, 0);
v___x_1761_ = lean_box(0);
v___x_1762_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_findSomeM_x3f___at___00Lean_LocalContext_findDeclM_x3f___at___00Lean_Meta_substVar_spec__0_spec__0_spec__2_spec__4___closed__0));
v_sz_1763_ = lean_array_size(v_vs_1760_);
v___x_1764_ = ((size_t)0ULL);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_findSomeM_x3f___at___00Lean_LocalContext_findDeclM_x3f___at___00Lean_Meta_substVar_spec__0_spec__0_spec__2(v_x_1741_, v_vs_1760_, v_sz_1763_, v___x_1764_, v___x_1762_, v___y_1743_, v___y_1744_, v___y_1745_, v___y_1746_);
v___y_1765_ = _res.v0;
v___y_1766_ = _res.v1;
}
if (v___y_1766_ == 0)
{
lean_object* v_fst_1767_; 
v_fst_1767_ = lean_ctor_get(v___y_1765_, 0);
lean_inc(v_fst_1767_);
lean_dec(v___y_1765_);
if (!lean_is_scalar(v_fst_1767_))
{
lean_object* v_val_1769_; uint8_t v_tag_1770_; 
v_val_1769_ = lean_ctor_get(v_fst_1767_, 0);
lean_inc(v_val_1769_);
lean_dec_ref_known(v_fst_1767_, 1);
v_tag_1770_ = 0;
struct lean_results_1 _res = {v_val_1769_, v_tag_1770_};
return _res;
}
else
{
uint8_t v_tag_1768_; 
v_tag_1768_ = 0;
struct lean_results_1 _res = {v___x_1761_, v_tag_1768_};
return _res;
}
}
else
{
uint8_t v_tag_1771_; 
v_tag_1771_ = 1;
struct lean_results_1 _res = {v___y_1765_, v_tag_1771_};
return _res;
}
}
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_findSomeMAux___at___00Lean_PersistentArray_findSomeM_x3f___at___00Lean_LocalContext_findDeclM_x3f___at___00Lean_Meta_substVar_spec__0_spec__0_spec__1_spec__2(lean_object* v_x_1772_, lean_object* v_as_1773_, size_t v_sz_1774_, size_t v_i_1775_, lean_object* v_b_1776_, lean_object* v___y_1777_, lean_object* v___y_1778_, lean_object* v___y_1779_, lean_object* v___y_1780_){
_start:
{
uint8_t v___x_1782_; 
v___x_1782_ = lean_usize_dec_lt(v_i_1775_, v_sz_1774_);
if (v___x_1782_ == 0)
{
uint8_t v_tag_1783_; 
lean_dec(v_x_1772_);
v_tag_1783_ = 0;
struct lean_results_1 _res = {v_b_1776_, v_tag_1783_};
return _res;
}
else
{
lean_object* v___x_1784_; lean_object* v___x_1785_; lean_object* v_a_1786_; lean_object* v___y_1787_; uint8_t v___y_1788_; 
lean_dec_ref(v_b_1776_);
v___x_1784_ = lean_box(0);
v___x_1785_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_findSomeM_x3f___at___00Lean_LocalContext_findDeclM_x3f___at___00Lean_Meta_substVar_spec__0_spec__0_spec__2_spec__4___closed__0));
v_a_1786_ = lean_array_uget_borrowed(v_as_1773_, v_i_1775_);
lean_inc(v_x_1772_);
{
struct lean_results_1 _res = l_Lean_PersistentArray_findSomeMAux___at___00Lean_PersistentArray_findSomeM_x3f___at___00Lean_LocalContext_findDeclM_x3f___at___00Lean_Meta_substVar_spec__0_spec__0_spec__1(v_x_1772_, v_a_1786_, v___y_1777_, v___y_1778_, v___y_1779_, v___y_1780_);
v___y_1787_ = _res.v0;
v___y_1788_ = _res.v1;
}
if (v___y_1788_ == 0)
{
if (!lean_is_scalar(v___y_1787_))
{
lean_object* v___x_1793_; lean_object* v___x_1794_; uint8_t v_tag_1795_; 
lean_dec(v_x_1772_);
v___x_1793_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1793_, 0, v___y_1787_);
v___x_1794_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1794_, 0, v___x_1793_);
lean_ctor_set(v___x_1794_, 1, v___x_1784_);
v_tag_1795_ = 0;
struct lean_results_1 _res = {v___x_1794_, v_tag_1795_};
return _res;
}
else
{
size_t v___x_1789_; size_t v___x_1790_; 
v___x_1789_ = ((size_t)1ULL);
v___x_1790_ = lean_usize_add(v_i_1775_, v___x_1789_);
v_i_1775_ = v___x_1790_;
v_b_1776_ = v___x_1785_;
goto _start;
}
}
else
{
uint8_t v_tag_1796_; 
lean_dec(v_x_1772_);
v_tag_1796_ = 1;
struct lean_results_1 _res = {v___y_1787_, v_tag_1796_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_findSomeMAux___at___00Lean_PersistentArray_findSomeM_x3f___at___00Lean_LocalContext_findDeclM_x3f___at___00Lean_Meta_substVar_spec__0_spec__0_spec__1_spec__2___boxed(lean_object* v_x_1797_, lean_object* v_as_1798_, lean_object* v_sz_1799_, lean_object* v_i_1800_, lean_object* v_b_1801_, lean_object* v___y_1802_, lean_object* v___y_1803_, lean_object* v___y_1804_, lean_object* v___y_1805_, lean_object* v___y_1806_){
_start:
{
size_t v_sz_boxed_1807_; size_t v_i_boxed_1808_; lean_object* v_res_1809_; 
v_sz_boxed_1807_ = lean_unbox_usize(v_sz_1799_);
lean_dec(v_sz_1799_);
v_i_boxed_1808_ = lean_unbox_usize(v_i_1800_);
lean_dec(v_i_1800_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_findSomeMAux___at___00Lean_PersistentArray_findSomeM_x3f___at___00Lean_LocalContext_findDeclM_x3f___at___00Lean_Meta_substVar_spec__0_spec__0_spec__1_spec__2(v_x_1797_, v_as_1798_, v_sz_boxed_1807_, v_i_boxed_1808_, v_b_1801_, v___y_1802_, v___y_1803_, v___y_1804_, v___y_1805_);
v_res_1809_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1809_, 0, _res.v0);
}
lean_dec(v___y_1805_);
lean_dec_ref(v___y_1804_);
lean_dec(v___y_1803_);
lean_dec_ref(v___y_1802_);
lean_dec_ref(v_as_1798_);
return v_res_1809_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_findSomeMAux___at___00Lean_PersistentArray_findSomeM_x3f___at___00Lean_LocalContext_findDeclM_x3f___at___00Lean_Meta_substVar_spec__0_spec__0_spec__1___boxed(lean_object* v_x_1810_, lean_object* v_x_1811_, lean_object* v___y_1812_, lean_object* v___y_1813_, lean_object* v___y_1814_, lean_object* v___y_1815_, lean_object* v___y_1816_){
_start:
{
lean_object* v_res_1817_; 
{
struct lean_results_1 _res = l_Lean_PersistentArray_findSomeMAux___at___00Lean_PersistentArray_findSomeM_x3f___at___00Lean_LocalContext_findDeclM_x3f___at___00Lean_Meta_substVar_spec__0_spec__0_spec__1(v_x_1810_, v_x_1811_, v___y_1812_, v___y_1813_, v___y_1814_, v___y_1815_);
v_res_1817_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1817_, 0, _res.v0);
}
lean_dec(v___y_1815_);
lean_dec_ref(v___y_1814_);
lean_dec(v___y_1813_);
lean_dec_ref(v___y_1812_);
lean_dec_ref(v_x_1811_);
return v_res_1817_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_PersistentArray_findSomeM_x3f___at___00Lean_LocalContext_findDeclM_x3f___at___00Lean_Meta_substVar_spec__0_spec__0(lean_object* v_x_1818_, lean_object* v_t_1819_, lean_object* v___y_1820_, lean_object* v___y_1821_, lean_object* v___y_1822_, lean_object* v___y_1823_){
_start:
{
lean_object* v_root_1825_; lean_object* v_tail_1826_; lean_object* v___y_1827_; uint8_t v___y_1828_; 
v_root_1825_ = lean_ctor_get(v_t_1819_, 0);
v_tail_1826_ = lean_ctor_get(v_t_1819_, 1);
lean_inc(v_x_1818_);
{
struct lean_results_1 _res = l_Lean_PersistentArray_findSomeMAux___at___00Lean_PersistentArray_findSomeM_x3f___at___00Lean_LocalContext_findDeclM_x3f___at___00Lean_Meta_substVar_spec__0_spec__0_spec__1(v_x_1818_, v_root_1825_, v___y_1820_, v___y_1821_, v___y_1822_, v___y_1823_);
v___y_1827_ = _res.v0;
v___y_1828_ = _res.v1;
}
if (v___y_1828_ == 0)
{
if (!lean_is_scalar(v___y_1827_))
{
lean_dec(v_x_1818_);
struct lean_results_1 _res = {v___y_1827_, v___y_1828_};
return _res;
}
else
{
lean_object* v___x_1829_; size_t v_sz_1830_; size_t v___x_1831_; lean_object* v___y_1832_; uint8_t v___y_1833_; 
v___x_1829_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_findSomeM_x3f___at___00Lean_LocalContext_findDeclM_x3f___at___00Lean_Meta_substVar_spec__0_spec__0_spec__2_spec__4___closed__0));
v_sz_1830_ = lean_array_size(v_tail_1826_);
v___x_1831_ = ((size_t)0ULL);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_findSomeM_x3f___at___00Lean_LocalContext_findDeclM_x3f___at___00Lean_Meta_substVar_spec__0_spec__0_spec__2(v_x_1818_, v_tail_1826_, v_sz_1830_, v___x_1831_, v___x_1829_, v___y_1820_, v___y_1821_, v___y_1822_, v___y_1823_);
v___y_1832_ = _res.v0;
v___y_1833_ = _res.v1;
}
if (v___y_1833_ == 0)
{
lean_object* v_fst_1834_; 
v_fst_1834_ = lean_ctor_get(v___y_1832_, 0);
lean_inc(v_fst_1834_);
lean_dec(v___y_1832_);
if (!lean_is_scalar(v_fst_1834_))
{
lean_object* v_val_1836_; uint8_t v_tag_1837_; 
v_val_1836_ = lean_ctor_get(v_fst_1834_, 0);
lean_inc(v_val_1836_);
lean_dec_ref_known(v_fst_1834_, 1);
v_tag_1837_ = 0;
struct lean_results_1 _res = {v_val_1836_, v_tag_1837_};
return _res;
}
else
{
uint8_t v_tag_1835_; 
v_tag_1835_ = 0;
struct lean_results_1 _res = {v___y_1827_, v_tag_1835_};
return _res;
}
}
else
{
uint8_t v_tag_1838_; 
v_tag_1838_ = 1;
struct lean_results_1 _res = {v___y_1832_, v_tag_1838_};
return _res;
}
}
}
else
{
lean_dec(v_x_1818_);
struct lean_results_1 _res = {v___y_1827_, v___y_1828_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_findSomeM_x3f___at___00Lean_LocalContext_findDeclM_x3f___at___00Lean_Meta_substVar_spec__0_spec__0___boxed(lean_object* v_x_1839_, lean_object* v_t_1840_, lean_object* v___y_1841_, lean_object* v___y_1842_, lean_object* v___y_1843_, lean_object* v___y_1844_, lean_object* v___y_1845_){
_start:
{
lean_object* v_res_1846_; 
{
struct lean_results_1 _res = l_Lean_PersistentArray_findSomeM_x3f___at___00Lean_LocalContext_findDeclM_x3f___at___00Lean_Meta_substVar_spec__0_spec__0(v_x_1839_, v_t_1840_, v___y_1841_, v___y_1842_, v___y_1843_, v___y_1844_);
v_res_1846_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1846_, 0, _res.v0);
}
lean_dec(v___y_1844_);
lean_dec_ref(v___y_1843_);
lean_dec(v___y_1842_);
lean_dec_ref(v___y_1841_);
lean_dec_ref(v_t_1840_);
return v_res_1846_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_LocalContext_findDeclM_x3f___at___00Lean_Meta_substVar_spec__0(lean_object* v_x_1847_, lean_object* v_lctx_1848_, lean_object* v___y_1849_, lean_object* v___y_1850_, lean_object* v___y_1851_, lean_object* v___y_1852_){
_start:
{
lean_object* v_decls_1854_; 
v_decls_1854_ = lean_ctor_get(v_lctx_1848_, 1);
return l_Lean_PersistentArray_findSomeM_x3f___at___00Lean_LocalContext_findDeclM_x3f___at___00Lean_Meta_substVar_spec__0_spec__0(v_x_1847_, v_decls_1854_, v___y_1849_, v___y_1850_, v___y_1851_, v___y_1852_);
}
}
LEAN_EXPORT lean_object* l_Lean_LocalContext_findDeclM_x3f___at___00Lean_Meta_substVar_spec__0___boxed(lean_object* v_x_1857_, lean_object* v_lctx_1858_, lean_object* v___y_1859_, lean_object* v___y_1860_, lean_object* v___y_1861_, lean_object* v___y_1862_, lean_object* v___y_1863_){
_start:
{
lean_object* v_res_1864_; 
{
struct lean_results_1 _res = l_Lean_LocalContext_findDeclM_x3f___at___00Lean_Meta_substVar_spec__0(v_x_1857_, v_lctx_1858_, v___y_1859_, v___y_1860_, v___y_1861_, v___y_1862_);
v_res_1864_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1864_, 0, _res.v0);
}
lean_dec(v___y_1862_);
lean_dec_ref(v___y_1861_);
lean_dec(v___y_1860_);
lean_dec_ref(v___y_1859_);
lean_dec_ref(v_lctx_1858_);
return v_res_1864_;
}
}
static lean_object* _init_l_Lean_Meta_substVar___lam__0___closed__1(void){
_start:
{
lean_object* v___x_1866_; lean_object* v___x_1867_; 
v___x_1866_ = ((lean_object*)(l_Lean_Meta_substVar___lam__0___closed__0));
v___x_1867_ = l_Lean_stringToMessageData(v___x_1866_);
return v___x_1867_;
}
}
static lean_object* _init_l_Lean_Meta_substVar___lam__0___closed__3(void){
_start:
{
lean_object* v___x_1869_; lean_object* v___x_1870_; 
v___x_1869_ = ((lean_object*)(l_Lean_Meta_substVar___lam__0___closed__2));
v___x_1870_ = l_Lean_stringToMessageData(v___x_1869_);
return v___x_1870_;
}
}
static lean_object* _init_l_Lean_Meta_substVar___lam__0___closed__5(void){
_start:
{
lean_object* v___x_1872_; lean_object* v___x_1873_; 
v___x_1872_ = ((lean_object*)(l_Lean_Meta_substVar___lam__0___closed__4));
v___x_1873_ = l_Lean_stringToMessageData(v___x_1872_);
return v___x_1873_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_substVar___lam__0(lean_object* v_x_1874_, lean_object* v_mvarId_1875_, lean_object* v___y_1876_, lean_object* v___y_1877_, lean_object* v___y_1878_, lean_object* v___y_1879_){
_start:
{
lean_object* v___y_1908_; uint8_t v___y_1909_; 
lean_inc(v_x_1874_);
{
struct lean_results_1 _res = l_Lean_FVarId_getDecl___redArg(v_x_1874_, v___y_1876_, v___y_1878_, v___y_1879_);
v___y_1908_ = _res.v0;
v___y_1909_ = _res.v1;
}
if (v___y_1909_ == 0)
{
uint8_t v___x_1910_; uint8_t v___x_1911_; 
v___x_1910_ = 0;
v___x_1911_ = l_Lean_LocalDecl_isLet(v___y_1908_, v___x_1910_);
lean_dec(v___y_1908_);
if (v___x_1911_ == 0)
{
goto v___jp_1881_;
}
else
{
lean_object* v___x_1912_; lean_object* v___x_1913_; lean_object* v___x_1914_; lean_object* v___x_1915_; lean_object* v___x_1916_; lean_object* v___x_1917_; lean_object* v___x_1918_; lean_object* v___x_1919_; lean_object* v___x_1920_; lean_object* v___y_1921_; uint8_t v___y_1922_; 
v___x_1912_ = ((lean_object*)(l_Lean_Meta_substCore___lam__3___closed__1));
lean_inc(v_mvarId_1875_);
v___x_1913_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1913_, 0, v_mvarId_1875_);
v___x_1914_ = lean_obj_once(&l_Lean_Meta_substVar___lam__0___closed__3, &l_Lean_Meta_substVar___lam__0___closed__3_once, _init_l_Lean_Meta_substVar___lam__0___closed__3);
lean_inc(v_x_1874_);
v___x_1915_ = l_Lean_mkFVar(v_x_1874_);
v___x_1916_ = l_Lean_MessageData_ofExpr(v___x_1915_);
v___x_1917_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1917_, 0, v___x_1914_);
lean_ctor_set(v___x_1917_, 1, v___x_1916_);
v___x_1918_ = lean_obj_once(&l_Lean_Meta_substVar___lam__0___closed__5, &l_Lean_Meta_substVar___lam__0___closed__5_once, _init_l_Lean_Meta_substVar___lam__0___closed__5);
v___x_1919_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1919_, 0, v___x_1917_);
lean_ctor_set(v___x_1919_, 1, v___x_1918_);
v___x_1920_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1920_, 0, v___x_1919_);
{
struct lean_results_1 _res = l_Lean_Meta_throwTacticEx___redArg(v___x_1912_, v___x_1913_, v___x_1920_, v___y_1876_, v___y_1877_, v___y_1878_, v___y_1879_);
v___y_1921_ = _res.v0;
v___y_1922_ = _res.v1;
}
lean_dec_ref_known(v___x_1920_, 1);
if (v___y_1922_ == 0)
{
lean_dec(v___y_1921_);
goto v___jp_1881_;
}
else
{
uint8_t v_tag_1923_; 
lean_dec(v_mvarId_1875_);
lean_dec(v_x_1874_);
v_tag_1923_ = 1;
struct lean_results_1 _res = {v___y_1921_, v_tag_1923_};
return _res;
}
}
}
else
{
uint8_t v_tag_1924_; 
lean_dec(v_mvarId_1875_);
lean_dec(v_x_1874_);
v_tag_1924_ = 1;
struct lean_results_1 _res = {v___y_1908_, v_tag_1924_};
return _res;
}
v___jp_1881_:
{
lean_object* v_lctx_1882_; lean_object* v___y_1883_; uint8_t v___y_1884_; 
v_lctx_1882_ = lean_ctor_get(v___y_1876_, 2);
lean_inc(v_x_1874_);
{
struct lean_results_1 _res = l_Lean_LocalContext_findDeclM_x3f___at___00Lean_Meta_substVar_spec__0(v_x_1874_, v_lctx_1882_, v___y_1876_, v___y_1877_, v___y_1878_, v___y_1879_);
v___y_1883_ = _res.v0;
v___y_1884_ = _res.v1;
}
if (v___y_1884_ == 0)
{
if (lean_obj_tag(v___y_1883_) == 1)
{
lean_object* v_val_1885_; lean_object* v_fst_1886_; lean_object* v_snd_1887_; lean_object* v___x_1888_; uint8_t v___x_1889_; uint8_t v___x_1890_; lean_object* v___y_1891_; uint8_t v___y_1892_; 
lean_dec(v_x_1874_);
v_val_1885_ = lean_ctor_get(v___y_1883_, 0);
lean_inc(v_val_1885_);
lean_dec_ref_known(v___y_1883_, 1);
v_fst_1886_ = lean_ctor_get(v_val_1885_, 0);
lean_inc(v_fst_1886_);
v_snd_1887_ = lean_ctor_get(v_val_1885_, 1);
lean_inc(v_snd_1887_);
lean_dec(v_val_1885_);
v___x_1888_ = lean_box(0);
v___x_1889_ = 1;
v___x_1890_ = lean_unbox(v_snd_1887_);
lean_dec(v_snd_1887_);
{
struct lean_results_1 _res = l_Lean_Meta_substCore(v_mvarId_1875_, v_fst_1886_, v___x_1890_, v___x_1888_, v___x_1889_, v___x_1889_, v___y_1876_, v___y_1877_, v___y_1878_, v___y_1879_);
v___y_1891_ = _res.v0;
v___y_1892_ = _res.v1;
}
if (v___y_1892_ == 0)
{
lean_object* v_snd_1893_; uint8_t v_tag_1894_; 
v_snd_1893_ = lean_ctor_get(v___y_1891_, 1);
lean_inc(v_snd_1893_);
lean_dec(v___y_1891_);
v_tag_1894_ = 0;
struct lean_results_1 _res = {v_snd_1893_, v_tag_1894_};
return _res;
}
else
{
uint8_t v_tag_1895_; 
v_tag_1895_ = 1;
struct lean_results_1 _res = {v___y_1891_, v_tag_1895_};
return _res;
}
}
else
{
lean_object* v___x_1896_; lean_object* v___x_1897_; lean_object* v___x_1898_; lean_object* v___x_1899_; lean_object* v___x_1900_; lean_object* v___x_1901_; lean_object* v___x_1902_; lean_object* v___x_1903_; lean_object* v___x_1904_; lean_object* v___y_1905_; uint8_t v___y_1906_; 
lean_dec(v___y_1883_);
v___x_1896_ = ((lean_object*)(l_Lean_Meta_substCore___lam__3___closed__1));
v___x_1897_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1897_, 0, v_mvarId_1875_);
v___x_1898_ = lean_obj_once(&l_Lean_Meta_substVar___lam__0___closed__1, &l_Lean_Meta_substVar___lam__0___closed__1_once, _init_l_Lean_Meta_substVar___lam__0___closed__1);
v___x_1899_ = l_Lean_mkFVar(v_x_1874_);
v___x_1900_ = l_Lean_MessageData_ofExpr(v___x_1899_);
v___x_1901_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1901_, 0, v___x_1898_);
lean_ctor_set(v___x_1901_, 1, v___x_1900_);
v___x_1902_ = lean_obj_once(&l_Lean_Meta_substCore___lam__3___closed__17, &l_Lean_Meta_substCore___lam__3___closed__17_once, _init_l_Lean_Meta_substCore___lam__3___closed__17);
v___x_1903_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1903_, 0, v___x_1901_);
lean_ctor_set(v___x_1903_, 1, v___x_1902_);
v___x_1904_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1904_, 0, v___x_1903_);
{
struct lean_results_1 _res = l_Lean_Meta_throwTacticEx___redArg(v___x_1896_, v___x_1897_, v___x_1904_, v___y_1876_, v___y_1877_, v___y_1878_, v___y_1879_);
v___y_1905_ = _res.v0;
v___y_1906_ = _res.v1;
}
lean_dec_ref_known(v___x_1904_, 1);
struct lean_results_1 _res = {v___y_1905_, v___y_1906_};
return _res;
}
}
else
{
uint8_t v_tag_1907_; 
lean_dec(v_mvarId_1875_);
lean_dec(v_x_1874_);
v_tag_1907_ = 1;
struct lean_results_1 _res = {v___y_1883_, v_tag_1907_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_substVar___lam__0___boxed(lean_object* v_x_1925_, lean_object* v_mvarId_1926_, lean_object* v___y_1927_, lean_object* v___y_1928_, lean_object* v___y_1929_, lean_object* v___y_1930_, lean_object* v___y_1931_){
_start:
{
lean_object* v_res_1932_; 
{
struct lean_results_1 _res = l_Lean_Meta_substVar___lam__0(v_x_1925_, v_mvarId_1926_, v___y_1927_, v___y_1928_, v___y_1929_, v___y_1930_);
v_res_1932_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1932_, 0, _res.v0);
}
lean_dec(v___y_1930_);
lean_dec_ref(v___y_1929_);
lean_dec(v___y_1928_);
lean_dec_ref(v___y_1927_);
return v_res_1932_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_substVar(lean_object* v_mvarId_1933_, lean_object* v_x_1934_, lean_object* v_a_1935_, lean_object* v_a_1936_, lean_object* v_a_1937_, lean_object* v_a_1938_){
_start:
{
lean_object* v___f_1940_; 
lean_inc(v_mvarId_1933_);
v___f_1940_ = lean_alloc_closure((void*)(l_Lean_Meta_substVar___lam__0___boxed), 7, 2);
lean_closure_set(v___f_1940_, 0, v_x_1934_);
lean_closure_set(v___f_1940_, 1, v_mvarId_1933_);
return l_Lean_MVarId_withContext___at___00Lean_Meta_substCore_spec__7___redArg(v_mvarId_1933_, v___f_1940_, v_a_1935_, v_a_1936_, v_a_1937_, v_a_1938_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_substVar___boxed(lean_object* v_mvarId_1943_, lean_object* v_x_1944_, lean_object* v_a_1945_, lean_object* v_a_1946_, lean_object* v_a_1947_, lean_object* v_a_1948_, lean_object* v_a_1949_){
_start:
{
lean_object* v_res_1950_; 
{
struct lean_results_1 _res = l_Lean_Meta_substVar(v_mvarId_1943_, v_x_1944_, v_a_1945_, v_a_1946_, v_a_1947_, v_a_1948_);
v_res_1950_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1950_, 0, _res.v0);
}
lean_dec(v_a_1948_);
lean_dec_ref(v_a_1947_);
lean_dec(v_a_1946_);
lean_dec_ref(v_a_1945_);
return v_res_1950_;
}
}
static lean_object* _init_l_Lean_Meta_substEq___lam__0___closed__1(void){
_start:
{
lean_object* v___x_1952_; lean_object* v___x_1953_; 
v___x_1952_ = ((lean_object*)(l_Lean_Meta_substEq___lam__0___closed__0));
v___x_1953_ = l_Lean_stringToMessageData(v___x_1952_);
return v___x_1953_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_substEq___lam__0(lean_object* v_fst_1954_, lean_object* v_snd_1955_, uint8_t v___x_1956_, lean_object* v_fvarSubst_1957_, lean_object* v___y_1958_, lean_object* v___y_1959_, lean_object* v___y_1960_, lean_object* v___y_1961_){
_start:
{
lean_object* v___y_1963_; uint8_t v___y_1964_; 
lean_inc(v_fst_1954_);
{
struct lean_results_1 _res = l_Lean_FVarId_getDecl___redArg(v_fst_1954_, v___y_1958_, v___y_1960_, v___y_1961_);
v___y_1963_ = _res.v0;
v___y_1964_ = _res.v1;
}
if (v___y_1964_ == 0)
{
lean_object* v_newType_1966_; uint8_t v_symm_1967_; lean_object* v___y_1968_; lean_object* v___y_1969_; lean_object* v___y_1970_; lean_object* v___y_1971_; lean_object* v___y_1988_; lean_object* v___y_1989_; lean_object* v___y_1990_; lean_object* v___y_1991_; lean_object* v___x_2001_; lean_object* v___y_2002_; uint8_t v___y_2003_; 
v___x_2001_ = l_Lean_LocalDecl_type(v___y_1963_);
{
struct lean_results_1 _res = l_Lean_Meta_matchEq_x3f(v___x_2001_, v___y_1958_, v___y_1959_, v___y_1960_, v___y_1961_);
v___y_2002_ = _res.v0;
v___y_2003_ = _res.v1;
}
if (v___y_2003_ == 0)
{
if (lean_obj_tag(v___y_2002_) == 1)
{
lean_object* v_val_2004_; lean_object* v_snd_2005_; lean_object* v_fst_2006_; lean_object* v_snd_2007_; lean_object* v___x_2008_; 
v_val_2004_ = lean_ctor_get(v___y_2002_, 0);
lean_inc(v_val_2004_);
lean_dec_ref_known(v___y_2002_, 1);
v_snd_2005_ = lean_ctor_get(v_val_2004_, 1);
lean_inc(v_snd_2005_);
lean_dec(v_val_2004_);
v_fst_2006_ = lean_ctor_get(v_snd_2005_, 0);
lean_inc(v_fst_2006_);
v_snd_2007_ = lean_ctor_get(v_snd_2005_, 1);
lean_inc_n(v_snd_2007_, 2);
lean_dec(v_snd_2005_);
v___x_2008_ = lean_whnf(v_snd_2007_, v___y_1958_, v___y_1959_, v___y_1960_, v___y_1961_);
if (lean_ptr_tag(v___x_2008_) == 0)
{
lean_object* v_a_2009_; uint8_t v___x_2010_; 
v_a_2009_ = lean_ctor_get(v___x_2008_, 0);
lean_inc(v_a_2009_);
lean_dec_ref_known(v___x_2008_, 1);
v___x_2010_ = l_Lean_Expr_isFVar(v_a_2009_);
if (v___x_2010_ == 0)
{
lean_object* v___x_2011_; 
lean_dec(v_a_2009_);
lean_inc(v_fst_2006_);
v___x_2011_ = lean_whnf(v_fst_2006_, v___y_1958_, v___y_1959_, v___y_1960_, v___y_1961_);
if (lean_ptr_tag(v___x_2011_) == 0)
{
lean_object* v_a_2012_; uint8_t v___x_2013_; 
v_a_2012_ = lean_ctor_get(v___x_2011_, 0);
lean_inc(v_a_2012_);
lean_dec_ref_known(v___x_2011_, 1);
v___x_2013_ = l_Lean_Expr_isFVar(v_a_2012_);
if (v___x_2013_ == 0)
{
lean_dec(v_a_2012_);
lean_dec(v_snd_2007_);
lean_dec(v_fst_2006_);
lean_dec(v_fvarSubst_1957_);
lean_dec(v_fst_1954_);
v___y_1988_ = v___y_1958_;
v___y_1989_ = v___y_1959_;
v___y_1990_ = v___y_1960_;
v___y_1991_ = v___y_1961_;
goto v___jp_1987_;
}
else
{
uint8_t v___x_2014_; 
v___x_2014_ = lean_expr_eqv(v_fst_2006_, v_a_2012_);
lean_dec(v_fst_2006_);
if (v___x_2014_ == 0)
{
lean_object* v___y_2015_; uint8_t v___y_2016_; 
{
struct lean_results_1 _res = l_Lean_Meta_mkEq(v_a_2012_, v_snd_2007_, v___y_1958_, v___y_1959_, v___y_1960_, v___y_1961_);
v___y_2015_ = _res.v0;
v___y_2016_ = _res.v1;
}
if (v___y_2016_ == 0)
{
v_newType_1966_ = v___y_2015_;
v_symm_1967_ = v___x_2010_;
v___y_1968_ = v___y_1958_;
v___y_1969_ = v___y_1959_;
v___y_1970_ = v___y_1960_;
v___y_1971_ = v___y_1961_;
goto v___jp_1965_;
}
else
{
uint8_t v_tag_2017_; 
lean_dec(v___y_1963_);
lean_dec(v_fvarSubst_1957_);
lean_dec(v_snd_1955_);
lean_dec(v_fst_1954_);
v_tag_2017_ = 1;
struct lean_results_1 _res = {v___y_2015_, v_tag_2017_};
return _res;
}
}
else
{
lean_dec(v_a_2012_);
lean_dec(v_snd_2007_);
lean_dec(v___y_1963_);
return l_Lean_Meta_substCore(v_snd_1955_, v_fst_1954_, v___x_2010_, v_fvarSubst_1957_, v___x_1956_, v___x_1956_, v___y_1958_, v___y_1959_, v___y_1960_, v___y_1961_);
}
}
}
else
{
lean_object* v_a_2020_; uint8_t v_tag_2021_; 
lean_dec(v_snd_2007_);
lean_dec(v_fst_2006_);
lean_dec(v___y_1963_);
lean_dec(v_fvarSubst_1957_);
lean_dec(v_snd_1955_);
lean_dec(v_fst_1954_);
v_a_2020_ = lean_ctor_get(v___x_2011_, 0);
lean_inc(v_a_2020_);
lean_dec_ref_known(v___x_2011_, 1);
v_tag_2021_ = 1;
struct lean_results_1 _res = {v_a_2020_, v_tag_2021_};
return _res;
}
}
else
{
uint8_t v___x_2022_; 
v___x_2022_ = lean_expr_eqv(v_snd_2007_, v_a_2009_);
lean_dec(v_snd_2007_);
if (v___x_2022_ == 0)
{
lean_object* v___y_2023_; uint8_t v___y_2024_; 
{
struct lean_results_1 _res = l_Lean_Meta_mkEq(v_fst_2006_, v_a_2009_, v___y_1958_, v___y_1959_, v___y_1960_, v___y_1961_);
v___y_2023_ = _res.v0;
v___y_2024_ = _res.v1;
}
if (v___y_2024_ == 0)
{
v_newType_1966_ = v___y_2023_;
v_symm_1967_ = v___x_1956_;
v___y_1968_ = v___y_1958_;
v___y_1969_ = v___y_1959_;
v___y_1970_ = v___y_1960_;
v___y_1971_ = v___y_1961_;
goto v___jp_1965_;
}
else
{
uint8_t v_tag_2025_; 
lean_dec(v___y_1963_);
lean_dec(v_fvarSubst_1957_);
lean_dec(v_snd_1955_);
lean_dec(v_fst_1954_);
v_tag_2025_ = 1;
struct lean_results_1 _res = {v___y_2023_, v_tag_2025_};
return _res;
}
}
else
{
lean_dec(v_a_2009_);
lean_dec(v_fst_2006_);
lean_dec(v___y_1963_);
return l_Lean_Meta_substCore(v_snd_1955_, v_fst_1954_, v___x_1956_, v_fvarSubst_1957_, v___x_1956_, v___x_1956_, v___y_1958_, v___y_1959_, v___y_1960_, v___y_1961_);
}
}
}
else
{
lean_object* v_a_2028_; uint8_t v_tag_2029_; 
lean_dec(v_snd_2007_);
lean_dec(v_fst_2006_);
lean_dec(v___y_1963_);
lean_dec(v_fvarSubst_1957_);
lean_dec(v_snd_1955_);
lean_dec(v_fst_1954_);
v_a_2028_ = lean_ctor_get(v___x_2008_, 0);
lean_inc(v_a_2028_);
lean_dec_ref_known(v___x_2008_, 1);
v_tag_2029_ = 1;
struct lean_results_1 _res = {v_a_2028_, v_tag_2029_};
return _res;
}
}
else
{
lean_dec(v___y_2002_);
lean_dec(v_fvarSubst_1957_);
lean_dec(v_fst_1954_);
v___y_1988_ = v___y_1958_;
v___y_1989_ = v___y_1959_;
v___y_1990_ = v___y_1960_;
v___y_1991_ = v___y_1961_;
goto v___jp_1987_;
}
}
else
{
uint8_t v_tag_2030_; 
lean_dec(v___y_1963_);
lean_dec(v_fvarSubst_1957_);
lean_dec(v_snd_1955_);
lean_dec(v_fst_1954_);
v_tag_2030_ = 1;
struct lean_results_1 _res = {v___y_2002_, v_tag_2030_};
return _res;
}
v___jp_1965_:
{
lean_object* v___x_1972_; lean_object* v___x_1973_; lean_object* v___y_1974_; uint8_t v___y_1975_; 
v___x_1972_ = l_Lean_LocalDecl_userName(v___y_1963_);
lean_dec(v___y_1963_);
lean_inc(v_fst_1954_);
v___x_1973_ = l_Lean_mkFVar(v_fst_1954_);
{
struct lean_results_1 _res = l_Lean_MVarId_assert(v_snd_1955_, v___x_1972_, v_newType_1966_, v___x_1973_, v___y_1968_, v___y_1969_, v___y_1970_, v___y_1971_);
v___y_1974_ = _res.v0;
v___y_1975_ = _res.v1;
}
if (v___y_1975_ == 0)
{
lean_object* v___y_1976_; uint8_t v___y_1977_; 
{
struct lean_results_1 _res = l_Lean_Meta_intro1Core(v___y_1974_, v___x_1956_, v___y_1968_, v___y_1969_, v___y_1970_, v___y_1971_);
v___y_1976_ = _res.v0;
v___y_1977_ = _res.v1;
}
if (v___y_1977_ == 0)
{
lean_object* v_fst_1978_; lean_object* v_snd_1979_; lean_object* v___y_1980_; uint8_t v___y_1981_; 
v_fst_1978_ = lean_ctor_get(v___y_1976_, 0);
lean_inc(v_fst_1978_);
v_snd_1979_ = lean_ctor_get(v___y_1976_, 1);
lean_inc(v_snd_1979_);
lean_dec(v___y_1976_);
{
struct lean_results_1 _res = l_Lean_MVarId_clear(v_snd_1979_, v_fst_1954_, v___y_1968_, v___y_1969_, v___y_1970_, v___y_1971_);
v___y_1980_ = _res.v0;
v___y_1981_ = _res.v1;
}
if (v___y_1981_ == 0)
{
return l_Lean_Meta_substCore(v___y_1980_, v_fst_1978_, v_symm_1967_, v_fvarSubst_1957_, v___x_1956_, v___x_1956_, v___y_1968_, v___y_1969_, v___y_1970_, v___y_1971_);
}
else
{
uint8_t v_tag_1984_; 
lean_dec(v_fst_1978_);
lean_dec(v_fvarSubst_1957_);
v_tag_1984_ = 1;
struct lean_results_1 _res = {v___y_1980_, v_tag_1984_};
return _res;
}
}
else
{
uint8_t v_tag_1985_; 
lean_dec(v_fvarSubst_1957_);
lean_dec(v_fst_1954_);
v_tag_1985_ = 1;
struct lean_results_1 _res = {v___y_1976_, v_tag_1985_};
return _res;
}
}
else
{
uint8_t v_tag_1986_; 
lean_dec(v_fvarSubst_1957_);
lean_dec(v_fst_1954_);
v_tag_1986_ = 1;
struct lean_results_1 _res = {v___y_1974_, v_tag_1986_};
return _res;
}
}
v___jp_1987_:
{
lean_object* v___x_1992_; lean_object* v___x_1993_; lean_object* v___x_1994_; lean_object* v___x_1995_; lean_object* v___x_1996_; lean_object* v___x_1997_; lean_object* v___x_1998_; lean_object* v___y_1999_; uint8_t v___y_2000_; 
v___x_1992_ = ((lean_object*)(l_Lean_Meta_substCore___lam__3___closed__1));
v___x_1993_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1993_, 0, v_snd_1955_);
v___x_1994_ = lean_obj_once(&l_Lean_Meta_substEq___lam__0___closed__1, &l_Lean_Meta_substEq___lam__0___closed__1_once, _init_l_Lean_Meta_substEq___lam__0___closed__1);
v___x_1995_ = l_Lean_LocalDecl_type(v___y_1963_);
lean_dec(v___y_1963_);
v___x_1996_ = l_Lean_indentExpr(v___x_1995_);
v___x_1997_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1997_, 0, v___x_1994_);
lean_ctor_set(v___x_1997_, 1, v___x_1996_);
v___x_1998_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1998_, 0, v___x_1997_);
{
struct lean_results_1 _res = l_Lean_Meta_throwTacticEx___redArg(v___x_1992_, v___x_1993_, v___x_1998_, v___y_1988_, v___y_1989_, v___y_1990_, v___y_1991_);
v___y_1999_ = _res.v0;
v___y_2000_ = _res.v1;
}
lean_dec_ref_known(v___x_1998_, 1);
struct lean_results_1 _res = {v___y_1999_, v___y_2000_};
return _res;
}
}
else
{
uint8_t v_tag_2031_; 
lean_dec(v_fvarSubst_1957_);
lean_dec(v_snd_1955_);
lean_dec(v_fst_1954_);
v_tag_2031_ = 1;
struct lean_results_1 _res = {v___y_1963_, v_tag_2031_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_substEq___lam__0___boxed(lean_object* v_fst_2032_, lean_object* v_snd_2033_, lean_object* v___x_2034_, lean_object* v_fvarSubst_2035_, lean_object* v___y_2036_, lean_object* v___y_2037_, lean_object* v___y_2038_, lean_object* v___y_2039_, lean_object* v___y_2040_){
_start:
{
uint8_t v___x_1480__boxed_2041_; lean_object* v_res_2042_; 
v___x_1480__boxed_2041_ = lean_unbox(v___x_2034_);
{
struct lean_results_1 _res = l_Lean_Meta_substEq___lam__0(v_fst_2032_, v_snd_2033_, v___x_1480__boxed_2041_, v_fvarSubst_2035_, v___y_2036_, v___y_2037_, v___y_2038_, v___y_2039_);
v_res_2042_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2042_, 0, _res.v0);
}
lean_dec(v___y_2039_);
lean_dec_ref(v___y_2038_);
lean_dec(v___y_2037_);
lean_dec_ref(v___y_2036_);
return v_res_2042_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_substEq(lean_object* v_mvarId_2043_, lean_object* v_hFVarId_2044_, lean_object* v_fvarSubst_2045_, lean_object* v_a_2046_, lean_object* v_a_2047_, lean_object* v_a_2048_, lean_object* v_a_2049_){
_start:
{
uint8_t v___x_2051_; lean_object* v___y_2052_; uint8_t v___y_2053_; 
v___x_2051_ = 1;
{
struct lean_results_1 _res = l_Lean_Meta_heqToEq(v_mvarId_2043_, v_hFVarId_2044_, v___x_2051_, v_a_2046_, v_a_2047_, v_a_2048_, v_a_2049_);
v___y_2052_ = _res.v0;
v___y_2053_ = _res.v1;
}
if (v___y_2053_ == 0)
{
lean_object* v_fst_2054_; lean_object* v_snd_2055_; lean_object* v___x_2056_; lean_object* v___f_2057_; 
v_fst_2054_ = lean_ctor_get(v___y_2052_, 0);
lean_inc(v_fst_2054_);
v_snd_2055_ = lean_ctor_get(v___y_2052_, 1);
lean_inc_n(v_snd_2055_, 2);
lean_dec(v___y_2052_);
v___x_2056_ = lean_box(v___x_2051_);
v___f_2057_ = lean_alloc_closure((void*)(l_Lean_Meta_substEq___lam__0___boxed), 9, 4);
lean_closure_set(v___f_2057_, 0, v_fst_2054_);
lean_closure_set(v___f_2057_, 1, v_snd_2055_);
lean_closure_set(v___f_2057_, 2, v___x_2056_);
lean_closure_set(v___f_2057_, 3, v_fvarSubst_2045_);
return l_Lean_MVarId_withContext___at___00Lean_Meta_substCore_spec__7___redArg(v_snd_2055_, v___f_2057_, v_a_2046_, v_a_2047_, v_a_2048_, v_a_2049_);
}
else
{
uint8_t v_tag_2060_; 
lean_dec(v_fvarSubst_2045_);
v_tag_2060_ = 1;
struct lean_results_1 _res = {v___y_2052_, v_tag_2060_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_substEq___boxed(lean_object* v_mvarId_2061_, lean_object* v_hFVarId_2062_, lean_object* v_fvarSubst_2063_, lean_object* v_a_2064_, lean_object* v_a_2065_, lean_object* v_a_2066_, lean_object* v_a_2067_, lean_object* v_a_2068_){
_start:
{
lean_object* v_res_2069_; 
{
struct lean_results_1 _res = l_Lean_Meta_substEq(v_mvarId_2061_, v_hFVarId_2062_, v_fvarSubst_2063_, v_a_2064_, v_a_2065_, v_a_2066_, v_a_2067_);
v_res_2069_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2069_, 0, _res.v0);
}
lean_dec(v_a_2067_);
lean_dec_ref(v_a_2066_);
lean_dec(v_a_2065_);
lean_dec_ref(v_a_2064_);
return v_res_2069_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_subst___lam__0(lean_object* v_h_2070_, lean_object* v_mvarId_2071_, lean_object* v___y_2072_, lean_object* v___y_2073_, lean_object* v___y_2074_, lean_object* v___y_2075_){
_start:
{
lean_object* v___y_2077_; uint8_t v___y_2078_; 
lean_inc(v_h_2070_);
{
struct lean_results_1 _res = l_Lean_FVarId_getType___redArg(v_h_2070_, v___y_2072_, v___y_2074_, v___y_2075_);
v___y_2077_ = _res.v0;
v___y_2078_ = _res.v1;
}
if (v___y_2078_ == 0)
{
lean_object* v___y_2079_; uint8_t v___y_2080_; 
lean_inc(v___y_2077_);
{
struct lean_results_1 _res = l_Lean_Meta_matchEq_x3f(v___y_2077_, v___y_2072_, v___y_2073_, v___y_2074_, v___y_2075_);
v___y_2079_ = _res.v0;
v___y_2080_ = _res.v1;
}
if (v___y_2080_ == 0)
{
if (!lean_is_scalar(v___y_2079_))
{
lean_object* v___x_2097_; lean_object* v___y_2098_; uint8_t v___y_2099_; 
lean_dec_ref_known(v___y_2079_, 1);
lean_dec(v___y_2077_);
v___x_2097_ = lean_box(0);
{
struct lean_results_1 _res = l_Lean_Meta_substEq(v_mvarId_2071_, v_h_2070_, v___x_2097_, v___y_2072_, v___y_2073_, v___y_2074_, v___y_2075_);
v___y_2098_ = _res.v0;
v___y_2099_ = _res.v1;
}
if (v___y_2099_ == 0)
{
lean_object* v_snd_2100_; uint8_t v_tag_2101_; 
v_snd_2100_ = lean_ctor_get(v___y_2098_, 1);
lean_inc(v_snd_2100_);
lean_dec(v___y_2098_);
v_tag_2101_ = 0;
struct lean_results_1 _res = {v_snd_2100_, v_tag_2101_};
return _res;
}
else
{
uint8_t v_tag_2102_; 
v_tag_2102_ = 1;
struct lean_results_1 _res = {v___y_2098_, v_tag_2102_};
return _res;
}
}
else
{
lean_object* v___y_2081_; uint8_t v___y_2082_; 
{
struct lean_results_1 _res = l_Lean_Meta_matchHEq_x3f(v___y_2077_, v___y_2072_, v___y_2073_, v___y_2074_, v___y_2075_);
v___y_2081_ = _res.v0;
v___y_2082_ = _res.v1;
}
if (v___y_2082_ == 0)
{
if (!lean_is_scalar(v___y_2081_))
{
uint8_t v___x_2085_; lean_object* v___y_2086_; uint8_t v___y_2087_; 
lean_dec_ref_known(v___y_2081_, 1);
v___x_2085_ = 1;
lean_inc(v_h_2070_);
lean_inc(v_mvarId_2071_);
{
struct lean_results_1 _res = l_Lean_Meta_heqToEq(v_mvarId_2071_, v_h_2070_, v___x_2085_, v___y_2072_, v___y_2073_, v___y_2074_, v___y_2075_);
v___y_2086_ = _res.v0;
v___y_2087_ = _res.v1;
}
if (v___y_2087_ == 0)
{
lean_object* v_fst_2088_; lean_object* v_snd_2089_; uint8_t v___x_2090_; 
v_fst_2088_ = lean_ctor_get(v___y_2086_, 0);
lean_inc(v_fst_2088_);
v_snd_2089_ = lean_ctor_get(v___y_2086_, 1);
lean_inc(v_snd_2089_);
lean_dec(v___y_2086_);
v___x_2090_ = l_Lean_instBEqMVarId_beq(v_mvarId_2071_, v_snd_2089_);
if (v___x_2090_ == 0)
{
lean_dec(v_mvarId_2071_);
lean_dec(v_h_2070_);
return l_Lean_Meta_subst(v_snd_2089_, v_fst_2088_, v___y_2072_, v___y_2073_, v___y_2074_, v___y_2075_);
}
else
{
lean_dec(v_snd_2089_);
lean_dec(v_fst_2088_);
return l_Lean_Meta_substVar(v_mvarId_2071_, v_h_2070_, v___y_2072_, v___y_2073_, v___y_2074_, v___y_2075_);
}
}
else
{
uint8_t v_tag_2095_; 
lean_dec(v_mvarId_2071_);
lean_dec(v_h_2070_);
v_tag_2095_ = 1;
struct lean_results_1 _res = {v___y_2086_, v_tag_2095_};
return _res;
}
}
else
{
return l_Lean_Meta_substVar(v_mvarId_2071_, v_h_2070_, v___y_2072_, v___y_2073_, v___y_2074_, v___y_2075_);
}
}
else
{
uint8_t v_tag_2096_; 
lean_dec(v_mvarId_2071_);
lean_dec(v_h_2070_);
v_tag_2096_ = 1;
struct lean_results_1 _res = {v___y_2081_, v_tag_2096_};
return _res;
}
}
}
else
{
uint8_t v_tag_2103_; 
lean_dec(v___y_2077_);
lean_dec(v_mvarId_2071_);
lean_dec(v_h_2070_);
v_tag_2103_ = 1;
struct lean_results_1 _res = {v___y_2079_, v_tag_2103_};
return _res;
}
}
else
{
uint8_t v_tag_2104_; 
lean_dec(v_mvarId_2071_);
lean_dec(v_h_2070_);
v_tag_2104_ = 1;
struct lean_results_1 _res = {v___y_2077_, v_tag_2104_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_subst___lam__0___boxed(lean_object* v_h_2105_, lean_object* v_mvarId_2106_, lean_object* v___y_2107_, lean_object* v___y_2108_, lean_object* v___y_2109_, lean_object* v___y_2110_, lean_object* v___y_2111_){
_start:
{
lean_object* v_res_2112_; 
{
struct lean_results_1 _res = l_Lean_Meta_subst___lam__0(v_h_2105_, v_mvarId_2106_, v___y_2107_, v___y_2108_, v___y_2109_, v___y_2110_);
v_res_2112_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2112_, 0, _res.v0);
}
lean_dec(v___y_2110_);
lean_dec_ref(v___y_2109_);
lean_dec(v___y_2108_);
lean_dec_ref(v___y_2107_);
return v_res_2112_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_subst(lean_object* v_mvarId_2113_, lean_object* v_h_2114_, lean_object* v_a_2115_, lean_object* v_a_2116_, lean_object* v_a_2117_, lean_object* v_a_2118_){
_start:
{
lean_object* v___f_2120_; 
lean_inc(v_mvarId_2113_);
v___f_2120_ = lean_alloc_closure((void*)(l_Lean_Meta_subst___lam__0___boxed), 7, 2);
lean_closure_set(v___f_2120_, 0, v_h_2114_);
lean_closure_set(v___f_2120_, 1, v_mvarId_2113_);
return l_Lean_MVarId_withContext___at___00Lean_Meta_substCore_spec__7___redArg(v_mvarId_2113_, v___f_2120_, v_a_2115_, v_a_2116_, v_a_2117_, v_a_2118_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_subst___boxed(lean_object* v_mvarId_2123_, lean_object* v_h_2124_, lean_object* v_a_2125_, lean_object* v_a_2126_, lean_object* v_a_2127_, lean_object* v_a_2128_, lean_object* v_a_2129_){
_start:
{
lean_object* v_res_2130_; 
{
struct lean_results_1 _res = l_Lean_Meta_subst(v_mvarId_2123_, v_h_2124_, v_a_2125_, v_a_2126_, v_a_2127_, v_a_2128_);
v_res_2130_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2130_, 0, _res.v0);
}
lean_dec(v_a_2128_);
lean_dec_ref(v_a_2127_);
lean_dec(v_a_2126_);
lean_dec_ref(v_a_2125_);
return v_res_2130_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_commitIfNoEx___at___00Lean_Meta_introSubstEq_spec__1___redArg(lean_object* v_x_2131_, lean_object* v___y_2132_, lean_object* v___y_2133_, lean_object* v___y_2134_, lean_object* v___y_2135_){
_start:
{
lean_object* v___y_2137_; uint8_t v___y_2138_; 
{
struct lean_results_1 _res = l_Lean_Meta_saveState___redArg(v___y_2133_, v___y_2135_);
v___y_2137_ = _res.v0;
v___y_2138_ = _res.v1;
}
if (v___y_2138_ == 0)
{
lean_object* v___x_2139_; 
lean_inc(v___y_2135_);
lean_inc_ref(v___y_2134_);
lean_inc(v___y_2133_);
lean_inc_ref(v___y_2132_);
v___x_2139_ = lean_apply_5(v_x_2131_, v___y_2132_, v___y_2133_, v___y_2134_, v___y_2135_, lean_box(0));
if (lean_ptr_tag(v___x_2139_) == 0)
{
lean_dec(v___y_2137_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_2139_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_2139_);
lean_dec_ref(v___x_2139_);
return _res;
}
else
{
lean_object* v_a_2140_; uint8_t v___x_2141_; 
v_a_2140_ = lean_ctor_get(v___x_2139_, 0);
lean_inc(v_a_2140_);
v___x_2141_ = l_Lean_Exception_isInterrupt(v_a_2140_);
if (v___x_2141_ == 0)
{
uint8_t v___x_2142_; 
lean_inc(v_a_2140_);
v___x_2142_ = l_Lean_Exception_isRuntime(v_a_2140_);
if (v___x_2142_ == 0)
{
lean_object* v___y_2143_; uint8_t v___y_2144_; 
lean_dec_ref_known(v___x_2139_, 1);
{
struct lean_results_1 _res = l_Lean_Meta_SavedState_restore___redArg(v___y_2137_, v___y_2133_, v___y_2135_);
v___y_2143_ = _res.v0;
v___y_2144_ = _res.v1;
}
if (v___y_2144_ == 0)
{
uint8_t v_tag_2145_; 
lean_dec(v___y_2143_);
v_tag_2145_ = 1;
struct lean_results_1 _res = {v_a_2140_, v_tag_2145_};
return _res;
}
else
{
uint8_t v_tag_2146_; 
lean_dec(v_a_2140_);
v_tag_2146_ = 1;
struct lean_results_1 _res = {v___y_2143_, v_tag_2146_};
return _res;
}
}
else
{
lean_dec(v_a_2140_);
lean_dec(v___y_2137_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_2139_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_2139_);
lean_dec_ref(v___x_2139_);
return _res;
}
}
else
{
lean_dec(v_a_2140_);
lean_dec(v___y_2137_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_2139_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_2139_);
lean_dec_ref(v___x_2139_);
return _res;
}
}
}
else
{
uint8_t v_tag_2147_; 
lean_dec_ref(v_x_2131_);
v_tag_2147_ = 1;
struct lean_results_1 _res = {v___y_2137_, v_tag_2147_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_commitIfNoEx___at___00Lean_Meta_introSubstEq_spec__1___redArg___boxed(lean_object* v_x_2148_, lean_object* v___y_2149_, lean_object* v___y_2150_, lean_object* v___y_2151_, lean_object* v___y_2152_, lean_object* v___y_2153_){
_start:
{
lean_object* v_res_2154_; 
{
struct lean_results_1 _res = l_Lean_commitIfNoEx___at___00Lean_Meta_introSubstEq_spec__1___redArg(v_x_2148_, v___y_2149_, v___y_2150_, v___y_2151_, v___y_2152_);
v_res_2154_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2154_, 0, _res.v0);
}
lean_dec(v___y_2152_);
lean_dec_ref(v___y_2151_);
lean_dec(v___y_2150_);
lean_dec_ref(v___y_2149_);
return v_res_2154_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_commitIfNoEx___at___00Lean_Meta_introSubstEq_spec__1(lean_object* v_00_u03b1_2155_, lean_object* v_x_2156_, lean_object* v___y_2157_, lean_object* v___y_2158_, lean_object* v___y_2159_, lean_object* v___y_2160_){
_start:
{
return l_Lean_commitIfNoEx___at___00Lean_Meta_introSubstEq_spec__1___redArg(v_x_2156_, v___y_2157_, v___y_2158_, v___y_2159_, v___y_2160_);
}
}
LEAN_EXPORT lean_object* l_Lean_commitIfNoEx___at___00Lean_Meta_introSubstEq_spec__1___boxed(lean_object* v_00_u03b1_2164_, lean_object* v_x_2165_, lean_object* v___y_2166_, lean_object* v___y_2167_, lean_object* v___y_2168_, lean_object* v___y_2169_, lean_object* v___y_2170_){
_start:
{
lean_object* v_res_2171_; 
{
struct lean_results_1 _res = l_Lean_commitIfNoEx___at___00Lean_Meta_introSubstEq_spec__1(v_00_u03b1_2164_, v_x_2165_, v___y_2166_, v___y_2167_, v___y_2168_, v___y_2169_);
v_res_2171_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2171_, 0, _res.v0);
}
lean_dec(v___y_2169_);
lean_dec_ref(v___y_2168_);
lean_dec(v___y_2167_);
lean_dec_ref(v___y_2166_);
return v_res_2171_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_Meta_introSubstEq_spec__0___redArg(lean_object* v_msg_2172_, lean_object* v___y_2173_, lean_object* v___y_2174_, lean_object* v___y_2175_, lean_object* v___y_2176_){
_start:
{
lean_object* v_ref_2178_; lean_object* v___y_2179_; uint8_t v___y_2180_; lean_object* v___x_2181_; uint8_t v_tag_2182_; 
v_ref_2178_ = lean_ctor_get(v___y_2175_, 2);
{
struct lean_results_1 _res = l_Lean_addMessageContextFull___at___00Lean_addTrace___at___00Lean_Meta_substCore_spec__2_spec__2(v_msg_2172_, v___y_2173_, v___y_2174_, v___y_2175_, v___y_2176_);
v___y_2179_ = _res.v0;
v___y_2180_ = _res.v1;
}
lean_inc(v_ref_2178_);
v___x_2181_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2181_, 0, v_ref_2178_);
lean_ctor_set(v___x_2181_, 1, v___y_2179_);
v_tag_2182_ = 1;
struct lean_results_1 _res = {v___x_2181_, v_tag_2182_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Meta_introSubstEq_spec__0___redArg___boxed(lean_object* v_msg_2183_, lean_object* v___y_2184_, lean_object* v___y_2185_, lean_object* v___y_2186_, lean_object* v___y_2187_, lean_object* v___y_2188_){
_start:
{
lean_object* v_res_2189_; 
{
struct lean_results_1 _res = l_Lean_throwError___at___00Lean_Meta_introSubstEq_spec__0___redArg(v_msg_2183_, v___y_2184_, v___y_2185_, v___y_2186_, v___y_2187_);
v_res_2189_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2189_, 0, _res.v0);
}
lean_dec(v___y_2187_);
lean_dec_ref(v___y_2186_);
lean_dec(v___y_2185_);
lean_dec_ref(v___y_2184_);
return v_res_2189_;
}
}
static lean_object* _init_l_Lean_Meta_introSubstEq___lam__0___closed__1(void){
_start:
{
lean_object* v___x_2191_; lean_object* v___x_2192_; 
v___x_2191_ = ((lean_object*)(l_Lean_Meta_introSubstEq___lam__0___closed__0));
v___x_2192_ = l_Lean_stringToMessageData(v___x_2191_);
return v___x_2192_;
}
}
static lean_object* _init_l_Lean_Meta_introSubstEq___lam__0___closed__3(void){
_start:
{
lean_object* v___x_2194_; lean_object* v___x_2195_; 
v___x_2194_ = ((lean_object*)(l_Lean_Meta_introSubstEq___lam__0___closed__2));
v___x_2195_ = l_Lean_stringToMessageData(v___x_2194_);
return v___x_2195_;
}
}
static lean_object* _init_l_Lean_Meta_introSubstEq___lam__0___closed__5(void){
_start:
{
lean_object* v___x_2197_; lean_object* v___x_2198_; 
v___x_2197_ = ((lean_object*)(l_Lean_Meta_introSubstEq___lam__0___closed__4));
v___x_2198_ = l_Lean_stringToMessageData(v___x_2197_);
return v___x_2198_;
}
}
static lean_object* _init_l_Lean_Meta_introSubstEq___lam__0___closed__7(void){
_start:
{
lean_object* v___x_2200_; lean_object* v___x_2201_; 
v___x_2200_ = ((lean_object*)(l_Lean_Meta_introSubstEq___lam__0___closed__6));
v___x_2201_ = l_Lean_stringToMessageData(v___x_2200_);
return v___x_2201_;
}
}
static lean_object* _init_l_Lean_Meta_introSubstEq___lam__0___closed__9(void){
_start:
{
lean_object* v___x_2203_; lean_object* v___x_2204_; 
v___x_2203_ = ((lean_object*)(l_Lean_Meta_introSubstEq___lam__0___closed__8));
v___x_2204_ = l_Lean_stringToMessageData(v___x_2203_);
return v___x_2204_;
}
}
static lean_object* _init_l_Lean_Meta_introSubstEq___lam__0___closed__17(void){
_start:
{
lean_object* v___x_2217_; lean_object* v___x_2218_; 
v___x_2217_ = ((lean_object*)(l_Lean_Meta_introSubstEq___lam__0___closed__16));
v___x_2218_ = l_Lean_stringToMessageData(v___x_2217_);
return v___x_2218_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_introSubstEq___lam__0(lean_object* v_mvarId_2227_, uint8_t v_substLHS_2228_, lean_object* v___y_2229_, lean_object* v___y_2230_, lean_object* v___y_2231_, lean_object* v___y_2232_){
_start:
{
lean_object* v___y_2234_; uint8_t v___y_2235_; 
lean_inc(v_mvarId_2227_);
{
struct lean_results_1 _res = l_Lean_MVarId_getType_x27(v_mvarId_2227_, v___y_2229_, v___y_2230_, v___y_2231_, v___y_2232_);
v___y_2234_ = _res.v0;
v___y_2235_ = _res.v1;
}
if (v___y_2235_ == 0)
{
if (lean_obj_tag(v___y_2234_) == 7)
{
lean_object* v_binderType_2240_; lean_object* v_body_2241_; uint8_t v___x_2242_; lean_object* v___y_2244_; lean_object* v___y_2245_; lean_object* v___y_2246_; lean_object* v___y_2247_; lean_object* v___y_2248_; lean_object* v___y_2249_; lean_object* v___y_2250_; lean_object* v___y_2251_; lean_object* v___y_2252_; lean_object* v___y_2253_; lean_object* v___y_2254_; lean_object* v___y_2289_; lean_object* v___y_2290_; lean_object* v___y_2291_; lean_object* v___y_2292_; lean_object* v___y_2293_; lean_object* v___y_2294_; lean_object* v___y_2295_; lean_object* v___y_2296_; lean_object* v_fst_2323_; lean_object* v_fst_2324_; lean_object* v_fst_2325_; lean_object* v_snd_2326_; lean_object* v___y_2327_; lean_object* v___y_2328_; lean_object* v___y_2329_; lean_object* v___y_2330_; lean_object* v___y_2337_; lean_object* v___y_2338_; lean_object* v___y_2339_; lean_object* v___y_2340_; 
v_binderType_2240_ = lean_ctor_get(v___y_2234_, 1);
lean_inc_ref(v_binderType_2240_);
v_body_2241_ = lean_ctor_get(v___y_2234_, 2);
lean_inc_ref(v_body_2241_);
lean_dec_ref_known(v___y_2234_, 3);
v___x_2242_ = l_Lean_Expr_hasLooseBVars(v_body_2241_);
if (v___x_2242_ == 0)
{
lean_object* v___y_2345_; uint8_t v___y_2346_; 
{
struct lean_results_1 _res = l_Lean_Meta_instantiateMVarsIfMVarApp___redArg(v_binderType_2240_, v___y_2230_);
v___y_2345_ = _res.v0;
v___y_2346_ = _res.v1;
}
if (v___y_2346_ == 0)
{
lean_object* v___x_2347_; uint8_t v___x_2348_; 
v___x_2347_ = l_Lean_Expr_cleanupAnnotations(v___y_2345_);
lean_dec(v___y_2345_);
v___x_2348_ = l_Lean_Expr_isApp(v___x_2347_);
if (v___x_2348_ == 0)
{
lean_dec_ref(v___x_2347_);
lean_dec_ref(v_body_2241_);
lean_dec(v_mvarId_2227_);
v___y_2337_ = v___y_2229_;
v___y_2338_ = v___y_2230_;
v___y_2339_ = v___y_2231_;
v___y_2340_ = v___y_2232_;
goto v___jp_2336_;
}
else
{
lean_object* v___x_2349_; uint8_t v___x_2350_; 
v___x_2349_ = l_Lean_Expr_appFnCleanup___redArg(v___x_2347_);
v___x_2350_ = l_Lean_Expr_isApp(v___x_2349_);
if (v___x_2350_ == 0)
{
lean_dec_ref(v___x_2349_);
lean_dec_ref(v___x_2347_);
lean_dec_ref(v_body_2241_);
lean_dec(v_mvarId_2227_);
v___y_2337_ = v___y_2229_;
v___y_2338_ = v___y_2230_;
v___y_2339_ = v___y_2231_;
v___y_2340_ = v___y_2232_;
goto v___jp_2336_;
}
else
{
lean_object* v___x_2351_; uint8_t v___x_2352_; 
v___x_2351_ = l_Lean_Expr_appFnCleanup___redArg(v___x_2349_);
v___x_2352_ = l_Lean_Expr_isApp(v___x_2351_);
if (v___x_2352_ == 0)
{
lean_dec_ref(v___x_2351_);
lean_dec_ref(v___x_2349_);
lean_dec_ref(v___x_2347_);
lean_dec_ref(v_body_2241_);
lean_dec(v_mvarId_2227_);
v___y_2337_ = v___y_2229_;
v___y_2338_ = v___y_2230_;
v___y_2339_ = v___y_2231_;
v___y_2340_ = v___y_2232_;
goto v___jp_2336_;
}
else
{
lean_object* v_arg_2353_; lean_object* v_arg_2354_; lean_object* v_arg_2355_; lean_object* v___x_2356_; lean_object* v___x_2357_; uint8_t v___x_2358_; 
v_arg_2353_ = lean_ctor_get(v___x_2347_, 1);
lean_inc_ref(v_arg_2353_);
lean_dec_ref(v___x_2347_);
v_arg_2354_ = lean_ctor_get(v___x_2349_, 1);
lean_inc_ref(v_arg_2354_);
lean_dec_ref(v___x_2349_);
v_arg_2355_ = lean_ctor_get(v___x_2351_, 1);
lean_inc_ref(v_arg_2355_);
v___x_2356_ = l_Lean_Expr_appFnCleanup___redArg(v___x_2351_);
lean_dec_ref(v___x_2351_);
v___x_2357_ = ((lean_object*)(l_Lean_Meta_introSubstEq___lam__0___closed__11));
v___x_2358_ = l_Lean_Expr_isConstOf(v___x_2356_, v___x_2357_);
if (v___x_2358_ == 0)
{
uint8_t v___x_2359_; 
v___x_2359_ = l_Lean_Expr_isApp(v___x_2356_);
if (v___x_2359_ == 0)
{
lean_dec_ref(v___x_2356_);
lean_dec_ref(v_arg_2355_);
lean_dec_ref(v_arg_2354_);
lean_dec_ref(v_arg_2353_);
lean_dec_ref(v_body_2241_);
lean_dec(v_mvarId_2227_);
v___y_2337_ = v___y_2229_;
v___y_2338_ = v___y_2230_;
v___y_2339_ = v___y_2231_;
v___y_2340_ = v___y_2232_;
goto v___jp_2336_;
}
else
{
lean_object* v___x_2360_; lean_object* v___x_2361_; uint8_t v___x_2362_; 
v___x_2360_ = l_Lean_Expr_appFnCleanup___redArg(v___x_2356_);
v___x_2361_ = ((lean_object*)(l_Lean_Meta_heqToEq___lam__0___closed__1));
v___x_2362_ = l_Lean_Expr_isConstOf(v___x_2360_, v___x_2361_);
lean_dec_ref(v___x_2360_);
if (v___x_2362_ == 0)
{
lean_dec_ref(v___x_2356_);
lean_dec_ref(v_arg_2355_);
lean_dec_ref(v_arg_2354_);
lean_dec_ref(v_arg_2353_);
lean_dec_ref(v_body_2241_);
lean_dec(v_mvarId_2227_);
v___y_2337_ = v___y_2229_;
v___y_2338_ = v___y_2230_;
v___y_2339_ = v___y_2231_;
v___y_2340_ = v___y_2232_;
goto v___jp_2336_;
}
else
{
lean_object* v_arg_2363_; lean_object* v___y_2365_; lean_object* v___y_2366_; lean_object* v___y_2367_; lean_object* v___y_2368_; lean_object* v___y_2371_; uint8_t v___y_2372_; 
v_arg_2363_ = lean_ctor_get(v___x_2356_, 1);
lean_inc_ref_n(v_arg_2363_, 2);
lean_dec_ref(v___x_2356_);
{
struct lean_results_1 _res = l_Lean_Meta_isExprDefEq(v_arg_2363_, v_arg_2354_, v___y_2229_, v___y_2230_, v___y_2231_, v___y_2232_);
v___y_2371_ = _res.v0;
v___y_2372_ = _res.v1;
}
if (v___y_2372_ == 0)
{
uint8_t v___x_2373_; 
v___x_2373_ = lean_unbox(v___y_2371_);
lean_dec(v___y_2371_);
if (v___x_2373_ == 0)
{
lean_object* v___x_2374_; lean_object* v___y_2375_; uint8_t v___y_2376_; uint8_t v_tag_2377_; 
lean_dec_ref(v_arg_2363_);
lean_dec_ref(v_arg_2355_);
lean_dec_ref(v_arg_2353_);
lean_dec_ref(v_body_2241_);
lean_dec(v_mvarId_2227_);
v___x_2374_ = lean_obj_once(&l_Lean_Meta_introSubstEq___lam__0___closed__17, &l_Lean_Meta_introSubstEq___lam__0___closed__17_once, _init_l_Lean_Meta_introSubstEq___lam__0___closed__17);
{
struct lean_results_1 _res = l_Lean_throwError___at___00Lean_Meta_introSubstEq_spec__0___redArg(v___x_2374_, v___y_2229_, v___y_2230_, v___y_2231_, v___y_2232_);
v___y_2375_ = _res.v0;
v___y_2376_ = _res.v1;
}
v_tag_2377_ = 1;
struct lean_results_1 _res = {v___y_2375_, v_tag_2377_};
return _res;
}
else
{
v___y_2365_ = v___y_2229_;
v___y_2366_ = v___y_2230_;
v___y_2367_ = v___y_2231_;
v___y_2368_ = v___y_2232_;
goto v___jp_2364_;
}
}
else
{
uint8_t v_tag_2378_; 
lean_dec_ref(v_arg_2363_);
lean_dec_ref(v_arg_2355_);
lean_dec_ref(v_arg_2353_);
lean_dec_ref(v_body_2241_);
lean_dec(v_mvarId_2227_);
v_tag_2378_ = 1;
struct lean_results_1 _res = {v___y_2371_, v_tag_2378_};
return _res;
}
v___jp_2364_:
{
if (v_substLHS_2228_ == 0)
{
lean_object* v___x_2369_; 
v___x_2369_ = ((lean_object*)(l_Lean_Meta_introSubstEq___lam__0___closed__13));
v_fst_2323_ = v_arg_2363_;
v_fst_2324_ = v_arg_2355_;
v_fst_2325_ = v_arg_2353_;
v_snd_2326_ = v___x_2369_;
v___y_2327_ = v___y_2365_;
v___y_2328_ = v___y_2366_;
v___y_2329_ = v___y_2367_;
v___y_2330_ = v___y_2368_;
goto v___jp_2322_;
}
else
{
lean_object* v___x_2370_; 
v___x_2370_ = ((lean_object*)(l_Lean_Meta_introSubstEq___lam__0___closed__15));
v_fst_2323_ = v_arg_2363_;
v_fst_2324_ = v_arg_2353_;
v_fst_2325_ = v_arg_2355_;
v_snd_2326_ = v___x_2370_;
v___y_2327_ = v___y_2365_;
v___y_2328_ = v___y_2366_;
v___y_2329_ = v___y_2367_;
v___y_2330_ = v___y_2368_;
goto v___jp_2322_;
}
}
}
}
}
else
{
lean_dec_ref(v___x_2356_);
if (v_substLHS_2228_ == 0)
{
lean_object* v___x_2379_; 
v___x_2379_ = ((lean_object*)(l_Lean_Meta_introSubstEq___lam__0___closed__19));
v_fst_2323_ = v_arg_2355_;
v_fst_2324_ = v_arg_2354_;
v_fst_2325_ = v_arg_2353_;
v_snd_2326_ = v___x_2379_;
v___y_2327_ = v___y_2229_;
v___y_2328_ = v___y_2230_;
v___y_2329_ = v___y_2231_;
v___y_2330_ = v___y_2232_;
goto v___jp_2322_;
}
else
{
lean_object* v___x_2380_; 
v___x_2380_ = ((lean_object*)(l_Lean_Meta_introSubstEq___lam__0___closed__21));
v_fst_2323_ = v_arg_2355_;
v_fst_2324_ = v_arg_2353_;
v_fst_2325_ = v_arg_2354_;
v_snd_2326_ = v___x_2380_;
v___y_2327_ = v___y_2229_;
v___y_2328_ = v___y_2230_;
v___y_2329_ = v___y_2231_;
v___y_2330_ = v___y_2232_;
goto v___jp_2322_;
}
}
}
}
}
}
else
{
uint8_t v_tag_2381_; 
lean_dec_ref(v_body_2241_);
lean_dec(v_mvarId_2227_);
v_tag_2381_ = 1;
struct lean_results_1 _res = {v___y_2345_, v_tag_2381_};
return _res;
}
}
else
{
lean_dec_ref(v_body_2241_);
lean_dec_ref(v_binderType_2240_);
lean_dec(v_mvarId_2227_);
goto v___jp_2236_;
}
v___jp_2243_:
{
lean_object* v___x_2255_; lean_object* v___x_2256_; uint8_t v___x_2257_; uint8_t v___x_2258_; lean_object* v___y_2259_; uint8_t v___y_2260_; 
v___x_2255_ = lean_mk_empty_array_with_capacity(v___y_2247_);
lean_inc_ref(v___x_2255_);
v___x_2256_ = lean_array_push(v___x_2255_, v___y_2250_);
v___x_2257_ = 1;
v___x_2258_ = 1;
{
struct lean_results_1 _res = l_Lean_Meta_mkLambdaFVars(v___x_2256_, v_body_2241_, v___x_2242_, v___x_2257_, v___x_2242_, v___x_2257_, v___x_2258_, v___y_2251_, v___y_2252_, v___y_2253_, v___y_2254_);
v___y_2259_ = _res.v0;
v___y_2260_ = _res.v1;
}
lean_dec_ref(v___x_2256_);
if (v___y_2260_ == 0)
{
lean_object* v___x_2261_; lean_object* v___x_2262_; lean_object* v___y_2263_; uint8_t v___y_2264_; 
lean_inc_ref(v___y_2245_);
v___x_2261_ = lean_array_push(v___x_2255_, v___y_2245_);
lean_inc(v___y_2259_);
v___x_2262_ = l_Lean_Expr_beta(v___y_2259_, v___x_2261_);
lean_inc(v___y_2244_);
{
struct lean_results_1 _res = l_Lean_MVarId_getTag(v___y_2244_, v___y_2251_, v___y_2252_, v___y_2253_, v___y_2254_);
v___y_2263_ = _res.v0;
v___y_2264_ = _res.v1;
}
if (v___y_2264_ == 0)
{
lean_object* v___y_2265_; uint8_t v___y_2266_; 
lean_inc_ref(v___x_2262_);
{
struct lean_results_1 _res = l_Lean_Meta_mkFreshExprSyntheticOpaqueMVar(v___x_2262_, v___y_2263_, v___y_2251_, v___y_2252_, v___y_2253_, v___y_2254_);
v___y_2265_ = _res.v0;
v___y_2266_ = _res.v1;
}
if (v___y_2266_ == 0)
{
lean_object* v___y_2267_; uint8_t v___y_2268_; 
{
struct lean_results_1 _res = l_Lean_Meta_getLevel(v___x_2262_, v___y_2251_, v___y_2252_, v___y_2253_, v___y_2254_);
v___y_2267_ = _res.v0;
v___y_2268_ = _res.v1;
}
if (v___y_2268_ == 0)
{
lean_object* v___y_2269_; uint8_t v___y_2270_; 
lean_inc_ref(v___y_2249_);
{
struct lean_results_1 _res = l_Lean_Meta_getLevel(v___y_2249_, v___y_2251_, v___y_2252_, v___y_2253_, v___y_2254_);
v___y_2269_ = _res.v0;
v___y_2270_ = _res.v1;
}
if (v___y_2270_ == 0)
{
lean_object* v___x_2271_; lean_object* v___x_2272_; lean_object* v___x_2273_; lean_object* v___x_2274_; lean_object* v___x_2275_; lean_object* v___y_2276_; uint8_t v___y_2277_; lean_object* v___x_2278_; lean_object* v___x_2279_; lean_object* v___x_2280_; lean_object* v___x_2281_; uint8_t v_tag_2282_; 
v___x_2271_ = lean_box(0);
v___x_2272_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2272_, 0, v___y_2269_);
lean_ctor_set(v___x_2272_, 1, v___x_2271_);
v___x_2273_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2273_, 0, v___y_2267_);
lean_ctor_set(v___x_2273_, 1, v___x_2272_);
lean_inc(v___y_2246_);
v___x_2274_ = l_Lean_mkConst(v___y_2246_, v___x_2273_);
lean_inc(v___y_2265_);
lean_inc_ref(v___y_2245_);
v___x_2275_ = l_Lean_mkApp4(v___x_2274_, v___y_2249_, v___y_2245_, v___y_2259_, v___y_2265_);
{
struct lean_results_1 _res = l_Lean_MVarId_assign___at___00Lean_Meta_substCore_spec__4___redArg(v___y_2244_, v___x_2275_, v___y_2252_);
v___y_2276_ = _res.v0;
v___y_2277_ = _res.v1;
}
lean_dec(v___y_2276_);
v___x_2278_ = l_Lean_Meta_FVarSubst_empty;
v___x_2279_ = l_Lean_Meta_FVarSubst_insert(v___x_2278_, v___y_2248_, v___y_2245_);
v___x_2280_ = l_Lean_Expr_mvarId_x21(v___y_2265_);
lean_dec(v___y_2265_);
v___x_2281_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2281_, 0, v___x_2279_);
lean_ctor_set(v___x_2281_, 1, v___x_2280_);
v_tag_2282_ = 0;
struct lean_results_1 _res = {v___x_2281_, v_tag_2282_};
return _res;
}
else
{
uint8_t v_tag_2283_; 
lean_dec(v___y_2267_);
lean_dec(v___y_2265_);
lean_dec(v___y_2259_);
lean_dec_ref(v___y_2249_);
lean_dec(v___y_2248_);
lean_dec_ref(v___y_2245_);
lean_dec(v___y_2244_);
v_tag_2283_ = 1;
struct lean_results_1 _res = {v___y_2269_, v_tag_2283_};
return _res;
}
}
else
{
uint8_t v_tag_2284_; 
lean_dec(v___y_2265_);
lean_dec(v___y_2259_);
lean_dec_ref(v___y_2249_);
lean_dec(v___y_2248_);
lean_dec_ref(v___y_2245_);
lean_dec(v___y_2244_);
v_tag_2284_ = 1;
struct lean_results_1 _res = {v___y_2267_, v_tag_2284_};
return _res;
}
}
else
{
uint8_t v_tag_2285_; 
lean_dec_ref(v___x_2262_);
lean_dec(v___y_2259_);
lean_dec_ref(v___y_2249_);
lean_dec(v___y_2248_);
lean_dec_ref(v___y_2245_);
lean_dec(v___y_2244_);
v_tag_2285_ = 1;
struct lean_results_1 _res = {v___y_2265_, v_tag_2285_};
return _res;
}
}
else
{
uint8_t v_tag_2286_; 
lean_dec_ref(v___x_2262_);
lean_dec(v___y_2259_);
lean_dec_ref(v___y_2249_);
lean_dec(v___y_2248_);
lean_dec_ref(v___y_2245_);
lean_dec(v___y_2244_);
v_tag_2286_ = 1;
struct lean_results_1 _res = {v___y_2263_, v_tag_2286_};
return _res;
}
}
else
{
uint8_t v_tag_2287_; 
lean_dec_ref(v___x_2255_);
lean_dec_ref(v___y_2249_);
lean_dec(v___y_2248_);
lean_dec_ref(v___y_2245_);
lean_dec(v___y_2244_);
v_tag_2287_ = 1;
struct lean_results_1 _res = {v___y_2259_, v_tag_2287_};
return _res;
}
}
v___jp_2288_:
{
lean_object* v___x_2297_; lean_object* v___x_2298_; lean_object* v___x_2299_; lean_object* v___x_2300_; lean_object* v___y_2301_; uint8_t v___y_2302_; 
v___x_2297_ = l_Lean_Expr_fvarId_x21(v___y_2292_);
v___x_2298_ = lean_unsigned_to_nat(1u);
v___x_2299_ = lean_mk_empty_array_with_capacity(v___x_2298_);
lean_inc(v___x_2297_);
v___x_2300_ = lean_array_push(v___x_2299_, v___x_2297_);
{
struct lean_results_1 _res = l_Lean_MVarId_revert(v_mvarId_2227_, v___x_2300_, v___x_2242_, v___x_2242_, v___y_2293_, v___y_2294_, v___y_2295_, v___y_2296_);
v___y_2301_ = _res.v0;
v___y_2302_ = _res.v1;
}
if (v___y_2302_ == 0)
{
lean_object* v_fst_2303_; lean_object* v_snd_2304_; lean_object* v___x_2306_; uint8_t v_isShared_2307_; uint8_t v_isSharedCheck_2320_; 
v_fst_2303_ = lean_ctor_get(v___y_2301_, 0);
v_snd_2304_ = lean_ctor_get(v___y_2301_, 1);
v_isSharedCheck_2320_ = !lean_is_exclusive(v___y_2301_);
if (v_isSharedCheck_2320_ == 0)
{
v___x_2306_ = v___y_2301_;
v_isShared_2307_ = v_isSharedCheck_2320_;
goto v_resetjp_2305_;
}
else
{
lean_inc(v_snd_2304_);
lean_inc(v_fst_2303_);
lean_dec(v___y_2301_);
v___x_2306_ = lean_box(0);
v_isShared_2307_ = v_isSharedCheck_2320_;
goto v_resetjp_2305_;
}
v_resetjp_2305_:
{
lean_object* v___x_2308_; uint8_t v___x_2309_; 
v___x_2308_ = lean_array_get_size(v_fst_2303_);
lean_dec(v_fst_2303_);
v___x_2309_ = lean_nat_dec_eq(v___x_2308_, v___x_2298_);
if (v___x_2309_ == 0)
{
lean_object* v___x_2310_; lean_object* v___x_2311_; lean_object* v___x_2313_; 
lean_dec(v_snd_2304_);
lean_dec(v___x_2297_);
lean_dec_ref(v___y_2291_);
lean_dec_ref(v___y_2289_);
lean_dec_ref(v_body_2241_);
v___x_2310_ = lean_obj_once(&l_Lean_Meta_introSubstEq___lam__0___closed__3, &l_Lean_Meta_introSubstEq___lam__0___closed__3_once, _init_l_Lean_Meta_introSubstEq___lam__0___closed__3);
v___x_2311_ = l_Lean_MessageData_ofExpr(v___y_2292_);
if (v_isShared_2307_ == 0)
{
lean_ctor_set_tag(v___x_2306_, 8);
lean_ctor_set(v___x_2306_, 1, v___x_2311_);
lean_ctor_set(v___x_2306_, 0, v___x_2310_);
v___x_2313_ = v___x_2306_;
goto v_reusejp_2312_;
}
else
{
lean_object* v_reuseFailAlloc_2319_; 
v_reuseFailAlloc_2319_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2319_, 0, v___x_2310_);
lean_ctor_set(v_reuseFailAlloc_2319_, 1, v___x_2311_);
v___x_2313_ = v_reuseFailAlloc_2319_;
goto v_reusejp_2312_;
}
v_reusejp_2312_:
{
lean_object* v___x_2314_; lean_object* v___x_2315_; lean_object* v___y_2316_; uint8_t v___y_2317_; uint8_t v_tag_2318_; 
v___x_2314_ = lean_obj_once(&l_Lean_Meta_introSubstEq___lam__0___closed__5, &l_Lean_Meta_introSubstEq___lam__0___closed__5_once, _init_l_Lean_Meta_introSubstEq___lam__0___closed__5);
v___x_2315_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2315_, 0, v___x_2313_);
lean_ctor_set(v___x_2315_, 1, v___x_2314_);
{
struct lean_results_1 _res = l_Lean_throwError___at___00Lean_Meta_introSubstEq_spec__0___redArg(v___x_2315_, v___y_2293_, v___y_2294_, v___y_2295_, v___y_2296_);
v___y_2316_ = _res.v0;
v___y_2317_ = _res.v1;
}
v_tag_2318_ = 1;
struct lean_results_1 _res = {v___y_2316_, v_tag_2318_};
return _res;
}
}
else
{
lean_del_object(v___x_2306_);
v___y_2244_ = v_snd_2304_;
v___y_2245_ = v___y_2289_;
v___y_2246_ = v___y_2290_;
v___y_2247_ = v___x_2298_;
v___y_2248_ = v___x_2297_;
v___y_2249_ = v___y_2291_;
v___y_2250_ = v___y_2292_;
v___y_2251_ = v___y_2293_;
v___y_2252_ = v___y_2294_;
v___y_2253_ = v___y_2295_;
v___y_2254_ = v___y_2296_;
goto v___jp_2243_;
}
}
}
else
{
uint8_t v_tag_2321_; 
lean_dec(v___x_2297_);
lean_dec_ref(v___y_2292_);
lean_dec_ref(v___y_2291_);
lean_dec_ref(v___y_2289_);
lean_dec_ref(v_body_2241_);
v_tag_2321_ = 1;
struct lean_results_1 _res = {v___y_2301_, v_tag_2321_};
return _res;
}
}
v___jp_2322_:
{
uint8_t v___x_2331_; 
v___x_2331_ = l_Lean_Expr_isFVar(v_fst_2325_);
if (v___x_2331_ == 0)
{
lean_object* v___x_2332_; lean_object* v___y_2333_; uint8_t v___y_2334_; uint8_t v_tag_2335_; 
lean_dec_ref(v_fst_2325_);
lean_dec_ref(v_fst_2324_);
lean_dec_ref(v_fst_2323_);
lean_dec_ref(v_body_2241_);
lean_dec(v_mvarId_2227_);
v___x_2332_ = lean_obj_once(&l_Lean_Meta_introSubstEq___lam__0___closed__7, &l_Lean_Meta_introSubstEq___lam__0___closed__7_once, _init_l_Lean_Meta_introSubstEq___lam__0___closed__7);
{
struct lean_results_1 _res = l_Lean_throwError___at___00Lean_Meta_introSubstEq_spec__0___redArg(v___x_2332_, v___y_2327_, v___y_2328_, v___y_2329_, v___y_2330_);
v___y_2333_ = _res.v0;
v___y_2334_ = _res.v1;
}
v_tag_2335_ = 1;
struct lean_results_1 _res = {v___y_2333_, v_tag_2335_};
return _res;
}
else
{
v___y_2289_ = v_fst_2324_;
v___y_2290_ = v_snd_2326_;
v___y_2291_ = v_fst_2323_;
v___y_2292_ = v_fst_2325_;
v___y_2293_ = v___y_2327_;
v___y_2294_ = v___y_2328_;
v___y_2295_ = v___y_2329_;
v___y_2296_ = v___y_2330_;
goto v___jp_2288_;
}
}
v___jp_2336_:
{
lean_object* v___x_2341_; lean_object* v___y_2342_; uint8_t v___y_2343_; uint8_t v_tag_2344_; 
v___x_2341_ = lean_obj_once(&l_Lean_Meta_introSubstEq___lam__0___closed__9, &l_Lean_Meta_introSubstEq___lam__0___closed__9_once, _init_l_Lean_Meta_introSubstEq___lam__0___closed__9);
{
struct lean_results_1 _res = l_Lean_throwError___at___00Lean_Meta_introSubstEq_spec__0___redArg(v___x_2341_, v___y_2337_, v___y_2338_, v___y_2339_, v___y_2340_);
v___y_2342_ = _res.v0;
v___y_2343_ = _res.v1;
}
v_tag_2344_ = 1;
struct lean_results_1 _res = {v___y_2342_, v_tag_2344_};
return _res;
}
}
else
{
lean_dec(v___y_2234_);
lean_dec(v_mvarId_2227_);
goto v___jp_2236_;
}
v___jp_2236_:
{
lean_object* v___x_2237_; 
v___x_2237_ = lean_obj_once(&l_Lean_Meta_introSubstEq___lam__0___closed__1, &l_Lean_Meta_introSubstEq___lam__0___closed__1_once, _init_l_Lean_Meta_introSubstEq___lam__0___closed__1);
return l_Lean_throwError___at___00Lean_Meta_introSubstEq_spec__0___redArg(v___x_2237_, v___y_2229_, v___y_2230_, v___y_2231_, v___y_2232_);
}
}
else
{
uint8_t v_tag_2382_; 
lean_dec(v_mvarId_2227_);
v_tag_2382_ = 1;
struct lean_results_1 _res = {v___y_2234_, v_tag_2382_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_introSubstEq___lam__0___boxed(lean_object* v_mvarId_2383_, lean_object* v_substLHS_2384_, lean_object* v___y_2385_, lean_object* v___y_2386_, lean_object* v___y_2387_, lean_object* v___y_2388_, lean_object* v___y_2389_){
_start:
{
uint8_t v_substLHS_boxed_2390_; lean_object* v_res_2391_; 
v_substLHS_boxed_2390_ = lean_unbox(v_substLHS_2384_);
{
struct lean_results_1 _res = l_Lean_Meta_introSubstEq___lam__0(v_mvarId_2383_, v_substLHS_boxed_2390_, v___y_2385_, v___y_2386_, v___y_2387_, v___y_2388_);
v_res_2391_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2391_, 0, _res.v0);
}
lean_dec(v___y_2388_);
lean_dec_ref(v___y_2387_);
lean_dec(v___y_2386_);
lean_dec_ref(v___y_2385_);
return v_res_2391_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00Lean_Meta_introSubstEq_spec__2_spec__2_spec__3_spec__4___redArg(lean_object* v_keys_2392_, lean_object* v_k_2393_, uint8_t v_miss_2394_, size_t v_i_2395_){
_start:
{
size_t v___x_2396_; uint8_t v___x_2397_; 
v___x_2396_ = lean_array_size(v_keys_2392_);
v___x_2397_ = lean_usize_dec_lt(v_i_2395_, v___x_2396_);
if (v___x_2397_ == 0)
{
return v_miss_2394_;
}
else
{
lean_object* v_key_2398_; uint8_t v___x_2399_; 
v_key_2398_ = lean_array_uget_borrowed(v_keys_2392_, v_i_2395_);
v___x_2399_ = l_Lean_instBEqMVarId_beq(v_k_2393_, v_key_2398_);
if (v___x_2399_ == 0)
{
size_t v___x_2400_; size_t v___x_2401_; 
v___x_2400_ = ((size_t)1ULL);
v___x_2401_ = lean_usize_add(v_i_2395_, v___x_2400_);
v_i_2395_ = v___x_2401_;
goto _start;
}
else
{
return v___x_2399_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00Lean_Meta_introSubstEq_spec__2_spec__2_spec__3_spec__4___redArg___boxed(lean_object* v_keys_2403_, lean_object* v_k_2404_, lean_object* v_miss_2405_, lean_object* v_i_2406_){
_start:
{
uint8_t v_miss_boxed_2407_; size_t v_i_boxed_2408_; uint8_t v_res_2409_; lean_object* v_r_2410_; 
v_miss_boxed_2407_ = lean_unbox(v_miss_2405_);
v_i_boxed_2408_ = lean_unbox_usize(v_i_2406_);
lean_dec(v_i_2406_);
v_res_2409_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00Lean_Meta_introSubstEq_spec__2_spec__2_spec__3_spec__4___redArg(v_keys_2403_, v_k_2404_, v_miss_boxed_2407_, v_i_boxed_2408_);
lean_dec(v_k_2404_);
lean_dec_ref(v_keys_2403_);
v_r_2410_ = lean_box(v_res_2409_);
return v_r_2410_;
}
}
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00Lean_Meta_introSubstEq_spec__2_spec__2_spec__3___redArg(lean_object* v_x_2411_, size_t v_x_2412_, lean_object* v_x_2413_){
_start:
{
if (lean_ptr_tag(v_x_2411_) == 0)
{
lean_object* v_es_2414_; lean_object* v___x_2415_; size_t v___x_2416_; size_t v___x_2417_; lean_object* v_j_2418_; lean_object* v___x_2419_; 
v_es_2414_ = lean_ctor_get(v_x_2411_, 0);
v___x_2415_ = lean_box(2);
v___x_2416_ = ((size_t)31ULL);
v___x_2417_ = lean_usize_land(v_x_2412_, v___x_2416_);
v_j_2418_ = lean_usize_to_nat(v___x_2417_);
v___x_2419_ = lean_array_get_borrowed(v___x_2415_, v_es_2414_, v_j_2418_);
lean_dec(v_j_2418_);
switch(lean_obj_tag(v___x_2419_))
{
case 0:
{
lean_object* v_key_2420_; uint8_t v___x_2421_; 
v_key_2420_ = lean_ctor_get(v___x_2419_, 0);
v___x_2421_ = l_Lean_instBEqMVarId_beq(v_x_2413_, v_key_2420_);
return v___x_2421_;
}
case 1:
{
lean_object* v_node_2422_; size_t v___x_2423_; size_t v___x_2424_; 
v_node_2422_ = lean_ctor_get(v___x_2419_, 0);
v___x_2423_ = ((size_t)5ULL);
v___x_2424_ = lean_usize_shift_right(v_x_2412_, v___x_2423_);
v_x_2411_ = v_node_2422_;
v_x_2412_ = v___x_2424_;
goto _start;
}
case 2:
{
uint8_t v___x_2426_; 
v___x_2426_ = 0;
return v___x_2426_;
}
default: LEAN_UNREACHABLE();
}
}
else
{
lean_object* v_ks_2427_; uint8_t v___x_2428_; size_t v_i_2429_; uint8_t v___x_2430_; 
v_ks_2427_ = lean_ctor_get(v_x_2411_, 0);
v___x_2428_ = 0;
v_i_2429_ = ((size_t)0ULL);
v___x_2430_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00Lean_Meta_introSubstEq_spec__2_spec__2_spec__3_spec__4___redArg(v_ks_2427_, v_x_2413_, v___x_2428_, v_i_2429_);
return v___x_2430_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00Lean_Meta_introSubstEq_spec__2_spec__2_spec__3___redArg___boxed(lean_object* v_x_2431_, lean_object* v_x_2432_, lean_object* v_x_2433_){
_start:
{
size_t v_x_9420__boxed_2434_; uint8_t v_res_2435_; lean_object* v_r_2436_; 
v_x_9420__boxed_2434_ = lean_unbox_usize(v_x_2432_);
lean_dec(v_x_2432_);
v_res_2435_ = l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00Lean_Meta_introSubstEq_spec__2_spec__2_spec__3___redArg(v_x_2431_, v_x_9420__boxed_2434_, v_x_2433_);
lean_dec(v_x_2433_);
lean_dec_ref(v_x_2431_);
v_r_2436_ = lean_box(v_res_2435_);
return v_r_2436_;
}
}
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00Lean_Meta_introSubstEq_spec__2_spec__2___redArg(lean_object* v_x_2437_, lean_object* v_x_2438_){
_start:
{
uint64_t v___x_2439_; size_t v___x_2440_; uint8_t v___x_2441_; 
v___x_2439_ = l_Lean_instHashableMVarId_hash(v_x_2438_);
v___x_2440_ = lean_uint64_to_usize(v___x_2439_);
v___x_2441_ = l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00Lean_Meta_introSubstEq_spec__2_spec__2_spec__3___redArg(v_x_2437_, v___x_2440_, v_x_2438_);
return v___x_2441_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00Lean_Meta_introSubstEq_spec__2_spec__2___redArg___boxed(lean_object* v_x_2442_, lean_object* v_x_2443_){
_start:
{
uint8_t v_res_2444_; lean_object* v_r_2445_; 
v_res_2444_ = l_Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00Lean_Meta_introSubstEq_spec__2_spec__2___redArg(v_x_2442_, v_x_2443_);
lean_dec(v_x_2443_);
lean_dec_ref(v_x_2442_);
v_r_2445_ = lean_box(v_res_2444_);
return v_r_2445_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_isAssigned___at___00Lean_Meta_introSubstEq_spec__2___redArg(lean_object* v_mvarId_2446_, lean_object* v___y_2447_){
_start:
{
lean_object* v___x_2449_; lean_object* v_mctx_2450_; lean_object* v_eAssignment_2451_; uint8_t v___x_2452_; uint8_t v_tag_2453_; lean_object* v___x_2454_; 
v___x_2449_ = lean_st_ref_get(v___y_2447_);
v_mctx_2450_ = lean_ctor_get(v___x_2449_, 0);
lean_inc_ref(v_mctx_2450_);
lean_dec(v___x_2449_);
v_eAssignment_2451_ = lean_ctor_get(v_mctx_2450_, 8);
lean_inc_ref(v_eAssignment_2451_);
lean_dec_ref(v_mctx_2450_);
v___x_2452_ = l_Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00Lean_Meta_introSubstEq_spec__2_spec__2___redArg(v_eAssignment_2451_, v_mvarId_2446_);
lean_dec_ref(v_eAssignment_2451_);
v_tag_2453_ = 0;
v___x_2454_ = lean_box(v___x_2452_);
struct lean_results_1 _res = {v___x_2454_, v_tag_2453_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_isAssigned___at___00Lean_Meta_introSubstEq_spec__2___redArg___boxed(lean_object* v_mvarId_2455_, lean_object* v___y_2456_, lean_object* v___y_2457_){
_start:
{
lean_object* v_res_2458_; 
{
struct lean_results_1 _res = l_Lean_MVarId_isAssigned___at___00Lean_Meta_introSubstEq_spec__2___redArg(v_mvarId_2455_, v___y_2456_);
v_res_2458_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2458_, 0, _res.v0);
}
lean_dec(v___y_2456_);
lean_dec(v_mvarId_2455_);
return v_res_2458_;
}
}
static lean_object* _init_l_Lean_Meta_introSubstEq___lam__1___closed__1(void){
_start:
{
lean_object* v___x_2460_; lean_object* v___x_2461_; 
v___x_2460_ = ((lean_object*)(l_Lean_Meta_introSubstEq___lam__1___closed__0));
v___x_2461_ = l_Lean_stringToMessageData(v___x_2460_);
return v___x_2461_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_introSubstEq___lam__1(lean_object* v_mvarId_2462_, uint8_t v___x_2463_, lean_object* v_____r_2464_, lean_object* v___y_2465_, lean_object* v___y_2466_, lean_object* v___y_2467_, lean_object* v___y_2468_){
_start:
{
lean_object* v___y_2482_; uint8_t v___y_2483_; uint8_t v___x_2484_; 
{
struct lean_results_1 _res = l_Lean_MVarId_isAssigned___at___00Lean_Meta_introSubstEq_spec__2___redArg(v_mvarId_2462_, v___y_2466_);
v___y_2482_ = _res.v0;
v___y_2483_ = _res.v1;
}
v___x_2484_ = lean_unbox(v___y_2482_);
lean_dec(v___y_2482_);
if (v___x_2484_ == 0)
{
goto v___jp_2470_;
}
else
{
lean_object* v___x_2485_; lean_object* v___y_2486_; uint8_t v___y_2487_; uint8_t v_tag_2488_; 
lean_dec(v_mvarId_2462_);
v___x_2485_ = lean_obj_once(&l_Lean_Meta_introSubstEq___lam__1___closed__1, &l_Lean_Meta_introSubstEq___lam__1___closed__1_once, _init_l_Lean_Meta_introSubstEq___lam__1___closed__1);
{
struct lean_results_1 _res = l_Lean_throwError___at___00Lean_Meta_introSubstEq_spec__0___redArg(v___x_2485_, v___y_2465_, v___y_2466_, v___y_2467_, v___y_2468_);
v___y_2486_ = _res.v0;
v___y_2487_ = _res.v1;
}
v_tag_2488_ = 1;
struct lean_results_1 _res = {v___y_2486_, v_tag_2488_};
return _res;
}
v___jp_2470_:
{
lean_object* v___y_2471_; uint8_t v___y_2472_; 
{
struct lean_results_1 _res = l_Lean_Meta_intro1Core(v_mvarId_2462_, v___x_2463_, v___y_2465_, v___y_2466_, v___y_2467_, v___y_2468_);
v___y_2471_ = _res.v0;
v___y_2472_ = _res.v1;
}
if (v___y_2472_ == 0)
{
lean_object* v_fst_2473_; lean_object* v_snd_2474_; lean_object* v___x_2475_; lean_object* v___y_2476_; uint8_t v___y_2477_; 
v_fst_2473_ = lean_ctor_get(v___y_2471_, 0);
lean_inc(v_fst_2473_);
v_snd_2474_ = lean_ctor_get(v___y_2471_, 1);
lean_inc(v_snd_2474_);
lean_dec(v___y_2471_);
v___x_2475_ = lean_box(0);
{
struct lean_results_1 _res = l_Lean_Meta_substEq(v_snd_2474_, v_fst_2473_, v___x_2475_, v___y_2465_, v___y_2466_, v___y_2467_, v___y_2468_);
v___y_2476_ = _res.v0;
v___y_2477_ = _res.v1;
}
if (v___y_2477_ == 0)
{
lean_object* v___x_2478_; uint8_t v_tag_2479_; 
v___x_2478_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2478_, 0, v___y_2476_);
v_tag_2479_ = 0;
struct lean_results_1 _res = {v___x_2478_, v_tag_2479_};
return _res;
}
else
{
uint8_t v_tag_2480_; 
v_tag_2480_ = 1;
struct lean_results_1 _res = {v___y_2476_, v_tag_2480_};
return _res;
}
}
else
{
uint8_t v_tag_2481_; 
v_tag_2481_ = 1;
struct lean_results_1 _res = {v___y_2471_, v_tag_2481_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_introSubstEq___lam__1___boxed(lean_object* v_mvarId_2489_, lean_object* v___x_2490_, lean_object* v_____r_2491_, lean_object* v___y_2492_, lean_object* v___y_2493_, lean_object* v___y_2494_, lean_object* v___y_2495_, lean_object* v___y_2496_){
_start:
{
uint8_t v___x_9505__boxed_2497_; lean_object* v_res_2498_; 
v___x_9505__boxed_2497_ = lean_unbox(v___x_2490_);
{
struct lean_results_1 _res = l_Lean_Meta_introSubstEq___lam__1(v_mvarId_2489_, v___x_9505__boxed_2497_, v_____r_2491_, v___y_2492_, v___y_2493_, v___y_2494_, v___y_2495_);
v_res_2498_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2498_, 0, _res.v0);
}
lean_dec(v___y_2495_);
lean_dec_ref(v___y_2494_);
lean_dec(v___y_2493_);
lean_dec_ref(v___y_2492_);
return v_res_2498_;
}
}
static lean_object* _init_l_Lean_Meta_introSubstEq___closed__2(void){
_start:
{
lean_object* v___x_2502_; lean_object* v___x_2503_; lean_object* v___x_2504_; 
v___x_2502_ = ((lean_object*)(l_Lean_Meta_substCore___lam__3___closed__22));
v___x_2503_ = ((lean_object*)(l_Lean_Meta_substCore___lam__1___closed__1));
v___x_2504_ = l_Lean_Name_append(v___x_2503_, v___x_2502_);
return v___x_2504_;
}
}
static lean_object* _init_l_Lean_Meta_introSubstEq___closed__4(void){
_start:
{
lean_object* v___x_2506_; lean_object* v___x_2507_; 
v___x_2506_ = ((lean_object*)(l_Lean_Meta_introSubstEq___closed__3));
v___x_2507_ = l_Lean_stringToMessageData(v___x_2506_);
return v___x_2507_;
}
}
static lean_object* _init_l_Lean_Meta_introSubstEq___closed__6(void){
_start:
{
lean_object* v___x_2509_; lean_object* v___x_2510_; 
v___x_2509_ = ((lean_object*)(l_Lean_Meta_introSubstEq___closed__5));
v___x_2510_ = l_Lean_stringToMessageData(v___x_2509_);
return v___x_2510_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_introSubstEq(lean_object* v_mvarId_2511_, uint8_t v_substLHS_2512_, lean_object* v_a_2513_, lean_object* v_a_2514_, lean_object* v_a_2515_, lean_object* v_a_2516_){
_start:
{
lean_object* v___y_2519_; lean_object* v___x_2525_; lean_object* v___f_2526_; lean_object* v___x_2527_; lean_object* v___y_2528_; uint8_t v___y_2529_; 
v___x_2525_ = lean_box(v_substLHS_2512_);
lean_inc_n(v_mvarId_2511_, 2);
v___f_2526_ = lean_alloc_closure((void*)(l_Lean_Meta_introSubstEq___lam__0___boxed), 7, 2);
lean_closure_set(v___f_2526_, 0, v_mvarId_2511_);
lean_closure_set(v___f_2526_, 1, v___x_2525_);
v___x_2527_ = ((lean_object*)(l_Lean_Meta_introSubstEq___closed__1));
{
struct lean_results_1 _res = l_Lean_MVarId_checkNotAssigned(v_mvarId_2511_, v___x_2527_, v_a_2513_, v_a_2514_, v_a_2515_, v_a_2516_);
v___y_2528_ = _res.v0;
v___y_2529_ = _res.v1;
}
if (v___y_2529_ == 0)
{
lean_object* v___x_2530_; lean_object* v___y_2531_; uint8_t v___y_2532_; 
lean_dec(v___y_2528_);
lean_inc(v_mvarId_2511_);
v___x_2530_ = lean_alloc_closure((void*)(l_Lean_MVarId_withContext___at___00Lean_Meta_substCore_spec__7___boxed), 8, 3);
lean_closure_set(v___x_2530_, 0, lean_box(0));
lean_closure_set(v___x_2530_, 1, v_mvarId_2511_);
lean_closure_set(v___x_2530_, 2, v___f_2526_);
{
struct lean_results_1 _res = l_Lean_commitIfNoEx___at___00Lean_Meta_introSubstEq_spec__1___redArg(v___x_2530_, v_a_2513_, v_a_2514_, v_a_2515_, v_a_2516_);
v___y_2531_ = _res.v0;
v___y_2532_ = _res.v1;
}
if (v___y_2532_ == 0)
{
lean_dec(v_mvarId_2511_);
struct lean_results_1 _res = {v___y_2531_, v___y_2532_};
return _res;
}
else
{
uint8_t v___x_2533_; 
v___x_2533_ = l_Lean_Exception_isInterrupt(v___y_2531_);
if (v___x_2533_ == 0)
{
uint8_t v___x_2534_; 
lean_inc(v___y_2531_);
v___x_2534_ = l_Lean_Exception_isRuntime(v___y_2531_);
if (v___x_2534_ == 0)
{
lean_object* v_toCold_2535_; lean_object* v_options_2536_; lean_object* v_inheritedTraceOptions_2537_; uint8_t v_hasTrace_2538_; 
v_toCold_2535_ = lean_ctor_get(v_a_2515_, 0);
v_options_2536_ = lean_ctor_get(v_toCold_2535_, 2);
v_inheritedTraceOptions_2537_ = lean_ctor_get(v_toCold_2535_, 11);
v_hasTrace_2538_ = lean_ctor_get_uint8(v_options_2536_, sizeof(void*)*1);
if (v_hasTrace_2538_ == 0)
{
lean_dec(v___y_2531_);
goto v___jp_2539_;
}
else
{
lean_object* v___x_2542_; lean_object* v___x_2543_; uint8_t v___x_2544_; 
v___x_2542_ = ((lean_object*)(l_Lean_Meta_substCore___lam__3___closed__22));
v___x_2543_ = lean_obj_once(&l_Lean_Meta_introSubstEq___closed__2, &l_Lean_Meta_introSubstEq___closed__2_once, _init_l_Lean_Meta_introSubstEq___closed__2);
v___x_2544_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_2537_, v_options_2536_, v___x_2543_);
if (v___x_2544_ == 0)
{
lean_dec(v___y_2531_);
goto v___jp_2539_;
}
else
{
lean_object* v___x_2545_; lean_object* v___x_2546_; lean_object* v___x_2547_; lean_object* v___x_2548_; lean_object* v___x_2549_; lean_object* v___x_2550_; lean_object* v___x_2551_; lean_object* v___y_2552_; uint8_t v___y_2553_; 
v___x_2545_ = lean_obj_once(&l_Lean_Meta_introSubstEq___closed__4, &l_Lean_Meta_introSubstEq___closed__4_once, _init_l_Lean_Meta_introSubstEq___closed__4);
v___x_2546_ = l_Lean_Exception_toMessageData(v___y_2531_);
lean_dec(v___y_2531_);
v___x_2547_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2547_, 0, v___x_2545_);
lean_ctor_set(v___x_2547_, 1, v___x_2546_);
v___x_2548_ = lean_obj_once(&l_Lean_Meta_introSubstEq___closed__6, &l_Lean_Meta_introSubstEq___closed__6_once, _init_l_Lean_Meta_introSubstEq___closed__6);
v___x_2549_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2549_, 0, v___x_2547_);
lean_ctor_set(v___x_2549_, 1, v___x_2548_);
lean_inc(v_mvarId_2511_);
v___x_2550_ = lean_alloc_ctor(2, 1, 0);
lean_ctor_set(v___x_2550_, 0, v_mvarId_2511_);
v___x_2551_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2551_, 0, v___x_2549_);
lean_ctor_set(v___x_2551_, 1, v___x_2550_);
{
struct lean_results_1 _res = l_Lean_addTrace___at___00Lean_Meta_substCore_spec__2(v___x_2542_, v___x_2551_, v_a_2513_, v_a_2514_, v_a_2515_, v_a_2516_);
v___y_2552_ = _res.v0;
v___y_2553_ = _res.v1;
}
if (v___y_2553_ == 0)
{
lean_object* v___x_2554_; 
{
struct lean_results_1 _res = l_Lean_Meta_introSubstEq___lam__1(v_mvarId_2511_, v___x_2534_, v___y_2552_, v_a_2513_, v_a_2514_, v_a_2515_, v_a_2516_);
v___x_2554_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_2554_, 0, _res.v0);
}
v___y_2519_ = v___x_2554_;
goto v___jp_2518_;
}
else
{
uint8_t v_tag_2555_; 
lean_dec(v_mvarId_2511_);
v_tag_2555_ = 1;
struct lean_results_1 _res = {v___y_2552_, v_tag_2555_};
return _res;
}
}
}
v___jp_2539_:
{
lean_object* v___x_2540_; lean_object* v___x_2541_; 
v___x_2540_ = lean_box(0);
{
struct lean_results_1 _res = l_Lean_Meta_introSubstEq___lam__1(v_mvarId_2511_, v___x_2534_, v___x_2540_, v_a_2513_, v_a_2514_, v_a_2515_, v_a_2516_);
v___x_2541_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_2541_, 0, _res.v0);
}
v___y_2519_ = v___x_2541_;
goto v___jp_2518_;
}
}
else
{
lean_dec(v_mvarId_2511_);
struct lean_results_1 _res = {v___y_2531_, v___y_2532_};
return _res;
}
}
else
{
lean_dec(v_mvarId_2511_);
struct lean_results_1 _res = {v___y_2531_, v___y_2532_};
return _res;
}
}
}
else
{
uint8_t v_tag_2556_; 
lean_dec_ref(v___f_2526_);
lean_dec(v_mvarId_2511_);
v_tag_2556_ = 1;
struct lean_results_1 _res = {v___y_2528_, v_tag_2556_};
return _res;
}
v___jp_2518_:
{
if (lean_ptr_tag(v___y_2519_) == 0)
{
lean_object* v_a_2520_; lean_object* v_a_2521_; uint8_t v_tag_2522_; 
v_a_2520_ = lean_ctor_get(v___y_2519_, 0);
lean_inc(v_a_2520_);
lean_dec_ref_known(v___y_2519_, 1);
v_a_2521_ = lean_ctor_get(v_a_2520_, 0);
lean_inc(v_a_2521_);
lean_dec(v_a_2520_);
v_tag_2522_ = 0;
struct lean_results_1 _res = {v_a_2521_, v_tag_2522_};
return _res;
}
else
{
lean_object* v_a_2523_; uint8_t v_tag_2524_; 
v_a_2523_ = lean_ctor_get(v___y_2519_, 0);
lean_inc(v_a_2523_);
lean_dec_ref_known(v___y_2519_, 1);
v_tag_2524_ = 1;
struct lean_results_1 _res = {v_a_2523_, v_tag_2524_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_introSubstEq___boxed(lean_object* v_mvarId_2557_, lean_object* v_substLHS_2558_, lean_object* v_a_2559_, lean_object* v_a_2560_, lean_object* v_a_2561_, lean_object* v_a_2562_, lean_object* v_a_2563_){
_start:
{
uint8_t v_substLHS_boxed_2564_; lean_object* v_res_2565_; 
v_substLHS_boxed_2564_ = lean_unbox(v_substLHS_2558_);
{
struct lean_results_1 _res = l_Lean_Meta_introSubstEq(v_mvarId_2557_, v_substLHS_boxed_2564_, v_a_2559_, v_a_2560_, v_a_2561_, v_a_2562_);
v_res_2565_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2565_, 0, _res.v0);
}
lean_dec(v_a_2562_);
lean_dec_ref(v_a_2561_);
lean_dec(v_a_2560_);
lean_dec_ref(v_a_2559_);
return v_res_2565_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_Meta_introSubstEq_spec__0(lean_object* v_00_u03b1_2566_, lean_object* v_msg_2567_, lean_object* v___y_2568_, lean_object* v___y_2569_, lean_object* v___y_2570_, lean_object* v___y_2571_){
_start:
{
return l_Lean_throwError___at___00Lean_Meta_introSubstEq_spec__0___redArg(v_msg_2567_, v___y_2568_, v___y_2569_, v___y_2570_, v___y_2571_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Meta_introSubstEq_spec__0___boxed(lean_object* v_00_u03b1_2575_, lean_object* v_msg_2576_, lean_object* v___y_2577_, lean_object* v___y_2578_, lean_object* v___y_2579_, lean_object* v___y_2580_, lean_object* v___y_2581_){
_start:
{
lean_object* v_res_2582_; 
{
struct lean_results_1 _res = l_Lean_throwError___at___00Lean_Meta_introSubstEq_spec__0(v_00_u03b1_2575_, v_msg_2576_, v___y_2577_, v___y_2578_, v___y_2579_, v___y_2580_);
v_res_2582_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2582_, 0, _res.v0);
}
lean_dec(v___y_2580_);
lean_dec_ref(v___y_2579_);
lean_dec(v___y_2578_);
lean_dec_ref(v___y_2577_);
return v_res_2582_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_isAssigned___at___00Lean_Meta_introSubstEq_spec__2(lean_object* v_mvarId_2583_, lean_object* v___y_2584_, lean_object* v___y_2585_, lean_object* v___y_2586_, lean_object* v___y_2587_){
_start:
{
return l_Lean_MVarId_isAssigned___at___00Lean_Meta_introSubstEq_spec__2___redArg(v_mvarId_2583_, v___y_2585_);
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_isAssigned___at___00Lean_Meta_introSubstEq_spec__2___boxed(lean_object* v_mvarId_2591_, lean_object* v___y_2592_, lean_object* v___y_2593_, lean_object* v___y_2594_, lean_object* v___y_2595_, lean_object* v___y_2596_){
_start:
{
lean_object* v_res_2597_; 
{
struct lean_results_1 _res = l_Lean_MVarId_isAssigned___at___00Lean_Meta_introSubstEq_spec__2(v_mvarId_2591_, v___y_2592_, v___y_2593_, v___y_2594_, v___y_2595_);
v_res_2597_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2597_, 0, _res.v0);
}
lean_dec(v___y_2595_);
lean_dec_ref(v___y_2594_);
lean_dec(v___y_2593_);
lean_dec_ref(v___y_2592_);
lean_dec(v_mvarId_2591_);
return v_res_2597_;
}
}
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00Lean_Meta_introSubstEq_spec__2_spec__2(lean_object* v_00_u03b2_2598_, lean_object* v_x_2599_, lean_object* v_x_2600_){
_start:
{
uint8_t v___x_2601_; 
v___x_2601_ = l_Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00Lean_Meta_introSubstEq_spec__2_spec__2___redArg(v_x_2599_, v_x_2600_);
return v___x_2601_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00Lean_Meta_introSubstEq_spec__2_spec__2___boxed(lean_object* v_00_u03b2_2602_, lean_object* v_x_2603_, lean_object* v_x_2604_){
_start:
{
uint8_t v_res_2605_; lean_object* v_r_2606_; 
v_res_2605_ = l_Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00Lean_Meta_introSubstEq_spec__2_spec__2(v_00_u03b2_2602_, v_x_2603_, v_x_2604_);
lean_dec(v_x_2604_);
lean_dec_ref(v_x_2603_);
v_r_2606_ = lean_box(v_res_2605_);
return v_r_2606_;
}
}
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00Lean_Meta_introSubstEq_spec__2_spec__2_spec__3(lean_object* v_00_u03b2_2607_, lean_object* v_x_2608_, size_t v_x_2609_, lean_object* v_x_2610_){
_start:
{
uint8_t v___x_2611_; 
v___x_2611_ = l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00Lean_Meta_introSubstEq_spec__2_spec__2_spec__3___redArg(v_x_2608_, v_x_2609_, v_x_2610_);
return v___x_2611_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00Lean_Meta_introSubstEq_spec__2_spec__2_spec__3___boxed(lean_object* v_00_u03b2_2612_, lean_object* v_x_2613_, lean_object* v_x_2614_, lean_object* v_x_2615_){
_start:
{
size_t v_x_9750__boxed_2616_; uint8_t v_res_2617_; lean_object* v_r_2618_; 
v_x_9750__boxed_2616_ = lean_unbox_usize(v_x_2614_);
lean_dec(v_x_2614_);
v_res_2617_ = l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00Lean_Meta_introSubstEq_spec__2_spec__2_spec__3(v_00_u03b2_2612_, v_x_2613_, v_x_9750__boxed_2616_, v_x_2615_);
lean_dec(v_x_2615_);
lean_dec_ref(v_x_2613_);
v_r_2618_ = lean_box(v_res_2617_);
return v_r_2618_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00Lean_Meta_introSubstEq_spec__2_spec__2_spec__3_spec__4(lean_object* v_00_u03b2_2619_, lean_object* v_keys_2620_, lean_object* v_vals_2621_, lean_object* v_heq_2622_, lean_object* v_k_2623_, uint8_t v_miss_2624_, size_t v_i_2625_){
_start:
{
uint8_t v___x_2626_; 
v___x_2626_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00Lean_Meta_introSubstEq_spec__2_spec__2_spec__3_spec__4___redArg(v_keys_2620_, v_k_2623_, v_miss_2624_, v_i_2625_);
return v___x_2626_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00Lean_Meta_introSubstEq_spec__2_spec__2_spec__3_spec__4___boxed(lean_object* v_00_u03b2_2627_, lean_object* v_keys_2628_, lean_object* v_vals_2629_, lean_object* v_heq_2630_, lean_object* v_k_2631_, lean_object* v_miss_2632_, lean_object* v_i_2633_){
_start:
{
uint8_t v_miss_boxed_2634_; size_t v_i_boxed_2635_; uint8_t v_res_2636_; lean_object* v_r_2637_; 
v_miss_boxed_2634_ = lean_unbox(v_miss_2632_);
v_i_boxed_2635_ = lean_unbox_usize(v_i_2633_);
lean_dec(v_i_2633_);
v_res_2636_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00Lean_Meta_introSubstEq_spec__2_spec__2_spec__3_spec__4(v_00_u03b2_2627_, v_keys_2628_, v_vals_2629_, v_heq_2630_, v_k_2631_, v_miss_boxed_2634_, v_i_boxed_2635_);
lean_dec(v_k_2631_);
lean_dec_ref(v_vals_2629_);
lean_dec_ref(v_keys_2628_);
v_r_2637_ = lean_box(v_res_2636_);
return v_r_2637_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_observing_x3f___at___00Lean_Meta_substVar_x3f_spec__0___redArg(lean_object* v_x_2638_, lean_object* v___y_2639_, lean_object* v___y_2640_, lean_object* v___y_2641_, lean_object* v___y_2642_){
_start:
{
lean_object* v___y_2644_; uint8_t v___y_2645_; 
{
struct lean_results_1 _res = l_Lean_Meta_saveState___redArg(v___y_2640_, v___y_2642_);
v___y_2644_ = _res.v0;
v___y_2645_ = _res.v1;
}
if (v___y_2645_ == 0)
{
lean_object* v___x_2646_; 
lean_inc(v___y_2642_);
lean_inc_ref(v___y_2641_);
lean_inc(v___y_2640_);
lean_inc_ref(v___y_2639_);
v___x_2646_ = lean_apply_5(v_x_2638_, v___y_2639_, v___y_2640_, v___y_2641_, v___y_2642_, lean_box(0));
if (lean_ptr_tag(v___x_2646_) == 0)
{
lean_object* v_a_2647_; lean_object* v___x_2649_; uint8_t v_isShared_2650_; uint8_t v_isSharedCheck_2655_; 
lean_dec(v___y_2644_);
v_a_2647_ = lean_ctor_get(v___x_2646_, 0);
v_isSharedCheck_2655_ = !lean_is_exclusive(v___x_2646_);
if (v_isSharedCheck_2655_ == 0)
{
v___x_2649_ = v___x_2646_;
v_isShared_2650_ = v_isSharedCheck_2655_;
goto v_resetjp_2648_;
}
else
{
lean_inc(v_a_2647_);
lean_dec(v___x_2646_);
v___x_2649_ = lean_box(0);
v_isShared_2650_ = v_isSharedCheck_2655_;
goto v_resetjp_2648_;
}
v_resetjp_2648_:
{
lean_object* v___x_2652_; 
if (v_isShared_2650_ == 0)
{
lean_ctor_set_tag(v___x_2649_, 1);
v___x_2652_ = v___x_2649_;
goto v_reusejp_2651_;
}
else
{
lean_object* v_reuseFailAlloc_2654_; 
v_reuseFailAlloc_2654_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2654_, 0, v_a_2647_);
v___x_2652_ = v_reuseFailAlloc_2654_;
goto v_reusejp_2651_;
}
v_reusejp_2651_:
{
uint8_t v_tag_2653_; 
v_tag_2653_ = 0;
struct lean_results_1 _res = {v___x_2652_, v_tag_2653_};
return _res;
}
}
}
else
{
lean_object* v_a_2656_; uint8_t v___x_2657_; 
v_a_2656_ = lean_ctor_get(v___x_2646_, 0);
lean_inc(v_a_2656_);
lean_dec_ref_known(v___x_2646_, 1);
v___x_2657_ = l_Lean_Exception_isInterrupt(v_a_2656_);
if (v___x_2657_ == 0)
{
uint8_t v___x_2658_; 
lean_inc(v_a_2656_);
v___x_2658_ = l_Lean_Exception_isRuntime(v_a_2656_);
if (v___x_2658_ == 0)
{
lean_object* v___y_2659_; uint8_t v___y_2660_; 
lean_dec(v_a_2656_);
{
struct lean_results_1 _res = l_Lean_Meta_SavedState_restore___redArg(v___y_2644_, v___y_2640_, v___y_2642_);
v___y_2659_ = _res.v0;
v___y_2660_ = _res.v1;
}
if (v___y_2660_ == 0)
{
lean_object* v___x_2661_; uint8_t v_tag_2662_; 
lean_dec(v___y_2659_);
v___x_2661_ = lean_box(0);
v_tag_2662_ = 0;
struct lean_results_1 _res = {v___x_2661_, v_tag_2662_};
return _res;
}
else
{
uint8_t v_tag_2663_; 
v_tag_2663_ = 1;
struct lean_results_1 _res = {v___y_2659_, v_tag_2663_};
return _res;
}
}
else
{
uint8_t v_tag_2664_; 
lean_dec(v___y_2644_);
v_tag_2664_ = 1;
struct lean_results_1 _res = {v_a_2656_, v_tag_2664_};
return _res;
}
}
else
{
uint8_t v_tag_2665_; 
lean_dec(v___y_2644_);
v_tag_2665_ = 1;
struct lean_results_1 _res = {v_a_2656_, v_tag_2665_};
return _res;
}
}
}
else
{
uint8_t v_tag_2666_; 
lean_dec_ref(v_x_2638_);
v_tag_2666_ = 1;
struct lean_results_1 _res = {v___y_2644_, v_tag_2666_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_observing_x3f___at___00Lean_Meta_substVar_x3f_spec__0___redArg___boxed(lean_object* v_x_2667_, lean_object* v___y_2668_, lean_object* v___y_2669_, lean_object* v___y_2670_, lean_object* v___y_2671_, lean_object* v___y_2672_){
_start:
{
lean_object* v_res_2673_; 
{
struct lean_results_1 _res = l_Lean_observing_x3f___at___00Lean_Meta_substVar_x3f_spec__0___redArg(v_x_2667_, v___y_2668_, v___y_2669_, v___y_2670_, v___y_2671_);
v_res_2673_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2673_, 0, _res.v0);
}
lean_dec(v___y_2671_);
lean_dec_ref(v___y_2670_);
lean_dec(v___y_2669_);
lean_dec_ref(v___y_2668_);
return v_res_2673_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_observing_x3f___at___00Lean_Meta_substVar_x3f_spec__0(lean_object* v_00_u03b1_2674_, lean_object* v_x_2675_, lean_object* v___y_2676_, lean_object* v___y_2677_, lean_object* v___y_2678_, lean_object* v___y_2679_){
_start:
{
return l_Lean_observing_x3f___at___00Lean_Meta_substVar_x3f_spec__0___redArg(v_x_2675_, v___y_2676_, v___y_2677_, v___y_2678_, v___y_2679_);
}
}
LEAN_EXPORT lean_object* l_Lean_observing_x3f___at___00Lean_Meta_substVar_x3f_spec__0___boxed(lean_object* v_00_u03b1_2683_, lean_object* v_x_2684_, lean_object* v___y_2685_, lean_object* v___y_2686_, lean_object* v___y_2687_, lean_object* v___y_2688_, lean_object* v___y_2689_){
_start:
{
lean_object* v_res_2690_; 
{
struct lean_results_1 _res = l_Lean_observing_x3f___at___00Lean_Meta_substVar_x3f_spec__0(v_00_u03b1_2683_, v_x_2684_, v___y_2685_, v___y_2686_, v___y_2687_, v___y_2688_);
v_res_2690_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2690_, 0, _res.v0);
}
lean_dec(v___y_2688_);
lean_dec_ref(v___y_2687_);
lean_dec(v___y_2686_);
lean_dec_ref(v___y_2685_);
return v_res_2690_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_substVar_x3f(lean_object* v_mvarId_2691_, lean_object* v_hFVarId_2692_, lean_object* v_a_2693_, lean_object* v_a_2694_, lean_object* v_a_2695_, lean_object* v_a_2696_){
_start:
{
lean_object* v___x_2698_; 
v___x_2698_ = lean_alloc_closure((void*)(l_Lean_Meta_substVar___boxed), 7, 2);
lean_closure_set(v___x_2698_, 0, v_mvarId_2691_);
lean_closure_set(v___x_2698_, 1, v_hFVarId_2692_);
return l_Lean_observing_x3f___at___00Lean_Meta_substVar_x3f_spec__0___redArg(v___x_2698_, v_a_2693_, v_a_2694_, v_a_2695_, v_a_2696_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_substVar_x3f___boxed(lean_object* v_mvarId_2701_, lean_object* v_hFVarId_2702_, lean_object* v_a_2703_, lean_object* v_a_2704_, lean_object* v_a_2705_, lean_object* v_a_2706_, lean_object* v_a_2707_){
_start:
{
lean_object* v_res_2708_; 
{
struct lean_results_1 _res = l_Lean_Meta_substVar_x3f(v_mvarId_2701_, v_hFVarId_2702_, v_a_2703_, v_a_2704_, v_a_2705_, v_a_2706_);
v_res_2708_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2708_, 0, _res.v0);
}
lean_dec(v_a_2706_);
lean_dec_ref(v_a_2705_);
lean_dec(v_a_2704_);
lean_dec_ref(v_a_2703_);
return v_res_2708_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_subst_x3f(lean_object* v_mvarId_2709_, lean_object* v_hFVarId_2710_, lean_object* v_a_2711_, lean_object* v_a_2712_, lean_object* v_a_2713_, lean_object* v_a_2714_){
_start:
{
lean_object* v___x_2716_; 
v___x_2716_ = lean_alloc_closure((void*)(l_Lean_Meta_subst___boxed), 7, 2);
lean_closure_set(v___x_2716_, 0, v_mvarId_2709_);
lean_closure_set(v___x_2716_, 1, v_hFVarId_2710_);
return l_Lean_observing_x3f___at___00Lean_Meta_substVar_x3f_spec__0___redArg(v___x_2716_, v_a_2711_, v_a_2712_, v_a_2713_, v_a_2714_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_subst_x3f___boxed(lean_object* v_mvarId_2719_, lean_object* v_hFVarId_2720_, lean_object* v_a_2721_, lean_object* v_a_2722_, lean_object* v_a_2723_, lean_object* v_a_2724_, lean_object* v_a_2725_){
_start:
{
lean_object* v_res_2726_; 
{
struct lean_results_1 _res = l_Lean_Meta_subst_x3f(v_mvarId_2719_, v_hFVarId_2720_, v_a_2721_, v_a_2722_, v_a_2723_, v_a_2724_);
v_res_2726_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2726_, 0, _res.v0);
}
lean_dec(v_a_2724_);
lean_dec_ref(v_a_2723_);
lean_dec(v_a_2722_);
lean_dec_ref(v_a_2721_);
return v_res_2726_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_substCore_x3f(lean_object* v_mvarId_2727_, lean_object* v_hFVarId_2728_, uint8_t v_symm_2729_, lean_object* v_fvarSubst_2730_, uint8_t v_clearH_2731_, uint8_t v_tryToSkip_2732_, lean_object* v_a_2733_, lean_object* v_a_2734_, lean_object* v_a_2735_, lean_object* v_a_2736_){
_start:
{
lean_object* v___x_2738_; lean_object* v___x_2739_; lean_object* v___x_2740_; lean_object* v___x_2741_; 
v___x_2738_ = lean_box(v_symm_2729_);
v___x_2739_ = lean_box(v_clearH_2731_);
v___x_2740_ = lean_box(v_tryToSkip_2732_);
v___x_2741_ = lean_alloc_closure((void*)(l_Lean_Meta_substCore___boxed), 11, 6);
lean_closure_set(v___x_2741_, 0, v_mvarId_2727_);
lean_closure_set(v___x_2741_, 1, v_hFVarId_2728_);
lean_closure_set(v___x_2741_, 2, v___x_2738_);
lean_closure_set(v___x_2741_, 3, v_fvarSubst_2730_);
lean_closure_set(v___x_2741_, 4, v___x_2739_);
lean_closure_set(v___x_2741_, 5, v___x_2740_);
return l_Lean_observing_x3f___at___00Lean_Meta_substVar_x3f_spec__0___redArg(v___x_2741_, v_a_2733_, v_a_2734_, v_a_2735_, v_a_2736_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_substCore_x3f___boxed(lean_object* v_mvarId_2744_, lean_object* v_hFVarId_2745_, lean_object* v_symm_2746_, lean_object* v_fvarSubst_2747_, lean_object* v_clearH_2748_, lean_object* v_tryToSkip_2749_, lean_object* v_a_2750_, lean_object* v_a_2751_, lean_object* v_a_2752_, lean_object* v_a_2753_, lean_object* v_a_2754_){
_start:
{
uint8_t v_symm_boxed_2755_; uint8_t v_clearH_boxed_2756_; uint8_t v_tryToSkip_boxed_2757_; lean_object* v_res_2758_; 
v_symm_boxed_2755_ = lean_unbox(v_symm_2746_);
v_clearH_boxed_2756_ = lean_unbox(v_clearH_2748_);
v_tryToSkip_boxed_2757_ = lean_unbox(v_tryToSkip_2749_);
{
struct lean_results_1 _res = l_Lean_Meta_substCore_x3f(v_mvarId_2744_, v_hFVarId_2745_, v_symm_boxed_2755_, v_fvarSubst_2747_, v_clearH_boxed_2756_, v_tryToSkip_boxed_2757_, v_a_2750_, v_a_2751_, v_a_2752_, v_a_2753_);
v_res_2758_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2758_, 0, _res.v0);
}
lean_dec(v_a_2753_);
lean_dec_ref(v_a_2752_);
lean_dec(v_a_2751_);
lean_dec_ref(v_a_2750_);
return v_res_2758_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_trySubstVar(lean_object* v_mvarId_2759_, lean_object* v_hFVarId_2760_, lean_object* v_a_2761_, lean_object* v_a_2762_, lean_object* v_a_2763_, lean_object* v_a_2764_){
_start:
{
lean_object* v___y_2766_; uint8_t v___y_2767_; 
lean_inc(v_mvarId_2759_);
{
struct lean_results_1 _res = l_Lean_Meta_substVar_x3f(v_mvarId_2759_, v_hFVarId_2760_, v_a_2761_, v_a_2762_, v_a_2763_, v_a_2764_);
v___y_2766_ = _res.v0;
v___y_2767_ = _res.v1;
}
if (v___y_2767_ == 0)
{
if (!lean_is_scalar(v___y_2766_))
{
lean_object* v_val_2769_; uint8_t v_tag_2770_; 
lean_dec(v_mvarId_2759_);
v_val_2769_ = lean_ctor_get(v___y_2766_, 0);
lean_inc(v_val_2769_);
lean_dec_ref_known(v___y_2766_, 1);
v_tag_2770_ = 0;
struct lean_results_1 _res = {v_val_2769_, v_tag_2770_};
return _res;
}
else
{
uint8_t v_tag_2768_; 
v_tag_2768_ = 0;
struct lean_results_1 _res = {v_mvarId_2759_, v_tag_2768_};
return _res;
}
}
else
{
uint8_t v_tag_2771_; 
lean_dec(v_mvarId_2759_);
v_tag_2771_ = 1;
struct lean_results_1 _res = {v___y_2766_, v_tag_2771_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_trySubstVar___boxed(lean_object* v_mvarId_2772_, lean_object* v_hFVarId_2773_, lean_object* v_a_2774_, lean_object* v_a_2775_, lean_object* v_a_2776_, lean_object* v_a_2777_, lean_object* v_a_2778_){
_start:
{
lean_object* v_res_2779_; 
{
struct lean_results_1 _res = l_Lean_Meta_trySubstVar(v_mvarId_2772_, v_hFVarId_2773_, v_a_2774_, v_a_2775_, v_a_2776_, v_a_2777_);
v_res_2779_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2779_, 0, _res.v0);
}
lean_dec(v_a_2777_);
lean_dec_ref(v_a_2776_);
lean_dec(v_a_2775_);
lean_dec_ref(v_a_2774_);
return v_res_2779_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_trySubst(lean_object* v_mvarId_2780_, lean_object* v_hFVarId_2781_, lean_object* v_a_2782_, lean_object* v_a_2783_, lean_object* v_a_2784_, lean_object* v_a_2785_){
_start:
{
lean_object* v___y_2787_; uint8_t v___y_2788_; 
lean_inc(v_mvarId_2780_);
{
struct lean_results_1 _res = l_Lean_Meta_subst_x3f(v_mvarId_2780_, v_hFVarId_2781_, v_a_2782_, v_a_2783_, v_a_2784_, v_a_2785_);
v___y_2787_ = _res.v0;
v___y_2788_ = _res.v1;
}
if (v___y_2788_ == 0)
{
if (!lean_is_scalar(v___y_2787_))
{
lean_object* v_val_2790_; uint8_t v_tag_2791_; 
lean_dec(v_mvarId_2780_);
v_val_2790_ = lean_ctor_get(v___y_2787_, 0);
lean_inc(v_val_2790_);
lean_dec_ref_known(v___y_2787_, 1);
v_tag_2791_ = 0;
struct lean_results_1 _res = {v_val_2790_, v_tag_2791_};
return _res;
}
else
{
uint8_t v_tag_2789_; 
v_tag_2789_ = 0;
struct lean_results_1 _res = {v_mvarId_2780_, v_tag_2789_};
return _res;
}
}
else
{
uint8_t v_tag_2792_; 
lean_dec(v_mvarId_2780_);
v_tag_2792_ = 1;
struct lean_results_1 _res = {v___y_2787_, v_tag_2792_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_trySubst___boxed(lean_object* v_mvarId_2793_, lean_object* v_hFVarId_2794_, lean_object* v_a_2795_, lean_object* v_a_2796_, lean_object* v_a_2797_, lean_object* v_a_2798_, lean_object* v_a_2799_){
_start:
{
lean_object* v_res_2800_; 
{
struct lean_results_1 _res = l_Lean_Meta_trySubst(v_mvarId_2793_, v_hFVarId_2794_, v_a_2795_, v_a_2796_, v_a_2797_, v_a_2798_);
v_res_2800_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2800_, 0, _res.v0);
}
lean_dec(v_a_2798_);
lean_dec_ref(v_a_2797_);
lean_dec(v_a_2796_);
lean_dec_ref(v_a_2795_);
return v_res_2800_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_substSomeVar_x3f_spec__0_spec__0_spec__2_spec__3(lean_object* v_mvarId_2804_, lean_object* v_as_2805_, size_t v_sz_2806_, size_t v_i_2807_, lean_object* v_b_2808_, lean_object* v___y_2809_, lean_object* v___y_2810_, lean_object* v___y_2811_, lean_object* v___y_2812_){
_start:
{
uint8_t v___x_2814_; 
v___x_2814_ = lean_usize_dec_lt(v_i_2807_, v_sz_2806_);
if (v___x_2814_ == 0)
{
uint8_t v_tag_2815_; 
lean_dec(v_mvarId_2804_);
v_tag_2815_ = 0;
struct lean_results_1 _res = {v_b_2808_, v_tag_2815_};
return _res;
}
else
{
lean_object* v_snd_2816_; lean_object* v___x_2818_; uint8_t v_isShared_2819_; uint8_t v_isSharedCheck_2850_; 
v_snd_2816_ = lean_ctor_get(v_b_2808_, 1);
v_isSharedCheck_2850_ = !lean_is_exclusive(v_b_2808_);
if (v_isSharedCheck_2850_ == 0)
{
lean_object* v_unused_2851_; 
v_unused_2851_ = lean_ctor_get(v_b_2808_, 0);
lean_dec(v_unused_2851_);
v___x_2818_ = v_b_2808_;
v_isShared_2819_ = v_isSharedCheck_2850_;
goto v_resetjp_2817_;
}
else
{
lean_inc(v_snd_2816_);
lean_dec(v_b_2808_);
v___x_2818_ = lean_box(0);
v_isShared_2819_ = v_isSharedCheck_2850_;
goto v_resetjp_2817_;
}
v_resetjp_2817_:
{
lean_object* v___x_2820_; lean_object* v_a_2822_; lean_object* v_a_2830_; 
v___x_2820_ = lean_box(0);
v_a_2830_ = lean_array_uget(v_as_2805_, v_i_2807_);
if (!lean_is_scalar(v_a_2830_))
{
lean_object* v_val_2831_; lean_object* v___x_2833_; uint8_t v_isShared_2834_; uint8_t v_isSharedCheck_2849_; 
v_val_2831_ = lean_ctor_get(v_a_2830_, 0);
v_isSharedCheck_2849_ = !lean_is_exclusive(v_a_2830_);
if (v_isSharedCheck_2849_ == 0)
{
v___x_2833_ = v_a_2830_;
v_isShared_2834_ = v_isSharedCheck_2849_;
goto v_resetjp_2832_;
}
else
{
lean_inc(v_val_2831_);
lean_dec(v_a_2830_);
v___x_2833_ = lean_box(0);
v_isShared_2834_ = v_isSharedCheck_2849_;
goto v_resetjp_2832_;
}
v_resetjp_2832_:
{
lean_object* v___x_2835_; lean_object* v___x_2836_; lean_object* v___x_2837_; lean_object* v___y_2838_; uint8_t v___y_2839_; 
v___x_2835_ = lean_box(0);
v___x_2836_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_substSomeVar_x3f_spec__0_spec__0_spec__2_spec__3___closed__0));
v___x_2837_ = l_Lean_LocalDecl_fvarId(v_val_2831_);
lean_dec(v_val_2831_);
lean_inc(v_mvarId_2804_);
{
struct lean_results_1 _res = l_Lean_Meta_subst_x3f(v_mvarId_2804_, v___x_2837_, v___y_2809_, v___y_2810_, v___y_2811_, v___y_2812_);
v___y_2838_ = _res.v0;
v___y_2839_ = _res.v1;
}
if (v___y_2839_ == 0)
{
if (lean_obj_tag(v___y_2838_) == 1)
{
lean_object* v___x_2841_; 
lean_del_object(v___x_2818_);
lean_dec(v_mvarId_2804_);
if (v_isShared_2834_ == 0)
{
lean_ctor_set(v___x_2833_, 0, v___y_2838_);
v___x_2841_ = v___x_2833_;
goto v_reusejp_2840_;
}
else
{
lean_object* v_reuseFailAlloc_2847_; 
v_reuseFailAlloc_2847_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2847_, 0, v___y_2838_);
v___x_2841_ = v_reuseFailAlloc_2847_;
goto v_reusejp_2840_;
}
v_reusejp_2840_:
{
lean_object* v___x_2842_; lean_object* v___x_2843_; lean_object* v___x_2844_; lean_object* v___x_2845_; uint8_t v_tag_2846_; 
v___x_2842_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2842_, 0, v___x_2841_);
lean_ctor_set(v___x_2842_, 1, v___x_2835_);
v___x_2843_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2843_, 0, v___x_2842_);
v___x_2844_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2844_, 0, v___x_2843_);
v___x_2845_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2845_, 0, v___x_2844_);
lean_ctor_set(v___x_2845_, 1, v_snd_2816_);
v_tag_2846_ = 0;
struct lean_results_1 _res = {v___x_2845_, v_tag_2846_};
return _res;
}
}
else
{
lean_dec(v___y_2838_);
lean_del_object(v___x_2833_);
lean_dec(v_snd_2816_);
v_a_2822_ = v___x_2836_;
goto v___jp_2821_;
}
}
else
{
uint8_t v_tag_2848_; 
lean_del_object(v___x_2833_);
lean_del_object(v___x_2818_);
lean_dec(v_snd_2816_);
lean_dec(v_mvarId_2804_);
v_tag_2848_ = 1;
struct lean_results_1 _res = {v___y_2838_, v_tag_2848_};
return _res;
}
}
}
else
{
v_a_2822_ = v_snd_2816_;
goto v___jp_2821_;
}
v___jp_2821_:
{
lean_object* v___x_2824_; 
if (v_isShared_2819_ == 0)
{
lean_ctor_set(v___x_2818_, 1, v_a_2822_);
lean_ctor_set(v___x_2818_, 0, v___x_2820_);
v___x_2824_ = v___x_2818_;
goto v_reusejp_2823_;
}
else
{
lean_object* v_reuseFailAlloc_2829_; 
v_reuseFailAlloc_2829_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2829_, 0, v___x_2820_);
lean_ctor_set(v_reuseFailAlloc_2829_, 1, v_a_2822_);
v___x_2824_ = v_reuseFailAlloc_2829_;
goto v_reusejp_2823_;
}
v_reusejp_2823_:
{
size_t v___x_2825_; size_t v___x_2826_; 
v___x_2825_ = ((size_t)1ULL);
v___x_2826_ = lean_usize_add(v_i_2807_, v___x_2825_);
v_i_2807_ = v___x_2826_;
v_b_2808_ = v___x_2824_;
goto _start;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_substSomeVar_x3f_spec__0_spec__0_spec__2_spec__3___boxed(lean_object* v_mvarId_2852_, lean_object* v_as_2853_, lean_object* v_sz_2854_, lean_object* v_i_2855_, lean_object* v_b_2856_, lean_object* v___y_2857_, lean_object* v___y_2858_, lean_object* v___y_2859_, lean_object* v___y_2860_, lean_object* v___y_2861_){
_start:
{
size_t v_sz_boxed_2862_; size_t v_i_boxed_2863_; lean_object* v_res_2864_; 
v_sz_boxed_2862_ = lean_unbox_usize(v_sz_2854_);
lean_dec(v_sz_2854_);
v_i_boxed_2863_ = lean_unbox_usize(v_i_2855_);
lean_dec(v_i_2855_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_substSomeVar_x3f_spec__0_spec__0_spec__2_spec__3(v_mvarId_2852_, v_as_2853_, v_sz_boxed_2862_, v_i_boxed_2863_, v_b_2856_, v___y_2857_, v___y_2858_, v___y_2859_, v___y_2860_);
v_res_2864_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2864_, 0, _res.v0);
}
lean_dec(v___y_2860_);
lean_dec_ref(v___y_2859_);
lean_dec(v___y_2858_);
lean_dec_ref(v___y_2857_);
lean_dec_ref(v_as_2853_);
return v_res_2864_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_substSomeVar_x3f_spec__0_spec__0_spec__2(lean_object* v_mvarId_2865_, lean_object* v_as_2866_, size_t v_sz_2867_, size_t v_i_2868_, lean_object* v_b_2869_, lean_object* v___y_2870_, lean_object* v___y_2871_, lean_object* v___y_2872_, lean_object* v___y_2873_){
_start:
{
uint8_t v___x_2875_; 
v___x_2875_ = lean_usize_dec_lt(v_i_2868_, v_sz_2867_);
if (v___x_2875_ == 0)
{
uint8_t v_tag_2876_; 
lean_dec(v_mvarId_2865_);
v_tag_2876_ = 0;
struct lean_results_1 _res = {v_b_2869_, v_tag_2876_};
return _res;
}
else
{
lean_object* v_snd_2877_; lean_object* v___x_2879_; uint8_t v_isShared_2880_; uint8_t v_isSharedCheck_2911_; 
v_snd_2877_ = lean_ctor_get(v_b_2869_, 1);
v_isSharedCheck_2911_ = !lean_is_exclusive(v_b_2869_);
if (v_isSharedCheck_2911_ == 0)
{
lean_object* v_unused_2912_; 
v_unused_2912_ = lean_ctor_get(v_b_2869_, 0);
lean_dec(v_unused_2912_);
v___x_2879_ = v_b_2869_;
v_isShared_2880_ = v_isSharedCheck_2911_;
goto v_resetjp_2878_;
}
else
{
lean_inc(v_snd_2877_);
lean_dec(v_b_2869_);
v___x_2879_ = lean_box(0);
v_isShared_2880_ = v_isSharedCheck_2911_;
goto v_resetjp_2878_;
}
v_resetjp_2878_:
{
lean_object* v___x_2881_; lean_object* v_a_2883_; lean_object* v_a_2891_; 
v___x_2881_ = lean_box(0);
v_a_2891_ = lean_array_uget(v_as_2866_, v_i_2868_);
if (!lean_is_scalar(v_a_2891_))
{
lean_object* v_val_2892_; lean_object* v___x_2894_; uint8_t v_isShared_2895_; uint8_t v_isSharedCheck_2910_; 
v_val_2892_ = lean_ctor_get(v_a_2891_, 0);
v_isSharedCheck_2910_ = !lean_is_exclusive(v_a_2891_);
if (v_isSharedCheck_2910_ == 0)
{
v___x_2894_ = v_a_2891_;
v_isShared_2895_ = v_isSharedCheck_2910_;
goto v_resetjp_2893_;
}
else
{
lean_inc(v_val_2892_);
lean_dec(v_a_2891_);
v___x_2894_ = lean_box(0);
v_isShared_2895_ = v_isSharedCheck_2910_;
goto v_resetjp_2893_;
}
v_resetjp_2893_:
{
lean_object* v___x_2896_; lean_object* v___x_2897_; lean_object* v___x_2898_; lean_object* v___y_2899_; uint8_t v___y_2900_; 
v___x_2896_ = lean_box(0);
v___x_2897_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_substSomeVar_x3f_spec__0_spec__0_spec__2_spec__3___closed__0));
v___x_2898_ = l_Lean_LocalDecl_fvarId(v_val_2892_);
lean_dec(v_val_2892_);
lean_inc(v_mvarId_2865_);
{
struct lean_results_1 _res = l_Lean_Meta_subst_x3f(v_mvarId_2865_, v___x_2898_, v___y_2870_, v___y_2871_, v___y_2872_, v___y_2873_);
v___y_2899_ = _res.v0;
v___y_2900_ = _res.v1;
}
if (v___y_2900_ == 0)
{
if (lean_obj_tag(v___y_2899_) == 1)
{
lean_object* v___x_2902_; 
lean_del_object(v___x_2879_);
lean_dec(v_mvarId_2865_);
if (v_isShared_2895_ == 0)
{
lean_ctor_set(v___x_2894_, 0, v___y_2899_);
v___x_2902_ = v___x_2894_;
goto v_reusejp_2901_;
}
else
{
lean_object* v_reuseFailAlloc_2908_; 
v_reuseFailAlloc_2908_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2908_, 0, v___y_2899_);
v___x_2902_ = v_reuseFailAlloc_2908_;
goto v_reusejp_2901_;
}
v_reusejp_2901_:
{
lean_object* v___x_2903_; lean_object* v___x_2904_; lean_object* v___x_2905_; lean_object* v___x_2906_; uint8_t v_tag_2907_; 
v___x_2903_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2903_, 0, v___x_2902_);
lean_ctor_set(v___x_2903_, 1, v___x_2896_);
v___x_2904_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2904_, 0, v___x_2903_);
v___x_2905_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2905_, 0, v___x_2904_);
v___x_2906_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2906_, 0, v___x_2905_);
lean_ctor_set(v___x_2906_, 1, v_snd_2877_);
v_tag_2907_ = 0;
struct lean_results_1 _res = {v___x_2906_, v_tag_2907_};
return _res;
}
}
else
{
lean_dec(v___y_2899_);
lean_del_object(v___x_2894_);
lean_dec(v_snd_2877_);
v_a_2883_ = v___x_2897_;
goto v___jp_2882_;
}
}
else
{
uint8_t v_tag_2909_; 
lean_del_object(v___x_2894_);
lean_del_object(v___x_2879_);
lean_dec(v_snd_2877_);
lean_dec(v_mvarId_2865_);
v_tag_2909_ = 1;
struct lean_results_1 _res = {v___y_2899_, v_tag_2909_};
return _res;
}
}
}
else
{
v_a_2883_ = v_snd_2877_;
goto v___jp_2882_;
}
v___jp_2882_:
{
lean_object* v___x_2885_; 
if (v_isShared_2880_ == 0)
{
lean_ctor_set(v___x_2879_, 1, v_a_2883_);
lean_ctor_set(v___x_2879_, 0, v___x_2881_);
v___x_2885_ = v___x_2879_;
goto v_reusejp_2884_;
}
else
{
lean_object* v_reuseFailAlloc_2890_; 
v_reuseFailAlloc_2890_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2890_, 0, v___x_2881_);
lean_ctor_set(v_reuseFailAlloc_2890_, 1, v_a_2883_);
v___x_2885_ = v_reuseFailAlloc_2890_;
goto v_reusejp_2884_;
}
v_reusejp_2884_:
{
size_t v___x_2886_; size_t v___x_2887_; 
v___x_2886_ = ((size_t)1ULL);
v___x_2887_ = lean_usize_add(v_i_2868_, v___x_2886_);
return l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_substSomeVar_x3f_spec__0_spec__0_spec__2_spec__3(v_mvarId_2865_, v_as_2866_, v_sz_2867_, v___x_2887_, v___x_2885_, v___y_2870_, v___y_2871_, v___y_2872_, v___y_2873_);
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_substSomeVar_x3f_spec__0_spec__0_spec__2___boxed(lean_object* v_mvarId_2913_, lean_object* v_as_2914_, lean_object* v_sz_2915_, lean_object* v_i_2916_, lean_object* v_b_2917_, lean_object* v___y_2918_, lean_object* v___y_2919_, lean_object* v___y_2920_, lean_object* v___y_2921_, lean_object* v___y_2922_){
_start:
{
size_t v_sz_boxed_2923_; size_t v_i_boxed_2924_; lean_object* v_res_2925_; 
v_sz_boxed_2923_ = lean_unbox_usize(v_sz_2915_);
lean_dec(v_sz_2915_);
v_i_boxed_2924_ = lean_unbox_usize(v_i_2916_);
lean_dec(v_i_2916_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_substSomeVar_x3f_spec__0_spec__0_spec__2(v_mvarId_2913_, v_as_2914_, v_sz_boxed_2923_, v_i_boxed_2924_, v_b_2917_, v___y_2918_, v___y_2919_, v___y_2920_, v___y_2921_);
v_res_2925_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2925_, 0, _res.v0);
}
lean_dec(v___y_2921_);
lean_dec_ref(v___y_2920_);
lean_dec(v___y_2919_);
lean_dec_ref(v___y_2918_);
lean_dec_ref(v_as_2914_);
return v_res_2925_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_substSomeVar_x3f_spec__0_spec__0(lean_object* v_init_2926_, lean_object* v_mvarId_2927_, lean_object* v_n_2928_, lean_object* v_b_2929_, lean_object* v___y_2930_, lean_object* v___y_2931_, lean_object* v___y_2932_, lean_object* v___y_2933_){
_start:
{
if (lean_ptr_tag(v_n_2928_) == 0)
{
lean_object* v_cs_2935_; lean_object* v___x_2936_; lean_object* v___x_2937_; size_t v_sz_2938_; size_t v___x_2939_; lean_object* v___y_2940_; uint8_t v___y_2941_; 
v_cs_2935_ = lean_ctor_get(v_n_2928_, 0);
v___x_2936_ = lean_box(0);
v___x_2937_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2937_, 0, v___x_2936_);
lean_ctor_set(v___x_2937_, 1, v_b_2929_);
v_sz_2938_ = lean_array_size(v_cs_2935_);
v___x_2939_ = ((size_t)0ULL);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_substSomeVar_x3f_spec__0_spec__0_spec__1(v_init_2926_, v_mvarId_2927_, v_cs_2935_, v_sz_2938_, v___x_2939_, v___x_2937_, v___y_2930_, v___y_2931_, v___y_2932_, v___y_2933_);
v___y_2940_ = _res.v0;
v___y_2941_ = _res.v1;
}
if (v___y_2941_ == 0)
{
lean_object* v_fst_2942_; 
v_fst_2942_ = lean_ctor_get(v___y_2940_, 0);
if (!lean_is_scalar(v_fst_2942_))
{
lean_object* v_val_2946_; uint8_t v_tag_2947_; 
lean_inc_ref(v_fst_2942_);
lean_dec(v___y_2940_);
v_val_2946_ = lean_ctor_get(v_fst_2942_, 0);
lean_inc(v_val_2946_);
lean_dec_ref_known(v_fst_2942_, 1);
v_tag_2947_ = 0;
struct lean_results_1 _res = {v_val_2946_, v_tag_2947_};
return _res;
}
else
{
lean_object* v_snd_2943_; lean_object* v___x_2944_; uint8_t v_tag_2945_; 
v_snd_2943_ = lean_ctor_get(v___y_2940_, 1);
lean_inc(v_snd_2943_);
lean_dec(v___y_2940_);
v___x_2944_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2944_, 0, v_snd_2943_);
v_tag_2945_ = 0;
struct lean_results_1 _res = {v___x_2944_, v_tag_2945_};
return _res;
}
}
else
{
uint8_t v_tag_2948_; 
v_tag_2948_ = 1;
struct lean_results_1 _res = {v___y_2940_, v_tag_2948_};
return _res;
}
}
else
{
lean_object* v_vs_2949_; lean_object* v___x_2950_; lean_object* v___x_2951_; size_t v_sz_2952_; size_t v___x_2953_; lean_object* v___y_2954_; uint8_t v___y_2955_; 
v_vs_2949_ = lean_ctor_get(v_n_2928_, 0);
v___x_2950_ = lean_box(0);
v___x_2951_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2951_, 0, v___x_2950_);
lean_ctor_set(v___x_2951_, 1, v_b_2929_);
v_sz_2952_ = lean_array_size(v_vs_2949_);
v___x_2953_ = ((size_t)0ULL);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_substSomeVar_x3f_spec__0_spec__0_spec__2(v_mvarId_2927_, v_vs_2949_, v_sz_2952_, v___x_2953_, v___x_2951_, v___y_2930_, v___y_2931_, v___y_2932_, v___y_2933_);
v___y_2954_ = _res.v0;
v___y_2955_ = _res.v1;
}
if (v___y_2955_ == 0)
{
lean_object* v_fst_2956_; 
v_fst_2956_ = lean_ctor_get(v___y_2954_, 0);
if (!lean_is_scalar(v_fst_2956_))
{
lean_object* v_val_2960_; uint8_t v_tag_2961_; 
lean_inc_ref(v_fst_2956_);
lean_dec(v___y_2954_);
v_val_2960_ = lean_ctor_get(v_fst_2956_, 0);
lean_inc(v_val_2960_);
lean_dec_ref_known(v_fst_2956_, 1);
v_tag_2961_ = 0;
struct lean_results_1 _res = {v_val_2960_, v_tag_2961_};
return _res;
}
else
{
lean_object* v_snd_2957_; lean_object* v___x_2958_; uint8_t v_tag_2959_; 
v_snd_2957_ = lean_ctor_get(v___y_2954_, 1);
lean_inc(v_snd_2957_);
lean_dec(v___y_2954_);
v___x_2958_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2958_, 0, v_snd_2957_);
v_tag_2959_ = 0;
struct lean_results_1 _res = {v___x_2958_, v_tag_2959_};
return _res;
}
}
else
{
uint8_t v_tag_2962_; 
v_tag_2962_ = 1;
struct lean_results_1 _res = {v___y_2954_, v_tag_2962_};
return _res;
}
}
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_substSomeVar_x3f_spec__0_spec__0_spec__1(lean_object* v_init_2963_, lean_object* v_mvarId_2964_, lean_object* v_as_2965_, size_t v_sz_2966_, size_t v_i_2967_, lean_object* v_b_2968_, lean_object* v___y_2969_, lean_object* v___y_2970_, lean_object* v___y_2971_, lean_object* v___y_2972_){
_start:
{
uint8_t v___x_2974_; 
v___x_2974_ = lean_usize_dec_lt(v_i_2967_, v_sz_2966_);
if (v___x_2974_ == 0)
{
uint8_t v_tag_2975_; 
lean_dec(v_mvarId_2964_);
v_tag_2975_ = 0;
struct lean_results_1 _res = {v_b_2968_, v_tag_2975_};
return _res;
}
else
{
lean_object* v_snd_2976_; lean_object* v___x_2978_; uint8_t v_isShared_2979_; uint8_t v_isSharedCheck_2998_; 
v_snd_2976_ = lean_ctor_get(v_b_2968_, 1);
v_isSharedCheck_2998_ = !lean_is_exclusive(v_b_2968_);
if (v_isSharedCheck_2998_ == 0)
{
lean_object* v_unused_2999_; 
v_unused_2999_ = lean_ctor_get(v_b_2968_, 0);
lean_dec(v_unused_2999_);
v___x_2978_ = v_b_2968_;
v_isShared_2979_ = v_isSharedCheck_2998_;
goto v_resetjp_2977_;
}
else
{
lean_inc(v_snd_2976_);
lean_dec(v_b_2968_);
v___x_2978_ = lean_box(0);
v_isShared_2979_ = v_isSharedCheck_2998_;
goto v_resetjp_2977_;
}
v_resetjp_2977_:
{
lean_object* v___x_2980_; lean_object* v_a_2981_; lean_object* v___y_2982_; uint8_t v___y_2983_; 
v___x_2980_ = lean_box(0);
v_a_2981_ = lean_array_uget_borrowed(v_as_2965_, v_i_2967_);
lean_inc(v_snd_2976_);
lean_inc(v_mvarId_2964_);
{
struct lean_results_1 _res = l_Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_substSomeVar_x3f_spec__0_spec__0(v_init_2963_, v_mvarId_2964_, v_a_2981_, v_snd_2976_, v___y_2969_, v___y_2970_, v___y_2971_, v___y_2972_);
v___y_2982_ = _res.v0;
v___y_2983_ = _res.v1;
}
if (v___y_2983_ == 0)
{
if (lean_obj_tag(v___y_2982_) == 0)
{
lean_object* v___x_2984_; lean_object* v___x_2986_; 
lean_dec(v_mvarId_2964_);
v___x_2984_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2984_, 0, v___y_2982_);
if (v_isShared_2979_ == 0)
{
lean_ctor_set(v___x_2978_, 0, v___x_2984_);
v___x_2986_ = v___x_2978_;
goto v_reusejp_2985_;
}
else
{
lean_object* v_reuseFailAlloc_2988_; 
v_reuseFailAlloc_2988_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2988_, 0, v___x_2984_);
lean_ctor_set(v_reuseFailAlloc_2988_, 1, v_snd_2976_);
v___x_2986_ = v_reuseFailAlloc_2988_;
goto v_reusejp_2985_;
}
v_reusejp_2985_:
{
uint8_t v_tag_2987_; 
v_tag_2987_ = 0;
struct lean_results_1 _res = {v___x_2986_, v_tag_2987_};
return _res;
}
}
else
{
lean_object* v_a_2989_; lean_object* v___x_2991_; 
lean_dec(v_snd_2976_);
v_a_2989_ = lean_ctor_get(v___y_2982_, 0);
lean_inc(v_a_2989_);
lean_dec_ref_known(v___y_2982_, 1);
if (v_isShared_2979_ == 0)
{
lean_ctor_set(v___x_2978_, 1, v_a_2989_);
lean_ctor_set(v___x_2978_, 0, v___x_2980_);
v___x_2991_ = v___x_2978_;
goto v_reusejp_2990_;
}
else
{
lean_object* v_reuseFailAlloc_2996_; 
v_reuseFailAlloc_2996_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2996_, 0, v___x_2980_);
lean_ctor_set(v_reuseFailAlloc_2996_, 1, v_a_2989_);
v___x_2991_ = v_reuseFailAlloc_2996_;
goto v_reusejp_2990_;
}
v_reusejp_2990_:
{
size_t v___x_2992_; size_t v___x_2993_; 
v___x_2992_ = ((size_t)1ULL);
v___x_2993_ = lean_usize_add(v_i_2967_, v___x_2992_);
v_i_2967_ = v___x_2993_;
v_b_2968_ = v___x_2991_;
goto _start;
}
}
}
else
{
uint8_t v_tag_2997_; 
lean_del_object(v___x_2978_);
lean_dec(v_snd_2976_);
lean_dec(v_mvarId_2964_);
v_tag_2997_ = 1;
struct lean_results_1 _res = {v___y_2982_, v_tag_2997_};
return _res;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_substSomeVar_x3f_spec__0_spec__0_spec__1___boxed(lean_object* v_init_3000_, lean_object* v_mvarId_3001_, lean_object* v_as_3002_, lean_object* v_sz_3003_, lean_object* v_i_3004_, lean_object* v_b_3005_, lean_object* v___y_3006_, lean_object* v___y_3007_, lean_object* v___y_3008_, lean_object* v___y_3009_, lean_object* v___y_3010_){
_start:
{
size_t v_sz_boxed_3011_; size_t v_i_boxed_3012_; lean_object* v_res_3013_; 
v_sz_boxed_3011_ = lean_unbox_usize(v_sz_3003_);
lean_dec(v_sz_3003_);
v_i_boxed_3012_ = lean_unbox_usize(v_i_3004_);
lean_dec(v_i_3004_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_substSomeVar_x3f_spec__0_spec__0_spec__1(v_init_3000_, v_mvarId_3001_, v_as_3002_, v_sz_boxed_3011_, v_i_boxed_3012_, v_b_3005_, v___y_3006_, v___y_3007_, v___y_3008_, v___y_3009_);
v_res_3013_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3013_, 0, _res.v0);
}
lean_dec(v___y_3009_);
lean_dec_ref(v___y_3008_);
lean_dec(v___y_3007_);
lean_dec_ref(v___y_3006_);
lean_dec_ref(v_as_3002_);
lean_dec_ref(v_init_3000_);
return v_res_3013_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_substSomeVar_x3f_spec__0_spec__0___boxed(lean_object* v_init_3014_, lean_object* v_mvarId_3015_, lean_object* v_n_3016_, lean_object* v_b_3017_, lean_object* v___y_3018_, lean_object* v___y_3019_, lean_object* v___y_3020_, lean_object* v___y_3021_, lean_object* v___y_3022_){
_start:
{
lean_object* v_res_3023_; 
{
struct lean_results_1 _res = l_Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_substSomeVar_x3f_spec__0_spec__0(v_init_3014_, v_mvarId_3015_, v_n_3016_, v_b_3017_, v___y_3018_, v___y_3019_, v___y_3020_, v___y_3021_);
v_res_3023_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3023_, 0, _res.v0);
}
lean_dec(v___y_3021_);
lean_dec_ref(v___y_3020_);
lean_dec(v___y_3019_);
lean_dec_ref(v___y_3018_);
lean_dec_ref(v_n_3016_);
lean_dec_ref(v_init_3014_);
return v_res_3023_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_substSomeVar_x3f_spec__0_spec__1_spec__4(lean_object* v_mvarId_3027_, lean_object* v_as_3028_, size_t v_sz_3029_, size_t v_i_3030_, lean_object* v_b_3031_, lean_object* v___y_3032_, lean_object* v___y_3033_, lean_object* v___y_3034_, lean_object* v___y_3035_){
_start:
{
uint8_t v___x_3037_; 
v___x_3037_ = lean_usize_dec_lt(v_i_3030_, v_sz_3029_);
if (v___x_3037_ == 0)
{
uint8_t v_tag_3038_; 
lean_dec(v_mvarId_3027_);
v_tag_3038_ = 0;
struct lean_results_1 _res = {v_b_3031_, v_tag_3038_};
return _res;
}
else
{
lean_object* v_snd_3039_; lean_object* v___x_3041_; uint8_t v_isShared_3042_; uint8_t v_isSharedCheck_3072_; 
v_snd_3039_ = lean_ctor_get(v_b_3031_, 1);
v_isSharedCheck_3072_ = !lean_is_exclusive(v_b_3031_);
if (v_isSharedCheck_3072_ == 0)
{
lean_object* v_unused_3073_; 
v_unused_3073_ = lean_ctor_get(v_b_3031_, 0);
lean_dec(v_unused_3073_);
v___x_3041_ = v_b_3031_;
v_isShared_3042_ = v_isSharedCheck_3072_;
goto v_resetjp_3040_;
}
else
{
lean_inc(v_snd_3039_);
lean_dec(v_b_3031_);
v___x_3041_ = lean_box(0);
v_isShared_3042_ = v_isSharedCheck_3072_;
goto v_resetjp_3040_;
}
v_resetjp_3040_:
{
lean_object* v___x_3043_; lean_object* v_a_3045_; lean_object* v_a_3053_; 
v___x_3043_ = lean_box(0);
v_a_3053_ = lean_array_uget(v_as_3028_, v_i_3030_);
if (!lean_is_scalar(v_a_3053_))
{
lean_object* v_val_3054_; lean_object* v___x_3056_; uint8_t v_isShared_3057_; uint8_t v_isSharedCheck_3071_; 
v_val_3054_ = lean_ctor_get(v_a_3053_, 0);
v_isSharedCheck_3071_ = !lean_is_exclusive(v_a_3053_);
if (v_isSharedCheck_3071_ == 0)
{
v___x_3056_ = v_a_3053_;
v_isShared_3057_ = v_isSharedCheck_3071_;
goto v_resetjp_3055_;
}
else
{
lean_inc(v_val_3054_);
lean_dec(v_a_3053_);
v___x_3056_ = lean_box(0);
v_isShared_3057_ = v_isSharedCheck_3071_;
goto v_resetjp_3055_;
}
v_resetjp_3055_:
{
lean_object* v___x_3058_; lean_object* v___x_3059_; lean_object* v___x_3060_; lean_object* v___y_3061_; uint8_t v___y_3062_; 
v___x_3058_ = lean_box(0);
v___x_3059_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_substSomeVar_x3f_spec__0_spec__1_spec__4___closed__0));
v___x_3060_ = l_Lean_LocalDecl_fvarId(v_val_3054_);
lean_dec(v_val_3054_);
lean_inc(v_mvarId_3027_);
{
struct lean_results_1 _res = l_Lean_Meta_subst_x3f(v_mvarId_3027_, v___x_3060_, v___y_3032_, v___y_3033_, v___y_3034_, v___y_3035_);
v___y_3061_ = _res.v0;
v___y_3062_ = _res.v1;
}
if (v___y_3062_ == 0)
{
if (lean_obj_tag(v___y_3061_) == 1)
{
lean_object* v___x_3064_; 
lean_del_object(v___x_3041_);
lean_dec(v_mvarId_3027_);
if (v_isShared_3057_ == 0)
{
lean_ctor_set(v___x_3056_, 0, v___y_3061_);
v___x_3064_ = v___x_3056_;
goto v_reusejp_3063_;
}
else
{
lean_object* v_reuseFailAlloc_3069_; 
v_reuseFailAlloc_3069_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3069_, 0, v___y_3061_);
v___x_3064_ = v_reuseFailAlloc_3069_;
goto v_reusejp_3063_;
}
v_reusejp_3063_:
{
lean_object* v___x_3065_; lean_object* v___x_3066_; lean_object* v___x_3067_; uint8_t v_tag_3068_; 
v___x_3065_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3065_, 0, v___x_3064_);
lean_ctor_set(v___x_3065_, 1, v___x_3058_);
v___x_3066_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3066_, 0, v___x_3065_);
v___x_3067_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3067_, 0, v___x_3066_);
lean_ctor_set(v___x_3067_, 1, v_snd_3039_);
v_tag_3068_ = 0;
struct lean_results_1 _res = {v___x_3067_, v_tag_3068_};
return _res;
}
}
else
{
lean_dec(v___y_3061_);
lean_del_object(v___x_3056_);
lean_dec(v_snd_3039_);
v_a_3045_ = v___x_3059_;
goto v___jp_3044_;
}
}
else
{
uint8_t v_tag_3070_; 
lean_del_object(v___x_3056_);
lean_del_object(v___x_3041_);
lean_dec(v_snd_3039_);
lean_dec(v_mvarId_3027_);
v_tag_3070_ = 1;
struct lean_results_1 _res = {v___y_3061_, v_tag_3070_};
return _res;
}
}
}
else
{
v_a_3045_ = v_snd_3039_;
goto v___jp_3044_;
}
v___jp_3044_:
{
lean_object* v___x_3047_; 
if (v_isShared_3042_ == 0)
{
lean_ctor_set(v___x_3041_, 1, v_a_3045_);
lean_ctor_set(v___x_3041_, 0, v___x_3043_);
v___x_3047_ = v___x_3041_;
goto v_reusejp_3046_;
}
else
{
lean_object* v_reuseFailAlloc_3052_; 
v_reuseFailAlloc_3052_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3052_, 0, v___x_3043_);
lean_ctor_set(v_reuseFailAlloc_3052_, 1, v_a_3045_);
v___x_3047_ = v_reuseFailAlloc_3052_;
goto v_reusejp_3046_;
}
v_reusejp_3046_:
{
size_t v___x_3048_; size_t v___x_3049_; 
v___x_3048_ = ((size_t)1ULL);
v___x_3049_ = lean_usize_add(v_i_3030_, v___x_3048_);
v_i_3030_ = v___x_3049_;
v_b_3031_ = v___x_3047_;
goto _start;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_substSomeVar_x3f_spec__0_spec__1_spec__4___boxed(lean_object* v_mvarId_3074_, lean_object* v_as_3075_, lean_object* v_sz_3076_, lean_object* v_i_3077_, lean_object* v_b_3078_, lean_object* v___y_3079_, lean_object* v___y_3080_, lean_object* v___y_3081_, lean_object* v___y_3082_, lean_object* v___y_3083_){
_start:
{
size_t v_sz_boxed_3084_; size_t v_i_boxed_3085_; lean_object* v_res_3086_; 
v_sz_boxed_3084_ = lean_unbox_usize(v_sz_3076_);
lean_dec(v_sz_3076_);
v_i_boxed_3085_ = lean_unbox_usize(v_i_3077_);
lean_dec(v_i_3077_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_substSomeVar_x3f_spec__0_spec__1_spec__4(v_mvarId_3074_, v_as_3075_, v_sz_boxed_3084_, v_i_boxed_3085_, v_b_3078_, v___y_3079_, v___y_3080_, v___y_3081_, v___y_3082_);
v_res_3086_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3086_, 0, _res.v0);
}
lean_dec(v___y_3082_);
lean_dec_ref(v___y_3081_);
lean_dec(v___y_3080_);
lean_dec_ref(v___y_3079_);
lean_dec_ref(v_as_3075_);
return v_res_3086_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_substSomeVar_x3f_spec__0_spec__1(lean_object* v_mvarId_3087_, lean_object* v_as_3088_, size_t v_sz_3089_, size_t v_i_3090_, lean_object* v_b_3091_, lean_object* v___y_3092_, lean_object* v___y_3093_, lean_object* v___y_3094_, lean_object* v___y_3095_){
_start:
{
uint8_t v___x_3097_; 
v___x_3097_ = lean_usize_dec_lt(v_i_3090_, v_sz_3089_);
if (v___x_3097_ == 0)
{
uint8_t v_tag_3098_; 
lean_dec(v_mvarId_3087_);
v_tag_3098_ = 0;
struct lean_results_1 _res = {v_b_3091_, v_tag_3098_};
return _res;
}
else
{
lean_object* v_snd_3099_; lean_object* v___x_3101_; uint8_t v_isShared_3102_; uint8_t v_isSharedCheck_3132_; 
v_snd_3099_ = lean_ctor_get(v_b_3091_, 1);
v_isSharedCheck_3132_ = !lean_is_exclusive(v_b_3091_);
if (v_isSharedCheck_3132_ == 0)
{
lean_object* v_unused_3133_; 
v_unused_3133_ = lean_ctor_get(v_b_3091_, 0);
lean_dec(v_unused_3133_);
v___x_3101_ = v_b_3091_;
v_isShared_3102_ = v_isSharedCheck_3132_;
goto v_resetjp_3100_;
}
else
{
lean_inc(v_snd_3099_);
lean_dec(v_b_3091_);
v___x_3101_ = lean_box(0);
v_isShared_3102_ = v_isSharedCheck_3132_;
goto v_resetjp_3100_;
}
v_resetjp_3100_:
{
lean_object* v___x_3103_; lean_object* v_a_3105_; lean_object* v_a_3113_; 
v___x_3103_ = lean_box(0);
v_a_3113_ = lean_array_uget(v_as_3088_, v_i_3090_);
if (!lean_is_scalar(v_a_3113_))
{
lean_object* v_val_3114_; lean_object* v___x_3116_; uint8_t v_isShared_3117_; uint8_t v_isSharedCheck_3131_; 
v_val_3114_ = lean_ctor_get(v_a_3113_, 0);
v_isSharedCheck_3131_ = !lean_is_exclusive(v_a_3113_);
if (v_isSharedCheck_3131_ == 0)
{
v___x_3116_ = v_a_3113_;
v_isShared_3117_ = v_isSharedCheck_3131_;
goto v_resetjp_3115_;
}
else
{
lean_inc(v_val_3114_);
lean_dec(v_a_3113_);
v___x_3116_ = lean_box(0);
v_isShared_3117_ = v_isSharedCheck_3131_;
goto v_resetjp_3115_;
}
v_resetjp_3115_:
{
lean_object* v___x_3118_; lean_object* v___x_3119_; lean_object* v___x_3120_; lean_object* v___y_3121_; uint8_t v___y_3122_; 
v___x_3118_ = lean_box(0);
v___x_3119_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_substSomeVar_x3f_spec__0_spec__1_spec__4___closed__0));
v___x_3120_ = l_Lean_LocalDecl_fvarId(v_val_3114_);
lean_dec(v_val_3114_);
lean_inc(v_mvarId_3087_);
{
struct lean_results_1 _res = l_Lean_Meta_subst_x3f(v_mvarId_3087_, v___x_3120_, v___y_3092_, v___y_3093_, v___y_3094_, v___y_3095_);
v___y_3121_ = _res.v0;
v___y_3122_ = _res.v1;
}
if (v___y_3122_ == 0)
{
if (lean_obj_tag(v___y_3121_) == 1)
{
lean_object* v___x_3124_; 
lean_del_object(v___x_3101_);
lean_dec(v_mvarId_3087_);
if (v_isShared_3117_ == 0)
{
lean_ctor_set(v___x_3116_, 0, v___y_3121_);
v___x_3124_ = v___x_3116_;
goto v_reusejp_3123_;
}
else
{
lean_object* v_reuseFailAlloc_3129_; 
v_reuseFailAlloc_3129_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3129_, 0, v___y_3121_);
v___x_3124_ = v_reuseFailAlloc_3129_;
goto v_reusejp_3123_;
}
v_reusejp_3123_:
{
lean_object* v___x_3125_; lean_object* v___x_3126_; lean_object* v___x_3127_; uint8_t v_tag_3128_; 
v___x_3125_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3125_, 0, v___x_3124_);
lean_ctor_set(v___x_3125_, 1, v___x_3118_);
v___x_3126_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3126_, 0, v___x_3125_);
v___x_3127_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3127_, 0, v___x_3126_);
lean_ctor_set(v___x_3127_, 1, v_snd_3099_);
v_tag_3128_ = 0;
struct lean_results_1 _res = {v___x_3127_, v_tag_3128_};
return _res;
}
}
else
{
lean_dec(v___y_3121_);
lean_del_object(v___x_3116_);
lean_dec(v_snd_3099_);
v_a_3105_ = v___x_3119_;
goto v___jp_3104_;
}
}
else
{
uint8_t v_tag_3130_; 
lean_del_object(v___x_3116_);
lean_del_object(v___x_3101_);
lean_dec(v_snd_3099_);
lean_dec(v_mvarId_3087_);
v_tag_3130_ = 1;
struct lean_results_1 _res = {v___y_3121_, v_tag_3130_};
return _res;
}
}
}
else
{
v_a_3105_ = v_snd_3099_;
goto v___jp_3104_;
}
v___jp_3104_:
{
lean_object* v___x_3107_; 
if (v_isShared_3102_ == 0)
{
lean_ctor_set(v___x_3101_, 1, v_a_3105_);
lean_ctor_set(v___x_3101_, 0, v___x_3103_);
v___x_3107_ = v___x_3101_;
goto v_reusejp_3106_;
}
else
{
lean_object* v_reuseFailAlloc_3112_; 
v_reuseFailAlloc_3112_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3112_, 0, v___x_3103_);
lean_ctor_set(v_reuseFailAlloc_3112_, 1, v_a_3105_);
v___x_3107_ = v_reuseFailAlloc_3112_;
goto v_reusejp_3106_;
}
v_reusejp_3106_:
{
size_t v___x_3108_; size_t v___x_3109_; 
v___x_3108_ = ((size_t)1ULL);
v___x_3109_ = lean_usize_add(v_i_3090_, v___x_3108_);
return l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_substSomeVar_x3f_spec__0_spec__1_spec__4(v_mvarId_3087_, v_as_3088_, v_sz_3089_, v___x_3109_, v___x_3107_, v___y_3092_, v___y_3093_, v___y_3094_, v___y_3095_);
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_substSomeVar_x3f_spec__0_spec__1___boxed(lean_object* v_mvarId_3134_, lean_object* v_as_3135_, lean_object* v_sz_3136_, lean_object* v_i_3137_, lean_object* v_b_3138_, lean_object* v___y_3139_, lean_object* v___y_3140_, lean_object* v___y_3141_, lean_object* v___y_3142_, lean_object* v___y_3143_){
_start:
{
size_t v_sz_boxed_3144_; size_t v_i_boxed_3145_; lean_object* v_res_3146_; 
v_sz_boxed_3144_ = lean_unbox_usize(v_sz_3136_);
lean_dec(v_sz_3136_);
v_i_boxed_3145_ = lean_unbox_usize(v_i_3137_);
lean_dec(v_i_3137_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_substSomeVar_x3f_spec__0_spec__1(v_mvarId_3134_, v_as_3135_, v_sz_boxed_3144_, v_i_boxed_3145_, v_b_3138_, v___y_3139_, v___y_3140_, v___y_3141_, v___y_3142_);
v_res_3146_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3146_, 0, _res.v0);
}
lean_dec(v___y_3142_);
lean_dec_ref(v___y_3141_);
lean_dec(v___y_3140_);
lean_dec_ref(v___y_3139_);
lean_dec_ref(v_as_3135_);
return v_res_3146_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_PersistentArray_forIn___at___00Lean_Meta_substSomeVar_x3f_spec__0(lean_object* v_mvarId_3147_, lean_object* v_t_3148_, lean_object* v_init_3149_, lean_object* v___y_3150_, lean_object* v___y_3151_, lean_object* v___y_3152_, lean_object* v___y_3153_){
_start:
{
lean_object* v_root_3155_; lean_object* v_tail_3156_; lean_object* v___y_3157_; uint8_t v___y_3158_; 
v_root_3155_ = lean_ctor_get(v_t_3148_, 0);
v_tail_3156_ = lean_ctor_get(v_t_3148_, 1);
lean_inc(v_mvarId_3147_);
lean_inc_ref(v_init_3149_);
{
struct lean_results_1 _res = l_Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_substSomeVar_x3f_spec__0_spec__0(v_init_3149_, v_mvarId_3147_, v_root_3155_, v_init_3149_, v___y_3150_, v___y_3151_, v___y_3152_, v___y_3153_);
v___y_3157_ = _res.v0;
v___y_3158_ = _res.v1;
}
lean_dec_ref(v_init_3149_);
if (v___y_3158_ == 0)
{
if (lean_obj_tag(v___y_3157_) == 0)
{
lean_object* v_a_3159_; uint8_t v_tag_3160_; 
lean_dec(v_mvarId_3147_);
v_a_3159_ = lean_ctor_get(v___y_3157_, 0);
lean_inc(v_a_3159_);
lean_dec_ref_known(v___y_3157_, 1);
v_tag_3160_ = 0;
struct lean_results_1 _res = {v_a_3159_, v_tag_3160_};
return _res;
}
else
{
lean_object* v_a_3161_; lean_object* v___x_3162_; lean_object* v___x_3163_; size_t v_sz_3164_; size_t v___x_3165_; lean_object* v___y_3166_; uint8_t v___y_3167_; 
v_a_3161_ = lean_ctor_get(v___y_3157_, 0);
lean_inc(v_a_3161_);
lean_dec_ref_known(v___y_3157_, 1);
v___x_3162_ = lean_box(0);
v___x_3163_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3163_, 0, v___x_3162_);
lean_ctor_set(v___x_3163_, 1, v_a_3161_);
v_sz_3164_ = lean_array_size(v_tail_3156_);
v___x_3165_ = ((size_t)0ULL);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_substSomeVar_x3f_spec__0_spec__1(v_mvarId_3147_, v_tail_3156_, v_sz_3164_, v___x_3165_, v___x_3163_, v___y_3150_, v___y_3151_, v___y_3152_, v___y_3153_);
v___y_3166_ = _res.v0;
v___y_3167_ = _res.v1;
}
if (v___y_3167_ == 0)
{
lean_object* v_fst_3168_; 
v_fst_3168_ = lean_ctor_get(v___y_3166_, 0);
if (!lean_is_scalar(v_fst_3168_))
{
lean_object* v_val_3171_; uint8_t v_tag_3172_; 
lean_inc_ref(v_fst_3168_);
lean_dec(v___y_3166_);
v_val_3171_ = lean_ctor_get(v_fst_3168_, 0);
lean_inc(v_val_3171_);
lean_dec_ref_known(v_fst_3168_, 1);
v_tag_3172_ = 0;
struct lean_results_1 _res = {v_val_3171_, v_tag_3172_};
return _res;
}
else
{
lean_object* v_snd_3169_; uint8_t v_tag_3170_; 
v_snd_3169_ = lean_ctor_get(v___y_3166_, 1);
lean_inc(v_snd_3169_);
lean_dec(v___y_3166_);
v_tag_3170_ = 0;
struct lean_results_1 _res = {v_snd_3169_, v_tag_3170_};
return _res;
}
}
else
{
uint8_t v_tag_3173_; 
v_tag_3173_ = 1;
struct lean_results_1 _res = {v___y_3166_, v_tag_3173_};
return _res;
}
}
}
else
{
uint8_t v_tag_3174_; 
lean_dec(v_mvarId_3147_);
v_tag_3174_ = 1;
struct lean_results_1 _res = {v___y_3157_, v_tag_3174_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forIn___at___00Lean_Meta_substSomeVar_x3f_spec__0___boxed(lean_object* v_mvarId_3175_, lean_object* v_t_3176_, lean_object* v_init_3177_, lean_object* v___y_3178_, lean_object* v___y_3179_, lean_object* v___y_3180_, lean_object* v___y_3181_, lean_object* v___y_3182_){
_start:
{
lean_object* v_res_3183_; 
{
struct lean_results_1 _res = l_Lean_PersistentArray_forIn___at___00Lean_Meta_substSomeVar_x3f_spec__0(v_mvarId_3175_, v_t_3176_, v_init_3177_, v___y_3178_, v___y_3179_, v___y_3180_, v___y_3181_);
v_res_3183_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3183_, 0, _res.v0);
}
lean_dec(v___y_3181_);
lean_dec_ref(v___y_3180_);
lean_dec(v___y_3179_);
lean_dec_ref(v___y_3178_);
lean_dec_ref(v_t_3176_);
return v_res_3183_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_substSomeVar_x3f___lam__0(lean_object* v_mvarId_3187_, lean_object* v___y_3188_, lean_object* v___y_3189_, lean_object* v___y_3190_, lean_object* v___y_3191_){
_start:
{
lean_object* v_lctx_3193_; lean_object* v_decls_3194_; lean_object* v___x_3195_; lean_object* v___x_3196_; lean_object* v___y_3197_; uint8_t v___y_3198_; 
v_lctx_3193_ = lean_ctor_get(v___y_3188_, 2);
v_decls_3194_ = lean_ctor_get(v_lctx_3193_, 1);
v___x_3195_ = lean_box(0);
v___x_3196_ = ((lean_object*)(l_Lean_Meta_substSomeVar_x3f___lam__0___closed__0));
{
struct lean_results_1 _res = l_Lean_PersistentArray_forIn___at___00Lean_Meta_substSomeVar_x3f_spec__0(v_mvarId_3187_, v_decls_3194_, v___x_3196_, v___y_3188_, v___y_3189_, v___y_3190_, v___y_3191_);
v___y_3197_ = _res.v0;
v___y_3198_ = _res.v1;
}
if (v___y_3198_ == 0)
{
lean_object* v_fst_3199_; 
v_fst_3199_ = lean_ctor_get(v___y_3197_, 0);
lean_inc(v_fst_3199_);
lean_dec(v___y_3197_);
if (!lean_is_scalar(v_fst_3199_))
{
lean_object* v_val_3201_; uint8_t v_tag_3202_; 
v_val_3201_ = lean_ctor_get(v_fst_3199_, 0);
lean_inc(v_val_3201_);
lean_dec_ref_known(v_fst_3199_, 1);
v_tag_3202_ = 0;
struct lean_results_1 _res = {v_val_3201_, v_tag_3202_};
return _res;
}
else
{
uint8_t v_tag_3200_; 
v_tag_3200_ = 0;
struct lean_results_1 _res = {v___x_3195_, v_tag_3200_};
return _res;
}
}
else
{
uint8_t v_tag_3203_; 
v_tag_3203_ = 1;
struct lean_results_1 _res = {v___y_3197_, v_tag_3203_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_substSomeVar_x3f___lam__0___boxed(lean_object* v_mvarId_3204_, lean_object* v___y_3205_, lean_object* v___y_3206_, lean_object* v___y_3207_, lean_object* v___y_3208_, lean_object* v___y_3209_){
_start:
{
lean_object* v_res_3210_; 
{
struct lean_results_1 _res = l_Lean_Meta_substSomeVar_x3f___lam__0(v_mvarId_3204_, v___y_3205_, v___y_3206_, v___y_3207_, v___y_3208_);
v_res_3210_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3210_, 0, _res.v0);
}
lean_dec(v___y_3208_);
lean_dec_ref(v___y_3207_);
lean_dec(v___y_3206_);
lean_dec_ref(v___y_3205_);
return v_res_3210_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_substSomeVar_x3f(lean_object* v_mvarId_3211_, lean_object* v_a_3212_, lean_object* v_a_3213_, lean_object* v_a_3214_, lean_object* v_a_3215_){
_start:
{
lean_object* v___f_3217_; 
lean_inc(v_mvarId_3211_);
v___f_3217_ = lean_alloc_closure((void*)(l_Lean_Meta_substSomeVar_x3f___lam__0___boxed), 6, 1);
lean_closure_set(v___f_3217_, 0, v_mvarId_3211_);
return l_Lean_MVarId_withContext___at___00Lean_Meta_substCore_spec__7___redArg(v_mvarId_3211_, v___f_3217_, v_a_3212_, v_a_3213_, v_a_3214_, v_a_3215_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_substSomeVar_x3f___boxed(lean_object* v_mvarId_3220_, lean_object* v_a_3221_, lean_object* v_a_3222_, lean_object* v_a_3223_, lean_object* v_a_3224_, lean_object* v_a_3225_){
_start:
{
lean_object* v_res_3226_; 
{
struct lean_results_1 _res = l_Lean_Meta_substSomeVar_x3f(v_mvarId_3220_, v_a_3221_, v_a_3222_, v_a_3223_, v_a_3224_);
v_res_3226_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3226_, 0, _res.v0);
}
lean_dec(v_a_3224_);
lean_dec_ref(v_a_3223_);
lean_dec(v_a_3222_);
lean_dec_ref(v_a_3221_);
return v_res_3226_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_substVars(lean_object* v_mvarId_3227_, lean_object* v_a_3228_, lean_object* v_a_3229_, lean_object* v_a_3230_, lean_object* v_a_3231_){
_start:
{
lean_object* v___y_3233_; uint8_t v___y_3234_; 
lean_inc(v_mvarId_3227_);
{
struct lean_results_1 _res = l_Lean_Meta_substSomeVar_x3f(v_mvarId_3227_, v_a_3228_, v_a_3229_, v_a_3230_, v_a_3231_);
v___y_3233_ = _res.v0;
v___y_3234_ = _res.v1;
}
if (v___y_3234_ == 0)
{
if (lean_obj_tag(v___y_3233_) == 1)
{
lean_object* v_val_3235_; 
lean_dec(v_mvarId_3227_);
v_val_3235_ = lean_ctor_get(v___y_3233_, 0);
lean_inc(v_val_3235_);
lean_dec_ref_known(v___y_3233_, 1);
v_mvarId_3227_ = v_val_3235_;
goto _start;
}
else
{
uint8_t v_tag_3238_; 
lean_dec(v___y_3233_);
v_tag_3238_ = 0;
struct lean_results_1 _res = {v_mvarId_3227_, v_tag_3238_};
return _res;
}
}
else
{
uint8_t v_tag_3239_; 
lean_dec(v_mvarId_3227_);
v_tag_3239_ = 1;
struct lean_results_1 _res = {v___y_3233_, v_tag_3239_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_substVars___boxed(lean_object* v_mvarId_3240_, lean_object* v_a_3241_, lean_object* v_a_3242_, lean_object* v_a_3243_, lean_object* v_a_3244_, lean_object* v_a_3245_){
_start:
{
lean_object* v_res_3246_; 
{
struct lean_results_1 _res = l_Lean_Meta_substVars(v_mvarId_3240_, v_a_3241_, v_a_3242_, v_a_3243_, v_a_3244_);
v_res_3246_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3246_, 0, _res.v0);
}
lean_dec(v_a_3244_);
lean_dec_ref(v_a_3243_);
lean_dec(v_a_3242_);
lean_dec_ref(v_a_3241_);
return v_res_3246_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Subst_0__Lean_Meta_initFn_00___x40_Lean_Meta_Tactic_Subst_1630641459____hygCtx___hyg_2_(){
_start:
{
lean_object* v___x_3309_; uint8_t v___x_3310_; lean_object* v___x_3311_; 
v___x_3309_ = ((lean_object*)(l_Lean_Meta_substCore___lam__3___closed__22));
v___x_3310_ = 0;
v___x_3311_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Subst_0__Lean_Meta_initFn___closed__24_00___x40_Lean_Meta_Tactic_Subst_1630641459____hygCtx___hyg_2_));
return l_Lean_registerTraceClass(v___x_3309_, v___x_3310_, v___x_3311_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Subst_0__Lean_Meta_initFn_00___x40_Lean_Meta_Tactic_Subst_1630641459____hygCtx___hyg_2____boxed(lean_object* v_a_3314_){
_start:
{
lean_object* v_res_3315_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Subst_0__Lean_Meta_initFn_00___x40_Lean_Meta_Tactic_Subst_1630641459____hygCtx___hyg_2_();
v_res_3315_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3315_, 0, _res.v0);
}
return v_res_3315_;
}
}
lean_object* runtime_initialize_Lean_Meta_AppBuilder(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_MatchUtil(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_Tactic_Assert(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lean_Meta_Tactic_Subst(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Lean_Meta_AppBuilder(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_MatchUtil(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Tactic_Assert(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Meta_Tactic_Subst_0__Lean_Meta_initFn_00___x40_Lean_Meta_Tactic_Subst_1630641459____hygCtx___hyg_2____boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lean_Meta_Tactic_Subst(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Lean_Meta_AppBuilder(uint8_t builtin);
lean_object* initialize_Lean_Meta_MatchUtil(uint8_t builtin);
lean_object* initialize_Lean_Meta_Tactic_Assert(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lean_Meta_Tactic_Subst(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Lean_Meta_AppBuilder(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_MatchUtil(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_Tactic_Assert(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Tactic_Subst(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lean_Meta_Tactic_Subst(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lean_Meta_Tactic_Subst(builtin);
}
#ifdef __cplusplus
}
#endif
