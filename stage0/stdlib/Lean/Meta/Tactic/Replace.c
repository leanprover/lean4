// Lean compiler output
// Module: Lean.Meta.Tactic.Replace
// Imports: public import Lean.Elab.InfoTree.Main public import Lean.Meta.AppBuilder public import Lean.Meta.MatchUtil public import Lean.Meta.Tactic.Assert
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
struct lean_results_1 l_Lean_MVarId_getDecl(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_mkFreshExprMVar(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_st_ref_take(lean_object*);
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
lean_object* lean_st_ref_put(lean_object*, lean_object*);
lean_object* l_Lean_Expr_mvarId_x21(lean_object*);
struct lean_results_1 l_Lean_Meta_matchEq_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_mkEq(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr1(lean_object*);
lean_object* l_Lean_stringToMessageData(lean_object*);
lean_object* l_Lean_indentExpr(lean_object*);
struct lean_results_1 l_Lean_Meta_throwTacticEx___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_MVarId_checkNotAssigned(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_MVarId_getType(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t lean_expr_equal(lean_object*, lean_object*);
uint8_t l_Lean_Expr_hasMVar(lean_object*);
lean_object* lean_st_ref_get(lean_object*);
lean_object* l_Lean_instantiateExprMVars___at___00Lean_instantiateMVarsCore_spec__0(lean_object*, lean_object*);
struct lean_results_1 l_Lean_MVarId_getTag(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_mkFreshExprSyntheticOpaqueMVar(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_mkExpectedTypeHint(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_MVarId_setType___redArg(lean_object*, lean_object*, lean_object*);
struct lean_results_1 l___private_Lean_Meta_Basic_0__Lean_Meta_withMVarContextImp(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_isExprDefEq(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_mkEqMP(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_MVarId_assertAfter_x27(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_MVarId_tryClear(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_FVarId_getDecl___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_LocalDecl_userName(lean_object*);
lean_object* lean_infer_type(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_PersistentArray_push___redArg(lean_object*, lean_object*);
size_t lean_array_size(lean_object*);
uint8_t lean_usize_dec_lt(size_t, size_t);
lean_object* lean_array_uget(lean_object*, size_t);
lean_object* lean_array_uset(lean_object*, size_t, lean_object*);
struct lean_results_1 l_Lean_Meta_getLevel(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_mkExpectedPropHint(lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr2(lean_object*, lean_object*);
lean_object* l_Lean_mkConst(lean_object*, lean_object*);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
lean_object* l_Lean_mkAppN(lean_object*, lean_object*);
lean_object* l_Lean_Expr_letValue_x21(lean_object*);
lean_object* l_Lean_Expr_app___override(lean_object*, lean_object*);
lean_object* l_Lean_Expr_letName_x21(lean_object*);
lean_object* l_Lean_Expr_letType_x21(lean_object*);
lean_object* l_Lean_Expr_letBody_x21(lean_object*);
lean_object* l_Lean_Expr_forallE___override(lean_object*, lean_object*, lean_object*, uint8_t);
struct lean_results_1 l_Lean_Meta_isTypeCorrect(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Expr_fvar___override(lean_object*);
lean_object* l_Lean_MessageData_ofExpr(lean_object*);
lean_object* l_Lean_Meta_throwTacticEx___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_Expr_isLet(lean_object*);
struct lean_results_1 l_Lean_MVarId_revertFrom(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_introNCore(lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Array_toSubarray___redArg(lean_object*, lean_object*, lean_object*);
lean_object* lean_array_fget(lean_object*, lean_object*);
struct lean_results_1 l_Lean_FVarId_getUserName___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_FVarId_getType___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_LocalContext_setType(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_LocalContext_get_x21(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_withLocalInstancesImp___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_MetavarContext_setFVarType(lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_MVarId_revert(lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Expr_letE___override(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t);
lean_object* l_instMonadEIO___redArg();
lean_object* l_StateRefT_x27_instMonad___redArg(lean_object*);
lean_object* l_Lean_Core_instMonadCoreM___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Core_instMonadCoreM___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_ReaderT_instFunctorOfMonad___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_ReaderT_instFunctorOfMonad___redArg___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_ReaderT_instApplicativeOfMonad___redArg___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_ReaderT_instApplicativeOfMonad___redArg___lam__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_ReaderT_instApplicativeOfMonad___redArg___lam__4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_ReaderT_pure___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_instMonadControlTOfPure___redArg(lean_object*);
lean_object* l_Lean_Meta_instMonadMetaM___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_instMonadMetaM___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_mkFVar(lean_object*);
lean_object* l_Lean_MVarId_withContext___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_withContext___at___00Lean_MVarId_replaceTargetEq_spec__1___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00Lean_MVarId_replaceTargetEq_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_withContext___at___00Lean_MVarId_replaceTargetEq_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00Lean_MVarId_replaceTargetEq_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_replaceTargetEq_spec__0_spec__0_spec__2_spec__3_spec__4___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_replaceTargetEq_spec__0_spec__0_spec__2_spec__3___redArg(lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_replaceTargetEq_spec__0_spec__0_spec__2___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_replaceTargetEq_spec__0_spec__0_spec__2___redArg___closed__0;
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_replaceTargetEq_spec__0_spec__0_spec__2___redArg(lean_object*, size_t, size_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_replaceTargetEq_spec__0_spec__0_spec__2_spec__4___redArg(size_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_replaceTargetEq_spec__0_spec__0_spec__2_spec__4___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_replaceTargetEq_spec__0_spec__0_spec__2___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_replaceTargetEq_spec__0_spec__0___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_assign___at___00Lean_MVarId_replaceTargetEq_spec__0___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_assign___at___00Lean_MVarId_replaceTargetEq_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_MVarId_replaceTargetEq___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "Eq"};
static const lean_object* l_Lean_MVarId_replaceTargetEq___lam__0___closed__0 = (const lean_object*)&l_Lean_MVarId_replaceTargetEq___lam__0___closed__0_value;
static const lean_string_object l_Lean_MVarId_replaceTargetEq___lam__0___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "mpr"};
static const lean_object* l_Lean_MVarId_replaceTargetEq___lam__0___closed__1 = (const lean_object*)&l_Lean_MVarId_replaceTargetEq___lam__0___closed__1_value;
static const lean_ctor_object l_Lean_MVarId_replaceTargetEq___lam__0___closed__2_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_MVarId_replaceTargetEq___lam__0___closed__0_value),LEAN_SCALAR_PTR_LITERAL(143, 37, 101, 248, 9, 246, 191, 223)}};
static const lean_ctor_object l_Lean_MVarId_replaceTargetEq___lam__0___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_MVarId_replaceTargetEq___lam__0___closed__2_value_aux_0),((lean_object*)&l_Lean_MVarId_replaceTargetEq___lam__0___closed__1_value),LEAN_SCALAR_PTR_LITERAL(146, 109, 21, 40, 70, 113, 251, 6)}};
static const lean_object* l_Lean_MVarId_replaceTargetEq___lam__0___closed__2 = (const lean_object*)&l_Lean_MVarId_replaceTargetEq___lam__0___closed__2_value;
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_replaceTargetEq___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_replaceTargetEq___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_MVarId_replaceTargetEq___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 13, .m_data = "replaceTarget"};
static const lean_object* l_Lean_MVarId_replaceTargetEq___closed__0 = (const lean_object*)&l_Lean_MVarId_replaceTargetEq___closed__0_value;
static const lean_ctor_object l_Lean_MVarId_replaceTargetEq___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_MVarId_replaceTargetEq___closed__0_value),LEAN_SCALAR_PTR_LITERAL(144, 169, 19, 111, 46, 176, 140, 111)}};
static const lean_object* l_Lean_MVarId_replaceTargetEq___closed__1 = (const lean_object*)&l_Lean_MVarId_replaceTargetEq___closed__1_value;
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_replaceTargetEq(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_replaceTargetEq___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_assign___at___00Lean_MVarId_replaceTargetEq_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_assign___at___00Lean_MVarId_replaceTargetEq_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_replaceTargetEq_spec__0_spec__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_replaceTargetEq_spec__0_spec__0_spec__2(lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_replaceTargetEq_spec__0_spec__0_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_replaceTargetEq_spec__0_spec__0_spec__2_spec__3(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_replaceTargetEq_spec__0_spec__0_spec__2_spec__4(lean_object*, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_replaceTargetEq_spec__0_spec__0_spec__2_spec__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_replaceTargetEq_spec__0_spec__0_spec__2_spec__3_spec__4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_instantiateMVars___at___00Lean_MVarId_replaceTargetDefEq_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00Lean_MVarId_replaceTargetDefEq_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_instantiateMVars___at___00Lean_MVarId_replaceTargetDefEq_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00Lean_MVarId_replaceTargetDefEq_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_replaceTargetDefEq___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_replaceTargetDefEq___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_MVarId_replaceTargetDefEq___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "change"};
static const lean_object* l_Lean_MVarId_replaceTargetDefEq___closed__0 = (const lean_object*)&l_Lean_MVarId_replaceTargetDefEq___closed__0_value;
static const lean_ctor_object l_Lean_MVarId_replaceTargetDefEq___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_MVarId_replaceTargetDefEq___closed__0_value),LEAN_SCALAR_PTR_LITERAL(125, 120, 133, 160, 129, 235, 229, 190)}};
static const lean_object* l_Lean_MVarId_replaceTargetDefEq___closed__1 = (const lean_object*)&l_Lean_MVarId_replaceTargetDefEq___closed__1_value;
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_replaceTargetDefEq(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_replaceTargetDefEq___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_replace___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_replace___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_replace(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_replace___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_replaceLocalDecl___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_replaceLocalDecl___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_MVarId_replaceLocalDecl___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_MVarId_replaceLocalDecl___closed__0;
static lean_once_cell_t l_Lean_MVarId_replaceLocalDecl___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_MVarId_replaceLocalDecl___closed__1;
static const lean_closure_object l_Lean_MVarId_replaceLocalDecl___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Core_instMonadCoreM___lam__0___boxed, .m_arity = 5, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_MVarId_replaceLocalDecl___closed__2 = (const lean_object*)&l_Lean_MVarId_replaceLocalDecl___closed__2_value;
static const lean_closure_object l_Lean_MVarId_replaceLocalDecl___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Core_instMonadCoreM___lam__1___boxed, .m_arity = 7, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_MVarId_replaceLocalDecl___closed__3 = (const lean_object*)&l_Lean_MVarId_replaceLocalDecl___closed__3_value;
static const lean_closure_object l_Lean_MVarId_replaceLocalDecl___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Meta_instMonadMetaM___lam__0___boxed, .m_arity = 7, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_MVarId_replaceLocalDecl___closed__4 = (const lean_object*)&l_Lean_MVarId_replaceLocalDecl___closed__4_value;
static const lean_closure_object l_Lean_MVarId_replaceLocalDecl___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Meta_instMonadMetaM___lam__1___boxed, .m_arity = 9, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_MVarId_replaceLocalDecl___closed__5 = (const lean_object*)&l_Lean_MVarId_replaceLocalDecl___closed__5_value;
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_replaceLocalDecl(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_replaceLocalDecl___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalInstances___at___00Lean_MVarId_replaceLocalDeclDefEq_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalInstances___at___00Lean_MVarId_replaceLocalDeclDefEq_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalInstances___at___00Lean_MVarId_replaceLocalDeclDefEq_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalInstances___at___00Lean_MVarId_replaceLocalDeclDefEq_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLCtx_x27___at___00Lean_MVarId_replaceLocalDeclDefEq_spec__1___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLCtx_x27___at___00Lean_MVarId_replaceLocalDeclDefEq_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLCtx_x27___at___00Lean_MVarId_replaceLocalDeclDefEq_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLCtx_x27___at___00Lean_MVarId_replaceLocalDeclDefEq_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_setFVarType___at___00Lean_MVarId_replaceLocalDeclDefEq_spec__2___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_setFVarType___at___00Lean_MVarId_replaceLocalDeclDefEq_spec__2___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_setFVarType___at___00Lean_MVarId_replaceLocalDeclDefEq_spec__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_setFVarType___at___00Lean_MVarId_replaceLocalDeclDefEq_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_replaceLocalDeclDefEq___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_replaceLocalDeclDefEq___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_replaceLocalDeclDefEq___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_replaceLocalDeclDefEq___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_replaceLocalDeclDefEq(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_replaceLocalDeclDefEq___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_MVarId_change___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "given type"};
static const lean_object* l_Lean_MVarId_change___lam__0___closed__0 = (const lean_object*)&l_Lean_MVarId_change___lam__0___closed__0_value;
static lean_once_cell_t l_Lean_MVarId_change___lam__0___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_MVarId_change___lam__0___closed__1;
static const lean_string_object l_Lean_MVarId_change___lam__0___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 32, .m_capacity = 32, .m_length = 31, .m_data = "\nis not definitionally equal to"};
static const lean_object* l_Lean_MVarId_change___lam__0___closed__2 = (const lean_object*)&l_Lean_MVarId_change___lam__0___closed__2_value;
static lean_once_cell_t l_Lean_MVarId_change___lam__0___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_MVarId_change___lam__0___closed__3;
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_change___lam__0(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_change___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_change(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_change___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_pushInfoTree___at___00Lean_Elab_pushInfoLeaf___at___00Lean_MVarId_withReverted_spec__0_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_pushInfoTree___at___00Lean_Elab_pushInfoLeaf___at___00Lean_MVarId_withReverted_spec__0_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_Elab_pushInfoLeaf___at___00Lean_MVarId_withReverted_spec__0___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_pushInfoLeaf___at___00Lean_MVarId_withReverted_spec__0___closed__0;
static lean_once_cell_t l_Lean_Elab_pushInfoLeaf___at___00Lean_MVarId_withReverted_spec__0___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_pushInfoLeaf___at___00Lean_MVarId_withReverted_spec__0___closed__1;
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_pushInfoLeaf___at___00Lean_MVarId_withReverted_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_pushInfoLeaf___at___00Lean_MVarId_withReverted_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_MVarId_withReverted_spec__1(lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_MVarId_withReverted_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_withReverted___redArg___lam__0(lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_withReverted___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_ctor_object l_Lean_MVarId_withReverted___redArg___boxed__const__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*0 + sizeof(size_t)*1, .m_other = 0, .m_tag = 0}, .m_objs = {(lean_object*)(size_t)(0ULL)}};
LEAN_EXPORT const lean_object* l_Lean_MVarId_withReverted___redArg___boxed__const__1 = (const lean_object*)&l_Lean_MVarId_withReverted___redArg___boxed__const__1_value;
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_withReverted___redArg(lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_withReverted___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_withReverted(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_withReverted___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_pushInfoTree___at___00Lean_Elab_pushInfoLeaf___at___00Lean_MVarId_withReverted_spec__0_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_pushInfoTree___at___00Lean_Elab_pushInfoLeaf___at___00Lean_MVarId_withReverted_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_withRevertedFrom___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_withRevertedFrom___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_withRevertedFrom(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_withRevertedFrom___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_changeLocalDecl___lam__0(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_changeLocalDecl___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_MVarId_changeLocalDecl_spec__0(size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_MVarId_changeLocalDecl_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_changeLocalDecl___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_changeLocalDecl___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_MVarId_changeLocalDecl___lam__2___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 28, .m_capacity = 28, .m_length = 27, .m_data = "unexpected auxiliary target"};
static const lean_object* l_Lean_MVarId_changeLocalDecl___lam__2___closed__0 = (const lean_object*)&l_Lean_MVarId_changeLocalDecl___lam__2___closed__0_value;
static const lean_ctor_object l_Lean_MVarId_changeLocalDecl___lam__2___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_MVarId_changeLocalDecl___lam__2___closed__0_value)}};
static const lean_object* l_Lean_MVarId_changeLocalDecl___lam__2___closed__1 = (const lean_object*)&l_Lean_MVarId_changeLocalDecl___lam__2___closed__1_value;
static const lean_ctor_object l_Lean_MVarId_changeLocalDecl___lam__2___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)&l_Lean_MVarId_changeLocalDecl___lam__2___closed__1_value)}};
static const lean_object* l_Lean_MVarId_changeLocalDecl___lam__2___closed__2 = (const lean_object*)&l_Lean_MVarId_changeLocalDecl___lam__2___closed__2_value;
static const lean_ctor_object l_Lean_MVarId_changeLocalDecl___lam__2___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_MVarId_changeLocalDecl___lam__2___closed__2_value)}};
static const lean_object* l_Lean_MVarId_changeLocalDecl___lam__2___closed__3 = (const lean_object*)&l_Lean_MVarId_changeLocalDecl___lam__2___closed__3_value;
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_changeLocalDecl___lam__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_changeLocalDecl___lam__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_changeLocalDecl___lam__3(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_changeLocalDecl___lam__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_MVarId_changeLocalDecl___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 16, .m_capacity = 16, .m_length = 15, .m_data = "changeLocalDecl"};
static const lean_object* l_Lean_MVarId_changeLocalDecl___closed__0 = (const lean_object*)&l_Lean_MVarId_changeLocalDecl___closed__0_value;
static const lean_ctor_object l_Lean_MVarId_changeLocalDecl___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_MVarId_changeLocalDecl___closed__0_value),LEAN_SCALAR_PTR_LITERAL(138, 31, 202, 231, 182, 71, 213, 201)}};
static const lean_object* l_Lean_MVarId_changeLocalDecl___closed__1 = (const lean_object*)&l_Lean_MVarId_changeLocalDecl___closed__1_value;
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_changeLocalDecl(lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_changeLocalDecl___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_modifyTarget___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_modifyTarget___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_MVarId_modifyTarget___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 13, .m_capacity = 13, .m_length = 12, .m_data = "modifyTarget"};
static const lean_object* l_Lean_MVarId_modifyTarget___closed__0 = (const lean_object*)&l_Lean_MVarId_modifyTarget___closed__0_value;
static const lean_ctor_object l_Lean_MVarId_modifyTarget___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_MVarId_modifyTarget___closed__0_value),LEAN_SCALAR_PTR_LITERAL(191, 72, 230, 156, 164, 199, 29, 209)}};
static const lean_object* l_Lean_MVarId_modifyTarget___closed__1 = (const lean_object*)&l_Lean_MVarId_modifyTarget___closed__1_value;
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_modifyTarget(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_modifyTarget___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_MVarId_modifyTargetEqLHS___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 18, .m_capacity = 18, .m_length = 17, .m_data = "modifyTargetEqLHS"};
static const lean_object* l_Lean_MVarId_modifyTargetEqLHS___lam__0___closed__0 = (const lean_object*)&l_Lean_MVarId_modifyTargetEqLHS___lam__0___closed__0_value;
static const lean_ctor_object l_Lean_MVarId_modifyTargetEqLHS___lam__0___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_MVarId_modifyTargetEqLHS___lam__0___closed__0_value),LEAN_SCALAR_PTR_LITERAL(210, 21, 181, 124, 160, 155, 6, 47)}};
static const lean_object* l_Lean_MVarId_modifyTargetEqLHS___lam__0___closed__1 = (const lean_object*)&l_Lean_MVarId_modifyTargetEqLHS___lam__0___closed__1_value;
static const lean_string_object l_Lean_MVarId_modifyTargetEqLHS___lam__0___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 18, .m_capacity = 18, .m_length = 17, .m_data = "equality expected"};
static const lean_object* l_Lean_MVarId_modifyTargetEqLHS___lam__0___closed__2 = (const lean_object*)&l_Lean_MVarId_modifyTargetEqLHS___lam__0___closed__2_value;
static lean_once_cell_t l_Lean_MVarId_modifyTargetEqLHS___lam__0___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_MVarId_modifyTargetEqLHS___lam__0___closed__3;
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_modifyTargetEqLHS___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_modifyTargetEqLHS___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_modifyTargetEqLHS(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_modifyTargetEqLHS___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_MVarId_clearValue___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 13, .m_data = "cannot clear "};
static const lean_object* l_Lean_MVarId_clearValue___lam__0___closed__0 = (const lean_object*)&l_Lean_MVarId_clearValue___lam__0___closed__0_value;
static lean_once_cell_t l_Lean_MVarId_clearValue___lam__0___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_MVarId_clearValue___lam__0___closed__1;
static const lean_string_object l_Lean_MVarId_clearValue___lam__0___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 45, .m_capacity = 45, .m_length = 44, .m_data = ", the resulting context is not type correct."};
static const lean_object* l_Lean_MVarId_clearValue___lam__0___closed__2 = (const lean_object*)&l_Lean_MVarId_clearValue___lam__0___closed__2_value;
static lean_once_cell_t l_Lean_MVarId_clearValue___lam__0___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_MVarId_clearValue___lam__0___closed__3;
static const lean_string_object l_Lean_MVarId_clearValue___lam__0___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 13, .m_capacity = 13, .m_length = 12, .m_data = "hypothesis `"};
static const lean_object* l_Lean_MVarId_clearValue___lam__0___closed__4 = (const lean_object*)&l_Lean_MVarId_clearValue___lam__0___closed__4_value;
static lean_once_cell_t l_Lean_MVarId_clearValue___lam__0___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_MVarId_clearValue___lam__0___closed__5;
static const lean_string_object l_Lean_MVarId_clearValue___lam__0___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 29, .m_capacity = 29, .m_length = 28, .m_data = "` is not a local definition."};
static const lean_object* l_Lean_MVarId_clearValue___lam__0___closed__6 = (const lean_object*)&l_Lean_MVarId_clearValue___lam__0___closed__6_value;
static lean_once_cell_t l_Lean_MVarId_clearValue___lam__0___closed__7_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_MVarId_clearValue___lam__0___closed__7;
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_clearValue___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_clearValue___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_clearValue___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_clearValue___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_MVarId_clearValue___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "clear_value"};
static const lean_object* l_Lean_MVarId_clearValue___closed__0 = (const lean_object*)&l_Lean_MVarId_clearValue___closed__0_value;
static const lean_ctor_object l_Lean_MVarId_clearValue___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_MVarId_clearValue___closed__0_value),LEAN_SCALAR_PTR_LITERAL(203, 208, 55, 120, 161, 199, 100, 120)}};
static const lean_object* l_Lean_MVarId_clearValue___closed__1 = (const lean_object*)&l_Lean_MVarId_clearValue___closed__1_value;
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_clearValue(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_clearValue___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_withContext___at___00Lean_MVarId_replaceTargetEq_spec__1___redArg(lean_object* v_mvarId_1_, lean_object* v_x_2_, lean_object* v___y_3_, lean_object* v___y_4_, lean_object* v___y_5_, lean_object* v___y_6_){
_start:
{
lean_object* v___y_8_; uint8_t v___y_9_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Basic_0__Lean_Meta_withMVarContextImp(lean_box(0), v_mvarId_1_, v_x_2_, v___y_3_, v___y_4_, v___y_5_, v___y_6_);
v___y_8_ = _res.v0;
v___y_9_ = _res.v1;
}
if (v___y_9_ == 0)
{
uint8_t v_tag_10_; 
v_tag_10_ = 0;
struct lean_results_1 _res = {v___y_8_, v_tag_10_};
return _res;
}
else
{
uint8_t v_tag_11_; 
v_tag_11_ = 1;
struct lean_results_1 _res = {v___y_8_, v_tag_11_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00Lean_MVarId_replaceTargetEq_spec__1___redArg___boxed(lean_object* v_mvarId_12_, lean_object* v_x_13_, lean_object* v___y_14_, lean_object* v___y_15_, lean_object* v___y_16_, lean_object* v___y_17_, lean_object* v___y_18_){
_start:
{
lean_object* v_res_19_; 
{
struct lean_results_1 _res = l_Lean_MVarId_withContext___at___00Lean_MVarId_replaceTargetEq_spec__1___redArg(v_mvarId_12_, v_x_13_, v___y_14_, v___y_15_, v___y_16_, v___y_17_);
v_res_19_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_19_, 0, _res.v0);
}
lean_dec(v___y_17_);
lean_dec_ref(v___y_16_);
lean_dec(v___y_15_);
lean_dec_ref(v___y_14_);
return v_res_19_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_withContext___at___00Lean_MVarId_replaceTargetEq_spec__1(lean_object* v_00_u03b1_20_, lean_object* v_mvarId_21_, lean_object* v_x_22_, lean_object* v___y_23_, lean_object* v___y_24_, lean_object* v___y_25_, lean_object* v___y_26_){
_start:
{
return l_Lean_MVarId_withContext___at___00Lean_MVarId_replaceTargetEq_spec__1___redArg(v_mvarId_21_, v_x_22_, v___y_23_, v___y_24_, v___y_25_, v___y_26_);
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00Lean_MVarId_replaceTargetEq_spec__1___boxed(lean_object* v_00_u03b1_30_, lean_object* v_mvarId_31_, lean_object* v_x_32_, lean_object* v___y_33_, lean_object* v___y_34_, lean_object* v___y_35_, lean_object* v___y_36_, lean_object* v___y_37_){
_start:
{
lean_object* v_res_38_; 
{
struct lean_results_1 _res = l_Lean_MVarId_withContext___at___00Lean_MVarId_replaceTargetEq_spec__1(v_00_u03b1_30_, v_mvarId_31_, v_x_32_, v___y_33_, v___y_34_, v___y_35_, v___y_36_);
v_res_38_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_38_, 0, _res.v0);
}
lean_dec(v___y_36_);
lean_dec_ref(v___y_35_);
lean_dec(v___y_34_);
lean_dec_ref(v___y_33_);
return v_res_38_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_replaceTargetEq_spec__0_spec__0_spec__2_spec__3_spec__4___redArg(lean_object* v_x_39_, lean_object* v_x_40_, lean_object* v_x_41_, lean_object* v_x_42_){
_start:
{
lean_object* v_ks_43_; lean_object* v_vs_44_; lean_object* v___x_46_; uint8_t v_isShared_47_; uint8_t v_isSharedCheck_68_; 
v_ks_43_ = lean_ctor_get(v_x_39_, 0);
v_vs_44_ = lean_ctor_get(v_x_39_, 1);
v_isSharedCheck_68_ = !lean_is_exclusive(v_x_39_);
if (v_isSharedCheck_68_ == 0)
{
v___x_46_ = v_x_39_;
v_isShared_47_ = v_isSharedCheck_68_;
goto v_resetjp_45_;
}
else
{
lean_inc(v_vs_44_);
lean_inc(v_ks_43_);
lean_dec(v_x_39_);
v___x_46_ = lean_box(0);
v_isShared_47_ = v_isSharedCheck_68_;
goto v_resetjp_45_;
}
v_resetjp_45_:
{
lean_object* v___x_48_; uint8_t v___x_49_; 
v___x_48_ = lean_array_get_size(v_ks_43_);
v___x_49_ = lean_nat_dec_lt(v_x_40_, v___x_48_);
if (v___x_49_ == 0)
{
lean_object* v___x_50_; lean_object* v___x_51_; lean_object* v___x_53_; 
lean_dec(v_x_40_);
v___x_50_ = lean_array_push(v_ks_43_, v_x_41_);
v___x_51_ = lean_array_push(v_vs_44_, v_x_42_);
if (v_isShared_47_ == 0)
{
lean_ctor_set(v___x_46_, 1, v___x_51_);
lean_ctor_set(v___x_46_, 0, v___x_50_);
v___x_53_ = v___x_46_;
goto v_reusejp_52_;
}
else
{
lean_object* v_reuseFailAlloc_54_; 
v_reuseFailAlloc_54_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_54_, 0, v___x_50_);
lean_ctor_set(v_reuseFailAlloc_54_, 1, v___x_51_);
v___x_53_ = v_reuseFailAlloc_54_;
goto v_reusejp_52_;
}
v_reusejp_52_:
{
return v___x_53_;
}
}
else
{
lean_object* v_k_x27_55_; uint8_t v___x_56_; 
v_k_x27_55_ = lean_array_fget_borrowed(v_ks_43_, v_x_40_);
v___x_56_ = l_Lean_instBEqMVarId_beq(v_x_41_, v_k_x27_55_);
if (v___x_56_ == 0)
{
lean_object* v___x_58_; 
if (v_isShared_47_ == 0)
{
v___x_58_ = v___x_46_;
goto v_reusejp_57_;
}
else
{
lean_object* v_reuseFailAlloc_62_; 
v_reuseFailAlloc_62_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_62_, 0, v_ks_43_);
lean_ctor_set(v_reuseFailAlloc_62_, 1, v_vs_44_);
v___x_58_ = v_reuseFailAlloc_62_;
goto v_reusejp_57_;
}
v_reusejp_57_:
{
lean_object* v___x_59_; lean_object* v___x_60_; 
v___x_59_ = lean_unsigned_to_nat(1u);
v___x_60_ = lean_nat_add(v_x_40_, v___x_59_);
lean_dec(v_x_40_);
v_x_39_ = v___x_58_;
v_x_40_ = v___x_60_;
goto _start;
}
}
else
{
lean_object* v___x_63_; lean_object* v___x_64_; lean_object* v___x_66_; 
v___x_63_ = lean_array_fset(v_ks_43_, v_x_40_, v_x_41_);
v___x_64_ = lean_array_fset(v_vs_44_, v_x_40_, v_x_42_);
lean_dec(v_x_40_);
if (v_isShared_47_ == 0)
{
lean_ctor_set(v___x_46_, 1, v___x_64_);
lean_ctor_set(v___x_46_, 0, v___x_63_);
v___x_66_ = v___x_46_;
goto v_reusejp_65_;
}
else
{
lean_object* v_reuseFailAlloc_67_; 
v_reuseFailAlloc_67_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_67_, 0, v___x_63_);
lean_ctor_set(v_reuseFailAlloc_67_, 1, v___x_64_);
v___x_66_ = v_reuseFailAlloc_67_;
goto v_reusejp_65_;
}
v_reusejp_65_:
{
return v___x_66_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_replaceTargetEq_spec__0_spec__0_spec__2_spec__3___redArg(lean_object* v_n_69_, lean_object* v_k_70_, lean_object* v_v_71_){
_start:
{
lean_object* v___x_72_; lean_object* v___x_73_; 
v___x_72_ = lean_unsigned_to_nat(0u);
v___x_73_ = l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_replaceTargetEq_spec__0_spec__0_spec__2_spec__3_spec__4___redArg(v_n_69_, v___x_72_, v_k_70_, v_v_71_);
return v___x_73_;
}
}
static lean_object* _init_l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_replaceTargetEq_spec__0_spec__0_spec__2___redArg___closed__0(void){
_start:
{
lean_object* v___x_74_; 
v___x_74_ = l_Lean_PersistentHashMap_mkEmptyEntries___redArg();
return v___x_74_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_replaceTargetEq_spec__0_spec__0_spec__2___redArg(lean_object* v_x_75_, size_t v_x_76_, size_t v_x_77_, lean_object* v_x_78_, lean_object* v_x_79_){
_start:
{
if (lean_ptr_tag(v_x_75_) == 0)
{
lean_object* v_es_80_; size_t v___x_81_; size_t v___x_82_; lean_object* v_j_83_; lean_object* v___x_84_; uint8_t v___x_85_; 
v_es_80_ = lean_ctor_get(v_x_75_, 0);
v___x_81_ = ((size_t)31ULL);
v___x_82_ = lean_usize_land(v_x_76_, v___x_81_);
v_j_83_ = lean_usize_to_nat(v___x_82_);
v___x_84_ = lean_array_get_size(v_es_80_);
v___x_85_ = lean_nat_dec_lt(v_j_83_, v___x_84_);
if (v___x_85_ == 0)
{
lean_dec(v_j_83_);
lean_dec(v_x_79_);
lean_dec(v_x_78_);
return v_x_75_;
}
else
{
lean_object* v___x_87_; uint8_t v_isShared_88_; uint8_t v_isSharedCheck_125_; 
lean_inc_ref(v_es_80_);
v_isSharedCheck_125_ = !lean_is_exclusive(v_x_75_);
if (v_isSharedCheck_125_ == 0)
{
lean_object* v_unused_126_; 
v_unused_126_ = lean_ctor_get(v_x_75_, 0);
lean_dec(v_unused_126_);
v___x_87_ = v_x_75_;
v_isShared_88_ = v_isSharedCheck_125_;
goto v_resetjp_86_;
}
else
{
lean_dec(v_x_75_);
v___x_87_ = lean_box(0);
v_isShared_88_ = v_isSharedCheck_125_;
goto v_resetjp_86_;
}
v_resetjp_86_:
{
lean_object* v_xs_89_; lean_object* v_v_90_; lean_object* v___x_91_; lean_object* v_xs_x27_92_; lean_object* v___y_94_; 
v_xs_89_ = lean_ensure_exclusive_array(v_es_80_);
v_v_90_ = lean_array_fget_borrowed(v_xs_89_, v_j_83_);
v___x_91_ = lean_box(0);
v_xs_x27_92_ = lean_array_fset_exclusive_no_dec(v_xs_89_, v_j_83_, v___x_91_);
switch(lean_obj_tag(v_v_90_))
{
case 0:
{
lean_object* v_key_99_; lean_object* v_val_100_; lean_object* v___x_102_; uint8_t v_isShared_103_; uint8_t v_isSharedCheck_110_; 
v_key_99_ = lean_ctor_get(v_v_90_, 0);
v_val_100_ = lean_ctor_get(v_v_90_, 1);
v_isSharedCheck_110_ = !lean_is_exclusive(v_v_90_);
if (v_isSharedCheck_110_ == 0)
{
v___x_102_ = v_v_90_;
v_isShared_103_ = v_isSharedCheck_110_;
goto v_resetjp_101_;
}
else
{
lean_inc(v_val_100_);
lean_inc(v_key_99_);
lean_dec(v_v_90_);
v___x_102_ = lean_box(0);
v_isShared_103_ = v_isSharedCheck_110_;
goto v_resetjp_101_;
}
v_resetjp_101_:
{
uint8_t v___x_104_; 
v___x_104_ = l_Lean_instBEqMVarId_beq(v_x_78_, v_key_99_);
if (v___x_104_ == 0)
{
lean_object* v___x_105_; lean_object* v___x_106_; 
lean_del_object(v___x_102_);
v___x_105_ = l_Lean_PersistentHashMap_mkCollisionNode___redArg(v_key_99_, v_val_100_, v_x_78_, v_x_79_);
v___x_106_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_106_, 0, v___x_105_);
v___y_94_ = v___x_106_;
goto v___jp_93_;
}
else
{
lean_object* v___x_108_; 
lean_dec(v_val_100_);
lean_dec(v_key_99_);
if (v_isShared_103_ == 0)
{
lean_ctor_set(v___x_102_, 1, v_x_79_);
lean_ctor_set(v___x_102_, 0, v_x_78_);
v___x_108_ = v___x_102_;
goto v_reusejp_107_;
}
else
{
lean_object* v_reuseFailAlloc_109_; 
v_reuseFailAlloc_109_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_109_, 0, v_x_78_);
lean_ctor_set(v_reuseFailAlloc_109_, 1, v_x_79_);
v___x_108_ = v_reuseFailAlloc_109_;
goto v_reusejp_107_;
}
v_reusejp_107_:
{
v___y_94_ = v___x_108_;
goto v___jp_93_;
}
}
}
}
case 1:
{
lean_object* v_node_111_; lean_object* v___x_113_; uint8_t v_isShared_114_; uint8_t v_isSharedCheck_123_; 
v_node_111_ = lean_ctor_get(v_v_90_, 0);
v_isSharedCheck_123_ = !lean_is_exclusive(v_v_90_);
if (v_isSharedCheck_123_ == 0)
{
v___x_113_ = v_v_90_;
v_isShared_114_ = v_isSharedCheck_123_;
goto v_resetjp_112_;
}
else
{
lean_inc(v_node_111_);
lean_dec(v_v_90_);
v___x_113_ = lean_box(0);
v_isShared_114_ = v_isSharedCheck_123_;
goto v_resetjp_112_;
}
v_resetjp_112_:
{
size_t v___x_115_; size_t v___x_116_; size_t v___x_117_; size_t v___x_118_; lean_object* v___x_119_; lean_object* v___x_121_; 
v___x_115_ = ((size_t)5ULL);
v___x_116_ = lean_usize_shift_right(v_x_76_, v___x_115_);
v___x_117_ = ((size_t)1ULL);
v___x_118_ = lean_usize_add(v_x_77_, v___x_117_);
v___x_119_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_replaceTargetEq_spec__0_spec__0_spec__2___redArg(v_node_111_, v___x_116_, v___x_118_, v_x_78_, v_x_79_);
if (v_isShared_114_ == 0)
{
lean_ctor_set(v___x_113_, 0, v___x_119_);
v___x_121_ = v___x_113_;
goto v_reusejp_120_;
}
else
{
lean_object* v_reuseFailAlloc_122_; 
v_reuseFailAlloc_122_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_122_, 0, v___x_119_);
v___x_121_ = v_reuseFailAlloc_122_;
goto v_reusejp_120_;
}
v_reusejp_120_:
{
v___y_94_ = v___x_121_;
goto v___jp_93_;
}
}
}
case 2:
{
lean_object* v___x_124_; 
v___x_124_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_124_, 0, v_x_78_);
lean_ctor_set(v___x_124_, 1, v_x_79_);
v___y_94_ = v___x_124_;
goto v___jp_93_;
}
default: LEAN_UNREACHABLE();
}
v___jp_93_:
{
lean_object* v___x_95_; lean_object* v___x_97_; 
v___x_95_ = lean_array_fset(v_xs_x27_92_, v_j_83_, v___y_94_);
lean_dec(v_j_83_);
if (v_isShared_88_ == 0)
{
lean_ctor_set(v___x_87_, 0, v___x_95_);
v___x_97_ = v___x_87_;
goto v_reusejp_96_;
}
else
{
lean_object* v_reuseFailAlloc_98_; 
v_reuseFailAlloc_98_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_98_, 0, v___x_95_);
v___x_97_ = v_reuseFailAlloc_98_;
goto v_reusejp_96_;
}
v_reusejp_96_:
{
return v___x_97_;
}
}
}
}
}
else
{
lean_object* v_ks_127_; lean_object* v_vs_128_; lean_object* v___x_130_; uint8_t v_isShared_131_; uint8_t v_isSharedCheck_146_; 
v_ks_127_ = lean_ctor_get(v_x_75_, 0);
v_vs_128_ = lean_ctor_get(v_x_75_, 1);
v_isSharedCheck_146_ = !lean_is_exclusive(v_x_75_);
if (v_isSharedCheck_146_ == 0)
{
v___x_130_ = v_x_75_;
v_isShared_131_ = v_isSharedCheck_146_;
goto v_resetjp_129_;
}
else
{
lean_inc(v_vs_128_);
lean_inc(v_ks_127_);
lean_dec(v_x_75_);
v___x_130_ = lean_box(0);
v_isShared_131_ = v_isSharedCheck_146_;
goto v_resetjp_129_;
}
v_resetjp_129_:
{
lean_object* v___x_133_; 
if (v_isShared_131_ == 0)
{
v___x_133_ = v___x_130_;
goto v_reusejp_132_;
}
else
{
lean_object* v_reuseFailAlloc_145_; 
v_reuseFailAlloc_145_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_145_, 0, v_ks_127_);
lean_ctor_set(v_reuseFailAlloc_145_, 1, v_vs_128_);
v___x_133_ = v_reuseFailAlloc_145_;
goto v_reusejp_132_;
}
v_reusejp_132_:
{
lean_object* v_newNode_134_; size_t v___x_135_; uint8_t v___x_136_; 
v_newNode_134_ = l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_replaceTargetEq_spec__0_spec__0_spec__2_spec__3___redArg(v___x_133_, v_x_78_, v_x_79_);
v___x_135_ = ((size_t)7ULL);
v___x_136_ = lean_usize_dec_le(v___x_135_, v_x_77_);
if (v___x_136_ == 0)
{
lean_object* v___x_137_; lean_object* v___x_138_; uint8_t v___x_139_; 
v___x_137_ = l_Lean_PersistentHashMap_getCollisionNodeSize___redArg(v_newNode_134_);
v___x_138_ = lean_unsigned_to_nat(4u);
v___x_139_ = lean_nat_dec_lt(v___x_137_, v___x_138_);
lean_dec(v___x_137_);
if (v___x_139_ == 0)
{
lean_object* v_ks_140_; lean_object* v_vs_141_; lean_object* v___x_142_; lean_object* v___x_143_; lean_object* v___x_144_; 
v_ks_140_ = lean_ctor_get(v_newNode_134_, 0);
lean_inc_ref(v_ks_140_);
v_vs_141_ = lean_ctor_get(v_newNode_134_, 1);
lean_inc_ref(v_vs_141_);
lean_dec_ref(v_newNode_134_);
v___x_142_ = lean_unsigned_to_nat(0u);
v___x_143_ = lean_obj_once(&l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_replaceTargetEq_spec__0_spec__0_spec__2___redArg___closed__0, &l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_replaceTargetEq_spec__0_spec__0_spec__2___redArg___closed__0_once, _init_l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_replaceTargetEq_spec__0_spec__0_spec__2___redArg___closed__0);
v___x_144_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_replaceTargetEq_spec__0_spec__0_spec__2_spec__4___redArg(v_x_77_, v_ks_140_, v_vs_141_, v___x_142_, v___x_143_);
lean_dec_ref(v_vs_141_);
lean_dec_ref(v_ks_140_);
return v___x_144_;
}
else
{
return v_newNode_134_;
}
}
else
{
return v_newNode_134_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_replaceTargetEq_spec__0_spec__0_spec__2_spec__4___redArg(size_t v_depth_147_, lean_object* v_keys_148_, lean_object* v_vals_149_, lean_object* v_i_150_, lean_object* v_entries_151_){
_start:
{
lean_object* v___x_152_; uint8_t v___x_153_; 
v___x_152_ = lean_array_get_size(v_keys_148_);
v___x_153_ = lean_nat_dec_lt(v_i_150_, v___x_152_);
if (v___x_153_ == 0)
{
lean_dec(v_i_150_);
return v_entries_151_;
}
else
{
lean_object* v_k_154_; lean_object* v_v_155_; uint64_t v___x_156_; size_t v_h_157_; size_t v___x_158_; lean_object* v___x_159_; size_t v___x_160_; size_t v___x_161_; size_t v___x_162_; size_t v_h_163_; lean_object* v___x_164_; lean_object* v___x_165_; 
v_k_154_ = lean_array_fget_borrowed(v_keys_148_, v_i_150_);
v_v_155_ = lean_array_fget_borrowed(v_vals_149_, v_i_150_);
v___x_156_ = l_Lean_instHashableMVarId_hash(v_k_154_);
v_h_157_ = lean_uint64_to_usize(v___x_156_);
v___x_158_ = ((size_t)5ULL);
v___x_159_ = lean_unsigned_to_nat(1u);
v___x_160_ = ((size_t)1ULL);
v___x_161_ = lean_usize_sub(v_depth_147_, v___x_160_);
v___x_162_ = lean_usize_mul(v___x_158_, v___x_161_);
v_h_163_ = lean_usize_shift_right(v_h_157_, v___x_162_);
v___x_164_ = lean_nat_add(v_i_150_, v___x_159_);
lean_dec(v_i_150_);
lean_inc(v_v_155_);
lean_inc(v_k_154_);
v___x_165_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_replaceTargetEq_spec__0_spec__0_spec__2___redArg(v_entries_151_, v_h_163_, v_depth_147_, v_k_154_, v_v_155_);
v_i_150_ = v___x_164_;
v_entries_151_ = v___x_165_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_replaceTargetEq_spec__0_spec__0_spec__2_spec__4___redArg___boxed(lean_object* v_depth_167_, lean_object* v_keys_168_, lean_object* v_vals_169_, lean_object* v_i_170_, lean_object* v_entries_171_){
_start:
{
size_t v_depth_boxed_172_; lean_object* v_res_173_; 
v_depth_boxed_172_ = lean_unbox_usize(v_depth_167_);
lean_dec(v_depth_167_);
v_res_173_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_replaceTargetEq_spec__0_spec__0_spec__2_spec__4___redArg(v_depth_boxed_172_, v_keys_168_, v_vals_169_, v_i_170_, v_entries_171_);
lean_dec_ref(v_vals_169_);
lean_dec_ref(v_keys_168_);
return v_res_173_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_replaceTargetEq_spec__0_spec__0_spec__2___redArg___boxed(lean_object* v_x_174_, lean_object* v_x_175_, lean_object* v_x_176_, lean_object* v_x_177_, lean_object* v_x_178_){
_start:
{
size_t v_x_1477__boxed_179_; size_t v_x_1478__boxed_180_; lean_object* v_res_181_; 
v_x_1477__boxed_179_ = lean_unbox_usize(v_x_175_);
lean_dec(v_x_175_);
v_x_1478__boxed_180_ = lean_unbox_usize(v_x_176_);
lean_dec(v_x_176_);
v_res_181_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_replaceTargetEq_spec__0_spec__0_spec__2___redArg(v_x_174_, v_x_1477__boxed_179_, v_x_1478__boxed_180_, v_x_177_, v_x_178_);
return v_res_181_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_replaceTargetEq_spec__0_spec__0___redArg(lean_object* v_x_182_, lean_object* v_x_183_, lean_object* v_x_184_){
_start:
{
uint64_t v___x_185_; size_t v___x_186_; size_t v___x_187_; lean_object* v___x_188_; 
v___x_185_ = l_Lean_instHashableMVarId_hash(v_x_183_);
v___x_186_ = lean_uint64_to_usize(v___x_185_);
v___x_187_ = ((size_t)1ULL);
v___x_188_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_replaceTargetEq_spec__0_spec__0_spec__2___redArg(v_x_182_, v___x_186_, v___x_187_, v_x_183_, v_x_184_);
return v___x_188_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_assign___at___00Lean_MVarId_replaceTargetEq_spec__0___redArg(lean_object* v_mvarId_189_, lean_object* v_val_190_, lean_object* v___y_191_){
_start:
{
lean_object* v___x_193_; lean_object* v_mctx_194_; lean_object* v_cache_195_; lean_object* v_zetaDeltaFVarIds_196_; lean_object* v_postponed_197_; lean_object* v_diag_198_; lean_object* v___x_200_; uint8_t v_isShared_201_; uint8_t v_isSharedCheck_227_; 
v___x_193_ = lean_st_ref_take(v___y_191_);
v_mctx_194_ = lean_ctor_get(v___x_193_, 0);
v_cache_195_ = lean_ctor_get(v___x_193_, 1);
v_zetaDeltaFVarIds_196_ = lean_ctor_get(v___x_193_, 2);
v_postponed_197_ = lean_ctor_get(v___x_193_, 3);
v_diag_198_ = lean_ctor_get(v___x_193_, 4);
v_isSharedCheck_227_ = !lean_is_exclusive(v___x_193_);
if (v_isSharedCheck_227_ == 0)
{
v___x_200_ = v___x_193_;
v_isShared_201_ = v_isSharedCheck_227_;
goto v_resetjp_199_;
}
else
{
lean_inc(v_diag_198_);
lean_inc(v_postponed_197_);
lean_inc(v_zetaDeltaFVarIds_196_);
lean_inc(v_cache_195_);
lean_inc(v_mctx_194_);
lean_dec(v___x_193_);
v___x_200_ = lean_box(0);
v_isShared_201_ = v_isSharedCheck_227_;
goto v_resetjp_199_;
}
v_resetjp_199_:
{
lean_object* v_depth_202_; lean_object* v_levelAssignDepth_203_; lean_object* v_lmvarCounter_204_; lean_object* v_mvarCounter_205_; lean_object* v_lDecls_206_; lean_object* v_decls_207_; lean_object* v_userNames_208_; lean_object* v_lAssignment_209_; lean_object* v_eAssignment_210_; lean_object* v_dAssignment_211_; lean_object* v_instanceTypedMVars_212_; lean_object* v___x_214_; uint8_t v_isShared_215_; uint8_t v_isSharedCheck_226_; 
v_depth_202_ = lean_ctor_get(v_mctx_194_, 0);
v_levelAssignDepth_203_ = lean_ctor_get(v_mctx_194_, 1);
v_lmvarCounter_204_ = lean_ctor_get(v_mctx_194_, 2);
v_mvarCounter_205_ = lean_ctor_get(v_mctx_194_, 3);
v_lDecls_206_ = lean_ctor_get(v_mctx_194_, 4);
v_decls_207_ = lean_ctor_get(v_mctx_194_, 5);
v_userNames_208_ = lean_ctor_get(v_mctx_194_, 6);
v_lAssignment_209_ = lean_ctor_get(v_mctx_194_, 7);
v_eAssignment_210_ = lean_ctor_get(v_mctx_194_, 8);
v_dAssignment_211_ = lean_ctor_get(v_mctx_194_, 9);
v_instanceTypedMVars_212_ = lean_ctor_get(v_mctx_194_, 10);
v_isSharedCheck_226_ = !lean_is_exclusive(v_mctx_194_);
if (v_isSharedCheck_226_ == 0)
{
v___x_214_ = v_mctx_194_;
v_isShared_215_ = v_isSharedCheck_226_;
goto v_resetjp_213_;
}
else
{
lean_inc(v_instanceTypedMVars_212_);
lean_inc(v_dAssignment_211_);
lean_inc(v_eAssignment_210_);
lean_inc(v_lAssignment_209_);
lean_inc(v_userNames_208_);
lean_inc(v_decls_207_);
lean_inc(v_lDecls_206_);
lean_inc(v_mvarCounter_205_);
lean_inc(v_lmvarCounter_204_);
lean_inc(v_levelAssignDepth_203_);
lean_inc(v_depth_202_);
lean_dec(v_mctx_194_);
v___x_214_ = lean_box(0);
v_isShared_215_ = v_isSharedCheck_226_;
goto v_resetjp_213_;
}
v_resetjp_213_:
{
lean_object* v___x_216_; lean_object* v___x_217_; lean_object* v___x_219_; 
v___x_216_ = lean_box(0);
v___x_217_ = l_Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_replaceTargetEq_spec__0_spec__0___redArg(v_eAssignment_210_, v_mvarId_189_, v_val_190_);
if (v_isShared_215_ == 0)
{
lean_ctor_set(v___x_214_, 8, v___x_217_);
v___x_219_ = v___x_214_;
goto v_reusejp_218_;
}
else
{
lean_object* v_reuseFailAlloc_225_; 
v_reuseFailAlloc_225_ = lean_alloc_ctor(0, 11, 0);
lean_ctor_set(v_reuseFailAlloc_225_, 0, v_depth_202_);
lean_ctor_set(v_reuseFailAlloc_225_, 1, v_levelAssignDepth_203_);
lean_ctor_set(v_reuseFailAlloc_225_, 2, v_lmvarCounter_204_);
lean_ctor_set(v_reuseFailAlloc_225_, 3, v_mvarCounter_205_);
lean_ctor_set(v_reuseFailAlloc_225_, 4, v_lDecls_206_);
lean_ctor_set(v_reuseFailAlloc_225_, 5, v_decls_207_);
lean_ctor_set(v_reuseFailAlloc_225_, 6, v_userNames_208_);
lean_ctor_set(v_reuseFailAlloc_225_, 7, v_lAssignment_209_);
lean_ctor_set(v_reuseFailAlloc_225_, 8, v___x_217_);
lean_ctor_set(v_reuseFailAlloc_225_, 9, v_dAssignment_211_);
lean_ctor_set(v_reuseFailAlloc_225_, 10, v_instanceTypedMVars_212_);
v___x_219_ = v_reuseFailAlloc_225_;
goto v_reusejp_218_;
}
v_reusejp_218_:
{
lean_object* v___x_221_; 
if (v_isShared_201_ == 0)
{
lean_ctor_set(v___x_200_, 0, v___x_219_);
v___x_221_ = v___x_200_;
goto v_reusejp_220_;
}
else
{
lean_object* v_reuseFailAlloc_224_; 
v_reuseFailAlloc_224_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_224_, 0, v___x_219_);
lean_ctor_set(v_reuseFailAlloc_224_, 1, v_cache_195_);
lean_ctor_set(v_reuseFailAlloc_224_, 2, v_zetaDeltaFVarIds_196_);
lean_ctor_set(v_reuseFailAlloc_224_, 3, v_postponed_197_);
lean_ctor_set(v_reuseFailAlloc_224_, 4, v_diag_198_);
v___x_221_ = v_reuseFailAlloc_224_;
goto v_reusejp_220_;
}
v_reusejp_220_:
{
lean_object* v___x_222_; uint8_t v_tag_223_; 
v___x_222_ = lean_st_ref_put(v___y_191_, v___x_221_);
v_tag_223_ = 0;
struct lean_results_1 _res = {v___x_216_, v_tag_223_};
return _res;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_assign___at___00Lean_MVarId_replaceTargetEq_spec__0___redArg___boxed(lean_object* v_mvarId_228_, lean_object* v_val_229_, lean_object* v___y_230_, lean_object* v___y_231_){
_start:
{
lean_object* v_res_232_; 
{
struct lean_results_1 _res = l_Lean_MVarId_assign___at___00Lean_MVarId_replaceTargetEq_spec__0___redArg(v_mvarId_228_, v_val_229_, v___y_230_);
v_res_232_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_232_, 0, _res.v0);
}
lean_dec(v___y_230_);
return v_res_232_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_replaceTargetEq___lam__0(lean_object* v_mvarId_238_, lean_object* v___x_239_, lean_object* v_targetNew_240_, lean_object* v_eqProof_241_, lean_object* v___y_242_, lean_object* v___y_243_, lean_object* v___y_244_, lean_object* v___y_245_){
_start:
{
lean_object* v___y_247_; uint8_t v___y_248_; 
lean_inc(v_mvarId_238_);
{
struct lean_results_1 _res = l_Lean_MVarId_checkNotAssigned(v_mvarId_238_, v___x_239_, v___y_242_, v___y_243_, v___y_244_, v___y_245_);
v___y_247_ = _res.v0;
v___y_248_ = _res.v1;
}
if (v___y_248_ == 0)
{
lean_object* v___y_249_; uint8_t v___y_250_; 
lean_dec(v___y_247_);
lean_inc(v_mvarId_238_);
{
struct lean_results_1 _res = l_Lean_MVarId_getTag(v_mvarId_238_, v___y_242_, v___y_243_, v___y_244_, v___y_245_);
v___y_249_ = _res.v0;
v___y_250_ = _res.v1;
}
if (v___y_250_ == 0)
{
lean_object* v___y_251_; uint8_t v___y_252_; 
lean_inc_ref(v_targetNew_240_);
{
struct lean_results_1 _res = l_Lean_Meta_mkFreshExprSyntheticOpaqueMVar(v_targetNew_240_, v___y_249_, v___y_242_, v___y_243_, v___y_244_, v___y_245_);
v___y_251_ = _res.v0;
v___y_252_ = _res.v1;
}
if (v___y_252_ == 0)
{
lean_object* v___y_253_; uint8_t v___y_254_; 
lean_inc(v_mvarId_238_);
{
struct lean_results_1 _res = l_Lean_MVarId_getType(v_mvarId_238_, v___y_242_, v___y_243_, v___y_244_, v___y_245_);
v___y_253_ = _res.v0;
v___y_254_ = _res.v1;
}
if (v___y_254_ == 0)
{
lean_object* v___y_255_; uint8_t v___y_256_; 
lean_inc(v___y_253_);
{
struct lean_results_1 _res = l_Lean_Meta_getLevel(v___y_253_, v___y_242_, v___y_243_, v___y_244_, v___y_245_);
v___y_255_ = _res.v0;
v___y_256_ = _res.v1;
}
if (v___y_256_ == 0)
{
lean_object* v___y_257_; uint8_t v___y_258_; 
lean_inc_ref(v_targetNew_240_);
lean_inc(v___y_253_);
{
struct lean_results_1 _res = l_Lean_Meta_mkEq(v___y_253_, v_targetNew_240_, v___y_242_, v___y_243_, v___y_244_, v___y_245_);
v___y_257_ = _res.v0;
v___y_258_ = _res.v1;
}
if (v___y_258_ == 0)
{
lean_object* v___x_259_; lean_object* v___x_260_; lean_object* v___x_261_; lean_object* v___x_262_; lean_object* v___x_263_; lean_object* v___x_264_; lean_object* v___x_265_; lean_object* v___x_266_; lean_object* v___x_267_; lean_object* v___x_268_; lean_object* v___x_269_; lean_object* v___x_270_; lean_object* v___y_271_; uint8_t v___y_272_; lean_object* v___x_273_; uint8_t v_tag_274_; 
v___x_259_ = l_Lean_Meta_mkExpectedPropHint(v_eqProof_241_, v___y_257_);
v___x_260_ = ((lean_object*)(l_Lean_MVarId_replaceTargetEq___lam__0___closed__2));
v___x_261_ = lean_box(0);
v___x_262_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_262_, 0, v___y_255_);
lean_ctor_set(v___x_262_, 1, v___x_261_);
v___x_263_ = l_Lean_mkConst(v___x_260_, v___x_262_);
v___x_264_ = lean_unsigned_to_nat(4u);
v___x_265_ = lean_mk_empty_array_with_capacity(v___x_264_);
v___x_266_ = lean_array_push(v___x_265_, v___y_253_);
v___x_267_ = lean_array_push(v___x_266_, v_targetNew_240_);
v___x_268_ = lean_array_push(v___x_267_, v___x_259_);
lean_inc(v___y_251_);
v___x_269_ = lean_array_push(v___x_268_, v___y_251_);
v___x_270_ = l_Lean_mkAppN(v___x_263_, v___x_269_);
lean_dec_ref(v___x_269_);
{
struct lean_results_1 _res = l_Lean_MVarId_assign___at___00Lean_MVarId_replaceTargetEq_spec__0___redArg(v_mvarId_238_, v___x_270_, v___y_243_);
v___y_271_ = _res.v0;
v___y_272_ = _res.v1;
}
lean_dec(v___y_271_);
v___x_273_ = l_Lean_Expr_mvarId_x21(v___y_251_);
lean_dec(v___y_251_);
v_tag_274_ = 0;
struct lean_results_1 _res = {v___x_273_, v_tag_274_};
return _res;
}
else
{
uint8_t v_tag_275_; 
lean_dec(v___y_255_);
lean_dec(v___y_253_);
lean_dec(v___y_251_);
lean_dec_ref(v_eqProof_241_);
lean_dec_ref(v_targetNew_240_);
lean_dec(v_mvarId_238_);
v_tag_275_ = 1;
struct lean_results_1 _res = {v___y_257_, v_tag_275_};
return _res;
}
}
else
{
uint8_t v_tag_276_; 
lean_dec(v___y_253_);
lean_dec(v___y_251_);
lean_dec_ref(v_eqProof_241_);
lean_dec_ref(v_targetNew_240_);
lean_dec(v_mvarId_238_);
v_tag_276_ = 1;
struct lean_results_1 _res = {v___y_255_, v_tag_276_};
return _res;
}
}
else
{
uint8_t v_tag_277_; 
lean_dec(v___y_251_);
lean_dec_ref(v_eqProof_241_);
lean_dec_ref(v_targetNew_240_);
lean_dec(v_mvarId_238_);
v_tag_277_ = 1;
struct lean_results_1 _res = {v___y_253_, v_tag_277_};
return _res;
}
}
else
{
uint8_t v_tag_278_; 
lean_dec_ref(v_eqProof_241_);
lean_dec_ref(v_targetNew_240_);
lean_dec(v_mvarId_238_);
v_tag_278_ = 1;
struct lean_results_1 _res = {v___y_251_, v_tag_278_};
return _res;
}
}
else
{
uint8_t v_tag_279_; 
lean_dec_ref(v_eqProof_241_);
lean_dec_ref(v_targetNew_240_);
lean_dec(v_mvarId_238_);
v_tag_279_ = 1;
struct lean_results_1 _res = {v___y_249_, v_tag_279_};
return _res;
}
}
else
{
uint8_t v_tag_280_; 
lean_dec_ref(v_eqProof_241_);
lean_dec_ref(v_targetNew_240_);
lean_dec(v_mvarId_238_);
v_tag_280_ = 1;
struct lean_results_1 _res = {v___y_247_, v_tag_280_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_replaceTargetEq___lam__0___boxed(lean_object* v_mvarId_281_, lean_object* v___x_282_, lean_object* v_targetNew_283_, lean_object* v_eqProof_284_, lean_object* v___y_285_, lean_object* v___y_286_, lean_object* v___y_287_, lean_object* v___y_288_, lean_object* v___y_289_){
_start:
{
lean_object* v_res_290_; 
{
struct lean_results_1 _res = l_Lean_MVarId_replaceTargetEq___lam__0(v_mvarId_281_, v___x_282_, v_targetNew_283_, v_eqProof_284_, v___y_285_, v___y_286_, v___y_287_, v___y_288_);
v_res_290_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_290_, 0, _res.v0);
}
lean_dec(v___y_288_);
lean_dec_ref(v___y_287_);
lean_dec(v___y_286_);
lean_dec_ref(v___y_285_);
return v_res_290_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_replaceTargetEq(lean_object* v_mvarId_294_, lean_object* v_targetNew_295_, lean_object* v_eqProof_296_, lean_object* v_a_297_, lean_object* v_a_298_, lean_object* v_a_299_, lean_object* v_a_300_){
_start:
{
lean_object* v___x_302_; lean_object* v___f_303_; 
v___x_302_ = ((lean_object*)(l_Lean_MVarId_replaceTargetEq___closed__1));
lean_inc(v_mvarId_294_);
v___f_303_ = lean_alloc_closure((void*)(l_Lean_MVarId_replaceTargetEq___lam__0___boxed), 9, 4);
lean_closure_set(v___f_303_, 0, v_mvarId_294_);
lean_closure_set(v___f_303_, 1, v___x_302_);
lean_closure_set(v___f_303_, 2, v_targetNew_295_);
lean_closure_set(v___f_303_, 3, v_eqProof_296_);
return l_Lean_MVarId_withContext___at___00Lean_MVarId_replaceTargetEq_spec__1___redArg(v_mvarId_294_, v___f_303_, v_a_297_, v_a_298_, v_a_299_, v_a_300_);
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_replaceTargetEq___boxed(lean_object* v_mvarId_306_, lean_object* v_targetNew_307_, lean_object* v_eqProof_308_, lean_object* v_a_309_, lean_object* v_a_310_, lean_object* v_a_311_, lean_object* v_a_312_, lean_object* v_a_313_){
_start:
{
lean_object* v_res_314_; 
{
struct lean_results_1 _res = l_Lean_MVarId_replaceTargetEq(v_mvarId_306_, v_targetNew_307_, v_eqProof_308_, v_a_309_, v_a_310_, v_a_311_, v_a_312_);
v_res_314_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_314_, 0, _res.v0);
}
lean_dec(v_a_312_);
lean_dec_ref(v_a_311_);
lean_dec(v_a_310_);
lean_dec_ref(v_a_309_);
return v_res_314_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_assign___at___00Lean_MVarId_replaceTargetEq_spec__0(lean_object* v_mvarId_315_, lean_object* v_val_316_, lean_object* v___y_317_, lean_object* v___y_318_, lean_object* v___y_319_, lean_object* v___y_320_){
_start:
{
return l_Lean_MVarId_assign___at___00Lean_MVarId_replaceTargetEq_spec__0___redArg(v_mvarId_315_, v_val_316_, v___y_318_);
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_assign___at___00Lean_MVarId_replaceTargetEq_spec__0___boxed(lean_object* v_mvarId_324_, lean_object* v_val_325_, lean_object* v___y_326_, lean_object* v___y_327_, lean_object* v___y_328_, lean_object* v___y_329_, lean_object* v___y_330_){
_start:
{
lean_object* v_res_331_; 
{
struct lean_results_1 _res = l_Lean_MVarId_assign___at___00Lean_MVarId_replaceTargetEq_spec__0(v_mvarId_324_, v_val_325_, v___y_326_, v___y_327_, v___y_328_, v___y_329_);
v_res_331_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_331_, 0, _res.v0);
}
lean_dec(v___y_329_);
lean_dec_ref(v___y_328_);
lean_dec(v___y_327_);
lean_dec_ref(v___y_326_);
return v_res_331_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_replaceTargetEq_spec__0_spec__0(lean_object* v_00_u03b2_332_, lean_object* v_x_333_, lean_object* v_x_334_, lean_object* v_x_335_){
_start:
{
lean_object* v___x_336_; 
v___x_336_ = l_Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_replaceTargetEq_spec__0_spec__0___redArg(v_x_333_, v_x_334_, v_x_335_);
return v___x_336_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_replaceTargetEq_spec__0_spec__0_spec__2(lean_object* v_00_u03b2_337_, lean_object* v_x_338_, size_t v_x_339_, size_t v_x_340_, lean_object* v_x_341_, lean_object* v_x_342_){
_start:
{
lean_object* v___x_343_; 
v___x_343_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_replaceTargetEq_spec__0_spec__0_spec__2___redArg(v_x_338_, v_x_339_, v_x_340_, v_x_341_, v_x_342_);
return v___x_343_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_replaceTargetEq_spec__0_spec__0_spec__2___boxed(lean_object* v_00_u03b2_344_, lean_object* v_x_345_, lean_object* v_x_346_, lean_object* v_x_347_, lean_object* v_x_348_, lean_object* v_x_349_){
_start:
{
size_t v_x_1863__boxed_350_; size_t v_x_1864__boxed_351_; lean_object* v_res_352_; 
v_x_1863__boxed_350_ = lean_unbox_usize(v_x_346_);
lean_dec(v_x_346_);
v_x_1864__boxed_351_ = lean_unbox_usize(v_x_347_);
lean_dec(v_x_347_);
v_res_352_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_replaceTargetEq_spec__0_spec__0_spec__2(v_00_u03b2_344_, v_x_345_, v_x_1863__boxed_350_, v_x_1864__boxed_351_, v_x_348_, v_x_349_);
return v_res_352_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_replaceTargetEq_spec__0_spec__0_spec__2_spec__3(lean_object* v_00_u03b2_353_, lean_object* v_n_354_, lean_object* v_k_355_, lean_object* v_v_356_){
_start:
{
lean_object* v___x_357_; 
v___x_357_ = l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_replaceTargetEq_spec__0_spec__0_spec__2_spec__3___redArg(v_n_354_, v_k_355_, v_v_356_);
return v___x_357_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_replaceTargetEq_spec__0_spec__0_spec__2_spec__4(lean_object* v_00_u03b2_358_, size_t v_depth_359_, lean_object* v_keys_360_, lean_object* v_vals_361_, lean_object* v_heq_362_, lean_object* v_i_363_, lean_object* v_entries_364_){
_start:
{
lean_object* v___x_365_; 
v___x_365_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_replaceTargetEq_spec__0_spec__0_spec__2_spec__4___redArg(v_depth_359_, v_keys_360_, v_vals_361_, v_i_363_, v_entries_364_);
return v___x_365_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_replaceTargetEq_spec__0_spec__0_spec__2_spec__4___boxed(lean_object* v_00_u03b2_366_, lean_object* v_depth_367_, lean_object* v_keys_368_, lean_object* v_vals_369_, lean_object* v_heq_370_, lean_object* v_i_371_, lean_object* v_entries_372_){
_start:
{
size_t v_depth_boxed_373_; lean_object* v_res_374_; 
v_depth_boxed_373_ = lean_unbox_usize(v_depth_367_);
lean_dec(v_depth_367_);
v_res_374_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_replaceTargetEq_spec__0_spec__0_spec__2_spec__4(v_00_u03b2_366_, v_depth_boxed_373_, v_keys_368_, v_vals_369_, v_heq_370_, v_i_371_, v_entries_372_);
lean_dec_ref(v_vals_369_);
lean_dec_ref(v_keys_368_);
return v_res_374_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_replaceTargetEq_spec__0_spec__0_spec__2_spec__3_spec__4(lean_object* v_00_u03b2_375_, lean_object* v_x_376_, lean_object* v_x_377_, lean_object* v_x_378_, lean_object* v_x_379_){
_start:
{
lean_object* v___x_380_; 
v___x_380_ = l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_replaceTargetEq_spec__0_spec__0_spec__2_spec__3_spec__4___redArg(v_x_376_, v_x_377_, v_x_378_, v_x_379_);
return v___x_380_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_instantiateMVars___at___00Lean_MVarId_replaceTargetDefEq_spec__0___redArg(lean_object* v_e_381_, lean_object* v___y_382_){
_start:
{
uint8_t v___x_384_; 
v___x_384_ = l_Lean_Expr_hasMVar(v_e_381_);
if (v___x_384_ == 0)
{
uint8_t v_tag_385_; 
v_tag_385_ = 0;
struct lean_results_1 _res = {v_e_381_, v_tag_385_};
return _res;
}
else
{
lean_object* v___x_386_; lean_object* v_mctx_387_; lean_object* v___x_388_; lean_object* v_fst_389_; lean_object* v_snd_390_; lean_object* v___x_391_; lean_object* v_cache_392_; lean_object* v_zetaDeltaFVarIds_393_; lean_object* v_postponed_394_; lean_object* v_diag_395_; lean_object* v___x_397_; uint8_t v_isShared_398_; uint8_t v_isSharedCheck_404_; 
v___x_386_ = lean_st_ref_get(v___y_382_);
v_mctx_387_ = lean_ctor_get(v___x_386_, 0);
lean_inc_ref(v_mctx_387_);
lean_dec(v___x_386_);
v___x_388_ = l_Lean_instantiateExprMVars___at___00Lean_instantiateMVarsCore_spec__0(v_e_381_, v_mctx_387_);
v_fst_389_ = lean_ctor_get(v___x_388_, 0);
lean_inc(v_fst_389_);
v_snd_390_ = lean_ctor_get(v___x_388_, 1);
lean_inc(v_snd_390_);
lean_dec_ref(v___x_388_);
v___x_391_ = lean_st_ref_take(v___y_382_);
v_cache_392_ = lean_ctor_get(v___x_391_, 1);
v_zetaDeltaFVarIds_393_ = lean_ctor_get(v___x_391_, 2);
v_postponed_394_ = lean_ctor_get(v___x_391_, 3);
v_diag_395_ = lean_ctor_get(v___x_391_, 4);
v_isSharedCheck_404_ = !lean_is_exclusive(v___x_391_);
if (v_isSharedCheck_404_ == 0)
{
lean_object* v_unused_405_; 
v_unused_405_ = lean_ctor_get(v___x_391_, 0);
lean_dec(v_unused_405_);
v___x_397_ = v___x_391_;
v_isShared_398_ = v_isSharedCheck_404_;
goto v_resetjp_396_;
}
else
{
lean_inc(v_diag_395_);
lean_inc(v_postponed_394_);
lean_inc(v_zetaDeltaFVarIds_393_);
lean_inc(v_cache_392_);
lean_dec(v___x_391_);
v___x_397_ = lean_box(0);
v_isShared_398_ = v_isSharedCheck_404_;
goto v_resetjp_396_;
}
v_resetjp_396_:
{
lean_object* v___x_400_; 
if (v_isShared_398_ == 0)
{
lean_ctor_set(v___x_397_, 0, v_snd_390_);
v___x_400_ = v___x_397_;
goto v_reusejp_399_;
}
else
{
lean_object* v_reuseFailAlloc_403_; 
v_reuseFailAlloc_403_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_403_, 0, v_snd_390_);
lean_ctor_set(v_reuseFailAlloc_403_, 1, v_cache_392_);
lean_ctor_set(v_reuseFailAlloc_403_, 2, v_zetaDeltaFVarIds_393_);
lean_ctor_set(v_reuseFailAlloc_403_, 3, v_postponed_394_);
lean_ctor_set(v_reuseFailAlloc_403_, 4, v_diag_395_);
v___x_400_ = v_reuseFailAlloc_403_;
goto v_reusejp_399_;
}
v_reusejp_399_:
{
lean_object* v___x_401_; uint8_t v_tag_402_; 
v___x_401_ = lean_st_ref_put(v___y_382_, v___x_400_);
v_tag_402_ = 0;
struct lean_results_1 _res = {v_fst_389_, v_tag_402_};
return _res;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00Lean_MVarId_replaceTargetDefEq_spec__0___redArg___boxed(lean_object* v_e_406_, lean_object* v___y_407_, lean_object* v___y_408_){
_start:
{
lean_object* v_res_409_; 
{
struct lean_results_1 _res = l_Lean_instantiateMVars___at___00Lean_MVarId_replaceTargetDefEq_spec__0___redArg(v_e_406_, v___y_407_);
v_res_409_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_409_, 0, _res.v0);
}
lean_dec(v___y_407_);
return v_res_409_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_instantiateMVars___at___00Lean_MVarId_replaceTargetDefEq_spec__0(lean_object* v_e_410_, lean_object* v___y_411_, lean_object* v___y_412_, lean_object* v___y_413_, lean_object* v___y_414_){
_start:
{
return l_Lean_instantiateMVars___at___00Lean_MVarId_replaceTargetDefEq_spec__0___redArg(v_e_410_, v___y_412_);
}
}
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00Lean_MVarId_replaceTargetDefEq_spec__0___boxed(lean_object* v_e_418_, lean_object* v___y_419_, lean_object* v___y_420_, lean_object* v___y_421_, lean_object* v___y_422_, lean_object* v___y_423_){
_start:
{
lean_object* v_res_424_; 
{
struct lean_results_1 _res = l_Lean_instantiateMVars___at___00Lean_MVarId_replaceTargetDefEq_spec__0(v_e_418_, v___y_419_, v___y_420_, v___y_421_, v___y_422_);
v_res_424_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_424_, 0, _res.v0);
}
lean_dec(v___y_422_);
lean_dec_ref(v___y_421_);
lean_dec(v___y_420_);
lean_dec_ref(v___y_419_);
return v_res_424_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_replaceTargetDefEq___lam__0(lean_object* v_mvarId_425_, lean_object* v___x_426_, lean_object* v_targetNew_427_, lean_object* v___y_428_, lean_object* v___y_429_, lean_object* v___y_430_, lean_object* v___y_431_){
_start:
{
lean_object* v___y_433_; uint8_t v___y_434_; 
lean_inc(v_mvarId_425_);
{
struct lean_results_1 _res = l_Lean_MVarId_checkNotAssigned(v_mvarId_425_, v___x_426_, v___y_428_, v___y_429_, v___y_430_, v___y_431_);
v___y_433_ = _res.v0;
v___y_434_ = _res.v1;
}
if (v___y_434_ == 0)
{
lean_object* v___y_435_; uint8_t v___y_436_; 
lean_dec(v___y_433_);
lean_inc(v_mvarId_425_);
{
struct lean_results_1 _res = l_Lean_MVarId_getType(v_mvarId_425_, v___y_428_, v___y_429_, v___y_430_, v___y_431_);
v___y_435_ = _res.v0;
v___y_436_ = _res.v1;
}
if (v___y_436_ == 0)
{
uint8_t v___x_437_; 
v___x_437_ = lean_expr_equal(v___y_435_, v_targetNew_427_);
if (v___x_437_ == 0)
{
lean_object* v___y_438_; uint8_t v___y_439_; lean_object* v___y_440_; uint8_t v___y_441_; uint8_t v___x_442_; 
{
struct lean_results_1 _res = l_Lean_instantiateMVars___at___00Lean_MVarId_replaceTargetDefEq_spec__0___redArg(v___y_435_, v___y_429_);
v___y_438_ = _res.v0;
v___y_439_ = _res.v1;
}
{
struct lean_results_1 _res = l_Lean_instantiateMVars___at___00Lean_MVarId_replaceTargetDefEq_spec__0___redArg(v_targetNew_427_, v___y_429_);
v___y_440_ = _res.v0;
v___y_441_ = _res.v1;
}
v___x_442_ = lean_expr_equal(v___y_438_, v___y_440_);
if (v___x_442_ == 0)
{
lean_object* v___y_443_; uint8_t v___y_444_; 
lean_inc(v_mvarId_425_);
{
struct lean_results_1 _res = l_Lean_MVarId_getTag(v_mvarId_425_, v___y_428_, v___y_429_, v___y_430_, v___y_431_);
v___y_443_ = _res.v0;
v___y_444_ = _res.v1;
}
if (v___y_444_ == 0)
{
lean_object* v___y_445_; uint8_t v___y_446_; 
{
struct lean_results_1 _res = l_Lean_Meta_mkFreshExprSyntheticOpaqueMVar(v___y_440_, v___y_443_, v___y_428_, v___y_429_, v___y_430_, v___y_431_);
v___y_445_ = _res.v0;
v___y_446_ = _res.v1;
}
if (v___y_446_ == 0)
{
lean_object* v___y_447_; uint8_t v___y_448_; 
lean_inc(v___y_445_);
{
struct lean_results_1 _res = l_Lean_Meta_mkExpectedTypeHint(v___y_445_, v___y_438_, v___y_428_, v___y_429_, v___y_430_, v___y_431_);
v___y_447_ = _res.v0;
v___y_448_ = _res.v1;
}
if (v___y_448_ == 0)
{
lean_object* v___y_449_; uint8_t v___y_450_; lean_object* v___x_451_; uint8_t v_tag_452_; 
{
struct lean_results_1 _res = l_Lean_MVarId_assign___at___00Lean_MVarId_replaceTargetEq_spec__0___redArg(v_mvarId_425_, v___y_447_, v___y_429_);
v___y_449_ = _res.v0;
v___y_450_ = _res.v1;
}
lean_dec(v___y_449_);
v___x_451_ = l_Lean_Expr_mvarId_x21(v___y_445_);
lean_dec(v___y_445_);
v_tag_452_ = 0;
struct lean_results_1 _res = {v___x_451_, v_tag_452_};
return _res;
}
else
{
uint8_t v_tag_453_; 
lean_dec(v___y_445_);
lean_dec(v_mvarId_425_);
v_tag_453_ = 1;
struct lean_results_1 _res = {v___y_447_, v_tag_453_};
return _res;
}
}
else
{
uint8_t v_tag_454_; 
lean_dec(v___y_438_);
lean_dec(v_mvarId_425_);
v_tag_454_ = 1;
struct lean_results_1 _res = {v___y_445_, v_tag_454_};
return _res;
}
}
else
{
uint8_t v_tag_455_; 
lean_dec(v___y_440_);
lean_dec(v___y_438_);
lean_dec(v_mvarId_425_);
v_tag_455_ = 1;
struct lean_results_1 _res = {v___y_443_, v_tag_455_};
return _res;
}
}
else
{
lean_object* v___y_456_; uint8_t v___y_457_; 
lean_dec(v___y_440_);
lean_inc(v_mvarId_425_);
{
struct lean_results_1 _res = l_Lean_MVarId_setType___redArg(v_mvarId_425_, v___y_438_, v___y_429_);
v___y_456_ = _res.v0;
v___y_457_ = _res.v1;
}
if (v___y_457_ == 0)
{
uint8_t v_tag_458_; 
lean_dec(v___y_456_);
v_tag_458_ = 0;
struct lean_results_1 _res = {v_mvarId_425_, v_tag_458_};
return _res;
}
else
{
uint8_t v_tag_459_; 
lean_dec(v_mvarId_425_);
v_tag_459_ = 1;
struct lean_results_1 _res = {v___y_456_, v_tag_459_};
return _res;
}
}
}
else
{
uint8_t v_tag_460_; 
lean_dec(v___y_435_);
lean_dec_ref(v_targetNew_427_);
v_tag_460_ = 0;
struct lean_results_1 _res = {v_mvarId_425_, v_tag_460_};
return _res;
}
}
else
{
uint8_t v_tag_461_; 
lean_dec_ref(v_targetNew_427_);
lean_dec(v_mvarId_425_);
v_tag_461_ = 1;
struct lean_results_1 _res = {v___y_435_, v_tag_461_};
return _res;
}
}
else
{
uint8_t v_tag_462_; 
lean_dec_ref(v_targetNew_427_);
lean_dec(v_mvarId_425_);
v_tag_462_ = 1;
struct lean_results_1 _res = {v___y_433_, v_tag_462_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_replaceTargetDefEq___lam__0___boxed(lean_object* v_mvarId_463_, lean_object* v___x_464_, lean_object* v_targetNew_465_, lean_object* v___y_466_, lean_object* v___y_467_, lean_object* v___y_468_, lean_object* v___y_469_, lean_object* v___y_470_){
_start:
{
lean_object* v_res_471_; 
{
struct lean_results_1 _res = l_Lean_MVarId_replaceTargetDefEq___lam__0(v_mvarId_463_, v___x_464_, v_targetNew_465_, v___y_466_, v___y_467_, v___y_468_, v___y_469_);
v_res_471_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_471_, 0, _res.v0);
}
lean_dec(v___y_469_);
lean_dec_ref(v___y_468_);
lean_dec(v___y_467_);
lean_dec_ref(v___y_466_);
return v_res_471_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_replaceTargetDefEq(lean_object* v_mvarId_475_, lean_object* v_targetNew_476_, lean_object* v_a_477_, lean_object* v_a_478_, lean_object* v_a_479_, lean_object* v_a_480_){
_start:
{
lean_object* v___x_482_; lean_object* v___f_483_; 
v___x_482_ = ((lean_object*)(l_Lean_MVarId_replaceTargetDefEq___closed__1));
lean_inc(v_mvarId_475_);
v___f_483_ = lean_alloc_closure((void*)(l_Lean_MVarId_replaceTargetDefEq___lam__0___boxed), 8, 3);
lean_closure_set(v___f_483_, 0, v_mvarId_475_);
lean_closure_set(v___f_483_, 1, v___x_482_);
lean_closure_set(v___f_483_, 2, v_targetNew_476_);
return l_Lean_MVarId_withContext___at___00Lean_MVarId_replaceTargetEq_spec__1___redArg(v_mvarId_475_, v___f_483_, v_a_477_, v_a_478_, v_a_479_, v_a_480_);
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_replaceTargetDefEq___boxed(lean_object* v_mvarId_486_, lean_object* v_targetNew_487_, lean_object* v_a_488_, lean_object* v_a_489_, lean_object* v_a_490_, lean_object* v_a_491_, lean_object* v_a_492_){
_start:
{
lean_object* v_res_493_; 
{
struct lean_results_1 _res = l_Lean_MVarId_replaceTargetDefEq(v_mvarId_486_, v_targetNew_487_, v_a_488_, v_a_489_, v_a_490_, v_a_491_);
v_res_493_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_493_, 0, _res.v0);
}
lean_dec(v_a_491_);
lean_dec_ref(v_a_490_);
lean_dec(v_a_489_);
lean_dec_ref(v_a_488_);
return v_res_493_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_replace___lam__0(lean_object* v_mvarId_494_, lean_object* v_fvarId_495_, lean_object* v_val_496_, lean_object* v_userName_x3f_497_, lean_object* v_type_x3f_498_, lean_object* v___y_499_, lean_object* v___y_500_, lean_object* v___y_501_, lean_object* v___y_502_){
_start:
{
lean_object* v___y_505_; lean_object* v_a_506_; lean_object* v_a_524_; 
if (!lean_is_scalar(v_type_x3f_498_))
{
lean_object* v_val_534_; 
v_val_534_ = lean_ctor_get(v_type_x3f_498_, 0);
lean_inc(v_val_534_);
lean_dec_ref_known(v_type_x3f_498_, 1);
v_a_524_ = v_val_534_;
goto v___jp_523_;
}
else
{
lean_object* v___x_530_; 
lean_inc_ref(v_val_496_);
v___x_530_ = lean_infer_type(v_val_496_, v___y_499_, v___y_500_, v___y_501_, v___y_502_);
if (lean_ptr_tag(v___x_530_) == 0)
{
lean_object* v_a_531_; 
v_a_531_ = lean_ctor_get(v___x_530_, 0);
lean_inc(v_a_531_);
lean_dec_ref_known(v___x_530_, 1);
v_a_524_ = v_a_531_;
goto v___jp_523_;
}
else
{
lean_object* v_a_532_; uint8_t v_tag_533_; 
lean_dec(v_userName_x3f_497_);
lean_dec_ref(v_val_496_);
lean_dec(v_fvarId_495_);
lean_dec(v_mvarId_494_);
v_a_532_ = lean_ctor_get(v___x_530_, 0);
lean_inc(v_a_532_);
lean_dec_ref_known(v___x_530_, 1);
v_tag_533_ = 1;
struct lean_results_1 _res = {v_a_532_, v_tag_533_};
return _res;
}
}
v___jp_504_:
{
lean_object* v___y_507_; uint8_t v___y_508_; 
lean_inc(v_fvarId_495_);
{
struct lean_results_1 _res = l_Lean_MVarId_assertAfter_x27(v_mvarId_494_, v_fvarId_495_, v_a_506_, v___y_505_, v_val_496_, v___y_499_, v___y_500_, v___y_501_, v___y_502_);
v___y_507_ = _res.v0;
v___y_508_ = _res.v1;
}
if (v___y_508_ == 0)
{
lean_object* v_fvarId_509_; lean_object* v_mvarId_510_; lean_object* v_subst_511_; lean_object* v___x_513_; uint8_t v_isShared_514_; uint8_t v_isSharedCheck_522_; 
v_fvarId_509_ = lean_ctor_get(v___y_507_, 0);
v_mvarId_510_ = lean_ctor_get(v___y_507_, 1);
v_subst_511_ = lean_ctor_get(v___y_507_, 2);
v_isSharedCheck_522_ = !lean_is_exclusive(v___y_507_);
if (v_isSharedCheck_522_ == 0)
{
v___x_513_ = v___y_507_;
v_isShared_514_ = v_isSharedCheck_522_;
goto v_resetjp_512_;
}
else
{
lean_inc(v_subst_511_);
lean_inc(v_mvarId_510_);
lean_inc(v_fvarId_509_);
lean_dec(v___y_507_);
v___x_513_ = lean_box(0);
v_isShared_514_ = v_isSharedCheck_522_;
goto v_resetjp_512_;
}
v_resetjp_512_:
{
lean_object* v___y_515_; uint8_t v___y_516_; 
{
struct lean_results_1 _res = l_Lean_MVarId_tryClear(v_mvarId_510_, v_fvarId_495_, v___y_499_, v___y_500_, v___y_501_, v___y_502_);
v___y_515_ = _res.v0;
v___y_516_ = _res.v1;
}
if (v___y_516_ == 0)
{
lean_object* v___x_518_; 
if (v_isShared_514_ == 0)
{
lean_ctor_set(v___x_513_, 1, v___y_515_);
v___x_518_ = v___x_513_;
goto v_reusejp_517_;
}
else
{
lean_object* v_reuseFailAlloc_520_; 
v_reuseFailAlloc_520_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_520_, 0, v_fvarId_509_);
lean_ctor_set(v_reuseFailAlloc_520_, 1, v___y_515_);
lean_ctor_set(v_reuseFailAlloc_520_, 2, v_subst_511_);
v___x_518_ = v_reuseFailAlloc_520_;
goto v_reusejp_517_;
}
v_reusejp_517_:
{
uint8_t v_tag_519_; 
v_tag_519_ = 0;
struct lean_results_1 _res = {v___x_518_, v_tag_519_};
return _res;
}
}
else
{
uint8_t v_tag_521_; 
lean_del_object(v___x_513_);
lean_dec(v_subst_511_);
lean_dec(v_fvarId_509_);
v_tag_521_ = 1;
struct lean_results_1 _res = {v___y_515_, v_tag_521_};
return _res;
}
}
}
else
{
lean_dec(v_fvarId_495_);
struct lean_results_1 _res = {v___y_507_, v___y_508_};
return _res;
}
}
v___jp_523_:
{
if (!lean_is_scalar(v_userName_x3f_497_))
{
lean_object* v_val_529_; 
v_val_529_ = lean_ctor_get(v_userName_x3f_497_, 0);
lean_inc(v_val_529_);
lean_dec_ref_known(v_userName_x3f_497_, 1);
v___y_505_ = v_a_524_;
v_a_506_ = v_val_529_;
goto v___jp_504_;
}
else
{
lean_object* v___y_525_; uint8_t v___y_526_; 
lean_inc(v_fvarId_495_);
{
struct lean_results_1 _res = l_Lean_FVarId_getDecl___redArg(v_fvarId_495_, v___y_499_, v___y_501_, v___y_502_);
v___y_525_ = _res.v0;
v___y_526_ = _res.v1;
}
if (v___y_526_ == 0)
{
lean_object* v___x_527_; 
v___x_527_ = l_Lean_LocalDecl_userName(v___y_525_);
lean_dec(v___y_525_);
v___y_505_ = v_a_524_;
v_a_506_ = v___x_527_;
goto v___jp_504_;
}
else
{
uint8_t v_tag_528_; 
lean_dec_ref(v_a_524_);
lean_dec_ref(v_val_496_);
lean_dec(v_fvarId_495_);
lean_dec(v_mvarId_494_);
v_tag_528_ = 1;
struct lean_results_1 _res = {v___y_525_, v_tag_528_};
return _res;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_replace___lam__0___boxed(lean_object* v_mvarId_535_, lean_object* v_fvarId_536_, lean_object* v_val_537_, lean_object* v_userName_x3f_538_, lean_object* v_type_x3f_539_, lean_object* v___y_540_, lean_object* v___y_541_, lean_object* v___y_542_, lean_object* v___y_543_, lean_object* v___y_544_){
_start:
{
lean_object* v_res_545_; 
{
struct lean_results_1 _res = l_Lean_MVarId_replace___lam__0(v_mvarId_535_, v_fvarId_536_, v_val_537_, v_userName_x3f_538_, v_type_x3f_539_, v___y_540_, v___y_541_, v___y_542_, v___y_543_);
v_res_545_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_545_, 0, _res.v0);
}
lean_dec(v___y_543_);
lean_dec_ref(v___y_542_);
lean_dec(v___y_541_);
lean_dec_ref(v___y_540_);
return v_res_545_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_replace(lean_object* v_mvarId_546_, lean_object* v_fvarId_547_, lean_object* v_val_548_, lean_object* v_type_x3f_549_, lean_object* v_userName_x3f_550_, lean_object* v_a_551_, lean_object* v_a_552_, lean_object* v_a_553_, lean_object* v_a_554_){
_start:
{
lean_object* v___f_556_; 
lean_inc(v_mvarId_546_);
v___f_556_ = lean_alloc_closure((void*)(l_Lean_MVarId_replace___lam__0___boxed), 10, 5);
lean_closure_set(v___f_556_, 0, v_mvarId_546_);
lean_closure_set(v___f_556_, 1, v_fvarId_547_);
lean_closure_set(v___f_556_, 2, v_val_548_);
lean_closure_set(v___f_556_, 3, v_userName_x3f_550_);
lean_closure_set(v___f_556_, 4, v_type_x3f_549_);
return l_Lean_MVarId_withContext___at___00Lean_MVarId_replaceTargetEq_spec__1___redArg(v_mvarId_546_, v___f_556_, v_a_551_, v_a_552_, v_a_553_, v_a_554_);
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_replace___boxed(lean_object* v_mvarId_559_, lean_object* v_fvarId_560_, lean_object* v_val_561_, lean_object* v_type_x3f_562_, lean_object* v_userName_x3f_563_, lean_object* v_a_564_, lean_object* v_a_565_, lean_object* v_a_566_, lean_object* v_a_567_, lean_object* v_a_568_){
_start:
{
lean_object* v_res_569_; 
{
struct lean_results_1 _res = l_Lean_MVarId_replace(v_mvarId_559_, v_fvarId_560_, v_val_561_, v_type_x3f_562_, v_userName_x3f_563_, v_a_564_, v_a_565_, v_a_566_, v_a_567_);
v_res_569_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_569_, 0, _res.v0);
}
lean_dec(v_a_567_);
lean_dec_ref(v_a_566_);
lean_dec(v_a_565_);
lean_dec_ref(v_a_564_);
return v_res_569_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_replaceLocalDecl___lam__0(lean_object* v_eqProof_570_, lean_object* v___x_571_, lean_object* v_typeNew_572_, lean_object* v_mvarId_573_, lean_object* v_fvarId_574_, lean_object* v___y_575_, lean_object* v___y_576_, lean_object* v___y_577_, lean_object* v___y_578_){
_start:
{
lean_object* v___y_580_; uint8_t v___y_581_; 
{
struct lean_results_1 _res = l_Lean_Meta_mkEqMP(v_eqProof_570_, v___x_571_, v___y_575_, v___y_576_, v___y_577_, v___y_578_);
v___y_580_ = _res.v0;
v___y_581_ = _res.v1;
}
if (v___y_581_ == 0)
{
lean_object* v___x_582_; lean_object* v___x_583_; 
v___x_582_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_582_, 0, v_typeNew_572_);
v___x_583_ = lean_box(0);
return l_Lean_MVarId_replace(v_mvarId_573_, v_fvarId_574_, v___y_580_, v___x_582_, v___x_583_, v___y_575_, v___y_576_, v___y_577_, v___y_578_);
}
else
{
uint8_t v_tag_586_; 
lean_dec(v_fvarId_574_);
lean_dec(v_mvarId_573_);
lean_dec_ref(v_typeNew_572_);
v_tag_586_ = 1;
struct lean_results_1 _res = {v___y_580_, v_tag_586_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_replaceLocalDecl___lam__0___boxed(lean_object* v_eqProof_587_, lean_object* v___x_588_, lean_object* v_typeNew_589_, lean_object* v_mvarId_590_, lean_object* v_fvarId_591_, lean_object* v___y_592_, lean_object* v___y_593_, lean_object* v___y_594_, lean_object* v___y_595_, lean_object* v___y_596_){
_start:
{
lean_object* v_res_597_; 
{
struct lean_results_1 _res = l_Lean_MVarId_replaceLocalDecl___lam__0(v_eqProof_587_, v___x_588_, v_typeNew_589_, v_mvarId_590_, v_fvarId_591_, v___y_592_, v___y_593_, v___y_594_, v___y_595_);
v_res_597_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_597_, 0, _res.v0);
}
lean_dec(v___y_595_);
lean_dec_ref(v___y_594_);
lean_dec(v___y_593_);
lean_dec_ref(v___y_592_);
return v_res_597_;
}
}
static lean_object* _init_l_Lean_MVarId_replaceLocalDecl___closed__0(void){
_start:
{
lean_object* v___x_598_; 
v___x_598_ = l_instMonadEIO___redArg();
return v___x_598_;
}
}
static lean_object* _init_l_Lean_MVarId_replaceLocalDecl___closed__1(void){
_start:
{
lean_object* v___x_599_; lean_object* v___x_600_; 
v___x_599_ = lean_obj_once(&l_Lean_MVarId_replaceLocalDecl___closed__0, &l_Lean_MVarId_replaceLocalDecl___closed__0_once, _init_l_Lean_MVarId_replaceLocalDecl___closed__0);
v___x_600_ = l_StateRefT_x27_instMonad___redArg(v___x_599_);
return v___x_600_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_replaceLocalDecl(lean_object* v_mvarId_605_, lean_object* v_fvarId_606_, lean_object* v_typeNew_607_, lean_object* v_eqProof_608_, lean_object* v_a_609_, lean_object* v_a_610_, lean_object* v_a_611_, lean_object* v_a_612_){
_start:
{
lean_object* v___x_614_; lean_object* v_toApplicative_615_; lean_object* v_toFunctor_616_; lean_object* v_toSeq_617_; lean_object* v_toSeqLeft_618_; lean_object* v_toSeqRight_619_; lean_object* v___f_620_; lean_object* v___f_621_; lean_object* v___f_622_; lean_object* v___f_623_; lean_object* v___x_624_; lean_object* v___f_625_; lean_object* v___f_626_; lean_object* v___f_627_; lean_object* v___x_628_; lean_object* v___x_629_; lean_object* v___x_630_; lean_object* v___x_631_; lean_object* v___x_632_; lean_object* v_toApplicative_633_; lean_object* v_toFunctor_634_; lean_object* v_toSeq_635_; lean_object* v_toSeqLeft_636_; lean_object* v_toSeqRight_637_; lean_object* v___f_638_; lean_object* v___f_639_; lean_object* v___x_640_; lean_object* v___f_641_; lean_object* v___f_642_; lean_object* v___f_643_; lean_object* v___x_644_; lean_object* v___x_645_; lean_object* v___x_646_; lean_object* v_toApplicative_647_; lean_object* v___x_649_; uint8_t v_isShared_650_; uint8_t v_isSharedCheck_678_; 
v___x_614_ = lean_obj_once(&l_Lean_MVarId_replaceLocalDecl___closed__1, &l_Lean_MVarId_replaceLocalDecl___closed__1_once, _init_l_Lean_MVarId_replaceLocalDecl___closed__1);
v_toApplicative_615_ = lean_ctor_get(v___x_614_, 0);
v_toFunctor_616_ = lean_ctor_get(v_toApplicative_615_, 0);
v_toSeq_617_ = lean_ctor_get(v_toApplicative_615_, 2);
v_toSeqLeft_618_ = lean_ctor_get(v_toApplicative_615_, 3);
v_toSeqRight_619_ = lean_ctor_get(v_toApplicative_615_, 4);
v___f_620_ = ((lean_object*)(l_Lean_MVarId_replaceLocalDecl___closed__2));
v___f_621_ = ((lean_object*)(l_Lean_MVarId_replaceLocalDecl___closed__3));
lean_inc_ref_n(v_toFunctor_616_, 2);
v___f_622_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__0), 6, 1);
lean_closure_set(v___f_622_, 0, v_toFunctor_616_);
v___f_623_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_623_, 0, v_toFunctor_616_);
v___x_624_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_624_, 0, v___f_622_);
lean_ctor_set(v___x_624_, 1, v___f_623_);
lean_inc(v_toSeqRight_619_);
v___f_625_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_625_, 0, v_toSeqRight_619_);
lean_inc(v_toSeqLeft_618_);
v___f_626_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__3), 6, 1);
lean_closure_set(v___f_626_, 0, v_toSeqLeft_618_);
lean_inc(v_toSeq_617_);
v___f_627_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__4), 6, 1);
lean_closure_set(v___f_627_, 0, v_toSeq_617_);
v___x_628_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_628_, 0, v___x_624_);
lean_ctor_set(v___x_628_, 1, v___f_620_);
lean_ctor_set(v___x_628_, 2, v___f_627_);
lean_ctor_set(v___x_628_, 3, v___f_626_);
lean_ctor_set(v___x_628_, 4, v___f_625_);
v___x_629_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_629_, 0, v___x_628_);
lean_ctor_set(v___x_629_, 1, v___f_621_);
v___x_630_ = l_StateRefT_x27_instMonad___redArg(v___x_629_);
v___x_631_ = lean_alloc_closure((void*)(l_ReaderT_pure___boxed), 6, 3);
lean_closure_set(v___x_631_, 0, lean_box(0));
lean_closure_set(v___x_631_, 1, lean_box(0));
lean_closure_set(v___x_631_, 2, v___x_630_);
v___x_632_ = l_instMonadControlTOfPure___redArg(v___x_631_);
v_toApplicative_633_ = lean_ctor_get(v___x_614_, 0);
v_toFunctor_634_ = lean_ctor_get(v_toApplicative_633_, 0);
v_toSeq_635_ = lean_ctor_get(v_toApplicative_633_, 2);
v_toSeqLeft_636_ = lean_ctor_get(v_toApplicative_633_, 3);
v_toSeqRight_637_ = lean_ctor_get(v_toApplicative_633_, 4);
lean_inc_ref_n(v_toFunctor_634_, 2);
v___f_638_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__0), 6, 1);
lean_closure_set(v___f_638_, 0, v_toFunctor_634_);
v___f_639_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_639_, 0, v_toFunctor_634_);
v___x_640_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_640_, 0, v___f_638_);
lean_ctor_set(v___x_640_, 1, v___f_639_);
lean_inc(v_toSeqRight_637_);
v___f_641_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_641_, 0, v_toSeqRight_637_);
lean_inc(v_toSeqLeft_636_);
v___f_642_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__3), 6, 1);
lean_closure_set(v___f_642_, 0, v_toSeqLeft_636_);
lean_inc(v_toSeq_635_);
v___f_643_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__4), 6, 1);
lean_closure_set(v___f_643_, 0, v_toSeq_635_);
v___x_644_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_644_, 0, v___x_640_);
lean_ctor_set(v___x_644_, 1, v___f_620_);
lean_ctor_set(v___x_644_, 2, v___f_643_);
lean_ctor_set(v___x_644_, 3, v___f_642_);
lean_ctor_set(v___x_644_, 4, v___f_641_);
v___x_645_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_645_, 0, v___x_644_);
lean_ctor_set(v___x_645_, 1, v___f_621_);
v___x_646_ = l_StateRefT_x27_instMonad___redArg(v___x_645_);
v_toApplicative_647_ = lean_ctor_get(v___x_646_, 0);
v_isSharedCheck_678_ = !lean_is_exclusive(v___x_646_);
if (v_isSharedCheck_678_ == 0)
{
lean_object* v_unused_679_; 
v_unused_679_ = lean_ctor_get(v___x_646_, 1);
lean_dec(v_unused_679_);
v___x_649_ = v___x_646_;
v_isShared_650_ = v_isSharedCheck_678_;
goto v_resetjp_648_;
}
else
{
lean_inc(v_toApplicative_647_);
lean_dec(v___x_646_);
v___x_649_ = lean_box(0);
v_isShared_650_ = v_isSharedCheck_678_;
goto v_resetjp_648_;
}
v_resetjp_648_:
{
lean_object* v_toFunctor_651_; lean_object* v_toSeq_652_; lean_object* v_toSeqLeft_653_; lean_object* v_toSeqRight_654_; lean_object* v___x_656_; uint8_t v_isShared_657_; uint8_t v_isSharedCheck_676_; 
v_toFunctor_651_ = lean_ctor_get(v_toApplicative_647_, 0);
v_toSeq_652_ = lean_ctor_get(v_toApplicative_647_, 2);
v_toSeqLeft_653_ = lean_ctor_get(v_toApplicative_647_, 3);
v_toSeqRight_654_ = lean_ctor_get(v_toApplicative_647_, 4);
v_isSharedCheck_676_ = !lean_is_exclusive(v_toApplicative_647_);
if (v_isSharedCheck_676_ == 0)
{
lean_object* v_unused_677_; 
v_unused_677_ = lean_ctor_get(v_toApplicative_647_, 1);
lean_dec(v_unused_677_);
v___x_656_ = v_toApplicative_647_;
v_isShared_657_ = v_isSharedCheck_676_;
goto v_resetjp_655_;
}
else
{
lean_inc(v_toSeqRight_654_);
lean_inc(v_toSeqLeft_653_);
lean_inc(v_toSeq_652_);
lean_inc(v_toFunctor_651_);
lean_dec(v_toApplicative_647_);
v___x_656_ = lean_box(0);
v_isShared_657_ = v_isSharedCheck_676_;
goto v_resetjp_655_;
}
v_resetjp_655_:
{
lean_object* v___f_658_; lean_object* v___f_659_; lean_object* v___f_660_; lean_object* v___f_661_; lean_object* v___x_662_; lean_object* v___f_663_; lean_object* v___f_664_; lean_object* v___f_665_; lean_object* v___x_667_; 
v___f_658_ = ((lean_object*)(l_Lean_MVarId_replaceLocalDecl___closed__4));
v___f_659_ = ((lean_object*)(l_Lean_MVarId_replaceLocalDecl___closed__5));
lean_inc_ref(v_toFunctor_651_);
v___f_660_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__0), 6, 1);
lean_closure_set(v___f_660_, 0, v_toFunctor_651_);
v___f_661_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_661_, 0, v_toFunctor_651_);
v___x_662_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_662_, 0, v___f_660_);
lean_ctor_set(v___x_662_, 1, v___f_661_);
v___f_663_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_663_, 0, v_toSeqRight_654_);
v___f_664_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__3), 6, 1);
lean_closure_set(v___f_664_, 0, v_toSeqLeft_653_);
v___f_665_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__4), 6, 1);
lean_closure_set(v___f_665_, 0, v_toSeq_652_);
if (v_isShared_657_ == 0)
{
lean_ctor_set(v___x_656_, 4, v___f_663_);
lean_ctor_set(v___x_656_, 3, v___f_664_);
lean_ctor_set(v___x_656_, 2, v___f_665_);
lean_ctor_set(v___x_656_, 1, v___f_658_);
lean_ctor_set(v___x_656_, 0, v___x_662_);
v___x_667_ = v___x_656_;
goto v_reusejp_666_;
}
else
{
lean_object* v_reuseFailAlloc_675_; 
v_reuseFailAlloc_675_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_675_, 0, v___x_662_);
lean_ctor_set(v_reuseFailAlloc_675_, 1, v___f_658_);
lean_ctor_set(v_reuseFailAlloc_675_, 2, v___f_665_);
lean_ctor_set(v_reuseFailAlloc_675_, 3, v___f_664_);
lean_ctor_set(v_reuseFailAlloc_675_, 4, v___f_663_);
v___x_667_ = v_reuseFailAlloc_675_;
goto v_reusejp_666_;
}
v_reusejp_666_:
{
lean_object* v___x_669_; 
if (v_isShared_650_ == 0)
{
lean_ctor_set(v___x_649_, 1, v___f_659_);
lean_ctor_set(v___x_649_, 0, v___x_667_);
v___x_669_ = v___x_649_;
goto v_reusejp_668_;
}
else
{
lean_object* v_reuseFailAlloc_674_; 
v_reuseFailAlloc_674_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_674_, 0, v___x_667_);
lean_ctor_set(v_reuseFailAlloc_674_, 1, v___f_659_);
v___x_669_ = v_reuseFailAlloc_674_;
goto v_reusejp_668_;
}
v_reusejp_668_:
{
lean_object* v___x_670_; lean_object* v___f_671_; lean_object* v___x_106__overap_672_; lean_object* v___x_673_; 
lean_inc(v_fvarId_606_);
v___x_670_ = l_Lean_mkFVar(v_fvarId_606_);
lean_inc(v_mvarId_605_);
v___f_671_ = lean_alloc_closure((void*)(l_Lean_MVarId_replaceLocalDecl___lam__0___boxed), 10, 5);
lean_closure_set(v___f_671_, 0, v_eqProof_608_);
lean_closure_set(v___f_671_, 1, v___x_670_);
lean_closure_set(v___f_671_, 2, v_typeNew_607_);
lean_closure_set(v___f_671_, 3, v_mvarId_605_);
lean_closure_set(v___f_671_, 4, v_fvarId_606_);
v___x_106__overap_672_ = l_Lean_MVarId_withContext___redArg(v___x_632_, v___x_669_, v_mvarId_605_, v___f_671_);
lean_inc(v_a_612_);
lean_inc_ref(v_a_611_);
lean_inc(v_a_610_);
lean_inc_ref(v_a_609_);
v___x_673_ = lean_apply_5(v___x_106__overap_672_, v_a_609_, v_a_610_, v_a_611_, v_a_612_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_673_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_673_);
lean_dec_ref(v___x_673_);
return _res;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_replaceLocalDecl___boxed(lean_object* v_mvarId_680_, lean_object* v_fvarId_681_, lean_object* v_typeNew_682_, lean_object* v_eqProof_683_, lean_object* v_a_684_, lean_object* v_a_685_, lean_object* v_a_686_, lean_object* v_a_687_, lean_object* v_a_688_){
_start:
{
lean_object* v_res_689_; 
{
struct lean_results_1 _res = l_Lean_MVarId_replaceLocalDecl(v_mvarId_680_, v_fvarId_681_, v_typeNew_682_, v_eqProof_683_, v_a_684_, v_a_685_, v_a_686_, v_a_687_);
v_res_689_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_689_, 0, _res.v0);
}
lean_dec(v_a_687_);
lean_dec_ref(v_a_686_);
lean_dec(v_a_685_);
lean_dec_ref(v_a_684_);
return v_res_689_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalInstances___at___00Lean_MVarId_replaceLocalDeclDefEq_spec__0___redArg(lean_object* v_decls_690_, lean_object* v_x_691_, lean_object* v___y_692_, lean_object* v___y_693_, lean_object* v___y_694_, lean_object* v___y_695_){
_start:
{
lean_object* v___y_697_; uint8_t v___y_698_; 
{
struct lean_results_1 _res = l_Lean_Meta_withLocalInstancesImp___redArg(v_decls_690_, v_x_691_, v___y_692_, v___y_693_, v___y_694_, v___y_695_);
v___y_697_ = _res.v0;
v___y_698_ = _res.v1;
}
if (v___y_698_ == 0)
{
uint8_t v_tag_699_; 
v_tag_699_ = 0;
struct lean_results_1 _res = {v___y_697_, v_tag_699_};
return _res;
}
else
{
uint8_t v_tag_700_; 
v_tag_700_ = 1;
struct lean_results_1 _res = {v___y_697_, v_tag_700_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalInstances___at___00Lean_MVarId_replaceLocalDeclDefEq_spec__0___redArg___boxed(lean_object* v_decls_701_, lean_object* v_x_702_, lean_object* v___y_703_, lean_object* v___y_704_, lean_object* v___y_705_, lean_object* v___y_706_, lean_object* v___y_707_){
_start:
{
lean_object* v_res_708_; 
{
struct lean_results_1 _res = l_Lean_Meta_withLocalInstances___at___00Lean_MVarId_replaceLocalDeclDefEq_spec__0___redArg(v_decls_701_, v_x_702_, v___y_703_, v___y_704_, v___y_705_, v___y_706_);
v_res_708_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_708_, 0, _res.v0);
}
lean_dec(v___y_706_);
lean_dec_ref(v___y_705_);
lean_dec(v___y_704_);
lean_dec_ref(v___y_703_);
lean_dec(v_decls_701_);
return v_res_708_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalInstances___at___00Lean_MVarId_replaceLocalDeclDefEq_spec__0(lean_object* v_00_u03b1_709_, lean_object* v_decls_710_, lean_object* v_x_711_, lean_object* v___y_712_, lean_object* v___y_713_, lean_object* v___y_714_, lean_object* v___y_715_){
_start:
{
return l_Lean_Meta_withLocalInstances___at___00Lean_MVarId_replaceLocalDeclDefEq_spec__0___redArg(v_decls_710_, v_x_711_, v___y_712_, v___y_713_, v___y_714_, v___y_715_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalInstances___at___00Lean_MVarId_replaceLocalDeclDefEq_spec__0___boxed(lean_object* v_00_u03b1_719_, lean_object* v_decls_720_, lean_object* v_x_721_, lean_object* v___y_722_, lean_object* v___y_723_, lean_object* v___y_724_, lean_object* v___y_725_, lean_object* v___y_726_){
_start:
{
lean_object* v_res_727_; 
{
struct lean_results_1 _res = l_Lean_Meta_withLocalInstances___at___00Lean_MVarId_replaceLocalDeclDefEq_spec__0(v_00_u03b1_719_, v_decls_720_, v_x_721_, v___y_722_, v___y_723_, v___y_724_, v___y_725_);
v_res_727_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_727_, 0, _res.v0);
}
lean_dec(v___y_725_);
lean_dec_ref(v___y_724_);
lean_dec(v___y_723_);
lean_dec_ref(v___y_722_);
lean_dec(v_decls_720_);
return v_res_727_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLCtx_x27___at___00Lean_MVarId_replaceLocalDeclDefEq_spec__1___redArg(lean_object* v_lctx_728_, lean_object* v_x_729_, lean_object* v___y_730_, lean_object* v___y_731_, lean_object* v___y_732_, lean_object* v___y_733_){
_start:
{
lean_object* v_keyedConfig_735_; uint8_t v_trackZetaDelta_736_; lean_object* v_zetaDeltaSet_737_; lean_object* v_localInstances_738_; lean_object* v_defEqCtx_x3f_739_; lean_object* v_synthPendingDepth_740_; lean_object* v_customCanUnfoldPredicate_x3f_741_; uint8_t v_univApprox_742_; uint8_t v_inTypeClassResolution_743_; uint8_t v_cacheInferType_744_; lean_object* v___x_745_; lean_object* v___x_746_; 
v_keyedConfig_735_ = lean_ctor_get(v___y_730_, 0);
v_trackZetaDelta_736_ = lean_ctor_get_uint8(v___y_730_, sizeof(void*)*7);
v_zetaDeltaSet_737_ = lean_ctor_get(v___y_730_, 1);
v_localInstances_738_ = lean_ctor_get(v___y_730_, 3);
v_defEqCtx_x3f_739_ = lean_ctor_get(v___y_730_, 4);
v_synthPendingDepth_740_ = lean_ctor_get(v___y_730_, 5);
v_customCanUnfoldPredicate_x3f_741_ = lean_ctor_get(v___y_730_, 6);
v_univApprox_742_ = lean_ctor_get_uint8(v___y_730_, sizeof(void*)*7 + 1);
v_inTypeClassResolution_743_ = lean_ctor_get_uint8(v___y_730_, sizeof(void*)*7 + 2);
v_cacheInferType_744_ = lean_ctor_get_uint8(v___y_730_, sizeof(void*)*7 + 3);
lean_inc(v_customCanUnfoldPredicate_x3f_741_);
lean_inc(v_synthPendingDepth_740_);
lean_inc(v_defEqCtx_x3f_739_);
lean_inc_ref(v_localInstances_738_);
lean_inc(v_zetaDeltaSet_737_);
lean_inc_ref(v_keyedConfig_735_);
v___x_745_ = lean_alloc_ctor(0, 7, 4);
lean_ctor_set(v___x_745_, 0, v_keyedConfig_735_);
lean_ctor_set(v___x_745_, 1, v_zetaDeltaSet_737_);
lean_ctor_set(v___x_745_, 2, v_lctx_728_);
lean_ctor_set(v___x_745_, 3, v_localInstances_738_);
lean_ctor_set(v___x_745_, 4, v_defEqCtx_x3f_739_);
lean_ctor_set(v___x_745_, 5, v_synthPendingDepth_740_);
lean_ctor_set(v___x_745_, 6, v_customCanUnfoldPredicate_x3f_741_);
lean_ctor_set_uint8(v___x_745_, sizeof(void*)*7, v_trackZetaDelta_736_);
lean_ctor_set_uint8(v___x_745_, sizeof(void*)*7 + 1, v_univApprox_742_);
lean_ctor_set_uint8(v___x_745_, sizeof(void*)*7 + 2, v_inTypeClassResolution_743_);
lean_ctor_set_uint8(v___x_745_, sizeof(void*)*7 + 3, v_cacheInferType_744_);
lean_inc(v___y_733_);
lean_inc_ref(v___y_732_);
lean_inc(v___y_731_);
v___x_746_ = lean_apply_5(v_x_729_, v___x_745_, v___y_731_, v___y_732_, v___y_733_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_746_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_746_);
lean_dec_ref(v___x_746_);
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLCtx_x27___at___00Lean_MVarId_replaceLocalDeclDefEq_spec__1___redArg___boxed(lean_object* v_lctx_747_, lean_object* v_x_748_, lean_object* v___y_749_, lean_object* v___y_750_, lean_object* v___y_751_, lean_object* v___y_752_, lean_object* v___y_753_){
_start:
{
lean_object* v_res_754_; 
{
struct lean_results_1 _res = l_Lean_Meta_withLCtx_x27___at___00Lean_MVarId_replaceLocalDeclDefEq_spec__1___redArg(v_lctx_747_, v_x_748_, v___y_749_, v___y_750_, v___y_751_, v___y_752_);
v_res_754_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_754_, 0, _res.v0);
}
lean_dec(v___y_752_);
lean_dec_ref(v___y_751_);
lean_dec(v___y_750_);
lean_dec_ref(v___y_749_);
return v_res_754_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLCtx_x27___at___00Lean_MVarId_replaceLocalDeclDefEq_spec__1(lean_object* v_00_u03b1_755_, lean_object* v_lctx_756_, lean_object* v_x_757_, lean_object* v___y_758_, lean_object* v___y_759_, lean_object* v___y_760_, lean_object* v___y_761_){
_start:
{
return l_Lean_Meta_withLCtx_x27___at___00Lean_MVarId_replaceLocalDeclDefEq_spec__1___redArg(v_lctx_756_, v_x_757_, v___y_758_, v___y_759_, v___y_760_, v___y_761_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLCtx_x27___at___00Lean_MVarId_replaceLocalDeclDefEq_spec__1___boxed(lean_object* v_00_u03b1_765_, lean_object* v_lctx_766_, lean_object* v_x_767_, lean_object* v___y_768_, lean_object* v___y_769_, lean_object* v___y_770_, lean_object* v___y_771_, lean_object* v___y_772_){
_start:
{
lean_object* v_res_773_; 
{
struct lean_results_1 _res = l_Lean_Meta_withLCtx_x27___at___00Lean_MVarId_replaceLocalDeclDefEq_spec__1(v_00_u03b1_765_, v_lctx_766_, v_x_767_, v___y_768_, v___y_769_, v___y_770_, v___y_771_);
v_res_773_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_773_, 0, _res.v0);
}
lean_dec(v___y_771_);
lean_dec_ref(v___y_770_);
lean_dec(v___y_769_);
lean_dec_ref(v___y_768_);
return v_res_773_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_setFVarType___at___00Lean_MVarId_replaceLocalDeclDefEq_spec__2___redArg(lean_object* v_mvarId_774_, lean_object* v_fvarId_775_, lean_object* v_type_776_, lean_object* v___y_777_){
_start:
{
lean_object* v___x_779_; lean_object* v_mctx_780_; lean_object* v_cache_781_; lean_object* v_zetaDeltaFVarIds_782_; lean_object* v_postponed_783_; lean_object* v_diag_784_; lean_object* v___x_786_; uint8_t v_isShared_787_; uint8_t v_isSharedCheck_795_; 
v___x_779_ = lean_st_ref_take(v___y_777_);
v_mctx_780_ = lean_ctor_get(v___x_779_, 0);
v_cache_781_ = lean_ctor_get(v___x_779_, 1);
v_zetaDeltaFVarIds_782_ = lean_ctor_get(v___x_779_, 2);
v_postponed_783_ = lean_ctor_get(v___x_779_, 3);
v_diag_784_ = lean_ctor_get(v___x_779_, 4);
v_isSharedCheck_795_ = !lean_is_exclusive(v___x_779_);
if (v_isSharedCheck_795_ == 0)
{
v___x_786_ = v___x_779_;
v_isShared_787_ = v_isSharedCheck_795_;
goto v_resetjp_785_;
}
else
{
lean_inc(v_diag_784_);
lean_inc(v_postponed_783_);
lean_inc(v_zetaDeltaFVarIds_782_);
lean_inc(v_cache_781_);
lean_inc(v_mctx_780_);
lean_dec(v___x_779_);
v___x_786_ = lean_box(0);
v_isShared_787_ = v_isSharedCheck_795_;
goto v_resetjp_785_;
}
v_resetjp_785_:
{
lean_object* v___x_788_; lean_object* v___x_789_; lean_object* v___x_791_; 
v___x_788_ = lean_box(0);
v___x_789_ = l_Lean_MetavarContext_setFVarType(v_mctx_780_, v_mvarId_774_, v_fvarId_775_, v_type_776_);
if (v_isShared_787_ == 0)
{
lean_ctor_set(v___x_786_, 0, v___x_789_);
v___x_791_ = v___x_786_;
goto v_reusejp_790_;
}
else
{
lean_object* v_reuseFailAlloc_794_; 
v_reuseFailAlloc_794_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_794_, 0, v___x_789_);
lean_ctor_set(v_reuseFailAlloc_794_, 1, v_cache_781_);
lean_ctor_set(v_reuseFailAlloc_794_, 2, v_zetaDeltaFVarIds_782_);
lean_ctor_set(v_reuseFailAlloc_794_, 3, v_postponed_783_);
lean_ctor_set(v_reuseFailAlloc_794_, 4, v_diag_784_);
v___x_791_ = v_reuseFailAlloc_794_;
goto v_reusejp_790_;
}
v_reusejp_790_:
{
lean_object* v___x_792_; uint8_t v_tag_793_; 
v___x_792_ = lean_st_ref_put(v___y_777_, v___x_791_);
v_tag_793_ = 0;
struct lean_results_1 _res = {v___x_788_, v_tag_793_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_setFVarType___at___00Lean_MVarId_replaceLocalDeclDefEq_spec__2___redArg___boxed(lean_object* v_mvarId_796_, lean_object* v_fvarId_797_, lean_object* v_type_798_, lean_object* v___y_799_, lean_object* v___y_800_){
_start:
{
lean_object* v_res_801_; 
{
struct lean_results_1 _res = l_Lean_MVarId_setFVarType___at___00Lean_MVarId_replaceLocalDeclDefEq_spec__2___redArg(v_mvarId_796_, v_fvarId_797_, v_type_798_, v___y_799_);
v_res_801_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_801_, 0, _res.v0);
}
lean_dec(v___y_799_);
return v_res_801_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_setFVarType___at___00Lean_MVarId_replaceLocalDeclDefEq_spec__2(lean_object* v_mvarId_802_, lean_object* v_fvarId_803_, lean_object* v_type_804_, lean_object* v___y_805_, lean_object* v___y_806_, lean_object* v___y_807_, lean_object* v___y_808_){
_start:
{
return l_Lean_MVarId_setFVarType___at___00Lean_MVarId_replaceLocalDeclDefEq_spec__2___redArg(v_mvarId_802_, v_fvarId_803_, v_type_804_, v___y_806_);
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_setFVarType___at___00Lean_MVarId_replaceLocalDeclDefEq_spec__2___boxed(lean_object* v_mvarId_812_, lean_object* v_fvarId_813_, lean_object* v_type_814_, lean_object* v___y_815_, lean_object* v___y_816_, lean_object* v___y_817_, lean_object* v___y_818_, lean_object* v___y_819_){
_start:
{
lean_object* v_res_820_; 
{
struct lean_results_1 _res = l_Lean_MVarId_setFVarType___at___00Lean_MVarId_replaceLocalDeclDefEq_spec__2(v_mvarId_812_, v_fvarId_813_, v_type_814_, v___y_815_, v___y_816_, v___y_817_, v___y_818_);
v_res_820_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_820_, 0, _res.v0);
}
lean_dec(v___y_818_);
lean_dec_ref(v___y_817_);
lean_dec(v___y_816_);
lean_dec_ref(v___y_815_);
return v_res_820_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_replaceLocalDeclDefEq___lam__0(lean_object* v_mvarId_821_, lean_object* v___y_822_, lean_object* v___y_823_, lean_object* v___y_824_, lean_object* v___y_825_){
_start:
{
lean_object* v___y_827_; uint8_t v___y_828_; 
lean_inc(v_mvarId_821_);
{
struct lean_results_1 _res = l_Lean_MVarId_getDecl(v_mvarId_821_, v___y_822_, v___y_823_, v___y_824_, v___y_825_);
v___y_827_ = _res.v0;
v___y_828_ = _res.v1;
}
if (v___y_828_ == 0)
{
lean_object* v_userName_829_; lean_object* v_type_830_; uint8_t v_kind_831_; lean_object* v___x_832_; lean_object* v___y_833_; uint8_t v___y_834_; 
v_userName_829_ = lean_ctor_get(v___y_827_, 0);
lean_inc(v_userName_829_);
v_type_830_ = lean_ctor_get(v___y_827_, 2);
lean_inc_ref(v_type_830_);
v_kind_831_ = lean_ctor_get_uint8(v___y_827_, sizeof(void*)*7);
lean_dec(v___y_827_);
v___x_832_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_832_, 0, v_type_830_);
{
struct lean_results_1 _res = l_Lean_Meta_mkFreshExprMVar(v___x_832_, v_kind_831_, v_userName_829_, v___y_822_, v___y_823_, v___y_824_, v___y_825_);
v___y_833_ = _res.v0;
v___y_834_ = _res.v1;
}
if (v___y_834_ == 0)
{
lean_object* v___y_835_; uint8_t v___y_836_; lean_object* v___x_837_; uint8_t v_tag_838_; 
lean_inc(v___y_833_);
{
struct lean_results_1 _res = l_Lean_MVarId_assign___at___00Lean_MVarId_replaceTargetEq_spec__0___redArg(v_mvarId_821_, v___y_833_, v___y_823_);
v___y_835_ = _res.v0;
v___y_836_ = _res.v1;
}
lean_dec(v___y_835_);
v___x_837_ = l_Lean_Expr_mvarId_x21(v___y_833_);
lean_dec(v___y_833_);
v_tag_838_ = 0;
struct lean_results_1 _res = {v___x_837_, v_tag_838_};
return _res;
}
else
{
uint8_t v_tag_839_; 
lean_dec(v_mvarId_821_);
v_tag_839_ = 1;
struct lean_results_1 _res = {v___y_833_, v_tag_839_};
return _res;
}
}
else
{
uint8_t v_tag_840_; 
lean_dec(v_mvarId_821_);
v_tag_840_ = 1;
struct lean_results_1 _res = {v___y_827_, v_tag_840_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_replaceLocalDeclDefEq___lam__0___boxed(lean_object* v_mvarId_841_, lean_object* v___y_842_, lean_object* v___y_843_, lean_object* v___y_844_, lean_object* v___y_845_, lean_object* v___y_846_){
_start:
{
lean_object* v_res_847_; 
{
struct lean_results_1 _res = l_Lean_MVarId_replaceLocalDeclDefEq___lam__0(v_mvarId_841_, v___y_842_, v___y_843_, v___y_844_, v___y_845_);
v_res_847_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_847_, 0, _res.v0);
}
lean_dec(v___y_845_);
lean_dec_ref(v___y_844_);
lean_dec(v___y_843_);
lean_dec_ref(v___y_842_);
return v_res_847_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_replaceLocalDeclDefEq___lam__1(lean_object* v_fvarId_848_, lean_object* v_typeNew_849_, lean_object* v___f_850_, lean_object* v_mvarId_851_, lean_object* v___y_852_, lean_object* v___y_853_, lean_object* v___y_854_, lean_object* v___y_855_){
_start:
{
lean_object* v___y_857_; uint8_t v___y_858_; 
lean_inc(v_fvarId_848_);
{
struct lean_results_1 _res = l_Lean_FVarId_getType___redArg(v_fvarId_848_, v___y_852_, v___y_854_, v___y_855_);
v___y_857_ = _res.v0;
v___y_858_ = _res.v1;
}
if (v___y_858_ == 0)
{
uint8_t v___x_859_; 
v___x_859_ = lean_expr_equal(v___y_857_, v_typeNew_849_);
if (v___x_859_ == 0)
{
lean_object* v___y_860_; uint8_t v___y_861_; lean_object* v___y_862_; uint8_t v___y_863_; uint8_t v___x_864_; 
{
struct lean_results_1 _res = l_Lean_instantiateMVars___at___00Lean_MVarId_replaceTargetDefEq_spec__0___redArg(v___y_857_, v___y_853_);
v___y_860_ = _res.v0;
v___y_861_ = _res.v1;
}
{
struct lean_results_1 _res = l_Lean_instantiateMVars___at___00Lean_MVarId_replaceTargetDefEq_spec__0___redArg(v_typeNew_849_, v___y_853_);
v___y_862_ = _res.v0;
v___y_863_ = _res.v1;
}
v___x_864_ = lean_expr_equal(v___y_860_, v___y_862_);
if (v___x_864_ == 0)
{
lean_object* v_lctx_865_; lean_object* v___x_866_; lean_object* v___x_867_; lean_object* v___x_868_; lean_object* v___x_869_; lean_object* v___x_870_; lean_object* v___y_871_; uint8_t v___y_872_; 
lean_dec(v___y_860_);
lean_dec(v_mvarId_851_);
v_lctx_865_ = lean_ctor_get(v___y_852_, 2);
lean_inc_ref(v_lctx_865_);
v___x_866_ = l_Lean_LocalContext_setType(v_lctx_865_, v_fvarId_848_, v___y_862_);
v___x_867_ = l_Lean_LocalContext_get_x21(v___x_866_, v_fvarId_848_);
lean_dec(v_fvarId_848_);
v___x_868_ = lean_box(0);
v___x_869_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_869_, 0, v___x_867_);
lean_ctor_set(v___x_869_, 1, v___x_868_);
v___x_870_ = lean_alloc_closure((void*)(l_Lean_Meta_withLocalInstances___at___00Lean_MVarId_replaceLocalDeclDefEq_spec__0___boxed), 8, 3);
lean_closure_set(v___x_870_, 0, lean_box(0));
lean_closure_set(v___x_870_, 1, v___x_869_);
lean_closure_set(v___x_870_, 2, v___f_850_);
{
struct lean_results_1 _res = l_Lean_Meta_withLCtx_x27___at___00Lean_MVarId_replaceLocalDeclDefEq_spec__1___redArg(v___x_866_, v___x_870_, v___y_852_, v___y_853_, v___y_854_, v___y_855_);
v___y_871_ = _res.v0;
v___y_872_ = _res.v1;
}
lean_dec_ref(v___y_852_);
struct lean_results_1 _res = {v___y_871_, v___y_872_};
return _res;
}
else
{
lean_object* v___y_873_; uint8_t v___y_874_; uint8_t v_tag_875_; 
lean_dec(v___y_862_);
lean_dec_ref(v___y_852_);
lean_dec_ref(v___f_850_);
lean_inc(v_mvarId_851_);
{
struct lean_results_1 _res = l_Lean_MVarId_setFVarType___at___00Lean_MVarId_replaceLocalDeclDefEq_spec__2___redArg(v_mvarId_851_, v_fvarId_848_, v___y_860_, v___y_853_);
v___y_873_ = _res.v0;
v___y_874_ = _res.v1;
}
lean_dec(v___y_873_);
v_tag_875_ = 0;
struct lean_results_1 _res = {v_mvarId_851_, v_tag_875_};
return _res;
}
}
else
{
uint8_t v_tag_876_; 
lean_dec(v___y_857_);
lean_dec_ref(v___y_852_);
lean_dec_ref(v___f_850_);
lean_dec_ref(v_typeNew_849_);
lean_dec(v_fvarId_848_);
v_tag_876_ = 0;
struct lean_results_1 _res = {v_mvarId_851_, v_tag_876_};
return _res;
}
}
else
{
uint8_t v_tag_877_; 
lean_dec_ref(v___y_852_);
lean_dec(v_mvarId_851_);
lean_dec_ref(v___f_850_);
lean_dec_ref(v_typeNew_849_);
lean_dec(v_fvarId_848_);
v_tag_877_ = 1;
struct lean_results_1 _res = {v___y_857_, v_tag_877_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_replaceLocalDeclDefEq___lam__1___boxed(lean_object* v_fvarId_878_, lean_object* v_typeNew_879_, lean_object* v___f_880_, lean_object* v_mvarId_881_, lean_object* v___y_882_, lean_object* v___y_883_, lean_object* v___y_884_, lean_object* v___y_885_, lean_object* v___y_886_){
_start:
{
lean_object* v_res_887_; 
{
struct lean_results_1 _res = l_Lean_MVarId_replaceLocalDeclDefEq___lam__1(v_fvarId_878_, v_typeNew_879_, v___f_880_, v_mvarId_881_, v___y_882_, v___y_883_, v___y_884_, v___y_885_);
v_res_887_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_887_, 0, _res.v0);
}
lean_dec(v___y_885_);
lean_dec_ref(v___y_884_);
lean_dec(v___y_883_);
return v_res_887_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_replaceLocalDeclDefEq(lean_object* v_mvarId_888_, lean_object* v_fvarId_889_, lean_object* v_typeNew_890_, lean_object* v_a_891_, lean_object* v_a_892_, lean_object* v_a_893_, lean_object* v_a_894_){
_start:
{
lean_object* v___f_896_; lean_object* v___f_897_; 
lean_inc_n(v_mvarId_888_, 2);
v___f_896_ = lean_alloc_closure((void*)(l_Lean_MVarId_replaceLocalDeclDefEq___lam__0___boxed), 6, 1);
lean_closure_set(v___f_896_, 0, v_mvarId_888_);
v___f_897_ = lean_alloc_closure((void*)(l_Lean_MVarId_replaceLocalDeclDefEq___lam__1___boxed), 9, 4);
lean_closure_set(v___f_897_, 0, v_fvarId_889_);
lean_closure_set(v___f_897_, 1, v_typeNew_890_);
lean_closure_set(v___f_897_, 2, v___f_896_);
lean_closure_set(v___f_897_, 3, v_mvarId_888_);
return l_Lean_MVarId_withContext___at___00Lean_MVarId_replaceTargetEq_spec__1___redArg(v_mvarId_888_, v___f_897_, v_a_891_, v_a_892_, v_a_893_, v_a_894_);
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_replaceLocalDeclDefEq___boxed(lean_object* v_mvarId_900_, lean_object* v_fvarId_901_, lean_object* v_typeNew_902_, lean_object* v_a_903_, lean_object* v_a_904_, lean_object* v_a_905_, lean_object* v_a_906_, lean_object* v_a_907_){
_start:
{
lean_object* v_res_908_; 
{
struct lean_results_1 _res = l_Lean_MVarId_replaceLocalDeclDefEq(v_mvarId_900_, v_fvarId_901_, v_typeNew_902_, v_a_903_, v_a_904_, v_a_905_, v_a_906_);
v_res_908_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_908_, 0, _res.v0);
}
lean_dec(v_a_906_);
lean_dec_ref(v_a_905_);
lean_dec(v_a_904_);
lean_dec_ref(v_a_903_);
return v_res_908_;
}
}
static lean_object* _init_l_Lean_MVarId_change___lam__0___closed__1(void){
_start:
{
lean_object* v___x_910_; lean_object* v___x_911_; 
v___x_910_ = ((lean_object*)(l_Lean_MVarId_change___lam__0___closed__0));
v___x_911_ = l_Lean_stringToMessageData(v___x_910_);
return v___x_911_;
}
}
static lean_object* _init_l_Lean_MVarId_change___lam__0___closed__3(void){
_start:
{
lean_object* v___x_913_; lean_object* v___x_914_; 
v___x_913_ = ((lean_object*)(l_Lean_MVarId_change___lam__0___closed__2));
v___x_914_ = l_Lean_stringToMessageData(v___x_913_);
return v___x_914_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_change___lam__0(lean_object* v_mvarId_915_, uint8_t v_checkDefEq_916_, lean_object* v_targetNew_917_, lean_object* v___y_918_, lean_object* v___y_919_, lean_object* v___y_920_, lean_object* v___y_921_){
_start:
{
lean_object* v___y_923_; uint8_t v___y_924_; 
lean_inc(v_mvarId_915_);
{
struct lean_results_1 _res = l_Lean_MVarId_getType(v_mvarId_915_, v___y_918_, v___y_919_, v___y_920_, v___y_921_);
v___y_923_ = _res.v0;
v___y_924_ = _res.v1;
}
if (v___y_924_ == 0)
{
if (v_checkDefEq_916_ == 0)
{
lean_dec(v___y_923_);
return l_Lean_MVarId_replaceTargetDefEq(v_mvarId_915_, v_targetNew_917_, v___y_918_, v___y_919_, v___y_920_, v___y_921_);
}
else
{
lean_object* v___y_927_; uint8_t v___y_928_; 
lean_inc_ref(v_targetNew_917_);
lean_inc(v___y_923_);
{
struct lean_results_1 _res = l_Lean_Meta_isExprDefEq(v___y_923_, v_targetNew_917_, v___y_918_, v___y_919_, v___y_920_, v___y_921_);
v___y_927_ = _res.v0;
v___y_928_ = _res.v1;
}
if (v___y_928_ == 0)
{
uint8_t v___x_929_; 
v___x_929_ = lean_unbox(v___y_927_);
lean_dec(v___y_927_);
if (v___x_929_ == 0)
{
lean_object* v___x_930_; lean_object* v___x_931_; lean_object* v___x_932_; lean_object* v___x_933_; lean_object* v___x_934_; lean_object* v___x_935_; lean_object* v___x_936_; lean_object* v___x_937_; lean_object* v___x_938_; lean_object* v___x_939_; lean_object* v___y_940_; uint8_t v___y_941_; 
v___x_930_ = ((lean_object*)(l_Lean_MVarId_replaceTargetDefEq___closed__1));
lean_inc(v_mvarId_915_);
v___x_931_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_931_, 0, v_mvarId_915_);
v___x_932_ = lean_obj_once(&l_Lean_MVarId_change___lam__0___closed__1, &l_Lean_MVarId_change___lam__0___closed__1_once, _init_l_Lean_MVarId_change___lam__0___closed__1);
lean_inc_ref(v_targetNew_917_);
v___x_933_ = l_Lean_indentExpr(v_targetNew_917_);
v___x_934_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_934_, 0, v___x_932_);
lean_ctor_set(v___x_934_, 1, v___x_933_);
v___x_935_ = lean_obj_once(&l_Lean_MVarId_change___lam__0___closed__3, &l_Lean_MVarId_change___lam__0___closed__3_once, _init_l_Lean_MVarId_change___lam__0___closed__3);
v___x_936_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_936_, 0, v___x_934_);
lean_ctor_set(v___x_936_, 1, v___x_935_);
v___x_937_ = l_Lean_indentExpr(v___y_923_);
v___x_938_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_938_, 0, v___x_936_);
lean_ctor_set(v___x_938_, 1, v___x_937_);
v___x_939_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_939_, 0, v___x_938_);
{
struct lean_results_1 _res = l_Lean_Meta_throwTacticEx___redArg(v___x_930_, v___x_931_, v___x_939_, v___y_918_, v___y_919_, v___y_920_, v___y_921_);
v___y_940_ = _res.v0;
v___y_941_ = _res.v1;
}
lean_dec_ref_known(v___x_939_, 1);
if (v___y_941_ == 0)
{
lean_dec(v___y_940_);
return l_Lean_MVarId_replaceTargetDefEq(v_mvarId_915_, v_targetNew_917_, v___y_918_, v___y_919_, v___y_920_, v___y_921_);
}
else
{
uint8_t v_tag_944_; 
lean_dec_ref(v_targetNew_917_);
lean_dec(v_mvarId_915_);
v_tag_944_ = 1;
struct lean_results_1 _res = {v___y_940_, v_tag_944_};
return _res;
}
}
else
{
lean_dec(v___y_923_);
return l_Lean_MVarId_replaceTargetDefEq(v_mvarId_915_, v_targetNew_917_, v___y_918_, v___y_919_, v___y_920_, v___y_921_);
}
}
else
{
uint8_t v_tag_947_; 
lean_dec(v___y_923_);
lean_dec_ref(v_targetNew_917_);
lean_dec(v_mvarId_915_);
v_tag_947_ = 1;
struct lean_results_1 _res = {v___y_927_, v_tag_947_};
return _res;
}
}
}
else
{
uint8_t v_tag_948_; 
lean_dec_ref(v_targetNew_917_);
lean_dec(v_mvarId_915_);
v_tag_948_ = 1;
struct lean_results_1 _res = {v___y_923_, v_tag_948_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_change___lam__0___boxed(lean_object* v_mvarId_949_, lean_object* v_checkDefEq_950_, lean_object* v_targetNew_951_, lean_object* v___y_952_, lean_object* v___y_953_, lean_object* v___y_954_, lean_object* v___y_955_, lean_object* v___y_956_){
_start:
{
uint8_t v_checkDefEq_boxed_957_; lean_object* v_res_958_; 
v_checkDefEq_boxed_957_ = lean_unbox(v_checkDefEq_950_);
{
struct lean_results_1 _res = l_Lean_MVarId_change___lam__0(v_mvarId_949_, v_checkDefEq_boxed_957_, v_targetNew_951_, v___y_952_, v___y_953_, v___y_954_, v___y_955_);
v_res_958_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_958_, 0, _res.v0);
}
lean_dec(v___y_955_);
lean_dec_ref(v___y_954_);
lean_dec(v___y_953_);
lean_dec_ref(v___y_952_);
return v_res_958_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_change(lean_object* v_mvarId_959_, lean_object* v_targetNew_960_, uint8_t v_checkDefEq_961_, lean_object* v_a_962_, lean_object* v_a_963_, lean_object* v_a_964_, lean_object* v_a_965_){
_start:
{
lean_object* v___x_967_; lean_object* v___f_968_; 
v___x_967_ = lean_box(v_checkDefEq_961_);
lean_inc(v_mvarId_959_);
v___f_968_ = lean_alloc_closure((void*)(l_Lean_MVarId_change___lam__0___boxed), 8, 3);
lean_closure_set(v___f_968_, 0, v_mvarId_959_);
lean_closure_set(v___f_968_, 1, v___x_967_);
lean_closure_set(v___f_968_, 2, v_targetNew_960_);
return l_Lean_MVarId_withContext___at___00Lean_MVarId_replaceTargetEq_spec__1___redArg(v_mvarId_959_, v___f_968_, v_a_962_, v_a_963_, v_a_964_, v_a_965_);
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_change___boxed(lean_object* v_mvarId_971_, lean_object* v_targetNew_972_, lean_object* v_checkDefEq_973_, lean_object* v_a_974_, lean_object* v_a_975_, lean_object* v_a_976_, lean_object* v_a_977_, lean_object* v_a_978_){
_start:
{
uint8_t v_checkDefEq_boxed_979_; lean_object* v_res_980_; 
v_checkDefEq_boxed_979_ = lean_unbox(v_checkDefEq_973_);
{
struct lean_results_1 _res = l_Lean_MVarId_change(v_mvarId_971_, v_targetNew_972_, v_checkDefEq_boxed_979_, v_a_974_, v_a_975_, v_a_976_, v_a_977_);
v_res_980_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_980_, 0, _res.v0);
}
lean_dec(v_a_977_);
lean_dec_ref(v_a_976_);
lean_dec(v_a_975_);
lean_dec_ref(v_a_974_);
return v_res_980_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_pushInfoTree___at___00Lean_Elab_pushInfoLeaf___at___00Lean_MVarId_withReverted_spec__0_spec__0___redArg(lean_object* v_t_981_, lean_object* v___y_982_){
_start:
{
lean_object* v___x_984_; lean_object* v_infoState_985_; uint8_t v_enabled_986_; 
v___x_984_ = lean_st_ref_get(v___y_982_);
v_infoState_985_ = lean_ctor_get(v___x_984_, 8);
lean_inc_ref(v_infoState_985_);
lean_dec(v___x_984_);
v_enabled_986_ = lean_ctor_get_uint8(v_infoState_985_, sizeof(void*)*3);
lean_dec_ref(v_infoState_985_);
if (v_enabled_986_ == 0)
{
lean_object* v___x_987_; uint8_t v_tag_988_; 
lean_dec_ref(v_t_981_);
v___x_987_ = lean_box(0);
v_tag_988_ = 0;
struct lean_results_1 _res = {v___x_987_, v_tag_988_};
return _res;
}
else
{
lean_object* v___x_989_; lean_object* v_infoState_990_; lean_object* v_env_991_; lean_object* v_nextMacroScope_992_; lean_object* v_ngen_993_; lean_object* v_auxDeclNGen_994_; lean_object* v_traceState_995_; lean_object* v_cache_996_; lean_object* v_recordedDeps_997_; lean_object* v_messages_998_; lean_object* v_snapshotTasks_999_; lean_object* v___x_1001_; uint8_t v_isShared_1002_; uint8_t v_isSharedCheck_1021_; 
v___x_989_ = lean_st_ref_take(v___y_982_);
v_infoState_990_ = lean_ctor_get(v___x_989_, 8);
v_env_991_ = lean_ctor_get(v___x_989_, 0);
v_nextMacroScope_992_ = lean_ctor_get(v___x_989_, 1);
v_ngen_993_ = lean_ctor_get(v___x_989_, 2);
v_auxDeclNGen_994_ = lean_ctor_get(v___x_989_, 3);
v_traceState_995_ = lean_ctor_get(v___x_989_, 4);
v_cache_996_ = lean_ctor_get(v___x_989_, 5);
v_recordedDeps_997_ = lean_ctor_get(v___x_989_, 6);
v_messages_998_ = lean_ctor_get(v___x_989_, 7);
v_snapshotTasks_999_ = lean_ctor_get(v___x_989_, 9);
v_isSharedCheck_1021_ = !lean_is_exclusive(v___x_989_);
if (v_isSharedCheck_1021_ == 0)
{
v___x_1001_ = v___x_989_;
v_isShared_1002_ = v_isSharedCheck_1021_;
goto v_resetjp_1000_;
}
else
{
lean_inc(v_snapshotTasks_999_);
lean_inc(v_infoState_990_);
lean_inc(v_messages_998_);
lean_inc(v_recordedDeps_997_);
lean_inc(v_cache_996_);
lean_inc(v_traceState_995_);
lean_inc(v_auxDeclNGen_994_);
lean_inc(v_ngen_993_);
lean_inc(v_nextMacroScope_992_);
lean_inc(v_env_991_);
lean_dec(v___x_989_);
v___x_1001_ = lean_box(0);
v_isShared_1002_ = v_isSharedCheck_1021_;
goto v_resetjp_1000_;
}
v_resetjp_1000_:
{
uint8_t v_enabled_1003_; lean_object* v_assignment_1004_; lean_object* v_lazyAssignment_1005_; lean_object* v_trees_1006_; lean_object* v___x_1008_; uint8_t v_isShared_1009_; uint8_t v_isSharedCheck_1020_; 
v_enabled_1003_ = lean_ctor_get_uint8(v_infoState_990_, sizeof(void*)*3);
v_assignment_1004_ = lean_ctor_get(v_infoState_990_, 0);
v_lazyAssignment_1005_ = lean_ctor_get(v_infoState_990_, 1);
v_trees_1006_ = lean_ctor_get(v_infoState_990_, 2);
v_isSharedCheck_1020_ = !lean_is_exclusive(v_infoState_990_);
if (v_isSharedCheck_1020_ == 0)
{
v___x_1008_ = v_infoState_990_;
v_isShared_1009_ = v_isSharedCheck_1020_;
goto v_resetjp_1007_;
}
else
{
lean_inc(v_trees_1006_);
lean_inc(v_lazyAssignment_1005_);
lean_inc(v_assignment_1004_);
lean_dec(v_infoState_990_);
v___x_1008_ = lean_box(0);
v_isShared_1009_ = v_isSharedCheck_1020_;
goto v_resetjp_1007_;
}
v_resetjp_1007_:
{
lean_object* v___x_1010_; lean_object* v___x_1011_; lean_object* v___x_1013_; 
v___x_1010_ = lean_box(0);
v___x_1011_ = l_Lean_PersistentArray_push___redArg(v_trees_1006_, v_t_981_);
if (v_isShared_1009_ == 0)
{
lean_ctor_set(v___x_1008_, 2, v___x_1011_);
v___x_1013_ = v___x_1008_;
goto v_reusejp_1012_;
}
else
{
lean_object* v_reuseFailAlloc_1019_; 
v_reuseFailAlloc_1019_ = lean_alloc_ctor(0, 3, 1);
lean_ctor_set(v_reuseFailAlloc_1019_, 0, v_assignment_1004_);
lean_ctor_set(v_reuseFailAlloc_1019_, 1, v_lazyAssignment_1005_);
lean_ctor_set(v_reuseFailAlloc_1019_, 2, v___x_1011_);
lean_ctor_set_uint8(v_reuseFailAlloc_1019_, sizeof(void*)*3, v_enabled_1003_);
v___x_1013_ = v_reuseFailAlloc_1019_;
goto v_reusejp_1012_;
}
v_reusejp_1012_:
{
lean_object* v___x_1015_; 
if (v_isShared_1002_ == 0)
{
lean_ctor_set(v___x_1001_, 8, v___x_1013_);
v___x_1015_ = v___x_1001_;
goto v_reusejp_1014_;
}
else
{
lean_object* v_reuseFailAlloc_1018_; 
v_reuseFailAlloc_1018_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_1018_, 0, v_env_991_);
lean_ctor_set(v_reuseFailAlloc_1018_, 1, v_nextMacroScope_992_);
lean_ctor_set(v_reuseFailAlloc_1018_, 2, v_ngen_993_);
lean_ctor_set(v_reuseFailAlloc_1018_, 3, v_auxDeclNGen_994_);
lean_ctor_set(v_reuseFailAlloc_1018_, 4, v_traceState_995_);
lean_ctor_set(v_reuseFailAlloc_1018_, 5, v_cache_996_);
lean_ctor_set(v_reuseFailAlloc_1018_, 6, v_recordedDeps_997_);
lean_ctor_set(v_reuseFailAlloc_1018_, 7, v_messages_998_);
lean_ctor_set(v_reuseFailAlloc_1018_, 8, v___x_1013_);
lean_ctor_set(v_reuseFailAlloc_1018_, 9, v_snapshotTasks_999_);
v___x_1015_ = v_reuseFailAlloc_1018_;
goto v_reusejp_1014_;
}
v_reusejp_1014_:
{
lean_object* v___x_1016_; uint8_t v_tag_1017_; 
v___x_1016_ = lean_st_ref_put(v___y_982_, v___x_1015_);
v_tag_1017_ = 0;
struct lean_results_1 _res = {v___x_1010_, v_tag_1017_};
return _res;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_pushInfoTree___at___00Lean_Elab_pushInfoLeaf___at___00Lean_MVarId_withReverted_spec__0_spec__0___redArg___boxed(lean_object* v_t_1022_, lean_object* v___y_1023_, lean_object* v___y_1024_){
_start:
{
lean_object* v_res_1025_; 
{
struct lean_results_1 _res = l_Lean_Elab_pushInfoTree___at___00Lean_Elab_pushInfoLeaf___at___00Lean_MVarId_withReverted_spec__0_spec__0___redArg(v_t_1022_, v___y_1023_);
v_res_1025_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1025_, 0, _res.v0);
}
lean_dec(v___y_1023_);
return v_res_1025_;
}
}
static lean_object* _init_l_Lean_Elab_pushInfoLeaf___at___00Lean_MVarId_withReverted_spec__0___closed__0(void){
_start:
{
lean_object* v___x_1026_; lean_object* v___x_1027_; lean_object* v___x_1028_; 
v___x_1026_ = lean_unsigned_to_nat(32u);
v___x_1027_ = lean_mk_empty_array_with_capacity(v___x_1026_);
v___x_1028_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1028_, 0, v___x_1027_);
return v___x_1028_;
}
}
static lean_object* _init_l_Lean_Elab_pushInfoLeaf___at___00Lean_MVarId_withReverted_spec__0___closed__1(void){
_start:
{
size_t v___x_1029_; lean_object* v___x_1030_; lean_object* v___x_1031_; lean_object* v___x_1032_; lean_object* v___x_1033_; lean_object* v___x_1034_; 
v___x_1029_ = ((size_t)5ULL);
v___x_1030_ = lean_unsigned_to_nat(0u);
v___x_1031_ = lean_unsigned_to_nat(32u);
v___x_1032_ = lean_mk_empty_array_with_capacity(v___x_1031_);
v___x_1033_ = lean_obj_once(&l_Lean_Elab_pushInfoLeaf___at___00Lean_MVarId_withReverted_spec__0___closed__0, &l_Lean_Elab_pushInfoLeaf___at___00Lean_MVarId_withReverted_spec__0___closed__0_once, _init_l_Lean_Elab_pushInfoLeaf___at___00Lean_MVarId_withReverted_spec__0___closed__0);
v___x_1034_ = lean_alloc_ctor(0, 4, sizeof(size_t)*1);
lean_ctor_set(v___x_1034_, 0, v___x_1033_);
lean_ctor_set(v___x_1034_, 1, v___x_1032_);
lean_ctor_set(v___x_1034_, 2, v___x_1030_);
lean_ctor_set(v___x_1034_, 3, v___x_1030_);
lean_ctor_set_usize(v___x_1034_, 4, v___x_1029_);
return v___x_1034_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_pushInfoLeaf___at___00Lean_MVarId_withReverted_spec__0(lean_object* v_t_1035_, lean_object* v___y_1036_, lean_object* v___y_1037_, lean_object* v___y_1038_, lean_object* v___y_1039_){
_start:
{
lean_object* v___x_1041_; lean_object* v_infoState_1042_; uint8_t v_enabled_1043_; 
v___x_1041_ = lean_st_ref_get(v___y_1039_);
v_infoState_1042_ = lean_ctor_get(v___x_1041_, 8);
lean_inc_ref(v_infoState_1042_);
lean_dec(v___x_1041_);
v_enabled_1043_ = lean_ctor_get_uint8(v_infoState_1042_, sizeof(void*)*3);
lean_dec_ref(v_infoState_1042_);
if (v_enabled_1043_ == 0)
{
lean_object* v___x_1044_; uint8_t v_tag_1045_; 
lean_dec_ref(v_t_1035_);
v___x_1044_ = lean_box(0);
v_tag_1045_ = 0;
struct lean_results_1 _res = {v___x_1044_, v_tag_1045_};
return _res;
}
else
{
lean_object* v___x_1046_; lean_object* v___x_1047_; 
v___x_1046_ = lean_obj_once(&l_Lean_Elab_pushInfoLeaf___at___00Lean_MVarId_withReverted_spec__0___closed__1, &l_Lean_Elab_pushInfoLeaf___at___00Lean_MVarId_withReverted_spec__0___closed__1_once, _init_l_Lean_Elab_pushInfoLeaf___at___00Lean_MVarId_withReverted_spec__0___closed__1);
v___x_1047_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1047_, 0, v_t_1035_);
lean_ctor_set(v___x_1047_, 1, v___x_1046_);
return l_Lean_Elab_pushInfoTree___at___00Lean_Elab_pushInfoLeaf___at___00Lean_MVarId_withReverted_spec__0_spec__0___redArg(v___x_1047_, v___y_1039_);
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_pushInfoLeaf___at___00Lean_MVarId_withReverted_spec__0___boxed(lean_object* v_t_1050_, lean_object* v___y_1051_, lean_object* v___y_1052_, lean_object* v___y_1053_, lean_object* v___y_1054_, lean_object* v___y_1055_){
_start:
{
lean_object* v_res_1056_; 
{
struct lean_results_1 _res = l_Lean_Elab_pushInfoLeaf___at___00Lean_MVarId_withReverted_spec__0(v_t_1050_, v___y_1051_, v___y_1052_, v___y_1053_, v___y_1054_);
v_res_1056_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1056_, 0, _res.v0);
}
lean_dec(v___y_1054_);
lean_dec_ref(v___y_1053_);
lean_dec(v___y_1052_);
lean_dec_ref(v___y_1051_);
return v_res_1056_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_MVarId_withReverted_spec__1(lean_object* v_as_1057_, size_t v_sz_1058_, size_t v_i_1059_, lean_object* v_b_1060_, lean_object* v___y_1061_, lean_object* v___y_1062_, lean_object* v___y_1063_, lean_object* v___y_1064_){
_start:
{
lean_object* v_a_1067_; uint8_t v___x_1072_; 
v___x_1072_ = lean_usize_dec_lt(v_i_1059_, v_sz_1058_);
if (v___x_1072_ == 0)
{
uint8_t v_tag_1073_; 
v_tag_1073_ = 0;
struct lean_results_1 _res = {v_b_1060_, v_tag_1073_};
return _res;
}
else
{
lean_object* v_array_1074_; lean_object* v_start_1075_; lean_object* v_stop_1076_; uint8_t v___x_1077_; 
v_array_1074_ = lean_ctor_get(v_b_1060_, 0);
v_start_1075_ = lean_ctor_get(v_b_1060_, 1);
v_stop_1076_ = lean_ctor_get(v_b_1060_, 2);
v___x_1077_ = lean_nat_dec_lt(v_start_1075_, v_stop_1076_);
if (v___x_1077_ == 0)
{
uint8_t v_tag_1078_; 
v_tag_1078_ = 0;
struct lean_results_1 _res = {v_b_1060_, v_tag_1078_};
return _res;
}
else
{
lean_object* v___x_1080_; uint8_t v_isShared_1081_; uint8_t v_isSharedCheck_1104_; 
lean_inc(v_stop_1076_);
lean_inc(v_start_1075_);
lean_inc_ref(v_array_1074_);
v_isSharedCheck_1104_ = !lean_is_exclusive(v_b_1060_);
if (v_isSharedCheck_1104_ == 0)
{
lean_object* v_unused_1105_; lean_object* v_unused_1106_; lean_object* v_unused_1107_; 
v_unused_1105_ = lean_ctor_get(v_b_1060_, 2);
lean_dec(v_unused_1105_);
v_unused_1106_ = lean_ctor_get(v_b_1060_, 1);
lean_dec(v_unused_1106_);
v_unused_1107_ = lean_ctor_get(v_b_1060_, 0);
lean_dec(v_unused_1107_);
v___x_1080_ = v_b_1060_;
v_isShared_1081_ = v_isSharedCheck_1104_;
goto v_resetjp_1079_;
}
else
{
lean_dec(v_b_1060_);
v___x_1080_ = lean_box(0);
v_isShared_1081_ = v_isSharedCheck_1104_;
goto v_resetjp_1079_;
}
v_resetjp_1079_:
{
lean_object* v_a_1082_; lean_object* v___x_1083_; lean_object* v___x_1084_; lean_object* v___x_1085_; lean_object* v___x_1087_; 
v_a_1082_ = lean_array_uget(v_as_1057_, v_i_1059_);
v___x_1083_ = lean_array_fget(v_array_1074_, v_start_1075_);
v___x_1084_ = lean_unsigned_to_nat(1u);
v___x_1085_ = lean_nat_add(v_start_1075_, v___x_1084_);
lean_dec(v_start_1075_);
if (v_isShared_1081_ == 0)
{
lean_ctor_set(v___x_1080_, 1, v___x_1085_);
v___x_1087_ = v___x_1080_;
goto v_reusejp_1086_;
}
else
{
lean_object* v_reuseFailAlloc_1103_; 
v_reuseFailAlloc_1103_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_1103_, 0, v_array_1074_);
lean_ctor_set(v_reuseFailAlloc_1103_, 1, v___x_1085_);
lean_ctor_set(v_reuseFailAlloc_1103_, 2, v_stop_1076_);
v___x_1087_ = v_reuseFailAlloc_1103_;
goto v_reusejp_1086_;
}
v_reusejp_1086_:
{
if (lean_obj_tag(v_a_1082_) == 1)
{
lean_object* v_val_1088_; lean_object* v___x_1090_; uint8_t v_isShared_1091_; uint8_t v_isSharedCheck_1102_; 
v_val_1088_ = lean_ctor_get(v_a_1082_, 0);
v_isSharedCheck_1102_ = !lean_is_exclusive(v_a_1082_);
if (v_isSharedCheck_1102_ == 0)
{
v___x_1090_ = v_a_1082_;
v_isShared_1091_ = v_isSharedCheck_1102_;
goto v_resetjp_1089_;
}
else
{
lean_inc(v_val_1088_);
lean_dec(v_a_1082_);
v___x_1090_ = lean_box(0);
v_isShared_1091_ = v_isSharedCheck_1102_;
goto v_resetjp_1089_;
}
v_resetjp_1089_:
{
lean_object* v___y_1092_; uint8_t v___y_1093_; 
lean_inc(v___x_1083_);
{
struct lean_results_1 _res = l_Lean_FVarId_getUserName___redArg(v___x_1083_, v___y_1061_, v___y_1063_, v___y_1064_);
v___y_1092_ = _res.v0;
v___y_1093_ = _res.v1;
}
if (v___y_1093_ == 0)
{
lean_object* v___x_1094_; lean_object* v___x_1096_; 
v___x_1094_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_1094_, 0, v___y_1092_);
lean_ctor_set(v___x_1094_, 1, v___x_1083_);
lean_ctor_set(v___x_1094_, 2, v_val_1088_);
if (v_isShared_1091_ == 0)
{
lean_ctor_set_tag(v___x_1090_, 11);
lean_ctor_set(v___x_1090_, 0, v___x_1094_);
v___x_1096_ = v___x_1090_;
goto v_reusejp_1095_;
}
else
{
lean_object* v_reuseFailAlloc_1100_; 
v_reuseFailAlloc_1100_ = lean_alloc_ctor(11, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1100_, 0, v___x_1094_);
v___x_1096_ = v_reuseFailAlloc_1100_;
goto v_reusejp_1095_;
}
v_reusejp_1095_:
{
lean_object* v___y_1097_; uint8_t v___y_1098_; 
{
struct lean_results_1 _res = l_Lean_Elab_pushInfoLeaf___at___00Lean_MVarId_withReverted_spec__0(v___x_1096_, v___y_1061_, v___y_1062_, v___y_1063_, v___y_1064_);
v___y_1097_ = _res.v0;
v___y_1098_ = _res.v1;
}
if (v___y_1098_ == 0)
{
lean_dec(v___y_1097_);
v_a_1067_ = v___x_1087_;
goto v___jp_1066_;
}
else
{
uint8_t v_tag_1099_; 
lean_dec_ref(v___x_1087_);
v_tag_1099_ = 1;
struct lean_results_1 _res = {v___y_1097_, v_tag_1099_};
return _res;
}
}
}
else
{
uint8_t v_tag_1101_; 
lean_del_object(v___x_1090_);
lean_dec(v_val_1088_);
lean_dec_ref(v___x_1087_);
lean_dec(v___x_1083_);
v_tag_1101_ = 1;
struct lean_results_1 _res = {v___y_1092_, v_tag_1101_};
return _res;
}
}
}
else
{
lean_dec(v___x_1083_);
lean_dec(v_a_1082_);
v_a_1067_ = v___x_1087_;
goto v___jp_1066_;
}
}
}
}
}
v___jp_1066_:
{
size_t v___x_1068_; size_t v___x_1069_; 
v___x_1068_ = ((size_t)1ULL);
v___x_1069_ = lean_usize_add(v_i_1059_, v___x_1068_);
v_i_1059_ = v___x_1069_;
v_b_1060_ = v_a_1067_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_MVarId_withReverted_spec__1___boxed(lean_object* v_as_1108_, lean_object* v_sz_1109_, lean_object* v_i_1110_, lean_object* v_b_1111_, lean_object* v___y_1112_, lean_object* v___y_1113_, lean_object* v___y_1114_, lean_object* v___y_1115_, lean_object* v___y_1116_){
_start:
{
size_t v_sz_boxed_1117_; size_t v_i_boxed_1118_; lean_object* v_res_1119_; 
v_sz_boxed_1117_ = lean_unbox_usize(v_sz_1109_);
lean_dec(v_sz_1109_);
v_i_boxed_1118_ = lean_unbox_usize(v_i_1110_);
lean_dec(v_i_1110_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_MVarId_withReverted_spec__1(v_as_1108_, v_sz_boxed_1117_, v_i_boxed_1118_, v_b_1111_, v___y_1112_, v___y_1113_, v___y_1114_, v___y_1115_);
v_res_1119_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1119_, 0, _res.v0);
}
lean_dec(v___y_1115_);
lean_dec_ref(v___y_1114_);
lean_dec(v___y_1113_);
lean_dec_ref(v___y_1112_);
lean_dec_ref(v_as_1108_);
return v_res_1119_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_withReverted___redArg___lam__0(lean_object* v_fst_1120_, size_t v_sz_1121_, size_t v___x_1122_, lean_object* v___x_1123_, lean_object* v___y_1124_, lean_object* v___y_1125_, lean_object* v___y_1126_, lean_object* v___y_1127_){
_start:
{
lean_object* v___y_1129_; uint8_t v___y_1130_; 
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_MVarId_withReverted_spec__1(v_fst_1120_, v_sz_1121_, v___x_1122_, v___x_1123_, v___y_1124_, v___y_1125_, v___y_1126_, v___y_1127_);
v___y_1129_ = _res.v0;
v___y_1130_ = _res.v1;
}
if (v___y_1130_ == 0)
{
lean_object* v___x_1131_; uint8_t v_tag_1132_; 
lean_dec(v___y_1129_);
v___x_1131_ = lean_box(0);
v_tag_1132_ = 0;
struct lean_results_1 _res = {v___x_1131_, v_tag_1132_};
return _res;
}
else
{
uint8_t v_tag_1133_; 
v_tag_1133_ = 1;
struct lean_results_1 _res = {v___y_1129_, v_tag_1133_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_withReverted___redArg___lam__0___boxed(lean_object* v_fst_1134_, lean_object* v_sz_1135_, lean_object* v___x_1136_, lean_object* v___x_1137_, lean_object* v___y_1138_, lean_object* v___y_1139_, lean_object* v___y_1140_, lean_object* v___y_1141_, lean_object* v___y_1142_){
_start:
{
size_t v_sz_boxed_1143_; size_t v___x_2763__boxed_1144_; lean_object* v_res_1145_; 
v_sz_boxed_1143_ = lean_unbox_usize(v_sz_1135_);
lean_dec(v_sz_1135_);
v___x_2763__boxed_1144_ = lean_unbox_usize(v___x_1136_);
lean_dec(v___x_1136_);
{
struct lean_results_1 _res = l_Lean_MVarId_withReverted___redArg___lam__0(v_fst_1134_, v_sz_boxed_1143_, v___x_2763__boxed_1144_, v___x_1137_, v___y_1138_, v___y_1139_, v___y_1140_, v___y_1141_);
v_res_1145_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1145_, 0, _res.v0);
}
lean_dec(v___y_1141_);
lean_dec_ref(v___y_1140_);
lean_dec(v___y_1139_);
lean_dec_ref(v___y_1138_);
lean_dec_ref(v_fst_1134_);
return v_res_1145_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_withReverted___redArg(lean_object* v_mvarId_1148_, lean_object* v_fvarIds_1149_, lean_object* v_k_1150_, uint8_t v_clearAuxDeclsInsteadOfRevert_1151_, lean_object* v_a_1152_, lean_object* v_a_1153_, lean_object* v_a_1154_, lean_object* v_a_1155_){
_start:
{
uint8_t v___x_1157_; lean_object* v___y_1158_; uint8_t v___y_1159_; 
v___x_1157_ = 1;
{
struct lean_results_1 _res = l_Lean_MVarId_revert(v_mvarId_1148_, v_fvarIds_1149_, v___x_1157_, v_clearAuxDeclsInsteadOfRevert_1151_, v_a_1152_, v_a_1153_, v_a_1154_, v_a_1155_);
v___y_1158_ = _res.v0;
v___y_1159_ = _res.v1;
}
if (v___y_1159_ == 0)
{
lean_object* v_fst_1160_; lean_object* v_snd_1161_; lean_object* v___x_1162_; 
v_fst_1160_ = lean_ctor_get(v___y_1158_, 0);
lean_inc(v_fst_1160_);
v_snd_1161_ = lean_ctor_get(v___y_1158_, 1);
lean_inc(v_snd_1161_);
lean_dec(v___y_1158_);
lean_inc(v_a_1155_);
lean_inc_ref(v_a_1154_);
lean_inc(v_a_1153_);
lean_inc_ref(v_a_1152_);
v___x_1162_ = lean_apply_7(v_k_1150_, v_snd_1161_, v_fst_1160_, v_a_1152_, v_a_1153_, v_a_1154_, v_a_1155_, lean_box(0));
if (lean_ptr_tag(v___x_1162_) == 0)
{
lean_object* v_a_1163_; lean_object* v_snd_1164_; lean_object* v_fst_1165_; lean_object* v_fst_1166_; lean_object* v_snd_1167_; lean_object* v___x_1168_; lean_object* v___x_1169_; uint8_t v___x_1170_; lean_object* v___y_1171_; uint8_t v___y_1172_; 
v_a_1163_ = lean_ctor_get(v___x_1162_, 0);
lean_inc(v_a_1163_);
lean_dec_ref_known(v___x_1162_, 1);
v_snd_1164_ = lean_ctor_get(v_a_1163_, 1);
lean_inc(v_snd_1164_);
v_fst_1165_ = lean_ctor_get(v_a_1163_, 0);
lean_inc(v_fst_1165_);
lean_dec(v_a_1163_);
v_fst_1166_ = lean_ctor_get(v_snd_1164_, 0);
lean_inc(v_fst_1166_);
v_snd_1167_ = lean_ctor_get(v_snd_1164_, 1);
lean_inc(v_snd_1167_);
lean_dec(v_snd_1164_);
v___x_1168_ = lean_array_get_size(v_fst_1166_);
v___x_1169_ = lean_box(0);
v___x_1170_ = 0;
{
struct lean_results_1 _res = l_Lean_Meta_introNCore(v_snd_1167_, v___x_1168_, v___x_1169_, v___x_1170_, v___x_1157_, v_a_1152_, v_a_1153_, v_a_1154_, v_a_1155_);
v___y_1171_ = _res.v0;
v___y_1172_ = _res.v1;
}
if (v___y_1172_ == 0)
{
lean_object* v_fst_1173_; lean_object* v_snd_1174_; lean_object* v___x_1176_; uint8_t v_isShared_1177_; uint8_t v_isSharedCheck_1192_; 
v_fst_1173_ = lean_ctor_get(v___y_1171_, 0);
v_snd_1174_ = lean_ctor_get(v___y_1171_, 1);
v_isSharedCheck_1192_ = !lean_is_exclusive(v___y_1171_);
if (v_isSharedCheck_1192_ == 0)
{
v___x_1176_ = v___y_1171_;
v_isShared_1177_ = v_isSharedCheck_1192_;
goto v_resetjp_1175_;
}
else
{
lean_inc(v_snd_1174_);
lean_inc(v_fst_1173_);
lean_dec(v___y_1171_);
v___x_1176_ = lean_box(0);
v_isShared_1177_ = v_isSharedCheck_1192_;
goto v_resetjp_1175_;
}
v_resetjp_1175_:
{
lean_object* v___x_1178_; lean_object* v___x_1179_; lean_object* v___x_1180_; size_t v_sz_1181_; lean_object* v___x_1182_; lean_object* v___x_1183_; lean_object* v___f_1184_; lean_object* v___y_1185_; uint8_t v___y_1186_; 
v___x_1178_ = lean_unsigned_to_nat(0u);
v___x_1179_ = lean_array_get_size(v_fst_1173_);
v___x_1180_ = l_Array_toSubarray___redArg(v_fst_1173_, v___x_1178_, v___x_1179_);
v_sz_1181_ = lean_array_size(v_fst_1166_);
v___x_1182_ = lean_box_usize(v_sz_1181_);
v___x_1183_ = ((lean_object*)(l_Lean_MVarId_withReverted___redArg___boxed__const__1));
v___f_1184_ = lean_alloc_closure((void*)(l_Lean_MVarId_withReverted___redArg___lam__0___boxed), 9, 4);
lean_closure_set(v___f_1184_, 0, v_fst_1166_);
lean_closure_set(v___f_1184_, 1, v___x_1182_);
lean_closure_set(v___f_1184_, 2, v___x_1183_);
lean_closure_set(v___f_1184_, 3, v___x_1180_);
lean_inc(v_snd_1174_);
{
struct lean_results_1 _res = l_Lean_MVarId_withContext___at___00Lean_MVarId_replaceTargetEq_spec__1___redArg(v_snd_1174_, v___f_1184_, v_a_1152_, v_a_1153_, v_a_1154_, v_a_1155_);
v___y_1185_ = _res.v0;
v___y_1186_ = _res.v1;
}
if (v___y_1186_ == 0)
{
lean_object* v___x_1188_; 
lean_dec(v___y_1185_);
if (v_isShared_1177_ == 0)
{
lean_ctor_set(v___x_1176_, 0, v_fst_1165_);
v___x_1188_ = v___x_1176_;
goto v_reusejp_1187_;
}
else
{
lean_object* v_reuseFailAlloc_1190_; 
v_reuseFailAlloc_1190_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1190_, 0, v_fst_1165_);
lean_ctor_set(v_reuseFailAlloc_1190_, 1, v_snd_1174_);
v___x_1188_ = v_reuseFailAlloc_1190_;
goto v_reusejp_1187_;
}
v_reusejp_1187_:
{
uint8_t v_tag_1189_; 
v_tag_1189_ = 0;
struct lean_results_1 _res = {v___x_1188_, v_tag_1189_};
return _res;
}
}
else
{
uint8_t v_tag_1191_; 
lean_del_object(v___x_1176_);
lean_dec(v_snd_1174_);
lean_dec(v_fst_1165_);
v_tag_1191_ = 1;
struct lean_results_1 _res = {v___y_1185_, v_tag_1191_};
return _res;
}
}
}
else
{
uint8_t v_tag_1193_; 
lean_dec(v_fst_1166_);
lean_dec(v_fst_1165_);
v_tag_1193_ = 1;
struct lean_results_1 _res = {v___y_1171_, v_tag_1193_};
return _res;
}
}
else
{
lean_object* v_a_1194_; uint8_t v_tag_1195_; 
v_a_1194_ = lean_ctor_get(v___x_1162_, 0);
lean_inc(v_a_1194_);
lean_dec_ref_known(v___x_1162_, 1);
v_tag_1195_ = 1;
struct lean_results_1 _res = {v_a_1194_, v_tag_1195_};
return _res;
}
}
else
{
uint8_t v_tag_1196_; 
lean_dec_ref(v_k_1150_);
v_tag_1196_ = 1;
struct lean_results_1 _res = {v___y_1158_, v_tag_1196_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_withReverted___redArg___boxed(lean_object* v_mvarId_1197_, lean_object* v_fvarIds_1198_, lean_object* v_k_1199_, lean_object* v_clearAuxDeclsInsteadOfRevert_1200_, lean_object* v_a_1201_, lean_object* v_a_1202_, lean_object* v_a_1203_, lean_object* v_a_1204_, lean_object* v_a_1205_){
_start:
{
uint8_t v_clearAuxDeclsInsteadOfRevert_boxed_1206_; lean_object* v_res_1207_; 
v_clearAuxDeclsInsteadOfRevert_boxed_1206_ = lean_unbox(v_clearAuxDeclsInsteadOfRevert_1200_);
{
struct lean_results_1 _res = l_Lean_MVarId_withReverted___redArg(v_mvarId_1197_, v_fvarIds_1198_, v_k_1199_, v_clearAuxDeclsInsteadOfRevert_boxed_1206_, v_a_1201_, v_a_1202_, v_a_1203_, v_a_1204_);
v_res_1207_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1207_, 0, _res.v0);
}
lean_dec(v_a_1204_);
lean_dec_ref(v_a_1203_);
lean_dec(v_a_1202_);
lean_dec_ref(v_a_1201_);
return v_res_1207_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_withReverted(lean_object* v_00_u03b1_1208_, lean_object* v_mvarId_1209_, lean_object* v_fvarIds_1210_, lean_object* v_k_1211_, uint8_t v_clearAuxDeclsInsteadOfRevert_1212_, lean_object* v_a_1213_, lean_object* v_a_1214_, lean_object* v_a_1215_, lean_object* v_a_1216_){
_start:
{
return l_Lean_MVarId_withReverted___redArg(v_mvarId_1209_, v_fvarIds_1210_, v_k_1211_, v_clearAuxDeclsInsteadOfRevert_1212_, v_a_1213_, v_a_1214_, v_a_1215_, v_a_1216_);
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_withReverted___boxed(lean_object* v_00_u03b1_1220_, lean_object* v_mvarId_1221_, lean_object* v_fvarIds_1222_, lean_object* v_k_1223_, lean_object* v_clearAuxDeclsInsteadOfRevert_1224_, lean_object* v_a_1225_, lean_object* v_a_1226_, lean_object* v_a_1227_, lean_object* v_a_1228_, lean_object* v_a_1229_){
_start:
{
uint8_t v_clearAuxDeclsInsteadOfRevert_boxed_1230_; lean_object* v_res_1231_; 
v_clearAuxDeclsInsteadOfRevert_boxed_1230_ = lean_unbox(v_clearAuxDeclsInsteadOfRevert_1224_);
{
struct lean_results_1 _res = l_Lean_MVarId_withReverted(v_00_u03b1_1220_, v_mvarId_1221_, v_fvarIds_1222_, v_k_1223_, v_clearAuxDeclsInsteadOfRevert_boxed_1230_, v_a_1225_, v_a_1226_, v_a_1227_, v_a_1228_);
v_res_1231_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1231_, 0, _res.v0);
}
lean_dec(v_a_1228_);
lean_dec_ref(v_a_1227_);
lean_dec(v_a_1226_);
lean_dec_ref(v_a_1225_);
return v_res_1231_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_pushInfoTree___at___00Lean_Elab_pushInfoLeaf___at___00Lean_MVarId_withReverted_spec__0_spec__0(lean_object* v_t_1232_, lean_object* v___y_1233_, lean_object* v___y_1234_, lean_object* v___y_1235_, lean_object* v___y_1236_){
_start:
{
return l_Lean_Elab_pushInfoTree___at___00Lean_Elab_pushInfoLeaf___at___00Lean_MVarId_withReverted_spec__0_spec__0___redArg(v_t_1232_, v___y_1236_);
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_pushInfoTree___at___00Lean_Elab_pushInfoLeaf___at___00Lean_MVarId_withReverted_spec__0_spec__0___boxed(lean_object* v_t_1240_, lean_object* v___y_1241_, lean_object* v___y_1242_, lean_object* v___y_1243_, lean_object* v___y_1244_, lean_object* v___y_1245_){
_start:
{
lean_object* v_res_1246_; 
{
struct lean_results_1 _res = l_Lean_Elab_pushInfoTree___at___00Lean_Elab_pushInfoLeaf___at___00Lean_MVarId_withReverted_spec__0_spec__0(v_t_1240_, v___y_1241_, v___y_1242_, v___y_1243_, v___y_1244_);
v_res_1246_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1246_, 0, _res.v0);
}
lean_dec(v___y_1244_);
lean_dec_ref(v___y_1243_);
lean_dec(v___y_1242_);
lean_dec_ref(v___y_1241_);
return v_res_1246_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_withRevertedFrom___redArg(lean_object* v_mvarId_1247_, lean_object* v_fvarId_1248_, lean_object* v_k_1249_, lean_object* v_a_1250_, lean_object* v_a_1251_, lean_object* v_a_1252_, lean_object* v_a_1253_){
_start:
{
lean_object* v___y_1255_; uint8_t v___y_1256_; 
{
struct lean_results_1 _res = l_Lean_MVarId_revertFrom(v_mvarId_1247_, v_fvarId_1248_, v_a_1250_, v_a_1251_, v_a_1252_, v_a_1253_);
v___y_1255_ = _res.v0;
v___y_1256_ = _res.v1;
}
if (v___y_1256_ == 0)
{
lean_object* v_fst_1257_; lean_object* v_snd_1258_; lean_object* v___x_1259_; 
v_fst_1257_ = lean_ctor_get(v___y_1255_, 0);
lean_inc(v_fst_1257_);
v_snd_1258_ = lean_ctor_get(v___y_1255_, 1);
lean_inc(v_snd_1258_);
lean_dec(v___y_1255_);
lean_inc(v_a_1253_);
lean_inc_ref(v_a_1252_);
lean_inc(v_a_1251_);
lean_inc_ref(v_a_1250_);
v___x_1259_ = lean_apply_7(v_k_1249_, v_snd_1258_, v_fst_1257_, v_a_1250_, v_a_1251_, v_a_1252_, v_a_1253_, lean_box(0));
if (lean_ptr_tag(v___x_1259_) == 0)
{
lean_object* v_a_1260_; lean_object* v_snd_1261_; lean_object* v_fst_1262_; lean_object* v_fst_1263_; lean_object* v_snd_1264_; lean_object* v___x_1265_; lean_object* v___x_1266_; uint8_t v___x_1267_; uint8_t v___x_1268_; lean_object* v___y_1269_; uint8_t v___y_1270_; 
v_a_1260_ = lean_ctor_get(v___x_1259_, 0);
lean_inc(v_a_1260_);
lean_dec_ref_known(v___x_1259_, 1);
v_snd_1261_ = lean_ctor_get(v_a_1260_, 1);
lean_inc(v_snd_1261_);
v_fst_1262_ = lean_ctor_get(v_a_1260_, 0);
lean_inc(v_fst_1262_);
lean_dec(v_a_1260_);
v_fst_1263_ = lean_ctor_get(v_snd_1261_, 0);
lean_inc(v_fst_1263_);
v_snd_1264_ = lean_ctor_get(v_snd_1261_, 1);
lean_inc(v_snd_1264_);
lean_dec(v_snd_1261_);
v___x_1265_ = lean_array_get_size(v_fst_1263_);
v___x_1266_ = lean_box(0);
v___x_1267_ = 0;
v___x_1268_ = 1;
{
struct lean_results_1 _res = l_Lean_Meta_introNCore(v_snd_1264_, v___x_1265_, v___x_1266_, v___x_1267_, v___x_1268_, v_a_1250_, v_a_1251_, v_a_1252_, v_a_1253_);
v___y_1269_ = _res.v0;
v___y_1270_ = _res.v1;
}
if (v___y_1270_ == 0)
{
lean_object* v_fst_1271_; lean_object* v_snd_1272_; lean_object* v___x_1274_; uint8_t v_isShared_1275_; uint8_t v_isSharedCheck_1290_; 
v_fst_1271_ = lean_ctor_get(v___y_1269_, 0);
v_snd_1272_ = lean_ctor_get(v___y_1269_, 1);
v_isSharedCheck_1290_ = !lean_is_exclusive(v___y_1269_);
if (v_isSharedCheck_1290_ == 0)
{
v___x_1274_ = v___y_1269_;
v_isShared_1275_ = v_isSharedCheck_1290_;
goto v_resetjp_1273_;
}
else
{
lean_inc(v_snd_1272_);
lean_inc(v_fst_1271_);
lean_dec(v___y_1269_);
v___x_1274_ = lean_box(0);
v_isShared_1275_ = v_isSharedCheck_1290_;
goto v_resetjp_1273_;
}
v_resetjp_1273_:
{
lean_object* v___x_1276_; lean_object* v___x_1277_; lean_object* v___x_1278_; size_t v_sz_1279_; lean_object* v___x_1280_; lean_object* v___x_1281_; lean_object* v___f_1282_; lean_object* v___y_1283_; uint8_t v___y_1284_; 
v___x_1276_ = lean_unsigned_to_nat(0u);
v___x_1277_ = lean_array_get_size(v_fst_1271_);
v___x_1278_ = l_Array_toSubarray___redArg(v_fst_1271_, v___x_1276_, v___x_1277_);
v_sz_1279_ = lean_array_size(v_fst_1263_);
v___x_1280_ = lean_box_usize(v_sz_1279_);
v___x_1281_ = ((lean_object*)(l_Lean_MVarId_withReverted___redArg___boxed__const__1));
v___f_1282_ = lean_alloc_closure((void*)(l_Lean_MVarId_withReverted___redArg___lam__0___boxed), 9, 4);
lean_closure_set(v___f_1282_, 0, v_fst_1263_);
lean_closure_set(v___f_1282_, 1, v___x_1280_);
lean_closure_set(v___f_1282_, 2, v___x_1281_);
lean_closure_set(v___f_1282_, 3, v___x_1278_);
lean_inc(v_snd_1272_);
{
struct lean_results_1 _res = l_Lean_MVarId_withContext___at___00Lean_MVarId_replaceTargetEq_spec__1___redArg(v_snd_1272_, v___f_1282_, v_a_1250_, v_a_1251_, v_a_1252_, v_a_1253_);
v___y_1283_ = _res.v0;
v___y_1284_ = _res.v1;
}
if (v___y_1284_ == 0)
{
lean_object* v___x_1286_; 
lean_dec(v___y_1283_);
if (v_isShared_1275_ == 0)
{
lean_ctor_set(v___x_1274_, 0, v_fst_1262_);
v___x_1286_ = v___x_1274_;
goto v_reusejp_1285_;
}
else
{
lean_object* v_reuseFailAlloc_1288_; 
v_reuseFailAlloc_1288_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1288_, 0, v_fst_1262_);
lean_ctor_set(v_reuseFailAlloc_1288_, 1, v_snd_1272_);
v___x_1286_ = v_reuseFailAlloc_1288_;
goto v_reusejp_1285_;
}
v_reusejp_1285_:
{
uint8_t v_tag_1287_; 
v_tag_1287_ = 0;
struct lean_results_1 _res = {v___x_1286_, v_tag_1287_};
return _res;
}
}
else
{
uint8_t v_tag_1289_; 
lean_del_object(v___x_1274_);
lean_dec(v_snd_1272_);
lean_dec(v_fst_1262_);
v_tag_1289_ = 1;
struct lean_results_1 _res = {v___y_1283_, v_tag_1289_};
return _res;
}
}
}
else
{
uint8_t v_tag_1291_; 
lean_dec(v_fst_1263_);
lean_dec(v_fst_1262_);
v_tag_1291_ = 1;
struct lean_results_1 _res = {v___y_1269_, v_tag_1291_};
return _res;
}
}
else
{
lean_object* v_a_1292_; uint8_t v_tag_1293_; 
v_a_1292_ = lean_ctor_get(v___x_1259_, 0);
lean_inc(v_a_1292_);
lean_dec_ref_known(v___x_1259_, 1);
v_tag_1293_ = 1;
struct lean_results_1 _res = {v_a_1292_, v_tag_1293_};
return _res;
}
}
else
{
uint8_t v_tag_1294_; 
lean_dec_ref(v_k_1249_);
v_tag_1294_ = 1;
struct lean_results_1 _res = {v___y_1255_, v_tag_1294_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_withRevertedFrom___redArg___boxed(lean_object* v_mvarId_1295_, lean_object* v_fvarId_1296_, lean_object* v_k_1297_, lean_object* v_a_1298_, lean_object* v_a_1299_, lean_object* v_a_1300_, lean_object* v_a_1301_, lean_object* v_a_1302_){
_start:
{
lean_object* v_res_1303_; 
{
struct lean_results_1 _res = l_Lean_MVarId_withRevertedFrom___redArg(v_mvarId_1295_, v_fvarId_1296_, v_k_1297_, v_a_1298_, v_a_1299_, v_a_1300_, v_a_1301_);
v_res_1303_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1303_, 0, _res.v0);
}
lean_dec(v_a_1301_);
lean_dec_ref(v_a_1300_);
lean_dec(v_a_1299_);
lean_dec_ref(v_a_1298_);
return v_res_1303_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_withRevertedFrom(lean_object* v_00_u03b1_1304_, lean_object* v_mvarId_1305_, lean_object* v_fvarId_1306_, lean_object* v_k_1307_, lean_object* v_a_1308_, lean_object* v_a_1309_, lean_object* v_a_1310_, lean_object* v_a_1311_){
_start:
{
return l_Lean_MVarId_withRevertedFrom___redArg(v_mvarId_1305_, v_fvarId_1306_, v_k_1307_, v_a_1308_, v_a_1309_, v_a_1310_, v_a_1311_);
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_withRevertedFrom___boxed(lean_object* v_00_u03b1_1315_, lean_object* v_mvarId_1316_, lean_object* v_fvarId_1317_, lean_object* v_k_1318_, lean_object* v_a_1319_, lean_object* v_a_1320_, lean_object* v_a_1321_, lean_object* v_a_1322_, lean_object* v_a_1323_){
_start:
{
lean_object* v_res_1324_; 
{
struct lean_results_1 _res = l_Lean_MVarId_withRevertedFrom(v_00_u03b1_1315_, v_mvarId_1316_, v_fvarId_1317_, v_k_1318_, v_a_1319_, v_a_1320_, v_a_1321_, v_a_1322_);
v_res_1324_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1324_, 0, _res.v0);
}
lean_dec(v_a_1322_);
lean_dec_ref(v_a_1321_);
lean_dec(v_a_1320_);
lean_dec_ref(v_a_1319_);
return v_res_1324_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_changeLocalDecl___lam__0(uint8_t v_checkDefEq_1325_, lean_object* v_typeNew_1326_, lean_object* v_mvarId_1327_, lean_object* v___x_1328_, lean_object* v_typeOld_1329_, lean_object* v___y_1330_, lean_object* v___y_1331_, lean_object* v___y_1332_, lean_object* v___y_1333_){
_start:
{
if (v_checkDefEq_1325_ == 0)
{
lean_object* v___x_1335_; uint8_t v_tag_1336_; 
lean_dec_ref(v_typeOld_1329_);
lean_dec(v___x_1328_);
lean_dec(v_mvarId_1327_);
lean_dec_ref(v_typeNew_1326_);
v___x_1335_ = lean_box(0);
v_tag_1336_ = 0;
struct lean_results_1 _res = {v___x_1335_, v_tag_1336_};
return _res;
}
else
{
lean_object* v___y_1337_; uint8_t v___y_1338_; 
lean_inc_ref(v_typeOld_1329_);
lean_inc_ref(v_typeNew_1326_);
{
struct lean_results_1 _res = l_Lean_Meta_isExprDefEq(v_typeNew_1326_, v_typeOld_1329_, v___y_1330_, v___y_1331_, v___y_1332_, v___y_1333_);
v___y_1337_ = _res.v0;
v___y_1338_ = _res.v1;
}
if (v___y_1338_ == 0)
{
uint8_t v___x_1339_; 
v___x_1339_ = lean_unbox(v___y_1337_);
lean_dec(v___y_1337_);
if (v___x_1339_ == 0)
{
lean_object* v___x_1340_; lean_object* v___x_1341_; lean_object* v___x_1342_; lean_object* v___x_1343_; lean_object* v___x_1344_; lean_object* v___x_1345_; lean_object* v___x_1346_; lean_object* v___x_1347_; lean_object* v___x_1348_; lean_object* v___y_1349_; uint8_t v___y_1350_; 
v___x_1340_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1340_, 0, v_mvarId_1327_);
v___x_1341_ = lean_obj_once(&l_Lean_MVarId_change___lam__0___closed__1, &l_Lean_MVarId_change___lam__0___closed__1_once, _init_l_Lean_MVarId_change___lam__0___closed__1);
v___x_1342_ = l_Lean_indentExpr(v_typeNew_1326_);
v___x_1343_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1343_, 0, v___x_1341_);
lean_ctor_set(v___x_1343_, 1, v___x_1342_);
v___x_1344_ = lean_obj_once(&l_Lean_MVarId_change___lam__0___closed__3, &l_Lean_MVarId_change___lam__0___closed__3_once, _init_l_Lean_MVarId_change___lam__0___closed__3);
v___x_1345_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1345_, 0, v___x_1343_);
lean_ctor_set(v___x_1345_, 1, v___x_1344_);
v___x_1346_ = l_Lean_indentExpr(v_typeOld_1329_);
v___x_1347_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1347_, 0, v___x_1345_);
lean_ctor_set(v___x_1347_, 1, v___x_1346_);
v___x_1348_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1348_, 0, v___x_1347_);
{
struct lean_results_1 _res = l_Lean_Meta_throwTacticEx___redArg(v___x_1328_, v___x_1340_, v___x_1348_, v___y_1330_, v___y_1331_, v___y_1332_, v___y_1333_);
v___y_1349_ = _res.v0;
v___y_1350_ = _res.v1;
}
lean_dec_ref_known(v___x_1348_, 1);
struct lean_results_1 _res = {v___y_1349_, v___y_1350_};
return _res;
}
else
{
lean_object* v___x_1351_; uint8_t v_tag_1352_; 
lean_dec_ref(v_typeOld_1329_);
lean_dec(v___x_1328_);
lean_dec(v_mvarId_1327_);
lean_dec_ref(v_typeNew_1326_);
v___x_1351_ = lean_box(0);
v_tag_1352_ = 0;
struct lean_results_1 _res = {v___x_1351_, v_tag_1352_};
return _res;
}
}
else
{
uint8_t v_tag_1353_; 
lean_dec_ref(v_typeOld_1329_);
lean_dec(v___x_1328_);
lean_dec(v_mvarId_1327_);
lean_dec_ref(v_typeNew_1326_);
v_tag_1353_ = 1;
struct lean_results_1 _res = {v___y_1337_, v_tag_1353_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_changeLocalDecl___lam__0___boxed(lean_object* v_checkDefEq_1354_, lean_object* v_typeNew_1355_, lean_object* v_mvarId_1356_, lean_object* v___x_1357_, lean_object* v_typeOld_1358_, lean_object* v___y_1359_, lean_object* v___y_1360_, lean_object* v___y_1361_, lean_object* v___y_1362_, lean_object* v___y_1363_){
_start:
{
uint8_t v_checkDefEq_boxed_1364_; lean_object* v_res_1365_; 
v_checkDefEq_boxed_1364_ = lean_unbox(v_checkDefEq_1354_);
{
struct lean_results_1 _res = l_Lean_MVarId_changeLocalDecl___lam__0(v_checkDefEq_boxed_1364_, v_typeNew_1355_, v_mvarId_1356_, v___x_1357_, v_typeOld_1358_, v___y_1359_, v___y_1360_, v___y_1361_, v___y_1362_);
v_res_1365_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1365_, 0, _res.v0);
}
lean_dec(v___y_1362_);
lean_dec_ref(v___y_1361_);
lean_dec(v___y_1360_);
lean_dec_ref(v___y_1359_);
return v_res_1365_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_MVarId_changeLocalDecl_spec__0(size_t v_sz_1366_, size_t v_i_1367_, lean_object* v_bs_1368_){
_start:
{
uint8_t v___x_1369_; 
v___x_1369_ = lean_usize_dec_lt(v_i_1367_, v_sz_1366_);
if (v___x_1369_ == 0)
{
return v_bs_1368_;
}
else
{
lean_object* v_v_1370_; lean_object* v___x_1371_; lean_object* v_bs_x27_1372_; lean_object* v___x_1373_; size_t v___x_1374_; size_t v___x_1375_; lean_object* v___x_1376_; 
v_v_1370_ = lean_array_uget(v_bs_1368_, v_i_1367_);
v___x_1371_ = lean_unsigned_to_nat(0u);
v_bs_x27_1372_ = lean_array_uset(v_bs_1368_, v_i_1367_, v___x_1371_);
v___x_1373_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1373_, 0, v_v_1370_);
v___x_1374_ = ((size_t)1ULL);
v___x_1375_ = lean_usize_add(v_i_1367_, v___x_1374_);
v___x_1376_ = lean_array_uset(v_bs_x27_1372_, v_i_1367_, v___x_1373_);
v_i_1367_ = v___x_1375_;
v_bs_1368_ = v___x_1376_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_MVarId_changeLocalDecl_spec__0___boxed(lean_object* v_sz_1378_, lean_object* v_i_1379_, lean_object* v_bs_1380_){
_start:
{
size_t v_sz_boxed_1381_; size_t v_i_boxed_1382_; lean_object* v_res_1383_; 
v_sz_boxed_1381_ = lean_unbox_usize(v_sz_1378_);
lean_dec(v_sz_1378_);
v_i_boxed_1382_ = lean_unbox_usize(v_i_1379_);
lean_dec(v_i_1379_);
v_res_1383_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_MVarId_changeLocalDecl_spec__0(v_sz_boxed_1381_, v_i_boxed_1382_, v_bs_1380_);
return v_res_1383_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_changeLocalDecl___lam__1(lean_object* v_mvarId_1384_, lean_object* v_fvars_1385_, lean_object* v_targetNew_1386_, lean_object* v___y_1387_, lean_object* v___y_1388_, lean_object* v___y_1389_, lean_object* v___y_1390_){
_start:
{
lean_object* v___y_1392_; uint8_t v___y_1393_; 
{
struct lean_results_1 _res = l_Lean_MVarId_replaceTargetDefEq(v_mvarId_1384_, v_targetNew_1386_, v___y_1387_, v___y_1388_, v___y_1389_, v___y_1390_);
v___y_1392_ = _res.v0;
v___y_1393_ = _res.v1;
}
if (v___y_1393_ == 0)
{
lean_object* v___x_1394_; size_t v_sz_1395_; size_t v___x_1396_; lean_object* v___x_1397_; lean_object* v___x_1398_; lean_object* v___x_1399_; uint8_t v_tag_1400_; 
v___x_1394_ = lean_box(0);
v_sz_1395_ = lean_array_size(v_fvars_1385_);
v___x_1396_ = ((size_t)0ULL);
v___x_1397_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_MVarId_changeLocalDecl_spec__0(v_sz_1395_, v___x_1396_, v_fvars_1385_);
v___x_1398_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1398_, 0, v___x_1397_);
lean_ctor_set(v___x_1398_, 1, v___y_1392_);
v___x_1399_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1399_, 0, v___x_1394_);
lean_ctor_set(v___x_1399_, 1, v___x_1398_);
v_tag_1400_ = 0;
struct lean_results_1 _res = {v___x_1399_, v_tag_1400_};
return _res;
}
else
{
uint8_t v_tag_1401_; 
lean_dec_ref(v_fvars_1385_);
v_tag_1401_ = 1;
struct lean_results_1 _res = {v___y_1392_, v_tag_1401_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_changeLocalDecl___lam__1___boxed(lean_object* v_mvarId_1402_, lean_object* v_fvars_1403_, lean_object* v_targetNew_1404_, lean_object* v___y_1405_, lean_object* v___y_1406_, lean_object* v___y_1407_, lean_object* v___y_1408_, lean_object* v___y_1409_){
_start:
{
lean_object* v_res_1410_; 
{
struct lean_results_1 _res = l_Lean_MVarId_changeLocalDecl___lam__1(v_mvarId_1402_, v_fvars_1403_, v_targetNew_1404_, v___y_1405_, v___y_1406_, v___y_1407_, v___y_1408_);
v_res_1410_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1410_, 0, _res.v0);
}
lean_dec(v___y_1408_);
lean_dec_ref(v___y_1407_);
lean_dec(v___y_1406_);
lean_dec_ref(v___y_1405_);
return v_res_1410_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_changeLocalDecl___lam__2(lean_object* v_mvarId_1418_, lean_object* v___f_1419_, lean_object* v_typeNew_1420_, lean_object* v___f_1421_, lean_object* v___x_1422_, lean_object* v___y_1423_, lean_object* v___y_1424_, lean_object* v___y_1425_, lean_object* v___y_1426_){
_start:
{
lean_object* v___y_1428_; uint8_t v___y_1429_; 
lean_inc(v_mvarId_1418_);
{
struct lean_results_1 _res = l_Lean_MVarId_getType(v_mvarId_1418_, v___y_1423_, v___y_1424_, v___y_1425_, v___y_1426_);
v___y_1428_ = _res.v0;
v___y_1429_ = _res.v1;
}
if (v___y_1429_ == 0)
{
switch(lean_obj_tag(v___y_1428_))
{
case 7:
{
lean_object* v_binderName_1430_; lean_object* v_binderType_1431_; lean_object* v_body_1432_; uint8_t v_binderInfo_1433_; lean_object* v___x_1434_; 
lean_dec(v___x_1422_);
lean_dec(v_mvarId_1418_);
v_binderName_1430_ = lean_ctor_get(v___y_1428_, 0);
lean_inc(v_binderName_1430_);
v_binderType_1431_ = lean_ctor_get(v___y_1428_, 1);
lean_inc_ref(v_binderType_1431_);
v_body_1432_ = lean_ctor_get(v___y_1428_, 2);
lean_inc_ref(v_body_1432_);
v_binderInfo_1433_ = lean_ctor_get_uint8(v___y_1428_, sizeof(void*)*3 + 8);
lean_dec_ref_known(v___y_1428_, 3);
lean_inc(v___y_1426_);
lean_inc_ref(v___y_1425_);
lean_inc(v___y_1424_);
lean_inc_ref(v___y_1423_);
v___x_1434_ = lean_apply_6(v___f_1419_, v_binderType_1431_, v___y_1423_, v___y_1424_, v___y_1425_, v___y_1426_, lean_box(0));
if (lean_ptr_tag(v___x_1434_) == 0)
{
lean_object* v___x_1435_; lean_object* v___x_1436_; 
lean_dec_ref_known(v___x_1434_, 1);
v___x_1435_ = l_Lean_Expr_forallE___override(v_binderName_1430_, v_typeNew_1420_, v_body_1432_, v_binderInfo_1433_);
v___x_1436_ = lean_apply_6(v___f_1421_, v___x_1435_, v___y_1423_, v___y_1424_, v___y_1425_, v___y_1426_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_1436_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_1436_);
lean_dec_ref(v___x_1436_);
return _res;
}
else
{
lean_object* v_a_1437_; uint8_t v_tag_1438_; 
lean_dec_ref(v_body_1432_);
lean_dec(v_binderName_1430_);
lean_dec(v___y_1426_);
lean_dec_ref(v___y_1425_);
lean_dec(v___y_1424_);
lean_dec_ref(v___y_1423_);
lean_dec_ref(v___f_1421_);
lean_dec_ref(v_typeNew_1420_);
v_a_1437_ = lean_ctor_get(v___x_1434_, 0);
lean_inc(v_a_1437_);
lean_dec_ref_known(v___x_1434_, 1);
v_tag_1438_ = 1;
struct lean_results_1 _res = {v_a_1437_, v_tag_1438_};
return _res;
}
}
case 8:
{
lean_object* v_declName_1439_; lean_object* v_type_1440_; lean_object* v_value_1441_; lean_object* v_body_1442_; uint8_t v_nondep_1443_; lean_object* v___x_1444_; 
lean_dec(v___x_1422_);
lean_dec(v_mvarId_1418_);
v_declName_1439_ = lean_ctor_get(v___y_1428_, 0);
lean_inc(v_declName_1439_);
v_type_1440_ = lean_ctor_get(v___y_1428_, 1);
lean_inc_ref(v_type_1440_);
v_value_1441_ = lean_ctor_get(v___y_1428_, 2);
lean_inc_ref(v_value_1441_);
v_body_1442_ = lean_ctor_get(v___y_1428_, 3);
lean_inc_ref(v_body_1442_);
v_nondep_1443_ = lean_ctor_get_uint8(v___y_1428_, sizeof(void*)*4 + 8);
lean_dec_ref_known(v___y_1428_, 4);
lean_inc(v___y_1426_);
lean_inc_ref(v___y_1425_);
lean_inc(v___y_1424_);
lean_inc_ref(v___y_1423_);
v___x_1444_ = lean_apply_6(v___f_1419_, v_type_1440_, v___y_1423_, v___y_1424_, v___y_1425_, v___y_1426_, lean_box(0));
if (lean_ptr_tag(v___x_1444_) == 0)
{
lean_object* v___x_1445_; lean_object* v___x_1446_; 
lean_dec_ref_known(v___x_1444_, 1);
v___x_1445_ = l_Lean_Expr_letE___override(v_declName_1439_, v_typeNew_1420_, v_value_1441_, v_body_1442_, v_nondep_1443_);
v___x_1446_ = lean_apply_6(v___f_1421_, v___x_1445_, v___y_1423_, v___y_1424_, v___y_1425_, v___y_1426_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_1446_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_1446_);
lean_dec_ref(v___x_1446_);
return _res;
}
else
{
lean_object* v_a_1447_; uint8_t v_tag_1448_; 
lean_dec_ref(v_body_1442_);
lean_dec_ref(v_value_1441_);
lean_dec(v_declName_1439_);
lean_dec(v___y_1426_);
lean_dec_ref(v___y_1425_);
lean_dec(v___y_1424_);
lean_dec_ref(v___y_1423_);
lean_dec_ref(v___f_1421_);
lean_dec_ref(v_typeNew_1420_);
v_a_1447_ = lean_ctor_get(v___x_1444_, 0);
lean_inc(v_a_1447_);
lean_dec_ref_known(v___x_1444_, 1);
v_tag_1448_ = 1;
struct lean_results_1 _res = {v_a_1447_, v_tag_1448_};
return _res;
}
}
default: 
{
lean_object* v___x_1449_; lean_object* v___x_1450_; lean_object* v___y_1451_; uint8_t v___y_1452_; 
lean_dec(v___y_1428_);
lean_dec_ref(v___f_1421_);
lean_dec_ref(v_typeNew_1420_);
lean_dec_ref(v___f_1419_);
v___x_1449_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1449_, 0, v_mvarId_1418_);
v___x_1450_ = ((lean_object*)(l_Lean_MVarId_changeLocalDecl___lam__2___closed__3));
{
struct lean_results_1 _res = l_Lean_Meta_throwTacticEx___redArg(v___x_1422_, v___x_1449_, v___x_1450_, v___y_1423_, v___y_1424_, v___y_1425_, v___y_1426_);
v___y_1451_ = _res.v0;
v___y_1452_ = _res.v1;
}
lean_dec(v___y_1426_);
lean_dec_ref(v___y_1425_);
lean_dec(v___y_1424_);
lean_dec_ref(v___y_1423_);
struct lean_results_1 _res = {v___y_1451_, v___y_1452_};
return _res;
}
}
}
else
{
uint8_t v_tag_1453_; 
lean_dec(v___y_1426_);
lean_dec_ref(v___y_1425_);
lean_dec(v___y_1424_);
lean_dec_ref(v___y_1423_);
lean_dec(v___x_1422_);
lean_dec_ref(v___f_1421_);
lean_dec_ref(v_typeNew_1420_);
lean_dec_ref(v___f_1419_);
lean_dec(v_mvarId_1418_);
v_tag_1453_ = 1;
struct lean_results_1 _res = {v___y_1428_, v_tag_1453_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_changeLocalDecl___lam__2___boxed(lean_object* v_mvarId_1454_, lean_object* v___f_1455_, lean_object* v_typeNew_1456_, lean_object* v___f_1457_, lean_object* v___x_1458_, lean_object* v___y_1459_, lean_object* v___y_1460_, lean_object* v___y_1461_, lean_object* v___y_1462_, lean_object* v___y_1463_){
_start:
{
lean_object* v_res_1464_; 
{
struct lean_results_1 _res = l_Lean_MVarId_changeLocalDecl___lam__2(v_mvarId_1454_, v___f_1455_, v_typeNew_1456_, v___f_1457_, v___x_1458_, v___y_1459_, v___y_1460_, v___y_1461_, v___y_1462_);
v_res_1464_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1464_, 0, _res.v0);
}
return v_res_1464_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_changeLocalDecl___lam__3(uint8_t v_checkDefEq_1465_, lean_object* v_typeNew_1466_, lean_object* v___x_1467_, lean_object* v_mvarId_1468_, lean_object* v_fvars_1469_, lean_object* v___y_1470_, lean_object* v___y_1471_, lean_object* v___y_1472_, lean_object* v___y_1473_){
_start:
{
lean_object* v___x_1475_; lean_object* v___f_1476_; lean_object* v___f_1477_; lean_object* v___f_1478_; 
v___x_1475_ = lean_box(v_checkDefEq_1465_);
lean_inc(v___x_1467_);
lean_inc_n(v_mvarId_1468_, 3);
lean_inc_ref(v_typeNew_1466_);
v___f_1476_ = lean_alloc_closure((void*)(l_Lean_MVarId_changeLocalDecl___lam__0___boxed), 10, 4);
lean_closure_set(v___f_1476_, 0, v___x_1475_);
lean_closure_set(v___f_1476_, 1, v_typeNew_1466_);
lean_closure_set(v___f_1476_, 2, v_mvarId_1468_);
lean_closure_set(v___f_1476_, 3, v___x_1467_);
v___f_1477_ = lean_alloc_closure((void*)(l_Lean_MVarId_changeLocalDecl___lam__1___boxed), 8, 2);
lean_closure_set(v___f_1477_, 0, v_mvarId_1468_);
lean_closure_set(v___f_1477_, 1, v_fvars_1469_);
v___f_1478_ = lean_alloc_closure((void*)(l_Lean_MVarId_changeLocalDecl___lam__2___boxed), 10, 5);
lean_closure_set(v___f_1478_, 0, v_mvarId_1468_);
lean_closure_set(v___f_1478_, 1, v___f_1476_);
lean_closure_set(v___f_1478_, 2, v_typeNew_1466_);
lean_closure_set(v___f_1478_, 3, v___f_1477_);
lean_closure_set(v___f_1478_, 4, v___x_1467_);
return l_Lean_MVarId_withContext___at___00Lean_MVarId_replaceTargetEq_spec__1___redArg(v_mvarId_1468_, v___f_1478_, v___y_1470_, v___y_1471_, v___y_1472_, v___y_1473_);
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_changeLocalDecl___lam__3___boxed(lean_object* v_checkDefEq_1481_, lean_object* v_typeNew_1482_, lean_object* v___x_1483_, lean_object* v_mvarId_1484_, lean_object* v_fvars_1485_, lean_object* v___y_1486_, lean_object* v___y_1487_, lean_object* v___y_1488_, lean_object* v___y_1489_, lean_object* v___y_1490_){
_start:
{
uint8_t v_checkDefEq_boxed_1491_; lean_object* v_res_1492_; 
v_checkDefEq_boxed_1491_ = lean_unbox(v_checkDefEq_1481_);
{
struct lean_results_1 _res = l_Lean_MVarId_changeLocalDecl___lam__3(v_checkDefEq_boxed_1491_, v_typeNew_1482_, v___x_1483_, v_mvarId_1484_, v_fvars_1485_, v___y_1486_, v___y_1487_, v___y_1488_, v___y_1489_);
v_res_1492_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1492_, 0, _res.v0);
}
lean_dec(v___y_1489_);
lean_dec_ref(v___y_1488_);
lean_dec(v___y_1487_);
lean_dec_ref(v___y_1486_);
return v_res_1492_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_changeLocalDecl(lean_object* v_mvarId_1496_, lean_object* v_fvarId_1497_, lean_object* v_typeNew_1498_, uint8_t v_checkDefEq_1499_, lean_object* v_a_1500_, lean_object* v_a_1501_, lean_object* v_a_1502_, lean_object* v_a_1503_){
_start:
{
lean_object* v___x_1505_; lean_object* v___x_1506_; lean_object* v___f_1507_; lean_object* v___y_1508_; uint8_t v___y_1509_; 
v___x_1505_ = ((lean_object*)(l_Lean_MVarId_changeLocalDecl___closed__1));
v___x_1506_ = lean_box(v_checkDefEq_1499_);
v___f_1507_ = lean_alloc_closure((void*)(l_Lean_MVarId_changeLocalDecl___lam__3___boxed), 10, 3);
lean_closure_set(v___f_1507_, 0, v___x_1506_);
lean_closure_set(v___f_1507_, 1, v_typeNew_1498_);
lean_closure_set(v___f_1507_, 2, v___x_1505_);
lean_inc(v_mvarId_1496_);
{
struct lean_results_1 _res = l_Lean_MVarId_checkNotAssigned(v_mvarId_1496_, v___x_1505_, v_a_1500_, v_a_1501_, v_a_1502_, v_a_1503_);
v___y_1508_ = _res.v0;
v___y_1509_ = _res.v1;
}
if (v___y_1509_ == 0)
{
lean_object* v___x_1510_; lean_object* v___x_1511_; lean_object* v___x_1512_; uint8_t v___x_1513_; lean_object* v___y_1514_; uint8_t v___y_1515_; 
lean_dec(v___y_1508_);
v___x_1510_ = lean_unsigned_to_nat(1u);
v___x_1511_ = lean_mk_empty_array_with_capacity(v___x_1510_);
v___x_1512_ = lean_array_push(v___x_1511_, v_fvarId_1497_);
v___x_1513_ = 0;
{
struct lean_results_1 _res = l_Lean_MVarId_withReverted___redArg(v_mvarId_1496_, v___x_1512_, v___f_1507_, v___x_1513_, v_a_1500_, v_a_1501_, v_a_1502_, v_a_1503_);
v___y_1514_ = _res.v0;
v___y_1515_ = _res.v1;
}
if (v___y_1515_ == 0)
{
lean_object* v_snd_1516_; uint8_t v_tag_1517_; 
v_snd_1516_ = lean_ctor_get(v___y_1514_, 1);
lean_inc(v_snd_1516_);
lean_dec(v___y_1514_);
v_tag_1517_ = 0;
struct lean_results_1 _res = {v_snd_1516_, v_tag_1517_};
return _res;
}
else
{
uint8_t v_tag_1518_; 
v_tag_1518_ = 1;
struct lean_results_1 _res = {v___y_1514_, v_tag_1518_};
return _res;
}
}
else
{
uint8_t v_tag_1519_; 
lean_dec_ref(v___f_1507_);
lean_dec(v_fvarId_1497_);
lean_dec(v_mvarId_1496_);
v_tag_1519_ = 1;
struct lean_results_1 _res = {v___y_1508_, v_tag_1519_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_changeLocalDecl___boxed(lean_object* v_mvarId_1520_, lean_object* v_fvarId_1521_, lean_object* v_typeNew_1522_, lean_object* v_checkDefEq_1523_, lean_object* v_a_1524_, lean_object* v_a_1525_, lean_object* v_a_1526_, lean_object* v_a_1527_, lean_object* v_a_1528_){
_start:
{
uint8_t v_checkDefEq_boxed_1529_; lean_object* v_res_1530_; 
v_checkDefEq_boxed_1529_ = lean_unbox(v_checkDefEq_1523_);
{
struct lean_results_1 _res = l_Lean_MVarId_changeLocalDecl(v_mvarId_1520_, v_fvarId_1521_, v_typeNew_1522_, v_checkDefEq_boxed_1529_, v_a_1524_, v_a_1525_, v_a_1526_, v_a_1527_);
v_res_1530_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1530_, 0, _res.v0);
}
lean_dec(v_a_1527_);
lean_dec_ref(v_a_1526_);
lean_dec(v_a_1525_);
lean_dec_ref(v_a_1524_);
return v_res_1530_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_modifyTarget___lam__0(lean_object* v_mvarId_1531_, lean_object* v___x_1532_, lean_object* v_f_1533_, lean_object* v___y_1534_, lean_object* v___y_1535_, lean_object* v___y_1536_, lean_object* v___y_1537_){
_start:
{
lean_object* v___y_1539_; uint8_t v___y_1540_; 
lean_inc(v_mvarId_1531_);
{
struct lean_results_1 _res = l_Lean_MVarId_checkNotAssigned(v_mvarId_1531_, v___x_1532_, v___y_1534_, v___y_1535_, v___y_1536_, v___y_1537_);
v___y_1539_ = _res.v0;
v___y_1540_ = _res.v1;
}
if (v___y_1540_ == 0)
{
lean_object* v___y_1541_; uint8_t v___y_1542_; 
lean_dec(v___y_1539_);
lean_inc(v_mvarId_1531_);
{
struct lean_results_1 _res = l_Lean_MVarId_getType(v_mvarId_1531_, v___y_1534_, v___y_1535_, v___y_1536_, v___y_1537_);
v___y_1541_ = _res.v0;
v___y_1542_ = _res.v1;
}
if (v___y_1542_ == 0)
{
lean_object* v___x_1543_; 
lean_inc(v___y_1537_);
lean_inc_ref(v___y_1536_);
lean_inc(v___y_1535_);
lean_inc_ref(v___y_1534_);
v___x_1543_ = lean_apply_6(v_f_1533_, v___y_1541_, v___y_1534_, v___y_1535_, v___y_1536_, v___y_1537_, lean_box(0));
if (lean_ptr_tag(v___x_1543_) == 0)
{
lean_object* v_a_1544_; uint8_t v___x_1545_; lean_object* v___y_1546_; uint8_t v___y_1547_; 
v_a_1544_ = lean_ctor_get(v___x_1543_, 0);
lean_inc(v_a_1544_);
lean_dec_ref_known(v___x_1543_, 1);
v___x_1545_ = 0;
{
struct lean_results_1 _res = l_Lean_MVarId_change(v_mvarId_1531_, v_a_1544_, v___x_1545_, v___y_1534_, v___y_1535_, v___y_1536_, v___y_1537_);
v___y_1546_ = _res.v0;
v___y_1547_ = _res.v1;
}
lean_dec(v___y_1537_);
lean_dec_ref(v___y_1536_);
lean_dec(v___y_1535_);
lean_dec_ref(v___y_1534_);
struct lean_results_1 _res = {v___y_1546_, v___y_1547_};
return _res;
}
else
{
lean_object* v_a_1548_; uint8_t v_tag_1549_; 
lean_dec(v___y_1537_);
lean_dec_ref(v___y_1536_);
lean_dec(v___y_1535_);
lean_dec_ref(v___y_1534_);
lean_dec(v_mvarId_1531_);
v_a_1548_ = lean_ctor_get(v___x_1543_, 0);
lean_inc(v_a_1548_);
lean_dec_ref_known(v___x_1543_, 1);
v_tag_1549_ = 1;
struct lean_results_1 _res = {v_a_1548_, v_tag_1549_};
return _res;
}
}
else
{
uint8_t v_tag_1550_; 
lean_dec(v___y_1537_);
lean_dec_ref(v___y_1536_);
lean_dec(v___y_1535_);
lean_dec_ref(v___y_1534_);
lean_dec_ref(v_f_1533_);
lean_dec(v_mvarId_1531_);
v_tag_1550_ = 1;
struct lean_results_1 _res = {v___y_1541_, v_tag_1550_};
return _res;
}
}
else
{
uint8_t v_tag_1551_; 
lean_dec(v___y_1537_);
lean_dec_ref(v___y_1536_);
lean_dec(v___y_1535_);
lean_dec_ref(v___y_1534_);
lean_dec_ref(v_f_1533_);
lean_dec(v_mvarId_1531_);
v_tag_1551_ = 1;
struct lean_results_1 _res = {v___y_1539_, v_tag_1551_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_modifyTarget___lam__0___boxed(lean_object* v_mvarId_1552_, lean_object* v___x_1553_, lean_object* v_f_1554_, lean_object* v___y_1555_, lean_object* v___y_1556_, lean_object* v___y_1557_, lean_object* v___y_1558_, lean_object* v___y_1559_){
_start:
{
lean_object* v_res_1560_; 
{
struct lean_results_1 _res = l_Lean_MVarId_modifyTarget___lam__0(v_mvarId_1552_, v___x_1553_, v_f_1554_, v___y_1555_, v___y_1556_, v___y_1557_, v___y_1558_);
v_res_1560_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1560_, 0, _res.v0);
}
return v_res_1560_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_modifyTarget(lean_object* v_mvarId_1564_, lean_object* v_f_1565_, lean_object* v_a_1566_, lean_object* v_a_1567_, lean_object* v_a_1568_, lean_object* v_a_1569_){
_start:
{
lean_object* v___x_1571_; lean_object* v___f_1572_; 
v___x_1571_ = ((lean_object*)(l_Lean_MVarId_modifyTarget___closed__1));
lean_inc(v_mvarId_1564_);
v___f_1572_ = lean_alloc_closure((void*)(l_Lean_MVarId_modifyTarget___lam__0___boxed), 8, 3);
lean_closure_set(v___f_1572_, 0, v_mvarId_1564_);
lean_closure_set(v___f_1572_, 1, v___x_1571_);
lean_closure_set(v___f_1572_, 2, v_f_1565_);
return l_Lean_MVarId_withContext___at___00Lean_MVarId_replaceTargetEq_spec__1___redArg(v_mvarId_1564_, v___f_1572_, v_a_1566_, v_a_1567_, v_a_1568_, v_a_1569_);
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_modifyTarget___boxed(lean_object* v_mvarId_1575_, lean_object* v_f_1576_, lean_object* v_a_1577_, lean_object* v_a_1578_, lean_object* v_a_1579_, lean_object* v_a_1580_, lean_object* v_a_1581_){
_start:
{
lean_object* v_res_1582_; 
{
struct lean_results_1 _res = l_Lean_MVarId_modifyTarget(v_mvarId_1575_, v_f_1576_, v_a_1577_, v_a_1578_, v_a_1579_, v_a_1580_);
v_res_1582_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1582_, 0, _res.v0);
}
lean_dec(v_a_1580_);
lean_dec_ref(v_a_1579_);
lean_dec(v_a_1578_);
lean_dec_ref(v_a_1577_);
return v_res_1582_;
}
}
static lean_object* _init_l_Lean_MVarId_modifyTargetEqLHS___lam__0___closed__3(void){
_start:
{
lean_object* v___x_1587_; lean_object* v___x_1588_; 
v___x_1587_ = ((lean_object*)(l_Lean_MVarId_modifyTargetEqLHS___lam__0___closed__2));
v___x_1588_ = l_Lean_stringToMessageData(v___x_1587_);
return v___x_1588_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_modifyTargetEqLHS___lam__0(lean_object* v_f_1589_, lean_object* v_mvarId_1590_, lean_object* v_target_1591_, lean_object* v___y_1592_, lean_object* v___y_1593_, lean_object* v___y_1594_, lean_object* v___y_1595_){
_start:
{
lean_object* v___y_1597_; uint8_t v___y_1598_; 
lean_inc_ref(v_target_1591_);
{
struct lean_results_1 _res = l_Lean_Meta_matchEq_x3f(v_target_1591_, v___y_1592_, v___y_1593_, v___y_1594_, v___y_1595_);
v___y_1597_ = _res.v0;
v___y_1598_ = _res.v1;
}
if (v___y_1598_ == 0)
{
if (lean_obj_tag(v___y_1597_) == 1)
{
lean_object* v_val_1599_; lean_object* v_snd_1600_; lean_object* v_fst_1601_; lean_object* v_snd_1602_; lean_object* v___x_1603_; 
lean_dec_ref(v_target_1591_);
lean_dec(v_mvarId_1590_);
v_val_1599_ = lean_ctor_get(v___y_1597_, 0);
lean_inc(v_val_1599_);
lean_dec_ref_known(v___y_1597_, 1);
v_snd_1600_ = lean_ctor_get(v_val_1599_, 1);
lean_inc(v_snd_1600_);
lean_dec(v_val_1599_);
v_fst_1601_ = lean_ctor_get(v_snd_1600_, 0);
lean_inc(v_fst_1601_);
v_snd_1602_ = lean_ctor_get(v_snd_1600_, 1);
lean_inc(v_snd_1602_);
lean_dec(v_snd_1600_);
lean_inc(v___y_1595_);
lean_inc_ref(v___y_1594_);
lean_inc(v___y_1593_);
lean_inc_ref(v___y_1592_);
v___x_1603_ = lean_apply_6(v_f_1589_, v_fst_1601_, v___y_1592_, v___y_1593_, v___y_1594_, v___y_1595_, lean_box(0));
if (lean_ptr_tag(v___x_1603_) == 0)
{
lean_object* v_a_1604_; 
v_a_1604_ = lean_ctor_get(v___x_1603_, 0);
lean_inc(v_a_1604_);
lean_dec_ref_known(v___x_1603_, 1);
return l_Lean_Meta_mkEq(v_a_1604_, v_snd_1602_, v___y_1592_, v___y_1593_, v___y_1594_, v___y_1595_);
}
else
{
lean_dec(v_snd_1602_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_1603_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_1603_);
lean_dec_ref(v___x_1603_);
return _res;
}
}
else
{
lean_object* v___x_1607_; lean_object* v___x_1608_; lean_object* v___x_1609_; lean_object* v___x_1610_; lean_object* v___x_1611_; lean_object* v___x_1612_; lean_object* v___y_1613_; uint8_t v___y_1614_; 
lean_dec(v___y_1597_);
lean_dec_ref(v_f_1589_);
v___x_1607_ = ((lean_object*)(l_Lean_MVarId_modifyTargetEqLHS___lam__0___closed__1));
v___x_1608_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1608_, 0, v_mvarId_1590_);
v___x_1609_ = lean_obj_once(&l_Lean_MVarId_modifyTargetEqLHS___lam__0___closed__3, &l_Lean_MVarId_modifyTargetEqLHS___lam__0___closed__3_once, _init_l_Lean_MVarId_modifyTargetEqLHS___lam__0___closed__3);
v___x_1610_ = l_Lean_indentExpr(v_target_1591_);
v___x_1611_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1611_, 0, v___x_1609_);
lean_ctor_set(v___x_1611_, 1, v___x_1610_);
v___x_1612_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1612_, 0, v___x_1611_);
{
struct lean_results_1 _res = l_Lean_Meta_throwTacticEx___redArg(v___x_1607_, v___x_1608_, v___x_1612_, v___y_1592_, v___y_1593_, v___y_1594_, v___y_1595_);
v___y_1613_ = _res.v0;
v___y_1614_ = _res.v1;
}
lean_dec_ref_known(v___x_1612_, 1);
struct lean_results_1 _res = {v___y_1613_, v___y_1614_};
return _res;
}
}
else
{
uint8_t v_tag_1615_; 
lean_dec_ref(v_target_1591_);
lean_dec(v_mvarId_1590_);
lean_dec_ref(v_f_1589_);
v_tag_1615_ = 1;
struct lean_results_1 _res = {v___y_1597_, v_tag_1615_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_modifyTargetEqLHS___lam__0___boxed(lean_object* v_f_1616_, lean_object* v_mvarId_1617_, lean_object* v_target_1618_, lean_object* v___y_1619_, lean_object* v___y_1620_, lean_object* v___y_1621_, lean_object* v___y_1622_, lean_object* v___y_1623_){
_start:
{
lean_object* v_res_1624_; 
{
struct lean_results_1 _res = l_Lean_MVarId_modifyTargetEqLHS___lam__0(v_f_1616_, v_mvarId_1617_, v_target_1618_, v___y_1619_, v___y_1620_, v___y_1621_, v___y_1622_);
v_res_1624_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1624_, 0, _res.v0);
}
lean_dec(v___y_1622_);
lean_dec_ref(v___y_1621_);
lean_dec(v___y_1620_);
lean_dec_ref(v___y_1619_);
return v_res_1624_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_modifyTargetEqLHS(lean_object* v_mvarId_1625_, lean_object* v_f_1626_, lean_object* v_a_1627_, lean_object* v_a_1628_, lean_object* v_a_1629_, lean_object* v_a_1630_){
_start:
{
lean_object* v___f_1632_; 
lean_inc(v_mvarId_1625_);
v___f_1632_ = lean_alloc_closure((void*)(l_Lean_MVarId_modifyTargetEqLHS___lam__0___boxed), 8, 2);
lean_closure_set(v___f_1632_, 0, v_f_1626_);
lean_closure_set(v___f_1632_, 1, v_mvarId_1625_);
return l_Lean_MVarId_modifyTarget(v_mvarId_1625_, v___f_1632_, v_a_1627_, v_a_1628_, v_a_1629_, v_a_1630_);
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_modifyTargetEqLHS___boxed(lean_object* v_mvarId_1635_, lean_object* v_f_1636_, lean_object* v_a_1637_, lean_object* v_a_1638_, lean_object* v_a_1639_, lean_object* v_a_1640_, lean_object* v_a_1641_){
_start:
{
lean_object* v_res_1642_; 
{
struct lean_results_1 _res = l_Lean_MVarId_modifyTargetEqLHS(v_mvarId_1635_, v_f_1636_, v_a_1637_, v_a_1638_, v_a_1639_, v_a_1640_);
v_res_1642_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1642_, 0, _res.v0);
}
lean_dec(v_a_1640_);
lean_dec_ref(v_a_1639_);
lean_dec(v_a_1638_);
lean_dec_ref(v_a_1637_);
return v_res_1642_;
}
}
static lean_object* _init_l_Lean_MVarId_clearValue___lam__0___closed__1(void){
_start:
{
lean_object* v___x_1644_; lean_object* v___x_1645_; 
v___x_1644_ = ((lean_object*)(l_Lean_MVarId_clearValue___lam__0___closed__0));
v___x_1645_ = l_Lean_stringToMessageData(v___x_1644_);
return v___x_1645_;
}
}
static lean_object* _init_l_Lean_MVarId_clearValue___lam__0___closed__3(void){
_start:
{
lean_object* v___x_1647_; lean_object* v___x_1648_; 
v___x_1647_ = ((lean_object*)(l_Lean_MVarId_clearValue___lam__0___closed__2));
v___x_1648_ = l_Lean_stringToMessageData(v___x_1647_);
return v___x_1648_;
}
}
static lean_object* _init_l_Lean_MVarId_clearValue___lam__0___closed__5(void){
_start:
{
lean_object* v___x_1650_; lean_object* v___x_1651_; 
v___x_1650_ = ((lean_object*)(l_Lean_MVarId_clearValue___lam__0___closed__4));
v___x_1651_ = l_Lean_stringToMessageData(v___x_1650_);
return v___x_1651_;
}
}
static lean_object* _init_l_Lean_MVarId_clearValue___lam__0___closed__7(void){
_start:
{
lean_object* v___x_1653_; lean_object* v___x_1654_; 
v___x_1653_ = ((lean_object*)(l_Lean_MVarId_clearValue___lam__0___closed__6));
v___x_1654_ = l_Lean_stringToMessageData(v___x_1653_);
return v___x_1654_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_clearValue___lam__0(lean_object* v_mvarId_x27_1655_, lean_object* v_a_1656_, lean_object* v_fvars_1657_, lean_object* v_mvarId_1658_, lean_object* v_fvarId_1659_, lean_object* v___x_1660_, lean_object* v___y_1661_, lean_object* v___y_1662_, lean_object* v___y_1663_, lean_object* v___y_1664_){
_start:
{
lean_object* v___y_1666_; uint8_t v___y_1667_; 
lean_inc(v_mvarId_x27_1655_);
{
struct lean_results_1 _res = l_Lean_MVarId_getType(v_mvarId_x27_1655_, v___y_1661_, v___y_1662_, v___y_1663_, v___y_1664_);
v___y_1666_ = _res.v0;
v___y_1667_ = _res.v1;
}
if (v___y_1667_ == 0)
{
lean_object* v___y_1669_; lean_object* v___y_1670_; lean_object* v___y_1671_; lean_object* v___y_1672_; lean_object* v___y_1673_; lean_object* v___y_1690_; lean_object* v___y_1691_; lean_object* v___y_1692_; lean_object* v___y_1693_; uint8_t v___x_1717_; 
v___x_1717_ = l_Lean_Expr_isLet(v___y_1666_);
if (v___x_1717_ == 0)
{
lean_object* v___x_1718_; lean_object* v___x_1719_; lean_object* v___x_1720_; lean_object* v___x_1721_; lean_object* v___x_1722_; lean_object* v___x_1723_; lean_object* v___x_1724_; lean_object* v___x_1725_; lean_object* v___x_1726_; lean_object* v___y_1727_; uint8_t v___y_1728_; 
lean_inc_n(v_mvarId_1658_, 2);
v___x_1718_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1718_, 0, v_mvarId_1658_);
v___x_1719_ = lean_obj_once(&l_Lean_MVarId_clearValue___lam__0___closed__5, &l_Lean_MVarId_clearValue___lam__0___closed__5_once, _init_l_Lean_MVarId_clearValue___lam__0___closed__5);
lean_inc(v_fvarId_1659_);
v___x_1720_ = l_Lean_Expr_fvar___override(v_fvarId_1659_);
v___x_1721_ = l_Lean_MessageData_ofExpr(v___x_1720_);
v___x_1722_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1722_, 0, v___x_1719_);
lean_ctor_set(v___x_1722_, 1, v___x_1721_);
v___x_1723_ = lean_obj_once(&l_Lean_MVarId_clearValue___lam__0___closed__7, &l_Lean_MVarId_clearValue___lam__0___closed__7_once, _init_l_Lean_MVarId_clearValue___lam__0___closed__7);
v___x_1724_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1724_, 0, v___x_1722_);
lean_ctor_set(v___x_1724_, 1, v___x_1723_);
v___x_1725_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1725_, 0, v___x_1724_);
lean_inc(v___x_1660_);
v___x_1726_ = lean_alloc_closure((void*)(l_Lean_Meta_throwTacticEx___boxed), 9, 4);
lean_closure_set(v___x_1726_, 0, lean_box(0));
lean_closure_set(v___x_1726_, 1, v___x_1660_);
lean_closure_set(v___x_1726_, 2, v___x_1718_);
lean_closure_set(v___x_1726_, 3, v___x_1725_);
{
struct lean_results_1 _res = l_Lean_MVarId_withContext___at___00Lean_MVarId_replaceTargetEq_spec__1___redArg(v_mvarId_1658_, v___x_1726_, v___y_1661_, v___y_1662_, v___y_1663_, v___y_1664_);
v___y_1727_ = _res.v0;
v___y_1728_ = _res.v1;
}
if (v___y_1728_ == 0)
{
lean_dec(v___y_1727_);
v___y_1690_ = v___y_1661_;
v___y_1691_ = v___y_1662_;
v___y_1692_ = v___y_1663_;
v___y_1693_ = v___y_1664_;
goto v___jp_1689_;
}
else
{
uint8_t v_tag_1729_; 
lean_dec(v___y_1666_);
lean_dec(v___x_1660_);
lean_dec(v_fvarId_1659_);
lean_dec(v_mvarId_1658_);
lean_dec_ref(v_fvars_1657_);
lean_dec(v_a_1656_);
lean_dec(v_mvarId_x27_1655_);
v_tag_1729_ = 1;
struct lean_results_1 _res = {v___y_1727_, v_tag_1729_};
return _res;
}
}
else
{
v___y_1690_ = v___y_1661_;
v___y_1691_ = v___y_1662_;
v___y_1692_ = v___y_1663_;
v___y_1693_ = v___y_1664_;
goto v___jp_1689_;
}
v___jp_1668_:
{
lean_object* v___y_1674_; uint8_t v___y_1675_; 
{
struct lean_results_1 _res = l_Lean_Meta_mkFreshExprSyntheticOpaqueMVar(v___y_1669_, v_a_1656_, v___y_1670_, v___y_1671_, v___y_1672_, v___y_1673_);
v___y_1674_ = _res.v0;
v___y_1675_ = _res.v1;
}
if (v___y_1675_ == 0)
{
lean_object* v___x_1676_; lean_object* v___x_1677_; lean_object* v___y_1678_; uint8_t v___y_1679_; lean_object* v___x_1680_; size_t v_sz_1681_; size_t v___x_1682_; lean_object* v___x_1683_; lean_object* v___x_1684_; lean_object* v___x_1685_; lean_object* v___x_1686_; uint8_t v_tag_1687_; 
v___x_1676_ = l_Lean_Expr_letValue_x21(v___y_1666_);
lean_dec(v___y_1666_);
lean_inc(v___y_1674_);
v___x_1677_ = l_Lean_Expr_app___override(v___y_1674_, v___x_1676_);
{
struct lean_results_1 _res = l_Lean_MVarId_assign___at___00Lean_MVarId_replaceTargetEq_spec__0___redArg(v_mvarId_x27_1655_, v___x_1677_, v___y_1671_);
v___y_1678_ = _res.v0;
v___y_1679_ = _res.v1;
}
lean_dec(v___y_1678_);
v___x_1680_ = lean_box(0);
v_sz_1681_ = lean_array_size(v_fvars_1657_);
v___x_1682_ = ((size_t)0ULL);
v___x_1683_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_MVarId_changeLocalDecl_spec__0(v_sz_1681_, v___x_1682_, v_fvars_1657_);
v___x_1684_ = l_Lean_Expr_mvarId_x21(v___y_1674_);
lean_dec(v___y_1674_);
v___x_1685_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1685_, 0, v___x_1683_);
lean_ctor_set(v___x_1685_, 1, v___x_1684_);
v___x_1686_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1686_, 0, v___x_1680_);
lean_ctor_set(v___x_1686_, 1, v___x_1685_);
v_tag_1687_ = 0;
struct lean_results_1 _res = {v___x_1686_, v_tag_1687_};
return _res;
}
else
{
uint8_t v_tag_1688_; 
lean_dec(v___y_1666_);
lean_dec_ref(v_fvars_1657_);
lean_dec(v_mvarId_x27_1655_);
v_tag_1688_ = 1;
struct lean_results_1 _res = {v___y_1674_, v_tag_1688_};
return _res;
}
}
v___jp_1689_:
{
lean_object* v___x_1694_; lean_object* v___x_1695_; lean_object* v___x_1696_; uint8_t v___x_1697_; lean_object* v___x_1698_; lean_object* v___y_1699_; uint8_t v___y_1700_; lean_object* v___y_1701_; uint8_t v___y_1702_; 
v___x_1694_ = l_Lean_Expr_letName_x21(v___y_1666_);
v___x_1695_ = l_Lean_Expr_letType_x21(v___y_1666_);
v___x_1696_ = l_Lean_Expr_letBody_x21(v___y_1666_);
v___x_1697_ = 0;
v___x_1698_ = l_Lean_Expr_forallE___override(v___x_1694_, v___x_1695_, v___x_1696_, v___x_1697_);
{
struct lean_results_1 _res = l_Lean_instantiateMVars___at___00Lean_MVarId_replaceTargetDefEq_spec__0___redArg(v___x_1698_, v___y_1691_);
v___y_1699_ = _res.v0;
v___y_1700_ = _res.v1;
}
lean_inc(v___y_1699_);
{
struct lean_results_1 _res = l_Lean_Meta_isTypeCorrect(v___y_1699_, v___y_1690_, v___y_1691_, v___y_1692_, v___y_1693_);
v___y_1701_ = _res.v0;
v___y_1702_ = _res.v1;
}
if (v___y_1702_ == 0)
{
uint8_t v___x_1703_; 
v___x_1703_ = lean_unbox(v___y_1701_);
lean_dec(v___y_1701_);
if (v___x_1703_ == 0)
{
lean_object* v___x_1704_; lean_object* v___x_1705_; lean_object* v___x_1706_; lean_object* v___x_1707_; lean_object* v___x_1708_; lean_object* v___x_1709_; lean_object* v___x_1710_; lean_object* v___x_1711_; lean_object* v___x_1712_; lean_object* v___y_1713_; uint8_t v___y_1714_; 
lean_inc(v_mvarId_1658_);
v___x_1704_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1704_, 0, v_mvarId_1658_);
v___x_1705_ = lean_obj_once(&l_Lean_MVarId_clearValue___lam__0___closed__1, &l_Lean_MVarId_clearValue___lam__0___closed__1_once, _init_l_Lean_MVarId_clearValue___lam__0___closed__1);
v___x_1706_ = l_Lean_Expr_fvar___override(v_fvarId_1659_);
v___x_1707_ = l_Lean_MessageData_ofExpr(v___x_1706_);
v___x_1708_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1708_, 0, v___x_1705_);
lean_ctor_set(v___x_1708_, 1, v___x_1707_);
v___x_1709_ = lean_obj_once(&l_Lean_MVarId_clearValue___lam__0___closed__3, &l_Lean_MVarId_clearValue___lam__0___closed__3_once, _init_l_Lean_MVarId_clearValue___lam__0___closed__3);
v___x_1710_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1710_, 0, v___x_1708_);
lean_ctor_set(v___x_1710_, 1, v___x_1709_);
v___x_1711_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1711_, 0, v___x_1710_);
v___x_1712_ = lean_alloc_closure((void*)(l_Lean_Meta_throwTacticEx___boxed), 9, 4);
lean_closure_set(v___x_1712_, 0, lean_box(0));
lean_closure_set(v___x_1712_, 1, v___x_1660_);
lean_closure_set(v___x_1712_, 2, v___x_1704_);
lean_closure_set(v___x_1712_, 3, v___x_1711_);
{
struct lean_results_1 _res = l_Lean_MVarId_withContext___at___00Lean_MVarId_replaceTargetEq_spec__1___redArg(v_mvarId_1658_, v___x_1712_, v___y_1690_, v___y_1691_, v___y_1692_, v___y_1693_);
v___y_1713_ = _res.v0;
v___y_1714_ = _res.v1;
}
if (v___y_1714_ == 0)
{
lean_dec(v___y_1713_);
v___y_1669_ = v___y_1699_;
v___y_1670_ = v___y_1690_;
v___y_1671_ = v___y_1691_;
v___y_1672_ = v___y_1692_;
v___y_1673_ = v___y_1693_;
goto v___jp_1668_;
}
else
{
uint8_t v_tag_1715_; 
lean_dec(v___y_1699_);
lean_dec(v___y_1666_);
lean_dec_ref(v_fvars_1657_);
lean_dec(v_a_1656_);
lean_dec(v_mvarId_x27_1655_);
v_tag_1715_ = 1;
struct lean_results_1 _res = {v___y_1713_, v_tag_1715_};
return _res;
}
}
else
{
lean_dec(v___x_1660_);
lean_dec(v_fvarId_1659_);
lean_dec(v_mvarId_1658_);
v___y_1669_ = v___y_1699_;
v___y_1670_ = v___y_1690_;
v___y_1671_ = v___y_1691_;
v___y_1672_ = v___y_1692_;
v___y_1673_ = v___y_1693_;
goto v___jp_1668_;
}
}
else
{
uint8_t v_tag_1716_; 
lean_dec(v___y_1699_);
lean_dec(v___y_1666_);
lean_dec(v___x_1660_);
lean_dec(v_fvarId_1659_);
lean_dec(v_mvarId_1658_);
lean_dec_ref(v_fvars_1657_);
lean_dec(v_a_1656_);
lean_dec(v_mvarId_x27_1655_);
v_tag_1716_ = 1;
struct lean_results_1 _res = {v___y_1701_, v_tag_1716_};
return _res;
}
}
}
else
{
uint8_t v_tag_1730_; 
lean_dec(v___x_1660_);
lean_dec(v_fvarId_1659_);
lean_dec(v_mvarId_1658_);
lean_dec_ref(v_fvars_1657_);
lean_dec(v_a_1656_);
lean_dec(v_mvarId_x27_1655_);
v_tag_1730_ = 1;
struct lean_results_1 _res = {v___y_1666_, v_tag_1730_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_clearValue___lam__0___boxed(lean_object* v_mvarId_x27_1731_, lean_object* v_a_1732_, lean_object* v_fvars_1733_, lean_object* v_mvarId_1734_, lean_object* v_fvarId_1735_, lean_object* v___x_1736_, lean_object* v___y_1737_, lean_object* v___y_1738_, lean_object* v___y_1739_, lean_object* v___y_1740_, lean_object* v___y_1741_){
_start:
{
lean_object* v_res_1742_; 
{
struct lean_results_1 _res = l_Lean_MVarId_clearValue___lam__0(v_mvarId_x27_1731_, v_a_1732_, v_fvars_1733_, v_mvarId_1734_, v_fvarId_1735_, v___x_1736_, v___y_1737_, v___y_1738_, v___y_1739_, v___y_1740_);
v_res_1742_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1742_, 0, _res.v0);
}
lean_dec(v___y_1740_);
lean_dec_ref(v___y_1739_);
lean_dec(v___y_1738_);
lean_dec_ref(v___y_1737_);
return v_res_1742_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_clearValue___lam__1(lean_object* v_a_1743_, lean_object* v_mvarId_1744_, lean_object* v_fvarId_1745_, lean_object* v___x_1746_, lean_object* v_mvarId_x27_1747_, lean_object* v_fvars_1748_, lean_object* v___y_1749_, lean_object* v___y_1750_, lean_object* v___y_1751_, lean_object* v___y_1752_){
_start:
{
lean_object* v___f_1754_; 
lean_inc(v_mvarId_x27_1747_);
v___f_1754_ = lean_alloc_closure((void*)(l_Lean_MVarId_clearValue___lam__0___boxed), 11, 6);
lean_closure_set(v___f_1754_, 0, v_mvarId_x27_1747_);
lean_closure_set(v___f_1754_, 1, v_a_1743_);
lean_closure_set(v___f_1754_, 2, v_fvars_1748_);
lean_closure_set(v___f_1754_, 3, v_mvarId_1744_);
lean_closure_set(v___f_1754_, 4, v_fvarId_1745_);
lean_closure_set(v___f_1754_, 5, v___x_1746_);
return l_Lean_MVarId_withContext___at___00Lean_MVarId_replaceTargetEq_spec__1___redArg(v_mvarId_x27_1747_, v___f_1754_, v___y_1749_, v___y_1750_, v___y_1751_, v___y_1752_);
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_clearValue___lam__1___boxed(lean_object* v_a_1757_, lean_object* v_mvarId_1758_, lean_object* v_fvarId_1759_, lean_object* v___x_1760_, lean_object* v_mvarId_x27_1761_, lean_object* v_fvars_1762_, lean_object* v___y_1763_, lean_object* v___y_1764_, lean_object* v___y_1765_, lean_object* v___y_1766_, lean_object* v___y_1767_){
_start:
{
lean_object* v_res_1768_; 
{
struct lean_results_1 _res = l_Lean_MVarId_clearValue___lam__1(v_a_1757_, v_mvarId_1758_, v_fvarId_1759_, v___x_1760_, v_mvarId_x27_1761_, v_fvars_1762_, v___y_1763_, v___y_1764_, v___y_1765_, v___y_1766_);
v_res_1768_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1768_, 0, _res.v0);
}
lean_dec(v___y_1766_);
lean_dec_ref(v___y_1765_);
lean_dec(v___y_1764_);
lean_dec_ref(v___y_1763_);
return v_res_1768_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_clearValue(lean_object* v_mvarId_1772_, lean_object* v_fvarId_1773_, lean_object* v_a_1774_, lean_object* v_a_1775_, lean_object* v_a_1776_, lean_object* v_a_1777_){
_start:
{
lean_object* v___x_1779_; lean_object* v___y_1780_; uint8_t v___y_1781_; 
v___x_1779_ = ((lean_object*)(l_Lean_MVarId_clearValue___closed__1));
lean_inc(v_mvarId_1772_);
{
struct lean_results_1 _res = l_Lean_MVarId_checkNotAssigned(v_mvarId_1772_, v___x_1779_, v_a_1774_, v_a_1775_, v_a_1776_, v_a_1777_);
v___y_1780_ = _res.v0;
v___y_1781_ = _res.v1;
}
if (v___y_1781_ == 0)
{
lean_object* v___y_1782_; uint8_t v___y_1783_; 
lean_dec(v___y_1780_);
lean_inc(v_mvarId_1772_);
{
struct lean_results_1 _res = l_Lean_MVarId_getTag(v_mvarId_1772_, v_a_1774_, v_a_1775_, v_a_1776_, v_a_1777_);
v___y_1782_ = _res.v0;
v___y_1783_ = _res.v1;
}
if (v___y_1783_ == 0)
{
lean_object* v___f_1784_; lean_object* v___y_1785_; uint8_t v___y_1786_; 
lean_inc(v_fvarId_1773_);
lean_inc(v_mvarId_1772_);
v___f_1784_ = lean_alloc_closure((void*)(l_Lean_MVarId_clearValue___lam__1___boxed), 11, 4);
lean_closure_set(v___f_1784_, 0, v___y_1782_);
lean_closure_set(v___f_1784_, 1, v_mvarId_1772_);
lean_closure_set(v___f_1784_, 2, v_fvarId_1773_);
lean_closure_set(v___f_1784_, 3, v___x_1779_);
{
struct lean_results_1 _res = l_Lean_MVarId_withRevertedFrom___redArg(v_mvarId_1772_, v_fvarId_1773_, v___f_1784_, v_a_1774_, v_a_1775_, v_a_1776_, v_a_1777_);
v___y_1785_ = _res.v0;
v___y_1786_ = _res.v1;
}
if (v___y_1786_ == 0)
{
lean_object* v_snd_1787_; uint8_t v_tag_1788_; 
v_snd_1787_ = lean_ctor_get(v___y_1785_, 1);
lean_inc(v_snd_1787_);
lean_dec(v___y_1785_);
v_tag_1788_ = 0;
struct lean_results_1 _res = {v_snd_1787_, v_tag_1788_};
return _res;
}
else
{
uint8_t v_tag_1789_; 
v_tag_1789_ = 1;
struct lean_results_1 _res = {v___y_1785_, v_tag_1789_};
return _res;
}
}
else
{
uint8_t v_tag_1790_; 
lean_dec(v_fvarId_1773_);
lean_dec(v_mvarId_1772_);
v_tag_1790_ = 1;
struct lean_results_1 _res = {v___y_1782_, v_tag_1790_};
return _res;
}
}
else
{
uint8_t v_tag_1791_; 
lean_dec(v_fvarId_1773_);
lean_dec(v_mvarId_1772_);
v_tag_1791_ = 1;
struct lean_results_1 _res = {v___y_1780_, v_tag_1791_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_clearValue___boxed(lean_object* v_mvarId_1792_, lean_object* v_fvarId_1793_, lean_object* v_a_1794_, lean_object* v_a_1795_, lean_object* v_a_1796_, lean_object* v_a_1797_, lean_object* v_a_1798_){
_start:
{
lean_object* v_res_1799_; 
{
struct lean_results_1 _res = l_Lean_MVarId_clearValue(v_mvarId_1792_, v_fvarId_1793_, v_a_1794_, v_a_1795_, v_a_1796_, v_a_1797_);
v_res_1799_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1799_, 0, _res.v0);
}
lean_dec(v_a_1797_);
lean_dec_ref(v_a_1796_);
lean_dec(v_a_1795_);
lean_dec_ref(v_a_1794_);
return v_res_1799_;
}
}
lean_object* runtime_initialize_Lean_Elab_InfoTree_Main(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_AppBuilder(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_MatchUtil(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_Tactic_Assert(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lean_Meta_Tactic_Replace(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Lean_Elab_InfoTree_Main(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_AppBuilder(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_MatchUtil(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Tactic_Assert(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lean_Meta_Tactic_Replace(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Lean_Elab_InfoTree_Main(uint8_t builtin);
lean_object* initialize_Lean_Meta_AppBuilder(uint8_t builtin);
lean_object* initialize_Lean_Meta_MatchUtil(uint8_t builtin);
lean_object* initialize_Lean_Meta_Tactic_Assert(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lean_Meta_Tactic_Replace(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Lean_Elab_InfoTree_Main(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_AppBuilder(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_MatchUtil(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_Tactic_Assert(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Tactic_Replace(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lean_Meta_Tactic_Replace(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lean_Meta_Tactic_Replace(builtin);
}
#ifdef __cplusplus
}
#endif
