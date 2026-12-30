// Lean compiler output
// Module: Lean.Meta.ForEachExpr
// Imports: public import Lean.Meta.Basic import Init.Data.Range.Polymorphic.Iterators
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
lean_object* l_Lean_Expr_eqv___boxed(lean_object*, lean_object*);
lean_object* l_Lean_Expr_hash___boxed(lean_object*);
lean_object* l_Lean_MonadCacheT_instMonad___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_MonadCacheT_instMonadControl___redArg(lean_object*, lean_object*, lean_object*);
lean_object* l_instMonadControlTOfMonadControl___redArg___lam__3(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_instMonadControlTOfMonadControl___redArg___lam__4(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_ST_Prim_Ref_modifyGetUnsafe___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
lean_object* lean_array_push(lean_object*, lean_object*);
lean_object* lean_expr_instantiate_rev(lean_object*, lean_object*);
lean_object* l_Lean_Meta_withLocalDecl___redArg(lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, uint8_t);
lean_object* l_Lean_Meta_withLetDecl___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, uint8_t);
lean_object* l_ST_Prim_Ref_get___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t lean_expr_eqv(lean_object*, lean_object*);
lean_object* lean_array_get_size(lean_object*);
uint64_t l_Lean_Expr_hash(lean_object*);
uint64_t lean_uint64_shift_right(uint64_t, uint64_t);
uint64_t lean_uint64_xor(uint64_t, uint64_t);
size_t lean_uint64_to_usize(uint64_t);
size_t lean_usize_of_nat(lean_object*);
size_t lean_usize_sub(size_t, size_t);
size_t lean_usize_land(size_t, size_t);
lean_object* lean_array_uget_borrowed(lean_object*, size_t);
lean_object* lean_nat_add(lean_object*, lean_object*);
lean_object* lean_array_uset(lean_object*, size_t, lean_object*);
lean_object* lean_nat_mul(lean_object*, lean_object*);
lean_object* lean_nat_div(lean_object*, lean_object*);
uint8_t lean_nat_dec_le(lean_object*, lean_object*);
lean_object* lean_mk_array(lean_object*, lean_object*);
lean_object* lean_array_propagate_mark(lean_object*, lean_object*);
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
lean_object* lean_ensure_exclusive_array(lean_object*);
lean_object* lean_array_fget_borrowed(lean_object*, lean_object*);
lean_object* lean_array_fset_exclusive_no_dec(lean_object*, lean_object*, lean_object*);
lean_object* lean_st_ref_take(lean_object*);
lean_object* lean_st_ref_put(lean_object*, lean_object*);
struct lean_results_1 {
lean_object* v0;
uint8_t v1;
};
struct lean_results_1 l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalDeclImp(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l___private_Lean_Meta_Basic_0__Lean_Meta_withLetDeclImp(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_st_mk_ref(lean_object*);
lean_object* lean_st_ref_get(lean_object*);
lean_object* l_ST_Prim_mkRef___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l___private_Lean_Meta_Basic_0__Lean_Meta_forallTelescopeReducingAux(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_ReaderT_instMonadLift___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*);
lean_object* l_StateRefT_x27_lift___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Core_liftIOCore___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_instMonadLiftBaseIOEIO___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*);
lean_object* l_IO_instMonadLiftSTRealWorldBaseIO___lam__0___boxed(lean_object*, lean_object*, lean_object*);
lean_object* l_instMonadLiftT___redArg___lam__0___boxed(lean_object*, lean_object*);
lean_object* l_instMonadLiftTOfMonadLift___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*);
size_t lean_array_size(lean_object*);
uint8_t lean_usize_dec_lt(size_t, size_t);
lean_object* l_Lean_MetavarContext_setMVarUserNameTemporarily(lean_object*, lean_object*, lean_object*);
size_t lean_usize_add(size_t, size_t);
lean_object* lean_infer_type(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_Expr_isApp(lean_object*);
lean_object* l_Lean_Expr_getAppNumArgs(lean_object*);
lean_object* l___private_Lean_Expr_0__Lean_Expr_getAppArgsAux(lean_object*, lean_object*);
uint8_t l_Lean_Expr_isMVar(lean_object*);
uint8_t lean_usize_dec_eq(size_t, size_t);
extern lean_object* l_Lean_instInhabitedExpr;
lean_object* l_Lean_Expr_mvarId_x21(lean_object*);
lean_object* lean_array_get_borrowed(lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_getFVarLocalDecl___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_LocalDecl_userName(lean_object*);
struct lean_results_1 l_Lean_Core_mkFreshUserName(lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_MVarId_getDecl(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_Name_isAnonymous(lean_object*);
lean_object* l_Lean_Expr_getAppFn(lean_object*);
uint8_t l_Lean_Expr_hasMVar(lean_object*);
lean_object* l_Lean_instantiateExprMVars___at___00Lean_instantiateMVarsCore_spec__0(lean_object*, lean_object*);
lean_object* l_Array_append___redArg(lean_object*, lean_object*);
lean_object* l_Lean_MVarId_getDecl___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_liftM(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_mkForallFVars(lean_object*, lean_object*, uint8_t, uint8_t, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_ForEachExpr_0__Lean_Meta_visitLambda_visit___redArg___lam__1(lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_ForEachExpr_0__Lean_Meta_visitLambda_visit___redArg___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_ForEachExpr_0__Lean_Meta_visitLambda_visit___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_ForEachExpr_0__Lean_Meta_visitLambda_visit___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_ForEachExpr_0__Lean_Meta_visitLambda_visit(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_array_object l_Lean_Meta_visitLambda___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_Meta_visitLambda___redArg___closed__0 = (const lean_object*)&l_Lean_Meta_visitLambda___redArg___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_Meta_visitLambda___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_visitLambda(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_ForEachExpr_0__Lean_Meta_visitForall_visit___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_ForEachExpr_0__Lean_Meta_visitForall_visit___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_ForEachExpr_0__Lean_Meta_visitForall_visit(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_visitForall___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_visitForall(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_ForEachExpr_0__Lean_Meta_visitLet_visit___redArg___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_ForEachExpr_0__Lean_Meta_visitLet_visit___redArg___lam__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_ForEachExpr_0__Lean_Meta_visitLet_visit___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_ForEachExpr_0__Lean_Meta_visitLet_visit___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_ForEachExpr_0__Lean_Meta_visitLet_visit(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_visitLet___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_visitLet(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___redArg___lam__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___redArg___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___redArg___lam__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___redArg___lam__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___redArg___lam__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___redArg___lam__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___redArg___lam__6(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l___private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Expr_eqv___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___redArg___closed__0 = (const lean_object*)&l___private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___redArg___closed__0_value;
static const lean_closure_object l___private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Expr_hash___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___redArg___closed__1 = (const lean_object*)&l___private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___redArg___closed__1_value;
LEAN_EXPORT lean_object* l___private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___redArg___lam__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___redArg___lam__5(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t);
LEAN_EXPORT lean_object* l___private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___redArg___lam__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___redArg___lam__4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_forEachExpr_x27___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_forEachExpr_x27___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_forEachExpr_x27___redArg___lam__1(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_forEachExpr_x27___redArg___lam__2(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_forEachExpr_x27___redArg___lam__3(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_forEachExpr_x27___redArg___lam__4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_forEachExpr_x27___redArg___lam__5(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_Meta_forEachExpr_x27___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_forEachExpr_x27___redArg___closed__0;
static lean_once_cell_t l_Lean_Meta_forEachExpr_x27___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_forEachExpr_x27___redArg___closed__1;
static lean_once_cell_t l_Lean_Meta_forEachExpr_x27___redArg___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_forEachExpr_x27___redArg___closed__2;
LEAN_EXPORT lean_object* l_Lean_Meta_forEachExpr_x27___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_forEachExpr_x27(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_forEachExpr___redArg___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_forEachExpr___redArg___lam__1(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_forEachExpr___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_forEachExpr(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExprNoPartialApps_x27_visit___redArg___lam__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExprNoPartialApps_x27_visit___redArg___lam__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExprNoPartialApps_x27_visit___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExprNoPartialApps_x27_visit___redArg___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExprNoPartialApps_x27_visitApp___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExprNoPartialApps_x27_visit___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t);
LEAN_EXPORT lean_object* l___private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExprNoPartialApps_x27_visit___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExprNoPartialApps_x27_visit___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExprNoPartialApps_x27_visit___redArg___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExprNoPartialApps_x27_visitApp___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExprNoPartialApps_x27_visit(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExprNoPartialApps_x27_visit___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExprNoPartialApps_x27_visitApp(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExprNoPartialApps_x27_visitApp___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_forEachExprNoPartialApps_x27___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_forEachExprNoPartialApps_x27___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_forEachExprNoPartialApps_x27___redArg___lam__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_forEachExprNoPartialApps_x27___redArg___lam__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_forEachExprNoPartialApps_x27___redArg___lam__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_forEachExprNoPartialApps_x27___redArg___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Lean_Meta_forEachExprNoPartialApps_x27___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_ReaderT_instMonadLift___redArg___lam__0___boxed, .m_arity = 3, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Meta_forEachExprNoPartialApps_x27___redArg___closed__0 = (const lean_object*)&l_Lean_Meta_forEachExprNoPartialApps_x27___redArg___closed__0_value;
static const lean_closure_object l_Lean_Meta_forEachExprNoPartialApps_x27___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*3, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_StateRefT_x27_lift___boxed, .m_arity = 6, .m_num_fixed = 3, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1))} };
static const lean_object* l_Lean_Meta_forEachExprNoPartialApps_x27___redArg___closed__1 = (const lean_object*)&l_Lean_Meta_forEachExprNoPartialApps_x27___redArg___closed__1_value;
static const lean_closure_object l_Lean_Meta_forEachExprNoPartialApps_x27___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Core_liftIOCore___boxed, .m_arity = 5, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Meta_forEachExprNoPartialApps_x27___redArg___closed__2 = (const lean_object*)&l_Lean_Meta_forEachExprNoPartialApps_x27___redArg___closed__2_value;
static const lean_closure_object l_Lean_Meta_forEachExprNoPartialApps_x27___redArg___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_instMonadLiftBaseIOEIO___redArg___lam__0___boxed, .m_arity = 3, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Meta_forEachExprNoPartialApps_x27___redArg___closed__3 = (const lean_object*)&l_Lean_Meta_forEachExprNoPartialApps_x27___redArg___closed__3_value;
static const lean_closure_object l_Lean_Meta_forEachExprNoPartialApps_x27___redArg___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_IO_instMonadLiftSTRealWorldBaseIO___lam__0___boxed, .m_arity = 3, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Meta_forEachExprNoPartialApps_x27___redArg___closed__4 = (const lean_object*)&l_Lean_Meta_forEachExprNoPartialApps_x27___redArg___closed__4_value;
static const lean_closure_object l_Lean_Meta_forEachExprNoPartialApps_x27___redArg___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_instMonadLiftT___redArg___lam__0___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Meta_forEachExprNoPartialApps_x27___redArg___closed__5 = (const lean_object*)&l_Lean_Meta_forEachExprNoPartialApps_x27___redArg___closed__5_value;
static const lean_closure_object l_Lean_Meta_forEachExprNoPartialApps_x27___redArg___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*2, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_instMonadLiftTOfMonadLift___redArg___lam__0, .m_arity = 4, .m_num_fixed = 2, .m_objs = {((lean_object*)&l_Lean_Meta_forEachExprNoPartialApps_x27___redArg___closed__5_value),((lean_object*)&l_Lean_Meta_forEachExprNoPartialApps_x27___redArg___closed__4_value)} };
static const lean_object* l_Lean_Meta_forEachExprNoPartialApps_x27___redArg___closed__6 = (const lean_object*)&l_Lean_Meta_forEachExprNoPartialApps_x27___redArg___closed__6_value;
static const lean_closure_object l_Lean_Meta_forEachExprNoPartialApps_x27___redArg___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*2, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_instMonadLiftTOfMonadLift___redArg___lam__0, .m_arity = 4, .m_num_fixed = 2, .m_objs = {((lean_object*)&l_Lean_Meta_forEachExprNoPartialApps_x27___redArg___closed__6_value),((lean_object*)&l_Lean_Meta_forEachExprNoPartialApps_x27___redArg___closed__3_value)} };
static const lean_object* l_Lean_Meta_forEachExprNoPartialApps_x27___redArg___closed__7 = (const lean_object*)&l_Lean_Meta_forEachExprNoPartialApps_x27___redArg___closed__7_value;
static const lean_closure_object l_Lean_Meta_forEachExprNoPartialApps_x27___redArg___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*2, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_instMonadLiftTOfMonadLift___redArg___lam__0, .m_arity = 4, .m_num_fixed = 2, .m_objs = {((lean_object*)&l_Lean_Meta_forEachExprNoPartialApps_x27___redArg___closed__7_value),((lean_object*)&l_Lean_Meta_forEachExprNoPartialApps_x27___redArg___closed__2_value)} };
static const lean_object* l_Lean_Meta_forEachExprNoPartialApps_x27___redArg___closed__8 = (const lean_object*)&l_Lean_Meta_forEachExprNoPartialApps_x27___redArg___closed__8_value;
static const lean_closure_object l_Lean_Meta_forEachExprNoPartialApps_x27___redArg___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*2, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_instMonadLiftTOfMonadLift___redArg___lam__0, .m_arity = 4, .m_num_fixed = 2, .m_objs = {((lean_object*)&l_Lean_Meta_forEachExprNoPartialApps_x27___redArg___closed__8_value),((lean_object*)&l_Lean_Meta_forEachExprNoPartialApps_x27___redArg___closed__1_value)} };
static const lean_object* l_Lean_Meta_forEachExprNoPartialApps_x27___redArg___closed__9 = (const lean_object*)&l_Lean_Meta_forEachExprNoPartialApps_x27___redArg___closed__9_value;
static const lean_closure_object l_Lean_Meta_forEachExprNoPartialApps_x27___redArg___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*2, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_instMonadLiftTOfMonadLift___redArg___lam__0, .m_arity = 4, .m_num_fixed = 2, .m_objs = {((lean_object*)&l_Lean_Meta_forEachExprNoPartialApps_x27___redArg___closed__9_value),((lean_object*)&l_Lean_Meta_forEachExprNoPartialApps_x27___redArg___closed__0_value)} };
static const lean_object* l_Lean_Meta_forEachExprNoPartialApps_x27___redArg___closed__10 = (const lean_object*)&l_Lean_Meta_forEachExprNoPartialApps_x27___redArg___closed__10_value;
static lean_once_cell_t l_Lean_Meta_forEachExprNoPartialApps_x27___redArg___closed__11_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_forEachExprNoPartialApps_x27___redArg___closed__11;
LEAN_EXPORT lean_object* l_Lean_Meta_forEachExprNoPartialApps_x27___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_forEachExprNoPartialApps_x27(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_forEachExprNoPartialApps___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_forEachExprNoPartialApps(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_ForEachExpr_0__Lean_Meta_shouldInferBinderName___redArg___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_ForEachExpr_0__Lean_Meta_shouldInferBinderName___redArg___lam__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_ForEachExpr_0__Lean_Meta_shouldInferBinderName___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_ForEachExpr_0__Lean_Meta_shouldInferBinderName(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_forallBoundedTelescope___at___00Lean_Meta_setMVarUserNamesAt_spec__1___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_forallBoundedTelescope___at___00Lean_Meta_setMVarUserNamesAt_spec__1___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_forallBoundedTelescope___at___00Lean_Meta_setMVarUserNamesAt_spec__1___redArg(lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_forallBoundedTelescope___at___00Lean_Meta_setMVarUserNamesAt_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_forallBoundedTelescope___at___00Lean_Meta_setMVarUserNamesAt_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_forallBoundedTelescope___at___00Lean_Meta_setMVarUserNamesAt_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_instantiateMVars___at___00Lean_Meta_setMVarUserNamesAt_spec__3___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00Lean_Meta_setMVarUserNamesAt_spec__3___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_instantiateMVars___at___00Lean_Meta_setMVarUserNamesAt_spec__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00Lean_Meta_setMVarUserNamesAt_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_setMVarUserNamesAt_spec__2___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_setMVarUserNamesAt_spec__2___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Array_contains___at___00Lean_Meta_setMVarUserNamesAt_spec__0_spec__0(lean_object*, lean_object*, size_t, size_t);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Array_contains___at___00Lean_Meta_setMVarUserNamesAt_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Array_contains___at___00Lean_Meta_setMVarUserNamesAt_spec__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_contains___at___00Lean_Meta_setMVarUserNamesAt_spec__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_setMVarUserNamesAt_spec__2___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_setMVarUserNamesAt_spec__2___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_setMVarUserNamesAt___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_setMVarUserNamesAt___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_visitForall_visit___at___00Lean_Meta_visitForall___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachExpr___at___00Lean_Meta_setMVarUserNamesAt_spec__4_spec__5_spec__6_spec__9_spec__14_spec__16___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_visitForall_visit___at___00Lean_Meta_visitForall___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachExpr___at___00Lean_Meta_setMVarUserNamesAt_spec__4_spec__5_spec__6_spec__9_spec__14_spec__16___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_visitForall_visit___at___00Lean_Meta_visitForall___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachExpr___at___00Lean_Meta_setMVarUserNamesAt_spec__4_spec__5_spec__6_spec__9_spec__14_spec__16___redArg(lean_object*, uint8_t, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_visitForall_visit___at___00Lean_Meta_visitForall___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachExpr___at___00Lean_Meta_setMVarUserNamesAt_spec__4_spec__5_spec__6_spec__9_spec__14_spec__16___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachExpr___at___00Lean_Meta_setMVarUserNamesAt_spec__4_spec__5_spec__6___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachExpr___at___00Lean_Meta_setMVarUserNamesAt_spec__4_spec__5_spec__6___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachExpr___at___00Lean_Meta_setMVarUserNamesAt_spec__4_spec__5_spec__6_spec__7_spec__8___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachExpr___at___00Lean_Meta_setMVarUserNamesAt_spec__4_spec__5_spec__6_spec__7_spec__8___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachExpr___at___00Lean_Meta_setMVarUserNamesAt_spec__4_spec__5_spec__6_spec__7___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachExpr___at___00Lean_Meta_setMVarUserNamesAt_spec__4_spec__5_spec__6_spec__7___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachExpr___at___00Lean_Meta_setMVarUserNamesAt_spec__4_spec__5_spec__6_spec__8_spec__12___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachExpr___at___00Lean_Meta_setMVarUserNamesAt_spec__4_spec__5_spec__6_spec__8_spec__11_spec__12_spec__16___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachExpr___at___00Lean_Meta_setMVarUserNamesAt_spec__4_spec__5_spec__6_spec__8_spec__11_spec__12___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachExpr___at___00Lean_Meta_setMVarUserNamesAt_spec__4_spec__5_spec__6_spec__8_spec__11___redArg(lean_object*);
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachExpr___at___00Lean_Meta_setMVarUserNamesAt_spec__4_spec__5_spec__6_spec__8_spec__10___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachExpr___at___00Lean_Meta_setMVarUserNamesAt_spec__4_spec__5_spec__6_spec__8_spec__10___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachExpr___at___00Lean_Meta_setMVarUserNamesAt_spec__4_spec__5_spec__6_spec__8___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachExpr___at___00Lean_Meta_setMVarUserNamesAt_spec__4_spec__5_spec__6___lam__1(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachExpr___at___00Lean_Meta_setMVarUserNamesAt_spec__4_spec__5_spec__6___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLetDecl___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_visitLet_visit___at___00Lean_Meta_visitLet___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachExpr___at___00Lean_Meta_setMVarUserNamesAt_spec__4_spec__5_spec__6_spec__11_spec__18_spec__21___redArg(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLetDecl___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_visitLet_visit___at___00Lean_Meta_visitLet___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachExpr___at___00Lean_Meta_setMVarUserNamesAt_spec__4_spec__5_spec__6_spec__11_spec__18_spec__21___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_ForEachExpr_0__Lean_Meta_visitForall_visit___at___00Lean_Meta_visitForall___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachExpr___at___00Lean_Meta_setMVarUserNamesAt_spec__4_spec__5_spec__6_spec__9_spec__14___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_visitForall___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachExpr___at___00Lean_Meta_setMVarUserNamesAt_spec__4_spec__5_spec__6_spec__9(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_ForEachExpr_0__Lean_Meta_visitLambda_visit___at___00Lean_Meta_visitLambda___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachExpr___at___00Lean_Meta_setMVarUserNamesAt_spec__4_spec__5_spec__6_spec__10_spec__16___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_ForEachExpr_0__Lean_Meta_visitLambda_visit___at___00Lean_Meta_visitLambda___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachExpr___at___00Lean_Meta_setMVarUserNamesAt_spec__4_spec__5_spec__6_spec__10_spec__16___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_ForEachExpr_0__Lean_Meta_visitLambda_visit___at___00Lean_Meta_visitLambda___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachExpr___at___00Lean_Meta_setMVarUserNamesAt_spec__4_spec__5_spec__6_spec__10_spec__16(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_visitLambda___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachExpr___at___00Lean_Meta_setMVarUserNamesAt_spec__4_spec__5_spec__6_spec__10(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_ForEachExpr_0__Lean_Meta_visitLet_visit___at___00Lean_Meta_visitLet___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachExpr___at___00Lean_Meta_setMVarUserNamesAt_spec__4_spec__5_spec__6_spec__11_spec__18___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_ForEachExpr_0__Lean_Meta_visitLet_visit___at___00Lean_Meta_visitLet___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachExpr___at___00Lean_Meta_setMVarUserNamesAt_spec__4_spec__5_spec__6_spec__11_spec__18___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_ForEachExpr_0__Lean_Meta_visitLet_visit___at___00Lean_Meta_visitLet___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachExpr___at___00Lean_Meta_setMVarUserNamesAt_spec__4_spec__5_spec__6_spec__11_spec__18(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_visitLet___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachExpr___at___00Lean_Meta_setMVarUserNamesAt_spec__4_spec__5_spec__6_spec__11(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachExpr___at___00Lean_Meta_setMVarUserNamesAt_spec__4_spec__5_spec__6(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_ForEachExpr_0__Lean_Meta_visitForall_visit___at___00Lean_Meta_visitForall___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachExpr___at___00Lean_Meta_setMVarUserNamesAt_spec__4_spec__5_spec__6_spec__9_spec__14(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_ForEachExpr_0__Lean_Meta_visitForall_visit___at___00Lean_Meta_visitForall___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachExpr___at___00Lean_Meta_setMVarUserNamesAt_spec__4_spec__5_spec__6_spec__9_spec__14___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_visitForall___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachExpr___at___00Lean_Meta_setMVarUserNamesAt_spec__4_spec__5_spec__6_spec__9___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_visitLambda___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachExpr___at___00Lean_Meta_setMVarUserNamesAt_spec__4_spec__5_spec__6_spec__10___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_visitLet___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachExpr___at___00Lean_Meta_setMVarUserNamesAt_spec__4_spec__5_spec__6_spec__11___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_ForEachExpr_0__Lean_Meta_visitForall_visit___at___00Lean_Meta_visitForall___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachExpr___at___00Lean_Meta_setMVarUserNamesAt_spec__4_spec__5_spec__6_spec__9_spec__14___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_ForEachExpr_0__Lean_Meta_visitLambda_visit___at___00Lean_Meta_visitLambda___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachExpr___at___00Lean_Meta_setMVarUserNamesAt_spec__4_spec__5_spec__6_spec__10_spec__16___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_ForEachExpr_0__Lean_Meta_visitLet_visit___at___00Lean_Meta_visitLet___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachExpr___at___00Lean_Meta_setMVarUserNamesAt_spec__4_spec__5_spec__6_spec__11_spec__18___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachExpr___at___00Lean_Meta_setMVarUserNamesAt_spec__4_spec__5_spec__6___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachExpr___at___00Lean_Meta_setMVarUserNamesAt_spec__4_spec__5___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachExpr___at___00Lean_Meta_setMVarUserNamesAt_spec__4_spec__5___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachExpr___at___00Lean_Meta_setMVarUserNamesAt_spec__4_spec__5(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachExpr___at___00Lean_Meta_setMVarUserNamesAt_spec__4_spec__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_forEachExpr___at___00Lean_Meta_setMVarUserNamesAt_spec__4___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_forEachExpr___at___00Lean_Meta_setMVarUserNamesAt_spec__4___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_forEachExpr___at___00Lean_Meta_setMVarUserNamesAt_spec__4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_forEachExpr___at___00Lean_Meta_setMVarUserNamesAt_spec__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_array_object l_Lean_Meta_setMVarUserNamesAt___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_Meta_setMVarUserNamesAt___closed__0 = (const lean_object*)&l_Lean_Meta_setMVarUserNamesAt___closed__0_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_setMVarUserNamesAt(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_setMVarUserNamesAt___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_setMVarUserNamesAt_spec__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_setMVarUserNamesAt_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachExpr___at___00Lean_Meta_setMVarUserNamesAt_spec__4_spec__5_spec__6_spec__7(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachExpr___at___00Lean_Meta_setMVarUserNamesAt_spec__4_spec__5_spec__6_spec__7___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachExpr___at___00Lean_Meta_setMVarUserNamesAt_spec__4_spec__5_spec__6_spec__8(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachExpr___at___00Lean_Meta_setMVarUserNamesAt_spec__4_spec__5_spec__6_spec__7_spec__8(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachExpr___at___00Lean_Meta_setMVarUserNamesAt_spec__4_spec__5_spec__6_spec__7_spec__8___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachExpr___at___00Lean_Meta_setMVarUserNamesAt_spec__4_spec__5_spec__6_spec__8_spec__10(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachExpr___at___00Lean_Meta_setMVarUserNamesAt_spec__4_spec__5_spec__6_spec__8_spec__10___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachExpr___at___00Lean_Meta_setMVarUserNamesAt_spec__4_spec__5_spec__6_spec__8_spec__11(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachExpr___at___00Lean_Meta_setMVarUserNamesAt_spec__4_spec__5_spec__6_spec__8_spec__12(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_visitForall_visit___at___00Lean_Meta_visitForall___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachExpr___at___00Lean_Meta_setMVarUserNamesAt_spec__4_spec__5_spec__6_spec__9_spec__14_spec__16(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_visitForall_visit___at___00Lean_Meta_visitForall___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachExpr___at___00Lean_Meta_setMVarUserNamesAt_spec__4_spec__5_spec__6_spec__9_spec__14_spec__16___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLetDecl___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_visitLet_visit___at___00Lean_Meta_visitLet___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachExpr___at___00Lean_Meta_setMVarUserNamesAt_spec__4_spec__5_spec__6_spec__11_spec__18_spec__21(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLetDecl___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_visitLet_visit___at___00Lean_Meta_visitLet___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachExpr___at___00Lean_Meta_setMVarUserNamesAt_spec__4_spec__5_spec__6_spec__11_spec__18_spec__21___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachExpr___at___00Lean_Meta_setMVarUserNamesAt_spec__4_spec__5_spec__6_spec__8_spec__11_spec__12(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachExpr___at___00Lean_Meta_setMVarUserNamesAt_spec__4_spec__5_spec__6_spec__8_spec__11_spec__12_spec__16(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_resetMVarUserNames_spec__0___redArg(lean_object*, size_t, size_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_resetMVarUserNames_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_resetMVarUserNames(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_resetMVarUserNames___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_resetMVarUserNames_spec__0(lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_resetMVarUserNames_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_ForEachExpr_0__Lean_Meta_shouldInferBinderName___at___00Lean_Meta_mkForallFVars_x27_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_ForEachExpr_0__Lean_Meta_shouldInferBinderName___at___00Lean_Meta_mkForallFVars_x27_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_mkForallFVars_x27___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_mkForallFVars_x27___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_mkForallFVars_x27_spec__2_spec__2(lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_mkForallFVars_x27_spec__2_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_mkForallFVars_x27_spec__2(lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_mkForallFVars_x27_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_Meta_mkForallFVars_x27_spec__1(lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_Meta_mkForallFVars_x27_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_mkForallFVars_x27(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_mkForallFVars_x27___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_ForEachExpr_0__Lean_Meta_visitLambda_visit___redArg___lam__1(lean_object* v_inst_1_, lean_object* v_inst_2_, lean_object* v_binderName_3_, uint8_t v_binderInfo_4_, lean_object* v_d_5_, lean_object* v___f_6_, lean_object* v_____r_7_){
_start:
{
uint8_t v___x_8_; lean_object* v___x_9_; 
v___x_8_ = 0;
v___x_9_ = l_Lean_Meta_withLocalDecl___redArg(v_inst_1_, v_inst_2_, v_binderName_3_, v_binderInfo_4_, v_d_5_, v___f_6_, v___x_8_);
return v___x_9_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_ForEachExpr_0__Lean_Meta_visitLambda_visit___redArg___lam__1___boxed(lean_object* v_inst_10_, lean_object* v_inst_11_, lean_object* v_binderName_12_, lean_object* v_binderInfo_13_, lean_object* v_d_14_, lean_object* v___f_15_, lean_object* v_____r_16_){
_start:
{
uint8_t v_binderInfo_63__boxed_17_; lean_object* v_res_18_; 
v_binderInfo_63__boxed_17_ = lean_unbox(v_binderInfo_13_);
v_res_18_ = l___private_Lean_Meta_ForEachExpr_0__Lean_Meta_visitLambda_visit___redArg___lam__1(v_inst_10_, v_inst_11_, v_binderName_12_, v_binderInfo_63__boxed_17_, v_d_14_, v___f_15_, v_____r_16_);
return v_res_18_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_ForEachExpr_0__Lean_Meta_visitLambda_visit___redArg(lean_object* v_inst_19_, lean_object* v_inst_20_, lean_object* v_f_21_, lean_object* v_fvars_22_, lean_object* v_a_23_){
_start:
{
if (lean_ptr_tag(v_a_23_) == 6)
{
lean_object* v_toBind_24_; lean_object* v_binderName_25_; lean_object* v_binderType_26_; lean_object* v_body_27_; uint8_t v_binderInfo_28_; lean_object* v___f_29_; lean_object* v_d_30_; lean_object* v___x_31_; lean_object* v___f_32_; lean_object* v___x_33_; lean_object* v___x_34_; 
v_toBind_24_ = lean_ctor_get(v_inst_19_, 1);
lean_inc(v_toBind_24_);
v_binderName_25_ = lean_ctor_get(v_a_23_, 0);
lean_inc(v_binderName_25_);
v_binderType_26_ = lean_ctor_get(v_a_23_, 1);
lean_inc_ref(v_binderType_26_);
v_body_27_ = lean_ctor_get(v_a_23_, 2);
lean_inc_ref(v_body_27_);
v_binderInfo_28_ = lean_ctor_get_uint8(v_a_23_, sizeof(void*)*3 + 8);
lean_dec_ref_known(v_a_23_, 3);
lean_inc(v_f_21_);
lean_inc_ref(v_inst_20_);
lean_inc_ref(v_inst_19_);
lean_inc_ref(v_fvars_22_);
v___f_29_ = lean_alloc_closure((void*)(l___private_Lean_Meta_ForEachExpr_0__Lean_Meta_visitLambda_visit___redArg___lam__0), 6, 5);
lean_closure_set(v___f_29_, 0, v_fvars_22_);
lean_closure_set(v___f_29_, 1, v_inst_19_);
lean_closure_set(v___f_29_, 2, v_inst_20_);
lean_closure_set(v___f_29_, 3, v_f_21_);
lean_closure_set(v___f_29_, 4, v_body_27_);
v_d_30_ = lean_expr_instantiate_rev(v_binderType_26_, v_fvars_22_);
lean_dec_ref(v_fvars_22_);
lean_dec_ref(v_binderType_26_);
v___x_31_ = lean_box(v_binderInfo_28_);
lean_inc_ref(v_d_30_);
v___f_32_ = lean_alloc_closure((void*)(l___private_Lean_Meta_ForEachExpr_0__Lean_Meta_visitLambda_visit___redArg___lam__1___boxed), 7, 6);
lean_closure_set(v___f_32_, 0, v_inst_20_);
lean_closure_set(v___f_32_, 1, v_inst_19_);
lean_closure_set(v___f_32_, 2, v_binderName_25_);
lean_closure_set(v___f_32_, 3, v___x_31_);
lean_closure_set(v___f_32_, 4, v_d_30_);
lean_closure_set(v___f_32_, 5, v___f_29_);
v___x_33_ = lean_apply_1(v_f_21_, v_d_30_);
v___x_34_ = lean_apply_4(v_toBind_24_, lean_box(0), lean_box(0), v___x_33_, v___f_32_);
return v___x_34_;
}
else
{
lean_object* v___x_35_; lean_object* v___x_36_; 
lean_dec_ref(v_inst_20_);
lean_dec_ref(v_inst_19_);
v___x_35_ = lean_expr_instantiate_rev(v_a_23_, v_fvars_22_);
lean_dec_ref(v_fvars_22_);
lean_dec_ref(v_a_23_);
v___x_36_ = lean_apply_1(v_f_21_, v___x_35_);
return v___x_36_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_ForEachExpr_0__Lean_Meta_visitLambda_visit___redArg___lam__0(lean_object* v_fvars_37_, lean_object* v_inst_38_, lean_object* v_inst_39_, lean_object* v_f_40_, lean_object* v_body_41_, lean_object* v_x_42_){
_start:
{
lean_object* v___x_43_; lean_object* v___x_44_; 
v___x_43_ = lean_array_push(v_fvars_37_, v_x_42_);
v___x_44_ = l___private_Lean_Meta_ForEachExpr_0__Lean_Meta_visitLambda_visit___redArg(v_inst_38_, v_inst_39_, v_f_40_, v___x_43_, v_body_41_);
return v___x_44_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_ForEachExpr_0__Lean_Meta_visitLambda_visit(lean_object* v_m_45_, lean_object* v_inst_46_, lean_object* v_inst_47_, lean_object* v_f_48_, lean_object* v_fvars_49_, lean_object* v_a_50_){
_start:
{
lean_object* v___x_51_; 
v___x_51_ = l___private_Lean_Meta_ForEachExpr_0__Lean_Meta_visitLambda_visit___redArg(v_inst_46_, v_inst_47_, v_f_48_, v_fvars_49_, v_a_50_);
return v___x_51_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_visitLambda___redArg(lean_object* v_inst_54_, lean_object* v_inst_55_, lean_object* v_f_56_, lean_object* v_e_57_){
_start:
{
lean_object* v___x_58_; lean_object* v___x_59_; 
v___x_58_ = ((lean_object*)(l_Lean_Meta_visitLambda___redArg___closed__0));
v___x_59_ = l___private_Lean_Meta_ForEachExpr_0__Lean_Meta_visitLambda_visit___redArg(v_inst_54_, v_inst_55_, v_f_56_, v___x_58_, v_e_57_);
return v___x_59_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_visitLambda(lean_object* v_m_60_, lean_object* v_inst_61_, lean_object* v_inst_62_, lean_object* v_f_63_, lean_object* v_e_64_){
_start:
{
lean_object* v___x_65_; 
v___x_65_ = l_Lean_Meta_visitLambda___redArg(v_inst_61_, v_inst_62_, v_f_63_, v_e_64_);
return v___x_65_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_ForEachExpr_0__Lean_Meta_visitForall_visit___redArg(lean_object* v_inst_66_, lean_object* v_inst_67_, lean_object* v_f_68_, lean_object* v_fvars_69_, lean_object* v_a_70_){
_start:
{
if (lean_ptr_tag(v_a_70_) == 7)
{
lean_object* v_toBind_71_; lean_object* v_binderName_72_; lean_object* v_binderType_73_; lean_object* v_body_74_; uint8_t v_binderInfo_75_; lean_object* v___f_76_; lean_object* v_d_77_; lean_object* v___x_78_; lean_object* v___f_79_; lean_object* v___x_80_; lean_object* v___x_81_; 
v_toBind_71_ = lean_ctor_get(v_inst_66_, 1);
lean_inc(v_toBind_71_);
v_binderName_72_ = lean_ctor_get(v_a_70_, 0);
lean_inc(v_binderName_72_);
v_binderType_73_ = lean_ctor_get(v_a_70_, 1);
lean_inc_ref(v_binderType_73_);
v_body_74_ = lean_ctor_get(v_a_70_, 2);
lean_inc_ref(v_body_74_);
v_binderInfo_75_ = lean_ctor_get_uint8(v_a_70_, sizeof(void*)*3 + 8);
lean_dec_ref_known(v_a_70_, 3);
lean_inc(v_f_68_);
lean_inc_ref(v_inst_67_);
lean_inc_ref(v_inst_66_);
lean_inc_ref(v_fvars_69_);
v___f_76_ = lean_alloc_closure((void*)(l___private_Lean_Meta_ForEachExpr_0__Lean_Meta_visitForall_visit___redArg___lam__0), 6, 5);
lean_closure_set(v___f_76_, 0, v_fvars_69_);
lean_closure_set(v___f_76_, 1, v_inst_66_);
lean_closure_set(v___f_76_, 2, v_inst_67_);
lean_closure_set(v___f_76_, 3, v_f_68_);
lean_closure_set(v___f_76_, 4, v_body_74_);
v_d_77_ = lean_expr_instantiate_rev(v_binderType_73_, v_fvars_69_);
lean_dec_ref(v_fvars_69_);
lean_dec_ref(v_binderType_73_);
v___x_78_ = lean_box(v_binderInfo_75_);
lean_inc_ref(v_d_77_);
v___f_79_ = lean_alloc_closure((void*)(l___private_Lean_Meta_ForEachExpr_0__Lean_Meta_visitLambda_visit___redArg___lam__1___boxed), 7, 6);
lean_closure_set(v___f_79_, 0, v_inst_67_);
lean_closure_set(v___f_79_, 1, v_inst_66_);
lean_closure_set(v___f_79_, 2, v_binderName_72_);
lean_closure_set(v___f_79_, 3, v___x_78_);
lean_closure_set(v___f_79_, 4, v_d_77_);
lean_closure_set(v___f_79_, 5, v___f_76_);
v___x_80_ = lean_apply_1(v_f_68_, v_d_77_);
v___x_81_ = lean_apply_4(v_toBind_71_, lean_box(0), lean_box(0), v___x_80_, v___f_79_);
return v___x_81_;
}
else
{
lean_object* v___x_82_; lean_object* v___x_83_; 
lean_dec_ref(v_inst_67_);
lean_dec_ref(v_inst_66_);
v___x_82_ = lean_expr_instantiate_rev(v_a_70_, v_fvars_69_);
lean_dec_ref(v_fvars_69_);
lean_dec_ref(v_a_70_);
v___x_83_ = lean_apply_1(v_f_68_, v___x_82_);
return v___x_83_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_ForEachExpr_0__Lean_Meta_visitForall_visit___redArg___lam__0(lean_object* v_fvars_84_, lean_object* v_inst_85_, lean_object* v_inst_86_, lean_object* v_f_87_, lean_object* v_body_88_, lean_object* v_x_89_){
_start:
{
lean_object* v___x_90_; lean_object* v___x_91_; 
v___x_90_ = lean_array_push(v_fvars_84_, v_x_89_);
v___x_91_ = l___private_Lean_Meta_ForEachExpr_0__Lean_Meta_visitForall_visit___redArg(v_inst_85_, v_inst_86_, v_f_87_, v___x_90_, v_body_88_);
return v___x_91_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_ForEachExpr_0__Lean_Meta_visitForall_visit(lean_object* v_m_92_, lean_object* v_inst_93_, lean_object* v_inst_94_, lean_object* v_f_95_, lean_object* v_fvars_96_, lean_object* v_a_97_){
_start:
{
lean_object* v___x_98_; 
v___x_98_ = l___private_Lean_Meta_ForEachExpr_0__Lean_Meta_visitForall_visit___redArg(v_inst_93_, v_inst_94_, v_f_95_, v_fvars_96_, v_a_97_);
return v___x_98_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_visitForall___redArg(lean_object* v_inst_99_, lean_object* v_inst_100_, lean_object* v_f_101_, lean_object* v_e_102_){
_start:
{
lean_object* v___x_103_; lean_object* v___x_104_; 
v___x_103_ = ((lean_object*)(l_Lean_Meta_visitLambda___redArg___closed__0));
v___x_104_ = l___private_Lean_Meta_ForEachExpr_0__Lean_Meta_visitForall_visit___redArg(v_inst_99_, v_inst_100_, v_f_101_, v___x_103_, v_e_102_);
return v___x_104_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_visitForall(lean_object* v_m_105_, lean_object* v_inst_106_, lean_object* v_inst_107_, lean_object* v_f_108_, lean_object* v_e_109_){
_start:
{
lean_object* v___x_110_; 
v___x_110_ = l_Lean_Meta_visitForall___redArg(v_inst_106_, v_inst_107_, v_f_108_, v_e_109_);
return v___x_110_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_ForEachExpr_0__Lean_Meta_visitLet_visit___redArg___lam__1(lean_object* v_inst_111_, lean_object* v_inst_112_, lean_object* v_declName_113_, lean_object* v_d_114_, lean_object* v_v_115_, lean_object* v___f_116_, lean_object* v_____r_117_){
_start:
{
uint8_t v___x_118_; uint8_t v___x_119_; lean_object* v___x_120_; 
v___x_118_ = 0;
v___x_119_ = 0;
v___x_120_ = l_Lean_Meta_withLetDecl___redArg(v_inst_111_, v_inst_112_, v_declName_113_, v_d_114_, v_v_115_, v___f_116_, v___x_118_, v___x_119_);
return v___x_120_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_ForEachExpr_0__Lean_Meta_visitLet_visit___redArg___lam__2(lean_object* v_f_121_, lean_object* v_v_122_, lean_object* v_toBind_123_, lean_object* v___f_124_, lean_object* v_____r_125_){
_start:
{
lean_object* v___x_126_; lean_object* v___x_127_; 
v___x_126_ = lean_apply_1(v_f_121_, v_v_122_);
v___x_127_ = lean_apply_4(v_toBind_123_, lean_box(0), lean_box(0), v___x_126_, v___f_124_);
return v___x_127_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_ForEachExpr_0__Lean_Meta_visitLet_visit___redArg(lean_object* v_inst_128_, lean_object* v_inst_129_, lean_object* v_f_130_, lean_object* v_fvars_131_, lean_object* v_a_132_){
_start:
{
if (lean_ptr_tag(v_a_132_) == 8)
{
lean_object* v_toBind_133_; lean_object* v_declName_134_; lean_object* v_type_135_; lean_object* v_value_136_; lean_object* v_body_137_; lean_object* v___f_138_; lean_object* v_d_139_; lean_object* v_v_140_; lean_object* v___f_141_; lean_object* v___f_142_; lean_object* v___x_143_; lean_object* v___x_144_; 
v_toBind_133_ = lean_ctor_get(v_inst_128_, 1);
lean_inc_n(v_toBind_133_, 2);
v_declName_134_ = lean_ctor_get(v_a_132_, 0);
lean_inc(v_declName_134_);
v_type_135_ = lean_ctor_get(v_a_132_, 1);
lean_inc_ref(v_type_135_);
v_value_136_ = lean_ctor_get(v_a_132_, 2);
lean_inc_ref(v_value_136_);
v_body_137_ = lean_ctor_get(v_a_132_, 3);
lean_inc_ref(v_body_137_);
lean_dec_ref_known(v_a_132_, 4);
lean_inc_n(v_f_130_, 2);
lean_inc_ref(v_inst_129_);
lean_inc_ref(v_inst_128_);
lean_inc_ref(v_fvars_131_);
v___f_138_ = lean_alloc_closure((void*)(l___private_Lean_Meta_ForEachExpr_0__Lean_Meta_visitLet_visit___redArg___lam__0), 6, 5);
lean_closure_set(v___f_138_, 0, v_fvars_131_);
lean_closure_set(v___f_138_, 1, v_inst_128_);
lean_closure_set(v___f_138_, 2, v_inst_129_);
lean_closure_set(v___f_138_, 3, v_f_130_);
lean_closure_set(v___f_138_, 4, v_body_137_);
v_d_139_ = lean_expr_instantiate_rev(v_type_135_, v_fvars_131_);
lean_dec_ref(v_type_135_);
v_v_140_ = lean_expr_instantiate_rev(v_value_136_, v_fvars_131_);
lean_dec_ref(v_fvars_131_);
lean_dec_ref(v_value_136_);
lean_inc_ref(v_v_140_);
lean_inc_ref(v_d_139_);
v___f_141_ = lean_alloc_closure((void*)(l___private_Lean_Meta_ForEachExpr_0__Lean_Meta_visitLet_visit___redArg___lam__1), 7, 6);
lean_closure_set(v___f_141_, 0, v_inst_129_);
lean_closure_set(v___f_141_, 1, v_inst_128_);
lean_closure_set(v___f_141_, 2, v_declName_134_);
lean_closure_set(v___f_141_, 3, v_d_139_);
lean_closure_set(v___f_141_, 4, v_v_140_);
lean_closure_set(v___f_141_, 5, v___f_138_);
v___f_142_ = lean_alloc_closure((void*)(l___private_Lean_Meta_ForEachExpr_0__Lean_Meta_visitLet_visit___redArg___lam__2), 5, 4);
lean_closure_set(v___f_142_, 0, v_f_130_);
lean_closure_set(v___f_142_, 1, v_v_140_);
lean_closure_set(v___f_142_, 2, v_toBind_133_);
lean_closure_set(v___f_142_, 3, v___f_141_);
v___x_143_ = lean_apply_1(v_f_130_, v_d_139_);
v___x_144_ = lean_apply_4(v_toBind_133_, lean_box(0), lean_box(0), v___x_143_, v___f_142_);
return v___x_144_;
}
else
{
lean_object* v___x_145_; lean_object* v___x_146_; 
lean_dec_ref(v_inst_129_);
lean_dec_ref(v_inst_128_);
v___x_145_ = lean_expr_instantiate_rev(v_a_132_, v_fvars_131_);
lean_dec_ref(v_fvars_131_);
lean_dec_ref(v_a_132_);
v___x_146_ = lean_apply_1(v_f_130_, v___x_145_);
return v___x_146_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_ForEachExpr_0__Lean_Meta_visitLet_visit___redArg___lam__0(lean_object* v_fvars_147_, lean_object* v_inst_148_, lean_object* v_inst_149_, lean_object* v_f_150_, lean_object* v_body_151_, lean_object* v_x_152_){
_start:
{
lean_object* v___x_153_; lean_object* v___x_154_; 
v___x_153_ = lean_array_push(v_fvars_147_, v_x_152_);
v___x_154_ = l___private_Lean_Meta_ForEachExpr_0__Lean_Meta_visitLet_visit___redArg(v_inst_148_, v_inst_149_, v_f_150_, v___x_153_, v_body_151_);
return v___x_154_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_ForEachExpr_0__Lean_Meta_visitLet_visit(lean_object* v_m_155_, lean_object* v_inst_156_, lean_object* v_inst_157_, lean_object* v_f_158_, lean_object* v_fvars_159_, lean_object* v_a_160_){
_start:
{
lean_object* v___x_161_; 
v___x_161_ = l___private_Lean_Meta_ForEachExpr_0__Lean_Meta_visitLet_visit___redArg(v_inst_156_, v_inst_157_, v_f_158_, v_fvars_159_, v_a_160_);
return v___x_161_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_visitLet___redArg(lean_object* v_inst_162_, lean_object* v_inst_163_, lean_object* v_f_164_, lean_object* v_e_165_){
_start:
{
lean_object* v___x_166_; lean_object* v___x_167_; 
v___x_166_ = ((lean_object*)(l_Lean_Meta_visitLambda___redArg___closed__0));
v___x_167_ = l___private_Lean_Meta_ForEachExpr_0__Lean_Meta_visitLet_visit___redArg(v_inst_162_, v_inst_163_, v_f_164_, v___x_166_, v_e_165_);
return v___x_167_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_visitLet(lean_object* v_m_168_, lean_object* v_inst_169_, lean_object* v_inst_170_, lean_object* v_f_171_, lean_object* v_e_172_){
_start:
{
lean_object* v___x_173_; 
v___x_173_ = l_Lean_Meta_visitLet___redArg(v_inst_169_, v_inst_170_, v_f_171_, v_e_172_);
return v___x_173_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___redArg___lam__0(lean_object* v_toApplicative_174_, lean_object* v_a_175_, lean_object* v_a_176_){
_start:
{
lean_object* v_toPure_177_; lean_object* v___x_178_; 
v_toPure_177_ = lean_ctor_get(v_toApplicative_174_, 1);
lean_inc(v_toPure_177_);
lean_dec_ref(v_toApplicative_174_);
v___x_178_ = lean_apply_2(v_toPure_177_, lean_box(0), v_a_175_);
return v___x_178_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___redArg___lam__1(lean_object* v___x_179_, lean_object* v___x_180_, lean_object* v_e_181_, lean_object* v_a_182_, lean_object* v_s_183_){
_start:
{
lean_object* v___x_184_; lean_object* v___x_185_; lean_object* v___x_186_; 
v___x_184_ = lean_box(0);
v___x_185_ = l_Std_DHashMap_Internal_Raw_u2080_insert___redArg(v___x_179_, v___x_180_, v_s_183_, v_e_181_, v_a_182_);
v___x_186_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_186_, 0, v___x_184_);
lean_ctor_set(v___x_186_, 1, v___x_185_);
return v___x_186_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___redArg___lam__2(lean_object* v_toApplicative_187_, lean_object* v___x_188_, lean_object* v___x_189_, lean_object* v_e_190_, lean_object* v_a_191_, lean_object* v_x_192_, lean_object* v_toBind_193_, lean_object* v_a_194_){
_start:
{
lean_object* v___f_195_; lean_object* v___f_196_; lean_object* v___x_197_; lean_object* v___x_198_; lean_object* v___x_199_; 
v___f_195_ = lean_alloc_closure((void*)(l___private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___redArg___lam__0), 3, 2);
lean_closure_set(v___f_195_, 0, v_toApplicative_187_);
lean_closure_set(v___f_195_, 1, v_a_194_);
v___f_196_ = lean_alloc_closure((void*)(l___private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___redArg___lam__1), 5, 4);
lean_closure_set(v___f_196_, 0, v___x_188_);
lean_closure_set(v___f_196_, 1, v___x_189_);
lean_closure_set(v___f_196_, 2, v_e_190_);
lean_closure_set(v___f_196_, 3, v_a_194_);
lean_inc(v_a_191_);
v___x_197_ = lean_alloc_closure((void*)(l_ST_Prim_Ref_modifyGetUnsafe___boxed), 6, 5);
lean_closure_set(v___x_197_, 0, lean_box(0));
lean_closure_set(v___x_197_, 1, lean_box(0));
lean_closure_set(v___x_197_, 2, lean_box(0));
lean_closure_set(v___x_197_, 3, v_a_191_);
lean_closure_set(v___x_197_, 4, v___f_196_);
v___x_198_ = lean_apply_2(v_x_192_, lean_box(0), v___x_197_);
v___x_199_ = lean_apply_4(v_toBind_193_, lean_box(0), lean_box(0), v___x_198_, v___f_195_);
return v___x_199_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___redArg___lam__2___boxed(lean_object* v_toApplicative_200_, lean_object* v___x_201_, lean_object* v___x_202_, lean_object* v_e_203_, lean_object* v_a_204_, lean_object* v_x_205_, lean_object* v_toBind_206_, lean_object* v_a_207_){
_start:
{
lean_object* v_res_208_; 
v_res_208_ = l___private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___redArg___lam__2(v_toApplicative_200_, v___x_201_, v___x_202_, v_e_203_, v_a_204_, v_x_205_, v_toBind_206_, v_a_207_);
lean_dec(v_a_204_);
return v_res_208_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___redArg___lam__3(lean_object* v_toApplicative_209_, lean_object* v___x_210_, lean_object* v___x_211_, lean_object* v_e_212_, lean_object* v_a_213_){
_start:
{
lean_object* v_toPure_214_; lean_object* v___x_215_; lean_object* v___x_216_; 
v_toPure_214_ = lean_ctor_get(v_toApplicative_209_, 1);
lean_inc(v_toPure_214_);
lean_dec_ref(v_toApplicative_209_);
v___x_215_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___redArg(v___x_210_, v___x_211_, v_a_213_, v_e_212_);
v___x_216_ = lean_apply_2(v_toPure_214_, lean_box(0), v___x_215_);
return v___x_216_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___redArg___lam__3___boxed(lean_object* v_toApplicative_217_, lean_object* v___x_218_, lean_object* v___x_219_, lean_object* v_e_220_, lean_object* v_a_221_){
_start:
{
lean_object* v_res_222_; 
v_res_222_ = l___private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___redArg___lam__3(v_toApplicative_217_, v___x_218_, v___x_219_, v_e_220_, v_a_221_);
lean_dec_ref(v_a_221_);
return v_res_222_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___redArg___lam__6(lean_object* v_fn_223_, lean_object* v_e_224_, lean_object* v_toBind_225_, lean_object* v___f_226_, lean_object* v___f_227_, lean_object* v_toApplicative_228_, lean_object* v_a_229_){
_start:
{
if (!lean_is_scalar(v_a_229_))
{
lean_object* v_val_233_; lean_object* v_toPure_234_; lean_object* v___x_235_; 
lean_dec(v___f_227_);
lean_dec(v___f_226_);
lean_dec(v_toBind_225_);
lean_dec_ref(v_e_224_);
lean_dec(v_fn_223_);
v_val_233_ = lean_ctor_get(v_a_229_, 0);
lean_inc(v_val_233_);
lean_dec_ref_known(v_a_229_, 1);
v_toPure_234_ = lean_ctor_get(v_toApplicative_228_, 1);
lean_inc(v_toPure_234_);
lean_dec_ref(v_toApplicative_228_);
v___x_235_ = lean_apply_2(v_toPure_234_, lean_box(0), v_val_233_);
return v___x_235_;
}
else
{
lean_object* v___x_230_; lean_object* v___x_231_; lean_object* v___x_232_; 
lean_dec_ref(v_toApplicative_228_);
v___x_230_ = lean_apply_1(v_fn_223_, v_e_224_);
lean_inc(v_toBind_225_);
v___x_231_ = lean_apply_4(v_toBind_225_, lean_box(0), lean_box(0), v___x_230_, v___f_226_);
v___x_232_ = lean_apply_4(v_toBind_225_, lean_box(0), lean_box(0), v___x_231_, v___f_227_);
return v___x_232_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___redArg___boxed(lean_object* v_inst_238_, lean_object* v_inst_239_, lean_object* v_fn_240_, lean_object* v_x_241_, lean_object* v_x_242_, lean_object* v_e_243_, lean_object* v_a_244_){
_start:
{
lean_object* v_res_245_; 
v_res_245_ = l___private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___redArg(v_inst_238_, v_inst_239_, v_fn_240_, v_x_241_, v_x_242_, v_e_243_, v_a_244_);
lean_dec(v_a_244_);
return v_res_245_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___redArg___lam__4___boxed(lean_object* v_inst_246_, lean_object* v_inst_247_, lean_object* v_fn_248_, lean_object* v_x_249_, lean_object* v_x_250_, lean_object* v_arg_251_, lean_object* v_a_252_, lean_object* v_a_253_){
_start:
{
lean_object* v_res_254_; 
v_res_254_ = l___private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___redArg___lam__4(v_inst_246_, v_inst_247_, v_fn_248_, v_x_249_, v_x_250_, v_arg_251_, v_a_252_, v_a_253_);
lean_dec(v_a_252_);
return v_res_254_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___redArg___lam__5(lean_object* v_toApplicative_255_, lean_object* v_e_256_, lean_object* v_inst_257_, lean_object* v_inst_258_, lean_object* v_fn_259_, lean_object* v_x_260_, lean_object* v_x_261_, lean_object* v___x_262_, lean_object* v___x_263_, lean_object* v_a_264_, lean_object* v_toBind_265_, uint8_t v_a_266_){
_start:
{
if (v_a_266_ == 0)
{
lean_object* v_toPure_267_; lean_object* v___x_268_; lean_object* v___x_269_; 
lean_dec(v_toBind_265_);
lean_dec_ref(v___x_263_);
lean_dec_ref(v___x_262_);
lean_dec(v_x_261_);
lean_dec(v_fn_259_);
lean_dec_ref(v_inst_258_);
lean_dec_ref(v_inst_257_);
lean_dec_ref(v_e_256_);
v_toPure_267_ = lean_ctor_get(v_toApplicative_255_, 1);
lean_inc(v_toPure_267_);
lean_dec_ref(v_toApplicative_255_);
v___x_268_ = lean_box(0);
v___x_269_ = lean_apply_2(v_toPure_267_, lean_box(0), v___x_268_);
return v___x_269_;
}
else
{
switch(lean_ptr_tag(v_e_256_))
{
case 7:
{
lean_object* v___x_270_; lean_object* v___x_642__overap_271_; lean_object* v___x_272_; 
lean_dec(v_toBind_265_);
lean_dec_ref(v_toApplicative_255_);
v___x_270_ = lean_alloc_closure((void*)(l___private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___redArg___boxed), 7, 5);
lean_closure_set(v___x_270_, 0, v_inst_257_);
lean_closure_set(v___x_270_, 1, v_inst_258_);
lean_closure_set(v___x_270_, 2, v_fn_259_);
lean_closure_set(v___x_270_, 3, v_x_260_);
lean_closure_set(v___x_270_, 4, v_x_261_);
v___x_642__overap_271_ = l_Lean_Meta_visitForall___redArg(v___x_262_, v___x_263_, v___x_270_, v_e_256_);
lean_inc(v_a_264_);
v___x_272_ = lean_apply_1(v___x_642__overap_271_, v_a_264_);
return v___x_272_;
}
case 6:
{
lean_object* v___x_273_; lean_object* v___x_648__overap_274_; lean_object* v___x_275_; 
lean_dec(v_toBind_265_);
lean_dec_ref(v_toApplicative_255_);
v___x_273_ = lean_alloc_closure((void*)(l___private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___redArg___boxed), 7, 5);
lean_closure_set(v___x_273_, 0, v_inst_257_);
lean_closure_set(v___x_273_, 1, v_inst_258_);
lean_closure_set(v___x_273_, 2, v_fn_259_);
lean_closure_set(v___x_273_, 3, v_x_260_);
lean_closure_set(v___x_273_, 4, v_x_261_);
v___x_648__overap_274_ = l_Lean_Meta_visitLambda___redArg(v___x_262_, v___x_263_, v___x_273_, v_e_256_);
lean_inc(v_a_264_);
v___x_275_ = lean_apply_1(v___x_648__overap_274_, v_a_264_);
return v___x_275_;
}
case 8:
{
lean_object* v___x_276_; lean_object* v___x_655__overap_277_; lean_object* v___x_278_; 
lean_dec(v_toBind_265_);
lean_dec_ref(v_toApplicative_255_);
v___x_276_ = lean_alloc_closure((void*)(l___private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___redArg___boxed), 7, 5);
lean_closure_set(v___x_276_, 0, v_inst_257_);
lean_closure_set(v___x_276_, 1, v_inst_258_);
lean_closure_set(v___x_276_, 2, v_fn_259_);
lean_closure_set(v___x_276_, 3, v_x_260_);
lean_closure_set(v___x_276_, 4, v_x_261_);
v___x_655__overap_277_ = l_Lean_Meta_visitLet___redArg(v___x_262_, v___x_263_, v___x_276_, v_e_256_);
lean_inc(v_a_264_);
v___x_278_ = lean_apply_1(v___x_655__overap_277_, v_a_264_);
return v___x_278_;
}
case 5:
{
lean_object* v_fn_279_; lean_object* v_arg_280_; lean_object* v___f_281_; lean_object* v___x_282_; lean_object* v___x_283_; 
lean_dec_ref(v___x_263_);
lean_dec_ref(v___x_262_);
lean_dec_ref(v_toApplicative_255_);
v_fn_279_ = lean_ctor_get(v_e_256_, 0);
lean_inc_ref(v_fn_279_);
v_arg_280_ = lean_ctor_get(v_e_256_, 1);
lean_inc_ref(v_arg_280_);
lean_dec_ref_known(v_e_256_, 2);
lean_inc(v_a_264_);
lean_inc(v_x_261_);
lean_inc(v_fn_259_);
lean_inc_ref(v_inst_258_);
lean_inc_ref(v_inst_257_);
v___f_281_ = lean_alloc_closure((void*)(l___private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___redArg___lam__4___boxed), 8, 7);
lean_closure_set(v___f_281_, 0, v_inst_257_);
lean_closure_set(v___f_281_, 1, v_inst_258_);
lean_closure_set(v___f_281_, 2, v_fn_259_);
lean_closure_set(v___f_281_, 3, v_x_260_);
lean_closure_set(v___f_281_, 4, v_x_261_);
lean_closure_set(v___f_281_, 5, v_arg_280_);
lean_closure_set(v___f_281_, 6, v_a_264_);
v___x_282_ = l___private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___redArg(v_inst_257_, v_inst_258_, v_fn_259_, v_x_260_, v_x_261_, v_fn_279_, v_a_264_);
v___x_283_ = lean_apply_4(v_toBind_265_, lean_box(0), lean_box(0), v___x_282_, v___f_281_);
return v___x_283_;
}
case 10:
{
lean_object* v_expr_284_; lean_object* v___x_285_; 
lean_dec(v_toBind_265_);
lean_dec_ref(v___x_263_);
lean_dec_ref(v___x_262_);
lean_dec_ref(v_toApplicative_255_);
v_expr_284_ = lean_ctor_get(v_e_256_, 1);
lean_inc_ref(v_expr_284_);
lean_dec_ref_known(v_e_256_, 2);
v___x_285_ = l___private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___redArg(v_inst_257_, v_inst_258_, v_fn_259_, v_x_260_, v_x_261_, v_expr_284_, v_a_264_);
return v___x_285_;
}
case 11:
{
lean_object* v_struct_286_; lean_object* v___x_287_; 
lean_dec(v_toBind_265_);
lean_dec_ref(v___x_263_);
lean_dec_ref(v___x_262_);
lean_dec_ref(v_toApplicative_255_);
v_struct_286_ = lean_ctor_get(v_e_256_, 2);
lean_inc_ref(v_struct_286_);
lean_dec_ref_known(v_e_256_, 3);
v___x_287_ = l___private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___redArg(v_inst_257_, v_inst_258_, v_fn_259_, v_x_260_, v_x_261_, v_struct_286_, v_a_264_);
return v___x_287_;
}
default: 
{
lean_object* v_toPure_288_; lean_object* v___x_289_; lean_object* v___x_290_; 
lean_dec(v_toBind_265_);
lean_dec_ref(v___x_263_);
lean_dec_ref(v___x_262_);
lean_dec(v_x_261_);
lean_dec(v_fn_259_);
lean_dec_ref(v_inst_258_);
lean_dec_ref(v_inst_257_);
lean_dec_ref(v_e_256_);
v_toPure_288_ = lean_ctor_get(v_toApplicative_255_, 1);
lean_inc(v_toPure_288_);
lean_dec_ref(v_toApplicative_255_);
v___x_289_ = lean_box(0);
v___x_290_ = lean_apply_2(v_toPure_288_, lean_box(0), v___x_289_);
return v___x_290_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___redArg___lam__5___boxed(lean_object* v_toApplicative_291_, lean_object* v_e_292_, lean_object* v_inst_293_, lean_object* v_inst_294_, lean_object* v_fn_295_, lean_object* v_x_296_, lean_object* v_x_297_, lean_object* v___x_298_, lean_object* v___x_299_, lean_object* v_a_300_, lean_object* v_toBind_301_, lean_object* v_a_302_){
_start:
{
uint8_t v_a_boxed_303_; lean_object* v_res_304_; 
v_a_boxed_303_ = lean_unbox(v_a_302_);
v_res_304_ = l___private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___redArg___lam__5(v_toApplicative_291_, v_e_292_, v_inst_293_, v_inst_294_, v_fn_295_, v_x_296_, v_x_297_, v___x_298_, v___x_299_, v_a_300_, v_toBind_301_, v_a_boxed_303_);
lean_dec(v_a_300_);
return v_res_304_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___redArg(lean_object* v_inst_305_, lean_object* v_inst_306_, lean_object* v_fn_307_, lean_object* v_x_308_, lean_object* v_x_309_, lean_object* v_e_310_, lean_object* v_a_311_){
_start:
{
lean_object* v___x_312_; lean_object* v___x_313_; lean_object* v___x_314_; lean_object* v___x_315_; lean_object* v___f_316_; lean_object* v___f_317_; lean_object* v___x_318_; lean_object* v_toApplicative_319_; lean_object* v_toBind_320_; lean_object* v___f_321_; lean_object* v___f_322_; lean_object* v___f_323_; lean_object* v___f_324_; lean_object* v___x_325_; lean_object* v___x_326_; lean_object* v___x_327_; lean_object* v___x_328_; 
v___x_312_ = ((lean_object*)(l___private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___redArg___closed__0));
v___x_313_ = ((lean_object*)(l___private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___redArg___closed__1));
lean_inc_ref(v_inst_305_);
v___x_314_ = l_Lean_MonadCacheT_instMonad___redArg(v_x_308_, v___x_312_, v___x_313_, v_inst_305_);
v___x_315_ = l_Lean_MonadCacheT_instMonadControl___redArg(v_x_308_, v___x_312_, v___x_313_);
lean_inc_ref_n(v_inst_306_, 2);
lean_inc_ref(v___x_315_);
v___f_316_ = lean_alloc_closure((void*)(l_instMonadControlTOfMonadControl___redArg___lam__3), 4, 2);
lean_closure_set(v___f_316_, 0, v___x_315_);
lean_closure_set(v___f_316_, 1, v_inst_306_);
v___f_317_ = lean_alloc_closure((void*)(l_instMonadControlTOfMonadControl___redArg___lam__4), 4, 2);
lean_closure_set(v___f_317_, 0, v___x_315_);
lean_closure_set(v___f_317_, 1, v_inst_306_);
v___x_318_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_318_, 0, v___f_316_);
lean_ctor_set(v___x_318_, 1, v___f_317_);
v_toApplicative_319_ = lean_ctor_get(v_inst_305_, 0);
lean_inc_ref_n(v_toApplicative_319_, 4);
v_toBind_320_ = lean_ctor_get(v_inst_305_, 1);
lean_inc_n(v_toBind_320_, 5);
lean_inc_n(v_x_309_, 2);
lean_inc_n(v_a_311_, 3);
lean_inc_ref_n(v_e_310_, 3);
v___f_321_ = lean_alloc_closure((void*)(l___private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___redArg___lam__2___boxed), 8, 7);
lean_closure_set(v___f_321_, 0, v_toApplicative_319_);
lean_closure_set(v___f_321_, 1, v___x_312_);
lean_closure_set(v___f_321_, 2, v___x_313_);
lean_closure_set(v___f_321_, 3, v_e_310_);
lean_closure_set(v___f_321_, 4, v_a_311_);
lean_closure_set(v___f_321_, 5, v_x_309_);
lean_closure_set(v___f_321_, 6, v_toBind_320_);
v___f_322_ = lean_alloc_closure((void*)(l___private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___redArg___lam__3___boxed), 5, 4);
lean_closure_set(v___f_322_, 0, v_toApplicative_319_);
lean_closure_set(v___f_322_, 1, v___x_312_);
lean_closure_set(v___f_322_, 2, v___x_313_);
lean_closure_set(v___f_322_, 3, v_e_310_);
lean_inc(v_fn_307_);
v___f_323_ = lean_alloc_closure((void*)(l___private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___redArg___lam__5___boxed), 12, 11);
lean_closure_set(v___f_323_, 0, v_toApplicative_319_);
lean_closure_set(v___f_323_, 1, v_e_310_);
lean_closure_set(v___f_323_, 2, v_inst_305_);
lean_closure_set(v___f_323_, 3, v_inst_306_);
lean_closure_set(v___f_323_, 4, v_fn_307_);
lean_closure_set(v___f_323_, 5, v_x_308_);
lean_closure_set(v___f_323_, 6, v_x_309_);
lean_closure_set(v___f_323_, 7, v___x_314_);
lean_closure_set(v___f_323_, 8, v___x_318_);
lean_closure_set(v___f_323_, 9, v_a_311_);
lean_closure_set(v___f_323_, 10, v_toBind_320_);
v___f_324_ = lean_alloc_closure((void*)(l___private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___redArg___lam__6), 7, 6);
lean_closure_set(v___f_324_, 0, v_fn_307_);
lean_closure_set(v___f_324_, 1, v_e_310_);
lean_closure_set(v___f_324_, 2, v_toBind_320_);
lean_closure_set(v___f_324_, 3, v___f_323_);
lean_closure_set(v___f_324_, 4, v___f_321_);
lean_closure_set(v___f_324_, 5, v_toApplicative_319_);
v___x_325_ = lean_alloc_closure((void*)(l_ST_Prim_Ref_get___boxed), 4, 3);
lean_closure_set(v___x_325_, 0, lean_box(0));
lean_closure_set(v___x_325_, 1, lean_box(0));
lean_closure_set(v___x_325_, 2, v_a_311_);
v___x_326_ = lean_apply_2(v_x_309_, lean_box(0), v___x_325_);
v___x_327_ = lean_apply_4(v_toBind_320_, lean_box(0), lean_box(0), v___x_326_, v___f_322_);
v___x_328_ = lean_apply_4(v_toBind_320_, lean_box(0), lean_box(0), v___x_327_, v___f_324_);
return v___x_328_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___redArg___lam__4(lean_object* v_inst_329_, lean_object* v_inst_330_, lean_object* v_fn_331_, lean_object* v_x_332_, lean_object* v_x_333_, lean_object* v_arg_334_, lean_object* v_a_335_, lean_object* v_a_336_){
_start:
{
lean_object* v___x_337_; 
v___x_337_ = l___private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___redArg(v_inst_329_, v_inst_330_, v_fn_331_, v_x_332_, v_x_333_, v_arg_334_, v_a_335_);
return v___x_337_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit(lean_object* v_m_338_, lean_object* v_inst_339_, lean_object* v_inst_340_, lean_object* v_fn_341_, lean_object* v_x_342_, lean_object* v_x_343_, lean_object* v_e_344_, lean_object* v_a_345_){
_start:
{
lean_object* v___x_346_; 
v___x_346_ = l___private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___redArg(v_inst_339_, v_inst_340_, v_fn_341_, v_x_342_, v_x_343_, v_e_344_, v_a_345_);
return v___x_346_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___boxed(lean_object* v_m_347_, lean_object* v_inst_348_, lean_object* v_inst_349_, lean_object* v_fn_350_, lean_object* v_x_351_, lean_object* v_x_352_, lean_object* v_e_353_, lean_object* v_a_354_){
_start:
{
lean_object* v_res_355_; 
v_res_355_ = l___private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit(v_m_347_, v_inst_348_, v_inst_349_, v_fn_350_, v_x_351_, v_x_352_, v_e_353_, v_a_354_);
lean_dec(v_a_354_);
return v_res_355_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_forEachExpr_x27___redArg___lam__0(lean_object* v_x_356_, lean_object* v___y_357_, lean_object* v___y_358_, lean_object* v___y_359_, lean_object* v___y_360_){
_start:
{
lean_object* v___x_362_; uint8_t v_tag_363_; 
v___x_362_ = lean_apply_1(v_x_356_, lean_box(0));
v_tag_363_ = 0;
struct lean_results_1 _res = {v___x_362_, v_tag_363_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_forEachExpr_x27___redArg___lam__0___boxed(lean_object* v_x_364_, lean_object* v___y_365_, lean_object* v___y_366_, lean_object* v___y_367_, lean_object* v___y_368_, lean_object* v___y_369_){
_start:
{
lean_object* v_res_370_; 
{
struct lean_results_1 _res = l_Lean_Meta_forEachExpr_x27___redArg___lam__0(v_x_364_, v___y_365_, v___y_366_, v___y_367_, v___y_368_);
v_res_370_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_370_, 0, _res.v0);
}
lean_dec(v___y_368_);
lean_dec_ref(v___y_367_);
lean_dec(v___y_366_);
lean_dec_ref(v___y_365_);
return v_res_370_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_forEachExpr_x27___redArg___lam__1(lean_object* v_inst_371_, lean_object* v_00_u03b1_372_, lean_object* v_x_373_){
_start:
{
lean_object* v___f_374_; lean_object* v___x_375_; 
v___f_374_ = lean_alloc_closure((void*)(l_Lean_Meta_forEachExpr_x27___redArg___lam__0___boxed), 6, 1);
lean_closure_set(v___f_374_, 0, v_x_373_);
v___x_375_ = lean_apply_2(v_inst_371_, lean_box(0), v___f_374_);
return v___x_375_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_forEachExpr_x27___redArg___lam__2(lean_object* v_toPure_376_, lean_object* v_____x_377_){
_start:
{
lean_object* v_fst_378_; lean_object* v___x_379_; 
v_fst_378_ = lean_ctor_get(v_____x_377_, 0);
lean_inc(v_fst_378_);
lean_dec_ref(v_____x_377_);
v___x_379_ = lean_apply_2(v_toPure_376_, lean_box(0), v_fst_378_);
return v___x_379_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_forEachExpr_x27___redArg___lam__3(lean_object* v_a_380_, lean_object* v_toPure_381_, lean_object* v_s_382_){
_start:
{
lean_object* v___x_383_; lean_object* v___x_384_; 
v___x_383_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_383_, 0, v_a_380_);
lean_ctor_set(v___x_383_, 1, v_s_382_);
v___x_384_ = lean_apply_2(v_toPure_381_, lean_box(0), v___x_383_);
return v___x_384_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_forEachExpr_x27___redArg___lam__4(lean_object* v_toPure_385_, lean_object* v_ref_386_, lean_object* v_x_387_, lean_object* v_toBind_388_, lean_object* v_a_389_){
_start:
{
lean_object* v___f_390_; lean_object* v___x_391_; lean_object* v___x_392_; lean_object* v___x_393_; 
v___f_390_ = lean_alloc_closure((void*)(l_Lean_Meta_forEachExpr_x27___redArg___lam__3), 3, 2);
lean_closure_set(v___f_390_, 0, v_a_389_);
lean_closure_set(v___f_390_, 1, v_toPure_385_);
v___x_391_ = lean_alloc_closure((void*)(l_ST_Prim_Ref_get___boxed), 4, 3);
lean_closure_set(v___x_391_, 0, lean_box(0));
lean_closure_set(v___x_391_, 1, lean_box(0));
lean_closure_set(v___x_391_, 2, v_ref_386_);
v___x_392_ = lean_apply_2(v_x_387_, lean_box(0), v___x_391_);
v___x_393_ = lean_apply_4(v_toBind_388_, lean_box(0), lean_box(0), v___x_392_, v___f_390_);
return v___x_393_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_forEachExpr_x27___redArg___lam__5(lean_object* v_toPure_394_, lean_object* v_x_395_, lean_object* v_toBind_396_, lean_object* v_inst_397_, lean_object* v_inst_398_, lean_object* v_fn_399_, lean_object* v_x_400_, lean_object* v_input_401_, lean_object* v_ref_402_){
_start:
{
lean_object* v___f_403_; lean_object* v___x_404_; lean_object* v___x_405_; 
lean_inc(v_toBind_396_);
lean_inc(v_x_395_);
lean_inc(v_ref_402_);
v___f_403_ = lean_alloc_closure((void*)(l_Lean_Meta_forEachExpr_x27___redArg___lam__4), 5, 4);
lean_closure_set(v___f_403_, 0, v_toPure_394_);
lean_closure_set(v___f_403_, 1, v_ref_402_);
lean_closure_set(v___f_403_, 2, v_x_395_);
lean_closure_set(v___f_403_, 3, v_toBind_396_);
v___x_404_ = l___private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___redArg(v_inst_397_, v_inst_398_, v_fn_399_, v_x_400_, v_x_395_, v_input_401_, v_ref_402_);
lean_dec(v_ref_402_);
v___x_405_ = lean_apply_4(v_toBind_396_, lean_box(0), lean_box(0), v___x_404_, v___f_403_);
return v___x_405_;
}
}
static lean_object* _init_l_Lean_Meta_forEachExpr_x27___redArg___closed__0(void){
_start:
{
lean_object* v___x_406_; lean_object* v___x_407_; lean_object* v___x_408_; 
v___x_406_ = lean_box(0);
v___x_407_ = lean_unsigned_to_nat(16u);
v___x_408_ = lean_mk_array(v___x_407_, v___x_406_);
return v___x_408_;
}
}
static lean_object* _init_l_Lean_Meta_forEachExpr_x27___redArg___closed__1(void){
_start:
{
lean_object* v___x_409_; lean_object* v___x_410_; lean_object* v___x_411_; 
v___x_409_ = lean_obj_once(&l_Lean_Meta_forEachExpr_x27___redArg___closed__0, &l_Lean_Meta_forEachExpr_x27___redArg___closed__0_once, _init_l_Lean_Meta_forEachExpr_x27___redArg___closed__0);
v___x_410_ = lean_unsigned_to_nat(0u);
v___x_411_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_411_, 0, v___x_410_);
lean_ctor_set(v___x_411_, 1, v___x_409_);
return v___x_411_;
}
}
static lean_object* _init_l_Lean_Meta_forEachExpr_x27___redArg___closed__2(void){
_start:
{
lean_object* v___x_412_; lean_object* v___x_413_; 
v___x_412_ = lean_obj_once(&l_Lean_Meta_forEachExpr_x27___redArg___closed__1, &l_Lean_Meta_forEachExpr_x27___redArg___closed__1_once, _init_l_Lean_Meta_forEachExpr_x27___redArg___closed__1);
v___x_413_ = lean_alloc_closure((void*)(l_ST_Prim_mkRef___boxed), 4, 3);
lean_closure_set(v___x_413_, 0, lean_box(0));
lean_closure_set(v___x_413_, 1, lean_box(0));
lean_closure_set(v___x_413_, 2, v___x_412_);
return v___x_413_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_forEachExpr_x27___redArg(lean_object* v_inst_414_, lean_object* v_inst_415_, lean_object* v_inst_416_, lean_object* v_input_417_, lean_object* v_fn_418_){
_start:
{
lean_object* v_x_419_; lean_object* v_toApplicative_420_; lean_object* v_toBind_421_; lean_object* v_toPure_422_; lean_object* v_x_423_; lean_object* v___x_424_; lean_object* v___x_425_; lean_object* v___f_426_; lean_object* v___f_427_; lean_object* v___x_428_; lean_object* v___x_429_; 
v_x_419_ = lean_box(0);
v_toApplicative_420_ = lean_ctor_get(v_inst_414_, 0);
v_toBind_421_ = lean_ctor_get(v_inst_414_, 1);
lean_inc_n(v_toBind_421_, 3);
v_toPure_422_ = lean_ctor_get(v_toApplicative_420_, 1);
lean_inc_n(v_toPure_422_, 2);
lean_inc(v_inst_415_);
v_x_423_ = lean_alloc_closure((void*)(l_Lean_Meta_forEachExpr_x27___redArg___lam__1), 3, 1);
lean_closure_set(v_x_423_, 0, v_inst_415_);
v___x_424_ = lean_obj_once(&l_Lean_Meta_forEachExpr_x27___redArg___closed__2, &l_Lean_Meta_forEachExpr_x27___redArg___closed__2_once, _init_l_Lean_Meta_forEachExpr_x27___redArg___closed__2);
v___x_425_ = l_Lean_Meta_forEachExpr_x27___redArg___lam__1(v_inst_415_, lean_box(0), v___x_424_);
v___f_426_ = lean_alloc_closure((void*)(l_Lean_Meta_forEachExpr_x27___redArg___lam__2), 2, 1);
lean_closure_set(v___f_426_, 0, v_toPure_422_);
v___f_427_ = lean_alloc_closure((void*)(l_Lean_Meta_forEachExpr_x27___redArg___lam__5), 9, 8);
lean_closure_set(v___f_427_, 0, v_toPure_422_);
lean_closure_set(v___f_427_, 1, v_x_423_);
lean_closure_set(v___f_427_, 2, v_toBind_421_);
lean_closure_set(v___f_427_, 3, v_inst_414_);
lean_closure_set(v___f_427_, 4, v_inst_416_);
lean_closure_set(v___f_427_, 5, v_fn_418_);
lean_closure_set(v___f_427_, 6, v_x_419_);
lean_closure_set(v___f_427_, 7, v_input_417_);
v___x_428_ = lean_apply_4(v_toBind_421_, lean_box(0), lean_box(0), v___x_425_, v___f_427_);
v___x_429_ = lean_apply_4(v_toBind_421_, lean_box(0), lean_box(0), v___x_428_, v___f_426_);
return v___x_429_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_forEachExpr_x27(lean_object* v_m_430_, lean_object* v_inst_431_, lean_object* v_inst_432_, lean_object* v_inst_433_, lean_object* v_input_434_, lean_object* v_fn_435_){
_start:
{
lean_object* v___x_436_; 
v___x_436_ = l_Lean_Meta_forEachExpr_x27___redArg(v_inst_431_, v_inst_432_, v_inst_433_, v_input_434_, v_fn_435_);
return v___x_436_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_forEachExpr___redArg___lam__0(lean_object* v_toPure_437_, lean_object* v_____r_438_){
_start:
{
uint8_t v___x_439_; lean_object* v___x_440_; lean_object* v___x_441_; 
v___x_439_ = 1;
v___x_440_ = lean_box(v___x_439_);
v___x_441_ = lean_apply_2(v_toPure_437_, lean_box(0), v___x_440_);
return v___x_441_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_forEachExpr___redArg___lam__1(lean_object* v_f_442_, lean_object* v_toBind_443_, lean_object* v___f_444_, lean_object* v_e_445_){
_start:
{
lean_object* v___x_446_; lean_object* v___x_447_; 
v___x_446_ = lean_apply_1(v_f_442_, v_e_445_);
v___x_447_ = lean_apply_4(v_toBind_443_, lean_box(0), lean_box(0), v___x_446_, v___f_444_);
return v___x_447_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_forEachExpr___redArg(lean_object* v_inst_448_, lean_object* v_inst_449_, lean_object* v_inst_450_, lean_object* v_e_451_, lean_object* v_f_452_){
_start:
{
lean_object* v_toApplicative_453_; lean_object* v_toBind_454_; lean_object* v_toPure_455_; lean_object* v___f_456_; lean_object* v___f_457_; lean_object* v___x_458_; 
v_toApplicative_453_ = lean_ctor_get(v_inst_448_, 0);
v_toBind_454_ = lean_ctor_get(v_inst_448_, 1);
v_toPure_455_ = lean_ctor_get(v_toApplicative_453_, 1);
lean_inc(v_toPure_455_);
v___f_456_ = lean_alloc_closure((void*)(l_Lean_Meta_forEachExpr___redArg___lam__0), 2, 1);
lean_closure_set(v___f_456_, 0, v_toPure_455_);
lean_inc(v_toBind_454_);
v___f_457_ = lean_alloc_closure((void*)(l_Lean_Meta_forEachExpr___redArg___lam__1), 4, 3);
lean_closure_set(v___f_457_, 0, v_f_452_);
lean_closure_set(v___f_457_, 1, v_toBind_454_);
lean_closure_set(v___f_457_, 2, v___f_456_);
v___x_458_ = l_Lean_Meta_forEachExpr_x27___redArg(v_inst_448_, v_inst_449_, v_inst_450_, v_e_451_, v___f_457_);
return v___x_458_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_forEachExpr(lean_object* v_m_459_, lean_object* v_inst_460_, lean_object* v_inst_461_, lean_object* v_inst_462_, lean_object* v_e_463_, lean_object* v_f_464_){
_start:
{
lean_object* v___x_465_; 
v___x_465_ = l_Lean_Meta_forEachExpr___redArg(v_inst_460_, v_inst_461_, v_inst_462_, v_e_463_, v_f_464_);
return v___x_465_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExprNoPartialApps_x27_visit___redArg___lam__2(lean_object* v_toApplicative_466_, lean_object* v___x_467_, lean_object* v___x_468_, lean_object* v_e_469_, lean_object* v_a_470_, lean_object* v_inst_471_, lean_object* v_toBind_472_, lean_object* v_a_473_){
_start:
{
lean_object* v___f_474_; lean_object* v___f_475_; lean_object* v___x_476_; lean_object* v___x_477_; lean_object* v___x_478_; 
v___f_474_ = lean_alloc_closure((void*)(l___private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___redArg___lam__0), 3, 2);
lean_closure_set(v___f_474_, 0, v_toApplicative_466_);
lean_closure_set(v___f_474_, 1, v_a_473_);
v___f_475_ = lean_alloc_closure((void*)(l___private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___redArg___lam__1), 5, 4);
lean_closure_set(v___f_475_, 0, v___x_467_);
lean_closure_set(v___f_475_, 1, v___x_468_);
lean_closure_set(v___f_475_, 2, v_e_469_);
lean_closure_set(v___f_475_, 3, v_a_473_);
lean_inc(v_a_470_);
v___x_476_ = lean_alloc_closure((void*)(l_ST_Prim_Ref_modifyGetUnsafe___boxed), 6, 5);
lean_closure_set(v___x_476_, 0, lean_box(0));
lean_closure_set(v___x_476_, 1, lean_box(0));
lean_closure_set(v___x_476_, 2, lean_box(0));
lean_closure_set(v___x_476_, 3, v_a_470_);
lean_closure_set(v___x_476_, 4, v___f_475_);
v___x_477_ = lean_apply_2(v_inst_471_, lean_box(0), v___x_476_);
v___x_478_ = lean_apply_4(v_toBind_472_, lean_box(0), lean_box(0), v___x_477_, v___f_474_);
return v___x_478_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExprNoPartialApps_x27_visit___redArg___lam__2___boxed(lean_object* v_toApplicative_479_, lean_object* v___x_480_, lean_object* v___x_481_, lean_object* v_e_482_, lean_object* v_a_483_, lean_object* v_inst_484_, lean_object* v_toBind_485_, lean_object* v_a_486_){
_start:
{
lean_object* v_res_487_; 
v_res_487_ = l___private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExprNoPartialApps_x27_visit___redArg___lam__2(v_toApplicative_479_, v___x_480_, v___x_481_, v_e_482_, v_a_483_, v_inst_484_, v_toBind_485_, v_a_486_);
lean_dec(v_a_483_);
return v_res_487_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExprNoPartialApps_x27_visit___redArg___boxed(lean_object* v_inst_488_, lean_object* v_inst_489_, lean_object* v_fn_490_, lean_object* v_inst_491_, lean_object* v_inst_492_, lean_object* v_e_493_, lean_object* v_a_494_){
_start:
{
lean_object* v_res_495_; 
v_res_495_ = l___private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExprNoPartialApps_x27_visit___redArg(v_inst_488_, v_inst_489_, v_fn_490_, v_inst_491_, v_inst_492_, v_e_493_, v_a_494_);
lean_dec(v_a_494_);
return v_res_495_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExprNoPartialApps_x27_visit___redArg___lam__1___boxed(lean_object* v_inst_496_, lean_object* v_inst_497_, lean_object* v_fn_498_, lean_object* v_inst_499_, lean_object* v_inst_500_, lean_object* v_arg_501_, lean_object* v_a_502_, lean_object* v_a_503_){
_start:
{
lean_object* v_res_504_; 
v_res_504_ = l___private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExprNoPartialApps_x27_visit___redArg___lam__1(v_inst_496_, v_inst_497_, v_fn_498_, v_inst_499_, v_inst_500_, v_arg_501_, v_a_502_, v_a_503_);
lean_dec(v_a_502_);
return v_res_504_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExprNoPartialApps_x27_visitApp___redArg(lean_object* v_inst_505_, lean_object* v_inst_506_, lean_object* v_fn_507_, lean_object* v_inst_508_, lean_object* v_inst_509_, lean_object* v_a_510_, lean_object* v_a_511_){
_start:
{
if (lean_ptr_tag(v_a_510_) == 5)
{
lean_object* v_fn_512_; lean_object* v_arg_513_; lean_object* v_toBind_514_; lean_object* v___f_515_; lean_object* v___x_516_; lean_object* v___x_517_; 
v_fn_512_ = lean_ctor_get(v_a_510_, 0);
lean_inc_ref(v_fn_512_);
v_arg_513_ = lean_ctor_get(v_a_510_, 1);
lean_inc_ref(v_arg_513_);
lean_dec_ref_known(v_a_510_, 2);
v_toBind_514_ = lean_ctor_get(v_inst_505_, 1);
lean_inc(v_toBind_514_);
lean_inc(v_a_511_);
lean_inc(v_inst_509_);
lean_inc(v_fn_507_);
lean_inc_ref(v_inst_506_);
lean_inc_ref(v_inst_505_);
v___f_515_ = lean_alloc_closure((void*)(l___private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExprNoPartialApps_x27_visit___redArg___lam__1___boxed), 8, 7);
lean_closure_set(v___f_515_, 0, v_inst_505_);
lean_closure_set(v___f_515_, 1, v_inst_506_);
lean_closure_set(v___f_515_, 2, v_fn_507_);
lean_closure_set(v___f_515_, 3, v_inst_508_);
lean_closure_set(v___f_515_, 4, v_inst_509_);
lean_closure_set(v___f_515_, 5, v_arg_513_);
lean_closure_set(v___f_515_, 6, v_a_511_);
v___x_516_ = l___private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExprNoPartialApps_x27_visitApp___redArg(v_inst_505_, v_inst_506_, v_fn_507_, v_inst_508_, v_inst_509_, v_fn_512_, v_a_511_);
v___x_517_ = lean_apply_4(v_toBind_514_, lean_box(0), lean_box(0), v___x_516_, v___f_515_);
return v___x_517_;
}
else
{
lean_object* v___x_518_; 
v___x_518_ = l___private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExprNoPartialApps_x27_visit___redArg(v_inst_505_, v_inst_506_, v_fn_507_, v_inst_508_, v_inst_509_, v_a_510_, v_a_511_);
return v___x_518_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExprNoPartialApps_x27_visit___redArg___lam__0(lean_object* v_toApplicative_519_, lean_object* v_e_520_, lean_object* v_inst_521_, lean_object* v_inst_522_, lean_object* v_fn_523_, lean_object* v_inst_524_, lean_object* v_inst_525_, lean_object* v___x_526_, lean_object* v___x_527_, lean_object* v_a_528_, lean_object* v_toBind_529_, uint8_t v_a_530_){
_start:
{
if (v_a_530_ == 0)
{
lean_object* v_toPure_531_; lean_object* v___x_532_; lean_object* v___x_533_; 
lean_dec(v_toBind_529_);
lean_dec_ref(v___x_527_);
lean_dec_ref(v___x_526_);
lean_dec(v_inst_525_);
lean_dec(v_fn_523_);
lean_dec_ref(v_inst_522_);
lean_dec_ref(v_inst_521_);
lean_dec_ref(v_e_520_);
v_toPure_531_ = lean_ctor_get(v_toApplicative_519_, 1);
lean_inc(v_toPure_531_);
lean_dec_ref(v_toApplicative_519_);
v___x_532_ = lean_box(0);
v___x_533_ = lean_apply_2(v_toPure_531_, lean_box(0), v___x_532_);
return v___x_533_;
}
else
{
switch(lean_ptr_tag(v_e_520_))
{
case 7:
{
lean_object* v___x_534_; lean_object* v___x_713__overap_535_; lean_object* v___x_536_; 
lean_dec(v_toBind_529_);
lean_dec_ref(v_toApplicative_519_);
v___x_534_ = lean_alloc_closure((void*)(l___private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExprNoPartialApps_x27_visit___redArg___boxed), 7, 5);
lean_closure_set(v___x_534_, 0, v_inst_521_);
lean_closure_set(v___x_534_, 1, v_inst_522_);
lean_closure_set(v___x_534_, 2, v_fn_523_);
lean_closure_set(v___x_534_, 3, v_inst_524_);
lean_closure_set(v___x_534_, 4, v_inst_525_);
v___x_713__overap_535_ = l_Lean_Meta_visitForall___redArg(v___x_526_, v___x_527_, v___x_534_, v_e_520_);
lean_inc(v_a_528_);
v___x_536_ = lean_apply_1(v___x_713__overap_535_, v_a_528_);
return v___x_536_;
}
case 6:
{
lean_object* v___x_537_; lean_object* v___x_719__overap_538_; lean_object* v___x_539_; 
lean_dec(v_toBind_529_);
lean_dec_ref(v_toApplicative_519_);
v___x_537_ = lean_alloc_closure((void*)(l___private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExprNoPartialApps_x27_visit___redArg___boxed), 7, 5);
lean_closure_set(v___x_537_, 0, v_inst_521_);
lean_closure_set(v___x_537_, 1, v_inst_522_);
lean_closure_set(v___x_537_, 2, v_fn_523_);
lean_closure_set(v___x_537_, 3, v_inst_524_);
lean_closure_set(v___x_537_, 4, v_inst_525_);
v___x_719__overap_538_ = l_Lean_Meta_visitLambda___redArg(v___x_526_, v___x_527_, v___x_537_, v_e_520_);
lean_inc(v_a_528_);
v___x_539_ = lean_apply_1(v___x_719__overap_538_, v_a_528_);
return v___x_539_;
}
case 8:
{
lean_object* v___x_540_; lean_object* v___x_726__overap_541_; lean_object* v___x_542_; 
lean_dec(v_toBind_529_);
lean_dec_ref(v_toApplicative_519_);
v___x_540_ = lean_alloc_closure((void*)(l___private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExprNoPartialApps_x27_visit___redArg___boxed), 7, 5);
lean_closure_set(v___x_540_, 0, v_inst_521_);
lean_closure_set(v___x_540_, 1, v_inst_522_);
lean_closure_set(v___x_540_, 2, v_fn_523_);
lean_closure_set(v___x_540_, 3, v_inst_524_);
lean_closure_set(v___x_540_, 4, v_inst_525_);
v___x_726__overap_541_ = l_Lean_Meta_visitLet___redArg(v___x_526_, v___x_527_, v___x_540_, v_e_520_);
lean_inc(v_a_528_);
v___x_542_ = lean_apply_1(v___x_726__overap_541_, v_a_528_);
return v___x_542_;
}
case 5:
{
lean_object* v_fn_543_; lean_object* v_arg_544_; lean_object* v___f_545_; lean_object* v___x_546_; lean_object* v___x_547_; 
lean_dec_ref(v___x_527_);
lean_dec_ref(v___x_526_);
lean_dec_ref(v_toApplicative_519_);
v_fn_543_ = lean_ctor_get(v_e_520_, 0);
lean_inc_ref(v_fn_543_);
v_arg_544_ = lean_ctor_get(v_e_520_, 1);
lean_inc_ref(v_arg_544_);
lean_dec_ref_known(v_e_520_, 2);
lean_inc(v_a_528_);
lean_inc(v_inst_525_);
lean_inc(v_fn_523_);
lean_inc_ref(v_inst_522_);
lean_inc_ref(v_inst_521_);
v___f_545_ = lean_alloc_closure((void*)(l___private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExprNoPartialApps_x27_visit___redArg___lam__1___boxed), 8, 7);
lean_closure_set(v___f_545_, 0, v_inst_521_);
lean_closure_set(v___f_545_, 1, v_inst_522_);
lean_closure_set(v___f_545_, 2, v_fn_523_);
lean_closure_set(v___f_545_, 3, v_inst_524_);
lean_closure_set(v___f_545_, 4, v_inst_525_);
lean_closure_set(v___f_545_, 5, v_arg_544_);
lean_closure_set(v___f_545_, 6, v_a_528_);
v___x_546_ = l___private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExprNoPartialApps_x27_visitApp___redArg(v_inst_521_, v_inst_522_, v_fn_523_, v_inst_524_, v_inst_525_, v_fn_543_, v_a_528_);
v___x_547_ = lean_apply_4(v_toBind_529_, lean_box(0), lean_box(0), v___x_546_, v___f_545_);
return v___x_547_;
}
case 10:
{
lean_object* v_expr_548_; lean_object* v___x_549_; 
lean_dec(v_toBind_529_);
lean_dec_ref(v___x_527_);
lean_dec_ref(v___x_526_);
lean_dec_ref(v_toApplicative_519_);
v_expr_548_ = lean_ctor_get(v_e_520_, 1);
lean_inc_ref(v_expr_548_);
lean_dec_ref_known(v_e_520_, 2);
v___x_549_ = l___private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExprNoPartialApps_x27_visit___redArg(v_inst_521_, v_inst_522_, v_fn_523_, v_inst_524_, v_inst_525_, v_expr_548_, v_a_528_);
return v___x_549_;
}
case 11:
{
lean_object* v_struct_550_; lean_object* v___x_551_; 
lean_dec(v_toBind_529_);
lean_dec_ref(v___x_527_);
lean_dec_ref(v___x_526_);
lean_dec_ref(v_toApplicative_519_);
v_struct_550_ = lean_ctor_get(v_e_520_, 2);
lean_inc_ref(v_struct_550_);
lean_dec_ref_known(v_e_520_, 3);
v___x_551_ = l___private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExprNoPartialApps_x27_visit___redArg(v_inst_521_, v_inst_522_, v_fn_523_, v_inst_524_, v_inst_525_, v_struct_550_, v_a_528_);
return v___x_551_;
}
default: 
{
lean_object* v_toPure_552_; lean_object* v___x_553_; lean_object* v___x_554_; 
lean_dec(v_toBind_529_);
lean_dec_ref(v___x_527_);
lean_dec_ref(v___x_526_);
lean_dec(v_inst_525_);
lean_dec(v_fn_523_);
lean_dec_ref(v_inst_522_);
lean_dec_ref(v_inst_521_);
lean_dec_ref(v_e_520_);
v_toPure_552_ = lean_ctor_get(v_toApplicative_519_, 1);
lean_inc(v_toPure_552_);
lean_dec_ref(v_toApplicative_519_);
v___x_553_ = lean_box(0);
v___x_554_ = lean_apply_2(v_toPure_552_, lean_box(0), v___x_553_);
return v___x_554_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExprNoPartialApps_x27_visit___redArg___lam__0___boxed(lean_object* v_toApplicative_555_, lean_object* v_e_556_, lean_object* v_inst_557_, lean_object* v_inst_558_, lean_object* v_fn_559_, lean_object* v_inst_560_, lean_object* v_inst_561_, lean_object* v___x_562_, lean_object* v___x_563_, lean_object* v_a_564_, lean_object* v_toBind_565_, lean_object* v_a_566_){
_start:
{
uint8_t v_a_boxed_567_; lean_object* v_res_568_; 
v_a_boxed_567_ = lean_unbox(v_a_566_);
v_res_568_ = l___private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExprNoPartialApps_x27_visit___redArg___lam__0(v_toApplicative_555_, v_e_556_, v_inst_557_, v_inst_558_, v_fn_559_, v_inst_560_, v_inst_561_, v___x_562_, v___x_563_, v_a_564_, v_toBind_565_, v_a_boxed_567_);
lean_dec(v_a_564_);
return v_res_568_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExprNoPartialApps_x27_visit___redArg(lean_object* v_inst_569_, lean_object* v_inst_570_, lean_object* v_fn_571_, lean_object* v_inst_572_, lean_object* v_inst_573_, lean_object* v_e_574_, lean_object* v_a_575_){
_start:
{
lean_object* v___x_576_; lean_object* v___x_577_; lean_object* v___x_578_; lean_object* v___x_579_; lean_object* v___f_580_; lean_object* v___f_581_; lean_object* v___x_582_; lean_object* v_toApplicative_583_; lean_object* v_toBind_584_; lean_object* v___f_585_; lean_object* v___f_586_; lean_object* v___f_587_; lean_object* v___f_588_; lean_object* v___x_589_; lean_object* v___x_590_; lean_object* v___x_591_; lean_object* v___x_592_; 
v___x_576_ = ((lean_object*)(l___private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___redArg___closed__0));
v___x_577_ = ((lean_object*)(l___private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___redArg___closed__1));
lean_inc_ref(v_inst_569_);
v___x_578_ = l_Lean_MonadCacheT_instMonad___redArg(v_inst_572_, v___x_576_, v___x_577_, v_inst_569_);
v___x_579_ = l_Lean_MonadCacheT_instMonadControl___redArg(v_inst_572_, v___x_576_, v___x_577_);
lean_inc_ref_n(v_inst_570_, 2);
lean_inc_ref(v___x_579_);
v___f_580_ = lean_alloc_closure((void*)(l_instMonadControlTOfMonadControl___redArg___lam__3), 4, 2);
lean_closure_set(v___f_580_, 0, v___x_579_);
lean_closure_set(v___f_580_, 1, v_inst_570_);
v___f_581_ = lean_alloc_closure((void*)(l_instMonadControlTOfMonadControl___redArg___lam__4), 4, 2);
lean_closure_set(v___f_581_, 0, v___x_579_);
lean_closure_set(v___f_581_, 1, v_inst_570_);
v___x_582_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_582_, 0, v___f_580_);
lean_ctor_set(v___x_582_, 1, v___f_581_);
v_toApplicative_583_ = lean_ctor_get(v_inst_569_, 0);
lean_inc_ref_n(v_toApplicative_583_, 4);
v_toBind_584_ = lean_ctor_get(v_inst_569_, 1);
lean_inc_n(v_toBind_584_, 5);
lean_inc_n(v_inst_573_, 2);
lean_inc_n(v_a_575_, 3);
lean_inc_ref_n(v_e_574_, 3);
v___f_585_ = lean_alloc_closure((void*)(l___private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExprNoPartialApps_x27_visit___redArg___lam__2___boxed), 8, 7);
lean_closure_set(v___f_585_, 0, v_toApplicative_583_);
lean_closure_set(v___f_585_, 1, v___x_576_);
lean_closure_set(v___f_585_, 2, v___x_577_);
lean_closure_set(v___f_585_, 3, v_e_574_);
lean_closure_set(v___f_585_, 4, v_a_575_);
lean_closure_set(v___f_585_, 5, v_inst_573_);
lean_closure_set(v___f_585_, 6, v_toBind_584_);
v___f_586_ = lean_alloc_closure((void*)(l___private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___redArg___lam__3___boxed), 5, 4);
lean_closure_set(v___f_586_, 0, v_toApplicative_583_);
lean_closure_set(v___f_586_, 1, v___x_576_);
lean_closure_set(v___f_586_, 2, v___x_577_);
lean_closure_set(v___f_586_, 3, v_e_574_);
lean_inc(v_fn_571_);
v___f_587_ = lean_alloc_closure((void*)(l___private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExprNoPartialApps_x27_visit___redArg___lam__0___boxed), 12, 11);
lean_closure_set(v___f_587_, 0, v_toApplicative_583_);
lean_closure_set(v___f_587_, 1, v_e_574_);
lean_closure_set(v___f_587_, 2, v_inst_569_);
lean_closure_set(v___f_587_, 3, v_inst_570_);
lean_closure_set(v___f_587_, 4, v_fn_571_);
lean_closure_set(v___f_587_, 5, v_inst_572_);
lean_closure_set(v___f_587_, 6, v_inst_573_);
lean_closure_set(v___f_587_, 7, v___x_578_);
lean_closure_set(v___f_587_, 8, v___x_582_);
lean_closure_set(v___f_587_, 9, v_a_575_);
lean_closure_set(v___f_587_, 10, v_toBind_584_);
v___f_588_ = lean_alloc_closure((void*)(l___private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___redArg___lam__6), 7, 6);
lean_closure_set(v___f_588_, 0, v_fn_571_);
lean_closure_set(v___f_588_, 1, v_e_574_);
lean_closure_set(v___f_588_, 2, v_toBind_584_);
lean_closure_set(v___f_588_, 3, v___f_587_);
lean_closure_set(v___f_588_, 4, v___f_585_);
lean_closure_set(v___f_588_, 5, v_toApplicative_583_);
v___x_589_ = lean_alloc_closure((void*)(l_ST_Prim_Ref_get___boxed), 4, 3);
lean_closure_set(v___x_589_, 0, lean_box(0));
lean_closure_set(v___x_589_, 1, lean_box(0));
lean_closure_set(v___x_589_, 2, v_a_575_);
v___x_590_ = lean_apply_2(v_inst_573_, lean_box(0), v___x_589_);
v___x_591_ = lean_apply_4(v_toBind_584_, lean_box(0), lean_box(0), v___x_590_, v___f_586_);
v___x_592_ = lean_apply_4(v_toBind_584_, lean_box(0), lean_box(0), v___x_591_, v___f_588_);
return v___x_592_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExprNoPartialApps_x27_visit___redArg___lam__1(lean_object* v_inst_593_, lean_object* v_inst_594_, lean_object* v_fn_595_, lean_object* v_inst_596_, lean_object* v_inst_597_, lean_object* v_arg_598_, lean_object* v_a_599_, lean_object* v_a_600_){
_start:
{
lean_object* v___x_601_; 
v___x_601_ = l___private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExprNoPartialApps_x27_visit___redArg(v_inst_593_, v_inst_594_, v_fn_595_, v_inst_596_, v_inst_597_, v_arg_598_, v_a_599_);
return v___x_601_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExprNoPartialApps_x27_visitApp___redArg___boxed(lean_object* v_inst_602_, lean_object* v_inst_603_, lean_object* v_fn_604_, lean_object* v_inst_605_, lean_object* v_inst_606_, lean_object* v_a_607_, lean_object* v_a_608_){
_start:
{
lean_object* v_res_609_; 
v_res_609_ = l___private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExprNoPartialApps_x27_visitApp___redArg(v_inst_602_, v_inst_603_, v_fn_604_, v_inst_605_, v_inst_606_, v_a_607_, v_a_608_);
lean_dec(v_a_608_);
return v_res_609_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExprNoPartialApps_x27_visit(lean_object* v_m_610_, lean_object* v_inst_611_, lean_object* v_inst_612_, lean_object* v_fn_613_, lean_object* v_00_u03c9_614_, lean_object* v_inst_615_, lean_object* v_inst_616_, lean_object* v_e_617_, lean_object* v_a_618_){
_start:
{
lean_object* v___x_619_; 
v___x_619_ = l___private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExprNoPartialApps_x27_visit___redArg(v_inst_611_, v_inst_612_, v_fn_613_, v_inst_615_, v_inst_616_, v_e_617_, v_a_618_);
return v___x_619_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExprNoPartialApps_x27_visit___boxed(lean_object* v_m_620_, lean_object* v_inst_621_, lean_object* v_inst_622_, lean_object* v_fn_623_, lean_object* v_00_u03c9_624_, lean_object* v_inst_625_, lean_object* v_inst_626_, lean_object* v_e_627_, lean_object* v_a_628_){
_start:
{
lean_object* v_res_629_; 
v_res_629_ = l___private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExprNoPartialApps_x27_visit(v_m_620_, v_inst_621_, v_inst_622_, v_fn_623_, v_00_u03c9_624_, v_inst_625_, v_inst_626_, v_e_627_, v_a_628_);
lean_dec(v_a_628_);
return v_res_629_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExprNoPartialApps_x27_visitApp(lean_object* v_m_630_, lean_object* v_inst_631_, lean_object* v_inst_632_, lean_object* v_fn_633_, lean_object* v_00_u03c9_634_, lean_object* v_inst_635_, lean_object* v_inst_636_, lean_object* v_a_637_, lean_object* v_a_638_){
_start:
{
lean_object* v___x_639_; 
v___x_639_ = l___private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExprNoPartialApps_x27_visitApp___redArg(v_inst_631_, v_inst_632_, v_fn_633_, v_inst_635_, v_inst_636_, v_a_637_, v_a_638_);
return v___x_639_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExprNoPartialApps_x27_visitApp___boxed(lean_object* v_m_640_, lean_object* v_inst_641_, lean_object* v_inst_642_, lean_object* v_fn_643_, lean_object* v_00_u03c9_644_, lean_object* v_inst_645_, lean_object* v_inst_646_, lean_object* v_a_647_, lean_object* v_a_648_){
_start:
{
lean_object* v_res_649_; 
v_res_649_ = l___private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExprNoPartialApps_x27_visitApp(v_m_640_, v_inst_641_, v_inst_642_, v_fn_643_, v_00_u03c9_644_, v_inst_645_, v_inst_646_, v_a_647_, v_a_648_);
lean_dec(v_a_648_);
return v_res_649_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_forEachExprNoPartialApps_x27___redArg___lam__0(lean_object* v___x_650_, lean_object* v___y_651_, lean_object* v___y_652_, lean_object* v___y_653_, lean_object* v___y_654_){
_start:
{
lean_object* v___x_656_; uint8_t v_tag_657_; 
v___x_656_ = lean_st_mk_ref(v___x_650_);
v_tag_657_ = 0;
struct lean_results_1 _res = {v___x_656_, v_tag_657_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_forEachExprNoPartialApps_x27___redArg___lam__0___boxed(lean_object* v___x_658_, lean_object* v___y_659_, lean_object* v___y_660_, lean_object* v___y_661_, lean_object* v___y_662_, lean_object* v___y_663_){
_start:
{
lean_object* v_res_664_; 
{
struct lean_results_1 _res = l_Lean_Meta_forEachExprNoPartialApps_x27___redArg___lam__0(v___x_658_, v___y_659_, v___y_660_, v___y_661_, v___y_662_);
v_res_664_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_664_, 0, _res.v0);
}
lean_dec(v___y_662_);
lean_dec_ref(v___y_661_);
lean_dec(v___y_660_);
lean_dec_ref(v___y_659_);
return v_res_664_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_forEachExprNoPartialApps_x27___redArg___lam__2(lean_object* v_ref_665_, lean_object* v___y_666_, lean_object* v___y_667_, lean_object* v___y_668_, lean_object* v___y_669_){
_start:
{
lean_object* v___x_671_; uint8_t v_tag_672_; 
v___x_671_ = lean_st_ref_get(v_ref_665_);
v_tag_672_ = 0;
struct lean_results_1 _res = {v___x_671_, v_tag_672_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_forEachExprNoPartialApps_x27___redArg___lam__2___boxed(lean_object* v_ref_673_, lean_object* v___y_674_, lean_object* v___y_675_, lean_object* v___y_676_, lean_object* v___y_677_, lean_object* v___y_678_){
_start:
{
lean_object* v_res_679_; 
{
struct lean_results_1 _res = l_Lean_Meta_forEachExprNoPartialApps_x27___redArg___lam__2(v_ref_673_, v___y_674_, v___y_675_, v___y_676_, v___y_677_);
v_res_679_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_679_, 0, _res.v0);
}
lean_dec(v___y_677_);
lean_dec_ref(v___y_676_);
lean_dec(v___y_675_);
lean_dec_ref(v___y_674_);
lean_dec(v_ref_673_);
return v_res_679_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_forEachExprNoPartialApps_x27___redArg___lam__3(lean_object* v_toPure_680_, lean_object* v_inst_681_, lean_object* v___f_682_, lean_object* v_toBind_683_, lean_object* v_a_684_){
_start:
{
lean_object* v___f_685_; lean_object* v___x_686_; lean_object* v___x_687_; 
v___f_685_ = lean_alloc_closure((void*)(l_Lean_Meta_forEachExpr_x27___redArg___lam__3), 3, 2);
lean_closure_set(v___f_685_, 0, v_a_684_);
lean_closure_set(v___f_685_, 1, v_toPure_680_);
v___x_686_ = lean_apply_2(v_inst_681_, lean_box(0), v___f_682_);
v___x_687_ = lean_apply_4(v_toBind_683_, lean_box(0), lean_box(0), v___x_686_, v___f_685_);
return v___x_687_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_forEachExprNoPartialApps_x27___redArg___lam__1(lean_object* v_toPure_688_, lean_object* v_inst_689_, lean_object* v_toBind_690_, lean_object* v_inst_691_, lean_object* v_inst_692_, lean_object* v_fn_693_, lean_object* v_x_694_, lean_object* v___f_695_, lean_object* v_input_696_, lean_object* v_ref_697_){
_start:
{
lean_object* v___f_698_; lean_object* v___f_699_; lean_object* v___x_700_; lean_object* v___x_701_; 
lean_inc(v_ref_697_);
v___f_698_ = lean_alloc_closure((void*)(l_Lean_Meta_forEachExprNoPartialApps_x27___redArg___lam__2___boxed), 6, 1);
lean_closure_set(v___f_698_, 0, v_ref_697_);
lean_inc(v_toBind_690_);
v___f_699_ = lean_alloc_closure((void*)(l_Lean_Meta_forEachExprNoPartialApps_x27___redArg___lam__3), 5, 4);
lean_closure_set(v___f_699_, 0, v_toPure_688_);
lean_closure_set(v___f_699_, 1, v_inst_689_);
lean_closure_set(v___f_699_, 2, v___f_698_);
lean_closure_set(v___f_699_, 3, v_toBind_690_);
v___x_700_ = l___private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExprNoPartialApps_x27_visit___redArg(v_inst_691_, v_inst_692_, v_fn_693_, v_x_694_, v___f_695_, v_input_696_, v_ref_697_);
lean_dec(v_ref_697_);
v___x_701_ = lean_apply_4(v_toBind_690_, lean_box(0), lean_box(0), v___x_700_, v___f_699_);
return v___x_701_;
}
}
static lean_object* _init_l_Lean_Meta_forEachExprNoPartialApps_x27___redArg___closed__11(void){
_start:
{
lean_object* v___x_723_; lean_object* v___f_724_; 
v___x_723_ = lean_obj_once(&l_Lean_Meta_forEachExpr_x27___redArg___closed__1, &l_Lean_Meta_forEachExpr_x27___redArg___closed__1_once, _init_l_Lean_Meta_forEachExpr_x27___redArg___closed__1);
v___f_724_ = lean_alloc_closure((void*)(l_Lean_Meta_forEachExprNoPartialApps_x27___redArg___lam__0___boxed), 6, 1);
lean_closure_set(v___f_724_, 0, v___x_723_);
return v___f_724_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_forEachExprNoPartialApps_x27___redArg(lean_object* v_inst_725_, lean_object* v_inst_726_, lean_object* v_inst_727_, lean_object* v_input_728_, lean_object* v_fn_729_){
_start:
{
lean_object* v_x_730_; lean_object* v_toApplicative_731_; lean_object* v_toBind_732_; lean_object* v_toPure_733_; lean_object* v_x_734_; lean_object* v___f_735_; lean_object* v___f_736_; lean_object* v___f_737_; lean_object* v___x_738_; lean_object* v___f_739_; lean_object* v___f_740_; lean_object* v___x_741_; lean_object* v___x_742_; 
v_x_730_ = lean_box(0);
v_toApplicative_731_ = lean_ctor_get(v_inst_725_, 0);
v_toBind_732_ = lean_ctor_get(v_inst_725_, 1);
lean_inc_n(v_toBind_732_, 3);
v_toPure_733_ = lean_ctor_get(v_toApplicative_731_, 1);
lean_inc_n(v_toPure_733_, 2);
lean_inc_n(v_inst_726_, 2);
v_x_734_ = lean_alloc_closure((void*)(l_liftM), 5, 3);
lean_closure_set(v_x_734_, 0, lean_box(0));
lean_closure_set(v_x_734_, 1, lean_box(0));
lean_closure_set(v_x_734_, 2, v_inst_726_);
v___f_735_ = ((lean_object*)(l_Lean_Meta_forEachExprNoPartialApps_x27___redArg___closed__10));
v___f_736_ = lean_alloc_closure((void*)(l_instMonadLiftTOfMonadLift___redArg___lam__0), 4, 2);
lean_closure_set(v___f_736_, 0, v___f_735_);
lean_closure_set(v___f_736_, 1, v_x_734_);
v___f_737_ = lean_obj_once(&l_Lean_Meta_forEachExprNoPartialApps_x27___redArg___closed__11, &l_Lean_Meta_forEachExprNoPartialApps_x27___redArg___closed__11_once, _init_l_Lean_Meta_forEachExprNoPartialApps_x27___redArg___closed__11);
v___x_738_ = lean_apply_2(v_inst_726_, lean_box(0), v___f_737_);
v___f_739_ = lean_alloc_closure((void*)(l_Lean_Meta_forEachExpr_x27___redArg___lam__2), 2, 1);
lean_closure_set(v___f_739_, 0, v_toPure_733_);
v___f_740_ = lean_alloc_closure((void*)(l_Lean_Meta_forEachExprNoPartialApps_x27___redArg___lam__1), 10, 9);
lean_closure_set(v___f_740_, 0, v_toPure_733_);
lean_closure_set(v___f_740_, 1, v_inst_726_);
lean_closure_set(v___f_740_, 2, v_toBind_732_);
lean_closure_set(v___f_740_, 3, v_inst_725_);
lean_closure_set(v___f_740_, 4, v_inst_727_);
lean_closure_set(v___f_740_, 5, v_fn_729_);
lean_closure_set(v___f_740_, 6, v_x_730_);
lean_closure_set(v___f_740_, 7, v___f_736_);
lean_closure_set(v___f_740_, 8, v_input_728_);
v___x_741_ = lean_apply_4(v_toBind_732_, lean_box(0), lean_box(0), v___x_738_, v___f_740_);
v___x_742_ = lean_apply_4(v_toBind_732_, lean_box(0), lean_box(0), v___x_741_, v___f_739_);
return v___x_742_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_forEachExprNoPartialApps_x27(lean_object* v_m_743_, lean_object* v_inst_744_, lean_object* v_inst_745_, lean_object* v_inst_746_, lean_object* v_input_747_, lean_object* v_fn_748_){
_start:
{
lean_object* v___x_749_; 
v___x_749_ = l_Lean_Meta_forEachExprNoPartialApps_x27___redArg(v_inst_744_, v_inst_745_, v_inst_746_, v_input_747_, v_fn_748_);
return v___x_749_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_forEachExprNoPartialApps___redArg(lean_object* v_inst_750_, lean_object* v_inst_751_, lean_object* v_inst_752_, lean_object* v_e_753_, lean_object* v_f_754_){
_start:
{
lean_object* v_toApplicative_755_; lean_object* v_toBind_756_; lean_object* v_toPure_757_; lean_object* v___f_758_; lean_object* v___f_759_; lean_object* v___x_760_; 
v_toApplicative_755_ = lean_ctor_get(v_inst_750_, 0);
v_toBind_756_ = lean_ctor_get(v_inst_750_, 1);
v_toPure_757_ = lean_ctor_get(v_toApplicative_755_, 1);
lean_inc(v_toPure_757_);
v___f_758_ = lean_alloc_closure((void*)(l_Lean_Meta_forEachExpr___redArg___lam__0), 2, 1);
lean_closure_set(v___f_758_, 0, v_toPure_757_);
lean_inc(v_toBind_756_);
v___f_759_ = lean_alloc_closure((void*)(l_Lean_Meta_forEachExpr___redArg___lam__1), 4, 3);
lean_closure_set(v___f_759_, 0, v_f_754_);
lean_closure_set(v___f_759_, 1, v_toBind_756_);
lean_closure_set(v___f_759_, 2, v___f_758_);
v___x_760_ = l_Lean_Meta_forEachExprNoPartialApps_x27___redArg(v_inst_750_, v_inst_751_, v_inst_752_, v_e_753_, v___f_759_);
return v___x_760_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_forEachExprNoPartialApps(lean_object* v_m_761_, lean_object* v_inst_762_, lean_object* v_inst_763_, lean_object* v_inst_764_, lean_object* v_e_765_, lean_object* v_f_766_){
_start:
{
lean_object* v___x_767_; 
v___x_767_ = l_Lean_Meta_forEachExprNoPartialApps___redArg(v_inst_762_, v_inst_763_, v_inst_764_, v_e_765_, v_f_766_);
return v___x_767_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_ForEachExpr_0__Lean_Meta_shouldInferBinderName___redArg___lam__0(lean_object* v_toPure_768_, lean_object* v_____do__lift_769_){
_start:
{
lean_object* v_userName_770_; uint8_t v___x_771_; lean_object* v___x_772_; lean_object* v___x_773_; 
v_userName_770_ = lean_ctor_get(v_____do__lift_769_, 0);
v___x_771_ = l_Lean_Name_isAnonymous(v_userName_770_);
v___x_772_ = lean_box(v___x_771_);
v___x_773_ = lean_apply_2(v_toPure_768_, lean_box(0), v___x_772_);
return v___x_773_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_ForEachExpr_0__Lean_Meta_shouldInferBinderName___redArg___lam__0___boxed(lean_object* v_toPure_774_, lean_object* v_____do__lift_775_){
_start:
{
lean_object* v_res_776_; 
v_res_776_ = l___private_Lean_Meta_ForEachExpr_0__Lean_Meta_shouldInferBinderName___redArg___lam__0(v_toPure_774_, v_____do__lift_775_);
lean_dec_ref(v_____do__lift_775_);
return v_res_776_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_ForEachExpr_0__Lean_Meta_shouldInferBinderName___redArg(lean_object* v_inst_777_, lean_object* v_inst_778_, lean_object* v_x_779_){
_start:
{
lean_object* v_toApplicative_780_; 
v_toApplicative_780_ = lean_ctor_get(v_inst_777_, 0);
lean_inc_ref(v_toApplicative_780_);
if (lean_ptr_tag(v_x_779_) == 2)
{
lean_object* v_toBind_781_; lean_object* v_toPure_782_; lean_object* v_mvarId_783_; lean_object* v___f_784_; lean_object* v___x_785_; lean_object* v___x_786_; lean_object* v___x_787_; 
v_toBind_781_ = lean_ctor_get(v_inst_777_, 1);
lean_inc(v_toBind_781_);
lean_dec_ref(v_inst_777_);
v_toPure_782_ = lean_ctor_get(v_toApplicative_780_, 1);
lean_inc(v_toPure_782_);
lean_dec_ref(v_toApplicative_780_);
v_mvarId_783_ = lean_ctor_get(v_x_779_, 0);
lean_inc(v_mvarId_783_);
lean_dec_ref_known(v_x_779_, 1);
v___f_784_ = lean_alloc_closure((void*)(l___private_Lean_Meta_ForEachExpr_0__Lean_Meta_shouldInferBinderName___redArg___lam__0___boxed), 2, 1);
lean_closure_set(v___f_784_, 0, v_toPure_782_);
v___x_785_ = lean_alloc_closure((void*)(l_Lean_MVarId_getDecl___boxed), 6, 1);
lean_closure_set(v___x_785_, 0, v_mvarId_783_);
v___x_786_ = lean_apply_2(v_inst_778_, lean_box(0), v___x_785_);
v___x_787_ = lean_apply_4(v_toBind_781_, lean_box(0), lean_box(0), v___x_786_, v___f_784_);
return v___x_787_;
}
else
{
lean_object* v_toPure_788_; uint8_t v___x_789_; lean_object* v___x_790_; lean_object* v___x_791_; 
lean_dec_ref(v_x_779_);
lean_dec(v_inst_778_);
lean_dec_ref(v_inst_777_);
v_toPure_788_ = lean_ctor_get(v_toApplicative_780_, 1);
lean_inc(v_toPure_788_);
lean_dec_ref(v_toApplicative_780_);
v___x_789_ = 0;
v___x_790_ = lean_box(v___x_789_);
v___x_791_ = lean_apply_2(v_toPure_788_, lean_box(0), v___x_790_);
return v___x_791_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_ForEachExpr_0__Lean_Meta_shouldInferBinderName(lean_object* v_m_792_, lean_object* v_inst_793_, lean_object* v_inst_794_, lean_object* v_x_795_){
_start:
{
lean_object* v___x_796_; 
v___x_796_ = l___private_Lean_Meta_ForEachExpr_0__Lean_Meta_shouldInferBinderName___redArg(v_inst_793_, v_inst_794_, v_x_795_);
return v___x_796_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_forallBoundedTelescope___at___00Lean_Meta_setMVarUserNamesAt_spec__1___redArg___lam__0(lean_object* v_k_797_, lean_object* v_b_798_, lean_object* v_c_799_, lean_object* v___y_800_, lean_object* v___y_801_, lean_object* v___y_802_, lean_object* v___y_803_){
_start:
{
lean_object* v___x_805_; 
lean_inc(v___y_803_);
lean_inc_ref(v___y_802_);
lean_inc(v___y_801_);
lean_inc_ref(v___y_800_);
v___x_805_ = lean_apply_7(v_k_797_, v_b_798_, v_c_799_, v___y_800_, v___y_801_, v___y_802_, v___y_803_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_805_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_805_);
lean_dec_ref(v___x_805_);
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_forallBoundedTelescope___at___00Lean_Meta_setMVarUserNamesAt_spec__1___redArg___lam__0___boxed(lean_object* v_k_806_, lean_object* v_b_807_, lean_object* v_c_808_, lean_object* v___y_809_, lean_object* v___y_810_, lean_object* v___y_811_, lean_object* v___y_812_, lean_object* v___y_813_){
_start:
{
lean_object* v_res_814_; 
{
struct lean_results_1 _res = l_Lean_Meta_forallBoundedTelescope___at___00Lean_Meta_setMVarUserNamesAt_spec__1___redArg___lam__0(v_k_806_, v_b_807_, v_c_808_, v___y_809_, v___y_810_, v___y_811_, v___y_812_);
v_res_814_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_814_, 0, _res.v0);
}
lean_dec(v___y_812_);
lean_dec_ref(v___y_811_);
lean_dec(v___y_810_);
lean_dec_ref(v___y_809_);
return v_res_814_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_forallBoundedTelescope___at___00Lean_Meta_setMVarUserNamesAt_spec__1___redArg(lean_object* v_type_815_, lean_object* v_maxFVars_x3f_816_, lean_object* v_k_817_, uint8_t v_cleanupAnnotations_818_, uint8_t v_whnfType_819_, lean_object* v___y_820_, lean_object* v___y_821_, lean_object* v___y_822_, lean_object* v___y_823_){
_start:
{
lean_object* v___f_825_; lean_object* v___y_826_; uint8_t v___y_827_; 
v___f_825_ = lean_alloc_closure((void*)(l_Lean_Meta_forallBoundedTelescope___at___00Lean_Meta_setMVarUserNamesAt_spec__1___redArg___lam__0___boxed), 8, 1);
lean_closure_set(v___f_825_, 0, v_k_817_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Basic_0__Lean_Meta_forallTelescopeReducingAux(lean_box(0), v_type_815_, v_maxFVars_x3f_816_, v___f_825_, v_cleanupAnnotations_818_, v_whnfType_819_, v___y_820_, v___y_821_, v___y_822_, v___y_823_);
v___y_826_ = _res.v0;
v___y_827_ = _res.v1;
}
if (v___y_827_ == 0)
{
uint8_t v_tag_828_; 
v_tag_828_ = 0;
struct lean_results_1 _res = {v___y_826_, v_tag_828_};
return _res;
}
else
{
uint8_t v_tag_829_; 
v_tag_829_ = 1;
struct lean_results_1 _res = {v___y_826_, v_tag_829_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_forallBoundedTelescope___at___00Lean_Meta_setMVarUserNamesAt_spec__1___redArg___boxed(lean_object* v_type_830_, lean_object* v_maxFVars_x3f_831_, lean_object* v_k_832_, lean_object* v_cleanupAnnotations_833_, lean_object* v_whnfType_834_, lean_object* v___y_835_, lean_object* v___y_836_, lean_object* v___y_837_, lean_object* v___y_838_, lean_object* v___y_839_){
_start:
{
uint8_t v_cleanupAnnotations_boxed_840_; uint8_t v_whnfType_boxed_841_; lean_object* v_res_842_; 
v_cleanupAnnotations_boxed_840_ = lean_unbox(v_cleanupAnnotations_833_);
v_whnfType_boxed_841_ = lean_unbox(v_whnfType_834_);
{
struct lean_results_1 _res = l_Lean_Meta_forallBoundedTelescope___at___00Lean_Meta_setMVarUserNamesAt_spec__1___redArg(v_type_830_, v_maxFVars_x3f_831_, v_k_832_, v_cleanupAnnotations_boxed_840_, v_whnfType_boxed_841_, v___y_835_, v___y_836_, v___y_837_, v___y_838_);
v_res_842_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_842_, 0, _res.v0);
}
lean_dec(v___y_838_);
lean_dec_ref(v___y_837_);
lean_dec(v___y_836_);
lean_dec_ref(v___y_835_);
return v_res_842_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_forallBoundedTelescope___at___00Lean_Meta_setMVarUserNamesAt_spec__1(lean_object* v_00_u03b1_843_, lean_object* v_type_844_, lean_object* v_maxFVars_x3f_845_, lean_object* v_k_846_, uint8_t v_cleanupAnnotations_847_, uint8_t v_whnfType_848_, lean_object* v___y_849_, lean_object* v___y_850_, lean_object* v___y_851_, lean_object* v___y_852_){
_start:
{
return l_Lean_Meta_forallBoundedTelescope___at___00Lean_Meta_setMVarUserNamesAt_spec__1___redArg(v_type_844_, v_maxFVars_x3f_845_, v_k_846_, v_cleanupAnnotations_847_, v_whnfType_848_, v___y_849_, v___y_850_, v___y_851_, v___y_852_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_forallBoundedTelescope___at___00Lean_Meta_setMVarUserNamesAt_spec__1___boxed(lean_object* v_00_u03b1_856_, lean_object* v_type_857_, lean_object* v_maxFVars_x3f_858_, lean_object* v_k_859_, lean_object* v_cleanupAnnotations_860_, lean_object* v_whnfType_861_, lean_object* v___y_862_, lean_object* v___y_863_, lean_object* v___y_864_, lean_object* v___y_865_, lean_object* v___y_866_){
_start:
{
uint8_t v_cleanupAnnotations_boxed_867_; uint8_t v_whnfType_boxed_868_; lean_object* v_res_869_; 
v_cleanupAnnotations_boxed_867_ = lean_unbox(v_cleanupAnnotations_860_);
v_whnfType_boxed_868_ = lean_unbox(v_whnfType_861_);
{
struct lean_results_1 _res = l_Lean_Meta_forallBoundedTelescope___at___00Lean_Meta_setMVarUserNamesAt_spec__1(v_00_u03b1_856_, v_type_857_, v_maxFVars_x3f_858_, v_k_859_, v_cleanupAnnotations_boxed_867_, v_whnfType_boxed_868_, v___y_862_, v___y_863_, v___y_864_, v___y_865_);
v_res_869_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_869_, 0, _res.v0);
}
lean_dec(v___y_865_);
lean_dec_ref(v___y_864_);
lean_dec(v___y_863_);
lean_dec_ref(v___y_862_);
return v_res_869_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_instantiateMVars___at___00Lean_Meta_setMVarUserNamesAt_spec__3___redArg(lean_object* v_e_870_, lean_object* v___y_871_){
_start:
{
uint8_t v___x_873_; 
v___x_873_ = l_Lean_Expr_hasMVar(v_e_870_);
if (v___x_873_ == 0)
{
uint8_t v_tag_874_; 
v_tag_874_ = 0;
struct lean_results_1 _res = {v_e_870_, v_tag_874_};
return _res;
}
else
{
lean_object* v___x_875_; lean_object* v_mctx_876_; lean_object* v___x_877_; lean_object* v_fst_878_; lean_object* v_snd_879_; lean_object* v___x_880_; lean_object* v_cache_881_; lean_object* v_zetaDeltaFVarIds_882_; lean_object* v_postponed_883_; lean_object* v_diag_884_; lean_object* v___x_886_; uint8_t v_isShared_887_; uint8_t v_isSharedCheck_893_; 
v___x_875_ = lean_st_ref_get(v___y_871_);
v_mctx_876_ = lean_ctor_get(v___x_875_, 0);
lean_inc_ref(v_mctx_876_);
lean_dec(v___x_875_);
v___x_877_ = l_Lean_instantiateExprMVars___at___00Lean_instantiateMVarsCore_spec__0(v_e_870_, v_mctx_876_);
v_fst_878_ = lean_ctor_get(v___x_877_, 0);
lean_inc(v_fst_878_);
v_snd_879_ = lean_ctor_get(v___x_877_, 1);
lean_inc(v_snd_879_);
lean_dec_ref(v___x_877_);
v___x_880_ = lean_st_ref_take(v___y_871_);
v_cache_881_ = lean_ctor_get(v___x_880_, 1);
v_zetaDeltaFVarIds_882_ = lean_ctor_get(v___x_880_, 2);
v_postponed_883_ = lean_ctor_get(v___x_880_, 3);
v_diag_884_ = lean_ctor_get(v___x_880_, 4);
v_isSharedCheck_893_ = !lean_is_exclusive(v___x_880_);
if (v_isSharedCheck_893_ == 0)
{
lean_object* v_unused_894_; 
v_unused_894_ = lean_ctor_get(v___x_880_, 0);
lean_dec(v_unused_894_);
v___x_886_ = v___x_880_;
v_isShared_887_ = v_isSharedCheck_893_;
goto v_resetjp_885_;
}
else
{
lean_inc(v_diag_884_);
lean_inc(v_postponed_883_);
lean_inc(v_zetaDeltaFVarIds_882_);
lean_inc(v_cache_881_);
lean_dec(v___x_880_);
v___x_886_ = lean_box(0);
v_isShared_887_ = v_isSharedCheck_893_;
goto v_resetjp_885_;
}
v_resetjp_885_:
{
lean_object* v___x_889_; 
if (v_isShared_887_ == 0)
{
lean_ctor_set(v___x_886_, 0, v_snd_879_);
v___x_889_ = v___x_886_;
goto v_reusejp_888_;
}
else
{
lean_object* v_reuseFailAlloc_892_; 
v_reuseFailAlloc_892_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_892_, 0, v_snd_879_);
lean_ctor_set(v_reuseFailAlloc_892_, 1, v_cache_881_);
lean_ctor_set(v_reuseFailAlloc_892_, 2, v_zetaDeltaFVarIds_882_);
lean_ctor_set(v_reuseFailAlloc_892_, 3, v_postponed_883_);
lean_ctor_set(v_reuseFailAlloc_892_, 4, v_diag_884_);
v___x_889_ = v_reuseFailAlloc_892_;
goto v_reusejp_888_;
}
v_reusejp_888_:
{
lean_object* v___x_890_; uint8_t v_tag_891_; 
v___x_890_ = lean_st_ref_put(v___y_871_, v___x_889_);
v_tag_891_ = 0;
struct lean_results_1 _res = {v_fst_878_, v_tag_891_};
return _res;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00Lean_Meta_setMVarUserNamesAt_spec__3___redArg___boxed(lean_object* v_e_895_, lean_object* v___y_896_, lean_object* v___y_897_){
_start:
{
lean_object* v_res_898_; 
{
struct lean_results_1 _res = l_Lean_instantiateMVars___at___00Lean_Meta_setMVarUserNamesAt_spec__3___redArg(v_e_895_, v___y_896_);
v_res_898_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_898_, 0, _res.v0);
}
lean_dec(v___y_896_);
return v_res_898_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_instantiateMVars___at___00Lean_Meta_setMVarUserNamesAt_spec__3(lean_object* v_e_899_, lean_object* v___y_900_, lean_object* v___y_901_, lean_object* v___y_902_, lean_object* v___y_903_){
_start:
{
return l_Lean_instantiateMVars___at___00Lean_Meta_setMVarUserNamesAt_spec__3___redArg(v_e_899_, v___y_901_);
}
}
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00Lean_Meta_setMVarUserNamesAt_spec__3___boxed(lean_object* v_e_907_, lean_object* v___y_908_, lean_object* v___y_909_, lean_object* v___y_910_, lean_object* v___y_911_, lean_object* v___y_912_){
_start:
{
lean_object* v_res_913_; 
{
struct lean_results_1 _res = l_Lean_instantiateMVars___at___00Lean_Meta_setMVarUserNamesAt_spec__3(v_e_907_, v___y_908_, v___y_909_, v___y_910_, v___y_911_);
v_res_913_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_913_, 0, _res.v0);
}
lean_dec(v___y_911_);
lean_dec_ref(v___y_910_);
lean_dec(v___y_909_);
lean_dec_ref(v___y_908_);
return v_res_913_;
}
}
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_setMVarUserNamesAt_spec__2___redArg___lam__0(lean_object* v_a_914_, lean_object* v___x_915_, lean_object* v___x_916_, lean_object* v_val_917_, lean_object* v___x_918_, lean_object* v_xs_919_, lean_object* v_x_920_, lean_object* v___y_921_, lean_object* v___y_922_, lean_object* v___y_923_, lean_object* v___y_924_){
_start:
{
lean_object* v___x_926_; uint8_t v___x_927_; 
v___x_926_ = lean_array_get_size(v_xs_919_);
v___x_927_ = lean_nat_dec_lt(v_a_914_, v___x_926_);
if (v___x_927_ == 0)
{
uint8_t v_tag_928_; 
lean_dec(v___x_918_);
v_tag_928_ = 0;
struct lean_results_1 _res = {v___x_915_, v_tag_928_};
return _res;
}
else
{
lean_object* v___x_929_; lean_object* v___y_930_; uint8_t v___y_931_; 
v___x_929_ = lean_array_get_borrowed(v___x_916_, v_xs_919_, v_a_914_);
{
struct lean_results_1 _res = l_Lean_Meta_getFVarLocalDecl___redArg(v___x_929_, v___y_921_, v___y_923_, v___y_924_);
v___y_930_ = _res.v0;
v___y_931_ = _res.v1;
}
if (v___y_931_ == 0)
{
lean_object* v___x_932_; lean_object* v___y_933_; uint8_t v___y_934_; 
v___x_932_ = l_Lean_LocalDecl_userName(v___y_930_);
lean_dec(v___y_930_);
{
struct lean_results_1 _res = l_Lean_Core_mkFreshUserName(v___x_932_, v___y_923_, v___y_924_);
v___y_933_ = _res.v0;
v___y_934_ = _res.v1;
}
if (v___y_934_ == 0)
{
lean_object* v___x_935_; lean_object* v___x_936_; lean_object* v___x_937_; lean_object* v___x_938_; lean_object* v_mctx_939_; lean_object* v_cache_940_; lean_object* v_zetaDeltaFVarIds_941_; lean_object* v_postponed_942_; lean_object* v_diag_943_; lean_object* v___x_945_; uint8_t v_isShared_946_; uint8_t v_isSharedCheck_953_; 
v___x_935_ = lean_st_ref_take(v_val_917_);
lean_inc(v___x_918_);
v___x_936_ = lean_array_push(v___x_935_, v___x_918_);
v___x_937_ = lean_st_ref_put(v_val_917_, v___x_936_);
v___x_938_ = lean_st_ref_take(v___y_922_);
v_mctx_939_ = lean_ctor_get(v___x_938_, 0);
v_cache_940_ = lean_ctor_get(v___x_938_, 1);
v_zetaDeltaFVarIds_941_ = lean_ctor_get(v___x_938_, 2);
v_postponed_942_ = lean_ctor_get(v___x_938_, 3);
v_diag_943_ = lean_ctor_get(v___x_938_, 4);
v_isSharedCheck_953_ = !lean_is_exclusive(v___x_938_);
if (v_isSharedCheck_953_ == 0)
{
v___x_945_ = v___x_938_;
v_isShared_946_ = v_isSharedCheck_953_;
goto v_resetjp_944_;
}
else
{
lean_inc(v_diag_943_);
lean_inc(v_postponed_942_);
lean_inc(v_zetaDeltaFVarIds_941_);
lean_inc(v_cache_940_);
lean_inc(v_mctx_939_);
lean_dec(v___x_938_);
v___x_945_ = lean_box(0);
v_isShared_946_ = v_isSharedCheck_953_;
goto v_resetjp_944_;
}
v_resetjp_944_:
{
lean_object* v___x_947_; lean_object* v___x_949_; 
v___x_947_ = l_Lean_MetavarContext_setMVarUserNameTemporarily(v_mctx_939_, v___x_918_, v___y_933_);
if (v_isShared_946_ == 0)
{
lean_ctor_set(v___x_945_, 0, v___x_947_);
v___x_949_ = v___x_945_;
goto v_reusejp_948_;
}
else
{
lean_object* v_reuseFailAlloc_952_; 
v_reuseFailAlloc_952_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_952_, 0, v___x_947_);
lean_ctor_set(v_reuseFailAlloc_952_, 1, v_cache_940_);
lean_ctor_set(v_reuseFailAlloc_952_, 2, v_zetaDeltaFVarIds_941_);
lean_ctor_set(v_reuseFailAlloc_952_, 3, v_postponed_942_);
lean_ctor_set(v_reuseFailAlloc_952_, 4, v_diag_943_);
v___x_949_ = v_reuseFailAlloc_952_;
goto v_reusejp_948_;
}
v_reusejp_948_:
{
lean_object* v___x_950_; uint8_t v_tag_951_; 
v___x_950_ = lean_st_ref_put(v___y_922_, v___x_949_);
v_tag_951_ = 0;
struct lean_results_1 _res = {v___x_915_, v_tag_951_};
return _res;
}
}
}
else
{
uint8_t v_tag_954_; 
lean_dec(v___x_918_);
v_tag_954_ = 1;
struct lean_results_1 _res = {v___y_933_, v_tag_954_};
return _res;
}
}
else
{
uint8_t v_tag_955_; 
lean_dec(v___x_918_);
v_tag_955_ = 1;
struct lean_results_1 _res = {v___y_930_, v_tag_955_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_setMVarUserNamesAt_spec__2___redArg___lam__0___boxed(lean_object* v_a_956_, lean_object* v___x_957_, lean_object* v___x_958_, lean_object* v_val_959_, lean_object* v___x_960_, lean_object* v_xs_961_, lean_object* v_x_962_, lean_object* v___y_963_, lean_object* v___y_964_, lean_object* v___y_965_, lean_object* v___y_966_, lean_object* v___y_967_){
_start:
{
lean_object* v_res_968_; 
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_setMVarUserNamesAt_spec__2___redArg___lam__0(v_a_956_, v___x_957_, v___x_958_, v_val_959_, v___x_960_, v_xs_961_, v_x_962_, v___y_963_, v___y_964_, v___y_965_, v___y_966_);
v_res_968_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_968_, 0, _res.v0);
}
lean_dec(v___y_966_);
lean_dec_ref(v___y_965_);
lean_dec(v___y_964_);
lean_dec_ref(v___y_963_);
lean_dec_ref(v_x_962_);
lean_dec_ref(v_xs_961_);
lean_dec(v_val_959_);
lean_dec_ref(v___x_958_);
lean_dec(v_a_956_);
return v_res_968_;
}
}
LEAN_EXPORT uint8_t l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Array_contains___at___00Lean_Meta_setMVarUserNamesAt_spec__0_spec__0(lean_object* v_a_969_, lean_object* v_as_970_, size_t v_i_971_, size_t v_stop_972_){
_start:
{
uint8_t v___x_973_; 
v___x_973_ = lean_usize_dec_eq(v_i_971_, v_stop_972_);
if (v___x_973_ == 0)
{
lean_object* v___x_974_; uint8_t v___x_975_; 
v___x_974_ = lean_array_uget_borrowed(v_as_970_, v_i_971_);
v___x_975_ = lean_expr_eqv(v_a_969_, v___x_974_);
if (v___x_975_ == 0)
{
size_t v___x_976_; size_t v___x_977_; 
v___x_976_ = ((size_t)1ULL);
v___x_977_ = lean_usize_add(v_i_971_, v___x_976_);
v_i_971_ = v___x_977_;
goto _start;
}
else
{
return v___x_975_;
}
}
else
{
uint8_t v___x_979_; 
v___x_979_ = 0;
return v___x_979_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Array_contains___at___00Lean_Meta_setMVarUserNamesAt_spec__0_spec__0___boxed(lean_object* v_a_980_, lean_object* v_as_981_, lean_object* v_i_982_, lean_object* v_stop_983_){
_start:
{
size_t v_i_boxed_984_; size_t v_stop_boxed_985_; uint8_t v_res_986_; lean_object* v_r_987_; 
v_i_boxed_984_ = lean_unbox_usize(v_i_982_);
lean_dec(v_i_982_);
v_stop_boxed_985_ = lean_unbox_usize(v_stop_983_);
lean_dec(v_stop_983_);
v_res_986_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Array_contains___at___00Lean_Meta_setMVarUserNamesAt_spec__0_spec__0(v_a_980_, v_as_981_, v_i_boxed_984_, v_stop_boxed_985_);
lean_dec_ref(v_as_981_);
lean_dec_ref(v_a_980_);
v_r_987_ = lean_box(v_res_986_);
return v_r_987_;
}
}
LEAN_EXPORT uint8_t l_Array_contains___at___00Lean_Meta_setMVarUserNamesAt_spec__0(lean_object* v_as_988_, lean_object* v_a_989_){
_start:
{
lean_object* v___x_990_; lean_object* v___x_991_; uint8_t v___x_992_; 
v___x_990_ = lean_unsigned_to_nat(0u);
v___x_991_ = lean_array_get_size(v_as_988_);
v___x_992_ = lean_nat_dec_lt(v___x_990_, v___x_991_);
if (v___x_992_ == 0)
{
return v___x_992_;
}
else
{
size_t v___x_993_; size_t v___x_994_; uint8_t v___x_995_; 
v___x_993_ = ((size_t)0ULL);
v___x_994_ = lean_usize_of_nat(v___x_991_);
v___x_995_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Array_contains___at___00Lean_Meta_setMVarUserNamesAt_spec__0_spec__0(v_a_989_, v_as_988_, v___x_993_, v___x_994_);
return v___x_995_;
}
}
}
LEAN_EXPORT lean_object* l_Array_contains___at___00Lean_Meta_setMVarUserNamesAt_spec__0___boxed(lean_object* v_as_996_, lean_object* v_a_997_){
_start:
{
uint8_t v_res_998_; lean_object* v_r_999_; 
v_res_998_ = l_Array_contains___at___00Lean_Meta_setMVarUserNamesAt_spec__0(v_as_996_, v_a_997_);
lean_dec_ref(v_a_997_);
lean_dec_ref(v_as_996_);
v_r_999_ = lean_box(v_res_998_);
return v_r_999_;
}
}
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_setMVarUserNamesAt_spec__2___redArg(lean_object* v_upperBound_1000_, lean_object* v___y_1001_, lean_object* v_isTarget_1002_, lean_object* v_val_1003_, lean_object* v_e_1004_, lean_object* v_a_1005_, lean_object* v_b_1006_, lean_object* v___y_1007_, lean_object* v___y_1008_, lean_object* v___y_1009_, lean_object* v___y_1010_){
_start:
{
lean_object* v_a_1013_; uint8_t v___x_1018_; 
v___x_1018_ = lean_nat_dec_lt(v_a_1005_, v_upperBound_1000_);
if (v___x_1018_ == 0)
{
uint8_t v_tag_1019_; 
lean_dec(v_a_1005_);
lean_dec(v_val_1003_);
v_tag_1019_ = 0;
struct lean_results_1 _res = {v_b_1006_, v_tag_1019_};
return _res;
}
else
{
lean_object* v___x_1020_; lean_object* v___x_1021_; uint8_t v___x_1022_; 
v___x_1020_ = lean_box(0);
v___x_1021_ = lean_array_fget_borrowed(v___y_1001_, v_a_1005_);
v___x_1022_ = l_Lean_Expr_isMVar(v___x_1021_);
if (v___x_1022_ == 0)
{
v_a_1013_ = v___x_1020_;
goto v___jp_1012_;
}
else
{
uint8_t v___x_1023_; 
v___x_1023_ = l_Array_contains___at___00Lean_Meta_setMVarUserNamesAt_spec__0(v_isTarget_1002_, v___x_1021_);
if (v___x_1023_ == 0)
{
v_a_1013_ = v___x_1020_;
goto v___jp_1012_;
}
else
{
lean_object* v___x_1024_; lean_object* v___x_1025_; lean_object* v___f_1026_; lean_object* v___y_1027_; uint8_t v___y_1028_; 
v___x_1024_ = l_Lean_instInhabitedExpr;
v___x_1025_ = l_Lean_Expr_mvarId_x21(v___x_1021_);
lean_inc(v___x_1025_);
lean_inc(v_val_1003_);
lean_inc(v_a_1005_);
v___f_1026_ = lean_alloc_closure((void*)(l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_setMVarUserNamesAt_spec__2___redArg___lam__0___boxed), 12, 5);
lean_closure_set(v___f_1026_, 0, v_a_1005_);
lean_closure_set(v___f_1026_, 1, v___x_1020_);
lean_closure_set(v___f_1026_, 2, v___x_1024_);
lean_closure_set(v___f_1026_, 3, v_val_1003_);
lean_closure_set(v___f_1026_, 4, v___x_1025_);
{
struct lean_results_1 _res = l_Lean_MVarId_getDecl(v___x_1025_, v___y_1007_, v___y_1008_, v___y_1009_, v___y_1010_);
v___y_1027_ = _res.v0;
v___y_1028_ = _res.v1;
}
if (v___y_1028_ == 0)
{
lean_object* v_userName_1029_; uint8_t v___x_1030_; 
v_userName_1029_ = lean_ctor_get(v___y_1027_, 0);
lean_inc(v_userName_1029_);
lean_dec(v___y_1027_);
v___x_1030_ = l_Lean_Name_isAnonymous(v_userName_1029_);
lean_dec(v_userName_1029_);
if (v___x_1030_ == 0)
{
lean_dec_ref(v___f_1026_);
v_a_1013_ = v___x_1020_;
goto v___jp_1012_;
}
else
{
lean_object* v___x_1031_; lean_object* v___x_1032_; 
v___x_1031_ = l_Lean_Expr_getAppFn(v_e_1004_);
v___x_1032_ = lean_infer_type(v___x_1031_, v___y_1007_, v___y_1008_, v___y_1009_, v___y_1010_);
if (lean_ptr_tag(v___x_1032_) == 0)
{
lean_object* v_a_1033_; lean_object* v___x_1035_; uint8_t v_isShared_1036_; uint8_t v_isSharedCheck_1045_; 
v_a_1033_ = lean_ctor_get(v___x_1032_, 0);
v_isSharedCheck_1045_ = !lean_is_exclusive(v___x_1032_);
if (v_isSharedCheck_1045_ == 0)
{
v___x_1035_ = v___x_1032_;
v_isShared_1036_ = v_isSharedCheck_1045_;
goto v_resetjp_1034_;
}
else
{
lean_inc(v_a_1033_);
lean_dec(v___x_1032_);
v___x_1035_ = lean_box(0);
v_isShared_1036_ = v_isSharedCheck_1045_;
goto v_resetjp_1034_;
}
v_resetjp_1034_:
{
lean_object* v___x_1037_; lean_object* v___x_1038_; lean_object* v___x_1040_; 
v___x_1037_ = lean_unsigned_to_nat(1u);
v___x_1038_ = lean_nat_add(v_a_1005_, v___x_1037_);
if (v_isShared_1036_ == 0)
{
lean_ctor_set_tag(v___x_1035_, 1);
lean_ctor_set(v___x_1035_, 0, v___x_1038_);
v___x_1040_ = v___x_1035_;
goto v_reusejp_1039_;
}
else
{
lean_object* v_reuseFailAlloc_1044_; 
v_reuseFailAlloc_1044_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1044_, 0, v___x_1038_);
v___x_1040_ = v_reuseFailAlloc_1044_;
goto v_reusejp_1039_;
}
v_reusejp_1039_:
{
uint8_t v___x_1041_; lean_object* v___y_1042_; uint8_t v___y_1043_; 
v___x_1041_ = 0;
{
struct lean_results_1 _res = l_Lean_Meta_forallBoundedTelescope___at___00Lean_Meta_setMVarUserNamesAt_spec__1___redArg(v_a_1033_, v___x_1040_, v___f_1026_, v___x_1041_, v___x_1041_, v___y_1007_, v___y_1008_, v___y_1009_, v___y_1010_);
v___y_1042_ = _res.v0;
v___y_1043_ = _res.v1;
}
if (v___y_1043_ == 0)
{
lean_dec(v___y_1042_);
v_a_1013_ = v___x_1020_;
goto v___jp_1012_;
}
else
{
lean_dec(v_a_1005_);
lean_dec(v_val_1003_);
struct lean_results_1 _res = {v___y_1042_, v___y_1043_};
return _res;
}
}
}
}
else
{
lean_object* v_a_1046_; uint8_t v_tag_1047_; 
lean_dec_ref(v___f_1026_);
lean_dec(v_a_1005_);
lean_dec(v_val_1003_);
v_a_1046_ = lean_ctor_get(v___x_1032_, 0);
lean_inc(v_a_1046_);
lean_dec_ref_known(v___x_1032_, 1);
v_tag_1047_ = 1;
struct lean_results_1 _res = {v_a_1046_, v_tag_1047_};
return _res;
}
}
}
else
{
uint8_t v_tag_1048_; 
lean_dec_ref(v___f_1026_);
lean_dec(v_a_1005_);
lean_dec(v_val_1003_);
v_tag_1048_ = 1;
struct lean_results_1 _res = {v___y_1027_, v_tag_1048_};
return _res;
}
}
}
}
v___jp_1012_:
{
lean_object* v___x_1014_; lean_object* v___x_1015_; 
v___x_1014_ = lean_unsigned_to_nat(1u);
v___x_1015_ = lean_nat_add(v_a_1005_, v___x_1014_);
lean_dec(v_a_1005_);
v_a_1005_ = v___x_1015_;
v_b_1006_ = v_a_1013_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_setMVarUserNamesAt_spec__2___redArg___boxed(lean_object* v_upperBound_1049_, lean_object* v___y_1050_, lean_object* v_isTarget_1051_, lean_object* v_val_1052_, lean_object* v_e_1053_, lean_object* v_a_1054_, lean_object* v_b_1055_, lean_object* v___y_1056_, lean_object* v___y_1057_, lean_object* v___y_1058_, lean_object* v___y_1059_, lean_object* v___y_1060_){
_start:
{
lean_object* v_res_1061_; 
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_setMVarUserNamesAt_spec__2___redArg(v_upperBound_1049_, v___y_1050_, v_isTarget_1051_, v_val_1052_, v_e_1053_, v_a_1054_, v_b_1055_, v___y_1056_, v___y_1057_, v___y_1058_, v___y_1059_);
v_res_1061_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1061_, 0, _res.v0);
}
lean_dec(v___y_1059_);
lean_dec_ref(v___y_1058_);
lean_dec(v___y_1057_);
lean_dec_ref(v___y_1056_);
lean_dec_ref(v_e_1053_);
lean_dec_ref(v_isTarget_1051_);
lean_dec_ref(v___y_1050_);
lean_dec(v_upperBound_1049_);
return v_res_1061_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_setMVarUserNamesAt___lam__0(lean_object* v_isTarget_1062_, lean_object* v_val_1063_, lean_object* v___x_1064_, lean_object* v_e_1065_, lean_object* v___y_1066_, lean_object* v___y_1067_, lean_object* v___y_1068_, lean_object* v___y_1069_){
_start:
{
uint8_t v___x_1071_; 
v___x_1071_ = l_Lean_Expr_isApp(v_e_1065_);
if (v___x_1071_ == 0)
{
lean_object* v___x_1072_; uint8_t v_tag_1073_; 
lean_dec(v___x_1064_);
lean_dec(v_val_1063_);
v___x_1072_ = lean_box(0);
v_tag_1073_ = 0;
struct lean_results_1 _res = {v___x_1072_, v_tag_1073_};
return _res;
}
else
{
lean_object* v___x_1074_; lean_object* v___x_1075_; lean_object* v___x_1076_; lean_object* v___x_1077_; lean_object* v___y_1078_; uint8_t v___y_1079_; 
v___x_1074_ = l_Lean_Expr_getAppNumArgs(v_e_1065_);
v___x_1075_ = l___private_Lean_Expr_0__Lean_Expr_getAppArgsAux(v___x_1074_, v_e_1065_);
lean_dec(v___x_1074_);
v___x_1076_ = lean_array_get_size(v___x_1075_);
v___x_1077_ = lean_box(0);
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_setMVarUserNamesAt_spec__2___redArg(v___x_1076_, v___x_1075_, v_isTarget_1062_, v_val_1063_, v_e_1065_, v___x_1064_, v___x_1077_, v___y_1066_, v___y_1067_, v___y_1068_, v___y_1069_);
v___y_1078_ = _res.v0;
v___y_1079_ = _res.v1;
}
lean_dec_ref(v___x_1075_);
if (v___y_1079_ == 0)
{
uint8_t v_tag_1080_; 
lean_dec(v___y_1078_);
v_tag_1080_ = 0;
struct lean_results_1 _res = {v___x_1077_, v_tag_1080_};
return _res;
}
else
{
struct lean_results_1 _res = {v___y_1078_, v___y_1079_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_setMVarUserNamesAt___lam__0___boxed(lean_object* v_isTarget_1081_, lean_object* v_val_1082_, lean_object* v___x_1083_, lean_object* v_e_1084_, lean_object* v___y_1085_, lean_object* v___y_1086_, lean_object* v___y_1087_, lean_object* v___y_1088_, lean_object* v___y_1089_){
_start:
{
lean_object* v_res_1090_; 
{
struct lean_results_1 _res = l_Lean_Meta_setMVarUserNamesAt___lam__0(v_isTarget_1081_, v_val_1082_, v___x_1083_, v_e_1084_, v___y_1085_, v___y_1086_, v___y_1087_, v___y_1088_);
v_res_1090_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1090_, 0, _res.v0);
}
lean_dec(v___y_1088_);
lean_dec_ref(v___y_1087_);
lean_dec(v___y_1086_);
lean_dec_ref(v___y_1085_);
lean_dec_ref(v_e_1084_);
lean_dec_ref(v_isTarget_1081_);
return v_res_1090_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_visitForall_visit___at___00Lean_Meta_visitForall___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachExpr___at___00Lean_Meta_setMVarUserNamesAt_spec__4_spec__5_spec__6_spec__9_spec__14_spec__16___redArg___lam__0(lean_object* v_k_1091_, lean_object* v___y_1092_, lean_object* v_b_1093_, lean_object* v___y_1094_, lean_object* v___y_1095_, lean_object* v___y_1096_, lean_object* v___y_1097_){
_start:
{
lean_object* v___x_1099_; 
lean_inc(v___y_1097_);
lean_inc_ref(v___y_1096_);
lean_inc(v___y_1095_);
lean_inc_ref(v___y_1094_);
lean_inc(v___y_1092_);
v___x_1099_ = lean_apply_7(v_k_1091_, v_b_1093_, v___y_1092_, v___y_1094_, v___y_1095_, v___y_1096_, v___y_1097_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_1099_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_1099_);
lean_dec_ref(v___x_1099_);
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_visitForall_visit___at___00Lean_Meta_visitForall___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachExpr___at___00Lean_Meta_setMVarUserNamesAt_spec__4_spec__5_spec__6_spec__9_spec__14_spec__16___redArg___lam__0___boxed(lean_object* v_k_1100_, lean_object* v___y_1101_, lean_object* v_b_1102_, lean_object* v___y_1103_, lean_object* v___y_1104_, lean_object* v___y_1105_, lean_object* v___y_1106_, lean_object* v___y_1107_){
_start:
{
lean_object* v_res_1108_; 
{
struct lean_results_1 _res = l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_visitForall_visit___at___00Lean_Meta_visitForall___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachExpr___at___00Lean_Meta_setMVarUserNamesAt_spec__4_spec__5_spec__6_spec__9_spec__14_spec__16___redArg___lam__0(v_k_1100_, v___y_1101_, v_b_1102_, v___y_1103_, v___y_1104_, v___y_1105_, v___y_1106_);
v_res_1108_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1108_, 0, _res.v0);
}
lean_dec(v___y_1106_);
lean_dec_ref(v___y_1105_);
lean_dec(v___y_1104_);
lean_dec_ref(v___y_1103_);
lean_dec(v___y_1101_);
return v_res_1108_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_visitForall_visit___at___00Lean_Meta_visitForall___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachExpr___at___00Lean_Meta_setMVarUserNamesAt_spec__4_spec__5_spec__6_spec__9_spec__14_spec__16___redArg(lean_object* v_name_1109_, uint8_t v_bi_1110_, lean_object* v_type_1111_, lean_object* v_k_1112_, uint8_t v_kind_1113_, lean_object* v___y_1114_, lean_object* v___y_1115_, lean_object* v___y_1116_, lean_object* v___y_1117_, lean_object* v___y_1118_){
_start:
{
lean_object* v___f_1120_; lean_object* v___y_1121_; uint8_t v___y_1122_; 
lean_inc(v___y_1114_);
v___f_1120_ = lean_alloc_closure((void*)(l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_visitForall_visit___at___00Lean_Meta_visitForall___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachExpr___at___00Lean_Meta_setMVarUserNamesAt_spec__4_spec__5_spec__6_spec__9_spec__14_spec__16___redArg___lam__0___boxed), 8, 2);
lean_closure_set(v___f_1120_, 0, v_k_1112_);
lean_closure_set(v___f_1120_, 1, v___y_1114_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalDeclImp(lean_box(0), v_name_1109_, v_bi_1110_, v_type_1111_, v___f_1120_, v_kind_1113_, v___y_1115_, v___y_1116_, v___y_1117_, v___y_1118_);
v___y_1121_ = _res.v0;
v___y_1122_ = _res.v1;
}
if (v___y_1122_ == 0)
{
struct lean_results_1 _res = {v___y_1121_, v___y_1122_};
return _res;
}
else
{
uint8_t v_tag_1123_; 
v_tag_1123_ = 1;
struct lean_results_1 _res = {v___y_1121_, v_tag_1123_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_visitForall_visit___at___00Lean_Meta_visitForall___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachExpr___at___00Lean_Meta_setMVarUserNamesAt_spec__4_spec__5_spec__6_spec__9_spec__14_spec__16___redArg___boxed(lean_object* v_name_1124_, lean_object* v_bi_1125_, lean_object* v_type_1126_, lean_object* v_k_1127_, lean_object* v_kind_1128_, lean_object* v___y_1129_, lean_object* v___y_1130_, lean_object* v___y_1131_, lean_object* v___y_1132_, lean_object* v___y_1133_, lean_object* v___y_1134_){
_start:
{
uint8_t v_bi_boxed_1135_; uint8_t v_kind_boxed_1136_; lean_object* v_res_1137_; 
v_bi_boxed_1135_ = lean_unbox(v_bi_1125_);
v_kind_boxed_1136_ = lean_unbox(v_kind_1128_);
{
struct lean_results_1 _res = l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_visitForall_visit___at___00Lean_Meta_visitForall___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachExpr___at___00Lean_Meta_setMVarUserNamesAt_spec__4_spec__5_spec__6_spec__9_spec__14_spec__16___redArg(v_name_1124_, v_bi_boxed_1135_, v_type_1126_, v_k_1127_, v_kind_boxed_1136_, v___y_1129_, v___y_1130_, v___y_1131_, v___y_1132_, v___y_1133_);
v_res_1137_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1137_, 0, _res.v0);
}
lean_dec(v___y_1133_);
lean_dec_ref(v___y_1132_);
lean_dec(v___y_1131_);
lean_dec_ref(v___y_1130_);
lean_dec(v___y_1129_);
return v_res_1137_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachExpr___at___00Lean_Meta_setMVarUserNamesAt_spec__4_spec__5_spec__6___lam__0(lean_object* v_00_u03b1_1138_, lean_object* v_x_1139_, lean_object* v___y_1140_, lean_object* v___y_1141_, lean_object* v___y_1142_, lean_object* v___y_1143_){
_start:
{
lean_object* v___x_1145_; uint8_t v_tag_1146_; 
v___x_1145_ = lean_apply_1(v_x_1139_, lean_box(0));
v_tag_1146_ = 0;
struct lean_results_1 _res = {v___x_1145_, v_tag_1146_};
return _res;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachExpr___at___00Lean_Meta_setMVarUserNamesAt_spec__4_spec__5_spec__6___lam__0___boxed(lean_object* v_00_u03b1_1147_, lean_object* v_x_1148_, lean_object* v___y_1149_, lean_object* v___y_1150_, lean_object* v___y_1151_, lean_object* v___y_1152_, lean_object* v___y_1153_){
_start:
{
lean_object* v_res_1154_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachExpr___at___00Lean_Meta_setMVarUserNamesAt_spec__4_spec__5_spec__6___lam__0(v_00_u03b1_1147_, v_x_1148_, v___y_1149_, v___y_1150_, v___y_1151_, v___y_1152_);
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
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachExpr___at___00Lean_Meta_setMVarUserNamesAt_spec__4_spec__5_spec__6_spec__7_spec__8___redArg(lean_object* v_a_1155_, lean_object* v_x_1156_){
_start:
{
if (!lean_is_scalar(v_x_1156_))
{
lean_object* v_key_1158_; lean_object* v_value_1159_; lean_object* v_tail_1160_; uint8_t v___x_1161_; 
v_key_1158_ = lean_ctor_get(v_x_1156_, 0);
v_value_1159_ = lean_ctor_get(v_x_1156_, 1);
v_tail_1160_ = lean_ctor_get(v_x_1156_, 2);
v___x_1161_ = lean_expr_eqv(v_key_1158_, v_a_1155_);
if (v___x_1161_ == 0)
{
v_x_1156_ = v_tail_1160_;
goto _start;
}
else
{
lean_object* v___x_1163_; 
lean_inc(v_value_1159_);
v___x_1163_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1163_, 0, v_value_1159_);
return v___x_1163_;
}
}
else
{
lean_object* v___x_1157_; 
v___x_1157_ = lean_box(0);
return v___x_1157_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachExpr___at___00Lean_Meta_setMVarUserNamesAt_spec__4_spec__5_spec__6_spec__7_spec__8___redArg___boxed(lean_object* v_a_1164_, lean_object* v_x_1165_){
_start:
{
lean_object* v_res_1166_; 
v_res_1166_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachExpr___at___00Lean_Meta_setMVarUserNamesAt_spec__4_spec__5_spec__6_spec__7_spec__8___redArg(v_a_1164_, v_x_1165_);
lean_dec(v_x_1165_);
lean_dec_ref(v_a_1164_);
return v_res_1166_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachExpr___at___00Lean_Meta_setMVarUserNamesAt_spec__4_spec__5_spec__6_spec__7___redArg(lean_object* v_m_1167_, lean_object* v_a_1168_){
_start:
{
lean_object* v_buckets_1169_; lean_object* v___x_1170_; uint64_t v___x_1171_; uint64_t v___x_1172_; uint64_t v___x_1173_; uint64_t v_fold_1174_; uint64_t v___x_1175_; uint64_t v___x_1176_; uint64_t v___x_1177_; size_t v___x_1178_; size_t v___x_1179_; size_t v___x_1180_; size_t v___x_1181_; size_t v___x_1182_; lean_object* v___x_1183_; lean_object* v___x_1184_; 
v_buckets_1169_ = lean_ctor_get(v_m_1167_, 1);
v___x_1170_ = lean_array_get_size(v_buckets_1169_);
v___x_1171_ = l_Lean_Expr_hash(v_a_1168_);
v___x_1172_ = 32ULL;
v___x_1173_ = lean_uint64_shift_right(v___x_1171_, v___x_1172_);
v_fold_1174_ = lean_uint64_xor(v___x_1171_, v___x_1173_);
v___x_1175_ = 16ULL;
v___x_1176_ = lean_uint64_shift_right(v_fold_1174_, v___x_1175_);
v___x_1177_ = lean_uint64_xor(v_fold_1174_, v___x_1176_);
v___x_1178_ = lean_uint64_to_usize(v___x_1177_);
v___x_1179_ = lean_usize_of_nat(v___x_1170_);
v___x_1180_ = ((size_t)1ULL);
v___x_1181_ = lean_usize_sub(v___x_1179_, v___x_1180_);
v___x_1182_ = lean_usize_land(v___x_1178_, v___x_1181_);
v___x_1183_ = lean_array_uget_borrowed(v_buckets_1169_, v___x_1182_);
v___x_1184_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachExpr___at___00Lean_Meta_setMVarUserNamesAt_spec__4_spec__5_spec__6_spec__7_spec__8___redArg(v_a_1168_, v___x_1183_);
return v___x_1184_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachExpr___at___00Lean_Meta_setMVarUserNamesAt_spec__4_spec__5_spec__6_spec__7___redArg___boxed(lean_object* v_m_1185_, lean_object* v_a_1186_){
_start:
{
lean_object* v_res_1187_; 
v_res_1187_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachExpr___at___00Lean_Meta_setMVarUserNamesAt_spec__4_spec__5_spec__6_spec__7___redArg(v_m_1185_, v_a_1186_);
lean_dec_ref(v_a_1186_);
lean_dec_ref(v_m_1185_);
return v_res_1187_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachExpr___at___00Lean_Meta_setMVarUserNamesAt_spec__4_spec__5_spec__6_spec__8_spec__12___redArg(lean_object* v_a_1188_, lean_object* v_b_1189_, lean_object* v_x_1190_){
_start:
{
if (!lean_is_scalar(v_x_1190_))
{
lean_object* v_key_1191_; lean_object* v_value_1192_; lean_object* v_tail_1193_; lean_object* v___x_1195_; uint8_t v_isShared_1196_; uint8_t v_isSharedCheck_1205_; 
v_key_1191_ = lean_ctor_get(v_x_1190_, 0);
v_value_1192_ = lean_ctor_get(v_x_1190_, 1);
v_tail_1193_ = lean_ctor_get(v_x_1190_, 2);
v_isSharedCheck_1205_ = !lean_is_exclusive(v_x_1190_);
if (v_isSharedCheck_1205_ == 0)
{
v___x_1195_ = v_x_1190_;
v_isShared_1196_ = v_isSharedCheck_1205_;
goto v_resetjp_1194_;
}
else
{
lean_inc(v_tail_1193_);
lean_inc(v_value_1192_);
lean_inc(v_key_1191_);
lean_dec(v_x_1190_);
v___x_1195_ = lean_box(0);
v_isShared_1196_ = v_isSharedCheck_1205_;
goto v_resetjp_1194_;
}
v_resetjp_1194_:
{
uint8_t v___x_1197_; 
v___x_1197_ = lean_expr_eqv(v_key_1191_, v_a_1188_);
if (v___x_1197_ == 0)
{
lean_object* v___x_1198_; lean_object* v___x_1200_; 
v___x_1198_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachExpr___at___00Lean_Meta_setMVarUserNamesAt_spec__4_spec__5_spec__6_spec__8_spec__12___redArg(v_a_1188_, v_b_1189_, v_tail_1193_);
if (v_isShared_1196_ == 0)
{
lean_ctor_set(v___x_1195_, 2, v___x_1198_);
v___x_1200_ = v___x_1195_;
goto v_reusejp_1199_;
}
else
{
lean_object* v_reuseFailAlloc_1201_; 
v_reuseFailAlloc_1201_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_1201_, 0, v_key_1191_);
lean_ctor_set(v_reuseFailAlloc_1201_, 1, v_value_1192_);
lean_ctor_set(v_reuseFailAlloc_1201_, 2, v___x_1198_);
v___x_1200_ = v_reuseFailAlloc_1201_;
goto v_reusejp_1199_;
}
v_reusejp_1199_:
{
return v___x_1200_;
}
}
else
{
lean_object* v___x_1203_; 
lean_dec(v_value_1192_);
lean_dec(v_key_1191_);
if (v_isShared_1196_ == 0)
{
lean_ctor_set(v___x_1195_, 1, v_b_1189_);
lean_ctor_set(v___x_1195_, 0, v_a_1188_);
v___x_1203_ = v___x_1195_;
goto v_reusejp_1202_;
}
else
{
lean_object* v_reuseFailAlloc_1204_; 
v_reuseFailAlloc_1204_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_1204_, 0, v_a_1188_);
lean_ctor_set(v_reuseFailAlloc_1204_, 1, v_b_1189_);
lean_ctor_set(v_reuseFailAlloc_1204_, 2, v_tail_1193_);
v___x_1203_ = v_reuseFailAlloc_1204_;
goto v_reusejp_1202_;
}
v_reusejp_1202_:
{
return v___x_1203_;
}
}
}
}
else
{
lean_dec(v_b_1189_);
lean_dec_ref(v_a_1188_);
return v_x_1190_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachExpr___at___00Lean_Meta_setMVarUserNamesAt_spec__4_spec__5_spec__6_spec__8_spec__11_spec__12_spec__16___redArg(lean_object* v_x_1206_, lean_object* v_x_1207_){
_start:
{
if (!lean_is_scalar(v_x_1207_))
{
lean_object* v_key_1208_; lean_object* v_value_1209_; lean_object* v_tail_1210_; lean_object* v___x_1212_; uint8_t v_isShared_1213_; uint8_t v_isSharedCheck_1233_; 
v_key_1208_ = lean_ctor_get(v_x_1207_, 0);
v_value_1209_ = lean_ctor_get(v_x_1207_, 1);
v_tail_1210_ = lean_ctor_get(v_x_1207_, 2);
v_isSharedCheck_1233_ = !lean_is_exclusive(v_x_1207_);
if (v_isSharedCheck_1233_ == 0)
{
v___x_1212_ = v_x_1207_;
v_isShared_1213_ = v_isSharedCheck_1233_;
goto v_resetjp_1211_;
}
else
{
lean_inc(v_tail_1210_);
lean_inc(v_value_1209_);
lean_inc(v_key_1208_);
lean_dec(v_x_1207_);
v___x_1212_ = lean_box(0);
v_isShared_1213_ = v_isSharedCheck_1233_;
goto v_resetjp_1211_;
}
v_resetjp_1211_:
{
lean_object* v___x_1214_; uint64_t v___x_1215_; uint64_t v___x_1216_; uint64_t v___x_1217_; uint64_t v_fold_1218_; uint64_t v___x_1219_; uint64_t v___x_1220_; uint64_t v___x_1221_; size_t v___x_1222_; size_t v___x_1223_; size_t v___x_1224_; size_t v___x_1225_; size_t v___x_1226_; lean_object* v___x_1227_; lean_object* v___x_1229_; 
v___x_1214_ = lean_array_get_size(v_x_1206_);
v___x_1215_ = l_Lean_Expr_hash(v_key_1208_);
v___x_1216_ = 32ULL;
v___x_1217_ = lean_uint64_shift_right(v___x_1215_, v___x_1216_);
v_fold_1218_ = lean_uint64_xor(v___x_1215_, v___x_1217_);
v___x_1219_ = 16ULL;
v___x_1220_ = lean_uint64_shift_right(v_fold_1218_, v___x_1219_);
v___x_1221_ = lean_uint64_xor(v_fold_1218_, v___x_1220_);
v___x_1222_ = lean_uint64_to_usize(v___x_1221_);
v___x_1223_ = lean_usize_of_nat(v___x_1214_);
v___x_1224_ = ((size_t)1ULL);
v___x_1225_ = lean_usize_sub(v___x_1223_, v___x_1224_);
v___x_1226_ = lean_usize_land(v___x_1222_, v___x_1225_);
v___x_1227_ = lean_array_uget_borrowed(v_x_1206_, v___x_1226_);
lean_inc(v___x_1227_);
if (v_isShared_1213_ == 0)
{
lean_ctor_set(v___x_1212_, 2, v___x_1227_);
v___x_1229_ = v___x_1212_;
goto v_reusejp_1228_;
}
else
{
lean_object* v_reuseFailAlloc_1232_; 
v_reuseFailAlloc_1232_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_1232_, 0, v_key_1208_);
lean_ctor_set(v_reuseFailAlloc_1232_, 1, v_value_1209_);
lean_ctor_set(v_reuseFailAlloc_1232_, 2, v___x_1227_);
v___x_1229_ = v_reuseFailAlloc_1232_;
goto v_reusejp_1228_;
}
v_reusejp_1228_:
{
lean_object* v___x_1230_; 
v___x_1230_ = lean_array_uset(v_x_1206_, v___x_1226_, v___x_1229_);
v_x_1206_ = v___x_1230_;
v_x_1207_ = v_tail_1210_;
goto _start;
}
}
}
else
{
return v_x_1206_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachExpr___at___00Lean_Meta_setMVarUserNamesAt_spec__4_spec__5_spec__6_spec__8_spec__11_spec__12___redArg(lean_object* v_i_1234_, lean_object* v_source_1235_, lean_object* v_target_1236_){
_start:
{
lean_object* v___x_1237_; uint8_t v___x_1238_; 
v___x_1237_ = lean_array_get_size(v_source_1235_);
v___x_1238_ = lean_nat_dec_lt(v_i_1234_, v___x_1237_);
if (v___x_1238_ == 0)
{
lean_dec_ref(v_source_1235_);
lean_dec(v_i_1234_);
return v_target_1236_;
}
else
{
lean_object* v_xs_1239_; lean_object* v_es_1240_; lean_object* v___x_1241_; lean_object* v_source_1242_; lean_object* v_target_1243_; lean_object* v___x_1244_; lean_object* v___x_1245_; 
v_xs_1239_ = lean_ensure_exclusive_array(v_source_1235_);
v_es_1240_ = lean_array_fget_borrowed(v_xs_1239_, v_i_1234_);
v___x_1241_ = lean_box(0);
v_source_1242_ = lean_array_fset_exclusive_no_dec(v_xs_1239_, v_i_1234_, v___x_1241_);
v_target_1243_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachExpr___at___00Lean_Meta_setMVarUserNamesAt_spec__4_spec__5_spec__6_spec__8_spec__11_spec__12_spec__16___redArg(v_target_1236_, v_es_1240_);
v___x_1244_ = lean_unsigned_to_nat(1u);
v___x_1245_ = lean_nat_add(v_i_1234_, v___x_1244_);
lean_dec(v_i_1234_);
v_i_1234_ = v___x_1245_;
v_source_1235_ = v_source_1242_;
v_target_1236_ = v_target_1243_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachExpr___at___00Lean_Meta_setMVarUserNamesAt_spec__4_spec__5_spec__6_spec__8_spec__11___redArg(lean_object* v_data_1247_){
_start:
{
lean_object* v___x_1248_; lean_object* v___x_1249_; lean_object* v_nbuckets_1250_; lean_object* v___x_1251_; lean_object* v___x_1252_; lean_object* v___x_1253_; lean_object* v___x_1254_; lean_object* v___x_1255_; 
v___x_1248_ = lean_array_get_size(v_data_1247_);
v___x_1249_ = lean_unsigned_to_nat(2u);
v_nbuckets_1250_ = lean_nat_mul(v___x_1248_, v___x_1249_);
v___x_1251_ = lean_unsigned_to_nat(0u);
v___x_1252_ = lean_box(0);
v___x_1253_ = lean_mk_array(v_nbuckets_1250_, v___x_1252_);
v___x_1254_ = lean_array_propagate_mark(v_data_1247_, v___x_1253_);
v___x_1255_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachExpr___at___00Lean_Meta_setMVarUserNamesAt_spec__4_spec__5_spec__6_spec__8_spec__11_spec__12___redArg(v___x_1251_, v_data_1247_, v___x_1254_);
return v___x_1255_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachExpr___at___00Lean_Meta_setMVarUserNamesAt_spec__4_spec__5_spec__6_spec__8_spec__10___redArg(lean_object* v_a_1256_, lean_object* v_x_1257_){
_start:
{
if (!lean_is_scalar(v_x_1257_))
{
lean_object* v_key_1259_; lean_object* v_tail_1260_; uint8_t v___x_1261_; 
v_key_1259_ = lean_ctor_get(v_x_1257_, 0);
v_tail_1260_ = lean_ctor_get(v_x_1257_, 2);
v___x_1261_ = lean_expr_eqv(v_key_1259_, v_a_1256_);
if (v___x_1261_ == 0)
{
v_x_1257_ = v_tail_1260_;
goto _start;
}
else
{
return v___x_1261_;
}
}
else
{
uint8_t v___x_1258_; 
v___x_1258_ = 0;
return v___x_1258_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachExpr___at___00Lean_Meta_setMVarUserNamesAt_spec__4_spec__5_spec__6_spec__8_spec__10___redArg___boxed(lean_object* v_a_1263_, lean_object* v_x_1264_){
_start:
{
uint8_t v_res_1265_; lean_object* v_r_1266_; 
v_res_1265_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachExpr___at___00Lean_Meta_setMVarUserNamesAt_spec__4_spec__5_spec__6_spec__8_spec__10___redArg(v_a_1263_, v_x_1264_);
lean_dec(v_x_1264_);
lean_dec_ref(v_a_1263_);
v_r_1266_ = lean_box(v_res_1265_);
return v_r_1266_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachExpr___at___00Lean_Meta_setMVarUserNamesAt_spec__4_spec__5_spec__6_spec__8___redArg(lean_object* v_m_1267_, lean_object* v_a_1268_, lean_object* v_b_1269_){
_start:
{
lean_object* v_size_1270_; lean_object* v_buckets_1271_; lean_object* v___x_1273_; uint8_t v_isShared_1274_; uint8_t v_isSharedCheck_1314_; 
v_size_1270_ = lean_ctor_get(v_m_1267_, 0);
v_buckets_1271_ = lean_ctor_get(v_m_1267_, 1);
v_isSharedCheck_1314_ = !lean_is_exclusive(v_m_1267_);
if (v_isSharedCheck_1314_ == 0)
{
v___x_1273_ = v_m_1267_;
v_isShared_1274_ = v_isSharedCheck_1314_;
goto v_resetjp_1272_;
}
else
{
lean_inc(v_buckets_1271_);
lean_inc(v_size_1270_);
lean_dec(v_m_1267_);
v___x_1273_ = lean_box(0);
v_isShared_1274_ = v_isSharedCheck_1314_;
goto v_resetjp_1272_;
}
v_resetjp_1272_:
{
lean_object* v___x_1275_; uint64_t v___x_1276_; uint64_t v___x_1277_; uint64_t v___x_1278_; uint64_t v_fold_1279_; uint64_t v___x_1280_; uint64_t v___x_1281_; uint64_t v___x_1282_; size_t v___x_1283_; size_t v___x_1284_; size_t v___x_1285_; size_t v___x_1286_; size_t v___x_1287_; lean_object* v_bkt_1288_; uint8_t v___x_1289_; 
v___x_1275_ = lean_array_get_size(v_buckets_1271_);
v___x_1276_ = l_Lean_Expr_hash(v_a_1268_);
v___x_1277_ = 32ULL;
v___x_1278_ = lean_uint64_shift_right(v___x_1276_, v___x_1277_);
v_fold_1279_ = lean_uint64_xor(v___x_1276_, v___x_1278_);
v___x_1280_ = 16ULL;
v___x_1281_ = lean_uint64_shift_right(v_fold_1279_, v___x_1280_);
v___x_1282_ = lean_uint64_xor(v_fold_1279_, v___x_1281_);
v___x_1283_ = lean_uint64_to_usize(v___x_1282_);
v___x_1284_ = lean_usize_of_nat(v___x_1275_);
v___x_1285_ = ((size_t)1ULL);
v___x_1286_ = lean_usize_sub(v___x_1284_, v___x_1285_);
v___x_1287_ = lean_usize_land(v___x_1283_, v___x_1286_);
v_bkt_1288_ = lean_array_uget_borrowed(v_buckets_1271_, v___x_1287_);
v___x_1289_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachExpr___at___00Lean_Meta_setMVarUserNamesAt_spec__4_spec__5_spec__6_spec__8_spec__10___redArg(v_a_1268_, v_bkt_1288_);
if (v___x_1289_ == 0)
{
lean_object* v___x_1290_; lean_object* v_size_x27_1291_; lean_object* v___x_1292_; lean_object* v_buckets_x27_1293_; lean_object* v___x_1294_; lean_object* v___x_1295_; lean_object* v___x_1296_; lean_object* v___x_1297_; lean_object* v___x_1298_; uint8_t v___x_1299_; 
v___x_1290_ = lean_unsigned_to_nat(1u);
v_size_x27_1291_ = lean_nat_add(v_size_1270_, v___x_1290_);
lean_dec(v_size_1270_);
lean_inc(v_bkt_1288_);
v___x_1292_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_1292_, 0, v_a_1268_);
lean_ctor_set(v___x_1292_, 1, v_b_1269_);
lean_ctor_set(v___x_1292_, 2, v_bkt_1288_);
v_buckets_x27_1293_ = lean_array_uset(v_buckets_1271_, v___x_1287_, v___x_1292_);
v___x_1294_ = lean_unsigned_to_nat(4u);
v___x_1295_ = lean_nat_mul(v_size_x27_1291_, v___x_1294_);
v___x_1296_ = lean_unsigned_to_nat(3u);
v___x_1297_ = lean_nat_div(v___x_1295_, v___x_1296_);
lean_dec(v___x_1295_);
v___x_1298_ = lean_array_get_size(v_buckets_x27_1293_);
v___x_1299_ = lean_nat_dec_le(v___x_1297_, v___x_1298_);
lean_dec(v___x_1297_);
if (v___x_1299_ == 0)
{
lean_object* v_val_1300_; lean_object* v___x_1302_; 
v_val_1300_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachExpr___at___00Lean_Meta_setMVarUserNamesAt_spec__4_spec__5_spec__6_spec__8_spec__11___redArg(v_buckets_x27_1293_);
if (v_isShared_1274_ == 0)
{
lean_ctor_set(v___x_1273_, 1, v_val_1300_);
lean_ctor_set(v___x_1273_, 0, v_size_x27_1291_);
v___x_1302_ = v___x_1273_;
goto v_reusejp_1301_;
}
else
{
lean_object* v_reuseFailAlloc_1303_; 
v_reuseFailAlloc_1303_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1303_, 0, v_size_x27_1291_);
lean_ctor_set(v_reuseFailAlloc_1303_, 1, v_val_1300_);
v___x_1302_ = v_reuseFailAlloc_1303_;
goto v_reusejp_1301_;
}
v_reusejp_1301_:
{
return v___x_1302_;
}
}
else
{
lean_object* v___x_1305_; 
if (v_isShared_1274_ == 0)
{
lean_ctor_set(v___x_1273_, 1, v_buckets_x27_1293_);
lean_ctor_set(v___x_1273_, 0, v_size_x27_1291_);
v___x_1305_ = v___x_1273_;
goto v_reusejp_1304_;
}
else
{
lean_object* v_reuseFailAlloc_1306_; 
v_reuseFailAlloc_1306_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1306_, 0, v_size_x27_1291_);
lean_ctor_set(v_reuseFailAlloc_1306_, 1, v_buckets_x27_1293_);
v___x_1305_ = v_reuseFailAlloc_1306_;
goto v_reusejp_1304_;
}
v_reusejp_1304_:
{
return v___x_1305_;
}
}
}
else
{
lean_object* v___x_1307_; lean_object* v_buckets_x27_1308_; lean_object* v___x_1309_; lean_object* v___x_1310_; lean_object* v___x_1312_; 
lean_inc(v_bkt_1288_);
v___x_1307_ = lean_box(0);
v_buckets_x27_1308_ = lean_array_uset(v_buckets_1271_, v___x_1287_, v___x_1307_);
v___x_1309_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachExpr___at___00Lean_Meta_setMVarUserNamesAt_spec__4_spec__5_spec__6_spec__8_spec__12___redArg(v_a_1268_, v_b_1269_, v_bkt_1288_);
v___x_1310_ = lean_array_uset(v_buckets_x27_1308_, v___x_1287_, v___x_1309_);
if (v_isShared_1274_ == 0)
{
lean_ctor_set(v___x_1273_, 1, v___x_1310_);
v___x_1312_ = v___x_1273_;
goto v_reusejp_1311_;
}
else
{
lean_object* v_reuseFailAlloc_1313_; 
v_reuseFailAlloc_1313_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1313_, 0, v_size_1270_);
lean_ctor_set(v_reuseFailAlloc_1313_, 1, v___x_1310_);
v___x_1312_ = v_reuseFailAlloc_1313_;
goto v_reusejp_1311_;
}
v_reusejp_1311_:
{
return v___x_1312_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachExpr___at___00Lean_Meta_setMVarUserNamesAt_spec__4_spec__5_spec__6___lam__1(lean_object* v_a_1315_, lean_object* v_e_1316_, lean_object* v_a_1317_){
_start:
{
lean_object* v___x_1319_; lean_object* v___x_1320_; lean_object* v___x_1321_; lean_object* v___x_1322_; 
v___x_1319_ = lean_st_ref_take(v_a_1315_);
v___x_1320_ = lean_box(0);
v___x_1321_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachExpr___at___00Lean_Meta_setMVarUserNamesAt_spec__4_spec__5_spec__6_spec__8___redArg(v___x_1319_, v_e_1316_, v_a_1317_);
v___x_1322_ = lean_st_ref_put(v_a_1315_, v___x_1321_);
return v___x_1320_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachExpr___at___00Lean_Meta_setMVarUserNamesAt_spec__4_spec__5_spec__6___lam__1___boxed(lean_object* v_a_1323_, lean_object* v_e_1324_, lean_object* v_a_1325_, lean_object* v___y_1326_){
_start:
{
lean_object* v_res_1327_; 
v_res_1327_ = l___private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachExpr___at___00Lean_Meta_setMVarUserNamesAt_spec__4_spec__5_spec__6___lam__1(v_a_1323_, v_e_1324_, v_a_1325_);
lean_dec(v_a_1323_);
return v_res_1327_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLetDecl___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_visitLet_visit___at___00Lean_Meta_visitLet___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachExpr___at___00Lean_Meta_setMVarUserNamesAt_spec__4_spec__5_spec__6_spec__11_spec__18_spec__21___redArg(lean_object* v_name_1328_, lean_object* v_type_1329_, lean_object* v_val_1330_, lean_object* v_k_1331_, uint8_t v_nondep_1332_, uint8_t v_kind_1333_, lean_object* v___y_1334_, lean_object* v___y_1335_, lean_object* v___y_1336_, lean_object* v___y_1337_, lean_object* v___y_1338_){
_start:
{
lean_object* v___f_1340_; lean_object* v___y_1341_; uint8_t v___y_1342_; 
lean_inc(v___y_1334_);
v___f_1340_ = lean_alloc_closure((void*)(l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_visitForall_visit___at___00Lean_Meta_visitForall___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachExpr___at___00Lean_Meta_setMVarUserNamesAt_spec__4_spec__5_spec__6_spec__9_spec__14_spec__16___redArg___lam__0___boxed), 8, 2);
lean_closure_set(v___f_1340_, 0, v_k_1331_);
lean_closure_set(v___f_1340_, 1, v___y_1334_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Basic_0__Lean_Meta_withLetDeclImp(lean_box(0), v_name_1328_, v_type_1329_, v_val_1330_, v___f_1340_, v_nondep_1332_, v_kind_1333_, v___y_1335_, v___y_1336_, v___y_1337_, v___y_1338_);
v___y_1341_ = _res.v0;
v___y_1342_ = _res.v1;
}
if (v___y_1342_ == 0)
{
struct lean_results_1 _res = {v___y_1341_, v___y_1342_};
return _res;
}
else
{
uint8_t v_tag_1343_; 
v_tag_1343_ = 1;
struct lean_results_1 _res = {v___y_1341_, v_tag_1343_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLetDecl___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_visitLet_visit___at___00Lean_Meta_visitLet___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachExpr___at___00Lean_Meta_setMVarUserNamesAt_spec__4_spec__5_spec__6_spec__11_spec__18_spec__21___redArg___boxed(lean_object* v_name_1344_, lean_object* v_type_1345_, lean_object* v_val_1346_, lean_object* v_k_1347_, lean_object* v_nondep_1348_, lean_object* v_kind_1349_, lean_object* v___y_1350_, lean_object* v___y_1351_, lean_object* v___y_1352_, lean_object* v___y_1353_, lean_object* v___y_1354_, lean_object* v___y_1355_){
_start:
{
uint8_t v_nondep_boxed_1356_; uint8_t v_kind_boxed_1357_; lean_object* v_res_1358_; 
v_nondep_boxed_1356_ = lean_unbox(v_nondep_1348_);
v_kind_boxed_1357_ = lean_unbox(v_kind_1349_);
{
struct lean_results_1 _res = l_Lean_Meta_withLetDecl___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_visitLet_visit___at___00Lean_Meta_visitLet___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachExpr___at___00Lean_Meta_setMVarUserNamesAt_spec__4_spec__5_spec__6_spec__11_spec__18_spec__21___redArg(v_name_1344_, v_type_1345_, v_val_1346_, v_k_1347_, v_nondep_boxed_1356_, v_kind_boxed_1357_, v___y_1350_, v___y_1351_, v___y_1352_, v___y_1353_, v___y_1354_);
v_res_1358_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1358_, 0, _res.v0);
}
lean_dec(v___y_1354_);
lean_dec_ref(v___y_1353_);
lean_dec(v___y_1352_);
lean_dec_ref(v___y_1351_);
lean_dec(v___y_1350_);
return v_res_1358_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_ForEachExpr_0__Lean_Meta_visitForall_visit___at___00Lean_Meta_visitForall___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachExpr___at___00Lean_Meta_setMVarUserNamesAt_spec__4_spec__5_spec__6_spec__9_spec__14___lam__0___boxed(lean_object* v_fvars_1359_, lean_object* v_fn_1360_, lean_object* v_body_1361_, lean_object* v_x_1362_, lean_object* v___y_1363_, lean_object* v___y_1364_, lean_object* v___y_1365_, lean_object* v___y_1366_, lean_object* v___y_1367_, lean_object* v___y_1368_){
_start:
{
lean_object* v_res_1369_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_ForEachExpr_0__Lean_Meta_visitForall_visit___at___00Lean_Meta_visitForall___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachExpr___at___00Lean_Meta_setMVarUserNamesAt_spec__4_spec__5_spec__6_spec__9_spec__14___lam__0(v_fvars_1359_, v_fn_1360_, v_body_1361_, v_x_1362_, v___y_1363_, v___y_1364_, v___y_1365_, v___y_1366_, v___y_1367_);
v_res_1369_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1369_, 0, _res.v0);
}
lean_dec(v___y_1367_);
lean_dec_ref(v___y_1366_);
lean_dec(v___y_1365_);
lean_dec_ref(v___y_1364_);
lean_dec(v___y_1363_);
return v_res_1369_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_visitForall___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachExpr___at___00Lean_Meta_setMVarUserNamesAt_spec__4_spec__5_spec__6_spec__9(lean_object* v_fn_1370_, lean_object* v_e_1371_, lean_object* v___y_1372_, lean_object* v___y_1373_, lean_object* v___y_1374_, lean_object* v___y_1375_, lean_object* v___y_1376_){
_start:
{
lean_object* v___x_1378_; 
v___x_1378_ = ((lean_object*)(l_Lean_Meta_visitLambda___redArg___closed__0));
return l___private_Lean_Meta_ForEachExpr_0__Lean_Meta_visitForall_visit___at___00Lean_Meta_visitForall___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachExpr___at___00Lean_Meta_setMVarUserNamesAt_spec__4_spec__5_spec__6_spec__9_spec__14(v_fn_1370_, v___x_1378_, v_e_1371_, v___y_1372_, v___y_1373_, v___y_1374_, v___y_1375_, v___y_1376_);
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_ForEachExpr_0__Lean_Meta_visitLambda_visit___at___00Lean_Meta_visitLambda___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachExpr___at___00Lean_Meta_setMVarUserNamesAt_spec__4_spec__5_spec__6_spec__10_spec__16___lam__0(lean_object* v_fvars_1381_, lean_object* v_fn_1382_, lean_object* v_body_1383_, lean_object* v_x_1384_, lean_object* v___y_1385_, lean_object* v___y_1386_, lean_object* v___y_1387_, lean_object* v___y_1388_, lean_object* v___y_1389_){
_start:
{
lean_object* v___x_1391_; 
v___x_1391_ = lean_array_push(v_fvars_1381_, v_x_1384_);
return l___private_Lean_Meta_ForEachExpr_0__Lean_Meta_visitLambda_visit___at___00Lean_Meta_visitLambda___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachExpr___at___00Lean_Meta_setMVarUserNamesAt_spec__4_spec__5_spec__6_spec__10_spec__16(v_fn_1382_, v___x_1391_, v_body_1383_, v___y_1385_, v___y_1386_, v___y_1387_, v___y_1388_, v___y_1389_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_ForEachExpr_0__Lean_Meta_visitLambda_visit___at___00Lean_Meta_visitLambda___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachExpr___at___00Lean_Meta_setMVarUserNamesAt_spec__4_spec__5_spec__6_spec__10_spec__16___lam__0___boxed(lean_object* v_fvars_1394_, lean_object* v_fn_1395_, lean_object* v_body_1396_, lean_object* v_x_1397_, lean_object* v___y_1398_, lean_object* v___y_1399_, lean_object* v___y_1400_, lean_object* v___y_1401_, lean_object* v___y_1402_, lean_object* v___y_1403_){
_start:
{
lean_object* v_res_1404_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_ForEachExpr_0__Lean_Meta_visitLambda_visit___at___00Lean_Meta_visitLambda___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachExpr___at___00Lean_Meta_setMVarUserNamesAt_spec__4_spec__5_spec__6_spec__10_spec__16___lam__0(v_fvars_1394_, v_fn_1395_, v_body_1396_, v_x_1397_, v___y_1398_, v___y_1399_, v___y_1400_, v___y_1401_, v___y_1402_);
v_res_1404_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1404_, 0, _res.v0);
}
lean_dec(v___y_1402_);
lean_dec_ref(v___y_1401_);
lean_dec(v___y_1400_);
lean_dec_ref(v___y_1399_);
lean_dec(v___y_1398_);
return v_res_1404_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_ForEachExpr_0__Lean_Meta_visitLambda_visit___at___00Lean_Meta_visitLambda___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachExpr___at___00Lean_Meta_setMVarUserNamesAt_spec__4_spec__5_spec__6_spec__10_spec__16(lean_object* v_fn_1405_, lean_object* v_fvars_1406_, lean_object* v_a_1407_, lean_object* v___y_1408_, lean_object* v___y_1409_, lean_object* v___y_1410_, lean_object* v___y_1411_, lean_object* v___y_1412_){
_start:
{
if (lean_ptr_tag(v_a_1407_) == 6)
{
lean_object* v_binderName_1414_; lean_object* v_binderType_1415_; lean_object* v_body_1416_; uint8_t v_binderInfo_1417_; lean_object* v___f_1418_; lean_object* v_d_1419_; lean_object* v___y_1420_; uint8_t v___y_1421_; 
v_binderName_1414_ = lean_ctor_get(v_a_1407_, 0);
lean_inc(v_binderName_1414_);
v_binderType_1415_ = lean_ctor_get(v_a_1407_, 1);
lean_inc_ref(v_binderType_1415_);
v_body_1416_ = lean_ctor_get(v_a_1407_, 2);
lean_inc_ref(v_body_1416_);
v_binderInfo_1417_ = lean_ctor_get_uint8(v_a_1407_, sizeof(void*)*3 + 8);
lean_dec_ref_known(v_a_1407_, 3);
lean_inc_ref(v_fn_1405_);
lean_inc_ref(v_fvars_1406_);
v___f_1418_ = lean_alloc_closure((void*)(l___private_Lean_Meta_ForEachExpr_0__Lean_Meta_visitLambda_visit___at___00Lean_Meta_visitLambda___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachExpr___at___00Lean_Meta_setMVarUserNamesAt_spec__4_spec__5_spec__6_spec__10_spec__16___lam__0___boxed), 10, 3);
lean_closure_set(v___f_1418_, 0, v_fvars_1406_);
lean_closure_set(v___f_1418_, 1, v_fn_1405_);
lean_closure_set(v___f_1418_, 2, v_body_1416_);
v_d_1419_ = lean_expr_instantiate_rev(v_binderType_1415_, v_fvars_1406_);
lean_dec_ref(v_fvars_1406_);
lean_dec_ref(v_binderType_1415_);
lean_inc_ref(v_d_1419_);
{
struct lean_results_1 _res = l___private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachExpr___at___00Lean_Meta_setMVarUserNamesAt_spec__4_spec__5_spec__6(v_fn_1405_, v_d_1419_, v___y_1408_, v___y_1409_, v___y_1410_, v___y_1411_, v___y_1412_);
v___y_1420_ = _res.v0;
v___y_1421_ = _res.v1;
}
if (v___y_1421_ == 0)
{
uint8_t v___x_1422_; 
lean_dec(v___y_1420_);
v___x_1422_ = 0;
return l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_visitForall_visit___at___00Lean_Meta_visitForall___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachExpr___at___00Lean_Meta_setMVarUserNamesAt_spec__4_spec__5_spec__6_spec__9_spec__14_spec__16___redArg(v_binderName_1414_, v_binderInfo_1417_, v_d_1419_, v___f_1418_, v___x_1422_, v___y_1408_, v___y_1409_, v___y_1410_, v___y_1411_, v___y_1412_);
}
else
{
lean_dec_ref(v_d_1419_);
lean_dec_ref(v___f_1418_);
lean_dec(v_binderName_1414_);
struct lean_results_1 _res = {v___y_1420_, v___y_1421_};
return _res;
}
}
else
{
lean_object* v___x_1425_; 
v___x_1425_ = lean_expr_instantiate_rev(v_a_1407_, v_fvars_1406_);
lean_dec_ref(v_fvars_1406_);
lean_dec_ref(v_a_1407_);
return l___private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachExpr___at___00Lean_Meta_setMVarUserNamesAt_spec__4_spec__5_spec__6(v_fn_1405_, v___x_1425_, v___y_1408_, v___y_1409_, v___y_1410_, v___y_1411_, v___y_1412_);
}
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_visitLambda___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachExpr___at___00Lean_Meta_setMVarUserNamesAt_spec__4_spec__5_spec__6_spec__10(lean_object* v_fn_1428_, lean_object* v_e_1429_, lean_object* v___y_1430_, lean_object* v___y_1431_, lean_object* v___y_1432_, lean_object* v___y_1433_, lean_object* v___y_1434_){
_start:
{
lean_object* v___x_1436_; 
v___x_1436_ = ((lean_object*)(l_Lean_Meta_visitLambda___redArg___closed__0));
return l___private_Lean_Meta_ForEachExpr_0__Lean_Meta_visitLambda_visit___at___00Lean_Meta_visitLambda___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachExpr___at___00Lean_Meta_setMVarUserNamesAt_spec__4_spec__5_spec__6_spec__10_spec__16(v_fn_1428_, v___x_1436_, v_e_1429_, v___y_1430_, v___y_1431_, v___y_1432_, v___y_1433_, v___y_1434_);
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_ForEachExpr_0__Lean_Meta_visitLet_visit___at___00Lean_Meta_visitLet___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachExpr___at___00Lean_Meta_setMVarUserNamesAt_spec__4_spec__5_spec__6_spec__11_spec__18___lam__0(lean_object* v_fvars_1439_, lean_object* v_fn_1440_, lean_object* v_body_1441_, lean_object* v_x_1442_, lean_object* v___y_1443_, lean_object* v___y_1444_, lean_object* v___y_1445_, lean_object* v___y_1446_, lean_object* v___y_1447_){
_start:
{
lean_object* v___x_1449_; 
v___x_1449_ = lean_array_push(v_fvars_1439_, v_x_1442_);
return l___private_Lean_Meta_ForEachExpr_0__Lean_Meta_visitLet_visit___at___00Lean_Meta_visitLet___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachExpr___at___00Lean_Meta_setMVarUserNamesAt_spec__4_spec__5_spec__6_spec__11_spec__18(v_fn_1440_, v___x_1449_, v_body_1441_, v___y_1443_, v___y_1444_, v___y_1445_, v___y_1446_, v___y_1447_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_ForEachExpr_0__Lean_Meta_visitLet_visit___at___00Lean_Meta_visitLet___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachExpr___at___00Lean_Meta_setMVarUserNamesAt_spec__4_spec__5_spec__6_spec__11_spec__18___lam__0___boxed(lean_object* v_fvars_1452_, lean_object* v_fn_1453_, lean_object* v_body_1454_, lean_object* v_x_1455_, lean_object* v___y_1456_, lean_object* v___y_1457_, lean_object* v___y_1458_, lean_object* v___y_1459_, lean_object* v___y_1460_, lean_object* v___y_1461_){
_start:
{
lean_object* v_res_1462_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_ForEachExpr_0__Lean_Meta_visitLet_visit___at___00Lean_Meta_visitLet___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachExpr___at___00Lean_Meta_setMVarUserNamesAt_spec__4_spec__5_spec__6_spec__11_spec__18___lam__0(v_fvars_1452_, v_fn_1453_, v_body_1454_, v_x_1455_, v___y_1456_, v___y_1457_, v___y_1458_, v___y_1459_, v___y_1460_);
v_res_1462_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1462_, 0, _res.v0);
}
lean_dec(v___y_1460_);
lean_dec_ref(v___y_1459_);
lean_dec(v___y_1458_);
lean_dec_ref(v___y_1457_);
lean_dec(v___y_1456_);
return v_res_1462_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_ForEachExpr_0__Lean_Meta_visitLet_visit___at___00Lean_Meta_visitLet___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachExpr___at___00Lean_Meta_setMVarUserNamesAt_spec__4_spec__5_spec__6_spec__11_spec__18(lean_object* v_fn_1463_, lean_object* v_fvars_1464_, lean_object* v_a_1465_, lean_object* v___y_1466_, lean_object* v___y_1467_, lean_object* v___y_1468_, lean_object* v___y_1469_, lean_object* v___y_1470_){
_start:
{
if (lean_ptr_tag(v_a_1465_) == 8)
{
lean_object* v_declName_1472_; lean_object* v_type_1473_; lean_object* v_value_1474_; lean_object* v_body_1475_; lean_object* v___f_1476_; lean_object* v_d_1477_; lean_object* v_v_1478_; lean_object* v___y_1479_; uint8_t v___y_1480_; 
v_declName_1472_ = lean_ctor_get(v_a_1465_, 0);
lean_inc(v_declName_1472_);
v_type_1473_ = lean_ctor_get(v_a_1465_, 1);
lean_inc_ref(v_type_1473_);
v_value_1474_ = lean_ctor_get(v_a_1465_, 2);
lean_inc_ref(v_value_1474_);
v_body_1475_ = lean_ctor_get(v_a_1465_, 3);
lean_inc_ref(v_body_1475_);
lean_dec_ref_known(v_a_1465_, 4);
lean_inc_ref_n(v_fn_1463_, 2);
lean_inc_ref(v_fvars_1464_);
v___f_1476_ = lean_alloc_closure((void*)(l___private_Lean_Meta_ForEachExpr_0__Lean_Meta_visitLet_visit___at___00Lean_Meta_visitLet___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachExpr___at___00Lean_Meta_setMVarUserNamesAt_spec__4_spec__5_spec__6_spec__11_spec__18___lam__0___boxed), 10, 3);
lean_closure_set(v___f_1476_, 0, v_fvars_1464_);
lean_closure_set(v___f_1476_, 1, v_fn_1463_);
lean_closure_set(v___f_1476_, 2, v_body_1475_);
v_d_1477_ = lean_expr_instantiate_rev(v_type_1473_, v_fvars_1464_);
lean_dec_ref(v_type_1473_);
v_v_1478_ = lean_expr_instantiate_rev(v_value_1474_, v_fvars_1464_);
lean_dec_ref(v_fvars_1464_);
lean_dec_ref(v_value_1474_);
lean_inc_ref(v_d_1477_);
{
struct lean_results_1 _res = l___private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachExpr___at___00Lean_Meta_setMVarUserNamesAt_spec__4_spec__5_spec__6(v_fn_1463_, v_d_1477_, v___y_1466_, v___y_1467_, v___y_1468_, v___y_1469_, v___y_1470_);
v___y_1479_ = _res.v0;
v___y_1480_ = _res.v1;
}
if (v___y_1480_ == 0)
{
lean_object* v___y_1481_; uint8_t v___y_1482_; 
lean_dec(v___y_1479_);
lean_inc_ref(v_v_1478_);
{
struct lean_results_1 _res = l___private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachExpr___at___00Lean_Meta_setMVarUserNamesAt_spec__4_spec__5_spec__6(v_fn_1463_, v_v_1478_, v___y_1466_, v___y_1467_, v___y_1468_, v___y_1469_, v___y_1470_);
v___y_1481_ = _res.v0;
v___y_1482_ = _res.v1;
}
if (v___y_1482_ == 0)
{
uint8_t v___x_1483_; uint8_t v___x_1484_; 
lean_dec(v___y_1481_);
v___x_1483_ = 0;
v___x_1484_ = 0;
return l_Lean_Meta_withLetDecl___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_visitLet_visit___at___00Lean_Meta_visitLet___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachExpr___at___00Lean_Meta_setMVarUserNamesAt_spec__4_spec__5_spec__6_spec__11_spec__18_spec__21___redArg(v_declName_1472_, v_d_1477_, v_v_1478_, v___f_1476_, v___x_1483_, v___x_1484_, v___y_1466_, v___y_1467_, v___y_1468_, v___y_1469_, v___y_1470_);
}
else
{
lean_dec_ref(v_v_1478_);
lean_dec_ref(v_d_1477_);
lean_dec_ref(v___f_1476_);
lean_dec(v_declName_1472_);
struct lean_results_1 _res = {v___y_1481_, v___y_1482_};
return _res;
}
}
else
{
lean_dec_ref(v_v_1478_);
lean_dec_ref(v_d_1477_);
lean_dec_ref(v___f_1476_);
lean_dec(v_declName_1472_);
lean_dec_ref(v_fn_1463_);
struct lean_results_1 _res = {v___y_1479_, v___y_1480_};
return _res;
}
}
else
{
lean_object* v___x_1487_; 
v___x_1487_ = lean_expr_instantiate_rev(v_a_1465_, v_fvars_1464_);
lean_dec_ref(v_fvars_1464_);
lean_dec_ref(v_a_1465_);
return l___private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachExpr___at___00Lean_Meta_setMVarUserNamesAt_spec__4_spec__5_spec__6(v_fn_1463_, v___x_1487_, v___y_1466_, v___y_1467_, v___y_1468_, v___y_1469_, v___y_1470_);
}
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_visitLet___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachExpr___at___00Lean_Meta_setMVarUserNamesAt_spec__4_spec__5_spec__6_spec__11(lean_object* v_fn_1490_, lean_object* v_e_1491_, lean_object* v___y_1492_, lean_object* v___y_1493_, lean_object* v___y_1494_, lean_object* v___y_1495_, lean_object* v___y_1496_){
_start:
{
lean_object* v___x_1498_; 
v___x_1498_ = ((lean_object*)(l_Lean_Meta_visitLambda___redArg___closed__0));
return l___private_Lean_Meta_ForEachExpr_0__Lean_Meta_visitLet_visit___at___00Lean_Meta_visitLet___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachExpr___at___00Lean_Meta_setMVarUserNamesAt_spec__4_spec__5_spec__6_spec__11_spec__18(v_fn_1490_, v___x_1498_, v_e_1491_, v___y_1492_, v___y_1493_, v___y_1494_, v___y_1495_, v___y_1496_);
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachExpr___at___00Lean_Meta_setMVarUserNamesAt_spec__4_spec__5_spec__6(lean_object* v_fn_1501_, lean_object* v_e_1502_, lean_object* v_a_1503_, lean_object* v___y_1504_, lean_object* v___y_1505_, lean_object* v___y_1506_, lean_object* v___y_1507_){
_start:
{
lean_object* v_a_1510_; lean_object* v___y_1516_; lean_object* v___x_1518_; lean_object* v___y_1519_; uint8_t v___y_1520_; 
lean_inc(v_a_1503_);
v___x_1518_ = lean_alloc_closure((void*)(l_ST_Prim_Ref_get___boxed), 4, 3);
lean_closure_set(v___x_1518_, 0, lean_box(0));
lean_closure_set(v___x_1518_, 1, lean_box(0));
lean_closure_set(v___x_1518_, 2, v_a_1503_);
{
struct lean_results_1 _res = l___private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachExpr___at___00Lean_Meta_setMVarUserNamesAt_spec__4_spec__5_spec__6___lam__0(lean_box(0), v___x_1518_, v___y_1504_, v___y_1505_, v___y_1506_, v___y_1507_);
v___y_1519_ = _res.v0;
v___y_1520_ = _res.v1;
}
if (v___y_1520_ == 0)
{
lean_object* v___x_1521_; 
v___x_1521_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachExpr___at___00Lean_Meta_setMVarUserNamesAt_spec__4_spec__5_spec__6_spec__7___redArg(v___y_1519_, v_e_1502_);
lean_dec(v___y_1519_);
if (!lean_is_scalar(v___x_1521_))
{
lean_object* v_val_1541_; uint8_t v_tag_1542_; 
lean_dec_ref(v_e_1502_);
lean_dec_ref(v_fn_1501_);
v_val_1541_ = lean_ctor_get(v___x_1521_, 0);
lean_inc(v_val_1541_);
lean_dec_ref_known(v___x_1521_, 1);
v_tag_1542_ = 0;
struct lean_results_1 _res = {v_val_1541_, v_tag_1542_};
return _res;
}
else
{
lean_object* v___x_1522_; 
lean_inc_ref(v_fn_1501_);
lean_inc(v___y_1507_);
lean_inc_ref(v___y_1506_);
lean_inc(v___y_1505_);
lean_inc_ref(v___y_1504_);
lean_inc_ref(v_e_1502_);
v___x_1522_ = lean_apply_6(v_fn_1501_, v_e_1502_, v___y_1504_, v___y_1505_, v___y_1506_, v___y_1507_, lean_box(0));
if (lean_ptr_tag(v___x_1522_) == 0)
{
lean_object* v_a_1523_; uint8_t v___x_1524_; 
v_a_1523_ = lean_ctor_get(v___x_1522_, 0);
lean_inc(v_a_1523_);
lean_dec_ref_known(v___x_1522_, 1);
v___x_1524_ = lean_unbox(v_a_1523_);
lean_dec(v_a_1523_);
if (v___x_1524_ == 0)
{
lean_object* v___x_1525_; 
lean_dec_ref(v_fn_1501_);
v___x_1525_ = lean_box(0);
v_a_1510_ = v___x_1525_;
goto v___jp_1509_;
}
else
{
switch(lean_ptr_tag(v_e_1502_))
{
case 7:
{
lean_object* v___x_1526_; 
lean_inc_ref(v_e_1502_);
{
struct lean_results_1 _res = l_Lean_Meta_visitForall___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachExpr___at___00Lean_Meta_setMVarUserNamesAt_spec__4_spec__5_spec__6_spec__9(v_fn_1501_, v_e_1502_, v_a_1503_, v___y_1504_, v___y_1505_, v___y_1506_, v___y_1507_);
v___x_1526_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_1526_, 0, _res.v0);
}
v___y_1516_ = v___x_1526_;
goto v___jp_1515_;
}
case 6:
{
lean_object* v___x_1527_; 
lean_inc_ref(v_e_1502_);
{
struct lean_results_1 _res = l_Lean_Meta_visitLambda___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachExpr___at___00Lean_Meta_setMVarUserNamesAt_spec__4_spec__5_spec__6_spec__10(v_fn_1501_, v_e_1502_, v_a_1503_, v___y_1504_, v___y_1505_, v___y_1506_, v___y_1507_);
v___x_1527_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_1527_, 0, _res.v0);
}
v___y_1516_ = v___x_1527_;
goto v___jp_1515_;
}
case 8:
{
lean_object* v___x_1528_; 
lean_inc_ref(v_e_1502_);
{
struct lean_results_1 _res = l_Lean_Meta_visitLet___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachExpr___at___00Lean_Meta_setMVarUserNamesAt_spec__4_spec__5_spec__6_spec__11(v_fn_1501_, v_e_1502_, v_a_1503_, v___y_1504_, v___y_1505_, v___y_1506_, v___y_1507_);
v___x_1528_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_1528_, 0, _res.v0);
}
v___y_1516_ = v___x_1528_;
goto v___jp_1515_;
}
case 5:
{
lean_object* v_fn_1529_; lean_object* v_arg_1530_; lean_object* v___y_1531_; uint8_t v___y_1532_; 
v_fn_1529_ = lean_ctor_get(v_e_1502_, 0);
v_arg_1530_ = lean_ctor_get(v_e_1502_, 1);
lean_inc_ref(v_fn_1529_);
lean_inc_ref(v_fn_1501_);
{
struct lean_results_1 _res = l___private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachExpr___at___00Lean_Meta_setMVarUserNamesAt_spec__4_spec__5_spec__6(v_fn_1501_, v_fn_1529_, v_a_1503_, v___y_1504_, v___y_1505_, v___y_1506_, v___y_1507_);
v___y_1531_ = _res.v0;
v___y_1532_ = _res.v1;
}
if (v___y_1532_ == 0)
{
lean_object* v___x_1533_; 
lean_dec(v___y_1531_);
lean_inc_ref(v_arg_1530_);
{
struct lean_results_1 _res = l___private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachExpr___at___00Lean_Meta_setMVarUserNamesAt_spec__4_spec__5_spec__6(v_fn_1501_, v_arg_1530_, v_a_1503_, v___y_1504_, v___y_1505_, v___y_1506_, v___y_1507_);
v___x_1533_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_1533_, 0, _res.v0);
}
v___y_1516_ = v___x_1533_;
goto v___jp_1515_;
}
else
{
lean_dec_ref_known(v_e_1502_, 2);
lean_dec_ref(v_fn_1501_);
struct lean_results_1 _res = {v___y_1531_, v___y_1532_};
return _res;
}
}
case 10:
{
lean_object* v_expr_1534_; lean_object* v___x_1535_; 
v_expr_1534_ = lean_ctor_get(v_e_1502_, 1);
lean_inc_ref(v_expr_1534_);
{
struct lean_results_1 _res = l___private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachExpr___at___00Lean_Meta_setMVarUserNamesAt_spec__4_spec__5_spec__6(v_fn_1501_, v_expr_1534_, v_a_1503_, v___y_1504_, v___y_1505_, v___y_1506_, v___y_1507_);
v___x_1535_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_1535_, 0, _res.v0);
}
v___y_1516_ = v___x_1535_;
goto v___jp_1515_;
}
case 11:
{
lean_object* v_struct_1536_; lean_object* v___x_1537_; 
v_struct_1536_ = lean_ctor_get(v_e_1502_, 2);
lean_inc_ref(v_struct_1536_);
{
struct lean_results_1 _res = l___private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachExpr___at___00Lean_Meta_setMVarUserNamesAt_spec__4_spec__5_spec__6(v_fn_1501_, v_struct_1536_, v_a_1503_, v___y_1504_, v___y_1505_, v___y_1506_, v___y_1507_);
v___x_1537_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_1537_, 0, _res.v0);
}
v___y_1516_ = v___x_1537_;
goto v___jp_1515_;
}
default: 
{
lean_object* v___x_1538_; 
lean_dec_ref(v_fn_1501_);
v___x_1538_ = lean_box(0);
v_a_1510_ = v___x_1538_;
goto v___jp_1509_;
}
}
}
}
else
{
lean_object* v_a_1539_; uint8_t v_tag_1540_; 
lean_dec_ref(v_e_1502_);
lean_dec_ref(v_fn_1501_);
v_a_1539_ = lean_ctor_get(v___x_1522_, 0);
lean_inc(v_a_1539_);
lean_dec_ref_known(v___x_1522_, 1);
v_tag_1540_ = 1;
struct lean_results_1 _res = {v_a_1539_, v_tag_1540_};
return _res;
}
}
}
else
{
uint8_t v_tag_1543_; 
lean_dec_ref(v_e_1502_);
lean_dec_ref(v_fn_1501_);
v_tag_1543_ = 1;
struct lean_results_1 _res = {v___y_1519_, v_tag_1543_};
return _res;
}
v___jp_1509_:
{
lean_object* v___f_1511_; lean_object* v___y_1512_; uint8_t v___y_1513_; 
lean_inc(v_a_1503_);
v___f_1511_ = lean_alloc_closure((void*)(l___private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachExpr___at___00Lean_Meta_setMVarUserNamesAt_spec__4_spec__5_spec__6___lam__1___boxed), 4, 3);
lean_closure_set(v___f_1511_, 0, v_a_1503_);
lean_closure_set(v___f_1511_, 1, v_e_1502_);
lean_closure_set(v___f_1511_, 2, v_a_1510_);
{
struct lean_results_1 _res = l___private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachExpr___at___00Lean_Meta_setMVarUserNamesAt_spec__4_spec__5_spec__6___lam__0(lean_box(0), v___f_1511_, v___y_1504_, v___y_1505_, v___y_1506_, v___y_1507_);
v___y_1512_ = _res.v0;
v___y_1513_ = _res.v1;
}
if (v___y_1513_ == 0)
{
uint8_t v_tag_1514_; 
lean_dec(v___y_1512_);
v_tag_1514_ = 0;
struct lean_results_1 _res = {v_a_1510_, v_tag_1514_};
return _res;
}
else
{
struct lean_results_1 _res = {v___y_1512_, v___y_1513_};
return _res;
}
}
v___jp_1515_:
{
if (lean_ptr_tag(v___y_1516_) == 0)
{
lean_object* v_a_1517_; 
v_a_1517_ = lean_ctor_get(v___y_1516_, 0);
lean_inc(v_a_1517_);
lean_dec_ref_known(v___y_1516_, 1);
v_a_1510_ = v_a_1517_;
goto v___jp_1509_;
}
else
{
lean_dec_ref(v_e_1502_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___y_1516_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___y_1516_);
lean_dec_ref(v___y_1516_);
return _res;
}
}
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_ForEachExpr_0__Lean_Meta_visitForall_visit___at___00Lean_Meta_visitForall___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachExpr___at___00Lean_Meta_setMVarUserNamesAt_spec__4_spec__5_spec__6_spec__9_spec__14(lean_object* v_fn_1544_, lean_object* v_fvars_1545_, lean_object* v_a_1546_, lean_object* v___y_1547_, lean_object* v___y_1548_, lean_object* v___y_1549_, lean_object* v___y_1550_, lean_object* v___y_1551_){
_start:
{
if (lean_ptr_tag(v_a_1546_) == 7)
{
lean_object* v_binderName_1553_; lean_object* v_binderType_1554_; lean_object* v_body_1555_; uint8_t v_binderInfo_1556_; lean_object* v___f_1557_; lean_object* v_d_1558_; lean_object* v___y_1559_; uint8_t v___y_1560_; 
v_binderName_1553_ = lean_ctor_get(v_a_1546_, 0);
lean_inc(v_binderName_1553_);
v_binderType_1554_ = lean_ctor_get(v_a_1546_, 1);
lean_inc_ref(v_binderType_1554_);
v_body_1555_ = lean_ctor_get(v_a_1546_, 2);
lean_inc_ref(v_body_1555_);
v_binderInfo_1556_ = lean_ctor_get_uint8(v_a_1546_, sizeof(void*)*3 + 8);
lean_dec_ref_known(v_a_1546_, 3);
lean_inc_ref(v_fn_1544_);
lean_inc_ref(v_fvars_1545_);
v___f_1557_ = lean_alloc_closure((void*)(l___private_Lean_Meta_ForEachExpr_0__Lean_Meta_visitForall_visit___at___00Lean_Meta_visitForall___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachExpr___at___00Lean_Meta_setMVarUserNamesAt_spec__4_spec__5_spec__6_spec__9_spec__14___lam__0___boxed), 10, 3);
lean_closure_set(v___f_1557_, 0, v_fvars_1545_);
lean_closure_set(v___f_1557_, 1, v_fn_1544_);
lean_closure_set(v___f_1557_, 2, v_body_1555_);
v_d_1558_ = lean_expr_instantiate_rev(v_binderType_1554_, v_fvars_1545_);
lean_dec_ref(v_fvars_1545_);
lean_dec_ref(v_binderType_1554_);
lean_inc_ref(v_d_1558_);
{
struct lean_results_1 _res = l___private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachExpr___at___00Lean_Meta_setMVarUserNamesAt_spec__4_spec__5_spec__6(v_fn_1544_, v_d_1558_, v___y_1547_, v___y_1548_, v___y_1549_, v___y_1550_, v___y_1551_);
v___y_1559_ = _res.v0;
v___y_1560_ = _res.v1;
}
if (v___y_1560_ == 0)
{
uint8_t v___x_1561_; 
lean_dec(v___y_1559_);
v___x_1561_ = 0;
return l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_visitForall_visit___at___00Lean_Meta_visitForall___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachExpr___at___00Lean_Meta_setMVarUserNamesAt_spec__4_spec__5_spec__6_spec__9_spec__14_spec__16___redArg(v_binderName_1553_, v_binderInfo_1556_, v_d_1558_, v___f_1557_, v___x_1561_, v___y_1547_, v___y_1548_, v___y_1549_, v___y_1550_, v___y_1551_);
}
else
{
lean_dec_ref(v_d_1558_);
lean_dec_ref(v___f_1557_);
lean_dec(v_binderName_1553_);
struct lean_results_1 _res = {v___y_1559_, v___y_1560_};
return _res;
}
}
else
{
lean_object* v___x_1564_; 
v___x_1564_ = lean_expr_instantiate_rev(v_a_1546_, v_fvars_1545_);
lean_dec_ref(v_fvars_1545_);
lean_dec_ref(v_a_1546_);
return l___private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachExpr___at___00Lean_Meta_setMVarUserNamesAt_spec__4_spec__5_spec__6(v_fn_1544_, v___x_1564_, v___y_1547_, v___y_1548_, v___y_1549_, v___y_1550_, v___y_1551_);
}
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_ForEachExpr_0__Lean_Meta_visitForall_visit___at___00Lean_Meta_visitForall___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachExpr___at___00Lean_Meta_setMVarUserNamesAt_spec__4_spec__5_spec__6_spec__9_spec__14___lam__0(lean_object* v_fvars_1567_, lean_object* v_fn_1568_, lean_object* v_body_1569_, lean_object* v_x_1570_, lean_object* v___y_1571_, lean_object* v___y_1572_, lean_object* v___y_1573_, lean_object* v___y_1574_, lean_object* v___y_1575_){
_start:
{
lean_object* v___x_1577_; 
v___x_1577_ = lean_array_push(v_fvars_1567_, v_x_1570_);
return l___private_Lean_Meta_ForEachExpr_0__Lean_Meta_visitForall_visit___at___00Lean_Meta_visitForall___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachExpr___at___00Lean_Meta_setMVarUserNamesAt_spec__4_spec__5_spec__6_spec__9_spec__14(v_fn_1568_, v___x_1577_, v_body_1569_, v___y_1571_, v___y_1572_, v___y_1573_, v___y_1574_, v___y_1575_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_visitForall___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachExpr___at___00Lean_Meta_setMVarUserNamesAt_spec__4_spec__5_spec__6_spec__9___boxed(lean_object* v_fn_1580_, lean_object* v_e_1581_, lean_object* v___y_1582_, lean_object* v___y_1583_, lean_object* v___y_1584_, lean_object* v___y_1585_, lean_object* v___y_1586_, lean_object* v___y_1587_){
_start:
{
lean_object* v_res_1588_; 
{
struct lean_results_1 _res = l_Lean_Meta_visitForall___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachExpr___at___00Lean_Meta_setMVarUserNamesAt_spec__4_spec__5_spec__6_spec__9(v_fn_1580_, v_e_1581_, v___y_1582_, v___y_1583_, v___y_1584_, v___y_1585_, v___y_1586_);
v_res_1588_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1588_, 0, _res.v0);
}
lean_dec(v___y_1586_);
lean_dec_ref(v___y_1585_);
lean_dec(v___y_1584_);
lean_dec_ref(v___y_1583_);
lean_dec(v___y_1582_);
return v_res_1588_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_visitLambda___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachExpr___at___00Lean_Meta_setMVarUserNamesAt_spec__4_spec__5_spec__6_spec__10___boxed(lean_object* v_fn_1589_, lean_object* v_e_1590_, lean_object* v___y_1591_, lean_object* v___y_1592_, lean_object* v___y_1593_, lean_object* v___y_1594_, lean_object* v___y_1595_, lean_object* v___y_1596_){
_start:
{
lean_object* v_res_1597_; 
{
struct lean_results_1 _res = l_Lean_Meta_visitLambda___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachExpr___at___00Lean_Meta_setMVarUserNamesAt_spec__4_spec__5_spec__6_spec__10(v_fn_1589_, v_e_1590_, v___y_1591_, v___y_1592_, v___y_1593_, v___y_1594_, v___y_1595_);
v_res_1597_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1597_, 0, _res.v0);
}
lean_dec(v___y_1595_);
lean_dec_ref(v___y_1594_);
lean_dec(v___y_1593_);
lean_dec_ref(v___y_1592_);
lean_dec(v___y_1591_);
return v_res_1597_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_visitLet___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachExpr___at___00Lean_Meta_setMVarUserNamesAt_spec__4_spec__5_spec__6_spec__11___boxed(lean_object* v_fn_1598_, lean_object* v_e_1599_, lean_object* v___y_1600_, lean_object* v___y_1601_, lean_object* v___y_1602_, lean_object* v___y_1603_, lean_object* v___y_1604_, lean_object* v___y_1605_){
_start:
{
lean_object* v_res_1606_; 
{
struct lean_results_1 _res = l_Lean_Meta_visitLet___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachExpr___at___00Lean_Meta_setMVarUserNamesAt_spec__4_spec__5_spec__6_spec__11(v_fn_1598_, v_e_1599_, v___y_1600_, v___y_1601_, v___y_1602_, v___y_1603_, v___y_1604_);
v_res_1606_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1606_, 0, _res.v0);
}
lean_dec(v___y_1604_);
lean_dec_ref(v___y_1603_);
lean_dec(v___y_1602_);
lean_dec_ref(v___y_1601_);
lean_dec(v___y_1600_);
return v_res_1606_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_ForEachExpr_0__Lean_Meta_visitForall_visit___at___00Lean_Meta_visitForall___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachExpr___at___00Lean_Meta_setMVarUserNamesAt_spec__4_spec__5_spec__6_spec__9_spec__14___boxed(lean_object* v_fn_1607_, lean_object* v_fvars_1608_, lean_object* v_a_1609_, lean_object* v___y_1610_, lean_object* v___y_1611_, lean_object* v___y_1612_, lean_object* v___y_1613_, lean_object* v___y_1614_, lean_object* v___y_1615_){
_start:
{
lean_object* v_res_1616_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_ForEachExpr_0__Lean_Meta_visitForall_visit___at___00Lean_Meta_visitForall___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachExpr___at___00Lean_Meta_setMVarUserNamesAt_spec__4_spec__5_spec__6_spec__9_spec__14(v_fn_1607_, v_fvars_1608_, v_a_1609_, v___y_1610_, v___y_1611_, v___y_1612_, v___y_1613_, v___y_1614_);
v_res_1616_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1616_, 0, _res.v0);
}
lean_dec(v___y_1614_);
lean_dec_ref(v___y_1613_);
lean_dec(v___y_1612_);
lean_dec_ref(v___y_1611_);
lean_dec(v___y_1610_);
return v_res_1616_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_ForEachExpr_0__Lean_Meta_visitLambda_visit___at___00Lean_Meta_visitLambda___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachExpr___at___00Lean_Meta_setMVarUserNamesAt_spec__4_spec__5_spec__6_spec__10_spec__16___boxed(lean_object* v_fn_1617_, lean_object* v_fvars_1618_, lean_object* v_a_1619_, lean_object* v___y_1620_, lean_object* v___y_1621_, lean_object* v___y_1622_, lean_object* v___y_1623_, lean_object* v___y_1624_, lean_object* v___y_1625_){
_start:
{
lean_object* v_res_1626_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_ForEachExpr_0__Lean_Meta_visitLambda_visit___at___00Lean_Meta_visitLambda___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachExpr___at___00Lean_Meta_setMVarUserNamesAt_spec__4_spec__5_spec__6_spec__10_spec__16(v_fn_1617_, v_fvars_1618_, v_a_1619_, v___y_1620_, v___y_1621_, v___y_1622_, v___y_1623_, v___y_1624_);
v_res_1626_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1626_, 0, _res.v0);
}
lean_dec(v___y_1624_);
lean_dec_ref(v___y_1623_);
lean_dec(v___y_1622_);
lean_dec_ref(v___y_1621_);
lean_dec(v___y_1620_);
return v_res_1626_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_ForEachExpr_0__Lean_Meta_visitLet_visit___at___00Lean_Meta_visitLet___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachExpr___at___00Lean_Meta_setMVarUserNamesAt_spec__4_spec__5_spec__6_spec__11_spec__18___boxed(lean_object* v_fn_1627_, lean_object* v_fvars_1628_, lean_object* v_a_1629_, lean_object* v___y_1630_, lean_object* v___y_1631_, lean_object* v___y_1632_, lean_object* v___y_1633_, lean_object* v___y_1634_, lean_object* v___y_1635_){
_start:
{
lean_object* v_res_1636_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_ForEachExpr_0__Lean_Meta_visitLet_visit___at___00Lean_Meta_visitLet___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachExpr___at___00Lean_Meta_setMVarUserNamesAt_spec__4_spec__5_spec__6_spec__11_spec__18(v_fn_1627_, v_fvars_1628_, v_a_1629_, v___y_1630_, v___y_1631_, v___y_1632_, v___y_1633_, v___y_1634_);
v_res_1636_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1636_, 0, _res.v0);
}
lean_dec(v___y_1634_);
lean_dec_ref(v___y_1633_);
lean_dec(v___y_1632_);
lean_dec_ref(v___y_1631_);
lean_dec(v___y_1630_);
return v_res_1636_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachExpr___at___00Lean_Meta_setMVarUserNamesAt_spec__4_spec__5_spec__6___boxed(lean_object* v_fn_1637_, lean_object* v_e_1638_, lean_object* v_a_1639_, lean_object* v___y_1640_, lean_object* v___y_1641_, lean_object* v___y_1642_, lean_object* v___y_1643_, lean_object* v___y_1644_){
_start:
{
lean_object* v_res_1645_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachExpr___at___00Lean_Meta_setMVarUserNamesAt_spec__4_spec__5_spec__6(v_fn_1637_, v_e_1638_, v_a_1639_, v___y_1640_, v___y_1641_, v___y_1642_, v___y_1643_);
v_res_1645_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1645_, 0, _res.v0);
}
lean_dec(v___y_1643_);
lean_dec_ref(v___y_1642_);
lean_dec(v___y_1641_);
lean_dec_ref(v___y_1640_);
lean_dec(v_a_1639_);
return v_res_1645_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachExpr___at___00Lean_Meta_setMVarUserNamesAt_spec__4_spec__5___lam__0(lean_object* v_00_u03b1_1646_, lean_object* v_x_1647_, lean_object* v___y_1648_, lean_object* v___y_1649_, lean_object* v___y_1650_, lean_object* v___y_1651_){
_start:
{
lean_object* v___x_1653_; uint8_t v_tag_1654_; 
v___x_1653_ = lean_apply_1(v_x_1647_, lean_box(0));
v_tag_1654_ = 0;
struct lean_results_1 _res = {v___x_1653_, v_tag_1654_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachExpr___at___00Lean_Meta_setMVarUserNamesAt_spec__4_spec__5___lam__0___boxed(lean_object* v_00_u03b1_1655_, lean_object* v_x_1656_, lean_object* v___y_1657_, lean_object* v___y_1658_, lean_object* v___y_1659_, lean_object* v___y_1660_, lean_object* v___y_1661_){
_start:
{
lean_object* v_res_1662_; 
{
struct lean_results_1 _res = l_Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachExpr___at___00Lean_Meta_setMVarUserNamesAt_spec__4_spec__5___lam__0(v_00_u03b1_1655_, v_x_1656_, v___y_1657_, v___y_1658_, v___y_1659_, v___y_1660_);
v_res_1662_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1662_, 0, _res.v0);
}
lean_dec(v___y_1660_);
lean_dec_ref(v___y_1659_);
lean_dec(v___y_1658_);
lean_dec_ref(v___y_1657_);
return v_res_1662_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachExpr___at___00Lean_Meta_setMVarUserNamesAt_spec__4_spec__5(lean_object* v_input_1663_, lean_object* v_fn_1664_, lean_object* v___y_1665_, lean_object* v___y_1666_, lean_object* v___y_1667_, lean_object* v___y_1668_){
_start:
{
lean_object* v___x_1670_; lean_object* v___y_1671_; uint8_t v___y_1672_; lean_object* v___y_1673_; uint8_t v___y_1674_; 
v___x_1670_ = lean_obj_once(&l_Lean_Meta_forEachExpr_x27___redArg___closed__2, &l_Lean_Meta_forEachExpr_x27___redArg___closed__2_once, _init_l_Lean_Meta_forEachExpr_x27___redArg___closed__2);
{
struct lean_results_1 _res = l_Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachExpr___at___00Lean_Meta_setMVarUserNamesAt_spec__4_spec__5___lam__0(lean_box(0), v___x_1670_, v___y_1665_, v___y_1666_, v___y_1667_, v___y_1668_);
v___y_1671_ = _res.v0;
v___y_1672_ = _res.v1;
}
{
struct lean_results_1 _res = l___private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachExpr___at___00Lean_Meta_setMVarUserNamesAt_spec__4_spec__5_spec__6(v_fn_1664_, v_input_1663_, v___y_1671_, v___y_1665_, v___y_1666_, v___y_1667_, v___y_1668_);
v___y_1673_ = _res.v0;
v___y_1674_ = _res.v1;
}
if (v___y_1674_ == 0)
{
lean_object* v___x_1675_; lean_object* v___y_1676_; uint8_t v___y_1677_; uint8_t v_tag_1678_; 
v___x_1675_ = lean_alloc_closure((void*)(l_ST_Prim_Ref_get___boxed), 4, 3);
lean_closure_set(v___x_1675_, 0, lean_box(0));
lean_closure_set(v___x_1675_, 1, lean_box(0));
lean_closure_set(v___x_1675_, 2, v___y_1671_);
{
struct lean_results_1 _res = l_Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachExpr___at___00Lean_Meta_setMVarUserNamesAt_spec__4_spec__5___lam__0(lean_box(0), v___x_1675_, v___y_1665_, v___y_1666_, v___y_1667_, v___y_1668_);
v___y_1676_ = _res.v0;
v___y_1677_ = _res.v1;
}
lean_dec(v___y_1676_);
v_tag_1678_ = 0;
struct lean_results_1 _res = {v___y_1673_, v_tag_1678_};
return _res;
}
else
{
lean_dec(v___y_1671_);
struct lean_results_1 _res = {v___y_1673_, v___y_1674_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachExpr___at___00Lean_Meta_setMVarUserNamesAt_spec__4_spec__5___boxed(lean_object* v_input_1679_, lean_object* v_fn_1680_, lean_object* v___y_1681_, lean_object* v___y_1682_, lean_object* v___y_1683_, lean_object* v___y_1684_, lean_object* v___y_1685_){
_start:
{
lean_object* v_res_1686_; 
{
struct lean_results_1 _res = l_Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachExpr___at___00Lean_Meta_setMVarUserNamesAt_spec__4_spec__5(v_input_1679_, v_fn_1680_, v___y_1681_, v___y_1682_, v___y_1683_, v___y_1684_);
v_res_1686_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1686_, 0, _res.v0);
}
lean_dec(v___y_1684_);
lean_dec_ref(v___y_1683_);
lean_dec(v___y_1682_);
lean_dec_ref(v___y_1681_);
return v_res_1686_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_forEachExpr___at___00Lean_Meta_setMVarUserNamesAt_spec__4___lam__0(lean_object* v_f_1687_, lean_object* v_e_1688_, lean_object* v___y_1689_, lean_object* v___y_1690_, lean_object* v___y_1691_, lean_object* v___y_1692_){
_start:
{
lean_object* v___x_1694_; 
lean_inc(v___y_1692_);
lean_inc_ref(v___y_1691_);
lean_inc(v___y_1690_);
lean_inc_ref(v___y_1689_);
v___x_1694_ = lean_apply_6(v_f_1687_, v_e_1688_, v___y_1689_, v___y_1690_, v___y_1691_, v___y_1692_, lean_box(0));
if (lean_ptr_tag(v___x_1694_) == 0)
{
uint8_t v___x_1695_; uint8_t v_tag_1696_; lean_object* v___x_1697_; 
lean_dec_ref_known(v___x_1694_, 1);
v___x_1695_ = 1;
v_tag_1696_ = 0;
v___x_1697_ = lean_box(v___x_1695_);
struct lean_results_1 _res = {v___x_1697_, v_tag_1696_};
return _res;
}
else
{
lean_object* v_a_1698_; uint8_t v_tag_1699_; 
v_a_1698_ = lean_ctor_get(v___x_1694_, 0);
lean_inc(v_a_1698_);
lean_dec_ref_known(v___x_1694_, 1);
v_tag_1699_ = 1;
struct lean_results_1 _res = {v_a_1698_, v_tag_1699_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_forEachExpr___at___00Lean_Meta_setMVarUserNamesAt_spec__4___lam__0___boxed(lean_object* v_f_1700_, lean_object* v_e_1701_, lean_object* v___y_1702_, lean_object* v___y_1703_, lean_object* v___y_1704_, lean_object* v___y_1705_, lean_object* v___y_1706_){
_start:
{
lean_object* v_res_1707_; 
{
struct lean_results_1 _res = l_Lean_Meta_forEachExpr___at___00Lean_Meta_setMVarUserNamesAt_spec__4___lam__0(v_f_1700_, v_e_1701_, v___y_1702_, v___y_1703_, v___y_1704_, v___y_1705_);
v_res_1707_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1707_, 0, _res.v0);
}
lean_dec(v___y_1705_);
lean_dec_ref(v___y_1704_);
lean_dec(v___y_1703_);
lean_dec_ref(v___y_1702_);
return v_res_1707_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_forEachExpr___at___00Lean_Meta_setMVarUserNamesAt_spec__4(lean_object* v_e_1708_, lean_object* v_f_1709_, lean_object* v___y_1710_, lean_object* v___y_1711_, lean_object* v___y_1712_, lean_object* v___y_1713_){
_start:
{
lean_object* v___f_1715_; 
v___f_1715_ = lean_alloc_closure((void*)(l_Lean_Meta_forEachExpr___at___00Lean_Meta_setMVarUserNamesAt_spec__4___lam__0___boxed), 7, 1);
lean_closure_set(v___f_1715_, 0, v_f_1709_);
return l_Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachExpr___at___00Lean_Meta_setMVarUserNamesAt_spec__4_spec__5(v_e_1708_, v___f_1715_, v___y_1710_, v___y_1711_, v___y_1712_, v___y_1713_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_forEachExpr___at___00Lean_Meta_setMVarUserNamesAt_spec__4___boxed(lean_object* v_e_1718_, lean_object* v_f_1719_, lean_object* v___y_1720_, lean_object* v___y_1721_, lean_object* v___y_1722_, lean_object* v___y_1723_, lean_object* v___y_1724_){
_start:
{
lean_object* v_res_1725_; 
{
struct lean_results_1 _res = l_Lean_Meta_forEachExpr___at___00Lean_Meta_setMVarUserNamesAt_spec__4(v_e_1718_, v_f_1719_, v___y_1720_, v___y_1721_, v___y_1722_, v___y_1723_);
v_res_1725_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1725_, 0, _res.v0);
}
lean_dec(v___y_1723_);
lean_dec_ref(v___y_1722_);
lean_dec(v___y_1721_);
lean_dec_ref(v___y_1720_);
return v_res_1725_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_setMVarUserNamesAt(lean_object* v_e_1728_, lean_object* v_isTarget_1729_, lean_object* v_a_1730_, lean_object* v_a_1731_, lean_object* v_a_1732_, lean_object* v_a_1733_){
_start:
{
lean_object* v___x_1735_; lean_object* v___x_1736_; lean_object* v___x_1737_; lean_object* v___f_1738_; lean_object* v___y_1739_; uint8_t v___y_1740_; lean_object* v___y_1741_; uint8_t v___y_1742_; 
v___x_1735_ = lean_unsigned_to_nat(0u);
v___x_1736_ = ((lean_object*)(l_Lean_Meta_setMVarUserNamesAt___closed__0));
v___x_1737_ = lean_st_mk_ref(v___x_1736_);
lean_inc(v___x_1737_);
v___f_1738_ = lean_alloc_closure((void*)(l_Lean_Meta_setMVarUserNamesAt___lam__0___boxed), 9, 3);
lean_closure_set(v___f_1738_, 0, v_isTarget_1729_);
lean_closure_set(v___f_1738_, 1, v___x_1737_);
lean_closure_set(v___f_1738_, 2, v___x_1735_);
{
struct lean_results_1 _res = l_Lean_instantiateMVars___at___00Lean_Meta_setMVarUserNamesAt_spec__3___redArg(v_e_1728_, v_a_1731_);
v___y_1739_ = _res.v0;
v___y_1740_ = _res.v1;
}
{
struct lean_results_1 _res = l_Lean_Meta_forEachExpr___at___00Lean_Meta_setMVarUserNamesAt_spec__4(v___y_1739_, v___f_1738_, v_a_1730_, v_a_1731_, v_a_1732_, v_a_1733_);
v___y_1741_ = _res.v0;
v___y_1742_ = _res.v1;
}
if (v___y_1742_ == 0)
{
lean_object* v___x_1743_; uint8_t v_tag_1744_; 
lean_dec(v___y_1741_);
v___x_1743_ = lean_st_ref_get(v___x_1737_);
lean_dec(v___x_1737_);
v_tag_1744_ = 0;
struct lean_results_1 _res = {v___x_1743_, v_tag_1744_};
return _res;
}
else
{
uint8_t v_tag_1745_; 
lean_dec(v___x_1737_);
v_tag_1745_ = 1;
struct lean_results_1 _res = {v___y_1741_, v_tag_1745_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_setMVarUserNamesAt___boxed(lean_object* v_e_1746_, lean_object* v_isTarget_1747_, lean_object* v_a_1748_, lean_object* v_a_1749_, lean_object* v_a_1750_, lean_object* v_a_1751_, lean_object* v_a_1752_){
_start:
{
lean_object* v_res_1753_; 
{
struct lean_results_1 _res = l_Lean_Meta_setMVarUserNamesAt(v_e_1746_, v_isTarget_1747_, v_a_1748_, v_a_1749_, v_a_1750_, v_a_1751_);
v_res_1753_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1753_, 0, _res.v0);
}
lean_dec(v_a_1751_);
lean_dec_ref(v_a_1750_);
lean_dec(v_a_1749_);
lean_dec_ref(v_a_1748_);
return v_res_1753_;
}
}
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_setMVarUserNamesAt_spec__2(lean_object* v_upperBound_1754_, lean_object* v___y_1755_, lean_object* v_isTarget_1756_, lean_object* v_val_1757_, lean_object* v_e_1758_, lean_object* v_inst_1759_, lean_object* v_R_1760_, lean_object* v_a_1761_, lean_object* v_b_1762_, lean_object* v_c_1763_, lean_object* v___y_1764_, lean_object* v___y_1765_, lean_object* v___y_1766_, lean_object* v___y_1767_){
_start:
{
return l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_setMVarUserNamesAt_spec__2___redArg(v_upperBound_1754_, v___y_1755_, v_isTarget_1756_, v_val_1757_, v_e_1758_, v_a_1761_, v_b_1762_, v___y_1764_, v___y_1765_, v___y_1766_, v___y_1767_);
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_setMVarUserNamesAt_spec__2___boxed(lean_object* v_upperBound_1771_, lean_object* v___y_1772_, lean_object* v_isTarget_1773_, lean_object* v_val_1774_, lean_object* v_e_1775_, lean_object* v_inst_1776_, lean_object* v_R_1777_, lean_object* v_a_1778_, lean_object* v_b_1779_, lean_object* v_c_1780_, lean_object* v___y_1781_, lean_object* v___y_1782_, lean_object* v___y_1783_, lean_object* v___y_1784_, lean_object* v___y_1785_){
_start:
{
lean_object* v_res_1786_; 
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_setMVarUserNamesAt_spec__2(v_upperBound_1771_, v___y_1772_, v_isTarget_1773_, v_val_1774_, v_e_1775_, v_inst_1776_, v_R_1777_, v_a_1778_, v_b_1779_, v_c_1780_, v___y_1781_, v___y_1782_, v___y_1783_, v___y_1784_);
v_res_1786_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1786_, 0, _res.v0);
}
lean_dec(v___y_1784_);
lean_dec_ref(v___y_1783_);
lean_dec(v___y_1782_);
lean_dec_ref(v___y_1781_);
lean_dec_ref(v_e_1775_);
lean_dec_ref(v_isTarget_1773_);
lean_dec_ref(v___y_1772_);
lean_dec(v_upperBound_1771_);
return v_res_1786_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachExpr___at___00Lean_Meta_setMVarUserNamesAt_spec__4_spec__5_spec__6_spec__7(lean_object* v_00_u03b2_1787_, lean_object* v_m_1788_, lean_object* v_a_1789_){
_start:
{
lean_object* v___x_1790_; 
v___x_1790_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachExpr___at___00Lean_Meta_setMVarUserNamesAt_spec__4_spec__5_spec__6_spec__7___redArg(v_m_1788_, v_a_1789_);
return v___x_1790_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachExpr___at___00Lean_Meta_setMVarUserNamesAt_spec__4_spec__5_spec__6_spec__7___boxed(lean_object* v_00_u03b2_1791_, lean_object* v_m_1792_, lean_object* v_a_1793_){
_start:
{
lean_object* v_res_1794_; 
v_res_1794_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachExpr___at___00Lean_Meta_setMVarUserNamesAt_spec__4_spec__5_spec__6_spec__7(v_00_u03b2_1791_, v_m_1792_, v_a_1793_);
lean_dec_ref(v_a_1793_);
lean_dec_ref(v_m_1792_);
return v_res_1794_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachExpr___at___00Lean_Meta_setMVarUserNamesAt_spec__4_spec__5_spec__6_spec__8(lean_object* v_00_u03b2_1795_, lean_object* v_m_1796_, lean_object* v_a_1797_, lean_object* v_b_1798_){
_start:
{
lean_object* v___x_1799_; 
v___x_1799_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachExpr___at___00Lean_Meta_setMVarUserNamesAt_spec__4_spec__5_spec__6_spec__8___redArg(v_m_1796_, v_a_1797_, v_b_1798_);
return v___x_1799_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachExpr___at___00Lean_Meta_setMVarUserNamesAt_spec__4_spec__5_spec__6_spec__7_spec__8(lean_object* v_00_u03b2_1800_, lean_object* v_a_1801_, lean_object* v_x_1802_){
_start:
{
lean_object* v___x_1803_; 
v___x_1803_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachExpr___at___00Lean_Meta_setMVarUserNamesAt_spec__4_spec__5_spec__6_spec__7_spec__8___redArg(v_a_1801_, v_x_1802_);
return v___x_1803_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachExpr___at___00Lean_Meta_setMVarUserNamesAt_spec__4_spec__5_spec__6_spec__7_spec__8___boxed(lean_object* v_00_u03b2_1804_, lean_object* v_a_1805_, lean_object* v_x_1806_){
_start:
{
lean_object* v_res_1807_; 
v_res_1807_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachExpr___at___00Lean_Meta_setMVarUserNamesAt_spec__4_spec__5_spec__6_spec__7_spec__8(v_00_u03b2_1804_, v_a_1805_, v_x_1806_);
lean_dec(v_x_1806_);
lean_dec_ref(v_a_1805_);
return v_res_1807_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachExpr___at___00Lean_Meta_setMVarUserNamesAt_spec__4_spec__5_spec__6_spec__8_spec__10(lean_object* v_00_u03b2_1808_, lean_object* v_a_1809_, lean_object* v_x_1810_){
_start:
{
uint8_t v___x_1811_; 
v___x_1811_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachExpr___at___00Lean_Meta_setMVarUserNamesAt_spec__4_spec__5_spec__6_spec__8_spec__10___redArg(v_a_1809_, v_x_1810_);
return v___x_1811_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachExpr___at___00Lean_Meta_setMVarUserNamesAt_spec__4_spec__5_spec__6_spec__8_spec__10___boxed(lean_object* v_00_u03b2_1812_, lean_object* v_a_1813_, lean_object* v_x_1814_){
_start:
{
uint8_t v_res_1815_; lean_object* v_r_1816_; 
v_res_1815_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachExpr___at___00Lean_Meta_setMVarUserNamesAt_spec__4_spec__5_spec__6_spec__8_spec__10(v_00_u03b2_1812_, v_a_1813_, v_x_1814_);
lean_dec(v_x_1814_);
lean_dec_ref(v_a_1813_);
v_r_1816_ = lean_box(v_res_1815_);
return v_r_1816_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachExpr___at___00Lean_Meta_setMVarUserNamesAt_spec__4_spec__5_spec__6_spec__8_spec__11(lean_object* v_00_u03b2_1817_, lean_object* v_data_1818_){
_start:
{
lean_object* v___x_1819_; 
v___x_1819_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachExpr___at___00Lean_Meta_setMVarUserNamesAt_spec__4_spec__5_spec__6_spec__8_spec__11___redArg(v_data_1818_);
return v___x_1819_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachExpr___at___00Lean_Meta_setMVarUserNamesAt_spec__4_spec__5_spec__6_spec__8_spec__12(lean_object* v_00_u03b2_1820_, lean_object* v_a_1821_, lean_object* v_b_1822_, lean_object* v_x_1823_){
_start:
{
lean_object* v___x_1824_; 
v___x_1824_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachExpr___at___00Lean_Meta_setMVarUserNamesAt_spec__4_spec__5_spec__6_spec__8_spec__12___redArg(v_a_1821_, v_b_1822_, v_x_1823_);
return v___x_1824_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_visitForall_visit___at___00Lean_Meta_visitForall___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachExpr___at___00Lean_Meta_setMVarUserNamesAt_spec__4_spec__5_spec__6_spec__9_spec__14_spec__16(lean_object* v_00_u03b1_1825_, lean_object* v_name_1826_, uint8_t v_bi_1827_, lean_object* v_type_1828_, lean_object* v_k_1829_, uint8_t v_kind_1830_, lean_object* v___y_1831_, lean_object* v___y_1832_, lean_object* v___y_1833_, lean_object* v___y_1834_, lean_object* v___y_1835_){
_start:
{
return l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_visitForall_visit___at___00Lean_Meta_visitForall___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachExpr___at___00Lean_Meta_setMVarUserNamesAt_spec__4_spec__5_spec__6_spec__9_spec__14_spec__16___redArg(v_name_1826_, v_bi_1827_, v_type_1828_, v_k_1829_, v_kind_1830_, v___y_1831_, v___y_1832_, v___y_1833_, v___y_1834_, v___y_1835_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_visitForall_visit___at___00Lean_Meta_visitForall___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachExpr___at___00Lean_Meta_setMVarUserNamesAt_spec__4_spec__5_spec__6_spec__9_spec__14_spec__16___boxed(lean_object* v_00_u03b1_1839_, lean_object* v_name_1840_, lean_object* v_bi_1841_, lean_object* v_type_1842_, lean_object* v_k_1843_, lean_object* v_kind_1844_, lean_object* v___y_1845_, lean_object* v___y_1846_, lean_object* v___y_1847_, lean_object* v___y_1848_, lean_object* v___y_1849_, lean_object* v___y_1850_){
_start:
{
uint8_t v_bi_boxed_1851_; uint8_t v_kind_boxed_1852_; lean_object* v_res_1853_; 
v_bi_boxed_1851_ = lean_unbox(v_bi_1841_);
v_kind_boxed_1852_ = lean_unbox(v_kind_1844_);
{
struct lean_results_1 _res = l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_visitForall_visit___at___00Lean_Meta_visitForall___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachExpr___at___00Lean_Meta_setMVarUserNamesAt_spec__4_spec__5_spec__6_spec__9_spec__14_spec__16(v_00_u03b1_1839_, v_name_1840_, v_bi_boxed_1851_, v_type_1842_, v_k_1843_, v_kind_boxed_1852_, v___y_1845_, v___y_1846_, v___y_1847_, v___y_1848_, v___y_1849_);
v_res_1853_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1853_, 0, _res.v0);
}
lean_dec(v___y_1849_);
lean_dec_ref(v___y_1848_);
lean_dec(v___y_1847_);
lean_dec_ref(v___y_1846_);
lean_dec(v___y_1845_);
return v_res_1853_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLetDecl___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_visitLet_visit___at___00Lean_Meta_visitLet___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachExpr___at___00Lean_Meta_setMVarUserNamesAt_spec__4_spec__5_spec__6_spec__11_spec__18_spec__21(lean_object* v_00_u03b1_1854_, lean_object* v_name_1855_, lean_object* v_type_1856_, lean_object* v_val_1857_, lean_object* v_k_1858_, uint8_t v_nondep_1859_, uint8_t v_kind_1860_, lean_object* v___y_1861_, lean_object* v___y_1862_, lean_object* v___y_1863_, lean_object* v___y_1864_, lean_object* v___y_1865_){
_start:
{
return l_Lean_Meta_withLetDecl___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_visitLet_visit___at___00Lean_Meta_visitLet___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachExpr___at___00Lean_Meta_setMVarUserNamesAt_spec__4_spec__5_spec__6_spec__11_spec__18_spec__21___redArg(v_name_1855_, v_type_1856_, v_val_1857_, v_k_1858_, v_nondep_1859_, v_kind_1860_, v___y_1861_, v___y_1862_, v___y_1863_, v___y_1864_, v___y_1865_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLetDecl___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_visitLet_visit___at___00Lean_Meta_visitLet___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachExpr___at___00Lean_Meta_setMVarUserNamesAt_spec__4_spec__5_spec__6_spec__11_spec__18_spec__21___boxed(lean_object* v_00_u03b1_1869_, lean_object* v_name_1870_, lean_object* v_type_1871_, lean_object* v_val_1872_, lean_object* v_k_1873_, lean_object* v_nondep_1874_, lean_object* v_kind_1875_, lean_object* v___y_1876_, lean_object* v___y_1877_, lean_object* v___y_1878_, lean_object* v___y_1879_, lean_object* v___y_1880_, lean_object* v___y_1881_){
_start:
{
uint8_t v_nondep_boxed_1882_; uint8_t v_kind_boxed_1883_; lean_object* v_res_1884_; 
v_nondep_boxed_1882_ = lean_unbox(v_nondep_1874_);
v_kind_boxed_1883_ = lean_unbox(v_kind_1875_);
{
struct lean_results_1 _res = l_Lean_Meta_withLetDecl___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_visitLet_visit___at___00Lean_Meta_visitLet___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachExpr___at___00Lean_Meta_setMVarUserNamesAt_spec__4_spec__5_spec__6_spec__11_spec__18_spec__21(v_00_u03b1_1869_, v_name_1870_, v_type_1871_, v_val_1872_, v_k_1873_, v_nondep_boxed_1882_, v_kind_boxed_1883_, v___y_1876_, v___y_1877_, v___y_1878_, v___y_1879_, v___y_1880_);
v_res_1884_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1884_, 0, _res.v0);
}
lean_dec(v___y_1880_);
lean_dec_ref(v___y_1879_);
lean_dec(v___y_1878_);
lean_dec_ref(v___y_1877_);
lean_dec(v___y_1876_);
return v_res_1884_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachExpr___at___00Lean_Meta_setMVarUserNamesAt_spec__4_spec__5_spec__6_spec__8_spec__11_spec__12(lean_object* v_00_u03b2_1885_, lean_object* v_i_1886_, lean_object* v_source_1887_, lean_object* v_target_1888_){
_start:
{
lean_object* v___x_1889_; 
v___x_1889_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachExpr___at___00Lean_Meta_setMVarUserNamesAt_spec__4_spec__5_spec__6_spec__8_spec__11_spec__12___redArg(v_i_1886_, v_source_1887_, v_target_1888_);
return v___x_1889_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachExpr___at___00Lean_Meta_setMVarUserNamesAt_spec__4_spec__5_spec__6_spec__8_spec__11_spec__12_spec__16(lean_object* v_00_u03b2_1890_, lean_object* v_x_1891_, lean_object* v_x_1892_){
_start:
{
lean_object* v___x_1893_; 
v___x_1893_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachExpr___at___00Lean_Meta_setMVarUserNamesAt_spec__4_spec__5_spec__6_spec__8_spec__11_spec__12_spec__16___redArg(v_x_1891_, v_x_1892_);
return v___x_1893_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_resetMVarUserNames_spec__0___redArg(lean_object* v_as_1894_, size_t v_sz_1895_, size_t v_i_1896_, lean_object* v_b_1897_, lean_object* v___y_1898_){
_start:
{
uint8_t v___x_1900_; 
v___x_1900_ = lean_usize_dec_lt(v_i_1896_, v_sz_1895_);
if (v___x_1900_ == 0)
{
uint8_t v_tag_1901_; 
v_tag_1901_ = 0;
struct lean_results_1 _res = {v_b_1897_, v_tag_1901_};
return _res;
}
else
{
lean_object* v___x_1902_; lean_object* v_a_1903_; lean_object* v___x_1904_; lean_object* v_mctx_1905_; lean_object* v_cache_1906_; lean_object* v_zetaDeltaFVarIds_1907_; lean_object* v_postponed_1908_; lean_object* v_diag_1909_; lean_object* v___x_1911_; uint8_t v_isShared_1912_; uint8_t v_isSharedCheck_1923_; 
v___x_1902_ = lean_box(0);
v_a_1903_ = lean_array_uget_borrowed(v_as_1894_, v_i_1896_);
v___x_1904_ = lean_st_ref_take(v___y_1898_);
v_mctx_1905_ = lean_ctor_get(v___x_1904_, 0);
v_cache_1906_ = lean_ctor_get(v___x_1904_, 1);
v_zetaDeltaFVarIds_1907_ = lean_ctor_get(v___x_1904_, 2);
v_postponed_1908_ = lean_ctor_get(v___x_1904_, 3);
v_diag_1909_ = lean_ctor_get(v___x_1904_, 4);
v_isSharedCheck_1923_ = !lean_is_exclusive(v___x_1904_);
if (v_isSharedCheck_1923_ == 0)
{
v___x_1911_ = v___x_1904_;
v_isShared_1912_ = v_isSharedCheck_1923_;
goto v_resetjp_1910_;
}
else
{
lean_inc(v_diag_1909_);
lean_inc(v_postponed_1908_);
lean_inc(v_zetaDeltaFVarIds_1907_);
lean_inc(v_cache_1906_);
lean_inc(v_mctx_1905_);
lean_dec(v___x_1904_);
v___x_1911_ = lean_box(0);
v_isShared_1912_ = v_isSharedCheck_1923_;
goto v_resetjp_1910_;
}
v_resetjp_1910_:
{
lean_object* v___x_1913_; lean_object* v___x_1914_; lean_object* v___x_1916_; 
v___x_1913_ = lean_box(0);
lean_inc(v_a_1903_);
v___x_1914_ = l_Lean_MetavarContext_setMVarUserNameTemporarily(v_mctx_1905_, v_a_1903_, v___x_1913_);
if (v_isShared_1912_ == 0)
{
lean_ctor_set(v___x_1911_, 0, v___x_1914_);
v___x_1916_ = v___x_1911_;
goto v_reusejp_1915_;
}
else
{
lean_object* v_reuseFailAlloc_1922_; 
v_reuseFailAlloc_1922_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1922_, 0, v___x_1914_);
lean_ctor_set(v_reuseFailAlloc_1922_, 1, v_cache_1906_);
lean_ctor_set(v_reuseFailAlloc_1922_, 2, v_zetaDeltaFVarIds_1907_);
lean_ctor_set(v_reuseFailAlloc_1922_, 3, v_postponed_1908_);
lean_ctor_set(v_reuseFailAlloc_1922_, 4, v_diag_1909_);
v___x_1916_ = v_reuseFailAlloc_1922_;
goto v_reusejp_1915_;
}
v_reusejp_1915_:
{
lean_object* v___x_1917_; size_t v___x_1918_; size_t v___x_1919_; 
v___x_1917_ = lean_st_ref_put(v___y_1898_, v___x_1916_);
v___x_1918_ = ((size_t)1ULL);
v___x_1919_ = lean_usize_add(v_i_1896_, v___x_1918_);
v_i_1896_ = v___x_1919_;
v_b_1897_ = v___x_1902_;
goto _start;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_resetMVarUserNames_spec__0___redArg___boxed(lean_object* v_as_1924_, lean_object* v_sz_1925_, lean_object* v_i_1926_, lean_object* v_b_1927_, lean_object* v___y_1928_, lean_object* v___y_1929_){
_start:
{
size_t v_sz_boxed_1930_; size_t v_i_boxed_1931_; lean_object* v_res_1932_; 
v_sz_boxed_1930_ = lean_unbox_usize(v_sz_1925_);
lean_dec(v_sz_1925_);
v_i_boxed_1931_ = lean_unbox_usize(v_i_1926_);
lean_dec(v_i_1926_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_resetMVarUserNames_spec__0___redArg(v_as_1924_, v_sz_boxed_1930_, v_i_boxed_1931_, v_b_1927_, v___y_1928_);
v_res_1932_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1932_, 0, _res.v0);
}
lean_dec(v___y_1928_);
lean_dec_ref(v_as_1924_);
return v_res_1932_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_resetMVarUserNames(lean_object* v_toReset_1933_, lean_object* v_a_1934_, lean_object* v_a_1935_, lean_object* v_a_1936_, lean_object* v_a_1937_){
_start:
{
lean_object* v___x_1939_; size_t v_sz_1940_; size_t v___x_1941_; lean_object* v___y_1942_; uint8_t v___y_1943_; 
v___x_1939_ = lean_box(0);
v_sz_1940_ = lean_array_size(v_toReset_1933_);
v___x_1941_ = ((size_t)0ULL);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_resetMVarUserNames_spec__0___redArg(v_toReset_1933_, v_sz_1940_, v___x_1941_, v___x_1939_, v_a_1935_);
v___y_1942_ = _res.v0;
v___y_1943_ = _res.v1;
}
if (v___y_1943_ == 0)
{
uint8_t v_tag_1944_; 
lean_dec(v___y_1942_);
v_tag_1944_ = 0;
struct lean_results_1 _res = {v___x_1939_, v_tag_1944_};
return _res;
}
else
{
struct lean_results_1 _res = {v___y_1942_, v___y_1943_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_resetMVarUserNames___boxed(lean_object* v_toReset_1945_, lean_object* v_a_1946_, lean_object* v_a_1947_, lean_object* v_a_1948_, lean_object* v_a_1949_, lean_object* v_a_1950_){
_start:
{
lean_object* v_res_1951_; 
{
struct lean_results_1 _res = l_Lean_Meta_resetMVarUserNames(v_toReset_1945_, v_a_1946_, v_a_1947_, v_a_1948_, v_a_1949_);
v_res_1951_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1951_, 0, _res.v0);
}
lean_dec(v_a_1949_);
lean_dec_ref(v_a_1948_);
lean_dec(v_a_1947_);
lean_dec_ref(v_a_1946_);
lean_dec_ref(v_toReset_1945_);
return v_res_1951_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_resetMVarUserNames_spec__0(lean_object* v_as_1952_, size_t v_sz_1953_, size_t v_i_1954_, lean_object* v_b_1955_, lean_object* v___y_1956_, lean_object* v___y_1957_, lean_object* v___y_1958_, lean_object* v___y_1959_){
_start:
{
return l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_resetMVarUserNames_spec__0___redArg(v_as_1952_, v_sz_1953_, v_i_1954_, v_b_1955_, v___y_1957_);
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_resetMVarUserNames_spec__0___boxed(lean_object* v_as_1963_, lean_object* v_sz_1964_, lean_object* v_i_1965_, lean_object* v_b_1966_, lean_object* v___y_1967_, lean_object* v___y_1968_, lean_object* v___y_1969_, lean_object* v___y_1970_, lean_object* v___y_1971_){
_start:
{
size_t v_sz_boxed_1972_; size_t v_i_boxed_1973_; lean_object* v_res_1974_; 
v_sz_boxed_1972_ = lean_unbox_usize(v_sz_1964_);
lean_dec(v_sz_1964_);
v_i_boxed_1973_ = lean_unbox_usize(v_i_1965_);
lean_dec(v_i_1965_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_resetMVarUserNames_spec__0(v_as_1963_, v_sz_boxed_1972_, v_i_boxed_1973_, v_b_1966_, v___y_1967_, v___y_1968_, v___y_1969_, v___y_1970_);
v_res_1974_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1974_, 0, _res.v0);
}
lean_dec(v___y_1970_);
lean_dec_ref(v___y_1969_);
lean_dec(v___y_1968_);
lean_dec_ref(v___y_1967_);
lean_dec_ref(v_as_1963_);
return v_res_1974_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_ForEachExpr_0__Lean_Meta_shouldInferBinderName___at___00Lean_Meta_mkForallFVars_x27_spec__0(lean_object* v_x_1975_, lean_object* v___y_1976_, lean_object* v___y_1977_, lean_object* v___y_1978_, lean_object* v___y_1979_){
_start:
{
if (lean_ptr_tag(v_x_1975_) == 2)
{
lean_object* v_mvarId_1981_; lean_object* v___y_1982_; uint8_t v___y_1983_; 
v_mvarId_1981_ = lean_ctor_get(v_x_1975_, 0);
lean_inc(v_mvarId_1981_);
lean_dec_ref_known(v_x_1975_, 1);
{
struct lean_results_1 _res = l_Lean_MVarId_getDecl(v_mvarId_1981_, v___y_1976_, v___y_1977_, v___y_1978_, v___y_1979_);
v___y_1982_ = _res.v0;
v___y_1983_ = _res.v1;
}
if (v___y_1983_ == 0)
{
lean_object* v_userName_1984_; uint8_t v___x_1985_; uint8_t v_tag_1986_; lean_object* v___x_1987_; 
v_userName_1984_ = lean_ctor_get(v___y_1982_, 0);
lean_inc(v_userName_1984_);
lean_dec(v___y_1982_);
v___x_1985_ = l_Lean_Name_isAnonymous(v_userName_1984_);
lean_dec(v_userName_1984_);
v_tag_1986_ = 0;
v___x_1987_ = lean_box(v___x_1985_);
struct lean_results_1 _res = {v___x_1987_, v_tag_1986_};
return _res;
}
else
{
uint8_t v_tag_1988_; 
v_tag_1988_ = 1;
struct lean_results_1 _res = {v___y_1982_, v_tag_1988_};
return _res;
}
}
else
{
uint8_t v___x_1989_; uint8_t v_tag_1990_; lean_object* v___x_1991_; 
lean_dec_ref(v_x_1975_);
v___x_1989_ = 0;
v_tag_1990_ = 0;
v___x_1991_ = lean_box(v___x_1989_);
struct lean_results_1 _res = {v___x_1991_, v_tag_1990_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_ForEachExpr_0__Lean_Meta_shouldInferBinderName___at___00Lean_Meta_mkForallFVars_x27_spec__0___boxed(lean_object* v_x_1992_, lean_object* v___y_1993_, lean_object* v___y_1994_, lean_object* v___y_1995_, lean_object* v___y_1996_, lean_object* v___y_1997_){
_start:
{
lean_object* v_res_1998_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_ForEachExpr_0__Lean_Meta_shouldInferBinderName___at___00Lean_Meta_mkForallFVars_x27_spec__0(v_x_1992_, v___y_1993_, v___y_1994_, v___y_1995_, v___y_1996_);
v_res_1998_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1998_, 0, _res.v0);
}
lean_dec(v___y_1996_);
lean_dec_ref(v___y_1995_);
lean_dec(v___y_1994_);
lean_dec_ref(v___y_1993_);
return v_res_1998_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_mkForallFVars_x27___lam__0(lean_object* v_val_1999_, lean_object* v_a_2000_, lean_object* v_a_2001_, lean_object* v_a_2002_, lean_object* v_a_2003_, lean_object* v_a_x3f_2004_){
_start:
{
lean_object* v___x_2006_; lean_object* v___y_2007_; uint8_t v___y_2008_; 
v___x_2006_ = lean_st_ref_get(v_val_1999_);
{
struct lean_results_1 _res = l_Lean_Meta_resetMVarUserNames(v___x_2006_, v_a_2000_, v_a_2001_, v_a_2002_, v_a_2003_);
v___y_2007_ = _res.v0;
v___y_2008_ = _res.v1;
}
lean_dec(v___x_2006_);
struct lean_results_1 _res = {v___y_2007_, v___y_2008_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_mkForallFVars_x27___lam__0___boxed(lean_object* v_val_2009_, lean_object* v_a_2010_, lean_object* v_a_2011_, lean_object* v_a_2012_, lean_object* v_a_2013_, lean_object* v_a_x3f_2014_, lean_object* v___y_2015_){
_start:
{
lean_object* v_res_2016_; 
{
struct lean_results_1 _res = l_Lean_Meta_mkForallFVars_x27___lam__0(v_val_2009_, v_a_2010_, v_a_2011_, v_a_2012_, v_a_2013_, v_a_x3f_2014_);
v_res_2016_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2016_, 0, _res.v0);
}
lean_dec(v_a_x3f_2014_);
lean_dec(v_a_2013_);
lean_dec_ref(v_a_2012_);
lean_dec(v_a_2011_);
lean_dec_ref(v_a_2010_);
lean_dec(v_val_2009_);
return v_res_2016_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_mkForallFVars_x27_spec__2_spec__2(lean_object* v_xs_2017_, lean_object* v_as_2018_, size_t v_sz_2019_, size_t v_i_2020_, lean_object* v_b_2021_, lean_object* v___y_2022_, lean_object* v___y_2023_, lean_object* v___y_2024_, lean_object* v___y_2025_, lean_object* v___y_2026_){
_start:
{
uint8_t v___x_2028_; 
v___x_2028_ = lean_usize_dec_lt(v_i_2020_, v_sz_2019_);
if (v___x_2028_ == 0)
{
uint8_t v_tag_2029_; 
lean_dec_ref(v_xs_2017_);
v_tag_2029_ = 0;
struct lean_results_1 _res = {v_b_2021_, v_tag_2029_};
return _res;
}
else
{
lean_object* v___x_2030_; lean_object* v_a_2031_; lean_object* v___x_2032_; 
v___x_2030_ = lean_box(0);
v_a_2031_ = lean_array_uget_borrowed(v_as_2018_, v_i_2020_);
lean_inc(v_a_2031_);
v___x_2032_ = lean_infer_type(v_a_2031_, v___y_2023_, v___y_2024_, v___y_2025_, v___y_2026_);
if (lean_ptr_tag(v___x_2032_) == 0)
{
lean_object* v_a_2033_; lean_object* v___y_2034_; uint8_t v___y_2035_; 
v_a_2033_ = lean_ctor_get(v___x_2032_, 0);
lean_inc(v_a_2033_);
lean_dec_ref_known(v___x_2032_, 1);
lean_inc_ref(v_xs_2017_);
{
struct lean_results_1 _res = l_Lean_Meta_setMVarUserNamesAt(v_a_2033_, v_xs_2017_, v___y_2023_, v___y_2024_, v___y_2025_, v___y_2026_);
v___y_2034_ = _res.v0;
v___y_2035_ = _res.v1;
}
if (v___y_2035_ == 0)
{
lean_object* v___x_2036_; lean_object* v___x_2037_; lean_object* v___x_2038_; size_t v___x_2039_; size_t v___x_2040_; 
v___x_2036_ = lean_st_ref_take(v___y_2022_);
v___x_2037_ = l_Array_append___redArg(v___x_2036_, v___y_2034_);
lean_dec(v___y_2034_);
v___x_2038_ = lean_st_ref_put(v___y_2022_, v___x_2037_);
v___x_2039_ = ((size_t)1ULL);
v___x_2040_ = lean_usize_add(v_i_2020_, v___x_2039_);
v_i_2020_ = v___x_2040_;
v_b_2021_ = v___x_2030_;
goto _start;
}
else
{
uint8_t v_tag_2043_; 
lean_dec_ref(v_xs_2017_);
v_tag_2043_ = 1;
struct lean_results_1 _res = {v___y_2034_, v_tag_2043_};
return _res;
}
}
else
{
lean_object* v_a_2044_; uint8_t v_tag_2045_; 
lean_dec_ref(v_xs_2017_);
v_a_2044_ = lean_ctor_get(v___x_2032_, 0);
lean_inc(v_a_2044_);
lean_dec_ref_known(v___x_2032_, 1);
v_tag_2045_ = 1;
struct lean_results_1 _res = {v_a_2044_, v_tag_2045_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_mkForallFVars_x27_spec__2_spec__2___boxed(lean_object* v_xs_2046_, lean_object* v_as_2047_, lean_object* v_sz_2048_, lean_object* v_i_2049_, lean_object* v_b_2050_, lean_object* v___y_2051_, lean_object* v___y_2052_, lean_object* v___y_2053_, lean_object* v___y_2054_, lean_object* v___y_2055_, lean_object* v___y_2056_){
_start:
{
size_t v_sz_boxed_2057_; size_t v_i_boxed_2058_; lean_object* v_res_2059_; 
v_sz_boxed_2057_ = lean_unbox_usize(v_sz_2048_);
lean_dec(v_sz_2048_);
v_i_boxed_2058_ = lean_unbox_usize(v_i_2049_);
lean_dec(v_i_2049_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_mkForallFVars_x27_spec__2_spec__2(v_xs_2046_, v_as_2047_, v_sz_boxed_2057_, v_i_boxed_2058_, v_b_2050_, v___y_2051_, v___y_2052_, v___y_2053_, v___y_2054_, v___y_2055_);
v_res_2059_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2059_, 0, _res.v0);
}
lean_dec(v___y_2055_);
lean_dec_ref(v___y_2054_);
lean_dec(v___y_2053_);
lean_dec_ref(v___y_2052_);
lean_dec(v___y_2051_);
lean_dec_ref(v_as_2047_);
return v_res_2059_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_mkForallFVars_x27_spec__2(lean_object* v_xs_2060_, lean_object* v_as_2061_, size_t v_sz_2062_, size_t v_i_2063_, lean_object* v_b_2064_, lean_object* v___y_2065_, lean_object* v___y_2066_, lean_object* v___y_2067_, lean_object* v___y_2068_, lean_object* v___y_2069_){
_start:
{
uint8_t v___x_2071_; 
v___x_2071_ = lean_usize_dec_lt(v_i_2063_, v_sz_2062_);
if (v___x_2071_ == 0)
{
uint8_t v_tag_2072_; 
lean_dec_ref(v_xs_2060_);
v_tag_2072_ = 0;
struct lean_results_1 _res = {v_b_2064_, v_tag_2072_};
return _res;
}
else
{
lean_object* v___x_2073_; lean_object* v_a_2074_; lean_object* v___x_2075_; 
v___x_2073_ = lean_box(0);
v_a_2074_ = lean_array_uget_borrowed(v_as_2061_, v_i_2063_);
lean_inc(v_a_2074_);
v___x_2075_ = lean_infer_type(v_a_2074_, v___y_2066_, v___y_2067_, v___y_2068_, v___y_2069_);
if (lean_ptr_tag(v___x_2075_) == 0)
{
lean_object* v_a_2076_; lean_object* v___y_2077_; uint8_t v___y_2078_; 
v_a_2076_ = lean_ctor_get(v___x_2075_, 0);
lean_inc(v_a_2076_);
lean_dec_ref_known(v___x_2075_, 1);
lean_inc_ref(v_xs_2060_);
{
struct lean_results_1 _res = l_Lean_Meta_setMVarUserNamesAt(v_a_2076_, v_xs_2060_, v___y_2066_, v___y_2067_, v___y_2068_, v___y_2069_);
v___y_2077_ = _res.v0;
v___y_2078_ = _res.v1;
}
if (v___y_2078_ == 0)
{
lean_object* v___x_2079_; lean_object* v___x_2080_; lean_object* v___x_2081_; size_t v___x_2082_; size_t v___x_2083_; 
v___x_2079_ = lean_st_ref_take(v___y_2065_);
v___x_2080_ = l_Array_append___redArg(v___x_2079_, v___y_2077_);
lean_dec(v___y_2077_);
v___x_2081_ = lean_st_ref_put(v___y_2065_, v___x_2080_);
v___x_2082_ = ((size_t)1ULL);
v___x_2083_ = lean_usize_add(v_i_2063_, v___x_2082_);
return l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_mkForallFVars_x27_spec__2_spec__2(v_xs_2060_, v_as_2061_, v_sz_2062_, v___x_2083_, v___x_2073_, v___y_2065_, v___y_2066_, v___y_2067_, v___y_2068_, v___y_2069_);
}
else
{
uint8_t v_tag_2086_; 
lean_dec_ref(v_xs_2060_);
v_tag_2086_ = 1;
struct lean_results_1 _res = {v___y_2077_, v_tag_2086_};
return _res;
}
}
else
{
lean_object* v_a_2087_; uint8_t v_tag_2088_; 
lean_dec_ref(v_xs_2060_);
v_a_2087_ = lean_ctor_get(v___x_2075_, 0);
lean_inc(v_a_2087_);
lean_dec_ref_known(v___x_2075_, 1);
v_tag_2088_ = 1;
struct lean_results_1 _res = {v_a_2087_, v_tag_2088_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_mkForallFVars_x27_spec__2___boxed(lean_object* v_xs_2089_, lean_object* v_as_2090_, lean_object* v_sz_2091_, lean_object* v_i_2092_, lean_object* v_b_2093_, lean_object* v___y_2094_, lean_object* v___y_2095_, lean_object* v___y_2096_, lean_object* v___y_2097_, lean_object* v___y_2098_, lean_object* v___y_2099_){
_start:
{
size_t v_sz_boxed_2100_; size_t v_i_boxed_2101_; lean_object* v_res_2102_; 
v_sz_boxed_2100_ = lean_unbox_usize(v_sz_2091_);
lean_dec(v_sz_2091_);
v_i_boxed_2101_ = lean_unbox_usize(v_i_2092_);
lean_dec(v_i_2092_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_mkForallFVars_x27_spec__2(v_xs_2089_, v_as_2090_, v_sz_boxed_2100_, v_i_boxed_2101_, v_b_2093_, v___y_2094_, v___y_2095_, v___y_2096_, v___y_2097_, v___y_2098_);
v_res_2102_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2102_, 0, _res.v0);
}
lean_dec(v___y_2098_);
lean_dec_ref(v___y_2097_);
lean_dec(v___y_2096_);
lean_dec_ref(v___y_2095_);
lean_dec(v___y_2094_);
lean_dec_ref(v_as_2090_);
return v_res_2102_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_Meta_mkForallFVars_x27_spec__1(lean_object* v_as_2103_, size_t v_i_2104_, size_t v_stop_2105_, lean_object* v___y_2106_, lean_object* v___y_2107_, lean_object* v___y_2108_, lean_object* v___y_2109_){
_start:
{
uint8_t v___x_2111_; 
v___x_2111_ = lean_usize_dec_eq(v_i_2104_, v_stop_2105_);
if (v___x_2111_ == 0)
{
uint8_t v___x_2112_; lean_object* v___x_2113_; lean_object* v___y_2114_; uint8_t v___y_2115_; 
v___x_2112_ = 1;
v___x_2113_ = lean_array_uget_borrowed(v_as_2103_, v_i_2104_);
lean_inc(v___x_2113_);
{
struct lean_results_1 _res = l___private_Lean_Meta_ForEachExpr_0__Lean_Meta_shouldInferBinderName___at___00Lean_Meta_mkForallFVars_x27_spec__0(v___x_2113_, v___y_2106_, v___y_2107_, v___y_2108_, v___y_2109_);
v___y_2114_ = _res.v0;
v___y_2115_ = _res.v1;
}
if (v___y_2115_ == 0)
{
uint8_t v___x_2116_; 
v___x_2116_ = lean_unbox(v___y_2114_);
lean_dec(v___y_2114_);
if (v___x_2116_ == 0)
{
size_t v___x_2117_; size_t v___x_2118_; 
v___x_2117_ = ((size_t)1ULL);
v___x_2118_ = lean_usize_add(v_i_2104_, v___x_2117_);
v_i_2104_ = v___x_2118_;
goto _start;
}
else
{
uint8_t v_tag_2121_; lean_object* v___x_2122_; 
v_tag_2121_ = 0;
v___x_2122_ = lean_box(v___x_2112_);
struct lean_results_1 _res = {v___x_2122_, v_tag_2121_};
return _res;
}
}
else
{
struct lean_results_1 _res = {v___y_2114_, v___y_2115_};
return _res;
}
}
else
{
uint8_t v___x_2123_; uint8_t v_tag_2124_; lean_object* v___x_2125_; 
v___x_2123_ = 0;
v_tag_2124_ = 0;
v___x_2125_ = lean_box(v___x_2123_);
struct lean_results_1 _res = {v___x_2125_, v_tag_2124_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_Meta_mkForallFVars_x27_spec__1___boxed(lean_object* v_as_2126_, lean_object* v_i_2127_, lean_object* v_stop_2128_, lean_object* v___y_2129_, lean_object* v___y_2130_, lean_object* v___y_2131_, lean_object* v___y_2132_, lean_object* v___y_2133_){
_start:
{
size_t v_i_boxed_2134_; size_t v_stop_boxed_2135_; lean_object* v_res_2136_; 
v_i_boxed_2134_ = lean_unbox_usize(v_i_2127_);
lean_dec(v_i_2127_);
v_stop_boxed_2135_ = lean_unbox_usize(v_stop_2128_);
lean_dec(v_stop_2128_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_Meta_mkForallFVars_x27_spec__1(v_as_2126_, v_i_boxed_2134_, v_stop_boxed_2135_, v___y_2129_, v___y_2130_, v___y_2131_, v___y_2132_);
v_res_2136_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2136_, 0, _res.v0);
}
lean_dec(v___y_2132_);
lean_dec_ref(v___y_2131_);
lean_dec(v___y_2130_);
lean_dec_ref(v___y_2129_);
lean_dec_ref(v_as_2126_);
return v_res_2136_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_mkForallFVars_x27(lean_object* v_xs_2137_, lean_object* v_type_2138_, lean_object* v_a_2139_, lean_object* v_a_2140_, lean_object* v_a_2141_, lean_object* v_a_2142_){
_start:
{
uint8_t v_a_2145_; lean_object* v___x_2150_; lean_object* v___x_2151_; uint8_t v___x_2152_; 
v___x_2150_ = lean_unsigned_to_nat(0u);
v___x_2151_ = lean_array_get_size(v_xs_2137_);
v___x_2152_ = lean_nat_dec_lt(v___x_2150_, v___x_2151_);
if (v___x_2152_ == 0)
{
v_a_2145_ = v___x_2152_;
goto v___jp_2144_;
}
else
{
if (v___x_2152_ == 0)
{
v_a_2145_ = v___x_2152_;
goto v___jp_2144_;
}
else
{
size_t v___x_2153_; size_t v___x_2154_; lean_object* v___y_2155_; uint8_t v___y_2156_; 
v___x_2153_ = ((size_t)0ULL);
v___x_2154_ = lean_usize_of_nat(v___x_2151_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_Meta_mkForallFVars_x27_spec__1(v_xs_2137_, v___x_2153_, v___x_2154_, v_a_2139_, v_a_2140_, v_a_2141_, v_a_2142_);
v___y_2155_ = _res.v0;
v___y_2156_ = _res.v1;
}
if (v___y_2156_ == 0)
{
uint8_t v___x_2157_; 
v___x_2157_ = lean_unbox(v___y_2155_);
if (v___x_2157_ == 0)
{
uint8_t v___x_2158_; 
v___x_2158_ = lean_unbox(v___y_2155_);
lean_dec(v___y_2155_);
v_a_2145_ = v___x_2158_;
goto v___jp_2144_;
}
else
{
lean_object* v___x_2159_; size_t v_sz_2160_; lean_object* v___x_2161_; lean_object* v___x_2162_; lean_object* v_a_2164_; lean_object* v___y_2170_; uint8_t v___y_2171_; 
lean_dec(v___y_2155_);
v___x_2159_ = lean_box(0);
v_sz_2160_ = lean_array_size(v_xs_2137_);
v___x_2161_ = ((lean_object*)(l_Lean_Meta_setMVarUserNamesAt___closed__0));
v___x_2162_ = lean_st_mk_ref(v___x_2161_);
lean_inc_ref(v_xs_2137_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_mkForallFVars_x27_spec__2(v_xs_2137_, v_xs_2137_, v_sz_2160_, v___x_2153_, v___x_2159_, v___x_2162_, v_a_2139_, v_a_2140_, v_a_2141_, v_a_2142_);
v___y_2170_ = _res.v0;
v___y_2171_ = _res.v1;
}
if (v___y_2171_ == 0)
{
lean_object* v___y_2172_; uint8_t v___y_2173_; 
lean_dec(v___y_2170_);
lean_inc_ref(v_xs_2137_);
lean_inc_ref(v_type_2138_);
{
struct lean_results_1 _res = l_Lean_Meta_setMVarUserNamesAt(v_type_2138_, v_xs_2137_, v_a_2139_, v_a_2140_, v_a_2141_, v_a_2142_);
v___y_2172_ = _res.v0;
v___y_2173_ = _res.v1;
}
if (v___y_2173_ == 0)
{
lean_object* v___x_2174_; lean_object* v___x_2175_; lean_object* v___x_2176_; uint8_t v___x_2177_; uint8_t v___x_2178_; lean_object* v___y_2179_; uint8_t v___y_2180_; 
v___x_2174_ = lean_st_ref_take(v___x_2162_);
v___x_2175_ = l_Array_append___redArg(v___x_2174_, v___y_2172_);
lean_dec(v___y_2172_);
v___x_2176_ = lean_st_ref_put(v___x_2162_, v___x_2175_);
v___x_2177_ = 0;
v___x_2178_ = 1;
{
struct lean_results_1 _res = l_Lean_Meta_mkForallFVars(v_xs_2137_, v_type_2138_, v___x_2177_, v___x_2152_, v___x_2152_, v___x_2178_, v_a_2139_, v_a_2140_, v_a_2141_, v_a_2142_);
v___y_2179_ = _res.v0;
v___y_2180_ = _res.v1;
}
lean_dec_ref(v_xs_2137_);
if (v___y_2180_ == 0)
{
lean_object* v___x_2181_; lean_object* v___y_2182_; uint8_t v___y_2183_; 
lean_inc(v___y_2179_);
v___x_2181_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2181_, 0, v___y_2179_);
{
struct lean_results_1 _res = l_Lean_Meta_mkForallFVars_x27___lam__0(v___x_2162_, v_a_2139_, v_a_2140_, v_a_2141_, v_a_2142_, v___x_2181_);
v___y_2182_ = _res.v0;
v___y_2183_ = _res.v1;
}
lean_dec_ref_known(v___x_2181_, 1);
if (v___y_2183_ == 0)
{
lean_object* v___x_2184_; uint8_t v_tag_2185_; 
lean_dec(v___y_2182_);
v___x_2184_ = lean_st_ref_get(v___x_2162_);
lean_dec(v___x_2162_);
lean_dec(v___x_2184_);
v_tag_2185_ = 0;
struct lean_results_1 _res = {v___y_2179_, v_tag_2185_};
return _res;
}
else
{
uint8_t v_tag_2186_; 
lean_dec(v___y_2179_);
lean_dec(v___x_2162_);
v_tag_2186_ = 1;
struct lean_results_1 _res = {v___y_2182_, v_tag_2186_};
return _res;
}
}
else
{
v_a_2164_ = v___y_2179_;
goto v___jp_2163_;
}
}
else
{
lean_dec_ref(v_type_2138_);
lean_dec_ref(v_xs_2137_);
v_a_2164_ = v___y_2172_;
goto v___jp_2163_;
}
}
else
{
lean_dec_ref(v_type_2138_);
lean_dec_ref(v_xs_2137_);
v_a_2164_ = v___y_2170_;
goto v___jp_2163_;
}
v___jp_2163_:
{
lean_object* v___x_2165_; lean_object* v___y_2166_; uint8_t v___y_2167_; 
v___x_2165_ = lean_box(0);
{
struct lean_results_1 _res = l_Lean_Meta_mkForallFVars_x27___lam__0(v___x_2162_, v_a_2139_, v_a_2140_, v_a_2141_, v_a_2142_, v___x_2165_);
v___y_2166_ = _res.v0;
v___y_2167_ = _res.v1;
}
lean_dec(v___x_2162_);
if (v___y_2167_ == 0)
{
uint8_t v_tag_2168_; 
lean_dec(v___y_2166_);
v_tag_2168_ = 1;
struct lean_results_1 _res = {v_a_2164_, v_tag_2168_};
return _res;
}
else
{
uint8_t v_tag_2169_; 
lean_dec_ref(v_a_2164_);
v_tag_2169_ = 1;
struct lean_results_1 _res = {v___y_2166_, v_tag_2169_};
return _res;
}
}
}
}
else
{
uint8_t v_tag_2187_; 
lean_dec_ref(v_type_2138_);
lean_dec_ref(v_xs_2137_);
v_tag_2187_ = 1;
struct lean_results_1 _res = {v___y_2155_, v_tag_2187_};
return _res;
}
}
}
v___jp_2144_:
{
uint8_t v___x_2146_; uint8_t v___x_2147_; lean_object* v___y_2148_; uint8_t v___y_2149_; 
v___x_2146_ = 1;
v___x_2147_ = 1;
{
struct lean_results_1 _res = l_Lean_Meta_mkForallFVars(v_xs_2137_, v_type_2138_, v_a_2145_, v___x_2146_, v___x_2146_, v___x_2147_, v_a_2139_, v_a_2140_, v_a_2141_, v_a_2142_);
v___y_2148_ = _res.v0;
v___y_2149_ = _res.v1;
}
lean_dec_ref(v_xs_2137_);
struct lean_results_1 _res = {v___y_2148_, v___y_2149_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_mkForallFVars_x27___boxed(lean_object* v_xs_2188_, lean_object* v_type_2189_, lean_object* v_a_2190_, lean_object* v_a_2191_, lean_object* v_a_2192_, lean_object* v_a_2193_, lean_object* v_a_2194_){
_start:
{
lean_object* v_res_2195_; 
{
struct lean_results_1 _res = l_Lean_Meta_mkForallFVars_x27(v_xs_2188_, v_type_2189_, v_a_2190_, v_a_2191_, v_a_2192_, v_a_2193_);
v_res_2195_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2195_, 0, _res.v0);
}
lean_dec(v_a_2193_);
lean_dec_ref(v_a_2192_);
lean_dec(v_a_2191_);
lean_dec_ref(v_a_2190_);
return v_res_2195_;
}
}
lean_object* runtime_initialize_Lean_Meta_Basic(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_Range_Polymorphic_Iterators(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lean_Meta_ForEachExpr(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Lean_Meta_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_Range_Polymorphic_Iterators(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lean_Meta_ForEachExpr(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Lean_Meta_Basic(uint8_t builtin);
lean_object* initialize_Init_Data_Range_Polymorphic_Iterators(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lean_Meta_ForEachExpr(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Lean_Meta_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_Range_Polymorphic_Iterators(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_ForEachExpr(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lean_Meta_ForEachExpr(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lean_Meta_ForEachExpr(builtin);
}
#ifdef __cplusplus
}
#endif
