// Lean compiler output
// Module: Lean.Meta.Tactic.Intro
// Imports: public import Lean.Meta.Tactic.Util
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
struct lean_results_1 l_Lean_MVarId_checkNotAssigned(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_MVarId_getType(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
lean_object* lean_array_get_size(lean_object*);
lean_object* lean_expr_instantiate_rev_range(lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_MVarId_getTag(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Expr_headBeta(lean_object*);
struct lean_results_1 l_Lean_Meta_mkFreshExprSyntheticOpaqueMVar(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_mkLambdaFVars(lean_object*, lean_object*, uint8_t, uint8_t, uint8_t, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_st_ref_take(lean_object*);
uint64_t l_Lean_instHashableMVarId_hash(lean_object*);
size_t lean_uint64_to_usize(uint64_t);
size_t lean_usize_land(size_t, size_t);
lean_object* lean_usize_to_nat(size_t);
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
struct lean_results_1 l___private_Lean_Meta_Basic_0__Lean_Meta_withNewLocalInstancesImp(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_nat_sub(lean_object*, lean_object*);
lean_object* lean_st_ref_get(lean_object*);
lean_object* l_Lean_Name_num___override(lean_object*, lean_object*);
lean_object* l_Lean_LocalContext_getUnusedName(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Core_mkFreshUserName(lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_Name_isAnonymous(lean_object*);
lean_object* l_Lean_Name_mkStr1(lean_object*);
lean_object* l_Lean_Name_str___override(lean_object*, lean_object*);
uint8_t lean_name_eq(lean_object*, lean_object*);
lean_object* l_Lean_LocalContext_mkLetDecl(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, uint8_t);
lean_object* l_Lean_mkFVar(lean_object*);
uint8_t l_Lean_BinderInfo_isExplicit(uint8_t);
lean_object* l_Lean_LocalContext_mkLocalDecl(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, uint8_t);
uint8_t l_Lean_Expr_hasMVar(lean_object*);
lean_object* l_Lean_instantiateExprMVars___at___00Lean_instantiateMVarsCore_spec__0(lean_object*, lean_object*);
lean_object* l_Lean_Expr_cleanupAnnotations(lean_object*);
uint8_t l_Lean_Expr_isForall(lean_object*);
uint8_t l_Lean_Expr_isLet(lean_object*);
lean_object* lean_whnf(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_stringToMessageData(lean_object*);
struct lean_results_1 l_Lean_Meta_throwTacticEx___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
size_t lean_array_size(lean_object*);
uint8_t lean_usize_dec_lt(size_t, size_t);
lean_object* lean_array_uget(lean_object*, size_t);
lean_object* lean_array_uset(lean_object*, size_t, lean_object*);
lean_object* l_Lean_Expr_fvarId_x21(lean_object*);
lean_object* l_Id_instMonad___lam__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_MVarId_getType_x27(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Expr_lam___override(lean_object*, lean_object*, lean_object*, uint8_t);
uint8_t l_Lean_Expr_hasLooseBVars(lean_object*);
lean_object* l_Lean_Environment_setRecordingDeps(lean_object*, uint8_t);
lean_object* l_Id_instMonad___lam__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Id_instMonad___lam__3(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Id_instMonad___lam__2___boxed(lean_object*, lean_object*);
lean_object* l_Id_instMonad___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Id_instMonad___lam__0(lean_object*, lean_object*, lean_object*, lean_object*);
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
extern lean_object* l_Lean_Meta_instMonadMCtxMetaM;
extern lean_object* l_Lean_Core_instMonadNameGeneratorCoreM;
lean_object* l_StateRefT_x27_lift___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_monadNameGeneratorLift___redArg(lean_object*, lean_object*);
lean_object* l_ReaderT_instMonadLift___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_MVarId_assign___redArg(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_withNewLocalInstances___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_withLCtx_x27___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_mkFreshFVarId___redArg(lean_object*, lean_object*);
lean_object* l_Lean_instantiateMVars___redArg(lean_object*, lean_object*, lean_object*);
lean_object* l_Id_instMonad___lam__6(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*);
lean_object* l_Lean_Core_instMonadOptionsCoreM_checkedOptions(lean_object*);
lean_object* l_Lean_Name_mkStr2(lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr4(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_register_option(lean_object*, lean_object*);
lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(lean_object*, lean_object*);
struct lean_results_1 l___private_Lean_Meta_Basic_0__Lean_Meta_withMVarContextImp(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Expr_fvarId_x21___boxed(lean_object*);
lean_object* lean_array_get(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_MVarId_withContext___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Intro_0__Lean_Meta_introNImp_loop___redArg___lam__0(lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Intro_0__Lean_Meta_introNImp_loop___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Meta_Tactic_Intro_0__Lean_Meta_introNImp_loop___redArg___lam__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "introN"};
static const lean_object* l___private_Lean_Meta_Tactic_Intro_0__Lean_Meta_introNImp_loop___redArg___lam__1___closed__0 = (const lean_object*)&l___private_Lean_Meta_Tactic_Intro_0__Lean_Meta_introNImp_loop___redArg___lam__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Intro_0__Lean_Meta_introNImp_loop___redArg___lam__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Intro_0__Lean_Meta_introNImp_loop___redArg___lam__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(0, 179, 69, 171, 232, 145, 98, 43)}};
static const lean_object* l___private_Lean_Meta_Tactic_Intro_0__Lean_Meta_introNImp_loop___redArg___lam__1___closed__1 = (const lean_object*)&l___private_Lean_Meta_Tactic_Intro_0__Lean_Meta_introNImp_loop___redArg___lam__1___closed__1_value;
static const lean_string_object l___private_Lean_Meta_Tactic_Intro_0__Lean_Meta_introNImp_loop___redArg___lam__1___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 75, .m_capacity = 75, .m_length = 74, .m_data = "There are no additional binders or `let` bindings in the goal to introduce"};
static const lean_object* l___private_Lean_Meta_Tactic_Intro_0__Lean_Meta_introNImp_loop___redArg___lam__1___closed__2 = (const lean_object*)&l___private_Lean_Meta_Tactic_Intro_0__Lean_Meta_introNImp_loop___redArg___lam__1___closed__2_value;
static lean_once_cell_t l___private_Lean_Meta_Tactic_Intro_0__Lean_Meta_introNImp_loop___redArg___lam__1___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_Intro_0__Lean_Meta_introNImp_loop___redArg___lam__1___closed__3;
static lean_once_cell_t l___private_Lean_Meta_Tactic_Intro_0__Lean_Meta_introNImp_loop___redArg___lam__1___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_Intro_0__Lean_Meta_introNImp_loop___redArg___lam__1___closed__4;
static lean_once_cell_t l___private_Lean_Meta_Tactic_Intro_0__Lean_Meta_introNImp_loop___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_Intro_0__Lean_Meta_introNImp_loop___redArg___closed__0;
static lean_once_cell_t l___private_Lean_Meta_Tactic_Intro_0__Lean_Meta_introNImp_loop___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_Intro_0__Lean_Meta_introNImp_loop___redArg___closed__1;
static const lean_closure_object l___private_Lean_Meta_Tactic_Intro_0__Lean_Meta_introNImp_loop___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Core_instMonadCoreM___lam__0___boxed, .m_arity = 5, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lean_Meta_Tactic_Intro_0__Lean_Meta_introNImp_loop___redArg___closed__2 = (const lean_object*)&l___private_Lean_Meta_Tactic_Intro_0__Lean_Meta_introNImp_loop___redArg___closed__2_value;
static const lean_closure_object l___private_Lean_Meta_Tactic_Intro_0__Lean_Meta_introNImp_loop___redArg___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Core_instMonadCoreM___lam__1___boxed, .m_arity = 7, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lean_Meta_Tactic_Intro_0__Lean_Meta_introNImp_loop___redArg___closed__3 = (const lean_object*)&l___private_Lean_Meta_Tactic_Intro_0__Lean_Meta_introNImp_loop___redArg___closed__3_value;
static const lean_closure_object l___private_Lean_Meta_Tactic_Intro_0__Lean_Meta_introNImp_loop___redArg___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Meta_instMonadMetaM___lam__0___boxed, .m_arity = 7, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lean_Meta_Tactic_Intro_0__Lean_Meta_introNImp_loop___redArg___closed__4 = (const lean_object*)&l___private_Lean_Meta_Tactic_Intro_0__Lean_Meta_introNImp_loop___redArg___closed__4_value;
static const lean_closure_object l___private_Lean_Meta_Tactic_Intro_0__Lean_Meta_introNImp_loop___redArg___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Meta_instMonadMetaM___lam__1___boxed, .m_arity = 9, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lean_Meta_Tactic_Intro_0__Lean_Meta_introNImp_loop___redArg___closed__5 = (const lean_object*)&l___private_Lean_Meta_Tactic_Intro_0__Lean_Meta_introNImp_loop___redArg___closed__5_value;
static const lean_closure_object l___private_Lean_Meta_Tactic_Intro_0__Lean_Meta_introNImp_loop___redArg___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*3, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_StateRefT_x27_lift___boxed, .m_arity = 6, .m_num_fixed = 3, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1))} };
static const lean_object* l___private_Lean_Meta_Tactic_Intro_0__Lean_Meta_introNImp_loop___redArg___closed__7 = (const lean_object*)&l___private_Lean_Meta_Tactic_Intro_0__Lean_Meta_introNImp_loop___redArg___closed__7_value;
static lean_once_cell_t l___private_Lean_Meta_Tactic_Intro_0__Lean_Meta_introNImp_loop___redArg___closed__8_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_Intro_0__Lean_Meta_introNImp_loop___redArg___closed__8;
static const lean_closure_object l___private_Lean_Meta_Tactic_Intro_0__Lean_Meta_introNImp_loop___redArg___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_ReaderT_instMonadLift___redArg___lam__0___boxed, .m_arity = 3, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lean_Meta_Tactic_Intro_0__Lean_Meta_introNImp_loop___redArg___closed__6 = (const lean_object*)&l___private_Lean_Meta_Tactic_Intro_0__Lean_Meta_introNImp_loop___redArg___closed__6_value;
static lean_once_cell_t l___private_Lean_Meta_Tactic_Intro_0__Lean_Meta_introNImp_loop___redArg___closed__9_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_Intro_0__Lean_Meta_introNImp_loop___redArg___closed__9;
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Intro_0__Lean_Meta_introNImp_loop___redArg___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Intro_0__Lean_Meta_introNImp_loop___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Intro_0__Lean_Meta_introNImp_loop___redArg___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Intro_0__Lean_Meta_introNImp_loop___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Intro_0__Lean_Meta_introNImp_loop(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Intro_0__Lean_Meta_introNImp_loop___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_array_object l___private_Lean_Meta_Tactic_Intro_0__Lean_Meta_introNImp___redArg___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l___private_Lean_Meta_Tactic_Intro_0__Lean_Meta_introNImp___redArg___lam__0___closed__0 = (const lean_object*)&l___private_Lean_Meta_Tactic_Intro_0__Lean_Meta_introNImp___redArg___lam__0___closed__0_value;
static const lean_closure_object l___private_Lean_Meta_Tactic_Intro_0__Lean_Meta_introNImp___redArg___lam__0___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Id_instMonad___lam__0, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lean_Meta_Tactic_Intro_0__Lean_Meta_introNImp___redArg___lam__0___closed__1 = (const lean_object*)&l___private_Lean_Meta_Tactic_Intro_0__Lean_Meta_introNImp___redArg___lam__0___closed__1_value;
static const lean_closure_object l___private_Lean_Meta_Tactic_Intro_0__Lean_Meta_introNImp___redArg___lam__0___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Id_instMonad___lam__1___boxed, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lean_Meta_Tactic_Intro_0__Lean_Meta_introNImp___redArg___lam__0___closed__2 = (const lean_object*)&l___private_Lean_Meta_Tactic_Intro_0__Lean_Meta_introNImp___redArg___lam__0___closed__2_value;
static const lean_closure_object l___private_Lean_Meta_Tactic_Intro_0__Lean_Meta_introNImp___redArg___lam__0___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Id_instMonad___lam__2___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lean_Meta_Tactic_Intro_0__Lean_Meta_introNImp___redArg___lam__0___closed__3 = (const lean_object*)&l___private_Lean_Meta_Tactic_Intro_0__Lean_Meta_introNImp___redArg___lam__0___closed__3_value;
static const lean_closure_object l___private_Lean_Meta_Tactic_Intro_0__Lean_Meta_introNImp___redArg___lam__0___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Id_instMonad___lam__3, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lean_Meta_Tactic_Intro_0__Lean_Meta_introNImp___redArg___lam__0___closed__4 = (const lean_object*)&l___private_Lean_Meta_Tactic_Intro_0__Lean_Meta_introNImp___redArg___lam__0___closed__4_value;
static const lean_closure_object l___private_Lean_Meta_Tactic_Intro_0__Lean_Meta_introNImp___redArg___lam__0___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Id_instMonad___lam__4___boxed, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lean_Meta_Tactic_Intro_0__Lean_Meta_introNImp___redArg___lam__0___closed__5 = (const lean_object*)&l___private_Lean_Meta_Tactic_Intro_0__Lean_Meta_introNImp___redArg___lam__0___closed__5_value;
static const lean_closure_object l___private_Lean_Meta_Tactic_Intro_0__Lean_Meta_introNImp___redArg___lam__0___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Id_instMonad___lam__5___boxed, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lean_Meta_Tactic_Intro_0__Lean_Meta_introNImp___redArg___lam__0___closed__6 = (const lean_object*)&l___private_Lean_Meta_Tactic_Intro_0__Lean_Meta_introNImp___redArg___lam__0___closed__6_value;
static const lean_closure_object l___private_Lean_Meta_Tactic_Intro_0__Lean_Meta_introNImp___redArg___lam__0___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Id_instMonad___lam__6, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lean_Meta_Tactic_Intro_0__Lean_Meta_introNImp___redArg___lam__0___closed__7 = (const lean_object*)&l___private_Lean_Meta_Tactic_Intro_0__Lean_Meta_introNImp___redArg___lam__0___closed__7_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Intro_0__Lean_Meta_introNImp___redArg___lam__0___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Intro_0__Lean_Meta_introNImp___redArg___lam__0___closed__1_value),((lean_object*)&l___private_Lean_Meta_Tactic_Intro_0__Lean_Meta_introNImp___redArg___lam__0___closed__2_value)}};
static const lean_object* l___private_Lean_Meta_Tactic_Intro_0__Lean_Meta_introNImp___redArg___lam__0___closed__8 = (const lean_object*)&l___private_Lean_Meta_Tactic_Intro_0__Lean_Meta_introNImp___redArg___lam__0___closed__8_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Intro_0__Lean_Meta_introNImp___redArg___lam__0___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*5 + 0, .m_other = 5, .m_tag = 0}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Intro_0__Lean_Meta_introNImp___redArg___lam__0___closed__8_value),((lean_object*)&l___private_Lean_Meta_Tactic_Intro_0__Lean_Meta_introNImp___redArg___lam__0___closed__3_value),((lean_object*)&l___private_Lean_Meta_Tactic_Intro_0__Lean_Meta_introNImp___redArg___lam__0___closed__4_value),((lean_object*)&l___private_Lean_Meta_Tactic_Intro_0__Lean_Meta_introNImp___redArg___lam__0___closed__5_value),((lean_object*)&l___private_Lean_Meta_Tactic_Intro_0__Lean_Meta_introNImp___redArg___lam__0___closed__6_value)}};
static const lean_object* l___private_Lean_Meta_Tactic_Intro_0__Lean_Meta_introNImp___redArg___lam__0___closed__9 = (const lean_object*)&l___private_Lean_Meta_Tactic_Intro_0__Lean_Meta_introNImp___redArg___lam__0___closed__9_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Intro_0__Lean_Meta_introNImp___redArg___lam__0___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Intro_0__Lean_Meta_introNImp___redArg___lam__0___closed__9_value),((lean_object*)&l___private_Lean_Meta_Tactic_Intro_0__Lean_Meta_introNImp___redArg___lam__0___closed__7_value)}};
static const lean_object* l___private_Lean_Meta_Tactic_Intro_0__Lean_Meta_introNImp___redArg___lam__0___closed__10 = (const lean_object*)&l___private_Lean_Meta_Tactic_Intro_0__Lean_Meta_introNImp___redArg___lam__0___closed__10_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Intro_0__Lean_Meta_introNImp___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Intro_0__Lean_Meta_introNImp___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l___private_Lean_Meta_Tactic_Intro_0__Lean_Meta_introNImp___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Expr_fvarId_x21___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lean_Meta_Tactic_Intro_0__Lean_Meta_introNImp___redArg___closed__0 = (const lean_object*)&l___private_Lean_Meta_Tactic_Intro_0__Lean_Meta_introNImp___redArg___closed__0_value;
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Intro_0__Lean_Meta_introNImp___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Intro_0__Lean_Meta_introNImp___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Intro_0__Lean_Meta_introNImp(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Intro_0__Lean_Meta_introNImp___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Option_register___at___00__private_Lean_Meta_Tactic_Intro_0__Lean_Meta_initFn_00___x40_Lean_Meta_Tactic_Intro_3089346791____hygCtx___hyg_4__spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Option_register___at___00__private_Lean_Meta_Tactic_Intro_0__Lean_Meta_initFn_00___x40_Lean_Meta_Tactic_Intro_3089346791____hygCtx___hyg_4__spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Meta_Tactic_Intro_0__Lean_Meta_initFn___closed__0_00___x40_Lean_Meta_Tactic_Intro_3089346791____hygCtx___hyg_4__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "tactic"};
static const lean_object* l___private_Lean_Meta_Tactic_Intro_0__Lean_Meta_initFn___closed__0_00___x40_Lean_Meta_Tactic_Intro_3089346791____hygCtx___hyg_4_ = (const lean_object*)&l___private_Lean_Meta_Tactic_Intro_0__Lean_Meta_initFn___closed__0_00___x40_Lean_Meta_Tactic_Intro_3089346791____hygCtx___hyg_4__value;
static const lean_string_object l___private_Lean_Meta_Tactic_Intro_0__Lean_Meta_initFn___closed__1_00___x40_Lean_Meta_Tactic_Intro_3089346791____hygCtx___hyg_4__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "hygienic"};
static const lean_object* l___private_Lean_Meta_Tactic_Intro_0__Lean_Meta_initFn___closed__1_00___x40_Lean_Meta_Tactic_Intro_3089346791____hygCtx___hyg_4_ = (const lean_object*)&l___private_Lean_Meta_Tactic_Intro_0__Lean_Meta_initFn___closed__1_00___x40_Lean_Meta_Tactic_Intro_3089346791____hygCtx___hyg_4__value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Intro_0__Lean_Meta_initFn___closed__2_00___x40_Lean_Meta_Tactic_Intro_3089346791____hygCtx___hyg_4__value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Intro_0__Lean_Meta_initFn___closed__0_00___x40_Lean_Meta_Tactic_Intro_3089346791____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(99, 76, 33, 121, 85, 143, 17, 224)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Intro_0__Lean_Meta_initFn___closed__2_00___x40_Lean_Meta_Tactic_Intro_3089346791____hygCtx___hyg_4__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Intro_0__Lean_Meta_initFn___closed__2_00___x40_Lean_Meta_Tactic_Intro_3089346791____hygCtx___hyg_4__value_aux_0),((lean_object*)&l___private_Lean_Meta_Tactic_Intro_0__Lean_Meta_initFn___closed__1_00___x40_Lean_Meta_Tactic_Intro_3089346791____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(106, 53, 183, 57, 182, 192, 14, 150)}};
static const lean_object* l___private_Lean_Meta_Tactic_Intro_0__Lean_Meta_initFn___closed__2_00___x40_Lean_Meta_Tactic_Intro_3089346791____hygCtx___hyg_4_ = (const lean_object*)&l___private_Lean_Meta_Tactic_Intro_0__Lean_Meta_initFn___closed__2_00___x40_Lean_Meta_Tactic_Intro_3089346791____hygCtx___hyg_4__value;
static const lean_string_object l___private_Lean_Meta_Tactic_Intro_0__Lean_Meta_initFn___closed__3_00___x40_Lean_Meta_Tactic_Intro_3089346791____hygCtx___hyg_4__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 31, .m_capacity = 31, .m_length = 30, .m_data = "make sure tactics are hygienic"};
static const lean_object* l___private_Lean_Meta_Tactic_Intro_0__Lean_Meta_initFn___closed__3_00___x40_Lean_Meta_Tactic_Intro_3089346791____hygCtx___hyg_4_ = (const lean_object*)&l___private_Lean_Meta_Tactic_Intro_0__Lean_Meta_initFn___closed__3_00___x40_Lean_Meta_Tactic_Intro_3089346791____hygCtx___hyg_4__value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Intro_0__Lean_Meta_initFn___closed__4_00___x40_Lean_Meta_Tactic_Intro_3089346791____hygCtx___hyg_4__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*3 + 0, .m_other = 3, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(1) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Intro_0__Lean_Meta_initFn___closed__3_00___x40_Lean_Meta_Tactic_Intro_3089346791____hygCtx___hyg_4__value),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l___private_Lean_Meta_Tactic_Intro_0__Lean_Meta_initFn___closed__4_00___x40_Lean_Meta_Tactic_Intro_3089346791____hygCtx___hyg_4_ = (const lean_object*)&l___private_Lean_Meta_Tactic_Intro_0__Lean_Meta_initFn___closed__4_00___x40_Lean_Meta_Tactic_Intro_3089346791____hygCtx___hyg_4__value;
static const lean_string_object l___private_Lean_Meta_Tactic_Intro_0__Lean_Meta_initFn___closed__5_00___x40_Lean_Meta_Tactic_Intro_3089346791____hygCtx___hyg_4__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Lean"};
static const lean_object* l___private_Lean_Meta_Tactic_Intro_0__Lean_Meta_initFn___closed__5_00___x40_Lean_Meta_Tactic_Intro_3089346791____hygCtx___hyg_4_ = (const lean_object*)&l___private_Lean_Meta_Tactic_Intro_0__Lean_Meta_initFn___closed__5_00___x40_Lean_Meta_Tactic_Intro_3089346791____hygCtx___hyg_4__value;
static const lean_string_object l___private_Lean_Meta_Tactic_Intro_0__Lean_Meta_initFn___closed__6_00___x40_Lean_Meta_Tactic_Intro_3089346791____hygCtx___hyg_4__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Meta"};
static const lean_object* l___private_Lean_Meta_Tactic_Intro_0__Lean_Meta_initFn___closed__6_00___x40_Lean_Meta_Tactic_Intro_3089346791____hygCtx___hyg_4_ = (const lean_object*)&l___private_Lean_Meta_Tactic_Intro_0__Lean_Meta_initFn___closed__6_00___x40_Lean_Meta_Tactic_Intro_3089346791____hygCtx___hyg_4__value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Intro_0__Lean_Meta_initFn___closed__7_00___x40_Lean_Meta_Tactic_Intro_3089346791____hygCtx___hyg_4__value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Intro_0__Lean_Meta_initFn___closed__5_00___x40_Lean_Meta_Tactic_Intro_3089346791____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Intro_0__Lean_Meta_initFn___closed__7_00___x40_Lean_Meta_Tactic_Intro_3089346791____hygCtx___hyg_4__value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Intro_0__Lean_Meta_initFn___closed__7_00___x40_Lean_Meta_Tactic_Intro_3089346791____hygCtx___hyg_4__value_aux_0),((lean_object*)&l___private_Lean_Meta_Tactic_Intro_0__Lean_Meta_initFn___closed__6_00___x40_Lean_Meta_Tactic_Intro_3089346791____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(194, 50, 106, 158, 41, 60, 103, 214)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Intro_0__Lean_Meta_initFn___closed__7_00___x40_Lean_Meta_Tactic_Intro_3089346791____hygCtx___hyg_4__value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Intro_0__Lean_Meta_initFn___closed__7_00___x40_Lean_Meta_Tactic_Intro_3089346791____hygCtx___hyg_4__value_aux_1),((lean_object*)&l___private_Lean_Meta_Tactic_Intro_0__Lean_Meta_initFn___closed__0_00___x40_Lean_Meta_Tactic_Intro_3089346791____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(6, 82, 89, 96, 183, 68, 254, 125)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Intro_0__Lean_Meta_initFn___closed__7_00___x40_Lean_Meta_Tactic_Intro_3089346791____hygCtx___hyg_4__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Intro_0__Lean_Meta_initFn___closed__7_00___x40_Lean_Meta_Tactic_Intro_3089346791____hygCtx___hyg_4__value_aux_2),((lean_object*)&l___private_Lean_Meta_Tactic_Intro_0__Lean_Meta_initFn___closed__1_00___x40_Lean_Meta_Tactic_Intro_3089346791____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(179, 184, 241, 48, 181, 222, 216, 48)}};
static const lean_object* l___private_Lean_Meta_Tactic_Intro_0__Lean_Meta_initFn___closed__7_00___x40_Lean_Meta_Tactic_Intro_3089346791____hygCtx___hyg_4_ = (const lean_object*)&l___private_Lean_Meta_Tactic_Intro_0__Lean_Meta_initFn___closed__7_00___x40_Lean_Meta_Tactic_Intro_3089346791____hygCtx___hyg_4__value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Intro_0__Lean_Meta_initFn_00___x40_Lean_Meta_Tactic_Intro_3089346791____hygCtx___hyg_4_();
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Intro_0__Lean_Meta_initFn_00___x40_Lean_Meta_Tactic_Intro_3089346791____hygCtx___hyg_4____boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_tactic_hygienic;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_mkFreshBinderNameForTacticCore___redArg(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_mkFreshBinderNameForTacticCore___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_mkFreshBinderNameForTacticCore(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_mkFreshBinderNameForTacticCore___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_Option_get___at___00Lean_Meta_mkFreshBinderNameForTactic_spec__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00Lean_Meta_mkFreshBinderNameForTactic_spec__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_mkFreshBinderNameForTactic___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_mkFreshBinderNameForTactic___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_mkFreshBinderNameForTactic(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_mkFreshBinderNameForTactic___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Meta_Tactic_Intro_0__Lean_Meta_mkAuxNameImp_mkAuxNameWithoutGivenName___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "a"};
static const lean_object* l___private_Lean_Meta_Tactic_Intro_0__Lean_Meta_mkAuxNameImp_mkAuxNameWithoutGivenName___redArg___closed__0 = (const lean_object*)&l___private_Lean_Meta_Tactic_Intro_0__Lean_Meta_mkAuxNameImp_mkAuxNameWithoutGivenName___redArg___closed__0_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Intro_0__Lean_Meta_mkAuxNameImp_mkAuxNameWithoutGivenName___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Intro_0__Lean_Meta_mkAuxNameImp_mkAuxNameWithoutGivenName___redArg___closed__0_value),LEAN_SCALAR_PTR_LITERAL(247, 80, 99, 121, 74, 33, 203, 108)}};
static const lean_object* l___private_Lean_Meta_Tactic_Intro_0__Lean_Meta_mkAuxNameImp_mkAuxNameWithoutGivenName___redArg___closed__1 = (const lean_object*)&l___private_Lean_Meta_Tactic_Intro_0__Lean_Meta_mkAuxNameImp_mkAuxNameWithoutGivenName___redArg___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Intro_0__Lean_Meta_mkAuxNameImp_mkAuxNameWithoutGivenName___redArg(uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Intro_0__Lean_Meta_mkAuxNameImp_mkAuxNameWithoutGivenName___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Intro_0__Lean_Meta_mkAuxNameImp_mkAuxNameWithoutGivenName(uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Intro_0__Lean_Meta_mkAuxNameImp_mkAuxNameWithoutGivenName___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Meta_Tactic_Intro_0__Lean_Meta_mkAuxNameImp___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "_"};
static const lean_object* l___private_Lean_Meta_Tactic_Intro_0__Lean_Meta_mkAuxNameImp___redArg___closed__0 = (const lean_object*)&l___private_Lean_Meta_Tactic_Intro_0__Lean_Meta_mkAuxNameImp___redArg___closed__0_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Intro_0__Lean_Meta_mkAuxNameImp___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Intro_0__Lean_Meta_mkAuxNameImp___redArg___closed__0_value),LEAN_SCALAR_PTR_LITERAL(168, 60, 211, 188, 58, 220, 100, 184)}};
static const lean_object* l___private_Lean_Meta_Tactic_Intro_0__Lean_Meta_mkAuxNameImp___redArg___closed__1 = (const lean_object*)&l___private_Lean_Meta_Tactic_Intro_0__Lean_Meta_mkAuxNameImp___redArg___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Intro_0__Lean_Meta_mkAuxNameImp___redArg(uint8_t, uint8_t, uint8_t, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Intro_0__Lean_Meta_mkAuxNameImp___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Intro_0__Lean_Meta_mkAuxNameImp(uint8_t, uint8_t, uint8_t, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Intro_0__Lean_Meta_mkAuxNameImp___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_withContext___at___00Lean_Meta_introNCore_spec__2___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00Lean_Meta_introNCore_spec__2___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_withContext___at___00Lean_Meta_introNCore_spec__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00Lean_Meta_introNCore_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_introNCore_spec__1(size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_introNCore_spec__1___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_instantiateMVars___at___00__private_Lean_Meta_Tactic_Intro_0__Lean_Meta_introNImp_loop___at___00Lean_Meta_introNCore_spec__0_spec__4___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00__private_Lean_Meta_Tactic_Intro_0__Lean_Meta_introNImp_loop___at___00Lean_Meta_introNCore_spec__0_spec__4___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_mkFreshId___at___00Lean_mkFreshFVarId___at___00__private_Lean_Meta_Tactic_Intro_0__Lean_Meta_introNImp_loop___at___00Lean_Meta_introNCore_spec__0_spec__3_spec__7___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkFreshId___at___00Lean_mkFreshFVarId___at___00__private_Lean_Meta_Tactic_Intro_0__Lean_Meta_introNImp_loop___at___00Lean_Meta_introNCore_spec__0_spec__3_spec__7___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_mkFreshFVarId___at___00__private_Lean_Meta_Tactic_Intro_0__Lean_Meta_introNImp_loop___at___00Lean_Meta_introNCore_spec__0_spec__3(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkFreshFVarId___at___00__private_Lean_Meta_Tactic_Intro_0__Lean_Meta_introNImp_loop___at___00Lean_Meta_introNCore_spec__0_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Basic_0__Lean_Meta_withNewLocalInstancesImpAux___at___00Lean_Meta_withNewLocalInstances___at___00__private_Lean_Meta_Tactic_Intro_0__Lean_Meta_introNImp_loop___at___00Lean_Meta_introNCore_spec__0_spec__1_spec__4___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Basic_0__Lean_Meta_withNewLocalInstancesImpAux___at___00Lean_Meta_withNewLocalInstances___at___00__private_Lean_Meta_Tactic_Intro_0__Lean_Meta_introNImp_loop___at___00Lean_Meta_introNCore_spec__0_spec__1_spec__4___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withNewLocalInstances___at___00__private_Lean_Meta_Tactic_Intro_0__Lean_Meta_introNImp_loop___at___00Lean_Meta_introNCore_spec__0_spec__1___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withNewLocalInstances___at___00__private_Lean_Meta_Tactic_Intro_0__Lean_Meta_introNImp_loop___at___00Lean_Meta_introNCore_spec__0_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withNewLocalInstances___at___00__private_Lean_Meta_Tactic_Intro_0__Lean_Meta_introNImp_loop___at___00Lean_Meta_introNCore_spec__0_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withNewLocalInstances___at___00__private_Lean_Meta_Tactic_Intro_0__Lean_Meta_introNImp_loop___at___00Lean_Meta_introNCore_spec__0_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Intro_0__Lean_Meta_introNImp_loop___at___00Lean_Meta_introNCore_spec__0_spec__0_spec__2_spec__6_spec__11_spec__12___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Intro_0__Lean_Meta_introNImp_loop___at___00Lean_Meta_introNCore_spec__0_spec__0_spec__2_spec__6_spec__11___redArg(lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Intro_0__Lean_Meta_introNImp_loop___at___00Lean_Meta_introNCore_spec__0_spec__0_spec__2_spec__6___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Intro_0__Lean_Meta_introNImp_loop___at___00Lean_Meta_introNCore_spec__0_spec__0_spec__2_spec__6___redArg___closed__0;
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Intro_0__Lean_Meta_introNImp_loop___at___00Lean_Meta_introNCore_spec__0_spec__0_spec__2_spec__6___redArg(lean_object*, size_t, size_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Intro_0__Lean_Meta_introNImp_loop___at___00Lean_Meta_introNCore_spec__0_spec__0_spec__2_spec__6_spec__12___redArg(size_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Intro_0__Lean_Meta_introNImp_loop___at___00Lean_Meta_introNCore_spec__0_spec__0_spec__2_spec__6_spec__12___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Intro_0__Lean_Meta_introNImp_loop___at___00Lean_Meta_introNCore_spec__0_spec__0_spec__2_spec__6___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Intro_0__Lean_Meta_introNImp_loop___at___00Lean_Meta_introNCore_spec__0_spec__0_spec__2___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Intro_0__Lean_Meta_introNImp_loop___at___00Lean_Meta_introNCore_spec__0_spec__0___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Intro_0__Lean_Meta_introNImp_loop___at___00Lean_Meta_introNCore_spec__0_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Intro_0__Lean_Meta_introNImp_loop___at___00Lean_Meta_introNCore_spec__0___lam__0(lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Intro_0__Lean_Meta_introNImp_loop___at___00Lean_Meta_introNCore_spec__0___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLCtx_x27___at___00__private_Lean_Meta_Tactic_Intro_0__Lean_Meta_introNImp_loop___at___00Lean_Meta_introNCore_spec__0_spec__2___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLCtx_x27___at___00__private_Lean_Meta_Tactic_Intro_0__Lean_Meta_introNImp_loop___at___00Lean_Meta_introNCore_spec__0_spec__2___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Intro_0__Lean_Meta_introNImp_loop___at___00Lean_Meta_introNCore_spec__0___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Intro_0__Lean_Meta_introNImp_loop___at___00Lean_Meta_introNCore_spec__0(uint8_t, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Intro_0__Lean_Meta_introNImp_loop___at___00Lean_Meta_introNCore_spec__0___lam__1(lean_object*, lean_object*, uint8_t, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Intro_0__Lean_Meta_introNImp_loop___at___00Lean_Meta_introNCore_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_introNCore___lam__0(lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_introNCore___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_array_object l_Lean_Meta_introNCore___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_Meta_introNCore___closed__0 = (const lean_object*)&l_Lean_Meta_introNCore___closed__0_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_introNCore(lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_introNCore___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLCtx_x27___at___00__private_Lean_Meta_Tactic_Intro_0__Lean_Meta_introNImp_loop___at___00Lean_Meta_introNCore_spec__0_spec__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLCtx_x27___at___00__private_Lean_Meta_Tactic_Intro_0__Lean_Meta_introNImp_loop___at___00Lean_Meta_introNCore_spec__0_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_instantiateMVars___at___00__private_Lean_Meta_Tactic_Intro_0__Lean_Meta_introNImp_loop___at___00Lean_Meta_introNCore_spec__0_spec__4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00__private_Lean_Meta_Tactic_Intro_0__Lean_Meta_introNImp_loop___at___00Lean_Meta_introNCore_spec__0_spec__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Intro_0__Lean_Meta_introNImp_loop___at___00Lean_Meta_introNCore_spec__0_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Intro_0__Lean_Meta_introNImp_loop___at___00Lean_Meta_introNCore_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Basic_0__Lean_Meta_withNewLocalInstancesImpAux___at___00Lean_Meta_withNewLocalInstances___at___00__private_Lean_Meta_Tactic_Intro_0__Lean_Meta_introNImp_loop___at___00Lean_Meta_introNCore_spec__0_spec__1_spec__4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Basic_0__Lean_Meta_withNewLocalInstancesImpAux___at___00Lean_Meta_withNewLocalInstances___at___00__private_Lean_Meta_Tactic_Intro_0__Lean_Meta_introNImp_loop___at___00Lean_Meta_introNCore_spec__0_spec__1_spec__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_mkFreshId___at___00Lean_mkFreshFVarId___at___00__private_Lean_Meta_Tactic_Intro_0__Lean_Meta_introNImp_loop___at___00Lean_Meta_introNCore_spec__0_spec__3_spec__7(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkFreshId___at___00Lean_mkFreshFVarId___at___00__private_Lean_Meta_Tactic_Intro_0__Lean_Meta_introNImp_loop___at___00Lean_Meta_introNCore_spec__0_spec__3_spec__7___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Intro_0__Lean_Meta_introNImp_loop___at___00Lean_Meta_introNCore_spec__0_spec__0_spec__2(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Intro_0__Lean_Meta_introNImp_loop___at___00Lean_Meta_introNCore_spec__0_spec__0_spec__2_spec__6(lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Intro_0__Lean_Meta_introNImp_loop___at___00Lean_Meta_introNCore_spec__0_spec__0_spec__2_spec__6___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Intro_0__Lean_Meta_introNImp_loop___at___00Lean_Meta_introNCore_spec__0_spec__0_spec__2_spec__6_spec__11(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Intro_0__Lean_Meta_introNImp_loop___at___00Lean_Meta_introNCore_spec__0_spec__0_spec__2_spec__6_spec__12(lean_object*, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Intro_0__Lean_Meta_introNImp_loop___at___00Lean_Meta_introNCore_spec__0_spec__0_spec__2_spec__6_spec__12___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Intro_0__Lean_Meta_introNImp_loop___at___00Lean_Meta_introNCore_spec__0_spec__0_spec__2_spec__6_spec__11_spec__12(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_introN(lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_introN___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_introNP(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_introNP___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_intro(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_intro___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_intro1Core(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_intro1Core___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_intro1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_intro1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_intro1P(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_intro1P___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_MVarId_intro1___00spec__0_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_MVarId_intro1___00spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_MVarId_intro1___00spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_MVarId_intro1___00spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_MVarId_intro1___00__lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 30, .m_capacity = 30, .m_length = 29, .m_data = "intro1_: expected arrow type\n"};
static const lean_object* l_Lean_MVarId_intro1___00__lam__0___closed__0 = (const lean_object*)&l_Lean_MVarId_intro1___00__lam__0___closed__0_value;
static lean_once_cell_t l_Lean_MVarId_intro1___00__lam__0___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_MVarId_intro1___00__lam__0___closed__1;
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_intro1___00__lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_intro1___00__lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_intro1__(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_intro1___00__boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_MVarId_intro1___00spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_MVarId_intro1___00spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_getIntrosSize(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_getIntrosSize___boxed(lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_intros(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_intros___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Intro_0__Lean_Meta_introNImp_loop___redArg___lam__0(lean_object* v_mvarId_1_, lean_object* v_type_2_, lean_object* v_fvars_3_, uint8_t v_isZero_4_, lean_object* v___x_5_, lean_object* v___y_6_, lean_object* v___y_7_, lean_object* v___y_8_, lean_object* v___y_9_){
_start:
{
lean_object* v___y_11_; uint8_t v___y_12_; 
lean_inc(v_mvarId_1_);
{
struct lean_results_1 _res = l_Lean_MVarId_getTag(v_mvarId_1_, v___y_6_, v___y_7_, v___y_8_, v___y_9_);
v___y_11_ = _res.v0;
v___y_12_ = _res.v1;
}
if (v___y_12_ == 0)
{
lean_object* v___x_13_; lean_object* v___y_14_; uint8_t v___y_15_; 
v___x_13_ = l_Lean_Expr_headBeta(v_type_2_);
{
struct lean_results_1 _res = l_Lean_Meta_mkFreshExprSyntheticOpaqueMVar(v___x_13_, v___y_11_, v___y_6_, v___y_7_, v___y_8_, v___y_9_);
v___y_14_ = _res.v0;
v___y_15_ = _res.v1;
}
if (v___y_15_ == 0)
{
uint8_t v___x_16_; uint8_t v___x_17_; lean_object* v___y_18_; uint8_t v___y_19_; 
v___x_16_ = 0;
v___x_17_ = 1;
lean_inc(v___y_14_);
{
struct lean_results_1 _res = l_Lean_Meta_mkLambdaFVars(v_fvars_3_, v___y_14_, v___x_16_, v_isZero_4_, v___x_16_, v_isZero_4_, v___x_17_, v___y_6_, v___y_7_, v___y_8_, v___y_9_);
v___y_18_ = _res.v0;
v___y_19_ = _res.v1;
}
if (v___y_19_ == 0)
{
lean_object* v___x_1187__overap_20_; lean_object* v___x_21_; 
v___x_1187__overap_20_ = l_Lean_MVarId_assign___redArg(v___x_5_, v_mvarId_1_, v___y_18_);
v___x_21_ = lean_apply_5(v___x_1187__overap_20_, v___y_6_, v___y_7_, v___y_8_, v___y_9_, lean_box(0));
if (lean_obj_tag(v___x_21_) == 0)
{
lean_object* v___x_22_; lean_object* v___x_23_; uint8_t v_tag_24_; 
lean_dec_ref_known(v___x_21_, 1);
v___x_22_ = l_Lean_Expr_mvarId_x21(v___y_14_);
lean_dec(v___y_14_);
v___x_23_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_23_, 0, v_fvars_3_);
lean_ctor_set(v___x_23_, 1, v___x_22_);
v_tag_24_ = 0;
struct lean_results_1 _res = {v___x_23_, v_tag_24_};
return _res;
}
else
{
lean_object* v_a_25_; uint8_t v_tag_26_; 
lean_dec(v___y_14_);
lean_dec_ref(v_fvars_3_);
v_a_25_ = lean_ctor_get(v___x_21_, 0);
lean_inc(v_a_25_);
lean_dec_ref_known(v___x_21_, 1);
v_tag_26_ = 1;
struct lean_results_1 _res = {v_a_25_, v_tag_26_};
return _res;
}
}
else
{
uint8_t v_tag_27_; 
lean_dec(v___y_14_);
lean_dec(v___y_9_);
lean_dec_ref(v___y_8_);
lean_dec(v___y_7_);
lean_dec_ref(v___y_6_);
lean_dec_ref(v___x_5_);
lean_dec_ref(v_fvars_3_);
lean_dec(v_mvarId_1_);
v_tag_27_ = 1;
struct lean_results_1 _res = {v___y_18_, v_tag_27_};
return _res;
}
}
else
{
uint8_t v_tag_28_; 
lean_dec(v___y_9_);
lean_dec_ref(v___y_8_);
lean_dec(v___y_7_);
lean_dec_ref(v___y_6_);
lean_dec_ref(v___x_5_);
lean_dec_ref(v_fvars_3_);
lean_dec(v_mvarId_1_);
v_tag_28_ = 1;
struct lean_results_1 _res = {v___y_14_, v_tag_28_};
return _res;
}
}
else
{
uint8_t v_tag_29_; 
lean_dec(v___y_9_);
lean_dec_ref(v___y_8_);
lean_dec(v___y_7_);
lean_dec_ref(v___y_6_);
lean_dec_ref(v___x_5_);
lean_dec_ref(v_fvars_3_);
lean_dec(v_mvarId_1_);
v_tag_29_ = 1;
struct lean_results_1 _res = {v___y_11_, v_tag_29_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Intro_0__Lean_Meta_introNImp_loop___redArg___lam__0___boxed(lean_object* v_mvarId_30_, lean_object* v_type_31_, lean_object* v_fvars_32_, lean_object* v_isZero_33_, lean_object* v___x_34_, lean_object* v___y_35_, lean_object* v___y_36_, lean_object* v___y_37_, lean_object* v___y_38_, lean_object* v___y_39_){
_start:
{
uint8_t v_isZero_boxed_40_; lean_object* v_res_41_; 
v_isZero_boxed_40_ = lean_unbox(v_isZero_33_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Intro_0__Lean_Meta_introNImp_loop___redArg___lam__0(v_mvarId_30_, v_type_31_, v_fvars_32_, v_isZero_boxed_40_, v___x_34_, v___y_35_, v___y_36_, v___y_37_, v___y_38_);
v_res_41_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_41_, 0, _res.v0);
}
lean_dec_ref(v_type_31_);
return v_res_41_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Intro_0__Lean_Meta_introNImp_loop___redArg___lam__1___closed__3(void){
_start:
{
lean_object* v___x_46_; lean_object* v___x_47_; 
v___x_46_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Intro_0__Lean_Meta_introNImp_loop___redArg___lam__1___closed__2));
v___x_47_ = l_Lean_stringToMessageData(v___x_46_);
return v___x_47_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Intro_0__Lean_Meta_introNImp_loop___redArg___lam__1___closed__4(void){
_start:
{
lean_object* v___x_48_; lean_object* v___x_49_; 
v___x_48_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Intro_0__Lean_Meta_introNImp_loop___redArg___lam__1___closed__3, &l___private_Lean_Meta_Tactic_Intro_0__Lean_Meta_introNImp_loop___redArg___lam__1___closed__3_once, _init_l___private_Lean_Meta_Tactic_Intro_0__Lean_Meta_introNImp_loop___redArg___lam__1___closed__3);
v___x_49_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_49_, 0, v___x_48_);
return v___x_49_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Intro_0__Lean_Meta_introNImp_loop___redArg___closed__0(void){
_start:
{
lean_object* v___x_50_; 
v___x_50_ = l_instMonadEIO___redArg();
return v___x_50_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Intro_0__Lean_Meta_introNImp_loop___redArg___closed__1(void){
_start:
{
lean_object* v___x_51_; lean_object* v___x_52_; 
v___x_51_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Intro_0__Lean_Meta_introNImp_loop___redArg___closed__0, &l___private_Lean_Meta_Tactic_Intro_0__Lean_Meta_introNImp_loop___redArg___closed__0_once, _init_l___private_Lean_Meta_Tactic_Intro_0__Lean_Meta_introNImp_loop___redArg___closed__0);
v___x_52_ = l_StateRefT_x27_instMonad___redArg(v___x_51_);
return v___x_52_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Intro_0__Lean_Meta_introNImp_loop___redArg___closed__8(void){
_start:
{
lean_object* v___x_58_; lean_object* v___x_59_; lean_object* v___x_60_; 
v___x_58_ = l_Lean_Core_instMonadNameGeneratorCoreM;
v___x_59_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Intro_0__Lean_Meta_introNImp_loop___redArg___closed__7));
v___x_60_ = l_Lean_monadNameGeneratorLift___redArg(v___x_59_, v___x_58_);
return v___x_60_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Intro_0__Lean_Meta_introNImp_loop___redArg___closed__9(void){
_start:
{
lean_object* v___x_62_; lean_object* v___f_63_; lean_object* v___x_64_; 
v___x_62_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Intro_0__Lean_Meta_introNImp_loop___redArg___closed__8, &l___private_Lean_Meta_Tactic_Intro_0__Lean_Meta_introNImp_loop___redArg___closed__8_once, _init_l___private_Lean_Meta_Tactic_Intro_0__Lean_Meta_introNImp_loop___redArg___closed__8);
v___f_63_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Intro_0__Lean_Meta_introNImp_loop___redArg___closed__6));
v___x_64_ = l_Lean_monadNameGeneratorLift___redArg(v___f_63_, v___x_62_);
return v___x_64_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Intro_0__Lean_Meta_introNImp_loop___redArg___lam__1___boxed(lean_object* v___x_65_, lean_object* v___x_66_, lean_object* v_type_67_, lean_object* v_n_68_, lean_object* v_mvarId_69_, lean_object* v_mkName_70_, lean_object* v_lctx_71_, lean_object* v_fvars_72_, lean_object* v___x_73_, lean_object* v_s_74_, lean_object* v___y_75_, lean_object* v___y_76_, lean_object* v___y_77_, lean_object* v___y_78_, lean_object* v___y_79_){
_start:
{
lean_object* v_res_80_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Intro_0__Lean_Meta_introNImp_loop___redArg___lam__1(v___x_65_, v___x_66_, v_type_67_, v_n_68_, v_mvarId_69_, v_mkName_70_, v_lctx_71_, v_fvars_72_, v___x_73_, v_s_74_, v___y_75_, v___y_76_, v___y_77_, v___y_78_);
v_res_80_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_80_, 0, _res.v0);
}
lean_dec(v_n_68_);
return v_res_80_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Intro_0__Lean_Meta_introNImp_loop___redArg(lean_object* v_mvarId_81_, lean_object* v_mkName_82_, lean_object* v_i_83_, lean_object* v_lctx_84_, lean_object* v_fvars_85_, lean_object* v_j_86_, lean_object* v_s_87_, lean_object* v_type_88_, lean_object* v_a_89_, lean_object* v_a_90_, lean_object* v_a_91_, lean_object* v_a_92_){
_start:
{
lean_object* v___x_94_; lean_object* v_toApplicative_95_; lean_object* v_toFunctor_96_; lean_object* v_toSeq_97_; lean_object* v_toSeqLeft_98_; lean_object* v_toSeqRight_99_; lean_object* v___f_100_; lean_object* v___f_101_; lean_object* v___f_102_; lean_object* v___f_103_; lean_object* v___x_104_; lean_object* v___f_105_; lean_object* v___f_106_; lean_object* v___f_107_; lean_object* v___x_108_; lean_object* v___x_109_; lean_object* v___x_110_; lean_object* v___x_111_; lean_object* v___x_112_; lean_object* v_toApplicative_113_; lean_object* v_toFunctor_114_; lean_object* v_toSeq_115_; lean_object* v_toSeqLeft_116_; lean_object* v_toSeqRight_117_; lean_object* v___f_118_; lean_object* v___f_119_; lean_object* v___x_120_; lean_object* v___f_121_; lean_object* v___f_122_; lean_object* v___f_123_; lean_object* v___x_124_; lean_object* v___x_125_; lean_object* v___x_126_; lean_object* v_toApplicative_127_; lean_object* v___x_129_; uint8_t v_isShared_130_; uint8_t v_isSharedCheck_226_; 
v___x_94_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Intro_0__Lean_Meta_introNImp_loop___redArg___closed__1, &l___private_Lean_Meta_Tactic_Intro_0__Lean_Meta_introNImp_loop___redArg___closed__1_once, _init_l___private_Lean_Meta_Tactic_Intro_0__Lean_Meta_introNImp_loop___redArg___closed__1);
v_toApplicative_95_ = lean_ctor_get(v___x_94_, 0);
v_toFunctor_96_ = lean_ctor_get(v_toApplicative_95_, 0);
v_toSeq_97_ = lean_ctor_get(v_toApplicative_95_, 2);
v_toSeqLeft_98_ = lean_ctor_get(v_toApplicative_95_, 3);
v_toSeqRight_99_ = lean_ctor_get(v_toApplicative_95_, 4);
v___f_100_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Intro_0__Lean_Meta_introNImp_loop___redArg___closed__2));
v___f_101_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Intro_0__Lean_Meta_introNImp_loop___redArg___closed__3));
lean_inc_ref_n(v_toFunctor_96_, 2);
v___f_102_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__0), 6, 1);
lean_closure_set(v___f_102_, 0, v_toFunctor_96_);
v___f_103_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_103_, 0, v_toFunctor_96_);
v___x_104_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_104_, 0, v___f_102_);
lean_ctor_set(v___x_104_, 1, v___f_103_);
lean_inc(v_toSeqRight_99_);
v___f_105_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_105_, 0, v_toSeqRight_99_);
lean_inc(v_toSeqLeft_98_);
v___f_106_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__3), 6, 1);
lean_closure_set(v___f_106_, 0, v_toSeqLeft_98_);
lean_inc(v_toSeq_97_);
v___f_107_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__4), 6, 1);
lean_closure_set(v___f_107_, 0, v_toSeq_97_);
v___x_108_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_108_, 0, v___x_104_);
lean_ctor_set(v___x_108_, 1, v___f_100_);
lean_ctor_set(v___x_108_, 2, v___f_107_);
lean_ctor_set(v___x_108_, 3, v___f_106_);
lean_ctor_set(v___x_108_, 4, v___f_105_);
v___x_109_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_109_, 0, v___x_108_);
lean_ctor_set(v___x_109_, 1, v___f_101_);
v___x_110_ = l_StateRefT_x27_instMonad___redArg(v___x_109_);
v___x_111_ = lean_alloc_closure((void*)(l_ReaderT_pure___boxed), 6, 3);
lean_closure_set(v___x_111_, 0, lean_box(0));
lean_closure_set(v___x_111_, 1, lean_box(0));
lean_closure_set(v___x_111_, 2, v___x_110_);
v___x_112_ = l_instMonadControlTOfPure___redArg(v___x_111_);
v_toApplicative_113_ = lean_ctor_get(v___x_94_, 0);
v_toFunctor_114_ = lean_ctor_get(v_toApplicative_113_, 0);
v_toSeq_115_ = lean_ctor_get(v_toApplicative_113_, 2);
v_toSeqLeft_116_ = lean_ctor_get(v_toApplicative_113_, 3);
v_toSeqRight_117_ = lean_ctor_get(v_toApplicative_113_, 4);
lean_inc_ref_n(v_toFunctor_114_, 2);
v___f_118_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__0), 6, 1);
lean_closure_set(v___f_118_, 0, v_toFunctor_114_);
v___f_119_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_119_, 0, v_toFunctor_114_);
v___x_120_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_120_, 0, v___f_118_);
lean_ctor_set(v___x_120_, 1, v___f_119_);
lean_inc(v_toSeqRight_117_);
v___f_121_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_121_, 0, v_toSeqRight_117_);
lean_inc(v_toSeqLeft_116_);
v___f_122_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__3), 6, 1);
lean_closure_set(v___f_122_, 0, v_toSeqLeft_116_);
lean_inc(v_toSeq_115_);
v___f_123_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__4), 6, 1);
lean_closure_set(v___f_123_, 0, v_toSeq_115_);
v___x_124_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_124_, 0, v___x_120_);
lean_ctor_set(v___x_124_, 1, v___f_100_);
lean_ctor_set(v___x_124_, 2, v___f_123_);
lean_ctor_set(v___x_124_, 3, v___f_122_);
lean_ctor_set(v___x_124_, 4, v___f_121_);
v___x_125_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_125_, 0, v___x_124_);
lean_ctor_set(v___x_125_, 1, v___f_101_);
v___x_126_ = l_StateRefT_x27_instMonad___redArg(v___x_125_);
v_toApplicative_127_ = lean_ctor_get(v___x_126_, 0);
v_isSharedCheck_226_ = !lean_is_exclusive(v___x_126_);
if (v_isSharedCheck_226_ == 0)
{
lean_object* v_unused_227_; 
v_unused_227_ = lean_ctor_get(v___x_126_, 1);
lean_dec(v_unused_227_);
v___x_129_ = v___x_126_;
v_isShared_130_ = v_isSharedCheck_226_;
goto v_resetjp_128_;
}
else
{
lean_inc(v_toApplicative_127_);
lean_dec(v___x_126_);
v___x_129_ = lean_box(0);
v_isShared_130_ = v_isSharedCheck_226_;
goto v_resetjp_128_;
}
v_resetjp_128_:
{
lean_object* v_toFunctor_131_; lean_object* v_toSeq_132_; lean_object* v_toSeqLeft_133_; lean_object* v_toSeqRight_134_; lean_object* v___x_136_; uint8_t v_isShared_137_; uint8_t v_isSharedCheck_224_; 
v_toFunctor_131_ = lean_ctor_get(v_toApplicative_127_, 0);
v_toSeq_132_ = lean_ctor_get(v_toApplicative_127_, 2);
v_toSeqLeft_133_ = lean_ctor_get(v_toApplicative_127_, 3);
v_toSeqRight_134_ = lean_ctor_get(v_toApplicative_127_, 4);
v_isSharedCheck_224_ = !lean_is_exclusive(v_toApplicative_127_);
if (v_isSharedCheck_224_ == 0)
{
lean_object* v_unused_225_; 
v_unused_225_ = lean_ctor_get(v_toApplicative_127_, 1);
lean_dec(v_unused_225_);
v___x_136_ = v_toApplicative_127_;
v_isShared_137_ = v_isSharedCheck_224_;
goto v_resetjp_135_;
}
else
{
lean_inc(v_toSeqRight_134_);
lean_inc(v_toSeqLeft_133_);
lean_inc(v_toSeq_132_);
lean_inc(v_toFunctor_131_);
lean_dec(v_toApplicative_127_);
v___x_136_ = lean_box(0);
v_isShared_137_ = v_isSharedCheck_224_;
goto v_resetjp_135_;
}
v_resetjp_135_:
{
lean_object* v___f_138_; lean_object* v___f_139_; lean_object* v___f_140_; lean_object* v___f_141_; lean_object* v___x_142_; lean_object* v___f_143_; lean_object* v___f_144_; lean_object* v___f_145_; lean_object* v___x_147_; 
v___f_138_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Intro_0__Lean_Meta_introNImp_loop___redArg___closed__4));
v___f_139_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Intro_0__Lean_Meta_introNImp_loop___redArg___closed__5));
lean_inc_ref(v_toFunctor_131_);
v___f_140_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__0), 6, 1);
lean_closure_set(v___f_140_, 0, v_toFunctor_131_);
v___f_141_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_141_, 0, v_toFunctor_131_);
v___x_142_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_142_, 0, v___f_140_);
lean_ctor_set(v___x_142_, 1, v___f_141_);
v___f_143_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_143_, 0, v_toSeqRight_134_);
v___f_144_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__3), 6, 1);
lean_closure_set(v___f_144_, 0, v_toSeqLeft_133_);
v___f_145_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__4), 6, 1);
lean_closure_set(v___f_145_, 0, v_toSeq_132_);
if (v_isShared_137_ == 0)
{
lean_ctor_set(v___x_136_, 4, v___f_143_);
lean_ctor_set(v___x_136_, 3, v___f_144_);
lean_ctor_set(v___x_136_, 2, v___f_145_);
lean_ctor_set(v___x_136_, 1, v___f_138_);
lean_ctor_set(v___x_136_, 0, v___x_142_);
v___x_147_ = v___x_136_;
goto v_reusejp_146_;
}
else
{
lean_object* v_reuseFailAlloc_223_; 
v_reuseFailAlloc_223_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_223_, 0, v___x_142_);
lean_ctor_set(v_reuseFailAlloc_223_, 1, v___f_138_);
lean_ctor_set(v_reuseFailAlloc_223_, 2, v___f_145_);
lean_ctor_set(v_reuseFailAlloc_223_, 3, v___f_144_);
lean_ctor_set(v_reuseFailAlloc_223_, 4, v___f_143_);
v___x_147_ = v_reuseFailAlloc_223_;
goto v_reusejp_146_;
}
v_reusejp_146_:
{
lean_object* v___x_149_; 
if (v_isShared_130_ == 0)
{
lean_ctor_set(v___x_129_, 1, v___f_139_);
lean_ctor_set(v___x_129_, 0, v___x_147_);
v___x_149_ = v___x_129_;
goto v_reusejp_148_;
}
else
{
lean_object* v_reuseFailAlloc_222_; 
v_reuseFailAlloc_222_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_222_, 0, v___x_147_);
lean_ctor_set(v_reuseFailAlloc_222_, 1, v___f_139_);
v___x_149_ = v_reuseFailAlloc_222_;
goto v_reusejp_148_;
}
v_reusejp_148_:
{
lean_object* v___x_150_; lean_object* v___x_151_; lean_object* v_zero_152_; uint8_t v_isZero_153_; 
v___x_150_ = l_Lean_Meta_instMonadMCtxMetaM;
v___x_151_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Intro_0__Lean_Meta_introNImp_loop___redArg___closed__9, &l___private_Lean_Meta_Tactic_Intro_0__Lean_Meta_introNImp_loop___redArg___closed__9_once, _init_l___private_Lean_Meta_Tactic_Intro_0__Lean_Meta_introNImp_loop___redArg___closed__9);
v_zero_152_ = lean_unsigned_to_nat(0u);
v_isZero_153_ = lean_nat_dec_eq(v_i_83_, v_zero_152_);
if (v_isZero_153_ == 1)
{
lean_object* v___x_154_; lean_object* v_type_155_; lean_object* v___x_156_; lean_object* v___f_157_; lean_object* v___x_158_; lean_object* v___x_1156__overap_159_; lean_object* v___x_160_; 
lean_dec(v_s_87_);
lean_dec(v_i_83_);
lean_dec_ref(v_mkName_82_);
v___x_154_ = lean_array_get_size(v_fvars_85_);
v_type_155_ = lean_expr_instantiate_rev_range(v_type_88_, v_j_86_, v___x_154_, v_fvars_85_);
lean_dec_ref(v_type_88_);
v___x_156_ = lean_box(v_isZero_153_);
lean_inc_ref(v_fvars_85_);
v___f_157_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Tactic_Intro_0__Lean_Meta_introNImp_loop___redArg___lam__0___boxed), 10, 5);
lean_closure_set(v___f_157_, 0, v_mvarId_81_);
lean_closure_set(v___f_157_, 1, v_type_155_);
lean_closure_set(v___f_157_, 2, v_fvars_85_);
lean_closure_set(v___f_157_, 3, v___x_156_);
lean_closure_set(v___f_157_, 4, v___x_150_);
lean_inc_ref(v___x_149_);
lean_inc_ref(v___x_112_);
v___x_158_ = l_Lean_Meta_withNewLocalInstances___redArg(v___x_112_, v___x_149_, v_fvars_85_, v_j_86_, v___f_157_);
v___x_1156__overap_159_ = l_Lean_Meta_withLCtx_x27___redArg(v___x_112_, v___x_149_, v_lctx_84_, v___x_158_);
lean_inc(v_a_92_);
lean_inc_ref(v_a_91_);
lean_inc(v_a_90_);
lean_inc_ref(v_a_89_);
v___x_160_ = lean_apply_5(v___x_1156__overap_159_, v_a_89_, v_a_90_, v_a_91_, v_a_92_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_160_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_160_);
lean_dec_ref(v___x_160_);
return _res;
}
else
{
lean_object* v_one_161_; lean_object* v_n_162_; 
v_one_161_ = lean_unsigned_to_nat(1u);
v_n_162_ = lean_nat_sub(v_i_83_, v_one_161_);
lean_dec(v_i_83_);
switch(lean_ptr_tag(v_type_88_))
{
case 8:
{
lean_object* v_declName_163_; lean_object* v_type_164_; lean_object* v_value_165_; lean_object* v_body_166_; lean_object* v___x_167_; lean_object* v_type_168_; lean_object* v_type_169_; lean_object* v_val_170_; lean_object* v___x_1158__overap_171_; lean_object* v___x_172_; 
lean_dec_ref(v___x_112_);
v_declName_163_ = lean_ctor_get(v_type_88_, 0);
lean_inc(v_declName_163_);
v_type_164_ = lean_ctor_get(v_type_88_, 1);
lean_inc_ref(v_type_164_);
v_value_165_ = lean_ctor_get(v_type_88_, 2);
lean_inc_ref(v_value_165_);
v_body_166_ = lean_ctor_get(v_type_88_, 3);
lean_inc_ref(v_body_166_);
lean_dec_ref_known(v_type_88_, 4);
v___x_167_ = lean_array_get_size(v_fvars_85_);
v_type_168_ = lean_expr_instantiate_rev_range(v_type_164_, v_j_86_, v___x_167_, v_fvars_85_);
lean_dec_ref(v_type_164_);
v_type_169_ = l_Lean_Expr_headBeta(v_type_168_);
lean_dec_ref(v_type_168_);
v_val_170_ = lean_expr_instantiate_rev_range(v_value_165_, v_j_86_, v___x_167_, v_fvars_85_);
lean_dec_ref(v_value_165_);
v___x_1158__overap_171_ = l_Lean_mkFreshFVarId___redArg(v___x_149_, v___x_151_);
lean_inc(v_a_92_);
lean_inc_ref(v_a_91_);
lean_inc(v_a_90_);
lean_inc_ref(v_a_89_);
v___x_172_ = lean_apply_5(v___x_1158__overap_171_, v_a_89_, v_a_90_, v_a_91_, v_a_92_, lean_box(0));
if (lean_obj_tag(v___x_172_) == 0)
{
lean_object* v_a_173_; uint8_t v___x_174_; lean_object* v___x_175_; lean_object* v___x_176_; 
v_a_173_ = lean_ctor_get(v___x_172_, 0);
lean_inc(v_a_173_);
lean_dec_ref_known(v___x_172_, 1);
v___x_174_ = 1;
v___x_175_ = lean_box(v___x_174_);
lean_inc_ref(v_mkName_82_);
lean_inc(v_a_92_);
lean_inc_ref(v_a_91_);
lean_inc(v_a_90_);
lean_inc_ref(v_a_89_);
lean_inc_ref(v_lctx_84_);
v___x_176_ = lean_apply_9(v_mkName_82_, v_lctx_84_, v_declName_163_, v___x_175_, v_s_87_, v_a_89_, v_a_90_, v_a_91_, v_a_92_, lean_box(0));
if (lean_ptr_tag(v___x_176_) == 0)
{
lean_object* v_a_177_; lean_object* v_fst_178_; lean_object* v_snd_179_; uint8_t v___x_180_; lean_object* v___x_181_; lean_object* v___x_182_; lean_object* v___x_183_; 
v_a_177_ = lean_ctor_get(v___x_176_, 0);
lean_inc(v_a_177_);
lean_dec_ref_known(v___x_176_, 1);
v_fst_178_ = lean_ctor_get(v_a_177_, 0);
lean_inc(v_fst_178_);
v_snd_179_ = lean_ctor_get(v_a_177_, 1);
lean_inc(v_snd_179_);
lean_dec(v_a_177_);
v___x_180_ = 0;
lean_inc(v_a_173_);
v___x_181_ = l_Lean_LocalContext_mkLetDecl(v_lctx_84_, v_a_173_, v_fst_178_, v_type_169_, v_val_170_, v_isZero_153_, v___x_180_);
v___x_182_ = l_Lean_mkFVar(v_a_173_);
v___x_183_ = lean_array_push(v_fvars_85_, v___x_182_);
v_i_83_ = v_n_162_;
v_lctx_84_ = v___x_181_;
v_fvars_85_ = v___x_183_;
v_s_87_ = v_snd_179_;
v_type_88_ = v_body_166_;
goto _start;
}
else
{
lean_object* v_a_186_; uint8_t v_tag_187_; 
lean_dec(v_a_173_);
lean_dec_ref(v_val_170_);
lean_dec_ref(v_type_169_);
lean_dec_ref(v_body_166_);
lean_dec(v_n_162_);
lean_dec(v_j_86_);
lean_dec_ref(v_fvars_85_);
lean_dec_ref(v_lctx_84_);
lean_dec_ref(v_mkName_82_);
lean_dec(v_mvarId_81_);
v_a_186_ = lean_ctor_get(v___x_176_, 0);
lean_inc(v_a_186_);
lean_dec_ref_known(v___x_176_, 1);
v_tag_187_ = 1;
struct lean_results_1 _res = {v_a_186_, v_tag_187_};
return _res;
}
}
else
{
lean_object* v_a_188_; uint8_t v_tag_189_; 
lean_dec_ref(v_val_170_);
lean_dec_ref(v_type_169_);
lean_dec_ref(v_body_166_);
lean_dec(v_declName_163_);
lean_dec(v_n_162_);
lean_dec(v_s_87_);
lean_dec(v_j_86_);
lean_dec_ref(v_fvars_85_);
lean_dec_ref(v_lctx_84_);
lean_dec_ref(v_mkName_82_);
lean_dec(v_mvarId_81_);
v_a_188_ = lean_ctor_get(v___x_172_, 0);
lean_inc(v_a_188_);
lean_dec_ref_known(v___x_172_, 1);
v_tag_189_ = 1;
struct lean_results_1 _res = {v_a_188_, v_tag_189_};
return _res;
}
}
case 7:
{
lean_object* v_binderName_190_; lean_object* v_binderType_191_; lean_object* v_body_192_; uint8_t v_binderInfo_193_; lean_object* v___x_194_; lean_object* v_type_195_; lean_object* v_type_196_; lean_object* v___x_1160__overap_197_; lean_object* v___x_198_; 
lean_dec_ref(v___x_112_);
v_binderName_190_ = lean_ctor_get(v_type_88_, 0);
lean_inc(v_binderName_190_);
v_binderType_191_ = lean_ctor_get(v_type_88_, 1);
lean_inc_ref(v_binderType_191_);
v_body_192_ = lean_ctor_get(v_type_88_, 2);
lean_inc_ref(v_body_192_);
v_binderInfo_193_ = lean_ctor_get_uint8(v_type_88_, sizeof(void*)*3 + 8);
lean_dec_ref_known(v_type_88_, 3);
v___x_194_ = lean_array_get_size(v_fvars_85_);
v_type_195_ = lean_expr_instantiate_rev_range(v_binderType_191_, v_j_86_, v___x_194_, v_fvars_85_);
lean_dec_ref(v_binderType_191_);
v_type_196_ = l_Lean_Expr_headBeta(v_type_195_);
lean_dec_ref(v_type_195_);
v___x_1160__overap_197_ = l_Lean_mkFreshFVarId___redArg(v___x_149_, v___x_151_);
lean_inc(v_a_92_);
lean_inc_ref(v_a_91_);
lean_inc(v_a_90_);
lean_inc_ref(v_a_89_);
v___x_198_ = lean_apply_5(v___x_1160__overap_197_, v_a_89_, v_a_90_, v_a_91_, v_a_92_, lean_box(0));
if (lean_obj_tag(v___x_198_) == 0)
{
lean_object* v_a_199_; uint8_t v___x_200_; lean_object* v___x_201_; lean_object* v___x_202_; 
v_a_199_ = lean_ctor_get(v___x_198_, 0);
lean_inc(v_a_199_);
lean_dec_ref_known(v___x_198_, 1);
v___x_200_ = l_Lean_BinderInfo_isExplicit(v_binderInfo_193_);
v___x_201_ = lean_box(v___x_200_);
lean_inc_ref(v_mkName_82_);
lean_inc(v_a_92_);
lean_inc_ref(v_a_91_);
lean_inc(v_a_90_);
lean_inc_ref(v_a_89_);
lean_inc_ref(v_lctx_84_);
v___x_202_ = lean_apply_9(v_mkName_82_, v_lctx_84_, v_binderName_190_, v___x_201_, v_s_87_, v_a_89_, v_a_90_, v_a_91_, v_a_92_, lean_box(0));
if (lean_ptr_tag(v___x_202_) == 0)
{
lean_object* v_a_203_; lean_object* v_fst_204_; lean_object* v_snd_205_; uint8_t v___x_206_; lean_object* v___x_207_; lean_object* v___x_208_; lean_object* v___x_209_; 
v_a_203_ = lean_ctor_get(v___x_202_, 0);
lean_inc(v_a_203_);
lean_dec_ref_known(v___x_202_, 1);
v_fst_204_ = lean_ctor_get(v_a_203_, 0);
lean_inc(v_fst_204_);
v_snd_205_ = lean_ctor_get(v_a_203_, 1);
lean_inc(v_snd_205_);
lean_dec(v_a_203_);
v___x_206_ = 0;
lean_inc(v_a_199_);
v___x_207_ = l_Lean_LocalContext_mkLocalDecl(v_lctx_84_, v_a_199_, v_fst_204_, v_type_196_, v_binderInfo_193_, v___x_206_);
v___x_208_ = l_Lean_mkFVar(v_a_199_);
v___x_209_ = lean_array_push(v_fvars_85_, v___x_208_);
v_i_83_ = v_n_162_;
v_lctx_84_ = v___x_207_;
v_fvars_85_ = v___x_209_;
v_s_87_ = v_snd_205_;
v_type_88_ = v_body_192_;
goto _start;
}
else
{
lean_object* v_a_212_; uint8_t v_tag_213_; 
lean_dec(v_a_199_);
lean_dec_ref(v_type_196_);
lean_dec_ref(v_body_192_);
lean_dec(v_n_162_);
lean_dec(v_j_86_);
lean_dec_ref(v_fvars_85_);
lean_dec_ref(v_lctx_84_);
lean_dec_ref(v_mkName_82_);
lean_dec(v_mvarId_81_);
v_a_212_ = lean_ctor_get(v___x_202_, 0);
lean_inc(v_a_212_);
lean_dec_ref_known(v___x_202_, 1);
v_tag_213_ = 1;
struct lean_results_1 _res = {v_a_212_, v_tag_213_};
return _res;
}
}
else
{
lean_object* v_a_214_; uint8_t v_tag_215_; 
lean_dec_ref(v_type_196_);
lean_dec_ref(v_body_192_);
lean_dec(v_binderName_190_);
lean_dec(v_n_162_);
lean_dec(v_s_87_);
lean_dec(v_j_86_);
lean_dec_ref(v_fvars_85_);
lean_dec_ref(v_lctx_84_);
lean_dec_ref(v_mkName_82_);
lean_dec(v_mvarId_81_);
v_a_214_ = lean_ctor_get(v___x_198_, 0);
lean_inc(v_a_214_);
lean_dec_ref_known(v___x_198_, 1);
v_tag_215_ = 1;
struct lean_results_1 _res = {v_a_214_, v_tag_215_};
return _res;
}
}
default: 
{
lean_object* v___x_216_; lean_object* v_type_217_; lean_object* v___f_218_; lean_object* v___x_219_; lean_object* v___x_1166__overap_220_; lean_object* v___x_221_; 
v___x_216_ = lean_array_get_size(v_fvars_85_);
v_type_217_ = lean_expr_instantiate_rev_range(v_type_88_, v_j_86_, v___x_216_, v_fvars_85_);
lean_dec_ref(v_type_88_);
lean_inc_ref(v_fvars_85_);
lean_inc_ref(v_lctx_84_);
lean_inc_ref_n(v___x_149_, 2);
v___f_218_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Tactic_Intro_0__Lean_Meta_introNImp_loop___redArg___lam__1___boxed), 15, 10);
lean_closure_set(v___f_218_, 0, v___x_149_);
lean_closure_set(v___f_218_, 1, v___x_150_);
lean_closure_set(v___f_218_, 2, v_type_217_);
lean_closure_set(v___f_218_, 3, v_n_162_);
lean_closure_set(v___f_218_, 4, v_mvarId_81_);
lean_closure_set(v___f_218_, 5, v_mkName_82_);
lean_closure_set(v___f_218_, 6, v_lctx_84_);
lean_closure_set(v___f_218_, 7, v_fvars_85_);
lean_closure_set(v___f_218_, 8, v___x_216_);
lean_closure_set(v___f_218_, 9, v_s_87_);
lean_inc_ref(v___x_112_);
v___x_219_ = l_Lean_Meta_withNewLocalInstances___redArg(v___x_112_, v___x_149_, v_fvars_85_, v_j_86_, v___f_218_);
v___x_1166__overap_220_ = l_Lean_Meta_withLCtx_x27___redArg(v___x_112_, v___x_149_, v_lctx_84_, v___x_219_);
lean_inc(v_a_92_);
lean_inc_ref(v_a_91_);
lean_inc(v_a_90_);
lean_inc_ref(v_a_89_);
v___x_221_ = lean_apply_5(v___x_1166__overap_220_, v_a_89_, v_a_90_, v_a_91_, v_a_92_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_221_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_221_);
lean_dec_ref(v___x_221_);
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
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Intro_0__Lean_Meta_introNImp_loop___redArg___lam__1(lean_object* v___x_228_, lean_object* v___x_229_, lean_object* v_type_230_, lean_object* v_n_231_, lean_object* v_mvarId_232_, lean_object* v_mkName_233_, lean_object* v_lctx_234_, lean_object* v_fvars_235_, lean_object* v___x_236_, lean_object* v_s_237_, lean_object* v___y_238_, lean_object* v___y_239_, lean_object* v___y_240_, lean_object* v___y_241_){
_start:
{
lean_object* v___x_1214__overap_243_; lean_object* v___x_244_; 
v___x_1214__overap_243_ = l_Lean_instantiateMVars___redArg(v___x_228_, v___x_229_, v_type_230_);
lean_inc(v___y_241_);
lean_inc_ref(v___y_240_);
lean_inc(v___y_239_);
lean_inc_ref(v___y_238_);
v___x_244_ = lean_apply_5(v___x_1214__overap_243_, v___y_238_, v___y_239_, v___y_240_, v___y_241_, lean_box(0));
if (lean_obj_tag(v___x_244_) == 0)
{
lean_object* v_a_245_; lean_object* v___x_246_; uint8_t v___x_252_; 
v_a_245_ = lean_ctor_get(v___x_244_, 0);
lean_inc(v_a_245_);
lean_dec_ref_known(v___x_244_, 1);
v___x_246_ = l_Lean_Expr_cleanupAnnotations(v_a_245_);
lean_dec(v_a_245_);
v___x_252_ = l_Lean_Expr_isForall(v___x_246_);
if (v___x_252_ == 0)
{
uint8_t v___x_253_; 
v___x_253_ = l_Lean_Expr_isLet(v___x_246_);
if (v___x_253_ == 0)
{
lean_object* v___x_254_; 
v___x_254_ = lean_whnf(v___x_246_, v___y_238_, v___y_239_, v___y_240_, v___y_241_);
if (lean_ptr_tag(v___x_254_) == 0)
{
lean_object* v_a_255_; lean_object* v___x_257_; uint8_t v_isShared_258_; uint8_t v_isSharedCheck_271_; 
v_a_255_ = lean_ctor_get(v___x_254_, 0);
v_isSharedCheck_271_ = !lean_is_exclusive(v___x_254_);
if (v_isSharedCheck_271_ == 0)
{
v___x_257_ = v___x_254_;
v_isShared_258_ = v_isSharedCheck_271_;
goto v_resetjp_256_;
}
else
{
lean_inc(v_a_255_);
lean_dec(v___x_254_);
v___x_257_ = lean_box(0);
v_isShared_258_ = v_isSharedCheck_271_;
goto v_resetjp_256_;
}
v_resetjp_256_:
{
uint8_t v___x_259_; 
v___x_259_ = l_Lean_Expr_isForall(v_a_255_);
if (v___x_259_ == 0)
{
lean_object* v___x_260_; lean_object* v___x_262_; 
lean_dec(v_a_255_);
lean_dec(v_s_237_);
lean_dec(v___x_236_);
lean_dec_ref(v_fvars_235_);
lean_dec_ref(v_lctx_234_);
lean_dec_ref(v_mkName_233_);
v___x_260_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Intro_0__Lean_Meta_introNImp_loop___redArg___lam__1___closed__1));
if (v_isShared_258_ == 0)
{
lean_ctor_set_tag(v___x_257_, 1);
lean_ctor_set(v___x_257_, 0, v_mvarId_232_);
v___x_262_ = v___x_257_;
goto v_reusejp_261_;
}
else
{
lean_object* v_reuseFailAlloc_266_; 
v_reuseFailAlloc_266_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_266_, 0, v_mvarId_232_);
v___x_262_ = v_reuseFailAlloc_266_;
goto v_reusejp_261_;
}
v_reusejp_261_:
{
lean_object* v___x_263_; lean_object* v___y_264_; uint8_t v___y_265_; 
v___x_263_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Intro_0__Lean_Meta_introNImp_loop___redArg___lam__1___closed__4, &l___private_Lean_Meta_Tactic_Intro_0__Lean_Meta_introNImp_loop___redArg___lam__1___closed__4_once, _init_l___private_Lean_Meta_Tactic_Intro_0__Lean_Meta_introNImp_loop___redArg___lam__1___closed__4);
{
struct lean_results_1 _res = l_Lean_Meta_throwTacticEx___redArg(v___x_260_, v___x_262_, v___x_263_, v___y_238_, v___y_239_, v___y_240_, v___y_241_);
v___y_264_ = _res.v0;
v___y_265_ = _res.v1;
}
lean_dec(v___y_241_);
lean_dec_ref(v___y_240_);
lean_dec(v___y_239_);
lean_dec_ref(v___y_238_);
struct lean_results_1 _res = {v___y_264_, v___y_265_};
return _res;
}
}
else
{
lean_object* v___x_267_; lean_object* v___x_268_; lean_object* v___y_269_; uint8_t v___y_270_; 
lean_del_object(v___x_257_);
v___x_267_ = lean_unsigned_to_nat(1u);
v___x_268_ = lean_nat_add(v_n_231_, v___x_267_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Intro_0__Lean_Meta_introNImp_loop___redArg(v_mvarId_232_, v_mkName_233_, v___x_268_, v_lctx_234_, v_fvars_235_, v___x_236_, v_s_237_, v_a_255_, v___y_238_, v___y_239_, v___y_240_, v___y_241_);
v___y_269_ = _res.v0;
v___y_270_ = _res.v1;
}
lean_dec(v___y_241_);
lean_dec_ref(v___y_240_);
lean_dec(v___y_239_);
lean_dec_ref(v___y_238_);
struct lean_results_1 _res = {v___y_269_, v___y_270_};
return _res;
}
}
}
else
{
lean_object* v_a_272_; uint8_t v_tag_273_; 
lean_dec(v___y_241_);
lean_dec_ref(v___y_240_);
lean_dec(v___y_239_);
lean_dec_ref(v___y_238_);
lean_dec(v_s_237_);
lean_dec(v___x_236_);
lean_dec_ref(v_fvars_235_);
lean_dec_ref(v_lctx_234_);
lean_dec_ref(v_mkName_233_);
lean_dec(v_mvarId_232_);
v_a_272_ = lean_ctor_get(v___x_254_, 0);
lean_inc(v_a_272_);
lean_dec_ref_known(v___x_254_, 1);
v_tag_273_ = 1;
struct lean_results_1 _res = {v_a_272_, v_tag_273_};
return _res;
}
}
else
{
goto v___jp_247_;
}
}
else
{
goto v___jp_247_;
}
v___jp_247_:
{
lean_object* v___x_248_; lean_object* v___x_249_; lean_object* v___y_250_; uint8_t v___y_251_; 
v___x_248_ = lean_unsigned_to_nat(1u);
v___x_249_ = lean_nat_add(v_n_231_, v___x_248_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Intro_0__Lean_Meta_introNImp_loop___redArg(v_mvarId_232_, v_mkName_233_, v___x_249_, v_lctx_234_, v_fvars_235_, v___x_236_, v_s_237_, v___x_246_, v___y_238_, v___y_239_, v___y_240_, v___y_241_);
v___y_250_ = _res.v0;
v___y_251_ = _res.v1;
}
lean_dec(v___y_241_);
lean_dec_ref(v___y_240_);
lean_dec(v___y_239_);
lean_dec_ref(v___y_238_);
struct lean_results_1 _res = {v___y_250_, v___y_251_};
return _res;
}
}
else
{
lean_object* v_a_274_; uint8_t v_tag_275_; 
lean_dec(v___y_241_);
lean_dec_ref(v___y_240_);
lean_dec(v___y_239_);
lean_dec_ref(v___y_238_);
lean_dec(v_s_237_);
lean_dec(v___x_236_);
lean_dec_ref(v_fvars_235_);
lean_dec_ref(v_lctx_234_);
lean_dec_ref(v_mkName_233_);
lean_dec(v_mvarId_232_);
v_a_274_ = lean_ctor_get(v___x_244_, 0);
lean_inc(v_a_274_);
lean_dec_ref_known(v___x_244_, 1);
v_tag_275_ = 1;
struct lean_results_1 _res = {v_a_274_, v_tag_275_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Intro_0__Lean_Meta_introNImp_loop___redArg___boxed(lean_object* v_mvarId_276_, lean_object* v_mkName_277_, lean_object* v_i_278_, lean_object* v_lctx_279_, lean_object* v_fvars_280_, lean_object* v_j_281_, lean_object* v_s_282_, lean_object* v_type_283_, lean_object* v_a_284_, lean_object* v_a_285_, lean_object* v_a_286_, lean_object* v_a_287_, lean_object* v_a_288_){
_start:
{
lean_object* v_res_289_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Intro_0__Lean_Meta_introNImp_loop___redArg(v_mvarId_276_, v_mkName_277_, v_i_278_, v_lctx_279_, v_fvars_280_, v_j_281_, v_s_282_, v_type_283_, v_a_284_, v_a_285_, v_a_286_, v_a_287_);
v_res_289_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_289_, 0, _res.v0);
}
lean_dec(v_a_287_);
lean_dec_ref(v_a_286_);
lean_dec(v_a_285_);
lean_dec_ref(v_a_284_);
return v_res_289_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Intro_0__Lean_Meta_introNImp_loop(lean_object* v_00_u03c3_290_, lean_object* v_mvarId_291_, lean_object* v_mkName_292_, lean_object* v_i_293_, lean_object* v_lctx_294_, lean_object* v_fvars_295_, lean_object* v_j_296_, lean_object* v_s_297_, lean_object* v_type_298_, lean_object* v_a_299_, lean_object* v_a_300_, lean_object* v_a_301_, lean_object* v_a_302_){
_start:
{
return l___private_Lean_Meta_Tactic_Intro_0__Lean_Meta_introNImp_loop___redArg(v_mvarId_291_, v_mkName_292_, v_i_293_, v_lctx_294_, v_fvars_295_, v_j_296_, v_s_297_, v_type_298_, v_a_299_, v_a_300_, v_a_301_, v_a_302_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Intro_0__Lean_Meta_introNImp_loop___boxed(lean_object* v_00_u03c3_306_, lean_object* v_mvarId_307_, lean_object* v_mkName_308_, lean_object* v_i_309_, lean_object* v_lctx_310_, lean_object* v_fvars_311_, lean_object* v_j_312_, lean_object* v_s_313_, lean_object* v_type_314_, lean_object* v_a_315_, lean_object* v_a_316_, lean_object* v_a_317_, lean_object* v_a_318_, lean_object* v_a_319_){
_start:
{
lean_object* v_res_320_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Intro_0__Lean_Meta_introNImp_loop(v_00_u03c3_306_, v_mvarId_307_, v_mkName_308_, v_i_309_, v_lctx_310_, v_fvars_311_, v_j_312_, v_s_313_, v_type_314_, v_a_315_, v_a_316_, v_a_317_, v_a_318_);
v_res_320_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_320_, 0, _res.v0);
}
lean_dec(v_a_318_);
lean_dec_ref(v_a_317_);
lean_dec(v_a_316_);
lean_dec_ref(v_a_315_);
return v_res_320_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Intro_0__Lean_Meta_introNImp___redArg___lam__0(lean_object* v_mvarId_342_, lean_object* v___x_343_, lean_object* v_mkName_344_, lean_object* v_n_345_, lean_object* v_s_346_, lean_object* v___f_347_, lean_object* v___y_348_, lean_object* v___y_349_, lean_object* v___y_350_, lean_object* v___y_351_){
_start:
{
lean_object* v___y_353_; uint8_t v___y_354_; 
lean_inc(v_mvarId_342_);
{
struct lean_results_1 _res = l_Lean_MVarId_checkNotAssigned(v_mvarId_342_, v___x_343_, v___y_348_, v___y_349_, v___y_350_, v___y_351_);
v___y_353_ = _res.v0;
v___y_354_ = _res.v1;
}
if (v___y_354_ == 0)
{
lean_object* v___y_355_; uint8_t v___y_356_; 
lean_dec(v___y_353_);
lean_inc(v_mvarId_342_);
{
struct lean_results_1 _res = l_Lean_MVarId_getType(v_mvarId_342_, v___y_348_, v___y_349_, v___y_350_, v___y_351_);
v___y_355_ = _res.v0;
v___y_356_ = _res.v1;
}
if (v___y_356_ == 0)
{
lean_object* v_lctx_357_; lean_object* v___x_358_; lean_object* v___x_359_; lean_object* v___y_360_; uint8_t v___y_361_; 
v_lctx_357_ = lean_ctor_get(v___y_348_, 2);
lean_inc_ref(v_lctx_357_);
v___x_358_ = lean_unsigned_to_nat(0u);
v___x_359_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Intro_0__Lean_Meta_introNImp___redArg___lam__0___closed__0));
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Intro_0__Lean_Meta_introNImp_loop___redArg(v_mvarId_342_, v_mkName_344_, v_n_345_, v_lctx_357_, v___x_359_, v___x_358_, v_s_346_, v___y_355_, v___y_348_, v___y_349_, v___y_350_, v___y_351_);
v___y_360_ = _res.v0;
v___y_361_ = _res.v1;
}
lean_dec_ref(v___y_348_);
if (v___y_361_ == 0)
{
lean_object* v_fst_362_; lean_object* v_snd_363_; lean_object* v___x_365_; uint8_t v_isShared_366_; uint8_t v_isSharedCheck_375_; 
v_fst_362_ = lean_ctor_get(v___y_360_, 0);
v_snd_363_ = lean_ctor_get(v___y_360_, 1);
v_isSharedCheck_375_ = !lean_is_exclusive(v___y_360_);
if (v_isSharedCheck_375_ == 0)
{
v___x_365_ = v___y_360_;
v_isShared_366_ = v_isSharedCheck_375_;
goto v_resetjp_364_;
}
else
{
lean_inc(v_snd_363_);
lean_inc(v_fst_362_);
lean_dec(v___y_360_);
v___x_365_ = lean_box(0);
v_isShared_366_ = v_isSharedCheck_375_;
goto v_resetjp_364_;
}
v_resetjp_364_:
{
lean_object* v___x_367_; size_t v_sz_368_; size_t v___x_369_; lean_object* v___x_370_; lean_object* v___x_372_; 
v___x_367_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Intro_0__Lean_Meta_introNImp___redArg___lam__0___closed__10));
v_sz_368_ = lean_array_size(v_fst_362_);
v___x_369_ = ((size_t)0ULL);
v___x_370_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map(lean_box(0), lean_box(0), lean_box(0), v___x_367_, v___f_347_, v_sz_368_, v___x_369_, v_fst_362_);
if (v_isShared_366_ == 0)
{
lean_ctor_set(v___x_365_, 0, v___x_370_);
v___x_372_ = v___x_365_;
goto v_reusejp_371_;
}
else
{
lean_object* v_reuseFailAlloc_374_; 
v_reuseFailAlloc_374_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_374_, 0, v___x_370_);
lean_ctor_set(v_reuseFailAlloc_374_, 1, v_snd_363_);
v___x_372_ = v_reuseFailAlloc_374_;
goto v_reusejp_371_;
}
v_reusejp_371_:
{
uint8_t v_tag_373_; 
v_tag_373_ = 0;
struct lean_results_1 _res = {v___x_372_, v_tag_373_};
return _res;
}
}
}
else
{
uint8_t v_tag_376_; 
lean_dec_ref(v___f_347_);
v_tag_376_ = 1;
struct lean_results_1 _res = {v___y_360_, v_tag_376_};
return _res;
}
}
else
{
uint8_t v_tag_377_; 
lean_dec_ref(v___y_348_);
lean_dec_ref(v___f_347_);
lean_dec(v_s_346_);
lean_dec(v_n_345_);
lean_dec_ref(v_mkName_344_);
lean_dec(v_mvarId_342_);
v_tag_377_ = 1;
struct lean_results_1 _res = {v___y_355_, v_tag_377_};
return _res;
}
}
else
{
uint8_t v_tag_378_; 
lean_dec_ref(v___y_348_);
lean_dec_ref(v___f_347_);
lean_dec(v_s_346_);
lean_dec(v_n_345_);
lean_dec_ref(v_mkName_344_);
lean_dec(v_mvarId_342_);
v_tag_378_ = 1;
struct lean_results_1 _res = {v___y_353_, v_tag_378_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Intro_0__Lean_Meta_introNImp___redArg___lam__0___boxed(lean_object* v_mvarId_379_, lean_object* v___x_380_, lean_object* v_mkName_381_, lean_object* v_n_382_, lean_object* v_s_383_, lean_object* v___f_384_, lean_object* v___y_385_, lean_object* v___y_386_, lean_object* v___y_387_, lean_object* v___y_388_, lean_object* v___y_389_){
_start:
{
lean_object* v_res_390_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Intro_0__Lean_Meta_introNImp___redArg___lam__0(v_mvarId_379_, v___x_380_, v_mkName_381_, v_n_382_, v_s_383_, v___f_384_, v___y_385_, v___y_386_, v___y_387_, v___y_388_);
v_res_390_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_390_, 0, _res.v0);
}
lean_dec(v___y_388_);
lean_dec_ref(v___y_387_);
lean_dec(v___y_386_);
return v_res_390_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Intro_0__Lean_Meta_introNImp___redArg(lean_object* v_mvarId_392_, lean_object* v_n_393_, lean_object* v_mkName_394_, lean_object* v_s_395_, lean_object* v_a_396_, lean_object* v_a_397_, lean_object* v_a_398_, lean_object* v_a_399_){
_start:
{
lean_object* v___x_401_; lean_object* v_toApplicative_402_; lean_object* v_toFunctor_403_; lean_object* v_toSeq_404_; lean_object* v_toSeqLeft_405_; lean_object* v_toSeqRight_406_; lean_object* v___f_407_; lean_object* v___f_408_; lean_object* v___f_409_; lean_object* v___f_410_; lean_object* v___x_411_; lean_object* v___f_412_; lean_object* v___f_413_; lean_object* v___f_414_; lean_object* v___x_415_; lean_object* v___x_416_; lean_object* v___x_417_; lean_object* v___x_418_; lean_object* v___x_419_; lean_object* v_toApplicative_420_; lean_object* v_toFunctor_421_; lean_object* v_toSeq_422_; lean_object* v_toSeqLeft_423_; lean_object* v_toSeqRight_424_; lean_object* v___f_425_; lean_object* v___f_426_; lean_object* v___x_427_; lean_object* v___f_428_; lean_object* v___f_429_; lean_object* v___f_430_; lean_object* v___x_431_; lean_object* v___x_432_; lean_object* v___x_433_; lean_object* v_toApplicative_434_; lean_object* v___x_436_; uint8_t v_isShared_437_; uint8_t v_isSharedCheck_466_; 
v___x_401_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Intro_0__Lean_Meta_introNImp_loop___redArg___closed__1, &l___private_Lean_Meta_Tactic_Intro_0__Lean_Meta_introNImp_loop___redArg___closed__1_once, _init_l___private_Lean_Meta_Tactic_Intro_0__Lean_Meta_introNImp_loop___redArg___closed__1);
v_toApplicative_402_ = lean_ctor_get(v___x_401_, 0);
v_toFunctor_403_ = lean_ctor_get(v_toApplicative_402_, 0);
v_toSeq_404_ = lean_ctor_get(v_toApplicative_402_, 2);
v_toSeqLeft_405_ = lean_ctor_get(v_toApplicative_402_, 3);
v_toSeqRight_406_ = lean_ctor_get(v_toApplicative_402_, 4);
v___f_407_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Intro_0__Lean_Meta_introNImp_loop___redArg___closed__2));
v___f_408_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Intro_0__Lean_Meta_introNImp_loop___redArg___closed__3));
lean_inc_ref_n(v_toFunctor_403_, 2);
v___f_409_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__0), 6, 1);
lean_closure_set(v___f_409_, 0, v_toFunctor_403_);
v___f_410_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_410_, 0, v_toFunctor_403_);
v___x_411_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_411_, 0, v___f_409_);
lean_ctor_set(v___x_411_, 1, v___f_410_);
lean_inc(v_toSeqRight_406_);
v___f_412_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_412_, 0, v_toSeqRight_406_);
lean_inc(v_toSeqLeft_405_);
v___f_413_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__3), 6, 1);
lean_closure_set(v___f_413_, 0, v_toSeqLeft_405_);
lean_inc(v_toSeq_404_);
v___f_414_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__4), 6, 1);
lean_closure_set(v___f_414_, 0, v_toSeq_404_);
v___x_415_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_415_, 0, v___x_411_);
lean_ctor_set(v___x_415_, 1, v___f_407_);
lean_ctor_set(v___x_415_, 2, v___f_414_);
lean_ctor_set(v___x_415_, 3, v___f_413_);
lean_ctor_set(v___x_415_, 4, v___f_412_);
v___x_416_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_416_, 0, v___x_415_);
lean_ctor_set(v___x_416_, 1, v___f_408_);
v___x_417_ = l_StateRefT_x27_instMonad___redArg(v___x_416_);
v___x_418_ = lean_alloc_closure((void*)(l_ReaderT_pure___boxed), 6, 3);
lean_closure_set(v___x_418_, 0, lean_box(0));
lean_closure_set(v___x_418_, 1, lean_box(0));
lean_closure_set(v___x_418_, 2, v___x_417_);
v___x_419_ = l_instMonadControlTOfPure___redArg(v___x_418_);
v_toApplicative_420_ = lean_ctor_get(v___x_401_, 0);
v_toFunctor_421_ = lean_ctor_get(v_toApplicative_420_, 0);
v_toSeq_422_ = lean_ctor_get(v_toApplicative_420_, 2);
v_toSeqLeft_423_ = lean_ctor_get(v_toApplicative_420_, 3);
v_toSeqRight_424_ = lean_ctor_get(v_toApplicative_420_, 4);
lean_inc_ref_n(v_toFunctor_421_, 2);
v___f_425_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__0), 6, 1);
lean_closure_set(v___f_425_, 0, v_toFunctor_421_);
v___f_426_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_426_, 0, v_toFunctor_421_);
v___x_427_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_427_, 0, v___f_425_);
lean_ctor_set(v___x_427_, 1, v___f_426_);
lean_inc(v_toSeqRight_424_);
v___f_428_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_428_, 0, v_toSeqRight_424_);
lean_inc(v_toSeqLeft_423_);
v___f_429_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__3), 6, 1);
lean_closure_set(v___f_429_, 0, v_toSeqLeft_423_);
lean_inc(v_toSeq_422_);
v___f_430_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__4), 6, 1);
lean_closure_set(v___f_430_, 0, v_toSeq_422_);
v___x_431_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_431_, 0, v___x_427_);
lean_ctor_set(v___x_431_, 1, v___f_407_);
lean_ctor_set(v___x_431_, 2, v___f_430_);
lean_ctor_set(v___x_431_, 3, v___f_429_);
lean_ctor_set(v___x_431_, 4, v___f_428_);
v___x_432_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_432_, 0, v___x_431_);
lean_ctor_set(v___x_432_, 1, v___f_408_);
v___x_433_ = l_StateRefT_x27_instMonad___redArg(v___x_432_);
v_toApplicative_434_ = lean_ctor_get(v___x_433_, 0);
v_isSharedCheck_466_ = !lean_is_exclusive(v___x_433_);
if (v_isSharedCheck_466_ == 0)
{
lean_object* v_unused_467_; 
v_unused_467_ = lean_ctor_get(v___x_433_, 1);
lean_dec(v_unused_467_);
v___x_436_ = v___x_433_;
v_isShared_437_ = v_isSharedCheck_466_;
goto v_resetjp_435_;
}
else
{
lean_inc(v_toApplicative_434_);
lean_dec(v___x_433_);
v___x_436_ = lean_box(0);
v_isShared_437_ = v_isSharedCheck_466_;
goto v_resetjp_435_;
}
v_resetjp_435_:
{
lean_object* v_toFunctor_438_; lean_object* v_toSeq_439_; lean_object* v_toSeqLeft_440_; lean_object* v_toSeqRight_441_; lean_object* v___x_443_; uint8_t v_isShared_444_; uint8_t v_isSharedCheck_464_; 
v_toFunctor_438_ = lean_ctor_get(v_toApplicative_434_, 0);
v_toSeq_439_ = lean_ctor_get(v_toApplicative_434_, 2);
v_toSeqLeft_440_ = lean_ctor_get(v_toApplicative_434_, 3);
v_toSeqRight_441_ = lean_ctor_get(v_toApplicative_434_, 4);
v_isSharedCheck_464_ = !lean_is_exclusive(v_toApplicative_434_);
if (v_isSharedCheck_464_ == 0)
{
lean_object* v_unused_465_; 
v_unused_465_ = lean_ctor_get(v_toApplicative_434_, 1);
lean_dec(v_unused_465_);
v___x_443_ = v_toApplicative_434_;
v_isShared_444_ = v_isSharedCheck_464_;
goto v_resetjp_442_;
}
else
{
lean_inc(v_toSeqRight_441_);
lean_inc(v_toSeqLeft_440_);
lean_inc(v_toSeq_439_);
lean_inc(v_toFunctor_438_);
lean_dec(v_toApplicative_434_);
v___x_443_ = lean_box(0);
v_isShared_444_ = v_isSharedCheck_464_;
goto v_resetjp_442_;
}
v_resetjp_442_:
{
lean_object* v___f_445_; lean_object* v___f_446_; lean_object* v___f_447_; lean_object* v___f_448_; lean_object* v___f_449_; lean_object* v___x_450_; lean_object* v___f_451_; lean_object* v___f_452_; lean_object* v___f_453_; lean_object* v___x_455_; 
v___f_445_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Intro_0__Lean_Meta_introNImp___redArg___closed__0));
v___f_446_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Intro_0__Lean_Meta_introNImp_loop___redArg___closed__4));
v___f_447_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Intro_0__Lean_Meta_introNImp_loop___redArg___closed__5));
lean_inc_ref(v_toFunctor_438_);
v___f_448_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__0), 6, 1);
lean_closure_set(v___f_448_, 0, v_toFunctor_438_);
v___f_449_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_449_, 0, v_toFunctor_438_);
v___x_450_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_450_, 0, v___f_448_);
lean_ctor_set(v___x_450_, 1, v___f_449_);
v___f_451_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_451_, 0, v_toSeqRight_441_);
v___f_452_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__3), 6, 1);
lean_closure_set(v___f_452_, 0, v_toSeqLeft_440_);
v___f_453_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__4), 6, 1);
lean_closure_set(v___f_453_, 0, v_toSeq_439_);
if (v_isShared_444_ == 0)
{
lean_ctor_set(v___x_443_, 4, v___f_451_);
lean_ctor_set(v___x_443_, 3, v___f_452_);
lean_ctor_set(v___x_443_, 2, v___f_453_);
lean_ctor_set(v___x_443_, 1, v___f_446_);
lean_ctor_set(v___x_443_, 0, v___x_450_);
v___x_455_ = v___x_443_;
goto v_reusejp_454_;
}
else
{
lean_object* v_reuseFailAlloc_463_; 
v_reuseFailAlloc_463_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_463_, 0, v___x_450_);
lean_ctor_set(v_reuseFailAlloc_463_, 1, v___f_446_);
lean_ctor_set(v_reuseFailAlloc_463_, 2, v___f_453_);
lean_ctor_set(v_reuseFailAlloc_463_, 3, v___f_452_);
lean_ctor_set(v_reuseFailAlloc_463_, 4, v___f_451_);
v___x_455_ = v_reuseFailAlloc_463_;
goto v_reusejp_454_;
}
v_reusejp_454_:
{
lean_object* v___x_457_; 
if (v_isShared_437_ == 0)
{
lean_ctor_set(v___x_436_, 1, v___f_447_);
lean_ctor_set(v___x_436_, 0, v___x_455_);
v___x_457_ = v___x_436_;
goto v_reusejp_456_;
}
else
{
lean_object* v_reuseFailAlloc_462_; 
v_reuseFailAlloc_462_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_462_, 0, v___x_455_);
lean_ctor_set(v_reuseFailAlloc_462_, 1, v___f_447_);
v___x_457_ = v_reuseFailAlloc_462_;
goto v_reusejp_456_;
}
v_reusejp_456_:
{
lean_object* v___x_458_; lean_object* v___f_459_; lean_object* v___x_444__overap_460_; lean_object* v___x_461_; 
v___x_458_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Intro_0__Lean_Meta_introNImp_loop___redArg___lam__1___closed__1));
lean_inc(v_mvarId_392_);
v___f_459_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Tactic_Intro_0__Lean_Meta_introNImp___redArg___lam__0___boxed), 11, 6);
lean_closure_set(v___f_459_, 0, v_mvarId_392_);
lean_closure_set(v___f_459_, 1, v___x_458_);
lean_closure_set(v___f_459_, 2, v_mkName_394_);
lean_closure_set(v___f_459_, 3, v_n_393_);
lean_closure_set(v___f_459_, 4, v_s_395_);
lean_closure_set(v___f_459_, 5, v___f_445_);
v___x_444__overap_460_ = l_Lean_MVarId_withContext___redArg(v___x_419_, v___x_457_, v_mvarId_392_, v___f_459_);
lean_inc(v_a_399_);
lean_inc_ref(v_a_398_);
lean_inc(v_a_397_);
lean_inc_ref(v_a_396_);
v___x_461_ = lean_apply_5(v___x_444__overap_460_, v_a_396_, v_a_397_, v_a_398_, v_a_399_, lean_box(0));
return v___x_461_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Intro_0__Lean_Meta_introNImp___redArg___boxed(lean_object* v_mvarId_468_, lean_object* v_n_469_, lean_object* v_mkName_470_, lean_object* v_s_471_, lean_object* v_a_472_, lean_object* v_a_473_, lean_object* v_a_474_, lean_object* v_a_475_, lean_object* v_a_476_){
_start:
{
lean_object* v_res_477_; 
v_res_477_ = l___private_Lean_Meta_Tactic_Intro_0__Lean_Meta_introNImp___redArg(v_mvarId_468_, v_n_469_, v_mkName_470_, v_s_471_, v_a_472_, v_a_473_, v_a_474_, v_a_475_);
lean_dec(v_a_475_);
lean_dec_ref(v_a_474_);
lean_dec(v_a_473_);
lean_dec_ref(v_a_472_);
return v_res_477_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Intro_0__Lean_Meta_introNImp(lean_object* v_00_u03c3_478_, lean_object* v_mvarId_479_, lean_object* v_n_480_, lean_object* v_mkName_481_, lean_object* v_s_482_, lean_object* v_a_483_, lean_object* v_a_484_, lean_object* v_a_485_, lean_object* v_a_486_){
_start:
{
lean_object* v___x_488_; lean_object* v_toApplicative_489_; lean_object* v_toFunctor_490_; lean_object* v_toSeq_491_; lean_object* v_toSeqLeft_492_; lean_object* v_toSeqRight_493_; lean_object* v___f_494_; lean_object* v___f_495_; lean_object* v___f_496_; lean_object* v___f_497_; lean_object* v___x_498_; lean_object* v___f_499_; lean_object* v___f_500_; lean_object* v___f_501_; lean_object* v___x_502_; lean_object* v___x_503_; lean_object* v___x_504_; lean_object* v___x_505_; lean_object* v___x_506_; lean_object* v_toApplicative_507_; lean_object* v_toFunctor_508_; lean_object* v_toSeq_509_; lean_object* v_toSeqLeft_510_; lean_object* v_toSeqRight_511_; lean_object* v___f_512_; lean_object* v___f_513_; lean_object* v___x_514_; lean_object* v___f_515_; lean_object* v___f_516_; lean_object* v___f_517_; lean_object* v___x_518_; lean_object* v___x_519_; lean_object* v___x_520_; lean_object* v_toApplicative_521_; lean_object* v___x_523_; uint8_t v_isShared_524_; uint8_t v_isSharedCheck_553_; 
v___x_488_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Intro_0__Lean_Meta_introNImp_loop___redArg___closed__1, &l___private_Lean_Meta_Tactic_Intro_0__Lean_Meta_introNImp_loop___redArg___closed__1_once, _init_l___private_Lean_Meta_Tactic_Intro_0__Lean_Meta_introNImp_loop___redArg___closed__1);
v_toApplicative_489_ = lean_ctor_get(v___x_488_, 0);
v_toFunctor_490_ = lean_ctor_get(v_toApplicative_489_, 0);
v_toSeq_491_ = lean_ctor_get(v_toApplicative_489_, 2);
v_toSeqLeft_492_ = lean_ctor_get(v_toApplicative_489_, 3);
v_toSeqRight_493_ = lean_ctor_get(v_toApplicative_489_, 4);
v___f_494_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Intro_0__Lean_Meta_introNImp_loop___redArg___closed__2));
v___f_495_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Intro_0__Lean_Meta_introNImp_loop___redArg___closed__3));
lean_inc_ref_n(v_toFunctor_490_, 2);
v___f_496_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__0), 6, 1);
lean_closure_set(v___f_496_, 0, v_toFunctor_490_);
v___f_497_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_497_, 0, v_toFunctor_490_);
v___x_498_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_498_, 0, v___f_496_);
lean_ctor_set(v___x_498_, 1, v___f_497_);
lean_inc(v_toSeqRight_493_);
v___f_499_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_499_, 0, v_toSeqRight_493_);
lean_inc(v_toSeqLeft_492_);
v___f_500_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__3), 6, 1);
lean_closure_set(v___f_500_, 0, v_toSeqLeft_492_);
lean_inc(v_toSeq_491_);
v___f_501_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__4), 6, 1);
lean_closure_set(v___f_501_, 0, v_toSeq_491_);
v___x_502_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_502_, 0, v___x_498_);
lean_ctor_set(v___x_502_, 1, v___f_494_);
lean_ctor_set(v___x_502_, 2, v___f_501_);
lean_ctor_set(v___x_502_, 3, v___f_500_);
lean_ctor_set(v___x_502_, 4, v___f_499_);
v___x_503_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_503_, 0, v___x_502_);
lean_ctor_set(v___x_503_, 1, v___f_495_);
v___x_504_ = l_StateRefT_x27_instMonad___redArg(v___x_503_);
v___x_505_ = lean_alloc_closure((void*)(l_ReaderT_pure___boxed), 6, 3);
lean_closure_set(v___x_505_, 0, lean_box(0));
lean_closure_set(v___x_505_, 1, lean_box(0));
lean_closure_set(v___x_505_, 2, v___x_504_);
v___x_506_ = l_instMonadControlTOfPure___redArg(v___x_505_);
v_toApplicative_507_ = lean_ctor_get(v___x_488_, 0);
v_toFunctor_508_ = lean_ctor_get(v_toApplicative_507_, 0);
v_toSeq_509_ = lean_ctor_get(v_toApplicative_507_, 2);
v_toSeqLeft_510_ = lean_ctor_get(v_toApplicative_507_, 3);
v_toSeqRight_511_ = lean_ctor_get(v_toApplicative_507_, 4);
lean_inc_ref_n(v_toFunctor_508_, 2);
v___f_512_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__0), 6, 1);
lean_closure_set(v___f_512_, 0, v_toFunctor_508_);
v___f_513_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_513_, 0, v_toFunctor_508_);
v___x_514_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_514_, 0, v___f_512_);
lean_ctor_set(v___x_514_, 1, v___f_513_);
lean_inc(v_toSeqRight_511_);
v___f_515_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_515_, 0, v_toSeqRight_511_);
lean_inc(v_toSeqLeft_510_);
v___f_516_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__3), 6, 1);
lean_closure_set(v___f_516_, 0, v_toSeqLeft_510_);
lean_inc(v_toSeq_509_);
v___f_517_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__4), 6, 1);
lean_closure_set(v___f_517_, 0, v_toSeq_509_);
v___x_518_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_518_, 0, v___x_514_);
lean_ctor_set(v___x_518_, 1, v___f_494_);
lean_ctor_set(v___x_518_, 2, v___f_517_);
lean_ctor_set(v___x_518_, 3, v___f_516_);
lean_ctor_set(v___x_518_, 4, v___f_515_);
v___x_519_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_519_, 0, v___x_518_);
lean_ctor_set(v___x_519_, 1, v___f_495_);
v___x_520_ = l_StateRefT_x27_instMonad___redArg(v___x_519_);
v_toApplicative_521_ = lean_ctor_get(v___x_520_, 0);
v_isSharedCheck_553_ = !lean_is_exclusive(v___x_520_);
if (v_isSharedCheck_553_ == 0)
{
lean_object* v_unused_554_; 
v_unused_554_ = lean_ctor_get(v___x_520_, 1);
lean_dec(v_unused_554_);
v___x_523_ = v___x_520_;
v_isShared_524_ = v_isSharedCheck_553_;
goto v_resetjp_522_;
}
else
{
lean_inc(v_toApplicative_521_);
lean_dec(v___x_520_);
v___x_523_ = lean_box(0);
v_isShared_524_ = v_isSharedCheck_553_;
goto v_resetjp_522_;
}
v_resetjp_522_:
{
lean_object* v_toFunctor_525_; lean_object* v_toSeq_526_; lean_object* v_toSeqLeft_527_; lean_object* v_toSeqRight_528_; lean_object* v___x_530_; uint8_t v_isShared_531_; uint8_t v_isSharedCheck_551_; 
v_toFunctor_525_ = lean_ctor_get(v_toApplicative_521_, 0);
v_toSeq_526_ = lean_ctor_get(v_toApplicative_521_, 2);
v_toSeqLeft_527_ = lean_ctor_get(v_toApplicative_521_, 3);
v_toSeqRight_528_ = lean_ctor_get(v_toApplicative_521_, 4);
v_isSharedCheck_551_ = !lean_is_exclusive(v_toApplicative_521_);
if (v_isSharedCheck_551_ == 0)
{
lean_object* v_unused_552_; 
v_unused_552_ = lean_ctor_get(v_toApplicative_521_, 1);
lean_dec(v_unused_552_);
v___x_530_ = v_toApplicative_521_;
v_isShared_531_ = v_isSharedCheck_551_;
goto v_resetjp_529_;
}
else
{
lean_inc(v_toSeqRight_528_);
lean_inc(v_toSeqLeft_527_);
lean_inc(v_toSeq_526_);
lean_inc(v_toFunctor_525_);
lean_dec(v_toApplicative_521_);
v___x_530_ = lean_box(0);
v_isShared_531_ = v_isSharedCheck_551_;
goto v_resetjp_529_;
}
v_resetjp_529_:
{
lean_object* v___f_532_; lean_object* v___f_533_; lean_object* v___f_534_; lean_object* v___f_535_; lean_object* v___f_536_; lean_object* v___x_537_; lean_object* v___f_538_; lean_object* v___f_539_; lean_object* v___f_540_; lean_object* v___x_542_; 
v___f_532_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Intro_0__Lean_Meta_introNImp___redArg___closed__0));
v___f_533_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Intro_0__Lean_Meta_introNImp_loop___redArg___closed__4));
v___f_534_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Intro_0__Lean_Meta_introNImp_loop___redArg___closed__5));
lean_inc_ref(v_toFunctor_525_);
v___f_535_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__0), 6, 1);
lean_closure_set(v___f_535_, 0, v_toFunctor_525_);
v___f_536_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_536_, 0, v_toFunctor_525_);
v___x_537_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_537_, 0, v___f_535_);
lean_ctor_set(v___x_537_, 1, v___f_536_);
v___f_538_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_538_, 0, v_toSeqRight_528_);
v___f_539_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__3), 6, 1);
lean_closure_set(v___f_539_, 0, v_toSeqLeft_527_);
v___f_540_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__4), 6, 1);
lean_closure_set(v___f_540_, 0, v_toSeq_526_);
if (v_isShared_531_ == 0)
{
lean_ctor_set(v___x_530_, 4, v___f_538_);
lean_ctor_set(v___x_530_, 3, v___f_539_);
lean_ctor_set(v___x_530_, 2, v___f_540_);
lean_ctor_set(v___x_530_, 1, v___f_533_);
lean_ctor_set(v___x_530_, 0, v___x_537_);
v___x_542_ = v___x_530_;
goto v_reusejp_541_;
}
else
{
lean_object* v_reuseFailAlloc_550_; 
v_reuseFailAlloc_550_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_550_, 0, v___x_537_);
lean_ctor_set(v_reuseFailAlloc_550_, 1, v___f_533_);
lean_ctor_set(v_reuseFailAlloc_550_, 2, v___f_540_);
lean_ctor_set(v_reuseFailAlloc_550_, 3, v___f_539_);
lean_ctor_set(v_reuseFailAlloc_550_, 4, v___f_538_);
v___x_542_ = v_reuseFailAlloc_550_;
goto v_reusejp_541_;
}
v_reusejp_541_:
{
lean_object* v___x_544_; 
if (v_isShared_524_ == 0)
{
lean_ctor_set(v___x_523_, 1, v___f_534_);
lean_ctor_set(v___x_523_, 0, v___x_542_);
v___x_544_ = v___x_523_;
goto v_reusejp_543_;
}
else
{
lean_object* v_reuseFailAlloc_549_; 
v_reuseFailAlloc_549_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_549_, 0, v___x_542_);
lean_ctor_set(v_reuseFailAlloc_549_, 1, v___f_534_);
v___x_544_ = v_reuseFailAlloc_549_;
goto v_reusejp_543_;
}
v_reusejp_543_:
{
lean_object* v___x_545_; lean_object* v___f_546_; lean_object* v___x_532__overap_547_; lean_object* v___x_548_; 
v___x_545_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Intro_0__Lean_Meta_introNImp_loop___redArg___lam__1___closed__1));
lean_inc(v_mvarId_479_);
v___f_546_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Tactic_Intro_0__Lean_Meta_introNImp___redArg___lam__0___boxed), 11, 6);
lean_closure_set(v___f_546_, 0, v_mvarId_479_);
lean_closure_set(v___f_546_, 1, v___x_545_);
lean_closure_set(v___f_546_, 2, v_mkName_481_);
lean_closure_set(v___f_546_, 3, v_n_480_);
lean_closure_set(v___f_546_, 4, v_s_482_);
lean_closure_set(v___f_546_, 5, v___f_532_);
v___x_532__overap_547_ = l_Lean_MVarId_withContext___redArg(v___x_506_, v___x_544_, v_mvarId_479_, v___f_546_);
lean_inc(v_a_486_);
lean_inc_ref(v_a_485_);
lean_inc(v_a_484_);
lean_inc_ref(v_a_483_);
v___x_548_ = lean_apply_5(v___x_532__overap_547_, v_a_483_, v_a_484_, v_a_485_, v_a_486_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_548_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_548_);
lean_dec_ref(v___x_548_);
return _res;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Intro_0__Lean_Meta_introNImp___boxed(lean_object* v_00_u03c3_555_, lean_object* v_mvarId_556_, lean_object* v_n_557_, lean_object* v_mkName_558_, lean_object* v_s_559_, lean_object* v_a_560_, lean_object* v_a_561_, lean_object* v_a_562_, lean_object* v_a_563_, lean_object* v_a_564_){
_start:
{
lean_object* v_res_565_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Intro_0__Lean_Meta_introNImp(v_00_u03c3_555_, v_mvarId_556_, v_n_557_, v_mkName_558_, v_s_559_, v_a_560_, v_a_561_, v_a_562_, v_a_563_);
v_res_565_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_565_, 0, _res.v0);
}
lean_dec(v_a_563_);
lean_dec_ref(v_a_562_);
lean_dec(v_a_561_);
lean_dec_ref(v_a_560_);
return v_res_565_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Option_register___at___00__private_Lean_Meta_Tactic_Intro_0__Lean_Meta_initFn_00___x40_Lean_Meta_Tactic_Intro_3089346791____hygCtx___hyg_4__spec__0(lean_object* v_name_566_, lean_object* v_decl_567_, lean_object* v_ref_568_){
_start:
{
lean_object* v_defValue_570_; lean_object* v_descr_571_; lean_object* v_deprecation_x3f_572_; lean_object* v___x_573_; uint8_t v___x_574_; lean_object* v___x_575_; lean_object* v___x_576_; 
v_defValue_570_ = lean_ctor_get(v_decl_567_, 0);
v_descr_571_ = lean_ctor_get(v_decl_567_, 1);
v_deprecation_x3f_572_ = lean_ctor_get(v_decl_567_, 2);
v___x_573_ = lean_alloc_ctor(1, 0, 1);
v___x_574_ = lean_unbox(v_defValue_570_);
lean_ctor_set_uint8(v___x_573_, 0, v___x_574_);
lean_inc(v_deprecation_x3f_572_);
lean_inc_ref(v_descr_571_);
lean_inc_n(v_name_566_, 2);
v___x_575_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_575_, 0, v_name_566_);
lean_ctor_set(v___x_575_, 1, v_ref_568_);
lean_ctor_set(v___x_575_, 2, v___x_573_);
lean_ctor_set(v___x_575_, 3, v_descr_571_);
lean_ctor_set(v___x_575_, 4, v_deprecation_x3f_572_);
v___x_576_ = lean_register_option(v_name_566_, v___x_575_);
if (lean_ptr_tag(v___x_576_) == 0)
{
lean_object* v___x_577_; uint8_t v_tag_578_; 
lean_dec_ref_known(v___x_576_, 1);
lean_inc(v_defValue_570_);
v___x_577_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_577_, 0, v_name_566_);
lean_ctor_set(v___x_577_, 1, v_defValue_570_);
v_tag_578_ = 0;
struct lean_results_1 _res = {v___x_577_, v_tag_578_};
return _res;
}
else
{
lean_object* v_a_579_; uint8_t v_tag_580_; 
lean_dec(v_name_566_);
v_a_579_ = lean_ctor_get(v___x_576_, 0);
lean_inc(v_a_579_);
lean_dec_ref_known(v___x_576_, 1);
v_tag_580_ = 1;
struct lean_results_1 _res = {v_a_579_, v_tag_580_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Option_register___at___00__private_Lean_Meta_Tactic_Intro_0__Lean_Meta_initFn_00___x40_Lean_Meta_Tactic_Intro_3089346791____hygCtx___hyg_4__spec__0___boxed(lean_object* v_name_581_, lean_object* v_decl_582_, lean_object* v_ref_583_, lean_object* v_a_584_){
_start:
{
lean_object* v_res_585_; 
{
struct lean_results_1 _res = l_Lean_Option_register___at___00__private_Lean_Meta_Tactic_Intro_0__Lean_Meta_initFn_00___x40_Lean_Meta_Tactic_Intro_3089346791____hygCtx___hyg_4__spec__0(v_name_581_, v_decl_582_, v_ref_583_);
v_res_585_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_585_, 0, _res.v0);
}
lean_dec_ref(v_decl_582_);
return v_res_585_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Intro_0__Lean_Meta_initFn_00___x40_Lean_Meta_Tactic_Intro_3089346791____hygCtx___hyg_4_(){
_start:
{
lean_object* v___x_605_; lean_object* v___x_606_; lean_object* v___x_607_; 
v___x_605_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Intro_0__Lean_Meta_initFn___closed__2_00___x40_Lean_Meta_Tactic_Intro_3089346791____hygCtx___hyg_4_));
v___x_606_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Intro_0__Lean_Meta_initFn___closed__4_00___x40_Lean_Meta_Tactic_Intro_3089346791____hygCtx___hyg_4_));
v___x_607_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Intro_0__Lean_Meta_initFn___closed__7_00___x40_Lean_Meta_Tactic_Intro_3089346791____hygCtx___hyg_4_));
return l_Lean_Option_register___at___00__private_Lean_Meta_Tactic_Intro_0__Lean_Meta_initFn_00___x40_Lean_Meta_Tactic_Intro_3089346791____hygCtx___hyg_4__spec__0(v___x_605_, v___x_606_, v___x_607_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Intro_0__Lean_Meta_initFn_00___x40_Lean_Meta_Tactic_Intro_3089346791____hygCtx___hyg_4____boxed(lean_object* v_a_610_){
_start:
{
lean_object* v_res_611_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Intro_0__Lean_Meta_initFn_00___x40_Lean_Meta_Tactic_Intro_3089346791____hygCtx___hyg_4_();
v_res_611_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_611_, 0, _res.v0);
}
return v_res_611_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_mkFreshBinderNameForTacticCore___redArg(lean_object* v_lctx_612_, lean_object* v_binderName_613_, uint8_t v_hygienic_614_, lean_object* v_a_615_, lean_object* v_a_616_){
_start:
{
if (v_hygienic_614_ == 0)
{
lean_object* v___x_618_; uint8_t v_tag_619_; 
v___x_618_ = l_Lean_LocalContext_getUnusedName(v_lctx_612_, v_binderName_613_);
lean_dec(v_binderName_613_);
v_tag_619_ = 0;
struct lean_results_1 _res = {v___x_618_, v_tag_619_};
return _res;
}
else
{
return l_Lean_Core_mkFreshUserName(v_binderName_613_, v_a_615_, v_a_616_);
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_mkFreshBinderNameForTacticCore___redArg___boxed(lean_object* v_lctx_622_, lean_object* v_binderName_623_, lean_object* v_hygienic_624_, lean_object* v_a_625_, lean_object* v_a_626_, lean_object* v_a_627_){
_start:
{
uint8_t v_hygienic_boxed_628_; lean_object* v_res_629_; 
v_hygienic_boxed_628_ = lean_unbox(v_hygienic_624_);
{
struct lean_results_1 _res = l_Lean_Meta_mkFreshBinderNameForTacticCore___redArg(v_lctx_622_, v_binderName_623_, v_hygienic_boxed_628_, v_a_625_, v_a_626_);
v_res_629_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_629_, 0, _res.v0);
}
lean_dec(v_a_626_);
lean_dec_ref(v_a_625_);
lean_dec_ref(v_lctx_622_);
return v_res_629_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_mkFreshBinderNameForTacticCore(lean_object* v_lctx_630_, lean_object* v_binderName_631_, uint8_t v_hygienic_632_, lean_object* v_a_633_, lean_object* v_a_634_, lean_object* v_a_635_, lean_object* v_a_636_){
_start:
{
return l_Lean_Meta_mkFreshBinderNameForTacticCore___redArg(v_lctx_630_, v_binderName_631_, v_hygienic_632_, v_a_635_, v_a_636_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_mkFreshBinderNameForTacticCore___boxed(lean_object* v_lctx_640_, lean_object* v_binderName_641_, lean_object* v_hygienic_642_, lean_object* v_a_643_, lean_object* v_a_644_, lean_object* v_a_645_, lean_object* v_a_646_, lean_object* v_a_647_){
_start:
{
uint8_t v_hygienic_boxed_648_; lean_object* v_res_649_; 
v_hygienic_boxed_648_ = lean_unbox(v_hygienic_642_);
{
struct lean_results_1 _res = l_Lean_Meta_mkFreshBinderNameForTacticCore(v_lctx_640_, v_binderName_641_, v_hygienic_boxed_648_, v_a_643_, v_a_644_, v_a_645_, v_a_646_);
v_res_649_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_649_, 0, _res.v0);
}
lean_dec(v_a_646_);
lean_dec_ref(v_a_645_);
lean_dec(v_a_644_);
lean_dec_ref(v_a_643_);
lean_dec_ref(v_lctx_640_);
return v_res_649_;
}
}
LEAN_EXPORT uint8_t l_Lean_Option_get___at___00Lean_Meta_mkFreshBinderNameForTactic_spec__0(lean_object* v_opts_650_, lean_object* v_opt_651_){
_start:
{
lean_object* v_name_652_; lean_object* v_defValue_653_; lean_object* v_map_654_; lean_object* v___x_655_; 
v_name_652_ = lean_ctor_get(v_opt_651_, 0);
v_defValue_653_ = lean_ctor_get(v_opt_651_, 1);
v_map_654_ = lean_ctor_get(v_opts_650_, 0);
v___x_655_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(v_map_654_, v_name_652_);
if (!lean_is_scalar(v___x_655_))
{
lean_object* v_val_657_; 
v_val_657_ = lean_ctor_get(v___x_655_, 0);
lean_inc(v_val_657_);
lean_dec_ref_known(v___x_655_, 1);
if (lean_obj_tag(v_val_657_) == 1)
{
uint8_t v_v_658_; 
v_v_658_ = lean_ctor_get_uint8(v_val_657_, 0);
lean_dec_ref_known(v_val_657_, 0);
return v_v_658_;
}
else
{
uint8_t v___x_659_; 
lean_dec(v_val_657_);
v___x_659_ = lean_unbox(v_defValue_653_);
return v___x_659_;
}
}
else
{
uint8_t v___x_656_; 
v___x_656_ = lean_unbox(v_defValue_653_);
return v___x_656_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00Lean_Meta_mkFreshBinderNameForTactic_spec__0___boxed(lean_object* v_opts_660_, lean_object* v_opt_661_){
_start:
{
uint8_t v_res_662_; lean_object* v_r_663_; 
v_res_662_ = l_Lean_Option_get___at___00Lean_Meta_mkFreshBinderNameForTactic_spec__0(v_opts_660_, v_opt_661_);
lean_dec_ref(v_opt_661_);
lean_dec_ref(v_opts_660_);
v_r_663_ = lean_box(v_res_662_);
return v_r_663_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_mkFreshBinderNameForTactic___redArg(lean_object* v_binderName_664_, lean_object* v_a_665_, lean_object* v_a_666_, lean_object* v_a_667_){
_start:
{
lean_object* v_lctx_669_; lean_object* v___x_670_; lean_object* v___x_671_; uint8_t v___x_672_; 
v_lctx_669_ = lean_ctor_get(v_a_665_, 2);
v___x_670_ = l_Lean_Core_instMonadOptionsCoreM_checkedOptions(v_a_666_);
v___x_671_ = l_Lean_Meta_tactic_hygienic;
v___x_672_ = l_Lean_Option_get___at___00Lean_Meta_mkFreshBinderNameForTactic_spec__0(v___x_670_, v___x_671_);
lean_dec_ref(v___x_670_);
return l_Lean_Meta_mkFreshBinderNameForTacticCore___redArg(v_lctx_669_, v_binderName_664_, v___x_672_, v_a_666_, v_a_667_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_mkFreshBinderNameForTactic___redArg___boxed(lean_object* v_binderName_675_, lean_object* v_a_676_, lean_object* v_a_677_, lean_object* v_a_678_, lean_object* v_a_679_){
_start:
{
lean_object* v_res_680_; 
{
struct lean_results_1 _res = l_Lean_Meta_mkFreshBinderNameForTactic___redArg(v_binderName_675_, v_a_676_, v_a_677_, v_a_678_);
v_res_680_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_680_, 0, _res.v0);
}
lean_dec(v_a_678_);
lean_dec_ref(v_a_677_);
lean_dec_ref(v_a_676_);
return v_res_680_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_mkFreshBinderNameForTactic(lean_object* v_binderName_681_, lean_object* v_a_682_, lean_object* v_a_683_, lean_object* v_a_684_, lean_object* v_a_685_){
_start:
{
return l_Lean_Meta_mkFreshBinderNameForTactic___redArg(v_binderName_681_, v_a_682_, v_a_684_, v_a_685_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_mkFreshBinderNameForTactic___boxed(lean_object* v_binderName_689_, lean_object* v_a_690_, lean_object* v_a_691_, lean_object* v_a_692_, lean_object* v_a_693_, lean_object* v_a_694_){
_start:
{
lean_object* v_res_695_; 
{
struct lean_results_1 _res = l_Lean_Meta_mkFreshBinderNameForTactic(v_binderName_689_, v_a_690_, v_a_691_, v_a_692_, v_a_693_);
v_res_695_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_695_, 0, _res.v0);
}
lean_dec(v_a_693_);
lean_dec_ref(v_a_692_);
lean_dec(v_a_691_);
lean_dec_ref(v_a_690_);
return v_res_695_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Intro_0__Lean_Meta_mkAuxNameImp_mkAuxNameWithoutGivenName___redArg(uint8_t v_preserveBinderNames_699_, uint8_t v_hygienic_700_, lean_object* v_lctx_701_, lean_object* v_binderName_702_, lean_object* v_rest_703_, lean_object* v_a_704_, lean_object* v_a_705_){
_start:
{
lean_object* v_binderName_708_; lean_object* v___y_709_; lean_object* v___y_710_; uint8_t v___x_718_; 
v___x_718_ = l_Lean_Name_isAnonymous(v_binderName_702_);
if (v___x_718_ == 0)
{
v_binderName_708_ = v_binderName_702_;
v___y_709_ = v_a_704_;
v___y_710_ = v_a_705_;
goto v___jp_707_;
}
else
{
lean_object* v___x_719_; lean_object* v___y_720_; uint8_t v___y_721_; 
lean_dec(v_binderName_702_);
v___x_719_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Intro_0__Lean_Meta_mkAuxNameImp_mkAuxNameWithoutGivenName___redArg___closed__1));
{
struct lean_results_1 _res = l_Lean_Core_mkFreshUserName(v___x_719_, v_a_704_, v_a_705_);
v___y_720_ = _res.v0;
v___y_721_ = _res.v1;
}
if (v___y_721_ == 0)
{
v_binderName_708_ = v___y_720_;
v___y_709_ = v_a_704_;
v___y_710_ = v_a_705_;
goto v___jp_707_;
}
else
{
uint8_t v_tag_722_; 
lean_dec(v_rest_703_);
v_tag_722_ = 1;
struct lean_results_1 _res = {v___y_720_, v_tag_722_};
return _res;
}
}
v___jp_707_:
{
if (v_preserveBinderNames_699_ == 0)
{
lean_object* v___y_711_; uint8_t v___y_712_; 
{
struct lean_results_1 _res = l_Lean_Meta_mkFreshBinderNameForTacticCore___redArg(v_lctx_701_, v_binderName_708_, v_hygienic_700_, v___y_709_, v___y_710_);
v___y_711_ = _res.v0;
v___y_712_ = _res.v1;
}
if (v___y_712_ == 0)
{
lean_object* v___x_713_; uint8_t v_tag_714_; 
v___x_713_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_713_, 0, v___y_711_);
lean_ctor_set(v___x_713_, 1, v_rest_703_);
v_tag_714_ = 0;
struct lean_results_1 _res = {v___x_713_, v_tag_714_};
return _res;
}
else
{
uint8_t v_tag_715_; 
lean_dec(v_rest_703_);
v_tag_715_ = 1;
struct lean_results_1 _res = {v___y_711_, v_tag_715_};
return _res;
}
}
else
{
lean_object* v___x_716_; uint8_t v_tag_717_; 
v___x_716_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_716_, 0, v_binderName_708_);
lean_ctor_set(v___x_716_, 1, v_rest_703_);
v_tag_717_ = 0;
struct lean_results_1 _res = {v___x_716_, v_tag_717_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Intro_0__Lean_Meta_mkAuxNameImp_mkAuxNameWithoutGivenName___redArg___boxed(lean_object* v_preserveBinderNames_723_, lean_object* v_hygienic_724_, lean_object* v_lctx_725_, lean_object* v_binderName_726_, lean_object* v_rest_727_, lean_object* v_a_728_, lean_object* v_a_729_, lean_object* v_a_730_){
_start:
{
uint8_t v_preserveBinderNames_boxed_731_; uint8_t v_hygienic_boxed_732_; lean_object* v_res_733_; 
v_preserveBinderNames_boxed_731_ = lean_unbox(v_preserveBinderNames_723_);
v_hygienic_boxed_732_ = lean_unbox(v_hygienic_724_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Intro_0__Lean_Meta_mkAuxNameImp_mkAuxNameWithoutGivenName___redArg(v_preserveBinderNames_boxed_731_, v_hygienic_boxed_732_, v_lctx_725_, v_binderName_726_, v_rest_727_, v_a_728_, v_a_729_);
v_res_733_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_733_, 0, _res.v0);
}
lean_dec(v_a_729_);
lean_dec_ref(v_a_728_);
lean_dec_ref(v_lctx_725_);
return v_res_733_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Intro_0__Lean_Meta_mkAuxNameImp_mkAuxNameWithoutGivenName(uint8_t v_preserveBinderNames_734_, uint8_t v_hygienic_735_, lean_object* v_lctx_736_, lean_object* v_binderName_737_, lean_object* v_rest_738_, lean_object* v_a_739_, lean_object* v_a_740_, lean_object* v_a_741_, lean_object* v_a_742_){
_start:
{
return l___private_Lean_Meta_Tactic_Intro_0__Lean_Meta_mkAuxNameImp_mkAuxNameWithoutGivenName___redArg(v_preserveBinderNames_734_, v_hygienic_735_, v_lctx_736_, v_binderName_737_, v_rest_738_, v_a_741_, v_a_742_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Intro_0__Lean_Meta_mkAuxNameImp_mkAuxNameWithoutGivenName___boxed(lean_object* v_preserveBinderNames_746_, lean_object* v_hygienic_747_, lean_object* v_lctx_748_, lean_object* v_binderName_749_, lean_object* v_rest_750_, lean_object* v_a_751_, lean_object* v_a_752_, lean_object* v_a_753_, lean_object* v_a_754_, lean_object* v_a_755_){
_start:
{
uint8_t v_preserveBinderNames_boxed_756_; uint8_t v_hygienic_boxed_757_; lean_object* v_res_758_; 
v_preserveBinderNames_boxed_756_ = lean_unbox(v_preserveBinderNames_746_);
v_hygienic_boxed_757_ = lean_unbox(v_hygienic_747_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Intro_0__Lean_Meta_mkAuxNameImp_mkAuxNameWithoutGivenName(v_preserveBinderNames_boxed_756_, v_hygienic_boxed_757_, v_lctx_748_, v_binderName_749_, v_rest_750_, v_a_751_, v_a_752_, v_a_753_, v_a_754_);
v_res_758_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_758_, 0, _res.v0);
}
lean_dec(v_a_754_);
lean_dec_ref(v_a_753_);
lean_dec(v_a_752_);
lean_dec_ref(v_a_751_);
lean_dec_ref(v_lctx_748_);
return v_res_758_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Intro_0__Lean_Meta_mkAuxNameImp___redArg(uint8_t v_preserveBinderNames_763_, uint8_t v_hygienic_764_, uint8_t v_useNamesForExplicitOnly_765_, lean_object* v_lctx_766_, lean_object* v_binderName_767_, uint8_t v_isExplicit_768_, lean_object* v_x_769_, lean_object* v_a_770_, lean_object* v_a_771_){
_start:
{
if (!lean_is_scalar(v_x_769_))
{
lean_object* v_head_775_; lean_object* v_tail_776_; 
v_head_775_ = lean_ctor_get(v_x_769_, 0);
v_tail_776_ = lean_ctor_get(v_x_769_, 1);
if (v_useNamesForExplicitOnly_765_ == 0)
{
lean_inc(v_tail_776_);
lean_inc(v_head_775_);
lean_dec_ref_known(v_x_769_, 2);
goto v___jp_777_;
}
else
{
if (v_isExplicit_768_ == 0)
{
return l___private_Lean_Meta_Tactic_Intro_0__Lean_Meta_mkAuxNameImp_mkAuxNameWithoutGivenName___redArg(v_preserveBinderNames_763_, v_hygienic_764_, v_lctx_766_, v_binderName_767_, v_x_769_, v_a_770_, v_a_771_);
}
else
{
lean_inc(v_tail_776_);
lean_inc(v_head_775_);
lean_dec_ref_known(v_x_769_, 2);
goto v___jp_777_;
}
}
v___jp_777_:
{
lean_object* v___x_778_; uint8_t v___x_779_; 
v___x_778_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Intro_0__Lean_Meta_mkAuxNameImp___redArg___closed__1));
v___x_779_ = lean_name_eq(v_head_775_, v___x_778_);
if (v___x_779_ == 0)
{
lean_object* v___x_780_; uint8_t v_tag_781_; 
lean_dec(v_binderName_767_);
v___x_780_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_780_, 0, v_head_775_);
lean_ctor_set(v___x_780_, 1, v_tail_776_);
v_tag_781_ = 0;
struct lean_results_1 _res = {v___x_780_, v_tag_781_};
return _res;
}
else
{
lean_dec(v_head_775_);
return l___private_Lean_Meta_Tactic_Intro_0__Lean_Meta_mkAuxNameImp_mkAuxNameWithoutGivenName___redArg(v_preserveBinderNames_763_, v_hygienic_764_, v_lctx_766_, v_binderName_767_, v_tail_776_, v_a_770_, v_a_771_);
}
}
}
else
{
return l___private_Lean_Meta_Tactic_Intro_0__Lean_Meta_mkAuxNameImp_mkAuxNameWithoutGivenName___redArg(v_preserveBinderNames_763_, v_hygienic_764_, v_lctx_766_, v_binderName_767_, v_x_769_, v_a_770_, v_a_771_);
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Intro_0__Lean_Meta_mkAuxNameImp___redArg___boxed(lean_object* v_preserveBinderNames_786_, lean_object* v_hygienic_787_, lean_object* v_useNamesForExplicitOnly_788_, lean_object* v_lctx_789_, lean_object* v_binderName_790_, lean_object* v_isExplicit_791_, lean_object* v_x_792_, lean_object* v_a_793_, lean_object* v_a_794_, lean_object* v_a_795_){
_start:
{
uint8_t v_preserveBinderNames_boxed_796_; uint8_t v_hygienic_boxed_797_; uint8_t v_useNamesForExplicitOnly_boxed_798_; uint8_t v_isExplicit_boxed_799_; lean_object* v_res_800_; 
v_preserveBinderNames_boxed_796_ = lean_unbox(v_preserveBinderNames_786_);
v_hygienic_boxed_797_ = lean_unbox(v_hygienic_787_);
v_useNamesForExplicitOnly_boxed_798_ = lean_unbox(v_useNamesForExplicitOnly_788_);
v_isExplicit_boxed_799_ = lean_unbox(v_isExplicit_791_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Intro_0__Lean_Meta_mkAuxNameImp___redArg(v_preserveBinderNames_boxed_796_, v_hygienic_boxed_797_, v_useNamesForExplicitOnly_boxed_798_, v_lctx_789_, v_binderName_790_, v_isExplicit_boxed_799_, v_x_792_, v_a_793_, v_a_794_);
v_res_800_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_800_, 0, _res.v0);
}
lean_dec(v_a_794_);
lean_dec_ref(v_a_793_);
lean_dec_ref(v_lctx_789_);
return v_res_800_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Intro_0__Lean_Meta_mkAuxNameImp(uint8_t v_preserveBinderNames_801_, uint8_t v_hygienic_802_, uint8_t v_useNamesForExplicitOnly_803_, lean_object* v_lctx_804_, lean_object* v_binderName_805_, uint8_t v_isExplicit_806_, lean_object* v_x_807_, lean_object* v_a_808_, lean_object* v_a_809_, lean_object* v_a_810_, lean_object* v_a_811_){
_start:
{
return l___private_Lean_Meta_Tactic_Intro_0__Lean_Meta_mkAuxNameImp___redArg(v_preserveBinderNames_801_, v_hygienic_802_, v_useNamesForExplicitOnly_803_, v_lctx_804_, v_binderName_805_, v_isExplicit_806_, v_x_807_, v_a_810_, v_a_811_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Intro_0__Lean_Meta_mkAuxNameImp___boxed(lean_object* v_preserveBinderNames_815_, lean_object* v_hygienic_816_, lean_object* v_useNamesForExplicitOnly_817_, lean_object* v_lctx_818_, lean_object* v_binderName_819_, lean_object* v_isExplicit_820_, lean_object* v_x_821_, lean_object* v_a_822_, lean_object* v_a_823_, lean_object* v_a_824_, lean_object* v_a_825_, lean_object* v_a_826_){
_start:
{
uint8_t v_preserveBinderNames_boxed_827_; uint8_t v_hygienic_boxed_828_; uint8_t v_useNamesForExplicitOnly_boxed_829_; uint8_t v_isExplicit_boxed_830_; lean_object* v_res_831_; 
v_preserveBinderNames_boxed_827_ = lean_unbox(v_preserveBinderNames_815_);
v_hygienic_boxed_828_ = lean_unbox(v_hygienic_816_);
v_useNamesForExplicitOnly_boxed_829_ = lean_unbox(v_useNamesForExplicitOnly_817_);
v_isExplicit_boxed_830_ = lean_unbox(v_isExplicit_820_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Intro_0__Lean_Meta_mkAuxNameImp(v_preserveBinderNames_boxed_827_, v_hygienic_boxed_828_, v_useNamesForExplicitOnly_boxed_829_, v_lctx_818_, v_binderName_819_, v_isExplicit_boxed_830_, v_x_821_, v_a_822_, v_a_823_, v_a_824_, v_a_825_);
v_res_831_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_831_, 0, _res.v0);
}
lean_dec(v_a_825_);
lean_dec_ref(v_a_824_);
lean_dec(v_a_823_);
lean_dec_ref(v_a_822_);
lean_dec_ref(v_lctx_818_);
return v_res_831_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_withContext___at___00Lean_Meta_introNCore_spec__2___redArg(lean_object* v_mvarId_832_, lean_object* v_x_833_, lean_object* v___y_834_, lean_object* v___y_835_, lean_object* v___y_836_, lean_object* v___y_837_){
_start:
{
lean_object* v___y_839_; uint8_t v___y_840_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Basic_0__Lean_Meta_withMVarContextImp(lean_box(0), v_mvarId_832_, v_x_833_, v___y_834_, v___y_835_, v___y_836_, v___y_837_);
v___y_839_ = _res.v0;
v___y_840_ = _res.v1;
}
if (v___y_840_ == 0)
{
uint8_t v_tag_841_; 
v_tag_841_ = 0;
struct lean_results_1 _res = {v___y_839_, v_tag_841_};
return _res;
}
else
{
uint8_t v_tag_842_; 
v_tag_842_ = 1;
struct lean_results_1 _res = {v___y_839_, v_tag_842_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00Lean_Meta_introNCore_spec__2___redArg___boxed(lean_object* v_mvarId_843_, lean_object* v_x_844_, lean_object* v___y_845_, lean_object* v___y_846_, lean_object* v___y_847_, lean_object* v___y_848_, lean_object* v___y_849_){
_start:
{
lean_object* v_res_850_; 
{
struct lean_results_1 _res = l_Lean_MVarId_withContext___at___00Lean_Meta_introNCore_spec__2___redArg(v_mvarId_843_, v_x_844_, v___y_845_, v___y_846_, v___y_847_, v___y_848_);
v_res_850_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_850_, 0, _res.v0);
}
lean_dec(v___y_848_);
lean_dec_ref(v___y_847_);
lean_dec(v___y_846_);
lean_dec_ref(v___y_845_);
return v_res_850_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_withContext___at___00Lean_Meta_introNCore_spec__2(lean_object* v_00_u03b1_851_, lean_object* v_mvarId_852_, lean_object* v_x_853_, lean_object* v___y_854_, lean_object* v___y_855_, lean_object* v___y_856_, lean_object* v___y_857_){
_start:
{
return l_Lean_MVarId_withContext___at___00Lean_Meta_introNCore_spec__2___redArg(v_mvarId_852_, v_x_853_, v___y_854_, v___y_855_, v___y_856_, v___y_857_);
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00Lean_Meta_introNCore_spec__2___boxed(lean_object* v_00_u03b1_861_, lean_object* v_mvarId_862_, lean_object* v_x_863_, lean_object* v___y_864_, lean_object* v___y_865_, lean_object* v___y_866_, lean_object* v___y_867_, lean_object* v___y_868_){
_start:
{
lean_object* v_res_869_; 
{
struct lean_results_1 _res = l_Lean_MVarId_withContext___at___00Lean_Meta_introNCore_spec__2(v_00_u03b1_861_, v_mvarId_862_, v_x_863_, v___y_864_, v___y_865_, v___y_866_, v___y_867_);
v_res_869_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_869_, 0, _res.v0);
}
lean_dec(v___y_867_);
lean_dec_ref(v___y_866_);
lean_dec(v___y_865_);
lean_dec_ref(v___y_864_);
return v_res_869_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_introNCore_spec__1(size_t v_sz_870_, size_t v_i_871_, lean_object* v_bs_872_){
_start:
{
uint8_t v___x_873_; 
v___x_873_ = lean_usize_dec_lt(v_i_871_, v_sz_870_);
if (v___x_873_ == 0)
{
return v_bs_872_;
}
else
{
lean_object* v_v_874_; lean_object* v___x_875_; lean_object* v_bs_x27_876_; lean_object* v___x_877_; size_t v___x_878_; size_t v___x_879_; lean_object* v___x_880_; 
v_v_874_ = lean_array_uget(v_bs_872_, v_i_871_);
v___x_875_ = lean_unsigned_to_nat(0u);
v_bs_x27_876_ = lean_array_uset(v_bs_872_, v_i_871_, v___x_875_);
v___x_877_ = l_Lean_Expr_fvarId_x21(v_v_874_);
lean_dec(v_v_874_);
v___x_878_ = ((size_t)1ULL);
v___x_879_ = lean_usize_add(v_i_871_, v___x_878_);
v___x_880_ = lean_array_uset(v_bs_x27_876_, v_i_871_, v___x_877_);
v_i_871_ = v___x_879_;
v_bs_872_ = v___x_880_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_introNCore_spec__1___boxed(lean_object* v_sz_882_, lean_object* v_i_883_, lean_object* v_bs_884_){
_start:
{
size_t v_sz_boxed_885_; size_t v_i_boxed_886_; lean_object* v_res_887_; 
v_sz_boxed_885_ = lean_unbox_usize(v_sz_882_);
lean_dec(v_sz_882_);
v_i_boxed_886_ = lean_unbox_usize(v_i_883_);
lean_dec(v_i_883_);
v_res_887_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_introNCore_spec__1(v_sz_boxed_885_, v_i_boxed_886_, v_bs_884_);
return v_res_887_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_instantiateMVars___at___00__private_Lean_Meta_Tactic_Intro_0__Lean_Meta_introNImp_loop___at___00Lean_Meta_introNCore_spec__0_spec__4___redArg(lean_object* v_e_888_, lean_object* v___y_889_){
_start:
{
uint8_t v___x_891_; 
v___x_891_ = l_Lean_Expr_hasMVar(v_e_888_);
if (v___x_891_ == 0)
{
uint8_t v_tag_892_; 
v_tag_892_ = 0;
struct lean_results_1 _res = {v_e_888_, v_tag_892_};
return _res;
}
else
{
lean_object* v___x_893_; lean_object* v_mctx_894_; lean_object* v___x_895_; lean_object* v_fst_896_; lean_object* v_snd_897_; lean_object* v___x_898_; lean_object* v_cache_899_; lean_object* v_zetaDeltaFVarIds_900_; lean_object* v_postponed_901_; lean_object* v_diag_902_; lean_object* v___x_904_; uint8_t v_isShared_905_; uint8_t v_isSharedCheck_911_; 
v___x_893_ = lean_st_ref_get(v___y_889_);
v_mctx_894_ = lean_ctor_get(v___x_893_, 0);
lean_inc_ref(v_mctx_894_);
lean_dec(v___x_893_);
v___x_895_ = l_Lean_instantiateExprMVars___at___00Lean_instantiateMVarsCore_spec__0(v_e_888_, v_mctx_894_);
v_fst_896_ = lean_ctor_get(v___x_895_, 0);
lean_inc(v_fst_896_);
v_snd_897_ = lean_ctor_get(v___x_895_, 1);
lean_inc(v_snd_897_);
lean_dec_ref(v___x_895_);
v___x_898_ = lean_st_ref_take(v___y_889_);
v_cache_899_ = lean_ctor_get(v___x_898_, 1);
v_zetaDeltaFVarIds_900_ = lean_ctor_get(v___x_898_, 2);
v_postponed_901_ = lean_ctor_get(v___x_898_, 3);
v_diag_902_ = lean_ctor_get(v___x_898_, 4);
v_isSharedCheck_911_ = !lean_is_exclusive(v___x_898_);
if (v_isSharedCheck_911_ == 0)
{
lean_object* v_unused_912_; 
v_unused_912_ = lean_ctor_get(v___x_898_, 0);
lean_dec(v_unused_912_);
v___x_904_ = v___x_898_;
v_isShared_905_ = v_isSharedCheck_911_;
goto v_resetjp_903_;
}
else
{
lean_inc(v_diag_902_);
lean_inc(v_postponed_901_);
lean_inc(v_zetaDeltaFVarIds_900_);
lean_inc(v_cache_899_);
lean_dec(v___x_898_);
v___x_904_ = lean_box(0);
v_isShared_905_ = v_isSharedCheck_911_;
goto v_resetjp_903_;
}
v_resetjp_903_:
{
lean_object* v___x_907_; 
if (v_isShared_905_ == 0)
{
lean_ctor_set(v___x_904_, 0, v_snd_897_);
v___x_907_ = v___x_904_;
goto v_reusejp_906_;
}
else
{
lean_object* v_reuseFailAlloc_910_; 
v_reuseFailAlloc_910_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_910_, 0, v_snd_897_);
lean_ctor_set(v_reuseFailAlloc_910_, 1, v_cache_899_);
lean_ctor_set(v_reuseFailAlloc_910_, 2, v_zetaDeltaFVarIds_900_);
lean_ctor_set(v_reuseFailAlloc_910_, 3, v_postponed_901_);
lean_ctor_set(v_reuseFailAlloc_910_, 4, v_diag_902_);
v___x_907_ = v_reuseFailAlloc_910_;
goto v_reusejp_906_;
}
v_reusejp_906_:
{
lean_object* v___x_908_; uint8_t v_tag_909_; 
v___x_908_ = lean_st_ref_put(v___y_889_, v___x_907_);
v_tag_909_ = 0;
struct lean_results_1 _res = {v_fst_896_, v_tag_909_};
return _res;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00__private_Lean_Meta_Tactic_Intro_0__Lean_Meta_introNImp_loop___at___00Lean_Meta_introNCore_spec__0_spec__4___redArg___boxed(lean_object* v_e_913_, lean_object* v___y_914_, lean_object* v___y_915_){
_start:
{
lean_object* v_res_916_; 
{
struct lean_results_1 _res = l_Lean_instantiateMVars___at___00__private_Lean_Meta_Tactic_Intro_0__Lean_Meta_introNImp_loop___at___00Lean_Meta_introNCore_spec__0_spec__4___redArg(v_e_913_, v___y_914_);
v_res_916_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_916_, 0, _res.v0);
}
lean_dec(v___y_914_);
return v_res_916_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_mkFreshId___at___00Lean_mkFreshFVarId___at___00__private_Lean_Meta_Tactic_Intro_0__Lean_Meta_introNImp_loop___at___00Lean_Meta_introNCore_spec__0_spec__3_spec__7___redArg(lean_object* v___y_917_){
_start:
{
lean_object* v___x_919_; lean_object* v_ngen_920_; lean_object* v_namePrefix_921_; lean_object* v_idx_922_; lean_object* v___x_924_; uint8_t v_isShared_925_; uint8_t v_isSharedCheck_952_; 
v___x_919_ = lean_st_ref_get(v___y_917_);
v_ngen_920_ = lean_ctor_get(v___x_919_, 2);
lean_inc_ref(v_ngen_920_);
lean_dec(v___x_919_);
v_namePrefix_921_ = lean_ctor_get(v_ngen_920_, 0);
v_idx_922_ = lean_ctor_get(v_ngen_920_, 1);
v_isSharedCheck_952_ = !lean_is_exclusive(v_ngen_920_);
if (v_isSharedCheck_952_ == 0)
{
v___x_924_ = v_ngen_920_;
v_isShared_925_ = v_isSharedCheck_952_;
goto v_resetjp_923_;
}
else
{
lean_inc(v_idx_922_);
lean_inc(v_namePrefix_921_);
lean_dec(v_ngen_920_);
v___x_924_ = lean_box(0);
v_isShared_925_ = v_isSharedCheck_952_;
goto v_resetjp_923_;
}
v_resetjp_923_:
{
lean_object* v_r_926_; lean_object* v___x_927_; lean_object* v___x_928_; lean_object* v___x_930_; 
lean_inc(v_idx_922_);
lean_inc(v_namePrefix_921_);
v_r_926_ = l_Lean_Name_num___override(v_namePrefix_921_, v_idx_922_);
v___x_927_ = lean_unsigned_to_nat(1u);
v___x_928_ = lean_nat_add(v_idx_922_, v___x_927_);
lean_dec(v_idx_922_);
if (v_isShared_925_ == 0)
{
lean_ctor_set(v___x_924_, 1, v___x_928_);
v___x_930_ = v___x_924_;
goto v_reusejp_929_;
}
else
{
lean_object* v_reuseFailAlloc_951_; 
v_reuseFailAlloc_951_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_951_, 0, v_namePrefix_921_);
lean_ctor_set(v_reuseFailAlloc_951_, 1, v___x_928_);
v___x_930_ = v_reuseFailAlloc_951_;
goto v_reusejp_929_;
}
v_reusejp_929_:
{
lean_object* v___x_931_; lean_object* v_env_932_; lean_object* v_nextMacroScope_933_; lean_object* v_auxDeclNGen_934_; lean_object* v_traceState_935_; lean_object* v_cache_936_; lean_object* v_recordedDeps_937_; lean_object* v_messages_938_; lean_object* v_infoState_939_; lean_object* v_snapshotTasks_940_; lean_object* v___x_942_; uint8_t v_isShared_943_; uint8_t v_isSharedCheck_949_; 
v___x_931_ = lean_st_ref_take(v___y_917_);
v_env_932_ = lean_ctor_get(v___x_931_, 0);
v_nextMacroScope_933_ = lean_ctor_get(v___x_931_, 1);
v_auxDeclNGen_934_ = lean_ctor_get(v___x_931_, 3);
v_traceState_935_ = lean_ctor_get(v___x_931_, 4);
v_cache_936_ = lean_ctor_get(v___x_931_, 5);
v_recordedDeps_937_ = lean_ctor_get(v___x_931_, 6);
v_messages_938_ = lean_ctor_get(v___x_931_, 7);
v_infoState_939_ = lean_ctor_get(v___x_931_, 8);
v_snapshotTasks_940_ = lean_ctor_get(v___x_931_, 9);
v_isSharedCheck_949_ = !lean_is_exclusive(v___x_931_);
if (v_isSharedCheck_949_ == 0)
{
lean_object* v_unused_950_; 
v_unused_950_ = lean_ctor_get(v___x_931_, 2);
lean_dec(v_unused_950_);
v___x_942_ = v___x_931_;
v_isShared_943_ = v_isSharedCheck_949_;
goto v_resetjp_941_;
}
else
{
lean_inc(v_snapshotTasks_940_);
lean_inc(v_infoState_939_);
lean_inc(v_messages_938_);
lean_inc(v_recordedDeps_937_);
lean_inc(v_cache_936_);
lean_inc(v_traceState_935_);
lean_inc(v_auxDeclNGen_934_);
lean_inc(v_nextMacroScope_933_);
lean_inc(v_env_932_);
lean_dec(v___x_931_);
v___x_942_ = lean_box(0);
v_isShared_943_ = v_isSharedCheck_949_;
goto v_resetjp_941_;
}
v_resetjp_941_:
{
lean_object* v___x_945_; 
if (v_isShared_943_ == 0)
{
lean_ctor_set(v___x_942_, 2, v___x_930_);
v___x_945_ = v___x_942_;
goto v_reusejp_944_;
}
else
{
lean_object* v_reuseFailAlloc_948_; 
v_reuseFailAlloc_948_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_948_, 0, v_env_932_);
lean_ctor_set(v_reuseFailAlloc_948_, 1, v_nextMacroScope_933_);
lean_ctor_set(v_reuseFailAlloc_948_, 2, v___x_930_);
lean_ctor_set(v_reuseFailAlloc_948_, 3, v_auxDeclNGen_934_);
lean_ctor_set(v_reuseFailAlloc_948_, 4, v_traceState_935_);
lean_ctor_set(v_reuseFailAlloc_948_, 5, v_cache_936_);
lean_ctor_set(v_reuseFailAlloc_948_, 6, v_recordedDeps_937_);
lean_ctor_set(v_reuseFailAlloc_948_, 7, v_messages_938_);
lean_ctor_set(v_reuseFailAlloc_948_, 8, v_infoState_939_);
lean_ctor_set(v_reuseFailAlloc_948_, 9, v_snapshotTasks_940_);
v___x_945_ = v_reuseFailAlloc_948_;
goto v_reusejp_944_;
}
v_reusejp_944_:
{
lean_object* v___x_946_; uint8_t v_tag_947_; 
v___x_946_ = lean_st_ref_put(v___y_917_, v___x_945_);
v_tag_947_ = 0;
struct lean_results_1 _res = {v_r_926_, v_tag_947_};
return _res;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_mkFreshId___at___00Lean_mkFreshFVarId___at___00__private_Lean_Meta_Tactic_Intro_0__Lean_Meta_introNImp_loop___at___00Lean_Meta_introNCore_spec__0_spec__3_spec__7___redArg___boxed(lean_object* v___y_953_, lean_object* v___y_954_){
_start:
{
lean_object* v_res_955_; 
{
struct lean_results_1 _res = l_Lean_mkFreshId___at___00Lean_mkFreshFVarId___at___00__private_Lean_Meta_Tactic_Intro_0__Lean_Meta_introNImp_loop___at___00Lean_Meta_introNCore_spec__0_spec__3_spec__7___redArg(v___y_953_);
v_res_955_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_955_, 0, _res.v0);
}
lean_dec(v___y_953_);
return v_res_955_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_mkFreshFVarId___at___00__private_Lean_Meta_Tactic_Intro_0__Lean_Meta_introNImp_loop___at___00Lean_Meta_introNCore_spec__0_spec__3(lean_object* v___y_956_, lean_object* v___y_957_, lean_object* v___y_958_, lean_object* v___y_959_){
_start:
{
lean_object* v___y_961_; uint8_t v___y_962_; uint8_t v_tag_963_; 
{
struct lean_results_1 _res = l_Lean_mkFreshId___at___00Lean_mkFreshFVarId___at___00__private_Lean_Meta_Tactic_Intro_0__Lean_Meta_introNImp_loop___at___00Lean_Meta_introNCore_spec__0_spec__3_spec__7___redArg(v___y_959_);
v___y_961_ = _res.v0;
v___y_962_ = _res.v1;
}
v_tag_963_ = 0;
struct lean_results_1 _res = {v___y_961_, v_tag_963_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_mkFreshFVarId___at___00__private_Lean_Meta_Tactic_Intro_0__Lean_Meta_introNImp_loop___at___00Lean_Meta_introNCore_spec__0_spec__3___boxed(lean_object* v___y_964_, lean_object* v___y_965_, lean_object* v___y_966_, lean_object* v___y_967_, lean_object* v___y_968_){
_start:
{
lean_object* v_res_969_; 
{
struct lean_results_1 _res = l_Lean_mkFreshFVarId___at___00__private_Lean_Meta_Tactic_Intro_0__Lean_Meta_introNImp_loop___at___00Lean_Meta_introNCore_spec__0_spec__3(v___y_964_, v___y_965_, v___y_966_, v___y_967_);
v_res_969_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_969_, 0, _res.v0);
}
lean_dec(v___y_967_);
lean_dec_ref(v___y_966_);
lean_dec(v___y_965_);
lean_dec_ref(v___y_964_);
return v_res_969_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Basic_0__Lean_Meta_withNewLocalInstancesImpAux___at___00Lean_Meta_withNewLocalInstances___at___00__private_Lean_Meta_Tactic_Intro_0__Lean_Meta_introNImp_loop___at___00Lean_Meta_introNCore_spec__0_spec__1_spec__4___redArg(lean_object* v_fvars_970_, lean_object* v_j_971_, lean_object* v_x_972_, lean_object* v___y_973_, lean_object* v___y_974_, lean_object* v___y_975_, lean_object* v___y_976_){
_start:
{
lean_object* v___y_978_; uint8_t v___y_979_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Basic_0__Lean_Meta_withNewLocalInstancesImp(lean_box(0), v_fvars_970_, v_j_971_, v_x_972_, v___y_973_, v___y_974_, v___y_975_, v___y_976_);
v___y_978_ = _res.v0;
v___y_979_ = _res.v1;
}
if (v___y_979_ == 0)
{
uint8_t v_tag_980_; 
v_tag_980_ = 0;
struct lean_results_1 _res = {v___y_978_, v_tag_980_};
return _res;
}
else
{
uint8_t v_tag_981_; 
v_tag_981_ = 1;
struct lean_results_1 _res = {v___y_978_, v_tag_981_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Basic_0__Lean_Meta_withNewLocalInstancesImpAux___at___00Lean_Meta_withNewLocalInstances___at___00__private_Lean_Meta_Tactic_Intro_0__Lean_Meta_introNImp_loop___at___00Lean_Meta_introNCore_spec__0_spec__1_spec__4___redArg___boxed(lean_object* v_fvars_982_, lean_object* v_j_983_, lean_object* v_x_984_, lean_object* v___y_985_, lean_object* v___y_986_, lean_object* v___y_987_, lean_object* v___y_988_, lean_object* v___y_989_){
_start:
{
lean_object* v_res_990_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Basic_0__Lean_Meta_withNewLocalInstancesImpAux___at___00Lean_Meta_withNewLocalInstances___at___00__private_Lean_Meta_Tactic_Intro_0__Lean_Meta_introNImp_loop___at___00Lean_Meta_introNCore_spec__0_spec__1_spec__4___redArg(v_fvars_982_, v_j_983_, v_x_984_, v___y_985_, v___y_986_, v___y_987_, v___y_988_);
v_res_990_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_990_, 0, _res.v0);
}
lean_dec(v___y_988_);
lean_dec_ref(v___y_987_);
lean_dec(v___y_986_);
lean_dec_ref(v___y_985_);
return v_res_990_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withNewLocalInstances___at___00__private_Lean_Meta_Tactic_Intro_0__Lean_Meta_introNImp_loop___at___00Lean_Meta_introNCore_spec__0_spec__1___redArg(lean_object* v_fvars_991_, lean_object* v_j_992_, lean_object* v_x_993_, lean_object* v___y_994_, lean_object* v___y_995_, lean_object* v___y_996_, lean_object* v___y_997_){
_start:
{
lean_object* v___y_999_; uint8_t v___y_1000_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Basic_0__Lean_Meta_withNewLocalInstancesImpAux___at___00Lean_Meta_withNewLocalInstances___at___00__private_Lean_Meta_Tactic_Intro_0__Lean_Meta_introNImp_loop___at___00Lean_Meta_introNCore_spec__0_spec__1_spec__4___redArg(v_fvars_991_, v_j_992_, v_x_993_, v___y_994_, v___y_995_, v___y_996_, v___y_997_);
v___y_999_ = _res.v0;
v___y_1000_ = _res.v1;
}
if (v___y_1000_ == 0)
{
uint8_t v_tag_1001_; 
v_tag_1001_ = 0;
struct lean_results_1 _res = {v___y_999_, v_tag_1001_};
return _res;
}
else
{
uint8_t v_tag_1002_; 
v_tag_1002_ = 1;
struct lean_results_1 _res = {v___y_999_, v_tag_1002_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withNewLocalInstances___at___00__private_Lean_Meta_Tactic_Intro_0__Lean_Meta_introNImp_loop___at___00Lean_Meta_introNCore_spec__0_spec__1___redArg___boxed(lean_object* v_fvars_1003_, lean_object* v_j_1004_, lean_object* v_x_1005_, lean_object* v___y_1006_, lean_object* v___y_1007_, lean_object* v___y_1008_, lean_object* v___y_1009_, lean_object* v___y_1010_){
_start:
{
lean_object* v_res_1011_; 
{
struct lean_results_1 _res = l_Lean_Meta_withNewLocalInstances___at___00__private_Lean_Meta_Tactic_Intro_0__Lean_Meta_introNImp_loop___at___00Lean_Meta_introNCore_spec__0_spec__1___redArg(v_fvars_1003_, v_j_1004_, v_x_1005_, v___y_1006_, v___y_1007_, v___y_1008_, v___y_1009_);
v_res_1011_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1011_, 0, _res.v0);
}
lean_dec(v___y_1009_);
lean_dec_ref(v___y_1008_);
lean_dec(v___y_1007_);
lean_dec_ref(v___y_1006_);
return v_res_1011_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withNewLocalInstances___at___00__private_Lean_Meta_Tactic_Intro_0__Lean_Meta_introNImp_loop___at___00Lean_Meta_introNCore_spec__0_spec__1(lean_object* v_00_u03b1_1012_, lean_object* v_fvars_1013_, lean_object* v_j_1014_, lean_object* v_x_1015_, lean_object* v___y_1016_, lean_object* v___y_1017_, lean_object* v___y_1018_, lean_object* v___y_1019_){
_start:
{
return l_Lean_Meta_withNewLocalInstances___at___00__private_Lean_Meta_Tactic_Intro_0__Lean_Meta_introNImp_loop___at___00Lean_Meta_introNCore_spec__0_spec__1___redArg(v_fvars_1013_, v_j_1014_, v_x_1015_, v___y_1016_, v___y_1017_, v___y_1018_, v___y_1019_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withNewLocalInstances___at___00__private_Lean_Meta_Tactic_Intro_0__Lean_Meta_introNImp_loop___at___00Lean_Meta_introNCore_spec__0_spec__1___boxed(lean_object* v_00_u03b1_1023_, lean_object* v_fvars_1024_, lean_object* v_j_1025_, lean_object* v_x_1026_, lean_object* v___y_1027_, lean_object* v___y_1028_, lean_object* v___y_1029_, lean_object* v___y_1030_, lean_object* v___y_1031_){
_start:
{
lean_object* v_res_1032_; 
{
struct lean_results_1 _res = l_Lean_Meta_withNewLocalInstances___at___00__private_Lean_Meta_Tactic_Intro_0__Lean_Meta_introNImp_loop___at___00Lean_Meta_introNCore_spec__0_spec__1(v_00_u03b1_1023_, v_fvars_1024_, v_j_1025_, v_x_1026_, v___y_1027_, v___y_1028_, v___y_1029_, v___y_1030_);
v_res_1032_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1032_, 0, _res.v0);
}
lean_dec(v___y_1030_);
lean_dec_ref(v___y_1029_);
lean_dec(v___y_1028_);
lean_dec_ref(v___y_1027_);
return v_res_1032_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Intro_0__Lean_Meta_introNImp_loop___at___00Lean_Meta_introNCore_spec__0_spec__0_spec__2_spec__6_spec__11_spec__12___redArg(lean_object* v_x_1033_, lean_object* v_x_1034_, lean_object* v_x_1035_, lean_object* v_x_1036_){
_start:
{
lean_object* v_ks_1037_; lean_object* v_vs_1038_; lean_object* v___x_1040_; uint8_t v_isShared_1041_; uint8_t v_isSharedCheck_1062_; 
v_ks_1037_ = lean_ctor_get(v_x_1033_, 0);
v_vs_1038_ = lean_ctor_get(v_x_1033_, 1);
v_isSharedCheck_1062_ = !lean_is_exclusive(v_x_1033_);
if (v_isSharedCheck_1062_ == 0)
{
v___x_1040_ = v_x_1033_;
v_isShared_1041_ = v_isSharedCheck_1062_;
goto v_resetjp_1039_;
}
else
{
lean_inc(v_vs_1038_);
lean_inc(v_ks_1037_);
lean_dec(v_x_1033_);
v___x_1040_ = lean_box(0);
v_isShared_1041_ = v_isSharedCheck_1062_;
goto v_resetjp_1039_;
}
v_resetjp_1039_:
{
lean_object* v___x_1042_; uint8_t v___x_1043_; 
v___x_1042_ = lean_array_get_size(v_ks_1037_);
v___x_1043_ = lean_nat_dec_lt(v_x_1034_, v___x_1042_);
if (v___x_1043_ == 0)
{
lean_object* v___x_1044_; lean_object* v___x_1045_; lean_object* v___x_1047_; 
lean_dec(v_x_1034_);
v___x_1044_ = lean_array_push(v_ks_1037_, v_x_1035_);
v___x_1045_ = lean_array_push(v_vs_1038_, v_x_1036_);
if (v_isShared_1041_ == 0)
{
lean_ctor_set(v___x_1040_, 1, v___x_1045_);
lean_ctor_set(v___x_1040_, 0, v___x_1044_);
v___x_1047_ = v___x_1040_;
goto v_reusejp_1046_;
}
else
{
lean_object* v_reuseFailAlloc_1048_; 
v_reuseFailAlloc_1048_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1048_, 0, v___x_1044_);
lean_ctor_set(v_reuseFailAlloc_1048_, 1, v___x_1045_);
v___x_1047_ = v_reuseFailAlloc_1048_;
goto v_reusejp_1046_;
}
v_reusejp_1046_:
{
return v___x_1047_;
}
}
else
{
lean_object* v_k_x27_1049_; uint8_t v___x_1050_; 
v_k_x27_1049_ = lean_array_fget_borrowed(v_ks_1037_, v_x_1034_);
v___x_1050_ = l_Lean_instBEqMVarId_beq(v_x_1035_, v_k_x27_1049_);
if (v___x_1050_ == 0)
{
lean_object* v___x_1052_; 
if (v_isShared_1041_ == 0)
{
v___x_1052_ = v___x_1040_;
goto v_reusejp_1051_;
}
else
{
lean_object* v_reuseFailAlloc_1056_; 
v_reuseFailAlloc_1056_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1056_, 0, v_ks_1037_);
lean_ctor_set(v_reuseFailAlloc_1056_, 1, v_vs_1038_);
v___x_1052_ = v_reuseFailAlloc_1056_;
goto v_reusejp_1051_;
}
v_reusejp_1051_:
{
lean_object* v___x_1053_; lean_object* v___x_1054_; 
v___x_1053_ = lean_unsigned_to_nat(1u);
v___x_1054_ = lean_nat_add(v_x_1034_, v___x_1053_);
lean_dec(v_x_1034_);
v_x_1033_ = v___x_1052_;
v_x_1034_ = v___x_1054_;
goto _start;
}
}
else
{
lean_object* v___x_1057_; lean_object* v___x_1058_; lean_object* v___x_1060_; 
v___x_1057_ = lean_array_fset(v_ks_1037_, v_x_1034_, v_x_1035_);
v___x_1058_ = lean_array_fset(v_vs_1038_, v_x_1034_, v_x_1036_);
lean_dec(v_x_1034_);
if (v_isShared_1041_ == 0)
{
lean_ctor_set(v___x_1040_, 1, v___x_1058_);
lean_ctor_set(v___x_1040_, 0, v___x_1057_);
v___x_1060_ = v___x_1040_;
goto v_reusejp_1059_;
}
else
{
lean_object* v_reuseFailAlloc_1061_; 
v_reuseFailAlloc_1061_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1061_, 0, v___x_1057_);
lean_ctor_set(v_reuseFailAlloc_1061_, 1, v___x_1058_);
v___x_1060_ = v_reuseFailAlloc_1061_;
goto v_reusejp_1059_;
}
v_reusejp_1059_:
{
return v___x_1060_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Intro_0__Lean_Meta_introNImp_loop___at___00Lean_Meta_introNCore_spec__0_spec__0_spec__2_spec__6_spec__11___redArg(lean_object* v_n_1063_, lean_object* v_k_1064_, lean_object* v_v_1065_){
_start:
{
lean_object* v___x_1066_; lean_object* v___x_1067_; 
v___x_1066_ = lean_unsigned_to_nat(0u);
v___x_1067_ = l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Intro_0__Lean_Meta_introNImp_loop___at___00Lean_Meta_introNCore_spec__0_spec__0_spec__2_spec__6_spec__11_spec__12___redArg(v_n_1063_, v___x_1066_, v_k_1064_, v_v_1065_);
return v___x_1067_;
}
}
static lean_object* _init_l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Intro_0__Lean_Meta_introNImp_loop___at___00Lean_Meta_introNCore_spec__0_spec__0_spec__2_spec__6___redArg___closed__0(void){
_start:
{
lean_object* v___x_1068_; 
v___x_1068_ = l_Lean_PersistentHashMap_mkEmptyEntries___redArg();
return v___x_1068_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Intro_0__Lean_Meta_introNImp_loop___at___00Lean_Meta_introNCore_spec__0_spec__0_spec__2_spec__6___redArg(lean_object* v_x_1069_, size_t v_x_1070_, size_t v_x_1071_, lean_object* v_x_1072_, lean_object* v_x_1073_){
_start:
{
if (lean_ptr_tag(v_x_1069_) == 0)
{
lean_object* v_es_1074_; size_t v___x_1075_; size_t v___x_1076_; lean_object* v_j_1077_; lean_object* v___x_1078_; uint8_t v___x_1079_; 
v_es_1074_ = lean_ctor_get(v_x_1069_, 0);
v___x_1075_ = ((size_t)31ULL);
v___x_1076_ = lean_usize_land(v_x_1070_, v___x_1075_);
v_j_1077_ = lean_usize_to_nat(v___x_1076_);
v___x_1078_ = lean_array_get_size(v_es_1074_);
v___x_1079_ = lean_nat_dec_lt(v_j_1077_, v___x_1078_);
if (v___x_1079_ == 0)
{
lean_dec(v_j_1077_);
lean_dec(v_x_1073_);
lean_dec(v_x_1072_);
return v_x_1069_;
}
else
{
lean_object* v___x_1081_; uint8_t v_isShared_1082_; uint8_t v_isSharedCheck_1119_; 
lean_inc_ref(v_es_1074_);
v_isSharedCheck_1119_ = !lean_is_exclusive(v_x_1069_);
if (v_isSharedCheck_1119_ == 0)
{
lean_object* v_unused_1120_; 
v_unused_1120_ = lean_ctor_get(v_x_1069_, 0);
lean_dec(v_unused_1120_);
v___x_1081_ = v_x_1069_;
v_isShared_1082_ = v_isSharedCheck_1119_;
goto v_resetjp_1080_;
}
else
{
lean_dec(v_x_1069_);
v___x_1081_ = lean_box(0);
v_isShared_1082_ = v_isSharedCheck_1119_;
goto v_resetjp_1080_;
}
v_resetjp_1080_:
{
lean_object* v_xs_1083_; lean_object* v_v_1084_; lean_object* v___x_1085_; lean_object* v_xs_x27_1086_; lean_object* v___y_1088_; 
v_xs_1083_ = lean_ensure_exclusive_array(v_es_1074_);
v_v_1084_ = lean_array_fget_borrowed(v_xs_1083_, v_j_1077_);
v___x_1085_ = lean_box(0);
v_xs_x27_1086_ = lean_array_fset_exclusive_no_dec(v_xs_1083_, v_j_1077_, v___x_1085_);
switch(lean_obj_tag(v_v_1084_))
{
case 0:
{
lean_object* v_key_1093_; lean_object* v_val_1094_; lean_object* v___x_1096_; uint8_t v_isShared_1097_; uint8_t v_isSharedCheck_1104_; 
v_key_1093_ = lean_ctor_get(v_v_1084_, 0);
v_val_1094_ = lean_ctor_get(v_v_1084_, 1);
v_isSharedCheck_1104_ = !lean_is_exclusive(v_v_1084_);
if (v_isSharedCheck_1104_ == 0)
{
v___x_1096_ = v_v_1084_;
v_isShared_1097_ = v_isSharedCheck_1104_;
goto v_resetjp_1095_;
}
else
{
lean_inc(v_val_1094_);
lean_inc(v_key_1093_);
lean_dec(v_v_1084_);
v___x_1096_ = lean_box(0);
v_isShared_1097_ = v_isSharedCheck_1104_;
goto v_resetjp_1095_;
}
v_resetjp_1095_:
{
uint8_t v___x_1098_; 
v___x_1098_ = l_Lean_instBEqMVarId_beq(v_x_1072_, v_key_1093_);
if (v___x_1098_ == 0)
{
lean_object* v___x_1099_; lean_object* v___x_1100_; 
lean_del_object(v___x_1096_);
v___x_1099_ = l_Lean_PersistentHashMap_mkCollisionNode___redArg(v_key_1093_, v_val_1094_, v_x_1072_, v_x_1073_);
v___x_1100_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1100_, 0, v___x_1099_);
v___y_1088_ = v___x_1100_;
goto v___jp_1087_;
}
else
{
lean_object* v___x_1102_; 
lean_dec(v_val_1094_);
lean_dec(v_key_1093_);
if (v_isShared_1097_ == 0)
{
lean_ctor_set(v___x_1096_, 1, v_x_1073_);
lean_ctor_set(v___x_1096_, 0, v_x_1072_);
v___x_1102_ = v___x_1096_;
goto v_reusejp_1101_;
}
else
{
lean_object* v_reuseFailAlloc_1103_; 
v_reuseFailAlloc_1103_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1103_, 0, v_x_1072_);
lean_ctor_set(v_reuseFailAlloc_1103_, 1, v_x_1073_);
v___x_1102_ = v_reuseFailAlloc_1103_;
goto v_reusejp_1101_;
}
v_reusejp_1101_:
{
v___y_1088_ = v___x_1102_;
goto v___jp_1087_;
}
}
}
}
case 1:
{
lean_object* v_node_1105_; lean_object* v___x_1107_; uint8_t v_isShared_1108_; uint8_t v_isSharedCheck_1117_; 
v_node_1105_ = lean_ctor_get(v_v_1084_, 0);
v_isSharedCheck_1117_ = !lean_is_exclusive(v_v_1084_);
if (v_isSharedCheck_1117_ == 0)
{
v___x_1107_ = v_v_1084_;
v_isShared_1108_ = v_isSharedCheck_1117_;
goto v_resetjp_1106_;
}
else
{
lean_inc(v_node_1105_);
lean_dec(v_v_1084_);
v___x_1107_ = lean_box(0);
v_isShared_1108_ = v_isSharedCheck_1117_;
goto v_resetjp_1106_;
}
v_resetjp_1106_:
{
size_t v___x_1109_; size_t v___x_1110_; size_t v___x_1111_; size_t v___x_1112_; lean_object* v___x_1113_; lean_object* v___x_1115_; 
v___x_1109_ = ((size_t)5ULL);
v___x_1110_ = lean_usize_shift_right(v_x_1070_, v___x_1109_);
v___x_1111_ = ((size_t)1ULL);
v___x_1112_ = lean_usize_add(v_x_1071_, v___x_1111_);
v___x_1113_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Intro_0__Lean_Meta_introNImp_loop___at___00Lean_Meta_introNCore_spec__0_spec__0_spec__2_spec__6___redArg(v_node_1105_, v___x_1110_, v___x_1112_, v_x_1072_, v_x_1073_);
if (v_isShared_1108_ == 0)
{
lean_ctor_set(v___x_1107_, 0, v___x_1113_);
v___x_1115_ = v___x_1107_;
goto v_reusejp_1114_;
}
else
{
lean_object* v_reuseFailAlloc_1116_; 
v_reuseFailAlloc_1116_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1116_, 0, v___x_1113_);
v___x_1115_ = v_reuseFailAlloc_1116_;
goto v_reusejp_1114_;
}
v_reusejp_1114_:
{
v___y_1088_ = v___x_1115_;
goto v___jp_1087_;
}
}
}
case 2:
{
lean_object* v___x_1118_; 
v___x_1118_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1118_, 0, v_x_1072_);
lean_ctor_set(v___x_1118_, 1, v_x_1073_);
v___y_1088_ = v___x_1118_;
goto v___jp_1087_;
}
default: LEAN_UNREACHABLE();
}
v___jp_1087_:
{
lean_object* v___x_1089_; lean_object* v___x_1091_; 
v___x_1089_ = lean_array_fset(v_xs_x27_1086_, v_j_1077_, v___y_1088_);
lean_dec(v_j_1077_);
if (v_isShared_1082_ == 0)
{
lean_ctor_set(v___x_1081_, 0, v___x_1089_);
v___x_1091_ = v___x_1081_;
goto v_reusejp_1090_;
}
else
{
lean_object* v_reuseFailAlloc_1092_; 
v_reuseFailAlloc_1092_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1092_, 0, v___x_1089_);
v___x_1091_ = v_reuseFailAlloc_1092_;
goto v_reusejp_1090_;
}
v_reusejp_1090_:
{
return v___x_1091_;
}
}
}
}
}
else
{
lean_object* v_ks_1121_; lean_object* v_vs_1122_; lean_object* v___x_1124_; uint8_t v_isShared_1125_; uint8_t v_isSharedCheck_1140_; 
v_ks_1121_ = lean_ctor_get(v_x_1069_, 0);
v_vs_1122_ = lean_ctor_get(v_x_1069_, 1);
v_isSharedCheck_1140_ = !lean_is_exclusive(v_x_1069_);
if (v_isSharedCheck_1140_ == 0)
{
v___x_1124_ = v_x_1069_;
v_isShared_1125_ = v_isSharedCheck_1140_;
goto v_resetjp_1123_;
}
else
{
lean_inc(v_vs_1122_);
lean_inc(v_ks_1121_);
lean_dec(v_x_1069_);
v___x_1124_ = lean_box(0);
v_isShared_1125_ = v_isSharedCheck_1140_;
goto v_resetjp_1123_;
}
v_resetjp_1123_:
{
lean_object* v___x_1127_; 
if (v_isShared_1125_ == 0)
{
v___x_1127_ = v___x_1124_;
goto v_reusejp_1126_;
}
else
{
lean_object* v_reuseFailAlloc_1139_; 
v_reuseFailAlloc_1139_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1139_, 0, v_ks_1121_);
lean_ctor_set(v_reuseFailAlloc_1139_, 1, v_vs_1122_);
v___x_1127_ = v_reuseFailAlloc_1139_;
goto v_reusejp_1126_;
}
v_reusejp_1126_:
{
lean_object* v_newNode_1128_; size_t v___x_1129_; uint8_t v___x_1130_; 
v_newNode_1128_ = l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Intro_0__Lean_Meta_introNImp_loop___at___00Lean_Meta_introNCore_spec__0_spec__0_spec__2_spec__6_spec__11___redArg(v___x_1127_, v_x_1072_, v_x_1073_);
v___x_1129_ = ((size_t)7ULL);
v___x_1130_ = lean_usize_dec_le(v___x_1129_, v_x_1071_);
if (v___x_1130_ == 0)
{
lean_object* v___x_1131_; lean_object* v___x_1132_; uint8_t v___x_1133_; 
v___x_1131_ = l_Lean_PersistentHashMap_getCollisionNodeSize___redArg(v_newNode_1128_);
v___x_1132_ = lean_unsigned_to_nat(4u);
v___x_1133_ = lean_nat_dec_lt(v___x_1131_, v___x_1132_);
lean_dec(v___x_1131_);
if (v___x_1133_ == 0)
{
lean_object* v_ks_1134_; lean_object* v_vs_1135_; lean_object* v___x_1136_; lean_object* v___x_1137_; lean_object* v___x_1138_; 
v_ks_1134_ = lean_ctor_get(v_newNode_1128_, 0);
lean_inc_ref(v_ks_1134_);
v_vs_1135_ = lean_ctor_get(v_newNode_1128_, 1);
lean_inc_ref(v_vs_1135_);
lean_dec_ref(v_newNode_1128_);
v___x_1136_ = lean_unsigned_to_nat(0u);
v___x_1137_ = lean_obj_once(&l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Intro_0__Lean_Meta_introNImp_loop___at___00Lean_Meta_introNCore_spec__0_spec__0_spec__2_spec__6___redArg___closed__0, &l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Intro_0__Lean_Meta_introNImp_loop___at___00Lean_Meta_introNCore_spec__0_spec__0_spec__2_spec__6___redArg___closed__0_once, _init_l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Intro_0__Lean_Meta_introNImp_loop___at___00Lean_Meta_introNCore_spec__0_spec__0_spec__2_spec__6___redArg___closed__0);
v___x_1138_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Intro_0__Lean_Meta_introNImp_loop___at___00Lean_Meta_introNCore_spec__0_spec__0_spec__2_spec__6_spec__12___redArg(v_x_1071_, v_ks_1134_, v_vs_1135_, v___x_1136_, v___x_1137_);
lean_dec_ref(v_vs_1135_);
lean_dec_ref(v_ks_1134_);
return v___x_1138_;
}
else
{
return v_newNode_1128_;
}
}
else
{
return v_newNode_1128_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Intro_0__Lean_Meta_introNImp_loop___at___00Lean_Meta_introNCore_spec__0_spec__0_spec__2_spec__6_spec__12___redArg(size_t v_depth_1141_, lean_object* v_keys_1142_, lean_object* v_vals_1143_, lean_object* v_i_1144_, lean_object* v_entries_1145_){
_start:
{
lean_object* v___x_1146_; uint8_t v___x_1147_; 
v___x_1146_ = lean_array_get_size(v_keys_1142_);
v___x_1147_ = lean_nat_dec_lt(v_i_1144_, v___x_1146_);
if (v___x_1147_ == 0)
{
lean_dec(v_i_1144_);
return v_entries_1145_;
}
else
{
lean_object* v_k_1148_; lean_object* v_v_1149_; uint64_t v___x_1150_; size_t v_h_1151_; size_t v___x_1152_; lean_object* v___x_1153_; size_t v___x_1154_; size_t v___x_1155_; size_t v___x_1156_; size_t v_h_1157_; lean_object* v___x_1158_; lean_object* v___x_1159_; 
v_k_1148_ = lean_array_fget_borrowed(v_keys_1142_, v_i_1144_);
v_v_1149_ = lean_array_fget_borrowed(v_vals_1143_, v_i_1144_);
v___x_1150_ = l_Lean_instHashableMVarId_hash(v_k_1148_);
v_h_1151_ = lean_uint64_to_usize(v___x_1150_);
v___x_1152_ = ((size_t)5ULL);
v___x_1153_ = lean_unsigned_to_nat(1u);
v___x_1154_ = ((size_t)1ULL);
v___x_1155_ = lean_usize_sub(v_depth_1141_, v___x_1154_);
v___x_1156_ = lean_usize_mul(v___x_1152_, v___x_1155_);
v_h_1157_ = lean_usize_shift_right(v_h_1151_, v___x_1156_);
v___x_1158_ = lean_nat_add(v_i_1144_, v___x_1153_);
lean_dec(v_i_1144_);
lean_inc(v_v_1149_);
lean_inc(v_k_1148_);
v___x_1159_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Intro_0__Lean_Meta_introNImp_loop___at___00Lean_Meta_introNCore_spec__0_spec__0_spec__2_spec__6___redArg(v_entries_1145_, v_h_1157_, v_depth_1141_, v_k_1148_, v_v_1149_);
v_i_1144_ = v___x_1158_;
v_entries_1145_ = v___x_1159_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Intro_0__Lean_Meta_introNImp_loop___at___00Lean_Meta_introNCore_spec__0_spec__0_spec__2_spec__6_spec__12___redArg___boxed(lean_object* v_depth_1161_, lean_object* v_keys_1162_, lean_object* v_vals_1163_, lean_object* v_i_1164_, lean_object* v_entries_1165_){
_start:
{
size_t v_depth_boxed_1166_; lean_object* v_res_1167_; 
v_depth_boxed_1166_ = lean_unbox_usize(v_depth_1161_);
lean_dec(v_depth_1161_);
v_res_1167_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Intro_0__Lean_Meta_introNImp_loop___at___00Lean_Meta_introNCore_spec__0_spec__0_spec__2_spec__6_spec__12___redArg(v_depth_boxed_1166_, v_keys_1162_, v_vals_1163_, v_i_1164_, v_entries_1165_);
lean_dec_ref(v_vals_1163_);
lean_dec_ref(v_keys_1162_);
return v_res_1167_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Intro_0__Lean_Meta_introNImp_loop___at___00Lean_Meta_introNCore_spec__0_spec__0_spec__2_spec__6___redArg___boxed(lean_object* v_x_1168_, lean_object* v_x_1169_, lean_object* v_x_1170_, lean_object* v_x_1171_, lean_object* v_x_1172_){
_start:
{
size_t v_x_3009__boxed_1173_; size_t v_x_3010__boxed_1174_; lean_object* v_res_1175_; 
v_x_3009__boxed_1173_ = lean_unbox_usize(v_x_1169_);
lean_dec(v_x_1169_);
v_x_3010__boxed_1174_ = lean_unbox_usize(v_x_1170_);
lean_dec(v_x_1170_);
v_res_1175_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Intro_0__Lean_Meta_introNImp_loop___at___00Lean_Meta_introNCore_spec__0_spec__0_spec__2_spec__6___redArg(v_x_1168_, v_x_3009__boxed_1173_, v_x_3010__boxed_1174_, v_x_1171_, v_x_1172_);
return v_res_1175_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Intro_0__Lean_Meta_introNImp_loop___at___00Lean_Meta_introNCore_spec__0_spec__0_spec__2___redArg(lean_object* v_x_1176_, lean_object* v_x_1177_, lean_object* v_x_1178_){
_start:
{
uint64_t v___x_1179_; size_t v___x_1180_; size_t v___x_1181_; lean_object* v___x_1182_; 
v___x_1179_ = l_Lean_instHashableMVarId_hash(v_x_1177_);
v___x_1180_ = lean_uint64_to_usize(v___x_1179_);
v___x_1181_ = ((size_t)1ULL);
v___x_1182_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Intro_0__Lean_Meta_introNImp_loop___at___00Lean_Meta_introNCore_spec__0_spec__0_spec__2_spec__6___redArg(v_x_1176_, v___x_1180_, v___x_1181_, v_x_1177_, v_x_1178_);
return v___x_1182_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Intro_0__Lean_Meta_introNImp_loop___at___00Lean_Meta_introNCore_spec__0_spec__0___redArg(lean_object* v_mvarId_1183_, lean_object* v_val_1184_, lean_object* v___y_1185_){
_start:
{
lean_object* v___x_1187_; lean_object* v_mctx_1188_; lean_object* v_cache_1189_; lean_object* v_zetaDeltaFVarIds_1190_; lean_object* v_postponed_1191_; lean_object* v_diag_1192_; lean_object* v___x_1194_; uint8_t v_isShared_1195_; uint8_t v_isSharedCheck_1221_; 
v___x_1187_ = lean_st_ref_take(v___y_1185_);
v_mctx_1188_ = lean_ctor_get(v___x_1187_, 0);
v_cache_1189_ = lean_ctor_get(v___x_1187_, 1);
v_zetaDeltaFVarIds_1190_ = lean_ctor_get(v___x_1187_, 2);
v_postponed_1191_ = lean_ctor_get(v___x_1187_, 3);
v_diag_1192_ = lean_ctor_get(v___x_1187_, 4);
v_isSharedCheck_1221_ = !lean_is_exclusive(v___x_1187_);
if (v_isSharedCheck_1221_ == 0)
{
v___x_1194_ = v___x_1187_;
v_isShared_1195_ = v_isSharedCheck_1221_;
goto v_resetjp_1193_;
}
else
{
lean_inc(v_diag_1192_);
lean_inc(v_postponed_1191_);
lean_inc(v_zetaDeltaFVarIds_1190_);
lean_inc(v_cache_1189_);
lean_inc(v_mctx_1188_);
lean_dec(v___x_1187_);
v___x_1194_ = lean_box(0);
v_isShared_1195_ = v_isSharedCheck_1221_;
goto v_resetjp_1193_;
}
v_resetjp_1193_:
{
lean_object* v_depth_1196_; lean_object* v_levelAssignDepth_1197_; lean_object* v_lmvarCounter_1198_; lean_object* v_mvarCounter_1199_; lean_object* v_lDecls_1200_; lean_object* v_decls_1201_; lean_object* v_userNames_1202_; lean_object* v_lAssignment_1203_; lean_object* v_eAssignment_1204_; lean_object* v_dAssignment_1205_; lean_object* v_instanceTypedMVars_1206_; lean_object* v___x_1208_; uint8_t v_isShared_1209_; uint8_t v_isSharedCheck_1220_; 
v_depth_1196_ = lean_ctor_get(v_mctx_1188_, 0);
v_levelAssignDepth_1197_ = lean_ctor_get(v_mctx_1188_, 1);
v_lmvarCounter_1198_ = lean_ctor_get(v_mctx_1188_, 2);
v_mvarCounter_1199_ = lean_ctor_get(v_mctx_1188_, 3);
v_lDecls_1200_ = lean_ctor_get(v_mctx_1188_, 4);
v_decls_1201_ = lean_ctor_get(v_mctx_1188_, 5);
v_userNames_1202_ = lean_ctor_get(v_mctx_1188_, 6);
v_lAssignment_1203_ = lean_ctor_get(v_mctx_1188_, 7);
v_eAssignment_1204_ = lean_ctor_get(v_mctx_1188_, 8);
v_dAssignment_1205_ = lean_ctor_get(v_mctx_1188_, 9);
v_instanceTypedMVars_1206_ = lean_ctor_get(v_mctx_1188_, 10);
v_isSharedCheck_1220_ = !lean_is_exclusive(v_mctx_1188_);
if (v_isSharedCheck_1220_ == 0)
{
v___x_1208_ = v_mctx_1188_;
v_isShared_1209_ = v_isSharedCheck_1220_;
goto v_resetjp_1207_;
}
else
{
lean_inc(v_instanceTypedMVars_1206_);
lean_inc(v_dAssignment_1205_);
lean_inc(v_eAssignment_1204_);
lean_inc(v_lAssignment_1203_);
lean_inc(v_userNames_1202_);
lean_inc(v_decls_1201_);
lean_inc(v_lDecls_1200_);
lean_inc(v_mvarCounter_1199_);
lean_inc(v_lmvarCounter_1198_);
lean_inc(v_levelAssignDepth_1197_);
lean_inc(v_depth_1196_);
lean_dec(v_mctx_1188_);
v___x_1208_ = lean_box(0);
v_isShared_1209_ = v_isSharedCheck_1220_;
goto v_resetjp_1207_;
}
v_resetjp_1207_:
{
lean_object* v___x_1210_; lean_object* v___x_1211_; lean_object* v___x_1213_; 
v___x_1210_ = lean_box(0);
v___x_1211_ = l_Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Intro_0__Lean_Meta_introNImp_loop___at___00Lean_Meta_introNCore_spec__0_spec__0_spec__2___redArg(v_eAssignment_1204_, v_mvarId_1183_, v_val_1184_);
if (v_isShared_1209_ == 0)
{
lean_ctor_set(v___x_1208_, 8, v___x_1211_);
v___x_1213_ = v___x_1208_;
goto v_reusejp_1212_;
}
else
{
lean_object* v_reuseFailAlloc_1219_; 
v_reuseFailAlloc_1219_ = lean_alloc_ctor(0, 11, 0);
lean_ctor_set(v_reuseFailAlloc_1219_, 0, v_depth_1196_);
lean_ctor_set(v_reuseFailAlloc_1219_, 1, v_levelAssignDepth_1197_);
lean_ctor_set(v_reuseFailAlloc_1219_, 2, v_lmvarCounter_1198_);
lean_ctor_set(v_reuseFailAlloc_1219_, 3, v_mvarCounter_1199_);
lean_ctor_set(v_reuseFailAlloc_1219_, 4, v_lDecls_1200_);
lean_ctor_set(v_reuseFailAlloc_1219_, 5, v_decls_1201_);
lean_ctor_set(v_reuseFailAlloc_1219_, 6, v_userNames_1202_);
lean_ctor_set(v_reuseFailAlloc_1219_, 7, v_lAssignment_1203_);
lean_ctor_set(v_reuseFailAlloc_1219_, 8, v___x_1211_);
lean_ctor_set(v_reuseFailAlloc_1219_, 9, v_dAssignment_1205_);
lean_ctor_set(v_reuseFailAlloc_1219_, 10, v_instanceTypedMVars_1206_);
v___x_1213_ = v_reuseFailAlloc_1219_;
goto v_reusejp_1212_;
}
v_reusejp_1212_:
{
lean_object* v___x_1215_; 
if (v_isShared_1195_ == 0)
{
lean_ctor_set(v___x_1194_, 0, v___x_1213_);
v___x_1215_ = v___x_1194_;
goto v_reusejp_1214_;
}
else
{
lean_object* v_reuseFailAlloc_1218_; 
v_reuseFailAlloc_1218_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1218_, 0, v___x_1213_);
lean_ctor_set(v_reuseFailAlloc_1218_, 1, v_cache_1189_);
lean_ctor_set(v_reuseFailAlloc_1218_, 2, v_zetaDeltaFVarIds_1190_);
lean_ctor_set(v_reuseFailAlloc_1218_, 3, v_postponed_1191_);
lean_ctor_set(v_reuseFailAlloc_1218_, 4, v_diag_1192_);
v___x_1215_ = v_reuseFailAlloc_1218_;
goto v_reusejp_1214_;
}
v_reusejp_1214_:
{
lean_object* v___x_1216_; uint8_t v_tag_1217_; 
v___x_1216_ = lean_st_ref_put(v___y_1185_, v___x_1215_);
v_tag_1217_ = 0;
struct lean_results_1 _res = {v___x_1210_, v_tag_1217_};
return _res;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Intro_0__Lean_Meta_introNImp_loop___at___00Lean_Meta_introNCore_spec__0_spec__0___redArg___boxed(lean_object* v_mvarId_1222_, lean_object* v_val_1223_, lean_object* v___y_1224_, lean_object* v___y_1225_){
_start:
{
lean_object* v_res_1226_; 
{
struct lean_results_1 _res = l_Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Intro_0__Lean_Meta_introNImp_loop___at___00Lean_Meta_introNCore_spec__0_spec__0___redArg(v_mvarId_1222_, v_val_1223_, v___y_1224_);
v_res_1226_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1226_, 0, _res.v0);
}
lean_dec(v___y_1224_);
return v_res_1226_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Intro_0__Lean_Meta_introNImp_loop___at___00Lean_Meta_introNCore_spec__0___lam__0(lean_object* v_mvarId_1227_, lean_object* v_type_1228_, lean_object* v_fvars_1229_, uint8_t v_isZero_1230_, lean_object* v___y_1231_, lean_object* v___y_1232_, lean_object* v___y_1233_, lean_object* v___y_1234_){
_start:
{
lean_object* v___y_1236_; uint8_t v___y_1237_; 
lean_inc(v_mvarId_1227_);
{
struct lean_results_1 _res = l_Lean_MVarId_getTag(v_mvarId_1227_, v___y_1231_, v___y_1232_, v___y_1233_, v___y_1234_);
v___y_1236_ = _res.v0;
v___y_1237_ = _res.v1;
}
if (v___y_1237_ == 0)
{
lean_object* v___x_1238_; lean_object* v___y_1239_; uint8_t v___y_1240_; 
v___x_1238_ = l_Lean_Expr_headBeta(v_type_1228_);
{
struct lean_results_1 _res = l_Lean_Meta_mkFreshExprSyntheticOpaqueMVar(v___x_1238_, v___y_1236_, v___y_1231_, v___y_1232_, v___y_1233_, v___y_1234_);
v___y_1239_ = _res.v0;
v___y_1240_ = _res.v1;
}
if (v___y_1240_ == 0)
{
uint8_t v___x_1241_; uint8_t v___x_1242_; lean_object* v___y_1243_; uint8_t v___y_1244_; 
v___x_1241_ = 0;
v___x_1242_ = 1;
lean_inc(v___y_1239_);
{
struct lean_results_1 _res = l_Lean_Meta_mkLambdaFVars(v_fvars_1229_, v___y_1239_, v___x_1241_, v_isZero_1230_, v___x_1241_, v_isZero_1230_, v___x_1242_, v___y_1231_, v___y_1232_, v___y_1233_, v___y_1234_);
v___y_1243_ = _res.v0;
v___y_1244_ = _res.v1;
}
if (v___y_1244_ == 0)
{
lean_object* v___y_1245_; uint8_t v___y_1246_; 
{
struct lean_results_1 _res = l_Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Intro_0__Lean_Meta_introNImp_loop___at___00Lean_Meta_introNCore_spec__0_spec__0___redArg(v_mvarId_1227_, v___y_1243_, v___y_1232_);
v___y_1245_ = _res.v0;
v___y_1246_ = _res.v1;
}
if (v___y_1246_ == 0)
{
lean_object* v___x_1247_; lean_object* v___x_1248_; uint8_t v_tag_1249_; 
lean_dec(v___y_1245_);
v___x_1247_ = l_Lean_Expr_mvarId_x21(v___y_1239_);
lean_dec(v___y_1239_);
v___x_1248_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1248_, 0, v_fvars_1229_);
lean_ctor_set(v___x_1248_, 1, v___x_1247_);
v_tag_1249_ = 0;
struct lean_results_1 _res = {v___x_1248_, v_tag_1249_};
return _res;
}
else
{
uint8_t v_tag_1250_; 
lean_dec(v___y_1239_);
lean_dec_ref(v_fvars_1229_);
v_tag_1250_ = 1;
struct lean_results_1 _res = {v___y_1245_, v_tag_1250_};
return _res;
}
}
else
{
uint8_t v_tag_1251_; 
lean_dec(v___y_1239_);
lean_dec_ref(v_fvars_1229_);
lean_dec(v_mvarId_1227_);
v_tag_1251_ = 1;
struct lean_results_1 _res = {v___y_1243_, v_tag_1251_};
return _res;
}
}
else
{
uint8_t v_tag_1252_; 
lean_dec_ref(v_fvars_1229_);
lean_dec(v_mvarId_1227_);
v_tag_1252_ = 1;
struct lean_results_1 _res = {v___y_1239_, v_tag_1252_};
return _res;
}
}
else
{
uint8_t v_tag_1253_; 
lean_dec_ref(v_fvars_1229_);
lean_dec(v_mvarId_1227_);
v_tag_1253_ = 1;
struct lean_results_1 _res = {v___y_1236_, v_tag_1253_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Intro_0__Lean_Meta_introNImp_loop___at___00Lean_Meta_introNCore_spec__0___lam__0___boxed(lean_object* v_mvarId_1254_, lean_object* v_type_1255_, lean_object* v_fvars_1256_, lean_object* v_isZero_1257_, lean_object* v___y_1258_, lean_object* v___y_1259_, lean_object* v___y_1260_, lean_object* v___y_1261_, lean_object* v___y_1262_){
_start:
{
uint8_t v_isZero_boxed_1263_; lean_object* v_res_1264_; 
v_isZero_boxed_1263_ = lean_unbox(v_isZero_1257_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Intro_0__Lean_Meta_introNImp_loop___at___00Lean_Meta_introNCore_spec__0___lam__0(v_mvarId_1254_, v_type_1255_, v_fvars_1256_, v_isZero_boxed_1263_, v___y_1258_, v___y_1259_, v___y_1260_, v___y_1261_);
v_res_1264_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1264_, 0, _res.v0);
}
lean_dec(v___y_1261_);
lean_dec_ref(v___y_1260_);
lean_dec(v___y_1259_);
lean_dec_ref(v___y_1258_);
lean_dec_ref(v_type_1255_);
return v_res_1264_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLCtx_x27___at___00__private_Lean_Meta_Tactic_Intro_0__Lean_Meta_introNImp_loop___at___00Lean_Meta_introNCore_spec__0_spec__2___redArg(lean_object* v_lctx_1265_, lean_object* v_x_1266_, lean_object* v___y_1267_, lean_object* v___y_1268_, lean_object* v___y_1269_, lean_object* v___y_1270_){
_start:
{
lean_object* v_keyedConfig_1272_; uint8_t v_trackZetaDelta_1273_; lean_object* v_zetaDeltaSet_1274_; lean_object* v_localInstances_1275_; lean_object* v_defEqCtx_x3f_1276_; lean_object* v_synthPendingDepth_1277_; lean_object* v_customCanUnfoldPredicate_x3f_1278_; uint8_t v_univApprox_1279_; uint8_t v_inTypeClassResolution_1280_; uint8_t v_cacheInferType_1281_; lean_object* v___x_1282_; lean_object* v___x_1283_; 
v_keyedConfig_1272_ = lean_ctor_get(v___y_1267_, 0);
v_trackZetaDelta_1273_ = lean_ctor_get_uint8(v___y_1267_, sizeof(void*)*7);
v_zetaDeltaSet_1274_ = lean_ctor_get(v___y_1267_, 1);
v_localInstances_1275_ = lean_ctor_get(v___y_1267_, 3);
v_defEqCtx_x3f_1276_ = lean_ctor_get(v___y_1267_, 4);
v_synthPendingDepth_1277_ = lean_ctor_get(v___y_1267_, 5);
v_customCanUnfoldPredicate_x3f_1278_ = lean_ctor_get(v___y_1267_, 6);
v_univApprox_1279_ = lean_ctor_get_uint8(v___y_1267_, sizeof(void*)*7 + 1);
v_inTypeClassResolution_1280_ = lean_ctor_get_uint8(v___y_1267_, sizeof(void*)*7 + 2);
v_cacheInferType_1281_ = lean_ctor_get_uint8(v___y_1267_, sizeof(void*)*7 + 3);
lean_inc(v_customCanUnfoldPredicate_x3f_1278_);
lean_inc(v_synthPendingDepth_1277_);
lean_inc(v_defEqCtx_x3f_1276_);
lean_inc_ref(v_localInstances_1275_);
lean_inc(v_zetaDeltaSet_1274_);
lean_inc_ref(v_keyedConfig_1272_);
v___x_1282_ = lean_alloc_ctor(0, 7, 4);
lean_ctor_set(v___x_1282_, 0, v_keyedConfig_1272_);
lean_ctor_set(v___x_1282_, 1, v_zetaDeltaSet_1274_);
lean_ctor_set(v___x_1282_, 2, v_lctx_1265_);
lean_ctor_set(v___x_1282_, 3, v_localInstances_1275_);
lean_ctor_set(v___x_1282_, 4, v_defEqCtx_x3f_1276_);
lean_ctor_set(v___x_1282_, 5, v_synthPendingDepth_1277_);
lean_ctor_set(v___x_1282_, 6, v_customCanUnfoldPredicate_x3f_1278_);
lean_ctor_set_uint8(v___x_1282_, sizeof(void*)*7, v_trackZetaDelta_1273_);
lean_ctor_set_uint8(v___x_1282_, sizeof(void*)*7 + 1, v_univApprox_1279_);
lean_ctor_set_uint8(v___x_1282_, sizeof(void*)*7 + 2, v_inTypeClassResolution_1280_);
lean_ctor_set_uint8(v___x_1282_, sizeof(void*)*7 + 3, v_cacheInferType_1281_);
lean_inc(v___y_1270_);
lean_inc_ref(v___y_1269_);
lean_inc(v___y_1268_);
v___x_1283_ = lean_apply_5(v_x_1266_, v___x_1282_, v___y_1268_, v___y_1269_, v___y_1270_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_1283_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_1283_);
lean_dec_ref(v___x_1283_);
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLCtx_x27___at___00__private_Lean_Meta_Tactic_Intro_0__Lean_Meta_introNImp_loop___at___00Lean_Meta_introNCore_spec__0_spec__2___redArg___boxed(lean_object* v_lctx_1284_, lean_object* v_x_1285_, lean_object* v___y_1286_, lean_object* v___y_1287_, lean_object* v___y_1288_, lean_object* v___y_1289_, lean_object* v___y_1290_){
_start:
{
lean_object* v_res_1291_; 
{
struct lean_results_1 _res = l_Lean_Meta_withLCtx_x27___at___00__private_Lean_Meta_Tactic_Intro_0__Lean_Meta_introNImp_loop___at___00Lean_Meta_introNCore_spec__0_spec__2___redArg(v_lctx_1284_, v_x_1285_, v___y_1286_, v___y_1287_, v___y_1288_, v___y_1289_);
v_res_1291_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1291_, 0, _res.v0);
}
lean_dec(v___y_1289_);
lean_dec_ref(v___y_1288_);
lean_dec(v___y_1287_);
lean_dec_ref(v___y_1286_);
return v_res_1291_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Intro_0__Lean_Meta_introNImp_loop___at___00Lean_Meta_introNCore_spec__0___lam__1___boxed(lean_object* v_type_1292_, lean_object* v_n_1293_, lean_object* v_preserveBinderNames_1294_, lean_object* v___x_1295_, lean_object* v_useNamesForExplicitOnly_1296_, lean_object* v_mvarId_1297_, lean_object* v_lctx_1298_, lean_object* v_fvars_1299_, lean_object* v___x_1300_, lean_object* v_s_1301_, lean_object* v___y_1302_, lean_object* v___y_1303_, lean_object* v___y_1304_, lean_object* v___y_1305_, lean_object* v___y_1306_){
_start:
{
uint8_t v_preserveBinderNames_boxed_1307_; uint8_t v___x_3343__boxed_1308_; uint8_t v_useNamesForExplicitOnly_boxed_1309_; lean_object* v_res_1310_; 
v_preserveBinderNames_boxed_1307_ = lean_unbox(v_preserveBinderNames_1294_);
v___x_3343__boxed_1308_ = lean_unbox(v___x_1295_);
v_useNamesForExplicitOnly_boxed_1309_ = lean_unbox(v_useNamesForExplicitOnly_1296_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Intro_0__Lean_Meta_introNImp_loop___at___00Lean_Meta_introNCore_spec__0___lam__1(v_type_1292_, v_n_1293_, v_preserveBinderNames_boxed_1307_, v___x_3343__boxed_1308_, v_useNamesForExplicitOnly_boxed_1309_, v_mvarId_1297_, v_lctx_1298_, v_fvars_1299_, v___x_1300_, v_s_1301_, v___y_1302_, v___y_1303_, v___y_1304_, v___y_1305_);
v_res_1310_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1310_, 0, _res.v0);
}
lean_dec(v___y_1305_);
lean_dec_ref(v___y_1304_);
lean_dec(v___y_1303_);
lean_dec_ref(v___y_1302_);
lean_dec(v_n_1293_);
return v_res_1310_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Intro_0__Lean_Meta_introNImp_loop___at___00Lean_Meta_introNCore_spec__0(uint8_t v_preserveBinderNames_1311_, uint8_t v___x_1312_, uint8_t v_useNamesForExplicitOnly_1313_, lean_object* v_mvarId_1314_, lean_object* v_i_1315_, lean_object* v_lctx_1316_, lean_object* v_fvars_1317_, lean_object* v_j_1318_, lean_object* v_s_1319_, lean_object* v_type_1320_, lean_object* v_a_1321_, lean_object* v_a_1322_, lean_object* v_a_1323_, lean_object* v_a_1324_){
_start:
{
lean_object* v_zero_1326_; uint8_t v_isZero_1327_; 
v_zero_1326_ = lean_unsigned_to_nat(0u);
v_isZero_1327_ = lean_nat_dec_eq(v_i_1315_, v_zero_1326_);
if (v_isZero_1327_ == 1)
{
lean_object* v___x_1328_; lean_object* v_type_1329_; lean_object* v___x_1330_; lean_object* v___f_1331_; lean_object* v___x_1332_; 
lean_dec(v_s_1319_);
lean_dec(v_i_1315_);
v___x_1328_ = lean_array_get_size(v_fvars_1317_);
v_type_1329_ = lean_expr_instantiate_rev_range(v_type_1320_, v_j_1318_, v___x_1328_, v_fvars_1317_);
lean_dec_ref(v_type_1320_);
v___x_1330_ = lean_box(v_isZero_1327_);
lean_inc_ref(v_fvars_1317_);
v___f_1331_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Tactic_Intro_0__Lean_Meta_introNImp_loop___at___00Lean_Meta_introNCore_spec__0___lam__0___boxed), 9, 4);
lean_closure_set(v___f_1331_, 0, v_mvarId_1314_);
lean_closure_set(v___f_1331_, 1, v_type_1329_);
lean_closure_set(v___f_1331_, 2, v_fvars_1317_);
lean_closure_set(v___f_1331_, 3, v___x_1330_);
v___x_1332_ = lean_alloc_closure((void*)(l_Lean_Meta_withNewLocalInstances___at___00__private_Lean_Meta_Tactic_Intro_0__Lean_Meta_introNImp_loop___at___00Lean_Meta_introNCore_spec__0_spec__1___boxed), 9, 4);
lean_closure_set(v___x_1332_, 0, lean_box(0));
lean_closure_set(v___x_1332_, 1, v_fvars_1317_);
lean_closure_set(v___x_1332_, 2, v_j_1318_);
lean_closure_set(v___x_1332_, 3, v___f_1331_);
return l_Lean_Meta_withLCtx_x27___at___00__private_Lean_Meta_Tactic_Intro_0__Lean_Meta_introNImp_loop___at___00Lean_Meta_introNCore_spec__0_spec__2___redArg(v_lctx_1316_, v___x_1332_, v_a_1321_, v_a_1322_, v_a_1323_, v_a_1324_);
}
else
{
lean_object* v_one_1335_; lean_object* v_n_1336_; 
v_one_1335_ = lean_unsigned_to_nat(1u);
v_n_1336_ = lean_nat_sub(v_i_1315_, v_one_1335_);
lean_dec(v_i_1315_);
switch(lean_ptr_tag(v_type_1320_))
{
case 8:
{
lean_object* v_declName_1337_; lean_object* v_type_1338_; lean_object* v_value_1339_; lean_object* v_body_1340_; lean_object* v___x_1341_; lean_object* v_type_1342_; lean_object* v_type_1343_; lean_object* v_val_1344_; lean_object* v___y_1345_; uint8_t v___y_1346_; 
v_declName_1337_ = lean_ctor_get(v_type_1320_, 0);
lean_inc(v_declName_1337_);
v_type_1338_ = lean_ctor_get(v_type_1320_, 1);
lean_inc_ref(v_type_1338_);
v_value_1339_ = lean_ctor_get(v_type_1320_, 2);
lean_inc_ref(v_value_1339_);
v_body_1340_ = lean_ctor_get(v_type_1320_, 3);
lean_inc_ref(v_body_1340_);
lean_dec_ref_known(v_type_1320_, 4);
v___x_1341_ = lean_array_get_size(v_fvars_1317_);
v_type_1342_ = lean_expr_instantiate_rev_range(v_type_1338_, v_j_1318_, v___x_1341_, v_fvars_1317_);
lean_dec_ref(v_type_1338_);
v_type_1343_ = l_Lean_Expr_headBeta(v_type_1342_);
lean_dec_ref(v_type_1342_);
v_val_1344_ = lean_expr_instantiate_rev_range(v_value_1339_, v_j_1318_, v___x_1341_, v_fvars_1317_);
lean_dec_ref(v_value_1339_);
{
struct lean_results_1 _res = l_Lean_mkFreshFVarId___at___00__private_Lean_Meta_Tactic_Intro_0__Lean_Meta_introNImp_loop___at___00Lean_Meta_introNCore_spec__0_spec__3(v_a_1321_, v_a_1322_, v_a_1323_, v_a_1324_);
v___y_1345_ = _res.v0;
v___y_1346_ = _res.v1;
}
if (v___y_1346_ == 0)
{
uint8_t v___x_1347_; lean_object* v___y_1348_; uint8_t v___y_1349_; 
v___x_1347_ = 1;
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Intro_0__Lean_Meta_mkAuxNameImp___redArg(v_preserveBinderNames_1311_, v___x_1312_, v_useNamesForExplicitOnly_1313_, v_lctx_1316_, v_declName_1337_, v___x_1347_, v_s_1319_, v_a_1323_, v_a_1324_);
v___y_1348_ = _res.v0;
v___y_1349_ = _res.v1;
}
if (v___y_1349_ == 0)
{
lean_object* v_fst_1350_; lean_object* v_snd_1351_; uint8_t v___x_1352_; lean_object* v___x_1353_; lean_object* v___x_1354_; lean_object* v___x_1355_; 
v_fst_1350_ = lean_ctor_get(v___y_1348_, 0);
lean_inc(v_fst_1350_);
v_snd_1351_ = lean_ctor_get(v___y_1348_, 1);
lean_inc(v_snd_1351_);
lean_dec(v___y_1348_);
v___x_1352_ = 0;
lean_inc(v___y_1345_);
v___x_1353_ = l_Lean_LocalContext_mkLetDecl(v_lctx_1316_, v___y_1345_, v_fst_1350_, v_type_1343_, v_val_1344_, v_isZero_1327_, v___x_1352_);
v___x_1354_ = l_Lean_mkFVar(v___y_1345_);
v___x_1355_ = lean_array_push(v_fvars_1317_, v___x_1354_);
v_i_1315_ = v_n_1336_;
v_lctx_1316_ = v___x_1353_;
v_fvars_1317_ = v___x_1355_;
v_s_1319_ = v_snd_1351_;
v_type_1320_ = v_body_1340_;
goto _start;
}
else
{
uint8_t v_tag_1358_; 
lean_dec(v___y_1345_);
lean_dec_ref(v_val_1344_);
lean_dec_ref(v_type_1343_);
lean_dec_ref(v_body_1340_);
lean_dec(v_n_1336_);
lean_dec(v_j_1318_);
lean_dec_ref(v_fvars_1317_);
lean_dec_ref(v_lctx_1316_);
lean_dec(v_mvarId_1314_);
v_tag_1358_ = 1;
struct lean_results_1 _res = {v___y_1348_, v_tag_1358_};
return _res;
}
}
else
{
uint8_t v_tag_1359_; 
lean_dec_ref(v_val_1344_);
lean_dec_ref(v_type_1343_);
lean_dec_ref(v_body_1340_);
lean_dec(v_declName_1337_);
lean_dec(v_n_1336_);
lean_dec(v_s_1319_);
lean_dec(v_j_1318_);
lean_dec_ref(v_fvars_1317_);
lean_dec_ref(v_lctx_1316_);
lean_dec(v_mvarId_1314_);
v_tag_1359_ = 1;
struct lean_results_1 _res = {v___y_1345_, v_tag_1359_};
return _res;
}
}
case 7:
{
lean_object* v_binderName_1360_; lean_object* v_binderType_1361_; lean_object* v_body_1362_; uint8_t v_binderInfo_1363_; lean_object* v___x_1364_; lean_object* v_type_1365_; lean_object* v_type_1366_; lean_object* v___y_1367_; uint8_t v___y_1368_; 
v_binderName_1360_ = lean_ctor_get(v_type_1320_, 0);
lean_inc(v_binderName_1360_);
v_binderType_1361_ = lean_ctor_get(v_type_1320_, 1);
lean_inc_ref(v_binderType_1361_);
v_body_1362_ = lean_ctor_get(v_type_1320_, 2);
lean_inc_ref(v_body_1362_);
v_binderInfo_1363_ = lean_ctor_get_uint8(v_type_1320_, sizeof(void*)*3 + 8);
lean_dec_ref_known(v_type_1320_, 3);
v___x_1364_ = lean_array_get_size(v_fvars_1317_);
v_type_1365_ = lean_expr_instantiate_rev_range(v_binderType_1361_, v_j_1318_, v___x_1364_, v_fvars_1317_);
lean_dec_ref(v_binderType_1361_);
v_type_1366_ = l_Lean_Expr_headBeta(v_type_1365_);
lean_dec_ref(v_type_1365_);
{
struct lean_results_1 _res = l_Lean_mkFreshFVarId___at___00__private_Lean_Meta_Tactic_Intro_0__Lean_Meta_introNImp_loop___at___00Lean_Meta_introNCore_spec__0_spec__3(v_a_1321_, v_a_1322_, v_a_1323_, v_a_1324_);
v___y_1367_ = _res.v0;
v___y_1368_ = _res.v1;
}
if (v___y_1368_ == 0)
{
uint8_t v___x_1369_; lean_object* v___y_1370_; uint8_t v___y_1371_; 
v___x_1369_ = l_Lean_BinderInfo_isExplicit(v_binderInfo_1363_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Intro_0__Lean_Meta_mkAuxNameImp___redArg(v_preserveBinderNames_1311_, v___x_1312_, v_useNamesForExplicitOnly_1313_, v_lctx_1316_, v_binderName_1360_, v___x_1369_, v_s_1319_, v_a_1323_, v_a_1324_);
v___y_1370_ = _res.v0;
v___y_1371_ = _res.v1;
}
if (v___y_1371_ == 0)
{
lean_object* v_fst_1372_; lean_object* v_snd_1373_; uint8_t v___x_1374_; lean_object* v___x_1375_; lean_object* v___x_1376_; lean_object* v___x_1377_; 
v_fst_1372_ = lean_ctor_get(v___y_1370_, 0);
lean_inc(v_fst_1372_);
v_snd_1373_ = lean_ctor_get(v___y_1370_, 1);
lean_inc(v_snd_1373_);
lean_dec(v___y_1370_);
v___x_1374_ = 0;
lean_inc(v___y_1367_);
v___x_1375_ = l_Lean_LocalContext_mkLocalDecl(v_lctx_1316_, v___y_1367_, v_fst_1372_, v_type_1366_, v_binderInfo_1363_, v___x_1374_);
v___x_1376_ = l_Lean_mkFVar(v___y_1367_);
v___x_1377_ = lean_array_push(v_fvars_1317_, v___x_1376_);
v_i_1315_ = v_n_1336_;
v_lctx_1316_ = v___x_1375_;
v_fvars_1317_ = v___x_1377_;
v_s_1319_ = v_snd_1373_;
v_type_1320_ = v_body_1362_;
goto _start;
}
else
{
uint8_t v_tag_1380_; 
lean_dec(v___y_1367_);
lean_dec_ref(v_type_1366_);
lean_dec_ref(v_body_1362_);
lean_dec(v_n_1336_);
lean_dec(v_j_1318_);
lean_dec_ref(v_fvars_1317_);
lean_dec_ref(v_lctx_1316_);
lean_dec(v_mvarId_1314_);
v_tag_1380_ = 1;
struct lean_results_1 _res = {v___y_1370_, v_tag_1380_};
return _res;
}
}
else
{
uint8_t v_tag_1381_; 
lean_dec_ref(v_type_1366_);
lean_dec_ref(v_body_1362_);
lean_dec(v_binderName_1360_);
lean_dec(v_n_1336_);
lean_dec(v_s_1319_);
lean_dec(v_j_1318_);
lean_dec_ref(v_fvars_1317_);
lean_dec_ref(v_lctx_1316_);
lean_dec(v_mvarId_1314_);
v_tag_1381_ = 1;
struct lean_results_1 _res = {v___y_1367_, v_tag_1381_};
return _res;
}
}
default: 
{
lean_object* v___x_1382_; lean_object* v_type_1383_; lean_object* v___x_1384_; lean_object* v___x_1385_; lean_object* v___x_1386_; lean_object* v___f_1387_; lean_object* v___x_1388_; 
v___x_1382_ = lean_array_get_size(v_fvars_1317_);
v_type_1383_ = lean_expr_instantiate_rev_range(v_type_1320_, v_j_1318_, v___x_1382_, v_fvars_1317_);
lean_dec_ref(v_type_1320_);
v___x_1384_ = lean_box(v_preserveBinderNames_1311_);
v___x_1385_ = lean_box(v___x_1312_);
v___x_1386_ = lean_box(v_useNamesForExplicitOnly_1313_);
lean_inc_ref(v_fvars_1317_);
lean_inc_ref(v_lctx_1316_);
v___f_1387_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Tactic_Intro_0__Lean_Meta_introNImp_loop___at___00Lean_Meta_introNCore_spec__0___lam__1___boxed), 15, 10);
lean_closure_set(v___f_1387_, 0, v_type_1383_);
lean_closure_set(v___f_1387_, 1, v_n_1336_);
lean_closure_set(v___f_1387_, 2, v___x_1384_);
lean_closure_set(v___f_1387_, 3, v___x_1385_);
lean_closure_set(v___f_1387_, 4, v___x_1386_);
lean_closure_set(v___f_1387_, 5, v_mvarId_1314_);
lean_closure_set(v___f_1387_, 6, v_lctx_1316_);
lean_closure_set(v___f_1387_, 7, v_fvars_1317_);
lean_closure_set(v___f_1387_, 8, v___x_1382_);
lean_closure_set(v___f_1387_, 9, v_s_1319_);
v___x_1388_ = lean_alloc_closure((void*)(l_Lean_Meta_withNewLocalInstances___at___00__private_Lean_Meta_Tactic_Intro_0__Lean_Meta_introNImp_loop___at___00Lean_Meta_introNCore_spec__0_spec__1___boxed), 9, 4);
lean_closure_set(v___x_1388_, 0, lean_box(0));
lean_closure_set(v___x_1388_, 1, v_fvars_1317_);
lean_closure_set(v___x_1388_, 2, v_j_1318_);
lean_closure_set(v___x_1388_, 3, v___f_1387_);
return l_Lean_Meta_withLCtx_x27___at___00__private_Lean_Meta_Tactic_Intro_0__Lean_Meta_introNImp_loop___at___00Lean_Meta_introNCore_spec__0_spec__2___redArg(v_lctx_1316_, v___x_1388_, v_a_1321_, v_a_1322_, v_a_1323_, v_a_1324_);
}
}
}
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Intro_0__Lean_Meta_introNImp_loop___at___00Lean_Meta_introNCore_spec__0___lam__1(lean_object* v_type_1391_, lean_object* v_n_1392_, uint8_t v_preserveBinderNames_1393_, uint8_t v___x_1394_, uint8_t v_useNamesForExplicitOnly_1395_, lean_object* v_mvarId_1396_, lean_object* v_lctx_1397_, lean_object* v_fvars_1398_, lean_object* v___x_1399_, lean_object* v_s_1400_, lean_object* v___y_1401_, lean_object* v___y_1402_, lean_object* v___y_1403_, lean_object* v___y_1404_){
_start:
{
lean_object* v___y_1406_; uint8_t v___y_1407_; 
{
struct lean_results_1 _res = l_Lean_instantiateMVars___at___00__private_Lean_Meta_Tactic_Intro_0__Lean_Meta_introNImp_loop___at___00Lean_Meta_introNCore_spec__0_spec__4___redArg(v_type_1391_, v___y_1402_);
v___y_1406_ = _res.v0;
v___y_1407_ = _res.v1;
}
if (v___y_1407_ == 0)
{
lean_object* v___x_1408_; uint8_t v___x_1414_; 
v___x_1408_ = l_Lean_Expr_cleanupAnnotations(v___y_1406_);
lean_dec(v___y_1406_);
v___x_1414_ = l_Lean_Expr_isForall(v___x_1408_);
if (v___x_1414_ == 0)
{
uint8_t v___x_1415_; 
v___x_1415_ = l_Lean_Expr_isLet(v___x_1408_);
if (v___x_1415_ == 0)
{
lean_object* v___x_1416_; 
v___x_1416_ = lean_whnf(v___x_1408_, v___y_1401_, v___y_1402_, v___y_1403_, v___y_1404_);
if (lean_ptr_tag(v___x_1416_) == 0)
{
lean_object* v_a_1417_; lean_object* v___x_1419_; uint8_t v_isShared_1420_; uint8_t v_isSharedCheck_1433_; 
v_a_1417_ = lean_ctor_get(v___x_1416_, 0);
v_isSharedCheck_1433_ = !lean_is_exclusive(v___x_1416_);
if (v_isSharedCheck_1433_ == 0)
{
v___x_1419_ = v___x_1416_;
v_isShared_1420_ = v_isSharedCheck_1433_;
goto v_resetjp_1418_;
}
else
{
lean_inc(v_a_1417_);
lean_dec(v___x_1416_);
v___x_1419_ = lean_box(0);
v_isShared_1420_ = v_isSharedCheck_1433_;
goto v_resetjp_1418_;
}
v_resetjp_1418_:
{
uint8_t v___x_1421_; 
v___x_1421_ = l_Lean_Expr_isForall(v_a_1417_);
if (v___x_1421_ == 0)
{
lean_object* v___x_1422_; lean_object* v___x_1424_; 
lean_dec(v_a_1417_);
lean_dec(v_s_1400_);
lean_dec(v___x_1399_);
lean_dec_ref(v_fvars_1398_);
lean_dec_ref(v_lctx_1397_);
v___x_1422_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Intro_0__Lean_Meta_introNImp_loop___redArg___lam__1___closed__1));
if (v_isShared_1420_ == 0)
{
lean_ctor_set_tag(v___x_1419_, 1);
lean_ctor_set(v___x_1419_, 0, v_mvarId_1396_);
v___x_1424_ = v___x_1419_;
goto v_reusejp_1423_;
}
else
{
lean_object* v_reuseFailAlloc_1428_; 
v_reuseFailAlloc_1428_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1428_, 0, v_mvarId_1396_);
v___x_1424_ = v_reuseFailAlloc_1428_;
goto v_reusejp_1423_;
}
v_reusejp_1423_:
{
lean_object* v___x_1425_; 
v___x_1425_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Intro_0__Lean_Meta_introNImp_loop___redArg___lam__1___closed__4, &l___private_Lean_Meta_Tactic_Intro_0__Lean_Meta_introNImp_loop___redArg___lam__1___closed__4_once, _init_l___private_Lean_Meta_Tactic_Intro_0__Lean_Meta_introNImp_loop___redArg___lam__1___closed__4);
return l_Lean_Meta_throwTacticEx___redArg(v___x_1422_, v___x_1424_, v___x_1425_, v___y_1401_, v___y_1402_, v___y_1403_, v___y_1404_);
}
}
else
{
lean_object* v___x_1429_; lean_object* v___x_1430_; 
lean_del_object(v___x_1419_);
v___x_1429_ = lean_unsigned_to_nat(1u);
v___x_1430_ = lean_nat_add(v_n_1392_, v___x_1429_);
return l___private_Lean_Meta_Tactic_Intro_0__Lean_Meta_introNImp_loop___at___00Lean_Meta_introNCore_spec__0(v_preserveBinderNames_1393_, v___x_1394_, v_useNamesForExplicitOnly_1395_, v_mvarId_1396_, v___x_1430_, v_lctx_1397_, v_fvars_1398_, v___x_1399_, v_s_1400_, v_a_1417_, v___y_1401_, v___y_1402_, v___y_1403_, v___y_1404_);
}
}
}
else
{
lean_object* v_a_1434_; uint8_t v_tag_1435_; 
lean_dec(v_s_1400_);
lean_dec(v___x_1399_);
lean_dec_ref(v_fvars_1398_);
lean_dec_ref(v_lctx_1397_);
lean_dec(v_mvarId_1396_);
v_a_1434_ = lean_ctor_get(v___x_1416_, 0);
lean_inc(v_a_1434_);
lean_dec_ref_known(v___x_1416_, 1);
v_tag_1435_ = 1;
struct lean_results_1 _res = {v_a_1434_, v_tag_1435_};
return _res;
}
}
else
{
goto v___jp_1409_;
}
}
else
{
goto v___jp_1409_;
}
v___jp_1409_:
{
lean_object* v___x_1410_; lean_object* v___x_1411_; 
v___x_1410_ = lean_unsigned_to_nat(1u);
v___x_1411_ = lean_nat_add(v_n_1392_, v___x_1410_);
return l___private_Lean_Meta_Tactic_Intro_0__Lean_Meta_introNImp_loop___at___00Lean_Meta_introNCore_spec__0(v_preserveBinderNames_1393_, v___x_1394_, v_useNamesForExplicitOnly_1395_, v_mvarId_1396_, v___x_1411_, v_lctx_1397_, v_fvars_1398_, v___x_1399_, v_s_1400_, v___x_1408_, v___y_1401_, v___y_1402_, v___y_1403_, v___y_1404_);
}
}
else
{
uint8_t v_tag_1436_; 
lean_dec(v_s_1400_);
lean_dec(v___x_1399_);
lean_dec_ref(v_fvars_1398_);
lean_dec_ref(v_lctx_1397_);
lean_dec(v_mvarId_1396_);
v_tag_1436_ = 1;
struct lean_results_1 _res = {v___y_1406_, v_tag_1436_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Intro_0__Lean_Meta_introNImp_loop___at___00Lean_Meta_introNCore_spec__0___boxed(lean_object* v_preserveBinderNames_1437_, lean_object* v___x_1438_, lean_object* v_useNamesForExplicitOnly_1439_, lean_object* v_mvarId_1440_, lean_object* v_i_1441_, lean_object* v_lctx_1442_, lean_object* v_fvars_1443_, lean_object* v_j_1444_, lean_object* v_s_1445_, lean_object* v_type_1446_, lean_object* v_a_1447_, lean_object* v_a_1448_, lean_object* v_a_1449_, lean_object* v_a_1450_, lean_object* v_a_1451_){
_start:
{
uint8_t v_preserveBinderNames_boxed_1452_; uint8_t v___x_3378__boxed_1453_; uint8_t v_useNamesForExplicitOnly_boxed_1454_; lean_object* v_res_1455_; 
v_preserveBinderNames_boxed_1452_ = lean_unbox(v_preserveBinderNames_1437_);
v___x_3378__boxed_1453_ = lean_unbox(v___x_1438_);
v_useNamesForExplicitOnly_boxed_1454_ = lean_unbox(v_useNamesForExplicitOnly_1439_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Intro_0__Lean_Meta_introNImp_loop___at___00Lean_Meta_introNCore_spec__0(v_preserveBinderNames_boxed_1452_, v___x_3378__boxed_1453_, v_useNamesForExplicitOnly_boxed_1454_, v_mvarId_1440_, v_i_1441_, v_lctx_1442_, v_fvars_1443_, v_j_1444_, v_s_1445_, v_type_1446_, v_a_1447_, v_a_1448_, v_a_1449_, v_a_1450_);
v_res_1455_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1455_, 0, _res.v0);
}
lean_dec(v_a_1450_);
lean_dec_ref(v_a_1449_);
lean_dec(v_a_1448_);
lean_dec_ref(v_a_1447_);
return v_res_1455_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_introNCore___lam__0(lean_object* v_mvarId_1456_, lean_object* v___x_1457_, lean_object* v___x_1458_, uint8_t v_preserveBinderNames_1459_, uint8_t v___x_1460_, uint8_t v_useNamesForExplicitOnly_1461_, lean_object* v_n_1462_, lean_object* v_givenNames_1463_, lean_object* v___y_1464_, lean_object* v___y_1465_, lean_object* v___y_1466_, lean_object* v___y_1467_){
_start:
{
lean_object* v___y_1469_; uint8_t v___y_1470_; 
lean_inc(v_mvarId_1456_);
{
struct lean_results_1 _res = l_Lean_MVarId_checkNotAssigned(v_mvarId_1456_, v___x_1457_, v___y_1464_, v___y_1465_, v___y_1466_, v___y_1467_);
v___y_1469_ = _res.v0;
v___y_1470_ = _res.v1;
}
if (v___y_1470_ == 0)
{
lean_object* v___y_1471_; uint8_t v___y_1472_; 
lean_dec(v___y_1469_);
lean_inc(v_mvarId_1456_);
{
struct lean_results_1 _res = l_Lean_MVarId_getType(v_mvarId_1456_, v___y_1464_, v___y_1465_, v___y_1466_, v___y_1467_);
v___y_1471_ = _res.v0;
v___y_1472_ = _res.v1;
}
if (v___y_1472_ == 0)
{
lean_object* v_lctx_1473_; lean_object* v___x_1474_; lean_object* v___y_1475_; uint8_t v___y_1476_; 
v_lctx_1473_ = lean_ctor_get(v___y_1464_, 2);
lean_inc_ref(v_lctx_1473_);
v___x_1474_ = lean_mk_empty_array_with_capacity(v___x_1458_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Intro_0__Lean_Meta_introNImp_loop___at___00Lean_Meta_introNCore_spec__0(v_preserveBinderNames_1459_, v___x_1460_, v_useNamesForExplicitOnly_1461_, v_mvarId_1456_, v_n_1462_, v_lctx_1473_, v___x_1474_, v___x_1458_, v_givenNames_1463_, v___y_1471_, v___y_1464_, v___y_1465_, v___y_1466_, v___y_1467_);
v___y_1475_ = _res.v0;
v___y_1476_ = _res.v1;
}
lean_dec_ref(v___y_1464_);
if (v___y_1476_ == 0)
{
lean_object* v_fst_1477_; lean_object* v_snd_1478_; lean_object* v___x_1480_; uint8_t v_isShared_1481_; uint8_t v_isSharedCheck_1489_; 
v_fst_1477_ = lean_ctor_get(v___y_1475_, 0);
v_snd_1478_ = lean_ctor_get(v___y_1475_, 1);
v_isSharedCheck_1489_ = !lean_is_exclusive(v___y_1475_);
if (v_isSharedCheck_1489_ == 0)
{
v___x_1480_ = v___y_1475_;
v_isShared_1481_ = v_isSharedCheck_1489_;
goto v_resetjp_1479_;
}
else
{
lean_inc(v_snd_1478_);
lean_inc(v_fst_1477_);
lean_dec(v___y_1475_);
v___x_1480_ = lean_box(0);
v_isShared_1481_ = v_isSharedCheck_1489_;
goto v_resetjp_1479_;
}
v_resetjp_1479_:
{
size_t v_sz_1482_; size_t v___x_1483_; lean_object* v___x_1484_; lean_object* v___x_1486_; 
v_sz_1482_ = lean_array_size(v_fst_1477_);
v___x_1483_ = ((size_t)0ULL);
v___x_1484_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_introNCore_spec__1(v_sz_1482_, v___x_1483_, v_fst_1477_);
if (v_isShared_1481_ == 0)
{
lean_ctor_set(v___x_1480_, 0, v___x_1484_);
v___x_1486_ = v___x_1480_;
goto v_reusejp_1485_;
}
else
{
lean_object* v_reuseFailAlloc_1488_; 
v_reuseFailAlloc_1488_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1488_, 0, v___x_1484_);
lean_ctor_set(v_reuseFailAlloc_1488_, 1, v_snd_1478_);
v___x_1486_ = v_reuseFailAlloc_1488_;
goto v_reusejp_1485_;
}
v_reusejp_1485_:
{
uint8_t v_tag_1487_; 
v_tag_1487_ = 0;
struct lean_results_1 _res = {v___x_1486_, v_tag_1487_};
return _res;
}
}
}
else
{
uint8_t v_tag_1490_; 
v_tag_1490_ = 1;
struct lean_results_1 _res = {v___y_1475_, v_tag_1490_};
return _res;
}
}
else
{
uint8_t v_tag_1491_; 
lean_dec_ref(v___y_1464_);
lean_dec(v_givenNames_1463_);
lean_dec(v_n_1462_);
lean_dec(v___x_1458_);
lean_dec(v_mvarId_1456_);
v_tag_1491_ = 1;
struct lean_results_1 _res = {v___y_1471_, v_tag_1491_};
return _res;
}
}
else
{
uint8_t v_tag_1492_; 
lean_dec_ref(v___y_1464_);
lean_dec(v_givenNames_1463_);
lean_dec(v_n_1462_);
lean_dec(v___x_1458_);
lean_dec(v_mvarId_1456_);
v_tag_1492_ = 1;
struct lean_results_1 _res = {v___y_1469_, v_tag_1492_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_introNCore___lam__0___boxed(lean_object* v_mvarId_1493_, lean_object* v___x_1494_, lean_object* v___x_1495_, lean_object* v_preserveBinderNames_1496_, lean_object* v___x_1497_, lean_object* v_useNamesForExplicitOnly_1498_, lean_object* v_n_1499_, lean_object* v_givenNames_1500_, lean_object* v___y_1501_, lean_object* v___y_1502_, lean_object* v___y_1503_, lean_object* v___y_1504_, lean_object* v___y_1505_){
_start:
{
uint8_t v_preserveBinderNames_boxed_1506_; uint8_t v___x_3560__boxed_1507_; uint8_t v_useNamesForExplicitOnly_boxed_1508_; lean_object* v_res_1509_; 
v_preserveBinderNames_boxed_1506_ = lean_unbox(v_preserveBinderNames_1496_);
v___x_3560__boxed_1507_ = lean_unbox(v___x_1497_);
v_useNamesForExplicitOnly_boxed_1508_ = lean_unbox(v_useNamesForExplicitOnly_1498_);
{
struct lean_results_1 _res = l_Lean_Meta_introNCore___lam__0(v_mvarId_1493_, v___x_1494_, v___x_1495_, v_preserveBinderNames_boxed_1506_, v___x_3560__boxed_1507_, v_useNamesForExplicitOnly_boxed_1508_, v_n_1499_, v_givenNames_1500_, v___y_1501_, v___y_1502_, v___y_1503_, v___y_1504_);
v_res_1509_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1509_, 0, _res.v0);
}
lean_dec(v___y_1504_);
lean_dec_ref(v___y_1503_);
lean_dec(v___y_1502_);
return v_res_1509_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_introNCore(lean_object* v_mvarId_1512_, lean_object* v_n_1513_, lean_object* v_givenNames_1514_, uint8_t v_useNamesForExplicitOnly_1515_, uint8_t v_preserveBinderNames_1516_, lean_object* v_a_1517_, lean_object* v_a_1518_, lean_object* v_a_1519_, lean_object* v_a_1520_){
_start:
{
lean_object* v___x_1522_; uint8_t v___x_1523_; 
v___x_1522_ = lean_unsigned_to_nat(0u);
v___x_1523_ = lean_nat_dec_eq(v_n_1513_, v___x_1522_);
if (v___x_1523_ == 0)
{
lean_object* v___x_1524_; lean_object* v___x_1525_; uint8_t v___x_1526_; lean_object* v___x_1527_; lean_object* v___x_1528_; lean_object* v___x_1529_; lean_object* v___x_1530_; lean_object* v___f_1531_; 
v___x_1524_ = l_Lean_Core_instMonadOptionsCoreM_checkedOptions(v_a_1519_);
v___x_1525_ = l_Lean_Meta_tactic_hygienic;
v___x_1526_ = l_Lean_Option_get___at___00Lean_Meta_mkFreshBinderNameForTactic_spec__0(v___x_1524_, v___x_1525_);
lean_dec_ref(v___x_1524_);
v___x_1527_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Intro_0__Lean_Meta_introNImp_loop___redArg___lam__1___closed__1));
v___x_1528_ = lean_box(v_preserveBinderNames_1516_);
v___x_1529_ = lean_box(v___x_1526_);
v___x_1530_ = lean_box(v_useNamesForExplicitOnly_1515_);
lean_inc(v_mvarId_1512_);
v___f_1531_ = lean_alloc_closure((void*)(l_Lean_Meta_introNCore___lam__0___boxed), 13, 8);
lean_closure_set(v___f_1531_, 0, v_mvarId_1512_);
lean_closure_set(v___f_1531_, 1, v___x_1527_);
lean_closure_set(v___f_1531_, 2, v___x_1522_);
lean_closure_set(v___f_1531_, 3, v___x_1528_);
lean_closure_set(v___f_1531_, 4, v___x_1529_);
lean_closure_set(v___f_1531_, 5, v___x_1530_);
lean_closure_set(v___f_1531_, 6, v_n_1513_);
lean_closure_set(v___f_1531_, 7, v_givenNames_1514_);
return l_Lean_MVarId_withContext___at___00Lean_Meta_introNCore_spec__2___redArg(v_mvarId_1512_, v___f_1531_, v_a_1517_, v_a_1518_, v_a_1519_, v_a_1520_);
}
else
{
lean_object* v___x_1534_; lean_object* v___x_1535_; uint8_t v_tag_1536_; 
lean_dec(v_givenNames_1514_);
lean_dec(v_n_1513_);
v___x_1534_ = ((lean_object*)(l_Lean_Meta_introNCore___closed__0));
v___x_1535_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1535_, 0, v___x_1534_);
lean_ctor_set(v___x_1535_, 1, v_mvarId_1512_);
v_tag_1536_ = 0;
struct lean_results_1 _res = {v___x_1535_, v_tag_1536_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_introNCore___boxed(lean_object* v_mvarId_1537_, lean_object* v_n_1538_, lean_object* v_givenNames_1539_, lean_object* v_useNamesForExplicitOnly_1540_, lean_object* v_preserveBinderNames_1541_, lean_object* v_a_1542_, lean_object* v_a_1543_, lean_object* v_a_1544_, lean_object* v_a_1545_, lean_object* v_a_1546_){
_start:
{
uint8_t v_useNamesForExplicitOnly_boxed_1547_; uint8_t v_preserveBinderNames_boxed_1548_; lean_object* v_res_1549_; 
v_useNamesForExplicitOnly_boxed_1547_ = lean_unbox(v_useNamesForExplicitOnly_1540_);
v_preserveBinderNames_boxed_1548_ = lean_unbox(v_preserveBinderNames_1541_);
{
struct lean_results_1 _res = l_Lean_Meta_introNCore(v_mvarId_1537_, v_n_1538_, v_givenNames_1539_, v_useNamesForExplicitOnly_boxed_1547_, v_preserveBinderNames_boxed_1548_, v_a_1542_, v_a_1543_, v_a_1544_, v_a_1545_);
v_res_1549_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1549_, 0, _res.v0);
}
lean_dec(v_a_1545_);
lean_dec_ref(v_a_1544_);
lean_dec(v_a_1543_);
lean_dec_ref(v_a_1542_);
return v_res_1549_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLCtx_x27___at___00__private_Lean_Meta_Tactic_Intro_0__Lean_Meta_introNImp_loop___at___00Lean_Meta_introNCore_spec__0_spec__2(lean_object* v_00_u03b1_1550_, lean_object* v_lctx_1551_, lean_object* v_x_1552_, lean_object* v___y_1553_, lean_object* v___y_1554_, lean_object* v___y_1555_, lean_object* v___y_1556_){
_start:
{
return l_Lean_Meta_withLCtx_x27___at___00__private_Lean_Meta_Tactic_Intro_0__Lean_Meta_introNImp_loop___at___00Lean_Meta_introNCore_spec__0_spec__2___redArg(v_lctx_1551_, v_x_1552_, v___y_1553_, v___y_1554_, v___y_1555_, v___y_1556_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLCtx_x27___at___00__private_Lean_Meta_Tactic_Intro_0__Lean_Meta_introNImp_loop___at___00Lean_Meta_introNCore_spec__0_spec__2___boxed(lean_object* v_00_u03b1_1560_, lean_object* v_lctx_1561_, lean_object* v_x_1562_, lean_object* v___y_1563_, lean_object* v___y_1564_, lean_object* v___y_1565_, lean_object* v___y_1566_, lean_object* v___y_1567_){
_start:
{
lean_object* v_res_1568_; 
{
struct lean_results_1 _res = l_Lean_Meta_withLCtx_x27___at___00__private_Lean_Meta_Tactic_Intro_0__Lean_Meta_introNImp_loop___at___00Lean_Meta_introNCore_spec__0_spec__2(v_00_u03b1_1560_, v_lctx_1561_, v_x_1562_, v___y_1563_, v___y_1564_, v___y_1565_, v___y_1566_);
v_res_1568_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1568_, 0, _res.v0);
}
lean_dec(v___y_1566_);
lean_dec_ref(v___y_1565_);
lean_dec(v___y_1564_);
lean_dec_ref(v___y_1563_);
return v_res_1568_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_instantiateMVars___at___00__private_Lean_Meta_Tactic_Intro_0__Lean_Meta_introNImp_loop___at___00Lean_Meta_introNCore_spec__0_spec__4(lean_object* v_e_1569_, lean_object* v___y_1570_, lean_object* v___y_1571_, lean_object* v___y_1572_, lean_object* v___y_1573_){
_start:
{
return l_Lean_instantiateMVars___at___00__private_Lean_Meta_Tactic_Intro_0__Lean_Meta_introNImp_loop___at___00Lean_Meta_introNCore_spec__0_spec__4___redArg(v_e_1569_, v___y_1571_);
}
}
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00__private_Lean_Meta_Tactic_Intro_0__Lean_Meta_introNImp_loop___at___00Lean_Meta_introNCore_spec__0_spec__4___boxed(lean_object* v_e_1577_, lean_object* v___y_1578_, lean_object* v___y_1579_, lean_object* v___y_1580_, lean_object* v___y_1581_, lean_object* v___y_1582_){
_start:
{
lean_object* v_res_1583_; 
{
struct lean_results_1 _res = l_Lean_instantiateMVars___at___00__private_Lean_Meta_Tactic_Intro_0__Lean_Meta_introNImp_loop___at___00Lean_Meta_introNCore_spec__0_spec__4(v_e_1577_, v___y_1578_, v___y_1579_, v___y_1580_, v___y_1581_);
v_res_1583_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1583_, 0, _res.v0);
}
lean_dec(v___y_1581_);
lean_dec_ref(v___y_1580_);
lean_dec(v___y_1579_);
lean_dec_ref(v___y_1578_);
return v_res_1583_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Intro_0__Lean_Meta_introNImp_loop___at___00Lean_Meta_introNCore_spec__0_spec__0(lean_object* v_mvarId_1584_, lean_object* v_val_1585_, lean_object* v___y_1586_, lean_object* v___y_1587_, lean_object* v___y_1588_, lean_object* v___y_1589_){
_start:
{
return l_Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Intro_0__Lean_Meta_introNImp_loop___at___00Lean_Meta_introNCore_spec__0_spec__0___redArg(v_mvarId_1584_, v_val_1585_, v___y_1587_);
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Intro_0__Lean_Meta_introNImp_loop___at___00Lean_Meta_introNCore_spec__0_spec__0___boxed(lean_object* v_mvarId_1593_, lean_object* v_val_1594_, lean_object* v___y_1595_, lean_object* v___y_1596_, lean_object* v___y_1597_, lean_object* v___y_1598_, lean_object* v___y_1599_){
_start:
{
lean_object* v_res_1600_; 
{
struct lean_results_1 _res = l_Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Intro_0__Lean_Meta_introNImp_loop___at___00Lean_Meta_introNCore_spec__0_spec__0(v_mvarId_1593_, v_val_1594_, v___y_1595_, v___y_1596_, v___y_1597_, v___y_1598_);
v_res_1600_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1600_, 0, _res.v0);
}
lean_dec(v___y_1598_);
lean_dec_ref(v___y_1597_);
lean_dec(v___y_1596_);
lean_dec_ref(v___y_1595_);
return v_res_1600_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Basic_0__Lean_Meta_withNewLocalInstancesImpAux___at___00Lean_Meta_withNewLocalInstances___at___00__private_Lean_Meta_Tactic_Intro_0__Lean_Meta_introNImp_loop___at___00Lean_Meta_introNCore_spec__0_spec__1_spec__4(lean_object* v_00_u03b1_1601_, lean_object* v_fvars_1602_, lean_object* v_j_1603_, lean_object* v_x_1604_, lean_object* v___y_1605_, lean_object* v___y_1606_, lean_object* v___y_1607_, lean_object* v___y_1608_){
_start:
{
return l___private_Lean_Meta_Basic_0__Lean_Meta_withNewLocalInstancesImpAux___at___00Lean_Meta_withNewLocalInstances___at___00__private_Lean_Meta_Tactic_Intro_0__Lean_Meta_introNImp_loop___at___00Lean_Meta_introNCore_spec__0_spec__1_spec__4___redArg(v_fvars_1602_, v_j_1603_, v_x_1604_, v___y_1605_, v___y_1606_, v___y_1607_, v___y_1608_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Basic_0__Lean_Meta_withNewLocalInstancesImpAux___at___00Lean_Meta_withNewLocalInstances___at___00__private_Lean_Meta_Tactic_Intro_0__Lean_Meta_introNImp_loop___at___00Lean_Meta_introNCore_spec__0_spec__1_spec__4___boxed(lean_object* v_00_u03b1_1612_, lean_object* v_fvars_1613_, lean_object* v_j_1614_, lean_object* v_x_1615_, lean_object* v___y_1616_, lean_object* v___y_1617_, lean_object* v___y_1618_, lean_object* v___y_1619_, lean_object* v___y_1620_){
_start:
{
lean_object* v_res_1621_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Basic_0__Lean_Meta_withNewLocalInstancesImpAux___at___00Lean_Meta_withNewLocalInstances___at___00__private_Lean_Meta_Tactic_Intro_0__Lean_Meta_introNImp_loop___at___00Lean_Meta_introNCore_spec__0_spec__1_spec__4(v_00_u03b1_1612_, v_fvars_1613_, v_j_1614_, v_x_1615_, v___y_1616_, v___y_1617_, v___y_1618_, v___y_1619_);
v_res_1621_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1621_, 0, _res.v0);
}
lean_dec(v___y_1619_);
lean_dec_ref(v___y_1618_);
lean_dec(v___y_1617_);
lean_dec_ref(v___y_1616_);
return v_res_1621_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_mkFreshId___at___00Lean_mkFreshFVarId___at___00__private_Lean_Meta_Tactic_Intro_0__Lean_Meta_introNImp_loop___at___00Lean_Meta_introNCore_spec__0_spec__3_spec__7(lean_object* v___y_1622_, lean_object* v___y_1623_, lean_object* v___y_1624_, lean_object* v___y_1625_){
_start:
{
return l_Lean_mkFreshId___at___00Lean_mkFreshFVarId___at___00__private_Lean_Meta_Tactic_Intro_0__Lean_Meta_introNImp_loop___at___00Lean_Meta_introNCore_spec__0_spec__3_spec__7___redArg(v___y_1625_);
}
}
LEAN_EXPORT lean_object* l_Lean_mkFreshId___at___00Lean_mkFreshFVarId___at___00__private_Lean_Meta_Tactic_Intro_0__Lean_Meta_introNImp_loop___at___00Lean_Meta_introNCore_spec__0_spec__3_spec__7___boxed(lean_object* v___y_1629_, lean_object* v___y_1630_, lean_object* v___y_1631_, lean_object* v___y_1632_, lean_object* v___y_1633_){
_start:
{
lean_object* v_res_1634_; 
{
struct lean_results_1 _res = l_Lean_mkFreshId___at___00Lean_mkFreshFVarId___at___00__private_Lean_Meta_Tactic_Intro_0__Lean_Meta_introNImp_loop___at___00Lean_Meta_introNCore_spec__0_spec__3_spec__7(v___y_1629_, v___y_1630_, v___y_1631_, v___y_1632_);
v_res_1634_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1634_, 0, _res.v0);
}
lean_dec(v___y_1632_);
lean_dec_ref(v___y_1631_);
lean_dec(v___y_1630_);
lean_dec_ref(v___y_1629_);
return v_res_1634_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Intro_0__Lean_Meta_introNImp_loop___at___00Lean_Meta_introNCore_spec__0_spec__0_spec__2(lean_object* v_00_u03b2_1635_, lean_object* v_x_1636_, lean_object* v_x_1637_, lean_object* v_x_1638_){
_start:
{
lean_object* v___x_1639_; 
v___x_1639_ = l_Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Intro_0__Lean_Meta_introNImp_loop___at___00Lean_Meta_introNCore_spec__0_spec__0_spec__2___redArg(v_x_1636_, v_x_1637_, v_x_1638_);
return v___x_1639_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Intro_0__Lean_Meta_introNImp_loop___at___00Lean_Meta_introNCore_spec__0_spec__0_spec__2_spec__6(lean_object* v_00_u03b2_1640_, lean_object* v_x_1641_, size_t v_x_1642_, size_t v_x_1643_, lean_object* v_x_1644_, lean_object* v_x_1645_){
_start:
{
lean_object* v___x_1646_; 
v___x_1646_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Intro_0__Lean_Meta_introNImp_loop___at___00Lean_Meta_introNCore_spec__0_spec__0_spec__2_spec__6___redArg(v_x_1641_, v_x_1642_, v_x_1643_, v_x_1644_, v_x_1645_);
return v___x_1646_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Intro_0__Lean_Meta_introNImp_loop___at___00Lean_Meta_introNCore_spec__0_spec__0_spec__2_spec__6___boxed(lean_object* v_00_u03b2_1647_, lean_object* v_x_1648_, lean_object* v_x_1649_, lean_object* v_x_1650_, lean_object* v_x_1651_, lean_object* v_x_1652_){
_start:
{
size_t v_x_3785__boxed_1653_; size_t v_x_3786__boxed_1654_; lean_object* v_res_1655_; 
v_x_3785__boxed_1653_ = lean_unbox_usize(v_x_1649_);
lean_dec(v_x_1649_);
v_x_3786__boxed_1654_ = lean_unbox_usize(v_x_1650_);
lean_dec(v_x_1650_);
v_res_1655_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Intro_0__Lean_Meta_introNImp_loop___at___00Lean_Meta_introNCore_spec__0_spec__0_spec__2_spec__6(v_00_u03b2_1647_, v_x_1648_, v_x_3785__boxed_1653_, v_x_3786__boxed_1654_, v_x_1651_, v_x_1652_);
return v_res_1655_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Intro_0__Lean_Meta_introNImp_loop___at___00Lean_Meta_introNCore_spec__0_spec__0_spec__2_spec__6_spec__11(lean_object* v_00_u03b2_1656_, lean_object* v_n_1657_, lean_object* v_k_1658_, lean_object* v_v_1659_){
_start:
{
lean_object* v___x_1660_; 
v___x_1660_ = l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Intro_0__Lean_Meta_introNImp_loop___at___00Lean_Meta_introNCore_spec__0_spec__0_spec__2_spec__6_spec__11___redArg(v_n_1657_, v_k_1658_, v_v_1659_);
return v___x_1660_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Intro_0__Lean_Meta_introNImp_loop___at___00Lean_Meta_introNCore_spec__0_spec__0_spec__2_spec__6_spec__12(lean_object* v_00_u03b2_1661_, size_t v_depth_1662_, lean_object* v_keys_1663_, lean_object* v_vals_1664_, lean_object* v_heq_1665_, lean_object* v_i_1666_, lean_object* v_entries_1667_){
_start:
{
lean_object* v___x_1668_; 
v___x_1668_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Intro_0__Lean_Meta_introNImp_loop___at___00Lean_Meta_introNCore_spec__0_spec__0_spec__2_spec__6_spec__12___redArg(v_depth_1662_, v_keys_1663_, v_vals_1664_, v_i_1666_, v_entries_1667_);
return v___x_1668_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Intro_0__Lean_Meta_introNImp_loop___at___00Lean_Meta_introNCore_spec__0_spec__0_spec__2_spec__6_spec__12___boxed(lean_object* v_00_u03b2_1669_, lean_object* v_depth_1670_, lean_object* v_keys_1671_, lean_object* v_vals_1672_, lean_object* v_heq_1673_, lean_object* v_i_1674_, lean_object* v_entries_1675_){
_start:
{
size_t v_depth_boxed_1676_; lean_object* v_res_1677_; 
v_depth_boxed_1676_ = lean_unbox_usize(v_depth_1670_);
lean_dec(v_depth_1670_);
v_res_1677_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Intro_0__Lean_Meta_introNImp_loop___at___00Lean_Meta_introNCore_spec__0_spec__0_spec__2_spec__6_spec__12(v_00_u03b2_1669_, v_depth_boxed_1676_, v_keys_1671_, v_vals_1672_, v_heq_1673_, v_i_1674_, v_entries_1675_);
lean_dec_ref(v_vals_1672_);
lean_dec_ref(v_keys_1671_);
return v_res_1677_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Intro_0__Lean_Meta_introNImp_loop___at___00Lean_Meta_introNCore_spec__0_spec__0_spec__2_spec__6_spec__11_spec__12(lean_object* v_00_u03b2_1678_, lean_object* v_x_1679_, lean_object* v_x_1680_, lean_object* v_x_1681_, lean_object* v_x_1682_){
_start:
{
lean_object* v___x_1683_; 
v___x_1683_ = l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Intro_0__Lean_Meta_introNImp_loop___at___00Lean_Meta_introNCore_spec__0_spec__0_spec__2_spec__6_spec__11_spec__12___redArg(v_x_1679_, v_x_1680_, v_x_1681_, v_x_1682_);
return v___x_1683_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_introN(lean_object* v_mvarId_1684_, lean_object* v_n_1685_, lean_object* v_givenNames_1686_, uint8_t v_useNamesForExplicitOnly_1687_, lean_object* v_a_1688_, lean_object* v_a_1689_, lean_object* v_a_1690_, lean_object* v_a_1691_){
_start:
{
uint8_t v___x_1693_; 
v___x_1693_ = 0;
return l_Lean_Meta_introNCore(v_mvarId_1684_, v_n_1685_, v_givenNames_1686_, v_useNamesForExplicitOnly_1687_, v___x_1693_, v_a_1688_, v_a_1689_, v_a_1690_, v_a_1691_);
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_introN___boxed(lean_object* v_mvarId_1696_, lean_object* v_n_1697_, lean_object* v_givenNames_1698_, lean_object* v_useNamesForExplicitOnly_1699_, lean_object* v_a_1700_, lean_object* v_a_1701_, lean_object* v_a_1702_, lean_object* v_a_1703_, lean_object* v_a_1704_){
_start:
{
uint8_t v_useNamesForExplicitOnly_boxed_1705_; lean_object* v_res_1706_; 
v_useNamesForExplicitOnly_boxed_1705_ = lean_unbox(v_useNamesForExplicitOnly_1699_);
{
struct lean_results_1 _res = l_Lean_MVarId_introN(v_mvarId_1696_, v_n_1697_, v_givenNames_1698_, v_useNamesForExplicitOnly_boxed_1705_, v_a_1700_, v_a_1701_, v_a_1702_, v_a_1703_);
v_res_1706_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1706_, 0, _res.v0);
}
lean_dec(v_a_1703_);
lean_dec_ref(v_a_1702_);
lean_dec(v_a_1701_);
lean_dec_ref(v_a_1700_);
return v_res_1706_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_introNP(lean_object* v_mvarId_1707_, lean_object* v_n_1708_, lean_object* v_a_1709_, lean_object* v_a_1710_, lean_object* v_a_1711_, lean_object* v_a_1712_){
_start:
{
lean_object* v___x_1714_; uint8_t v___x_1715_; uint8_t v___x_1716_; 
v___x_1714_ = lean_box(0);
v___x_1715_ = 0;
v___x_1716_ = 1;
return l_Lean_Meta_introNCore(v_mvarId_1707_, v_n_1708_, v___x_1714_, v___x_1715_, v___x_1716_, v_a_1709_, v_a_1710_, v_a_1711_, v_a_1712_);
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_introNP___boxed(lean_object* v_mvarId_1719_, lean_object* v_n_1720_, lean_object* v_a_1721_, lean_object* v_a_1722_, lean_object* v_a_1723_, lean_object* v_a_1724_, lean_object* v_a_1725_){
_start:
{
lean_object* v_res_1726_; 
{
struct lean_results_1 _res = l_Lean_MVarId_introNP(v_mvarId_1719_, v_n_1720_, v_a_1721_, v_a_1722_, v_a_1723_, v_a_1724_);
v_res_1726_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1726_, 0, _res.v0);
}
lean_dec(v_a_1724_);
lean_dec_ref(v_a_1723_);
lean_dec(v_a_1722_);
lean_dec_ref(v_a_1721_);
return v_res_1726_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_intro(lean_object* v_mvarId_1727_, lean_object* v_name_1728_, lean_object* v_a_1729_, lean_object* v_a_1730_, lean_object* v_a_1731_, lean_object* v_a_1732_){
_start:
{
lean_object* v___x_1734_; lean_object* v___x_1735_; lean_object* v___x_1736_; lean_object* v___x_1737_; uint8_t v___x_1738_; lean_object* v___y_1739_; uint8_t v___y_1740_; 
v___x_1734_ = lean_box(0);
v___x_1735_ = lean_unsigned_to_nat(1u);
v___x_1736_ = lean_box(0);
v___x_1737_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1737_, 0, v_name_1728_);
lean_ctor_set(v___x_1737_, 1, v___x_1736_);
v___x_1738_ = 0;
{
struct lean_results_1 _res = l_Lean_Meta_introNCore(v_mvarId_1727_, v___x_1735_, v___x_1737_, v___x_1738_, v___x_1738_, v_a_1729_, v_a_1730_, v_a_1731_, v_a_1732_);
v___y_1739_ = _res.v0;
v___y_1740_ = _res.v1;
}
if (v___y_1740_ == 0)
{
lean_object* v_fst_1741_; lean_object* v_snd_1742_; lean_object* v___x_1744_; uint8_t v_isShared_1745_; uint8_t v_isSharedCheck_1752_; 
v_fst_1741_ = lean_ctor_get(v___y_1739_, 0);
v_snd_1742_ = lean_ctor_get(v___y_1739_, 1);
v_isSharedCheck_1752_ = !lean_is_exclusive(v___y_1739_);
if (v_isSharedCheck_1752_ == 0)
{
v___x_1744_ = v___y_1739_;
v_isShared_1745_ = v_isSharedCheck_1752_;
goto v_resetjp_1743_;
}
else
{
lean_inc(v_snd_1742_);
lean_inc(v_fst_1741_);
lean_dec(v___y_1739_);
v___x_1744_ = lean_box(0);
v_isShared_1745_ = v_isSharedCheck_1752_;
goto v_resetjp_1743_;
}
v_resetjp_1743_:
{
lean_object* v___x_1746_; lean_object* v___x_1747_; lean_object* v___x_1749_; 
v___x_1746_ = lean_unsigned_to_nat(0u);
v___x_1747_ = lean_array_get(v___x_1734_, v_fst_1741_, v___x_1746_);
lean_dec(v_fst_1741_);
if (v_isShared_1745_ == 0)
{
lean_ctor_set(v___x_1744_, 0, v___x_1747_);
v___x_1749_ = v___x_1744_;
goto v_reusejp_1748_;
}
else
{
lean_object* v_reuseFailAlloc_1751_; 
v_reuseFailAlloc_1751_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1751_, 0, v___x_1747_);
lean_ctor_set(v_reuseFailAlloc_1751_, 1, v_snd_1742_);
v___x_1749_ = v_reuseFailAlloc_1751_;
goto v_reusejp_1748_;
}
v_reusejp_1748_:
{
uint8_t v_tag_1750_; 
v_tag_1750_ = 0;
struct lean_results_1 _res = {v___x_1749_, v_tag_1750_};
return _res;
}
}
}
else
{
uint8_t v_tag_1753_; 
v_tag_1753_ = 1;
struct lean_results_1 _res = {v___y_1739_, v_tag_1753_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_intro___boxed(lean_object* v_mvarId_1754_, lean_object* v_name_1755_, lean_object* v_a_1756_, lean_object* v_a_1757_, lean_object* v_a_1758_, lean_object* v_a_1759_, lean_object* v_a_1760_){
_start:
{
lean_object* v_res_1761_; 
{
struct lean_results_1 _res = l_Lean_MVarId_intro(v_mvarId_1754_, v_name_1755_, v_a_1756_, v_a_1757_, v_a_1758_, v_a_1759_);
v_res_1761_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1761_, 0, _res.v0);
}
lean_dec(v_a_1759_);
lean_dec_ref(v_a_1758_);
lean_dec(v_a_1757_);
lean_dec_ref(v_a_1756_);
return v_res_1761_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_intro1Core(lean_object* v_mvarId_1762_, uint8_t v_preserveBinderNames_1763_, lean_object* v_a_1764_, lean_object* v_a_1765_, lean_object* v_a_1766_, lean_object* v_a_1767_){
_start:
{
lean_object* v___x_1769_; lean_object* v___x_1770_; lean_object* v___x_1771_; uint8_t v___x_1772_; lean_object* v___y_1773_; uint8_t v___y_1774_; 
v___x_1769_ = lean_box(0);
v___x_1770_ = lean_unsigned_to_nat(1u);
v___x_1771_ = lean_box(0);
v___x_1772_ = 0;
{
struct lean_results_1 _res = l_Lean_Meta_introNCore(v_mvarId_1762_, v___x_1770_, v___x_1771_, v___x_1772_, v_preserveBinderNames_1763_, v_a_1764_, v_a_1765_, v_a_1766_, v_a_1767_);
v___y_1773_ = _res.v0;
v___y_1774_ = _res.v1;
}
if (v___y_1774_ == 0)
{
lean_object* v_fst_1775_; lean_object* v_snd_1776_; lean_object* v___x_1778_; uint8_t v_isShared_1779_; uint8_t v_isSharedCheck_1786_; 
v_fst_1775_ = lean_ctor_get(v___y_1773_, 0);
v_snd_1776_ = lean_ctor_get(v___y_1773_, 1);
v_isSharedCheck_1786_ = !lean_is_exclusive(v___y_1773_);
if (v_isSharedCheck_1786_ == 0)
{
v___x_1778_ = v___y_1773_;
v_isShared_1779_ = v_isSharedCheck_1786_;
goto v_resetjp_1777_;
}
else
{
lean_inc(v_snd_1776_);
lean_inc(v_fst_1775_);
lean_dec(v___y_1773_);
v___x_1778_ = lean_box(0);
v_isShared_1779_ = v_isSharedCheck_1786_;
goto v_resetjp_1777_;
}
v_resetjp_1777_:
{
lean_object* v___x_1780_; lean_object* v___x_1781_; lean_object* v___x_1783_; 
v___x_1780_ = lean_unsigned_to_nat(0u);
v___x_1781_ = lean_array_get(v___x_1769_, v_fst_1775_, v___x_1780_);
lean_dec(v_fst_1775_);
if (v_isShared_1779_ == 0)
{
lean_ctor_set(v___x_1778_, 0, v___x_1781_);
v___x_1783_ = v___x_1778_;
goto v_reusejp_1782_;
}
else
{
lean_object* v_reuseFailAlloc_1785_; 
v_reuseFailAlloc_1785_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1785_, 0, v___x_1781_);
lean_ctor_set(v_reuseFailAlloc_1785_, 1, v_snd_1776_);
v___x_1783_ = v_reuseFailAlloc_1785_;
goto v_reusejp_1782_;
}
v_reusejp_1782_:
{
uint8_t v_tag_1784_; 
v_tag_1784_ = 0;
struct lean_results_1 _res = {v___x_1783_, v_tag_1784_};
return _res;
}
}
}
else
{
uint8_t v_tag_1787_; 
v_tag_1787_ = 1;
struct lean_results_1 _res = {v___y_1773_, v_tag_1787_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_intro1Core___boxed(lean_object* v_mvarId_1788_, lean_object* v_preserveBinderNames_1789_, lean_object* v_a_1790_, lean_object* v_a_1791_, lean_object* v_a_1792_, lean_object* v_a_1793_, lean_object* v_a_1794_){
_start:
{
uint8_t v_preserveBinderNames_boxed_1795_; lean_object* v_res_1796_; 
v_preserveBinderNames_boxed_1795_ = lean_unbox(v_preserveBinderNames_1789_);
{
struct lean_results_1 _res = l_Lean_Meta_intro1Core(v_mvarId_1788_, v_preserveBinderNames_boxed_1795_, v_a_1790_, v_a_1791_, v_a_1792_, v_a_1793_);
v_res_1796_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1796_, 0, _res.v0);
}
lean_dec(v_a_1793_);
lean_dec_ref(v_a_1792_);
lean_dec(v_a_1791_);
lean_dec_ref(v_a_1790_);
return v_res_1796_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_intro1(lean_object* v_mvarId_1797_, lean_object* v_a_1798_, lean_object* v_a_1799_, lean_object* v_a_1800_, lean_object* v_a_1801_){
_start:
{
uint8_t v___x_1803_; 
v___x_1803_ = 0;
return l_Lean_Meta_intro1Core(v_mvarId_1797_, v___x_1803_, v_a_1798_, v_a_1799_, v_a_1800_, v_a_1801_);
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_intro1___boxed(lean_object* v_mvarId_1806_, lean_object* v_a_1807_, lean_object* v_a_1808_, lean_object* v_a_1809_, lean_object* v_a_1810_, lean_object* v_a_1811_){
_start:
{
lean_object* v_res_1812_; 
{
struct lean_results_1 _res = l_Lean_MVarId_intro1(v_mvarId_1806_, v_a_1807_, v_a_1808_, v_a_1809_, v_a_1810_);
v_res_1812_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1812_, 0, _res.v0);
}
lean_dec(v_a_1810_);
lean_dec_ref(v_a_1809_);
lean_dec(v_a_1808_);
lean_dec_ref(v_a_1807_);
return v_res_1812_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_intro1P(lean_object* v_mvarId_1813_, lean_object* v_a_1814_, lean_object* v_a_1815_, lean_object* v_a_1816_, lean_object* v_a_1817_){
_start:
{
uint8_t v___x_1819_; 
v___x_1819_ = 1;
return l_Lean_Meta_intro1Core(v_mvarId_1813_, v___x_1819_, v_a_1814_, v_a_1815_, v_a_1816_, v_a_1817_);
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_intro1P___boxed(lean_object* v_mvarId_1822_, lean_object* v_a_1823_, lean_object* v_a_1824_, lean_object* v_a_1825_, lean_object* v_a_1826_, lean_object* v_a_1827_){
_start:
{
lean_object* v_res_1828_; 
{
struct lean_results_1 _res = l_Lean_MVarId_intro1P(v_mvarId_1822_, v_a_1823_, v_a_1824_, v_a_1825_, v_a_1826_);
v_res_1828_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1828_, 0, _res.v0);
}
lean_dec(v_a_1826_);
lean_dec_ref(v_a_1825_);
lean_dec(v_a_1824_);
lean_dec_ref(v_a_1823_);
return v_res_1828_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_MVarId_intro1___00spec__0_spec__0(lean_object* v_msgData_1829_, lean_object* v___y_1830_, lean_object* v___y_1831_, lean_object* v___y_1832_, lean_object* v___y_1833_){
_start:
{
lean_object* v___x_1835_; lean_object* v_env_1836_; uint8_t v___x_1837_; lean_object* v_env_1838_; lean_object* v___x_1839_; lean_object* v_toCold_1840_; lean_object* v_mctx_1841_; lean_object* v_lctx_1842_; lean_object* v_options_1843_; lean_object* v___x_1844_; lean_object* v___x_1845_; uint8_t v_tag_1846_; 
v___x_1835_ = lean_st_ref_get(v___y_1833_);
v_env_1836_ = lean_ctor_get(v___x_1835_, 0);
lean_inc_ref(v_env_1836_);
lean_dec(v___x_1835_);
v___x_1837_ = 0;
v_env_1838_ = l_Lean_Environment_setRecordingDeps(v_env_1836_, v___x_1837_);
v___x_1839_ = lean_st_ref_get(v___y_1831_);
v_toCold_1840_ = lean_ctor_get(v___y_1832_, 0);
v_mctx_1841_ = lean_ctor_get(v___x_1839_, 0);
lean_inc_ref(v_mctx_1841_);
lean_dec(v___x_1839_);
v_lctx_1842_ = lean_ctor_get(v___y_1830_, 2);
v_options_1843_ = lean_ctor_get(v_toCold_1840_, 2);
lean_inc_ref(v_options_1843_);
lean_inc_ref(v_lctx_1842_);
v___x_1844_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_1844_, 0, v_env_1838_);
lean_ctor_set(v___x_1844_, 1, v_mctx_1841_);
lean_ctor_set(v___x_1844_, 2, v_lctx_1842_);
lean_ctor_set(v___x_1844_, 3, v_options_1843_);
v___x_1845_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_1845_, 0, v___x_1844_);
lean_ctor_set(v___x_1845_, 1, v_msgData_1829_);
v_tag_1846_ = 0;
struct lean_results_1 _res = {v___x_1845_, v_tag_1846_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_MVarId_intro1___00spec__0_spec__0___boxed(lean_object* v_msgData_1847_, lean_object* v___y_1848_, lean_object* v___y_1849_, lean_object* v___y_1850_, lean_object* v___y_1851_, lean_object* v___y_1852_){
_start:
{
lean_object* v_res_1853_; 
{
struct lean_results_1 _res = l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_MVarId_intro1___00spec__0_spec__0(v_msgData_1847_, v___y_1848_, v___y_1849_, v___y_1850_, v___y_1851_);
v_res_1853_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1853_, 0, _res.v0);
}
lean_dec(v___y_1851_);
lean_dec_ref(v___y_1850_);
lean_dec(v___y_1849_);
lean_dec_ref(v___y_1848_);
return v_res_1853_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_MVarId_intro1___00spec__0___redArg(lean_object* v_msg_1854_, lean_object* v___y_1855_, lean_object* v___y_1856_, lean_object* v___y_1857_, lean_object* v___y_1858_){
_start:
{
lean_object* v_ref_1860_; lean_object* v___y_1861_; uint8_t v___y_1862_; lean_object* v___x_1863_; uint8_t v_tag_1864_; 
v_ref_1860_ = lean_ctor_get(v___y_1857_, 2);
{
struct lean_results_1 _res = l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_MVarId_intro1___00spec__0_spec__0(v_msg_1854_, v___y_1855_, v___y_1856_, v___y_1857_, v___y_1858_);
v___y_1861_ = _res.v0;
v___y_1862_ = _res.v1;
}
lean_inc(v_ref_1860_);
v___x_1863_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1863_, 0, v_ref_1860_);
lean_ctor_set(v___x_1863_, 1, v___y_1861_);
v_tag_1864_ = 1;
struct lean_results_1 _res = {v___x_1863_, v_tag_1864_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_MVarId_intro1___00spec__0___redArg___boxed(lean_object* v_msg_1865_, lean_object* v___y_1866_, lean_object* v___y_1867_, lean_object* v___y_1868_, lean_object* v___y_1869_, lean_object* v___y_1870_){
_start:
{
lean_object* v_res_1871_; 
{
struct lean_results_1 _res = l_Lean_throwError___at___00Lean_MVarId_intro1___00spec__0___redArg(v_msg_1865_, v___y_1866_, v___y_1867_, v___y_1868_, v___y_1869_);
v_res_1871_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1871_, 0, _res.v0);
}
lean_dec(v___y_1869_);
lean_dec_ref(v___y_1868_);
lean_dec(v___y_1867_);
lean_dec_ref(v___y_1866_);
return v_res_1871_;
}
}
static lean_object* _init_l_Lean_MVarId_intro1___00__lam__0___closed__1(void){
_start:
{
lean_object* v___x_1873_; lean_object* v___x_1874_; 
v___x_1873_ = ((lean_object*)(l_Lean_MVarId_intro1___00__lam__0___closed__0));
v___x_1874_ = l_Lean_stringToMessageData(v___x_1873_);
return v___x_1874_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_intro1___00__lam__0(lean_object* v_mvarId_1875_, lean_object* v___y_1876_, lean_object* v___y_1877_, lean_object* v___y_1878_, lean_object* v___y_1879_){
_start:
{
lean_object* v___y_1881_; uint8_t v___y_1882_; 
lean_inc(v_mvarId_1875_);
{
struct lean_results_1 _res = l_Lean_MVarId_getType_x27(v_mvarId_1875_, v___y_1876_, v___y_1877_, v___y_1878_, v___y_1879_);
v___y_1881_ = _res.v0;
v___y_1882_ = _res.v1;
}
if (v___y_1882_ == 0)
{
if (lean_obj_tag(v___y_1881_) == 7)
{
lean_object* v_binderName_1883_; lean_object* v_binderType_1884_; lean_object* v_body_1885_; uint8_t v_binderInfo_1886_; lean_object* v___y_1888_; lean_object* v___y_1889_; lean_object* v___y_1890_; lean_object* v___y_1891_; uint8_t v___x_1903_; 
v_binderName_1883_ = lean_ctor_get(v___y_1881_, 0);
lean_inc(v_binderName_1883_);
v_binderType_1884_ = lean_ctor_get(v___y_1881_, 1);
lean_inc_ref(v_binderType_1884_);
v_body_1885_ = lean_ctor_get(v___y_1881_, 2);
lean_inc_ref(v_body_1885_);
v_binderInfo_1886_ = lean_ctor_get_uint8(v___y_1881_, sizeof(void*)*3 + 8);
lean_dec_ref_known(v___y_1881_, 3);
v___x_1903_ = l_Lean_Expr_hasLooseBVars(v_body_1885_);
if (v___x_1903_ == 0)
{
v___y_1888_ = v___y_1876_;
v___y_1889_ = v___y_1877_;
v___y_1890_ = v___y_1878_;
v___y_1891_ = v___y_1879_;
goto v___jp_1887_;
}
else
{
lean_object* v___x_1904_; lean_object* v___x_1905_; lean_object* v___x_1906_; lean_object* v___y_1907_; uint8_t v___y_1908_; uint8_t v_tag_1909_; 
lean_dec_ref(v_body_1885_);
lean_dec_ref(v_binderType_1884_);
lean_dec(v_binderName_1883_);
v___x_1904_ = lean_obj_once(&l_Lean_MVarId_intro1___00__lam__0___closed__1, &l_Lean_MVarId_intro1___00__lam__0___closed__1_once, _init_l_Lean_MVarId_intro1___00__lam__0___closed__1);
v___x_1905_ = lean_alloc_ctor(2, 1, 0);
lean_ctor_set(v___x_1905_, 0, v_mvarId_1875_);
v___x_1906_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1906_, 0, v___x_1904_);
lean_ctor_set(v___x_1906_, 1, v___x_1905_);
{
struct lean_results_1 _res = l_Lean_throwError___at___00Lean_MVarId_intro1___00spec__0___redArg(v___x_1906_, v___y_1876_, v___y_1877_, v___y_1878_, v___y_1879_);
v___y_1907_ = _res.v0;
v___y_1908_ = _res.v1;
}
v_tag_1909_ = 1;
struct lean_results_1 _res = {v___y_1907_, v_tag_1909_};
return _res;
}
v___jp_1887_:
{
lean_object* v___y_1892_; uint8_t v___y_1893_; 
lean_inc(v_mvarId_1875_);
{
struct lean_results_1 _res = l_Lean_MVarId_getTag(v_mvarId_1875_, v___y_1888_, v___y_1889_, v___y_1890_, v___y_1891_);
v___y_1892_ = _res.v0;
v___y_1893_ = _res.v1;
}
if (v___y_1893_ == 0)
{
lean_object* v___y_1894_; uint8_t v___y_1895_; 
{
struct lean_results_1 _res = l_Lean_Meta_mkFreshExprSyntheticOpaqueMVar(v_body_1885_, v___y_1892_, v___y_1888_, v___y_1889_, v___y_1890_, v___y_1891_);
v___y_1894_ = _res.v0;
v___y_1895_ = _res.v1;
}
if (v___y_1895_ == 0)
{
lean_object* v___x_1896_; lean_object* v___y_1897_; uint8_t v___y_1898_; lean_object* v___x_1899_; uint8_t v_tag_1900_; 
lean_inc(v___y_1894_);
v___x_1896_ = l_Lean_Expr_lam___override(v_binderName_1883_, v_binderType_1884_, v___y_1894_, v_binderInfo_1886_);
{
struct lean_results_1 _res = l_Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Intro_0__Lean_Meta_introNImp_loop___at___00Lean_Meta_introNCore_spec__0_spec__0___redArg(v_mvarId_1875_, v___x_1896_, v___y_1889_);
v___y_1897_ = _res.v0;
v___y_1898_ = _res.v1;
}
lean_dec(v___y_1897_);
v___x_1899_ = l_Lean_Expr_mvarId_x21(v___y_1894_);
lean_dec(v___y_1894_);
v_tag_1900_ = 0;
struct lean_results_1 _res = {v___x_1899_, v_tag_1900_};
return _res;
}
else
{
uint8_t v_tag_1901_; 
lean_dec_ref(v_binderType_1884_);
lean_dec(v_binderName_1883_);
lean_dec(v_mvarId_1875_);
v_tag_1901_ = 1;
struct lean_results_1 _res = {v___y_1894_, v_tag_1901_};
return _res;
}
}
else
{
uint8_t v_tag_1902_; 
lean_dec_ref(v_body_1885_);
lean_dec_ref(v_binderType_1884_);
lean_dec(v_binderName_1883_);
lean_dec(v_mvarId_1875_);
v_tag_1902_ = 1;
struct lean_results_1 _res = {v___y_1892_, v_tag_1902_};
return _res;
}
}
}
else
{
lean_object* v___x_1910_; lean_object* v___x_1911_; lean_object* v___x_1912_; 
lean_dec(v___y_1881_);
v___x_1910_ = lean_obj_once(&l_Lean_MVarId_intro1___00__lam__0___closed__1, &l_Lean_MVarId_intro1___00__lam__0___closed__1_once, _init_l_Lean_MVarId_intro1___00__lam__0___closed__1);
v___x_1911_ = lean_alloc_ctor(2, 1, 0);
lean_ctor_set(v___x_1911_, 0, v_mvarId_1875_);
v___x_1912_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1912_, 0, v___x_1910_);
lean_ctor_set(v___x_1912_, 1, v___x_1911_);
return l_Lean_throwError___at___00Lean_MVarId_intro1___00spec__0___redArg(v___x_1912_, v___y_1876_, v___y_1877_, v___y_1878_, v___y_1879_);
}
}
else
{
uint8_t v_tag_1915_; 
lean_dec(v_mvarId_1875_);
v_tag_1915_ = 1;
struct lean_results_1 _res = {v___y_1881_, v_tag_1915_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_intro1___00__lam__0___boxed(lean_object* v_mvarId_1916_, lean_object* v___y_1917_, lean_object* v___y_1918_, lean_object* v___y_1919_, lean_object* v___y_1920_, lean_object* v___y_1921_){
_start:
{
lean_object* v_res_1922_; 
{
struct lean_results_1 _res = l_Lean_MVarId_intro1___00__lam__0(v_mvarId_1916_, v___y_1917_, v___y_1918_, v___y_1919_, v___y_1920_);
v_res_1922_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1922_, 0, _res.v0);
}
lean_dec(v___y_1920_);
lean_dec_ref(v___y_1919_);
lean_dec(v___y_1918_);
lean_dec_ref(v___y_1917_);
return v_res_1922_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_intro1__(lean_object* v_mvarId_1923_, lean_object* v_a_1924_, lean_object* v_a_1925_, lean_object* v_a_1926_, lean_object* v_a_1927_){
_start:
{
lean_object* v___f_1929_; 
lean_inc(v_mvarId_1923_);
v___f_1929_ = lean_alloc_closure((void*)(l_Lean_MVarId_intro1___00__lam__0___boxed), 6, 1);
lean_closure_set(v___f_1929_, 0, v_mvarId_1923_);
return l_Lean_MVarId_withContext___at___00Lean_Meta_introNCore_spec__2___redArg(v_mvarId_1923_, v___f_1929_, v_a_1924_, v_a_1925_, v_a_1926_, v_a_1927_);
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_intro1___00__boxed(lean_object* v_mvarId_1932_, lean_object* v_a_1933_, lean_object* v_a_1934_, lean_object* v_a_1935_, lean_object* v_a_1936_, lean_object* v_a_1937_){
_start:
{
lean_object* v_res_1938_; 
{
struct lean_results_1 _res = l_Lean_MVarId_intro1__(v_mvarId_1932_, v_a_1933_, v_a_1934_, v_a_1935_, v_a_1936_);
v_res_1938_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1938_, 0, _res.v0);
}
lean_dec(v_a_1936_);
lean_dec_ref(v_a_1935_);
lean_dec(v_a_1934_);
lean_dec_ref(v_a_1933_);
return v_res_1938_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_MVarId_intro1___00spec__0(lean_object* v_00_u03b1_1939_, lean_object* v_msg_1940_, lean_object* v___y_1941_, lean_object* v___y_1942_, lean_object* v___y_1943_, lean_object* v___y_1944_){
_start:
{
return l_Lean_throwError___at___00Lean_MVarId_intro1___00spec__0___redArg(v_msg_1940_, v___y_1941_, v___y_1942_, v___y_1943_, v___y_1944_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_MVarId_intro1___00spec__0___boxed(lean_object* v_00_u03b1_1948_, lean_object* v_msg_1949_, lean_object* v___y_1950_, lean_object* v___y_1951_, lean_object* v___y_1952_, lean_object* v___y_1953_, lean_object* v___y_1954_){
_start:
{
lean_object* v_res_1955_; 
{
struct lean_results_1 _res = l_Lean_throwError___at___00Lean_MVarId_intro1___00spec__0(v_00_u03b1_1948_, v_msg_1949_, v___y_1950_, v___y_1951_, v___y_1952_, v___y_1953_);
v_res_1955_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1955_, 0, _res.v0);
}
lean_dec(v___y_1953_);
lean_dec_ref(v___y_1952_);
lean_dec(v___y_1951_);
lean_dec_ref(v___y_1950_);
return v_res_1955_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_getIntrosSize(lean_object* v_x_1956_){
_start:
{
switch(lean_ptr_tag(v_x_1956_))
{
case 7:
{
lean_object* v_body_1957_; lean_object* v___x_1958_; lean_object* v___x_1959_; lean_object* v___x_1960_; 
v_body_1957_ = lean_ctor_get(v_x_1956_, 2);
v___x_1958_ = l_Lean_Meta_getIntrosSize(v_body_1957_);
v___x_1959_ = lean_unsigned_to_nat(1u);
v___x_1960_ = lean_nat_add(v___x_1958_, v___x_1959_);
lean_dec(v___x_1958_);
return v___x_1960_;
}
case 8:
{
lean_object* v_body_1961_; lean_object* v___x_1962_; lean_object* v___x_1963_; lean_object* v___x_1964_; 
v_body_1961_ = lean_ctor_get(v_x_1956_, 3);
v___x_1962_ = l_Lean_Meta_getIntrosSize(v_body_1961_);
v___x_1963_ = lean_unsigned_to_nat(1u);
v___x_1964_ = lean_nat_add(v___x_1962_, v___x_1963_);
lean_dec(v___x_1962_);
return v___x_1964_;
}
case 10:
{
lean_object* v_expr_1965_; 
v_expr_1965_ = lean_ctor_get(v_x_1956_, 1);
v_x_1956_ = v_expr_1965_;
goto _start;
}
default: 
{
lean_object* v___x_1967_; 
v___x_1967_ = lean_unsigned_to_nat(0u);
return v___x_1967_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_getIntrosSize___boxed(lean_object* v_x_1968_){
_start:
{
lean_object* v_res_1969_; 
v_res_1969_ = l_Lean_Meta_getIntrosSize(v_x_1968_);
lean_dec_ref(v_x_1968_);
return v_res_1969_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_intros(lean_object* v_mvarId_1970_, lean_object* v_a_1971_, lean_object* v_a_1972_, lean_object* v_a_1973_, lean_object* v_a_1974_){
_start:
{
lean_object* v___y_1976_; uint8_t v___y_1977_; 
lean_inc(v_mvarId_1970_);
{
struct lean_results_1 _res = l_Lean_MVarId_getType(v_mvarId_1970_, v_a_1971_, v_a_1972_, v_a_1973_, v_a_1974_);
v___y_1976_ = _res.v0;
v___y_1977_ = _res.v1;
}
if (v___y_1977_ == 0)
{
lean_object* v___y_1978_; uint8_t v___y_1979_; lean_object* v___x_1980_; lean_object* v___x_1981_; uint8_t v___x_1982_; 
{
struct lean_results_1 _res = l_Lean_instantiateMVars___at___00__private_Lean_Meta_Tactic_Intro_0__Lean_Meta_introNImp_loop___at___00Lean_Meta_introNCore_spec__0_spec__4___redArg(v___y_1976_, v_a_1972_);
v___y_1978_ = _res.v0;
v___y_1979_ = _res.v1;
}
v___x_1980_ = l_Lean_Meta_getIntrosSize(v___y_1978_);
lean_dec(v___y_1978_);
v___x_1981_ = lean_unsigned_to_nat(0u);
v___x_1982_ = lean_nat_dec_eq(v___x_1980_, v___x_1981_);
if (v___x_1982_ == 0)
{
lean_object* v___x_1983_; 
v___x_1983_ = lean_box(0);
return l_Lean_Meta_introNCore(v_mvarId_1970_, v___x_1980_, v___x_1983_, v___x_1982_, v___x_1982_, v_a_1971_, v_a_1972_, v_a_1973_, v_a_1974_);
}
else
{
lean_object* v___x_1986_; lean_object* v___x_1987_; uint8_t v_tag_1988_; 
lean_dec(v___x_1980_);
v___x_1986_ = ((lean_object*)(l_Lean_Meta_introNCore___closed__0));
v___x_1987_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1987_, 0, v___x_1986_);
lean_ctor_set(v___x_1987_, 1, v_mvarId_1970_);
v_tag_1988_ = 0;
struct lean_results_1 _res = {v___x_1987_, v_tag_1988_};
return _res;
}
}
else
{
uint8_t v_tag_1989_; 
lean_dec(v_mvarId_1970_);
v_tag_1989_ = 1;
struct lean_results_1 _res = {v___y_1976_, v_tag_1989_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_intros___boxed(lean_object* v_mvarId_1990_, lean_object* v_a_1991_, lean_object* v_a_1992_, lean_object* v_a_1993_, lean_object* v_a_1994_, lean_object* v_a_1995_){
_start:
{
lean_object* v_res_1996_; 
{
struct lean_results_1 _res = l_Lean_MVarId_intros(v_mvarId_1990_, v_a_1991_, v_a_1992_, v_a_1993_, v_a_1994_);
v_res_1996_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1996_, 0, _res.v0);
}
lean_dec(v_a_1994_);
lean_dec_ref(v_a_1993_);
lean_dec(v_a_1992_);
lean_dec_ref(v_a_1991_);
return v_res_1996_;
}
}
lean_object* runtime_initialize_Lean_Meta_Tactic_Util(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lean_Meta_Tactic_Intro(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Lean_Meta_Tactic_Util(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Meta_Tactic_Intro_0__Lean_Meta_initFn_00___x40_Lean_Meta_Tactic_Intro_3089346791____hygCtx___hyg_4____boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
l_Lean_Meta_tactic_hygienic = lean_io_result_get_value(res);
lean_mark_persistent(l_Lean_Meta_tactic_hygienic);
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lean_Meta_Tactic_Intro(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Lean_Meta_Tactic_Util(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lean_Meta_Tactic_Intro(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Lean_Meta_Tactic_Util(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Tactic_Intro(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lean_Meta_Tactic_Intro(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lean_Meta_Tactic_Intro(builtin);
}
#ifdef __cplusplus
}
#endif
