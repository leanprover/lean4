// Lean compiler output
// Module: Lean.Meta.HaveTelescope
// Imports: public import Lean.Meta.Basic public import Lean.Meta.MonadSimp import Lean.Util.CollectFVars import Lean.Util.CollectLooseBVars import Lean.Meta.AppBuilder import Init.While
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
lean_object* lean_array_get_size(lean_object*);
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
lean_object* lean_ensure_exclusive_array(lean_object*);
lean_object* lean_array_fget_borrowed(lean_object*, lean_object*);
lean_object* lean_array_fset_exclusive_no_dec(lean_object*, lean_object*, lean_object*);
uint64_t lean_uint64_of_nat(lean_object*);
uint64_t lean_uint64_shift_right(uint64_t, uint64_t);
uint64_t lean_uint64_xor(uint64_t, uint64_t);
size_t lean_uint64_to_usize(uint64_t);
size_t lean_usize_of_nat(lean_object*);
size_t lean_usize_sub(size_t, size_t);
size_t lean_usize_land(size_t, size_t);
lean_object* lean_array_uget_borrowed(lean_object*, size_t);
lean_object* lean_array_uset(lean_object*, size_t, lean_object*);
lean_object* lean_nat_add(lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr1(lean_object*);
lean_object* l_Lean_Name_append(lean_object*, lean_object*);
uint8_t l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_stringToMessageData(lean_object*);
lean_object* l_Lean_MessageData_ofName(lean_object*);
lean_object* l_Lean_MessageData_ofExpr(lean_object*);
lean_object* l_Lean_addTrace___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
extern lean_object* l_Lean_instInhabitedExpr;
lean_object* lean_nat_sub(lean_object*, lean_object*);
lean_object* lean_array_get_borrowed(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Expr_fvarId_x21(lean_object*);
uint8_t l___private_Lean_Data_Name_0__Lean_Name_quickCmpImpl(lean_object*, lean_object*);
struct lean_results_1 {
lean_object* v0;
uint8_t v1;
};
struct lean_results_1 l_Lean_FVarId_getDecl___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_LocalDecl_type(lean_object*);
lean_object* l_Lean_collectFVars(lean_object*, lean_object*);
lean_object* l_Lean_LocalDecl_value(lean_object*, uint8_t);
lean_object* lean_array_push(lean_object*, lean_object*);
lean_object* l_Lean_Meta_instMonadMetaM___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
lean_object* l_Lean_Level_param___override(lean_object*);
lean_object* l_Lean_Expr_const___override(lean_object*, lean_object*);
lean_object* lean_mk_array(lean_object*, lean_object*);
lean_object* l_Lean_Expr_collectLooseBVars(lean_object*, lean_object*);
uint8_t lean_usize_dec_eq(size_t, size_t);
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
lean_object* lean_nat_mul(lean_object*, lean_object*);
lean_object* lean_nat_div(lean_object*, lean_object*);
uint8_t lean_nat_dec_le(lean_object*, lean_object*);
lean_object* lean_array_propagate_mark(lean_object*, lean_object*);
size_t lean_usize_add(size_t, size_t);
lean_object* lean_expr_instantiate_rev(lean_object*, lean_object*);
lean_object* lean_infer_type(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_getLevel(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_CollectFVars_State_ofFVarSet(lean_object*, lean_object*);
lean_object* l_Lean_Meta_getLevel___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_st_ref_get(lean_object*);
lean_object* l_Lean_Name_num___override(lean_object*, lean_object*);
lean_object* lean_st_ref_take(lean_object*);
lean_object* lean_st_ref_put(lean_object*, lean_object*);
lean_object* l_Lean_LocalContext_addDecl(lean_object*, lean_object*);
lean_object* l_Lean_mkFVar(lean_object*);
lean_object* l_instInhabitedOfMonad___redArg(lean_object*, lean_object*);
lean_object* l_Array_reverse___redArg(lean_object*);
struct lean_results_1 l_Lean_Meta_mkLetFVars(lean_object*, lean_object*, uint8_t, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l___private_Lean_Meta_Basic_0__Lean_Meta_lambdaTelescopeImp(lean_object*, lean_object*, uint8_t, uint8_t, uint8_t, uint8_t, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t lean_expr_eqv(lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr2(lean_object*, lean_object*);
lean_object* l_Lean_mkConst(lean_object*, lean_object*);
lean_object* l_Lean_mkAppB(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_mkApp3(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_mkExpectedPropHint(lean_object*, lean_object*);
lean_object* l_Lean_mkApp6(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_instMonadEIO___redArg();
lean_object* l_StateRefT_x27_instMonad___redArg(lean_object*);
lean_object* l_Lean_Core_instMonadCoreM___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Core_instMonadCoreM___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_ReaderT_instFunctorOfMonad___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_ReaderT_instFunctorOfMonad___redArg___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_ReaderT_instApplicativeOfMonad___redArg___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_ReaderT_instApplicativeOfMonad___redArg___lam__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_ReaderT_instApplicativeOfMonad___redArg___lam__4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_instMonadMetaM___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
extern lean_object* l_Lean_Core_instMonadTraceCoreM;
lean_object* l_StateRefT_x27_lift___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_instMonadTraceOfMonadLift___redArg(lean_object*, lean_object*);
lean_object* l_ReaderT_instMonadLift___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*);
extern lean_object* l_Lean_Core_instMonadQuotationCoreM;
lean_object* l_StateRefT_x27_instMonadFunctor___aux__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_instMonadQuotationOfMonadFunctorOfMonadLift___redArg(lean_object*, lean_object*, lean_object*);
lean_object* l_ReaderT_instMonadFunctor___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*);
extern lean_object* l_Lean_Meta_instAddMessageContextMetaM;
lean_object* lean_expr_abstract(lean_object*, lean_object*);
lean_object* l_Lean_Expr_cleanupAnnotations(lean_object*);
uint8_t l_Lean_Expr_isApp(lean_object*);
lean_object* l_Lean_Expr_appFnCleanup___redArg(lean_object*);
uint8_t l_Lean_Expr_isConstOf(lean_object*, lean_object*);
uint8_t l_Lean_Expr_isAppOfArity(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Expr_getAppFn(lean_object*);
uint8_t lean_string_dec_eq(lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr4(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_mkPanicMessageWithDecl(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_panic___redArg(lean_object*, lean_object*);
lean_object* l_Lean_LocalDecl_toExpr(lean_object*);
lean_object* l_Lean_mkLambda(lean_object*, uint8_t, lean_object*, lean_object*);
lean_object* l_Lean_Expr_app___override(lean_object*, lean_object*);
lean_object* l_Lean_Expr_letE___override(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t);
lean_object* l_Lean_Meta_withExistingLocalDecls___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t lean_expr_has_loose_bvar(lean_object*, lean_object*);
lean_object* lean_expr_lower_loose_bvars(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_mkApp8(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_array_set(lean_object*, lean_object*, lean_object*);
lean_object* lean_array_get(lean_object*, lean_object*, lean_object*);
extern lean_object* l_Lean_instInhabitedLocalDecl_default;
lean_object* lean_obj_tag_nat(lean_object*);
static lean_once_cell_t l_Lean_Meta_instInhabitedHaveInfo_default___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_instInhabitedHaveInfo_default___closed__0;
static lean_once_cell_t l_Lean_Meta_instInhabitedHaveInfo_default___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_instInhabitedHaveInfo_default___closed__1;
static lean_once_cell_t l_Lean_Meta_instInhabitedHaveInfo_default___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_instInhabitedHaveInfo_default___closed__2;
LEAN_EXPORT lean_object* l_Lean_Meta_instInhabitedHaveInfo_default;
LEAN_EXPORT lean_object* l_Lean_Meta_instInhabitedHaveInfo;
static const lean_array_object l_Lean_Meta_instInhabitedHaveTelescopeInfo_default___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_Meta_instInhabitedHaveTelescopeInfo_default___closed__0 = (const lean_object*)&l_Lean_Meta_instInhabitedHaveTelescopeInfo_default___closed__0_value;
static const lean_string_object l_Lean_Meta_instInhabitedHaveTelescopeInfo_default___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 28, .m_capacity = 28, .m_length = 27, .m_data = "_have_telescope_info_dummy_"};
static const lean_object* l_Lean_Meta_instInhabitedHaveTelescopeInfo_default___closed__1 = (const lean_object*)&l_Lean_Meta_instInhabitedHaveTelescopeInfo_default___closed__1_value;
static const lean_ctor_object l_Lean_Meta_instInhabitedHaveTelescopeInfo_default___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_instInhabitedHaveTelescopeInfo_default___closed__1_value),LEAN_SCALAR_PTR_LITERAL(6, 236, 171, 204, 19, 216, 21, 195)}};
static const lean_object* l_Lean_Meta_instInhabitedHaveTelescopeInfo_default___closed__2 = (const lean_object*)&l_Lean_Meta_instInhabitedHaveTelescopeInfo_default___closed__2_value;
static lean_once_cell_t l_Lean_Meta_instInhabitedHaveTelescopeInfo_default___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_instInhabitedHaveTelescopeInfo_default___closed__3;
static lean_once_cell_t l_Lean_Meta_instInhabitedHaveTelescopeInfo_default___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_instInhabitedHaveTelescopeInfo_default___closed__4;
static lean_once_cell_t l_Lean_Meta_instInhabitedHaveTelescopeInfo_default___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_instInhabitedHaveTelescopeInfo_default___closed__5;
LEAN_EXPORT lean_object* l_Lean_Meta_instInhabitedHaveTelescopeInfo_default;
LEAN_EXPORT lean_object* l_Lean_Meta_instInhabitedHaveTelescopeInfo;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLCtx_x27___at___00__private_Lean_Meta_HaveTelescope_0__Lean_Meta_getHaveTelescopeInfo_collect_spec__5___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLCtx_x27___at___00__private_Lean_Meta_HaveTelescope_0__Lean_Meta_getHaveTelescopeInfo_collect_spec__5___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLCtx_x27___at___00__private_Lean_Meta_HaveTelescope_0__Lean_Meta_getHaveTelescopeInfo_collect_spec__5(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLCtx_x27___at___00__private_Lean_Meta_HaveTelescope_0__Lean_Meta_getHaveTelescopeInfo_collect_spec__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Meta_HaveTelescope_0__Lean_Meta_getHaveTelescopeInfo_collect_spec__0_spec__1_spec__3_spec__10___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Meta_HaveTelescope_0__Lean_Meta_getHaveTelescopeInfo_collect_spec__0_spec__1_spec__3___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Meta_HaveTelescope_0__Lean_Meta_getHaveTelescopeInfo_collect_spec__0_spec__1___redArg(lean_object*);
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Meta_HaveTelescope_0__Lean_Meta_getHaveTelescopeInfo_collect_spec__0_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Meta_HaveTelescope_0__Lean_Meta_getHaveTelescopeInfo_collect_spec__0_spec__0___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Meta_HaveTelescope_0__Lean_Meta_getHaveTelescopeInfo_collect_spec__0___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Lean_Meta_HaveTelescope_0__Lean_Meta_getHaveTelescopeInfo_collect_spec__1(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Lean_Meta_HaveTelescope_0__Lean_Meta_getHaveTelescopeInfo_collect_spec__1___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Meta_HaveTelescope_0__Lean_Meta_getHaveTelescopeInfo_collect_spec__2(lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Meta_HaveTelescope_0__Lean_Meta_getHaveTelescopeInfo_collect_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_getHaveTelescopeInfo_collect___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_getHaveTelescopeInfo_collect___lam__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DTreeMap_Internal_Impl_contains___at___00__private_Lean_Meta_HaveTelescope_0__Lean_Meta_getHaveTelescopeInfo_collect_spec__3___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_contains___at___00__private_Lean_Meta_HaveTelescope_0__Lean_Meta_getHaveTelescopeInfo_collect_spec__3___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Nat_Fold_0__Nat_foldTR_loop___at___00__private_Lean_Meta_HaveTelescope_0__Lean_Meta_getHaveTelescopeInfo_collect_spec__4___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Nat_Fold_0__Nat_foldTR_loop___at___00__private_Lean_Meta_HaveTelescope_0__Lean_Meta_getHaveTelescopeInfo_collect_spec__4___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_array_object l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_getHaveTelescopeInfo_collect___lam__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_getHaveTelescopeInfo_collect___lam__1___closed__0 = (const lean_object*)&l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_getHaveTelescopeInfo_collect___lam__1___closed__0_value;
static lean_once_cell_t l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_getHaveTelescopeInfo_collect___lam__1___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_getHaveTelescopeInfo_collect___lam__1___closed__1;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_getHaveTelescopeInfo_collect___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_getHaveTelescopeInfo_collect___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_mkFreshId___at___00Lean_mkFreshFVarId___at___00__private_Lean_Meta_HaveTelescope_0__Lean_Meta_getHaveTelescopeInfo_collect_spec__6_spec__8___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkFreshId___at___00Lean_mkFreshFVarId___at___00__private_Lean_Meta_HaveTelescope_0__Lean_Meta_getHaveTelescopeInfo_collect_spec__6_spec__8___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_mkFreshFVarId___at___00__private_Lean_Meta_HaveTelescope_0__Lean_Meta_getHaveTelescopeInfo_collect_spec__6(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkFreshFVarId___at___00__private_Lean_Meta_HaveTelescope_0__Lean_Meta_getHaveTelescopeInfo_collect_spec__6___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_getHaveTelescopeInfo_collect(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_getHaveTelescopeInfo_collect___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Meta_HaveTelescope_0__Lean_Meta_getHaveTelescopeInfo_collect_spec__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DTreeMap_Internal_Impl_contains___at___00__private_Lean_Meta_HaveTelescope_0__Lean_Meta_getHaveTelescopeInfo_collect_spec__3(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_contains___at___00__private_Lean_Meta_HaveTelescope_0__Lean_Meta_getHaveTelescopeInfo_collect_spec__3___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Nat_Fold_0__Nat_foldTR_loop___at___00__private_Lean_Meta_HaveTelescope_0__Lean_Meta_getHaveTelescopeInfo_collect_spec__4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Nat_Fold_0__Nat_foldTR_loop___at___00__private_Lean_Meta_HaveTelescope_0__Lean_Meta_getHaveTelescopeInfo_collect_spec__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_mkFreshId___at___00Lean_mkFreshFVarId___at___00__private_Lean_Meta_HaveTelescope_0__Lean_Meta_getHaveTelescopeInfo_collect_spec__6_spec__8(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkFreshId___at___00Lean_mkFreshFVarId___at___00__private_Lean_Meta_HaveTelescope_0__Lean_Meta_getHaveTelescopeInfo_collect_spec__6_spec__8___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Meta_HaveTelescope_0__Lean_Meta_getHaveTelescopeInfo_collect_spec__0_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Meta_HaveTelescope_0__Lean_Meta_getHaveTelescopeInfo_collect_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Meta_HaveTelescope_0__Lean_Meta_getHaveTelescopeInfo_collect_spec__0_spec__1(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Meta_HaveTelescope_0__Lean_Meta_getHaveTelescopeInfo_collect_spec__0_spec__1_spec__3(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Meta_HaveTelescope_0__Lean_Meta_getHaveTelescopeInfo_collect_spec__0_spec__1_spec__3_spec__10(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_getHaveTelescopeInfo(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_getHaveTelescopeInfo___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Lean_Meta_HaveTelescope_0__Lean_Meta_HaveTelescopeInfo_computeFixedUsed_updateArrayFromBackDeps_spec__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Lean_Meta_HaveTelescope_0__Lean_Meta_HaveTelescopeInfo_computeFixedUsed_updateArrayFromBackDeps_spec__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Meta_HaveTelescope_0__Lean_Meta_HaveTelescopeInfo_computeFixedUsed_updateArrayFromBackDeps_spec__1(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Meta_HaveTelescope_0__Lean_Meta_HaveTelescopeInfo_computeFixedUsed_updateArrayFromBackDeps_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_HaveTelescopeInfo_computeFixedUsed_updateArrayFromBackDeps(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_HaveTelescopeInfo_computeFixedUsed_updateArrayFromBackDeps___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_HaveTelescope_0__Lean_Meta_HaveTelescopeInfo_computeFixedUsed_go_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_HaveTelescope_0__Lean_Meta_HaveTelescopeInfo_computeFixedUsed_go_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_HaveTelescopeInfo_computeFixedUsed_go(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_HaveTelescopeInfo_computeFixedUsed_go___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_HaveTelescope_0__Lean_Meta_HaveTelescopeInfo_computeFixedUsed_go_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_HaveTelescope_0__Lean_Meta_HaveTelescopeInfo_computeFixedUsed_go_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_array_object l_Lean_Meta_HaveTelescopeInfo_computeFixedUsed___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_Meta_HaveTelescopeInfo_computeFixedUsed___closed__0 = (const lean_object*)&l_Lean_Meta_HaveTelescopeInfo_computeFixedUsed___closed__0_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_HaveTelescopeInfo_computeFixedUsed(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_HaveTelescopeInfo_computeFixedUsed___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Meta_instInhabitedSimpHaveResult_default___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 20, .m_capacity = 20, .m_length = 19, .m_data = "_inhabitedExprDummy"};
static const lean_object* l_Lean_Meta_instInhabitedSimpHaveResult_default___closed__0 = (const lean_object*)&l_Lean_Meta_instInhabitedSimpHaveResult_default___closed__0_value;
static const lean_ctor_object l_Lean_Meta_instInhabitedSimpHaveResult_default___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_instInhabitedSimpHaveResult_default___closed__0_value),LEAN_SCALAR_PTR_LITERAL(37, 247, 56, 151, 29, 116, 116, 243)}};
static const lean_object* l_Lean_Meta_instInhabitedSimpHaveResult_default___closed__1 = (const lean_object*)&l_Lean_Meta_instInhabitedSimpHaveResult_default___closed__1_value;
static lean_once_cell_t l_Lean_Meta_instInhabitedSimpHaveResult_default___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_instInhabitedSimpHaveResult_default___closed__2;
static lean_once_cell_t l_Lean_Meta_instInhabitedSimpHaveResult_default___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_instInhabitedSimpHaveResult_default___closed__3;
LEAN_EXPORT lean_object* l_Lean_Meta_instInhabitedSimpHaveResult_default;
LEAN_EXPORT lean_object* l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_instInhabitedSimpHaveResult;
static const lean_string_object l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux___redArg___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "Eq"};
static const lean_object* l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux___redArg___lam__0___closed__0 = (const lean_object*)&l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux___redArg___lam__0___closed__0_value;
static const lean_string_object l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux___redArg___lam__0___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "refl"};
static const lean_object* l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux___redArg___lam__0___closed__1 = (const lean_object*)&l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux___redArg___lam__0___closed__1_value;
static const lean_ctor_object l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux___redArg___lam__0___closed__2_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux___redArg___lam__0___closed__0_value),LEAN_SCALAR_PTR_LITERAL(143, 37, 101, 248, 9, 246, 191, 223)}};
static const lean_ctor_object l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux___redArg___lam__0___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux___redArg___lam__0___closed__2_value_aux_0),((lean_object*)&l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux___redArg___lam__0___closed__1_value),LEAN_SCALAR_PTR_LITERAL(72, 6, 107, 181, 0, 125, 21, 187)}};
static const lean_object* l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux___redArg___lam__0___closed__2 = (const lean_object*)&l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux___redArg___lam__0___closed__2_value;
static const lean_string_object l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux___redArg___lam__0___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "id"};
static const lean_object* l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux___redArg___lam__0___closed__3 = (const lean_object*)&l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux___redArg___lam__0___closed__3_value;
static const lean_ctor_object l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux___redArg___lam__0___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux___redArg___lam__0___closed__3_value),LEAN_SCALAR_PTR_LITERAL(223, 78, 141, 85, 50, 255, 216, 83)}};
static const lean_object* l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux___redArg___lam__0___closed__4 = (const lean_object*)&l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux___redArg___lam__0___closed__4_value;
static const lean_ctor_object l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux___redArg___lam__0___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux___redArg___lam__0___closed__0_value),LEAN_SCALAR_PTR_LITERAL(143, 37, 101, 248, 9, 246, 191, 223)}};
static const lean_object* l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux___redArg___lam__0___closed__5 = (const lean_object*)&l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux___redArg___lam__0___closed__5_value;
static const lean_string_object l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux___redArg___lam__0___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 17, .m_capacity = 17, .m_length = 16, .m_data = "have_unused_dep'"};
static const lean_object* l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux___redArg___lam__0___closed__6 = (const lean_object*)&l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux___redArg___lam__0___closed__6_value;
static const lean_string_object l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux___redArg___lam__0___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 13, .m_capacity = 13, .m_length = 12, .m_data = "have_unused'"};
static const lean_object* l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux___redArg___lam__0___closed__7 = (const lean_object*)&l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux___redArg___lam__0___closed__7_value;
static const lean_string_object l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux___redArg___lam__0___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 21, .m_capacity = 21, .m_length = 20, .m_data = "have_body_congr_dep'"};
static const lean_object* l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux___redArg___lam__0___closed__8 = (const lean_object*)&l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux___redArg___lam__0___closed__8_value;
static const lean_string_object l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux___redArg___lam__0___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 16, .m_capacity = 16, .m_length = 15, .m_data = "have_val_congr'"};
static const lean_object* l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux___redArg___lam__0___closed__9 = (const lean_object*)&l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux___redArg___lam__0___closed__9_value;
static const lean_string_object l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux___redArg___lam__0___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 17, .m_capacity = 17, .m_length = 16, .m_data = "have_body_congr'"};
static const lean_object* l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux___redArg___lam__0___closed__10 = (const lean_object*)&l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux___redArg___lam__0___closed__10_value;
static const lean_string_object l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux___redArg___lam__0___closed__11_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "have_congr'"};
static const lean_object* l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux___redArg___lam__0___closed__11 = (const lean_object*)&l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux___redArg___lam__0___closed__11_value;
LEAN_EXPORT lean_object* l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux___redArg___lam__0(lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux___redArg___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux___redArg___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux___redArg___lam__2___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "trace"};
static const lean_object* l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux___redArg___lam__2___closed__0 = (const lean_object*)&l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux___redArg___lam__2___closed__0_value;
static const lean_ctor_object l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux___redArg___lam__2___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux___redArg___lam__2___closed__0_value),LEAN_SCALAR_PTR_LITERAL(212, 145, 141, 177, 67, 149, 127, 197)}};
static const lean_object* l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux___redArg___lam__2___closed__1 = (const lean_object*)&l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux___redArg___lam__2___closed__1_value;
static const lean_string_object l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux___redArg___lam__2___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 34, .m_capacity = 34, .m_length = 33, .m_data = "have telescope; simplifying body "};
static const lean_object* l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux___redArg___lam__2___closed__2 = (const lean_object*)&l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux___redArg___lam__2___closed__2_value;
static lean_once_cell_t l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux___redArg___lam__2___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux___redArg___lam__2___closed__3;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux___redArg___lam__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux___redArg___lam__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_ctor_object l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux___redArg___lam__3___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux___redArg___lam__0___closed__8_value),LEAN_SCALAR_PTR_LITERAL(224, 171, 76, 175, 220, 234, 86, 123)}};
static const lean_object* l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux___redArg___lam__3___closed__0 = (const lean_object*)&l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux___redArg___lam__3___closed__0_value;
LEAN_EXPORT lean_object* l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux___redArg___lam__3(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, uint8_t, lean_object*, lean_object*, uint8_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux___redArg___lam__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux___redArg___lam__9(lean_object*, lean_object*);
static const lean_ctor_object l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux___redArg___lam__13___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux___redArg___lam__0___closed__7_value),LEAN_SCALAR_PTR_LITERAL(203, 102, 186, 241, 230, 68, 112, 189)}};
static const lean_object* l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux___redArg___lam__13___closed__0 = (const lean_object*)&l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux___redArg___lam__13___closed__0_value;
static const lean_ctor_object l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux___redArg___lam__13___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux___redArg___lam__0___closed__6_value),LEAN_SCALAR_PTR_LITERAL(231, 39, 204, 185, 148, 242, 27, 8)}};
static const lean_object* l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux___redArg___lam__13___closed__1 = (const lean_object*)&l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux___redArg___lam__13___closed__1_value;
LEAN_EXPORT lean_object* l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux___redArg___lam__13(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux___redArg___lam__13___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux___redArg___lam__15___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 24, .m_capacity = 24, .m_length = 23, .m_data = "have telescope; unused "};
static const lean_object* l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux___redArg___lam__15___closed__0 = (const lean_object*)&l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux___redArg___lam__15___closed__0_value;
static lean_once_cell_t l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux___redArg___lam__15___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux___redArg___lam__15___closed__1;
static const lean_string_object l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux___redArg___lam__15___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = " := "};
static const lean_object* l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux___redArg___lam__15___closed__2 = (const lean_object*)&l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux___redArg___lam__15___closed__2_value;
static lean_once_cell_t l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux___redArg___lam__15___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux___redArg___lam__15___closed__3;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux___redArg___lam__15(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux___redArg___lam__15___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux___redArg___lam__5___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 23, .m_capacity = 23, .m_length = 22, .m_data = "have telescope; fixed "};
static const lean_object* l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux___redArg___lam__5___closed__0 = (const lean_object*)&l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux___redArg___lam__5___closed__0_value;
static lean_once_cell_t l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux___redArg___lam__5___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux___redArg___lam__5___closed__1;
static const lean_string_object l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux___redArg___lam__5___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = " => "};
static const lean_object* l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux___redArg___lam__5___closed__2 = (const lean_object*)&l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux___redArg___lam__5___closed__2_value;
static lean_once_cell_t l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux___redArg___lam__5___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux___redArg___lam__5___closed__3;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux___redArg___lam__5(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux___redArg___lam__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux___redArg___lam__11(lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux___redArg___lam__11___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux___redArg___lam__10___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 27, .m_capacity = 27, .m_length = 26, .m_data = "have telescope; non-fixed "};
static const lean_object* l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux___redArg___lam__10___closed__0 = (const lean_object*)&l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux___redArg___lam__10___closed__0_value;
static lean_once_cell_t l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux___redArg___lam__10___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux___redArg___lam__10___closed__1;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux___redArg___lam__10(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux___redArg___lam__10___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux___redArg___lam__12___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "Debug"};
static const lean_object* l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux___redArg___lam__12___closed__0 = (const lean_object*)&l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux___redArg___lam__12___closed__0_value;
static const lean_string_object l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux___redArg___lam__12___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Meta"};
static const lean_object* l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux___redArg___lam__12___closed__1 = (const lean_object*)&l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux___redArg___lam__12___closed__1_value;
static const lean_string_object l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux___redArg___lam__12___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "Tactic"};
static const lean_object* l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux___redArg___lam__12___closed__2 = (const lean_object*)&l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux___redArg___lam__12___closed__2_value;
static const lean_string_object l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux___redArg___lam__12___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "simp"};
static const lean_object* l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux___redArg___lam__12___closed__3 = (const lean_object*)&l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux___redArg___lam__12___closed__3_value;
static const lean_ctor_object l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux___redArg___lam__12___closed__4_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux___redArg___lam__12___closed__0_value),LEAN_SCALAR_PTR_LITERAL(167, 248, 27, 31, 3, 126, 142, 13)}};
static const lean_ctor_object l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux___redArg___lam__12___closed__4_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux___redArg___lam__12___closed__4_value_aux_0),((lean_object*)&l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux___redArg___lam__12___closed__1_value),LEAN_SCALAR_PTR_LITERAL(119, 140, 6, 58, 231, 192, 8, 160)}};
static const lean_ctor_object l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux___redArg___lam__12___closed__4_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux___redArg___lam__12___closed__4_value_aux_1),((lean_object*)&l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux___redArg___lam__12___closed__2_value),LEAN_SCALAR_PTR_LITERAL(246, 39, 251, 153, 6, 255, 160, 132)}};
static const lean_ctor_object l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux___redArg___lam__12___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux___redArg___lam__12___closed__4_value_aux_2),((lean_object*)&l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux___redArg___lam__12___closed__3_value),LEAN_SCALAR_PTR_LITERAL(66, 96, 215, 110, 82, 218, 253, 207)}};
static const lean_object* l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux___redArg___lam__12___closed__4 = (const lean_object*)&l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux___redArg___lam__12___closed__4_value;
LEAN_EXPORT lean_object* l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux___redArg___lam__12(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux___redArg___lam__12___boxed(lean_object**);
static const lean_ctor_object l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux___redArg___lam__7___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux___redArg___lam__0___closed__10_value),LEAN_SCALAR_PTR_LITERAL(255, 213, 12, 50, 85, 170, 122, 222)}};
static const lean_object* l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux___redArg___lam__7___closed__0 = (const lean_object*)&l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux___redArg___lam__7___closed__0_value;
static const lean_ctor_object l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux___redArg___lam__7___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux___redArg___lam__0___closed__9_value),LEAN_SCALAR_PTR_LITERAL(238, 251, 30, 34, 208, 131, 54, 223)}};
static const lean_object* l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux___redArg___lam__7___closed__1 = (const lean_object*)&l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux___redArg___lam__7___closed__1_value;
static const lean_ctor_object l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux___redArg___lam__7___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux___redArg___lam__0___closed__11_value),LEAN_SCALAR_PTR_LITERAL(33, 35, 129, 148, 230, 9, 239, 46)}};
static const lean_object* l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux___redArg___lam__7___closed__2 = (const lean_object*)&l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux___redArg___lam__7___closed__2_value;
static const lean_string_object l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux___redArg___lam__7___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 24, .m_capacity = 24, .m_length = 23, .m_data = "Lean.Meta.HaveTelescope"};
static const lean_object* l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux___redArg___lam__7___closed__3 = (const lean_object*)&l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux___redArg___lam__7___closed__3_value;
static const lean_string_object l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux___redArg___lam__7___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 66, .m_capacity = 66, .m_length = 65, .m_data = "_private.Lean.Meta.HaveTelescope.0.Lean.Meta.simpHaveTelescopeAux"};
static const lean_object* l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux___redArg___lam__7___closed__4 = (const lean_object*)&l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux___redArg___lam__7___closed__4_value;
static const lean_string_object l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux___redArg___lam__7___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 58, .m_capacity = 58, .m_length = 57, .m_data = "assertion violation: !rb.exprType.hasLooseBVar 0\n        "};
static const lean_object* l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux___redArg___lam__7___closed__5 = (const lean_object*)&l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux___redArg___lam__7___closed__5_value;
static lean_once_cell_t l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux___redArg___lam__7___closed__6_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux___redArg___lam__7___closed__6;
LEAN_EXPORT lean_object* l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux___redArg___lam__7(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux___redArg___lam__7___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux___redArg___lam__14___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 23, .m_capacity = 23, .m_length = 22, .m_data = "_simp_let_unused_dummy"};
static const lean_object* l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux___redArg___lam__14___closed__0 = (const lean_object*)&l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux___redArg___lam__14___closed__0_value;
static const lean_ctor_object l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux___redArg___lam__14___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux___redArg___lam__14___closed__0_value),LEAN_SCALAR_PTR_LITERAL(131, 140, 102, 13, 80, 16, 156, 102)}};
static const lean_object* l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux___redArg___lam__14___closed__1 = (const lean_object*)&l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux___redArg___lam__14___closed__1_value;
static lean_once_cell_t l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux___redArg___closed__0;
static lean_once_cell_t l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux___redArg___closed__1;
static const lean_closure_object l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Core_instMonadCoreM___lam__0___boxed, .m_arity = 5, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux___redArg___closed__2 = (const lean_object*)&l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux___redArg___closed__2_value;
static const lean_closure_object l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux___redArg___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Core_instMonadCoreM___lam__1___boxed, .m_arity = 7, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux___redArg___closed__3 = (const lean_object*)&l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux___redArg___closed__3_value;
static const lean_closure_object l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux___redArg___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Meta_instMonadMetaM___lam__0___boxed, .m_arity = 7, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux___redArg___closed__4 = (const lean_object*)&l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux___redArg___closed__4_value;
static const lean_closure_object l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux___redArg___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Meta_instMonadMetaM___lam__1___boxed, .m_arity = 9, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux___redArg___closed__5 = (const lean_object*)&l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux___redArg___closed__5_value;
static const lean_closure_object l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux___redArg___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*3, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_StateRefT_x27_lift___boxed, .m_arity = 6, .m_num_fixed = 3, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1))} };
static const lean_object* l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux___redArg___closed__7 = (const lean_object*)&l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux___redArg___closed__7_value;
static lean_once_cell_t l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux___redArg___closed__8_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux___redArg___closed__8;
static const lean_closure_object l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux___redArg___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_ReaderT_instMonadLift___redArg___lam__0___boxed, .m_arity = 3, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux___redArg___closed__6 = (const lean_object*)&l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux___redArg___closed__6_value;
static lean_once_cell_t l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux___redArg___closed__9_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux___redArg___closed__9;
static const lean_closure_object l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux___redArg___closed__11_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*3, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_StateRefT_x27_instMonadFunctor___aux__1___boxed, .m_arity = 7, .m_num_fixed = 3, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1))} };
static const lean_object* l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux___redArg___closed__11 = (const lean_object*)&l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux___redArg___closed__11_value;
static lean_once_cell_t l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux___redArg___closed__12_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux___redArg___closed__12;
static const lean_closure_object l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux___redArg___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_ReaderT_instMonadFunctor___redArg___lam__0, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux___redArg___closed__10 = (const lean_object*)&l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux___redArg___closed__10_value;
static lean_once_cell_t l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux___redArg___closed__13_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux___redArg___closed__13;
static const lean_string_object l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux___redArg___closed__14_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 34, .m_capacity = 34, .m_length = 33, .m_data = "unreachable code has been reached"};
static const lean_object* l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux___redArg___closed__14 = (const lean_object*)&l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux___redArg___closed__14_value;
static lean_once_cell_t l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux___redArg___closed__15_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux___redArg___closed__15;
LEAN_EXPORT lean_object* l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux___redArg___lam__4(lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux___redArg___lam__4___boxed(lean_object**);
LEAN_EXPORT lean_object* l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux___redArg___lam__6(lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux___redArg___lam__6___boxed(lean_object**);
LEAN_EXPORT lean_object* l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux___redArg___lam__8(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux___redArg___lam__8___boxed(lean_object**);
LEAN_EXPORT lean_object* l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux___redArg___lam__14___boxed(lean_object**);
LEAN_EXPORT lean_object* l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux___redArg___lam__14(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_ZetaUnusedMode_ctorIdx___impl(uint8_t);
LEAN_EXPORT lean_object* l_Lean_Meta_ZetaUnusedMode_ctorIdx___impl___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_ZetaUnusedMode_ctorElim___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_ZetaUnusedMode_ctorElim___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_ZetaUnusedMode_ctorElim(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_ZetaUnusedMode_ctorElim___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_ZetaUnusedMode_no_elim___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_ZetaUnusedMode_no_elim___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_ZetaUnusedMode_no_elim(lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_ZetaUnusedMode_no_elim___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_ZetaUnusedMode_singlePass_elim___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_ZetaUnusedMode_singlePass_elim___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_ZetaUnusedMode_singlePass_elim(lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_ZetaUnusedMode_singlePass_elim___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_ZetaUnusedMode_twoPasses_elim___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_ZetaUnusedMode_twoPasses_elim___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_ZetaUnusedMode_twoPasses_elim(lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_ZetaUnusedMode_twoPasses_elim___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_letTelescope___at___00Lean_Meta_zetaUnused_spec__1___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_letTelescope___at___00Lean_Meta_zetaUnused_spec__1___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_letTelescope___at___00Lean_Meta_zetaUnused_spec__1___redArg(lean_object*, lean_object*, uint8_t, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_letTelescope___at___00Lean_Meta_zetaUnused_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_letTelescope___at___00Lean_Meta_zetaUnused_spec__1(lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_letTelescope___at___00Lean_Meta_zetaUnused_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_zetaUnused_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_zetaUnused_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_zetaUnused___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_zetaUnused___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_zetaUnused(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_zetaUnused___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_zetaUnused_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_zetaUnused_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_SimpHaveResult_toResult___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "trans"};
static const lean_object* l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_SimpHaveResult_toResult___closed__0 = (const lean_object*)&l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_SimpHaveResult_toResult___closed__0_value;
static const lean_ctor_object l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_SimpHaveResult_toResult___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux___redArg___lam__0___closed__0_value),LEAN_SCALAR_PTR_LITERAL(143, 37, 101, 248, 9, 246, 191, 223)}};
static const lean_ctor_object l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_SimpHaveResult_toResult___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_SimpHaveResult_toResult___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_SimpHaveResult_toResult___closed__0_value),LEAN_SCALAR_PTR_LITERAL(157, 40, 198, 234, 16, 168, 79, 243)}};
static const lean_object* l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_SimpHaveResult_toResult___closed__1 = (const lean_object*)&l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_SimpHaveResult_toResult___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_SimpHaveResult_toResult(lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_SimpHaveResult_toResult___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_simpHaveTelescope___redArg___lam__0(lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, uint8_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_simpHaveTelescope___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_simpHaveTelescope___redArg___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_simpHaveTelescope___redArg___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Meta_simpHaveTelescope___redArg___lam__2___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 28, .m_capacity = 28, .m_length = 27, .m_data = "Lean.Meta.simpHaveTelescope"};
static const lean_object* l_Lean_Meta_simpHaveTelescope___redArg___lam__2___closed__0 = (const lean_object*)&l_Lean_Meta_simpHaveTelescope___redArg___lam__2___closed__0_value;
static const lean_string_object l_Lean_Meta_simpHaveTelescope___redArg___lam__2___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 47, .m_capacity = 47, .m_length = 46, .m_data = "assertion violation: !info.haveInfo.isEmpty\n  "};
static const lean_object* l_Lean_Meta_simpHaveTelescope___redArg___lam__2___closed__1 = (const lean_object*)&l_Lean_Meta_simpHaveTelescope___redArg___lam__2___closed__1_value;
static lean_once_cell_t l_Lean_Meta_simpHaveTelescope___redArg___lam__2___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_simpHaveTelescope___redArg___lam__2___closed__2;
LEAN_EXPORT lean_object* l_Lean_Meta_simpHaveTelescope___redArg___lam__2(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_simpHaveTelescope___redArg___lam__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_simpHaveTelescope___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t);
LEAN_EXPORT lean_object* l_Lean_Meta_simpHaveTelescope___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_simpHaveTelescope(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t);
LEAN_EXPORT lean_object* l_Lean_Meta_simpHaveTelescope___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_object* _init_l_Lean_Meta_instInhabitedHaveInfo_default___closed__0(void){
_start:
{
lean_object* v___x_1_; lean_object* v___x_2_; lean_object* v___x_3_; 
v___x_1_ = lean_box(0);
v___x_2_ = lean_unsigned_to_nat(16u);
v___x_3_ = lean_mk_array(v___x_2_, v___x_1_);
return v___x_3_;
}
}
static lean_object* _init_l_Lean_Meta_instInhabitedHaveInfo_default___closed__1(void){
_start:
{
lean_object* v___x_4_; lean_object* v___x_5_; lean_object* v___x_6_; 
v___x_4_ = lean_obj_once(&l_Lean_Meta_instInhabitedHaveInfo_default___closed__0, &l_Lean_Meta_instInhabitedHaveInfo_default___closed__0_once, _init_l_Lean_Meta_instInhabitedHaveInfo_default___closed__0);
v___x_5_ = lean_unsigned_to_nat(0u);
v___x_6_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_6_, 0, v___x_5_);
lean_ctor_set(v___x_6_, 1, v___x_4_);
return v___x_6_;
}
}
static lean_object* _init_l_Lean_Meta_instInhabitedHaveInfo_default___closed__2(void){
_start:
{
lean_object* v___x_7_; lean_object* v___x_8_; lean_object* v___x_9_; lean_object* v___x_10_; 
v___x_7_ = lean_box(0);
v___x_8_ = l_Lean_instInhabitedLocalDecl_default;
v___x_9_ = lean_obj_once(&l_Lean_Meta_instInhabitedHaveInfo_default___closed__1, &l_Lean_Meta_instInhabitedHaveInfo_default___closed__1_once, _init_l_Lean_Meta_instInhabitedHaveInfo_default___closed__1);
v___x_10_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_10_, 0, v___x_9_);
lean_ctor_set(v___x_10_, 1, v___x_9_);
lean_ctor_set(v___x_10_, 2, v___x_8_);
lean_ctor_set(v___x_10_, 3, v___x_7_);
return v___x_10_;
}
}
static lean_object* _init_l_Lean_Meta_instInhabitedHaveInfo_default(void){
_start:
{
lean_object* v___x_11_; 
v___x_11_ = lean_obj_once(&l_Lean_Meta_instInhabitedHaveInfo_default___closed__2, &l_Lean_Meta_instInhabitedHaveInfo_default___closed__2_once, _init_l_Lean_Meta_instInhabitedHaveInfo_default___closed__2);
return v___x_11_;
}
}
static lean_object* _init_l_Lean_Meta_instInhabitedHaveInfo(void){
_start:
{
lean_object* v___x_12_; 
v___x_12_ = l_Lean_Meta_instInhabitedHaveInfo_default;
return v___x_12_;
}
}
static lean_object* _init_l_Lean_Meta_instInhabitedHaveTelescopeInfo_default___closed__3(void){
_start:
{
lean_object* v___x_18_; lean_object* v___x_19_; lean_object* v___x_20_; 
v___x_18_ = lean_box(0);
v___x_19_ = ((lean_object*)(l_Lean_Meta_instInhabitedHaveTelescopeInfo_default___closed__2));
v___x_20_ = l_Lean_Expr_const___override(v___x_19_, v___x_18_);
return v___x_20_;
}
}
static lean_object* _init_l_Lean_Meta_instInhabitedHaveTelescopeInfo_default___closed__4(void){
_start:
{
lean_object* v___x_21_; lean_object* v___x_22_; 
v___x_21_ = ((lean_object*)(l_Lean_Meta_instInhabitedHaveTelescopeInfo_default___closed__2));
v___x_22_ = l_Lean_Level_param___override(v___x_21_);
return v___x_22_;
}
}
static lean_object* _init_l_Lean_Meta_instInhabitedHaveTelescopeInfo_default___closed__5(void){
_start:
{
lean_object* v___x_23_; lean_object* v___x_24_; lean_object* v___x_25_; lean_object* v___x_26_; lean_object* v___x_27_; 
v___x_23_ = lean_obj_once(&l_Lean_Meta_instInhabitedHaveTelescopeInfo_default___closed__4, &l_Lean_Meta_instInhabitedHaveTelescopeInfo_default___closed__4_once, _init_l_Lean_Meta_instInhabitedHaveTelescopeInfo_default___closed__4);
v___x_24_ = lean_obj_once(&l_Lean_Meta_instInhabitedHaveTelescopeInfo_default___closed__3, &l_Lean_Meta_instInhabitedHaveTelescopeInfo_default___closed__3_once, _init_l_Lean_Meta_instInhabitedHaveTelescopeInfo_default___closed__3);
v___x_25_ = lean_obj_once(&l_Lean_Meta_instInhabitedHaveInfo_default___closed__1, &l_Lean_Meta_instInhabitedHaveInfo_default___closed__1_once, _init_l_Lean_Meta_instInhabitedHaveInfo_default___closed__1);
v___x_26_ = ((lean_object*)(l_Lean_Meta_instInhabitedHaveTelescopeInfo_default___closed__0));
v___x_27_ = lean_alloc_ctor(0, 6, 0);
lean_ctor_set(v___x_27_, 0, v___x_26_);
lean_ctor_set(v___x_27_, 1, v___x_25_);
lean_ctor_set(v___x_27_, 2, v___x_25_);
lean_ctor_set(v___x_27_, 3, v___x_24_);
lean_ctor_set(v___x_27_, 4, v___x_24_);
lean_ctor_set(v___x_27_, 5, v___x_23_);
return v___x_27_;
}
}
static lean_object* _init_l_Lean_Meta_instInhabitedHaveTelescopeInfo_default(void){
_start:
{
lean_object* v___x_28_; 
v___x_28_ = lean_obj_once(&l_Lean_Meta_instInhabitedHaveTelescopeInfo_default___closed__5, &l_Lean_Meta_instInhabitedHaveTelescopeInfo_default___closed__5_once, _init_l_Lean_Meta_instInhabitedHaveTelescopeInfo_default___closed__5);
return v___x_28_;
}
}
static lean_object* _init_l_Lean_Meta_instInhabitedHaveTelescopeInfo(void){
_start:
{
lean_object* v___x_29_; 
v___x_29_ = l_Lean_Meta_instInhabitedHaveTelescopeInfo_default;
return v___x_29_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLCtx_x27___at___00__private_Lean_Meta_HaveTelescope_0__Lean_Meta_getHaveTelescopeInfo_collect_spec__5___redArg(lean_object* v_lctx_30_, lean_object* v_x_31_, lean_object* v___y_32_, lean_object* v___y_33_, lean_object* v___y_34_, lean_object* v___y_35_){
_start:
{
lean_object* v_keyedConfig_37_; uint8_t v_trackZetaDelta_38_; lean_object* v_zetaDeltaSet_39_; lean_object* v_localInstances_40_; lean_object* v_defEqCtx_x3f_41_; lean_object* v_synthPendingDepth_42_; lean_object* v_customCanUnfoldPredicate_x3f_43_; uint8_t v_univApprox_44_; uint8_t v_inTypeClassResolution_45_; uint8_t v_cacheInferType_46_; lean_object* v___x_47_; lean_object* v___x_48_; 
v_keyedConfig_37_ = lean_ctor_get(v___y_32_, 0);
v_trackZetaDelta_38_ = lean_ctor_get_uint8(v___y_32_, sizeof(void*)*7);
v_zetaDeltaSet_39_ = lean_ctor_get(v___y_32_, 1);
v_localInstances_40_ = lean_ctor_get(v___y_32_, 3);
v_defEqCtx_x3f_41_ = lean_ctor_get(v___y_32_, 4);
v_synthPendingDepth_42_ = lean_ctor_get(v___y_32_, 5);
v_customCanUnfoldPredicate_x3f_43_ = lean_ctor_get(v___y_32_, 6);
v_univApprox_44_ = lean_ctor_get_uint8(v___y_32_, sizeof(void*)*7 + 1);
v_inTypeClassResolution_45_ = lean_ctor_get_uint8(v___y_32_, sizeof(void*)*7 + 2);
v_cacheInferType_46_ = lean_ctor_get_uint8(v___y_32_, sizeof(void*)*7 + 3);
lean_inc(v_customCanUnfoldPredicate_x3f_43_);
lean_inc(v_synthPendingDepth_42_);
lean_inc(v_defEqCtx_x3f_41_);
lean_inc_ref(v_localInstances_40_);
lean_inc(v_zetaDeltaSet_39_);
lean_inc_ref(v_keyedConfig_37_);
v___x_47_ = lean_alloc_ctor(0, 7, 4);
lean_ctor_set(v___x_47_, 0, v_keyedConfig_37_);
lean_ctor_set(v___x_47_, 1, v_zetaDeltaSet_39_);
lean_ctor_set(v___x_47_, 2, v_lctx_30_);
lean_ctor_set(v___x_47_, 3, v_localInstances_40_);
lean_ctor_set(v___x_47_, 4, v_defEqCtx_x3f_41_);
lean_ctor_set(v___x_47_, 5, v_synthPendingDepth_42_);
lean_ctor_set(v___x_47_, 6, v_customCanUnfoldPredicate_x3f_43_);
lean_ctor_set_uint8(v___x_47_, sizeof(void*)*7, v_trackZetaDelta_38_);
lean_ctor_set_uint8(v___x_47_, sizeof(void*)*7 + 1, v_univApprox_44_);
lean_ctor_set_uint8(v___x_47_, sizeof(void*)*7 + 2, v_inTypeClassResolution_45_);
lean_ctor_set_uint8(v___x_47_, sizeof(void*)*7 + 3, v_cacheInferType_46_);
lean_inc(v___y_35_);
lean_inc_ref(v___y_34_);
lean_inc(v___y_33_);
v___x_48_ = lean_apply_5(v_x_31_, v___x_47_, v___y_33_, v___y_34_, v___y_35_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_48_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_48_);
lean_dec_ref(v___x_48_);
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLCtx_x27___at___00__private_Lean_Meta_HaveTelescope_0__Lean_Meta_getHaveTelescopeInfo_collect_spec__5___redArg___boxed(lean_object* v_lctx_49_, lean_object* v_x_50_, lean_object* v___y_51_, lean_object* v___y_52_, lean_object* v___y_53_, lean_object* v___y_54_, lean_object* v___y_55_){
_start:
{
lean_object* v_res_56_; 
{
struct lean_results_1 _res = l_Lean_Meta_withLCtx_x27___at___00__private_Lean_Meta_HaveTelescope_0__Lean_Meta_getHaveTelescopeInfo_collect_spec__5___redArg(v_lctx_49_, v_x_50_, v___y_51_, v___y_52_, v___y_53_, v___y_54_);
v_res_56_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_56_, 0, _res.v0);
}
lean_dec(v___y_54_);
lean_dec_ref(v___y_53_);
lean_dec(v___y_52_);
lean_dec_ref(v___y_51_);
return v_res_56_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLCtx_x27___at___00__private_Lean_Meta_HaveTelescope_0__Lean_Meta_getHaveTelescopeInfo_collect_spec__5(lean_object* v_00_u03b1_57_, lean_object* v_lctx_58_, lean_object* v_x_59_, lean_object* v___y_60_, lean_object* v___y_61_, lean_object* v___y_62_, lean_object* v___y_63_){
_start:
{
return l_Lean_Meta_withLCtx_x27___at___00__private_Lean_Meta_HaveTelescope_0__Lean_Meta_getHaveTelescopeInfo_collect_spec__5___redArg(v_lctx_58_, v_x_59_, v___y_60_, v___y_61_, v___y_62_, v___y_63_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLCtx_x27___at___00__private_Lean_Meta_HaveTelescope_0__Lean_Meta_getHaveTelescopeInfo_collect_spec__5___boxed(lean_object* v_00_u03b1_67_, lean_object* v_lctx_68_, lean_object* v_x_69_, lean_object* v___y_70_, lean_object* v___y_71_, lean_object* v___y_72_, lean_object* v___y_73_, lean_object* v___y_74_){
_start:
{
lean_object* v_res_75_; 
{
struct lean_results_1 _res = l_Lean_Meta_withLCtx_x27___at___00__private_Lean_Meta_HaveTelescope_0__Lean_Meta_getHaveTelescopeInfo_collect_spec__5(v_00_u03b1_67_, v_lctx_68_, v_x_69_, v___y_70_, v___y_71_, v___y_72_, v___y_73_);
v_res_75_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_75_, 0, _res.v0);
}
lean_dec(v___y_73_);
lean_dec_ref(v___y_72_);
lean_dec(v___y_71_);
lean_dec_ref(v___y_70_);
return v_res_75_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Meta_HaveTelescope_0__Lean_Meta_getHaveTelescopeInfo_collect_spec__0_spec__1_spec__3_spec__10___redArg(lean_object* v_x_76_, lean_object* v_x_77_){
_start:
{
if (!lean_is_scalar(v_x_77_))
{
lean_object* v_key_78_; lean_object* v_value_79_; lean_object* v_tail_80_; lean_object* v___x_82_; uint8_t v_isShared_83_; uint8_t v_isSharedCheck_103_; 
v_key_78_ = lean_ctor_get(v_x_77_, 0);
v_value_79_ = lean_ctor_get(v_x_77_, 1);
v_tail_80_ = lean_ctor_get(v_x_77_, 2);
v_isSharedCheck_103_ = !lean_is_exclusive(v_x_77_);
if (v_isSharedCheck_103_ == 0)
{
v___x_82_ = v_x_77_;
v_isShared_83_ = v_isSharedCheck_103_;
goto v_resetjp_81_;
}
else
{
lean_inc(v_tail_80_);
lean_inc(v_value_79_);
lean_inc(v_key_78_);
lean_dec(v_x_77_);
v___x_82_ = lean_box(0);
v_isShared_83_ = v_isSharedCheck_103_;
goto v_resetjp_81_;
}
v_resetjp_81_:
{
lean_object* v___x_84_; uint64_t v___x_85_; uint64_t v___x_86_; uint64_t v___x_87_; uint64_t v_fold_88_; uint64_t v___x_89_; uint64_t v___x_90_; uint64_t v___x_91_; size_t v___x_92_; size_t v___x_93_; size_t v___x_94_; size_t v___x_95_; size_t v___x_96_; lean_object* v___x_97_; lean_object* v___x_99_; 
v___x_84_ = lean_array_get_size(v_x_76_);
v___x_85_ = lean_uint64_of_nat(v_key_78_);
v___x_86_ = 32ULL;
v___x_87_ = lean_uint64_shift_right(v___x_85_, v___x_86_);
v_fold_88_ = lean_uint64_xor(v___x_85_, v___x_87_);
v___x_89_ = 16ULL;
v___x_90_ = lean_uint64_shift_right(v_fold_88_, v___x_89_);
v___x_91_ = lean_uint64_xor(v_fold_88_, v___x_90_);
v___x_92_ = lean_uint64_to_usize(v___x_91_);
v___x_93_ = lean_usize_of_nat(v___x_84_);
v___x_94_ = ((size_t)1ULL);
v___x_95_ = lean_usize_sub(v___x_93_, v___x_94_);
v___x_96_ = lean_usize_land(v___x_92_, v___x_95_);
v___x_97_ = lean_array_uget_borrowed(v_x_76_, v___x_96_);
lean_inc(v___x_97_);
if (v_isShared_83_ == 0)
{
lean_ctor_set(v___x_82_, 2, v___x_97_);
v___x_99_ = v___x_82_;
goto v_reusejp_98_;
}
else
{
lean_object* v_reuseFailAlloc_102_; 
v_reuseFailAlloc_102_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_102_, 0, v_key_78_);
lean_ctor_set(v_reuseFailAlloc_102_, 1, v_value_79_);
lean_ctor_set(v_reuseFailAlloc_102_, 2, v___x_97_);
v___x_99_ = v_reuseFailAlloc_102_;
goto v_reusejp_98_;
}
v_reusejp_98_:
{
lean_object* v___x_100_; 
v___x_100_ = lean_array_uset(v_x_76_, v___x_96_, v___x_99_);
v_x_76_ = v___x_100_;
v_x_77_ = v_tail_80_;
goto _start;
}
}
}
else
{
return v_x_76_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Meta_HaveTelescope_0__Lean_Meta_getHaveTelescopeInfo_collect_spec__0_spec__1_spec__3___redArg(lean_object* v_i_104_, lean_object* v_source_105_, lean_object* v_target_106_){
_start:
{
lean_object* v___x_107_; uint8_t v___x_108_; 
v___x_107_ = lean_array_get_size(v_source_105_);
v___x_108_ = lean_nat_dec_lt(v_i_104_, v___x_107_);
if (v___x_108_ == 0)
{
lean_dec_ref(v_source_105_);
lean_dec(v_i_104_);
return v_target_106_;
}
else
{
lean_object* v_xs_109_; lean_object* v_es_110_; lean_object* v___x_111_; lean_object* v_source_112_; lean_object* v_target_113_; lean_object* v___x_114_; lean_object* v___x_115_; 
v_xs_109_ = lean_ensure_exclusive_array(v_source_105_);
v_es_110_ = lean_array_fget_borrowed(v_xs_109_, v_i_104_);
v___x_111_ = lean_box(0);
v_source_112_ = lean_array_fset_exclusive_no_dec(v_xs_109_, v_i_104_, v___x_111_);
v_target_113_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Meta_HaveTelescope_0__Lean_Meta_getHaveTelescopeInfo_collect_spec__0_spec__1_spec__3_spec__10___redArg(v_target_106_, v_es_110_);
v___x_114_ = lean_unsigned_to_nat(1u);
v___x_115_ = lean_nat_add(v_i_104_, v___x_114_);
lean_dec(v_i_104_);
v_i_104_ = v___x_115_;
v_source_105_ = v_source_112_;
v_target_106_ = v_target_113_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Meta_HaveTelescope_0__Lean_Meta_getHaveTelescopeInfo_collect_spec__0_spec__1___redArg(lean_object* v_data_117_){
_start:
{
lean_object* v___x_118_; lean_object* v___x_119_; lean_object* v_nbuckets_120_; lean_object* v___x_121_; lean_object* v___x_122_; lean_object* v___x_123_; lean_object* v___x_124_; lean_object* v___x_125_; 
v___x_118_ = lean_array_get_size(v_data_117_);
v___x_119_ = lean_unsigned_to_nat(2u);
v_nbuckets_120_ = lean_nat_mul(v___x_118_, v___x_119_);
v___x_121_ = lean_unsigned_to_nat(0u);
v___x_122_ = lean_box(0);
v___x_123_ = lean_mk_array(v_nbuckets_120_, v___x_122_);
v___x_124_ = lean_array_propagate_mark(v_data_117_, v___x_123_);
v___x_125_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Meta_HaveTelescope_0__Lean_Meta_getHaveTelescopeInfo_collect_spec__0_spec__1_spec__3___redArg(v___x_121_, v_data_117_, v___x_124_);
return v___x_125_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Meta_HaveTelescope_0__Lean_Meta_getHaveTelescopeInfo_collect_spec__0_spec__0___redArg(lean_object* v_a_126_, lean_object* v_x_127_){
_start:
{
if (!lean_is_scalar(v_x_127_))
{
lean_object* v_key_129_; lean_object* v_tail_130_; uint8_t v___x_131_; 
v_key_129_ = lean_ctor_get(v_x_127_, 0);
v_tail_130_ = lean_ctor_get(v_x_127_, 2);
v___x_131_ = lean_nat_dec_eq(v_key_129_, v_a_126_);
if (v___x_131_ == 0)
{
v_x_127_ = v_tail_130_;
goto _start;
}
else
{
return v___x_131_;
}
}
else
{
uint8_t v___x_128_; 
v___x_128_ = 0;
return v___x_128_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Meta_HaveTelescope_0__Lean_Meta_getHaveTelescopeInfo_collect_spec__0_spec__0___redArg___boxed(lean_object* v_a_133_, lean_object* v_x_134_){
_start:
{
uint8_t v_res_135_; lean_object* v_r_136_; 
v_res_135_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Meta_HaveTelescope_0__Lean_Meta_getHaveTelescopeInfo_collect_spec__0_spec__0___redArg(v_a_133_, v_x_134_);
lean_dec(v_x_134_);
lean_dec(v_a_133_);
v_r_136_ = lean_box(v_res_135_);
return v_r_136_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Meta_HaveTelescope_0__Lean_Meta_getHaveTelescopeInfo_collect_spec__0___redArg(lean_object* v_m_137_, lean_object* v_a_138_, lean_object* v_b_139_){
_start:
{
lean_object* v_size_140_; lean_object* v_buckets_141_; lean_object* v___x_142_; uint64_t v___x_143_; uint64_t v___x_144_; uint64_t v___x_145_; uint64_t v_fold_146_; uint64_t v___x_147_; uint64_t v___x_148_; uint64_t v___x_149_; size_t v___x_150_; size_t v___x_151_; size_t v___x_152_; size_t v___x_153_; size_t v___x_154_; lean_object* v_bkt_155_; uint8_t v___x_156_; 
v_size_140_ = lean_ctor_get(v_m_137_, 0);
v_buckets_141_ = lean_ctor_get(v_m_137_, 1);
v___x_142_ = lean_array_get_size(v_buckets_141_);
v___x_143_ = lean_uint64_of_nat(v_a_138_);
v___x_144_ = 32ULL;
v___x_145_ = lean_uint64_shift_right(v___x_143_, v___x_144_);
v_fold_146_ = lean_uint64_xor(v___x_143_, v___x_145_);
v___x_147_ = 16ULL;
v___x_148_ = lean_uint64_shift_right(v_fold_146_, v___x_147_);
v___x_149_ = lean_uint64_xor(v_fold_146_, v___x_148_);
v___x_150_ = lean_uint64_to_usize(v___x_149_);
v___x_151_ = lean_usize_of_nat(v___x_142_);
v___x_152_ = ((size_t)1ULL);
v___x_153_ = lean_usize_sub(v___x_151_, v___x_152_);
v___x_154_ = lean_usize_land(v___x_150_, v___x_153_);
v_bkt_155_ = lean_array_uget_borrowed(v_buckets_141_, v___x_154_);
v___x_156_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Meta_HaveTelescope_0__Lean_Meta_getHaveTelescopeInfo_collect_spec__0_spec__0___redArg(v_a_138_, v_bkt_155_);
if (v___x_156_ == 0)
{
lean_object* v___x_158_; uint8_t v_isShared_159_; uint8_t v_isSharedCheck_177_; 
lean_inc_ref(v_buckets_141_);
lean_inc(v_size_140_);
v_isSharedCheck_177_ = !lean_is_exclusive(v_m_137_);
if (v_isSharedCheck_177_ == 0)
{
lean_object* v_unused_178_; lean_object* v_unused_179_; 
v_unused_178_ = lean_ctor_get(v_m_137_, 1);
lean_dec(v_unused_178_);
v_unused_179_ = lean_ctor_get(v_m_137_, 0);
lean_dec(v_unused_179_);
v___x_158_ = v_m_137_;
v_isShared_159_ = v_isSharedCheck_177_;
goto v_resetjp_157_;
}
else
{
lean_dec(v_m_137_);
v___x_158_ = lean_box(0);
v_isShared_159_ = v_isSharedCheck_177_;
goto v_resetjp_157_;
}
v_resetjp_157_:
{
lean_object* v___x_160_; lean_object* v_size_x27_161_; lean_object* v___x_162_; lean_object* v_buckets_x27_163_; lean_object* v___x_164_; lean_object* v___x_165_; lean_object* v___x_166_; lean_object* v___x_167_; lean_object* v___x_168_; uint8_t v___x_169_; 
v___x_160_ = lean_unsigned_to_nat(1u);
v_size_x27_161_ = lean_nat_add(v_size_140_, v___x_160_);
lean_dec(v_size_140_);
lean_inc(v_bkt_155_);
v___x_162_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_162_, 0, v_a_138_);
lean_ctor_set(v___x_162_, 1, v_b_139_);
lean_ctor_set(v___x_162_, 2, v_bkt_155_);
v_buckets_x27_163_ = lean_array_uset(v_buckets_141_, v___x_154_, v___x_162_);
v___x_164_ = lean_unsigned_to_nat(4u);
v___x_165_ = lean_nat_mul(v_size_x27_161_, v___x_164_);
v___x_166_ = lean_unsigned_to_nat(3u);
v___x_167_ = lean_nat_div(v___x_165_, v___x_166_);
lean_dec(v___x_165_);
v___x_168_ = lean_array_get_size(v_buckets_x27_163_);
v___x_169_ = lean_nat_dec_le(v___x_167_, v___x_168_);
lean_dec(v___x_167_);
if (v___x_169_ == 0)
{
lean_object* v_val_170_; lean_object* v___x_172_; 
v_val_170_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Meta_HaveTelescope_0__Lean_Meta_getHaveTelescopeInfo_collect_spec__0_spec__1___redArg(v_buckets_x27_163_);
if (v_isShared_159_ == 0)
{
lean_ctor_set(v___x_158_, 1, v_val_170_);
lean_ctor_set(v___x_158_, 0, v_size_x27_161_);
v___x_172_ = v___x_158_;
goto v_reusejp_171_;
}
else
{
lean_object* v_reuseFailAlloc_173_; 
v_reuseFailAlloc_173_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_173_, 0, v_size_x27_161_);
lean_ctor_set(v_reuseFailAlloc_173_, 1, v_val_170_);
v___x_172_ = v_reuseFailAlloc_173_;
goto v_reusejp_171_;
}
v_reusejp_171_:
{
return v___x_172_;
}
}
else
{
lean_object* v___x_175_; 
if (v_isShared_159_ == 0)
{
lean_ctor_set(v___x_158_, 1, v_buckets_x27_163_);
lean_ctor_set(v___x_158_, 0, v_size_x27_161_);
v___x_175_ = v___x_158_;
goto v_reusejp_174_;
}
else
{
lean_object* v_reuseFailAlloc_176_; 
v_reuseFailAlloc_176_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_176_, 0, v_size_x27_161_);
lean_ctor_set(v_reuseFailAlloc_176_, 1, v_buckets_x27_163_);
v___x_175_ = v_reuseFailAlloc_176_;
goto v_reusejp_174_;
}
v_reusejp_174_:
{
return v___x_175_;
}
}
}
}
else
{
lean_dec(v_b_139_);
lean_dec(v_a_138_);
return v_m_137_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Lean_Meta_HaveTelescope_0__Lean_Meta_getHaveTelescopeInfo_collect_spec__1(lean_object* v_numHaves_180_, lean_object* v_x_181_, lean_object* v_x_182_){
_start:
{
if (!lean_is_scalar(v_x_182_))
{
lean_object* v_key_183_; lean_object* v_tail_184_; lean_object* v___x_185_; lean_object* v___x_186_; lean_object* v___x_187_; lean_object* v___x_188_; lean_object* v___x_189_; 
v_key_183_ = lean_ctor_get(v_x_182_, 0);
v_tail_184_ = lean_ctor_get(v_x_182_, 2);
v___x_185_ = lean_nat_sub(v_numHaves_180_, v_key_183_);
v___x_186_ = lean_unsigned_to_nat(1u);
v___x_187_ = lean_nat_sub(v___x_185_, v___x_186_);
lean_dec(v___x_185_);
v___x_188_ = lean_box(0);
v___x_189_ = l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Meta_HaveTelescope_0__Lean_Meta_getHaveTelescopeInfo_collect_spec__0___redArg(v_x_181_, v___x_187_, v___x_188_);
v_x_181_ = v___x_189_;
v_x_182_ = v_tail_184_;
goto _start;
}
else
{
return v_x_181_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Lean_Meta_HaveTelescope_0__Lean_Meta_getHaveTelescopeInfo_collect_spec__1___boxed(lean_object* v_numHaves_191_, lean_object* v_x_192_, lean_object* v_x_193_){
_start:
{
lean_object* v_res_194_; 
v_res_194_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Lean_Meta_HaveTelescope_0__Lean_Meta_getHaveTelescopeInfo_collect_spec__1(v_numHaves_191_, v_x_192_, v_x_193_);
lean_dec(v_x_193_);
lean_dec(v_numHaves_191_);
return v_res_194_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Meta_HaveTelescope_0__Lean_Meta_getHaveTelescopeInfo_collect_spec__2(lean_object* v_numHaves_195_, lean_object* v_as_196_, size_t v_i_197_, size_t v_stop_198_, lean_object* v_b_199_){
_start:
{
uint8_t v___x_200_; 
v___x_200_ = lean_usize_dec_eq(v_i_197_, v_stop_198_);
if (v___x_200_ == 0)
{
lean_object* v___x_201_; lean_object* v___x_202_; size_t v___x_203_; size_t v___x_204_; 
v___x_201_ = lean_array_uget_borrowed(v_as_196_, v_i_197_);
v___x_202_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Lean_Meta_HaveTelescope_0__Lean_Meta_getHaveTelescopeInfo_collect_spec__1(v_numHaves_195_, v_b_199_, v___x_201_);
v___x_203_ = ((size_t)1ULL);
v___x_204_ = lean_usize_add(v_i_197_, v___x_203_);
v_i_197_ = v___x_204_;
v_b_199_ = v___x_202_;
goto _start;
}
else
{
return v_b_199_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Meta_HaveTelescope_0__Lean_Meta_getHaveTelescopeInfo_collect_spec__2___boxed(lean_object* v_numHaves_206_, lean_object* v_as_207_, lean_object* v_i_208_, lean_object* v_stop_209_, lean_object* v_b_210_){
_start:
{
size_t v_i_boxed_211_; size_t v_stop_boxed_212_; lean_object* v_res_213_; 
v_i_boxed_211_ = lean_unbox_usize(v_i_208_);
lean_dec(v_i_208_);
v_stop_boxed_212_ = lean_unbox_usize(v_stop_209_);
lean_dec(v_stop_209_);
v_res_213_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Meta_HaveTelescope_0__Lean_Meta_getHaveTelescopeInfo_collect_spec__2(v_numHaves_206_, v_as_207_, v_i_boxed_211_, v_stop_boxed_212_, v_b_210_);
lean_dec_ref(v_as_207_);
lean_dec(v_numHaves_206_);
return v_res_213_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_getHaveTelescopeInfo_collect___lam__0(lean_object* v_numHaves_214_, lean_object* v_a_215_){
_start:
{
lean_object* v___x_216_; lean_object* v___x_217_; lean_object* v___x_218_; lean_object* v_buckets_219_; lean_object* v___x_220_; uint8_t v___x_221_; 
v___x_216_ = lean_unsigned_to_nat(0u);
v___x_217_ = lean_obj_once(&l_Lean_Meta_instInhabitedHaveInfo_default___closed__1, &l_Lean_Meta_instInhabitedHaveInfo_default___closed__1_once, _init_l_Lean_Meta_instInhabitedHaveInfo_default___closed__1);
v___x_218_ = l_Lean_Expr_collectLooseBVars(v_a_215_, v___x_216_);
v_buckets_219_ = lean_ctor_get(v___x_218_, 1);
lean_inc_ref(v_buckets_219_);
lean_dec_ref(v___x_218_);
v___x_220_ = lean_array_get_size(v_buckets_219_);
v___x_221_ = lean_nat_dec_lt(v___x_216_, v___x_220_);
if (v___x_221_ == 0)
{
lean_dec_ref(v_buckets_219_);
return v___x_217_;
}
else
{
size_t v___x_222_; size_t v___x_223_; lean_object* v___x_224_; 
v___x_222_ = ((size_t)0ULL);
v___x_223_ = lean_usize_of_nat(v___x_220_);
v___x_224_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Meta_HaveTelescope_0__Lean_Meta_getHaveTelescopeInfo_collect_spec__2(v_numHaves_214_, v_buckets_219_, v___x_222_, v___x_223_, v___x_217_);
lean_dec_ref(v_buckets_219_);
return v___x_224_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_getHaveTelescopeInfo_collect___lam__0___boxed(lean_object* v_numHaves_225_, lean_object* v_a_226_){
_start:
{
lean_object* v_res_227_; 
v_res_227_ = l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_getHaveTelescopeInfo_collect___lam__0(v_numHaves_225_, v_a_226_);
lean_dec(v_numHaves_225_);
return v_res_227_;
}
}
LEAN_EXPORT uint8_t l_Std_DTreeMap_Internal_Impl_contains___at___00__private_Lean_Meta_HaveTelescope_0__Lean_Meta_getHaveTelescopeInfo_collect_spec__3___redArg(lean_object* v_k_228_, lean_object* v_t_229_){
_start:
{
if (!lean_is_scalar(v_t_229_))
{
lean_object* v_k_230_; lean_object* v_l_231_; lean_object* v_r_232_; uint8_t v___x_233_; 
v_k_230_ = lean_ctor_get(v_t_229_, 1);
v_l_231_ = lean_ctor_get(v_t_229_, 3);
v_r_232_ = lean_ctor_get(v_t_229_, 4);
v___x_233_ = l___private_Lean_Data_Name_0__Lean_Name_quickCmpImpl(v_k_228_, v_k_230_);
switch(v___x_233_)
{
case 0:
{
v_t_229_ = v_l_231_;
goto _start;
}
case 1:
{
uint8_t v___x_235_; 
v___x_235_ = 1;
return v___x_235_;
}
case 2:
{
v_t_229_ = v_r_232_;
goto _start;
}
default: LEAN_UNREACHABLE();
}
}
else
{
uint8_t v___x_237_; 
v___x_237_ = 0;
return v___x_237_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_contains___at___00__private_Lean_Meta_HaveTelescope_0__Lean_Meta_getHaveTelescopeInfo_collect_spec__3___redArg___boxed(lean_object* v_k_238_, lean_object* v_t_239_){
_start:
{
uint8_t v_res_240_; lean_object* v_r_241_; 
v_res_240_ = l_Std_DTreeMap_Internal_Impl_contains___at___00__private_Lean_Meta_HaveTelescope_0__Lean_Meta_getHaveTelescopeInfo_collect_spec__3___redArg(v_k_238_, v_t_239_);
lean_dec(v_t_239_);
lean_dec(v_k_238_);
v_r_241_ = lean_box(v_res_240_);
return v_r_241_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Nat_Fold_0__Nat_foldTR_loop___at___00__private_Lean_Meta_HaveTelescope_0__Lean_Meta_getHaveTelescopeInfo_collect_spec__4___redArg(lean_object* v_fvars_242_, lean_object* v___x_243_, lean_object* v_n_244_, lean_object* v_j_245_, lean_object* v_a_246_){
_start:
{
lean_object* v_zero_247_; uint8_t v_isZero_248_; 
v_zero_247_ = lean_unsigned_to_nat(0u);
v_isZero_248_ = lean_nat_dec_eq(v_j_245_, v_zero_247_);
if (v_isZero_248_ == 1)
{
lean_dec(v_j_245_);
return v_a_246_;
}
else
{
lean_object* v_one_249_; lean_object* v_n_250_; lean_object* v___x_251_; lean_object* v___x_252_; lean_object* v___x_253_; uint8_t v___x_254_; 
v_one_249_ = lean_unsigned_to_nat(1u);
v_n_250_ = lean_nat_sub(v_j_245_, v_one_249_);
v___x_251_ = lean_nat_sub(v_n_244_, v_j_245_);
lean_dec(v_j_245_);
v___x_252_ = lean_array_fget_borrowed(v_fvars_242_, v___x_251_);
v___x_253_ = l_Lean_Expr_fvarId_x21(v___x_252_);
v___x_254_ = l_Std_DTreeMap_Internal_Impl_contains___at___00__private_Lean_Meta_HaveTelescope_0__Lean_Meta_getHaveTelescopeInfo_collect_spec__3___redArg(v___x_253_, v___x_243_);
lean_dec(v___x_253_);
if (v___x_254_ == 0)
{
lean_dec(v___x_251_);
v_j_245_ = v_n_250_;
goto _start;
}
else
{
lean_object* v___x_256_; lean_object* v___x_257_; 
v___x_256_ = lean_box(0);
v___x_257_ = l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Meta_HaveTelescope_0__Lean_Meta_getHaveTelescopeInfo_collect_spec__0___redArg(v_a_246_, v___x_251_, v___x_256_);
v_j_245_ = v_n_250_;
v_a_246_ = v___x_257_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Nat_Fold_0__Nat_foldTR_loop___at___00__private_Lean_Meta_HaveTelescope_0__Lean_Meta_getHaveTelescopeInfo_collect_spec__4___redArg___boxed(lean_object* v_fvars_259_, lean_object* v___x_260_, lean_object* v_n_261_, lean_object* v_j_262_, lean_object* v_a_263_){
_start:
{
lean_object* v_res_264_; 
v_res_264_ = l___private_Init_Data_Nat_Fold_0__Nat_foldTR_loop___at___00__private_Lean_Meta_HaveTelescope_0__Lean_Meta_getHaveTelescopeInfo_collect_spec__4___redArg(v_fvars_259_, v___x_260_, v_n_261_, v_j_262_, v_a_263_);
lean_dec(v_n_261_);
lean_dec(v___x_260_);
lean_dec_ref(v_fvars_259_);
return v_res_264_;
}
}
static lean_object* _init_l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_getHaveTelescopeInfo_collect___lam__1___closed__1(void){
_start:
{
lean_object* v___x_267_; lean_object* v___x_268_; lean_object* v___x_269_; 
v___x_267_ = ((lean_object*)(l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_getHaveTelescopeInfo_collect___lam__1___closed__0));
v___x_268_ = lean_box(1);
v___x_269_ = l_Lean_CollectFVars_State_ofFVarSet(v___x_268_, v___x_267_);
return v___x_269_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_getHaveTelescopeInfo_collect___lam__1(lean_object* v_body_270_, lean_object* v_fvars_271_, lean_object* v_info_272_, lean_object* v_bodyDeps_273_, lean_object* v___y_274_, lean_object* v___y_275_, lean_object* v___y_276_, lean_object* v___y_277_){
_start:
{
lean_object* v___x_279_; 
lean_inc_ref(v_body_270_);
v___x_279_ = lean_infer_type(v_body_270_, v___y_274_, v___y_275_, v___y_276_, v___y_277_);
if (lean_ptr_tag(v___x_279_) == 0)
{
lean_object* v_a_280_; lean_object* v___y_281_; uint8_t v___y_282_; 
v_a_280_ = lean_ctor_get(v___x_279_, 0);
lean_inc_n(v_a_280_, 2);
lean_dec_ref_known(v___x_279_, 1);
{
struct lean_results_1 _res = l_Lean_Meta_getLevel(v_a_280_, v___y_274_, v___y_275_, v___y_276_, v___y_277_);
v___y_281_ = _res.v0;
v___y_282_ = _res.v1;
}
if (v___y_282_ == 0)
{
lean_object* v___x_283_; lean_object* v___x_284_; lean_object* v_fvarSet_285_; lean_object* v___x_286_; lean_object* v___x_287_; lean_object* v___x_288_; lean_object* v_haveInfo_289_; lean_object* v___x_291_; uint8_t v_isShared_292_; uint8_t v_isSharedCheck_297_; 
v___x_283_ = lean_obj_once(&l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_getHaveTelescopeInfo_collect___lam__1___closed__1, &l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_getHaveTelescopeInfo_collect___lam__1___closed__1_once, _init_l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_getHaveTelescopeInfo_collect___lam__1___closed__1);
lean_inc(v_a_280_);
v___x_284_ = l_Lean_collectFVars(v___x_283_, v_a_280_);
v_fvarSet_285_ = lean_ctor_get(v___x_284_, 1);
lean_inc(v_fvarSet_285_);
lean_dec_ref(v___x_284_);
v___x_286_ = lean_array_get_size(v_fvars_271_);
v___x_287_ = lean_obj_once(&l_Lean_Meta_instInhabitedHaveInfo_default___closed__1, &l_Lean_Meta_instInhabitedHaveInfo_default___closed__1_once, _init_l_Lean_Meta_instInhabitedHaveInfo_default___closed__1);
v___x_288_ = l___private_Init_Data_Nat_Fold_0__Nat_foldTR_loop___at___00__private_Lean_Meta_HaveTelescope_0__Lean_Meta_getHaveTelescopeInfo_collect_spec__4___redArg(v_fvars_271_, v_fvarSet_285_, v___x_286_, v___x_286_, v___x_287_);
lean_dec(v_fvarSet_285_);
v_haveInfo_289_ = lean_ctor_get(v_info_272_, 0);
v_isSharedCheck_297_ = !lean_is_exclusive(v_info_272_);
if (v_isSharedCheck_297_ == 0)
{
lean_object* v_unused_298_; lean_object* v_unused_299_; lean_object* v_unused_300_; lean_object* v_unused_301_; lean_object* v_unused_302_; 
v_unused_298_ = lean_ctor_get(v_info_272_, 5);
lean_dec(v_unused_298_);
v_unused_299_ = lean_ctor_get(v_info_272_, 4);
lean_dec(v_unused_299_);
v_unused_300_ = lean_ctor_get(v_info_272_, 3);
lean_dec(v_unused_300_);
v_unused_301_ = lean_ctor_get(v_info_272_, 2);
lean_dec(v_unused_301_);
v_unused_302_ = lean_ctor_get(v_info_272_, 1);
lean_dec(v_unused_302_);
v___x_291_ = v_info_272_;
v_isShared_292_ = v_isSharedCheck_297_;
goto v_resetjp_290_;
}
else
{
lean_inc(v_haveInfo_289_);
lean_dec(v_info_272_);
v___x_291_ = lean_box(0);
v_isShared_292_ = v_isSharedCheck_297_;
goto v_resetjp_290_;
}
v_resetjp_290_:
{
lean_object* v___x_294_; 
if (v_isShared_292_ == 0)
{
lean_ctor_set(v___x_291_, 5, v___y_281_);
lean_ctor_set(v___x_291_, 4, v_a_280_);
lean_ctor_set(v___x_291_, 3, v_body_270_);
lean_ctor_set(v___x_291_, 2, v___x_288_);
lean_ctor_set(v___x_291_, 1, v_bodyDeps_273_);
v___x_294_ = v___x_291_;
goto v_reusejp_293_;
}
else
{
lean_object* v_reuseFailAlloc_296_; 
v_reuseFailAlloc_296_ = lean_alloc_ctor(0, 6, 0);
lean_ctor_set(v_reuseFailAlloc_296_, 0, v_haveInfo_289_);
lean_ctor_set(v_reuseFailAlloc_296_, 1, v_bodyDeps_273_);
lean_ctor_set(v_reuseFailAlloc_296_, 2, v___x_288_);
lean_ctor_set(v_reuseFailAlloc_296_, 3, v_body_270_);
lean_ctor_set(v_reuseFailAlloc_296_, 4, v_a_280_);
lean_ctor_set(v_reuseFailAlloc_296_, 5, v___y_281_);
v___x_294_ = v_reuseFailAlloc_296_;
goto v_reusejp_293_;
}
v_reusejp_293_:
{
uint8_t v_tag_295_; 
v_tag_295_ = 0;
struct lean_results_1 _res = {v___x_294_, v_tag_295_};
return _res;
}
}
}
else
{
uint8_t v_tag_303_; 
lean_dec(v_a_280_);
lean_dec_ref(v_bodyDeps_273_);
lean_dec_ref(v_info_272_);
lean_dec_ref(v_body_270_);
v_tag_303_ = 1;
struct lean_results_1 _res = {v___y_281_, v_tag_303_};
return _res;
}
}
else
{
lean_object* v_a_304_; uint8_t v_tag_305_; 
lean_dec_ref(v_bodyDeps_273_);
lean_dec_ref(v_info_272_);
lean_dec_ref(v_body_270_);
v_a_304_ = lean_ctor_get(v___x_279_, 0);
lean_inc(v_a_304_);
lean_dec_ref_known(v___x_279_, 1);
v_tag_305_ = 1;
struct lean_results_1 _res = {v_a_304_, v_tag_305_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_getHaveTelescopeInfo_collect___lam__1___boxed(lean_object* v_body_306_, lean_object* v_fvars_307_, lean_object* v_info_308_, lean_object* v_bodyDeps_309_, lean_object* v___y_310_, lean_object* v___y_311_, lean_object* v___y_312_, lean_object* v___y_313_, lean_object* v___y_314_){
_start:
{
lean_object* v_res_315_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_getHaveTelescopeInfo_collect___lam__1(v_body_306_, v_fvars_307_, v_info_308_, v_bodyDeps_309_, v___y_310_, v___y_311_, v___y_312_, v___y_313_);
v_res_315_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_315_, 0, _res.v0);
}
lean_dec(v___y_313_);
lean_dec_ref(v___y_312_);
lean_dec(v___y_311_);
lean_dec_ref(v___y_310_);
lean_dec_ref(v_fvars_307_);
return v_res_315_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_mkFreshId___at___00Lean_mkFreshFVarId___at___00__private_Lean_Meta_HaveTelescope_0__Lean_Meta_getHaveTelescopeInfo_collect_spec__6_spec__8___redArg(lean_object* v___y_316_){
_start:
{
lean_object* v___x_318_; lean_object* v_ngen_319_; lean_object* v_namePrefix_320_; lean_object* v_idx_321_; lean_object* v___x_323_; uint8_t v_isShared_324_; uint8_t v_isSharedCheck_351_; 
v___x_318_ = lean_st_ref_get(v___y_316_);
v_ngen_319_ = lean_ctor_get(v___x_318_, 2);
lean_inc_ref(v_ngen_319_);
lean_dec(v___x_318_);
v_namePrefix_320_ = lean_ctor_get(v_ngen_319_, 0);
v_idx_321_ = lean_ctor_get(v_ngen_319_, 1);
v_isSharedCheck_351_ = !lean_is_exclusive(v_ngen_319_);
if (v_isSharedCheck_351_ == 0)
{
v___x_323_ = v_ngen_319_;
v_isShared_324_ = v_isSharedCheck_351_;
goto v_resetjp_322_;
}
else
{
lean_inc(v_idx_321_);
lean_inc(v_namePrefix_320_);
lean_dec(v_ngen_319_);
v___x_323_ = lean_box(0);
v_isShared_324_ = v_isSharedCheck_351_;
goto v_resetjp_322_;
}
v_resetjp_322_:
{
lean_object* v_r_325_; lean_object* v___x_326_; lean_object* v___x_327_; lean_object* v___x_329_; 
lean_inc(v_idx_321_);
lean_inc(v_namePrefix_320_);
v_r_325_ = l_Lean_Name_num___override(v_namePrefix_320_, v_idx_321_);
v___x_326_ = lean_unsigned_to_nat(1u);
v___x_327_ = lean_nat_add(v_idx_321_, v___x_326_);
lean_dec(v_idx_321_);
if (v_isShared_324_ == 0)
{
lean_ctor_set(v___x_323_, 1, v___x_327_);
v___x_329_ = v___x_323_;
goto v_reusejp_328_;
}
else
{
lean_object* v_reuseFailAlloc_350_; 
v_reuseFailAlloc_350_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_350_, 0, v_namePrefix_320_);
lean_ctor_set(v_reuseFailAlloc_350_, 1, v___x_327_);
v___x_329_ = v_reuseFailAlloc_350_;
goto v_reusejp_328_;
}
v_reusejp_328_:
{
lean_object* v___x_330_; lean_object* v_env_331_; lean_object* v_nextMacroScope_332_; lean_object* v_auxDeclNGen_333_; lean_object* v_traceState_334_; lean_object* v_cache_335_; lean_object* v_recordedDeps_336_; lean_object* v_messages_337_; lean_object* v_infoState_338_; lean_object* v_snapshotTasks_339_; lean_object* v___x_341_; uint8_t v_isShared_342_; uint8_t v_isSharedCheck_348_; 
v___x_330_ = lean_st_ref_take(v___y_316_);
v_env_331_ = lean_ctor_get(v___x_330_, 0);
v_nextMacroScope_332_ = lean_ctor_get(v___x_330_, 1);
v_auxDeclNGen_333_ = lean_ctor_get(v___x_330_, 3);
v_traceState_334_ = lean_ctor_get(v___x_330_, 4);
v_cache_335_ = lean_ctor_get(v___x_330_, 5);
v_recordedDeps_336_ = lean_ctor_get(v___x_330_, 6);
v_messages_337_ = lean_ctor_get(v___x_330_, 7);
v_infoState_338_ = lean_ctor_get(v___x_330_, 8);
v_snapshotTasks_339_ = lean_ctor_get(v___x_330_, 9);
v_isSharedCheck_348_ = !lean_is_exclusive(v___x_330_);
if (v_isSharedCheck_348_ == 0)
{
lean_object* v_unused_349_; 
v_unused_349_ = lean_ctor_get(v___x_330_, 2);
lean_dec(v_unused_349_);
v___x_341_ = v___x_330_;
v_isShared_342_ = v_isSharedCheck_348_;
goto v_resetjp_340_;
}
else
{
lean_inc(v_snapshotTasks_339_);
lean_inc(v_infoState_338_);
lean_inc(v_messages_337_);
lean_inc(v_recordedDeps_336_);
lean_inc(v_cache_335_);
lean_inc(v_traceState_334_);
lean_inc(v_auxDeclNGen_333_);
lean_inc(v_nextMacroScope_332_);
lean_inc(v_env_331_);
lean_dec(v___x_330_);
v___x_341_ = lean_box(0);
v_isShared_342_ = v_isSharedCheck_348_;
goto v_resetjp_340_;
}
v_resetjp_340_:
{
lean_object* v___x_344_; 
if (v_isShared_342_ == 0)
{
lean_ctor_set(v___x_341_, 2, v___x_329_);
v___x_344_ = v___x_341_;
goto v_reusejp_343_;
}
else
{
lean_object* v_reuseFailAlloc_347_; 
v_reuseFailAlloc_347_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_347_, 0, v_env_331_);
lean_ctor_set(v_reuseFailAlloc_347_, 1, v_nextMacroScope_332_);
lean_ctor_set(v_reuseFailAlloc_347_, 2, v___x_329_);
lean_ctor_set(v_reuseFailAlloc_347_, 3, v_auxDeclNGen_333_);
lean_ctor_set(v_reuseFailAlloc_347_, 4, v_traceState_334_);
lean_ctor_set(v_reuseFailAlloc_347_, 5, v_cache_335_);
lean_ctor_set(v_reuseFailAlloc_347_, 6, v_recordedDeps_336_);
lean_ctor_set(v_reuseFailAlloc_347_, 7, v_messages_337_);
lean_ctor_set(v_reuseFailAlloc_347_, 8, v_infoState_338_);
lean_ctor_set(v_reuseFailAlloc_347_, 9, v_snapshotTasks_339_);
v___x_344_ = v_reuseFailAlloc_347_;
goto v_reusejp_343_;
}
v_reusejp_343_:
{
lean_object* v___x_345_; uint8_t v_tag_346_; 
v___x_345_ = lean_st_ref_put(v___y_316_, v___x_344_);
v_tag_346_ = 0;
struct lean_results_1 _res = {v_r_325_, v_tag_346_};
return _res;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_mkFreshId___at___00Lean_mkFreshFVarId___at___00__private_Lean_Meta_HaveTelescope_0__Lean_Meta_getHaveTelescopeInfo_collect_spec__6_spec__8___redArg___boxed(lean_object* v___y_352_, lean_object* v___y_353_){
_start:
{
lean_object* v_res_354_; 
{
struct lean_results_1 _res = l_Lean_mkFreshId___at___00Lean_mkFreshFVarId___at___00__private_Lean_Meta_HaveTelescope_0__Lean_Meta_getHaveTelescopeInfo_collect_spec__6_spec__8___redArg(v___y_352_);
v_res_354_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_354_, 0, _res.v0);
}
lean_dec(v___y_352_);
return v_res_354_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_mkFreshFVarId___at___00__private_Lean_Meta_HaveTelescope_0__Lean_Meta_getHaveTelescopeInfo_collect_spec__6(lean_object* v___y_355_, lean_object* v___y_356_, lean_object* v___y_357_, lean_object* v___y_358_){
_start:
{
lean_object* v___y_360_; uint8_t v___y_361_; uint8_t v_tag_362_; 
{
struct lean_results_1 _res = l_Lean_mkFreshId___at___00Lean_mkFreshFVarId___at___00__private_Lean_Meta_HaveTelescope_0__Lean_Meta_getHaveTelescopeInfo_collect_spec__6_spec__8___redArg(v___y_358_);
v___y_360_ = _res.v0;
v___y_361_ = _res.v1;
}
v_tag_362_ = 0;
struct lean_results_1 _res = {v___y_360_, v_tag_362_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_mkFreshFVarId___at___00__private_Lean_Meta_HaveTelescope_0__Lean_Meta_getHaveTelescopeInfo_collect_spec__6___boxed(lean_object* v___y_363_, lean_object* v___y_364_, lean_object* v___y_365_, lean_object* v___y_366_, lean_object* v___y_367_){
_start:
{
lean_object* v_res_368_; 
{
struct lean_results_1 _res = l_Lean_mkFreshFVarId___at___00__private_Lean_Meta_HaveTelescope_0__Lean_Meta_getHaveTelescopeInfo_collect_spec__6(v___y_363_, v___y_364_, v___y_365_, v___y_366_);
v_res_368_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_368_, 0, _res.v0);
}
lean_dec(v___y_366_);
lean_dec_ref(v___y_365_);
lean_dec(v___y_364_);
lean_dec_ref(v___y_363_);
return v_res_368_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_getHaveTelescopeInfo_collect(lean_object* v_e_369_, lean_object* v_numHaves_370_, lean_object* v_info_371_, lean_object* v_lctx_372_, lean_object* v_fvars_373_, lean_object* v_a_374_, lean_object* v_a_375_, lean_object* v_a_376_, lean_object* v_a_377_){
_start:
{
lean_object* v___y_380_; lean_object* v___y_381_; lean_object* v___y_382_; lean_object* v___y_383_; 
if (lean_ptr_tag(v_e_369_) == 8)
{
uint8_t v_nondep_389_; 
v_nondep_389_ = lean_ctor_get_uint8(v_e_369_, sizeof(void*)*4 + 8);
if (v_nondep_389_ == 1)
{
lean_object* v_declName_390_; lean_object* v_type_391_; lean_object* v_value_392_; lean_object* v_body_393_; lean_object* v_typeBackDeps_394_; lean_object* v_valueBackDeps_395_; lean_object* v_t_396_; lean_object* v_v_397_; lean_object* v___x_398_; lean_object* v___y_399_; uint8_t v___y_400_; 
v_declName_390_ = lean_ctor_get(v_e_369_, 0);
lean_inc(v_declName_390_);
v_type_391_ = lean_ctor_get(v_e_369_, 1);
lean_inc_ref_n(v_type_391_, 2);
v_value_392_ = lean_ctor_get(v_e_369_, 2);
lean_inc_ref_n(v_value_392_, 2);
v_body_393_ = lean_ctor_get(v_e_369_, 3);
lean_inc_ref(v_body_393_);
lean_dec_ref_known(v_e_369_, 4);
v_typeBackDeps_394_ = l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_getHaveTelescopeInfo_collect___lam__0(v_numHaves_370_, v_type_391_);
v_valueBackDeps_395_ = l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_getHaveTelescopeInfo_collect___lam__0(v_numHaves_370_, v_value_392_);
v_t_396_ = lean_expr_instantiate_rev(v_type_391_, v_fvars_373_);
lean_dec_ref(v_type_391_);
v_v_397_ = lean_expr_instantiate_rev(v_value_392_, v_fvars_373_);
lean_dec_ref(v_value_392_);
lean_inc_ref(v_t_396_);
v___x_398_ = lean_alloc_closure((void*)(l_Lean_Meta_getLevel___boxed), 6, 1);
lean_closure_set(v___x_398_, 0, v_t_396_);
lean_inc_ref(v_lctx_372_);
{
struct lean_results_1 _res = l_Lean_Meta_withLCtx_x27___at___00__private_Lean_Meta_HaveTelescope_0__Lean_Meta_getHaveTelescopeInfo_collect_spec__5___redArg(v_lctx_372_, v___x_398_, v_a_374_, v_a_375_, v_a_376_, v_a_377_);
v___y_399_ = _res.v0;
v___y_400_ = _res.v1;
}
if (v___y_400_ == 0)
{
lean_object* v___y_401_; uint8_t v___y_402_; 
{
struct lean_results_1 _res = l_Lean_mkFreshFVarId___at___00__private_Lean_Meta_HaveTelescope_0__Lean_Meta_getHaveTelescopeInfo_collect_spec__6(v_a_374_, v_a_375_, v_a_376_, v_a_377_);
v___y_401_ = _res.v0;
v___y_402_ = _res.v1;
}
if (v___y_402_ == 0)
{
lean_object* v_haveInfo_403_; lean_object* v_bodyDeps_404_; lean_object* v_bodyTypeDeps_405_; lean_object* v_body_406_; lean_object* v_bodyType_407_; lean_object* v_level_408_; lean_object* v___x_410_; uint8_t v_isShared_411_; uint8_t v_isSharedCheck_427_; 
v_haveInfo_403_ = lean_ctor_get(v_info_371_, 0);
v_bodyDeps_404_ = lean_ctor_get(v_info_371_, 1);
v_bodyTypeDeps_405_ = lean_ctor_get(v_info_371_, 2);
v_body_406_ = lean_ctor_get(v_info_371_, 3);
v_bodyType_407_ = lean_ctor_get(v_info_371_, 4);
v_level_408_ = lean_ctor_get(v_info_371_, 5);
v_isSharedCheck_427_ = !lean_is_exclusive(v_info_371_);
if (v_isSharedCheck_427_ == 0)
{
v___x_410_ = v_info_371_;
v_isShared_411_ = v_isSharedCheck_427_;
goto v_resetjp_409_;
}
else
{
lean_inc(v_level_408_);
lean_inc(v_bodyType_407_);
lean_inc(v_body_406_);
lean_inc(v_bodyTypeDeps_405_);
lean_inc(v_bodyDeps_404_);
lean_inc(v_haveInfo_403_);
lean_dec(v_info_371_);
v___x_410_ = lean_box(0);
v_isShared_411_ = v_isSharedCheck_427_;
goto v_resetjp_409_;
}
v_resetjp_409_:
{
lean_object* v___x_412_; uint8_t v___x_413_; lean_object* v___x_414_; lean_object* v___x_415_; lean_object* v___x_416_; lean_object* v___x_418_; 
v___x_412_ = lean_unsigned_to_nat(0u);
v___x_413_ = 0;
lean_inc(v___y_401_);
v___x_414_ = lean_alloc_ctor(1, 5, 2);
lean_ctor_set(v___x_414_, 0, v___x_412_);
lean_ctor_set(v___x_414_, 1, v___y_401_);
lean_ctor_set(v___x_414_, 2, v_declName_390_);
lean_ctor_set(v___x_414_, 3, v_t_396_);
lean_ctor_set(v___x_414_, 4, v_v_397_);
lean_ctor_set_uint8(v___x_414_, sizeof(void*)*5, v_nondep_389_);
lean_ctor_set_uint8(v___x_414_, sizeof(void*)*5 + 1, v___x_413_);
lean_inc_ref(v___x_414_);
v___x_415_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_415_, 0, v_typeBackDeps_394_);
lean_ctor_set(v___x_415_, 1, v_valueBackDeps_395_);
lean_ctor_set(v___x_415_, 2, v___x_414_);
lean_ctor_set(v___x_415_, 3, v___y_399_);
v___x_416_ = lean_array_push(v_haveInfo_403_, v___x_415_);
if (v_isShared_411_ == 0)
{
lean_ctor_set(v___x_410_, 0, v___x_416_);
v___x_418_ = v___x_410_;
goto v_reusejp_417_;
}
else
{
lean_object* v_reuseFailAlloc_426_; 
v_reuseFailAlloc_426_ = lean_alloc_ctor(0, 6, 0);
lean_ctor_set(v_reuseFailAlloc_426_, 0, v___x_416_);
lean_ctor_set(v_reuseFailAlloc_426_, 1, v_bodyDeps_404_);
lean_ctor_set(v_reuseFailAlloc_426_, 2, v_bodyTypeDeps_405_);
lean_ctor_set(v_reuseFailAlloc_426_, 3, v_body_406_);
lean_ctor_set(v_reuseFailAlloc_426_, 4, v_bodyType_407_);
lean_ctor_set(v_reuseFailAlloc_426_, 5, v_level_408_);
v___x_418_ = v_reuseFailAlloc_426_;
goto v_reusejp_417_;
}
v_reusejp_417_:
{
lean_object* v___x_419_; lean_object* v___x_420_; lean_object* v___x_421_; lean_object* v___x_422_; lean_object* v___x_423_; 
v___x_419_ = l_Lean_LocalContext_addDecl(v_lctx_372_, v___x_414_);
v___x_420_ = l_Lean_mkFVar(v___y_401_);
v___x_421_ = lean_array_push(v_fvars_373_, v___x_420_);
v___x_422_ = lean_unsigned_to_nat(1u);
v___x_423_ = lean_nat_add(v_numHaves_370_, v___x_422_);
lean_dec(v_numHaves_370_);
v_e_369_ = v_body_393_;
v_numHaves_370_ = v___x_423_;
v_info_371_ = v___x_418_;
v_lctx_372_ = v___x_419_;
v_fvars_373_ = v___x_421_;
goto _start;
}
}
}
else
{
uint8_t v_tag_428_; 
lean_dec(v___y_399_);
lean_dec_ref(v_v_397_);
lean_dec_ref(v_t_396_);
lean_dec_ref(v_valueBackDeps_395_);
lean_dec_ref(v_typeBackDeps_394_);
lean_dec_ref(v_body_393_);
lean_dec(v_declName_390_);
lean_dec_ref(v_fvars_373_);
lean_dec_ref(v_lctx_372_);
lean_dec_ref(v_info_371_);
lean_dec(v_numHaves_370_);
v_tag_428_ = 1;
struct lean_results_1 _res = {v___y_401_, v_tag_428_};
return _res;
}
}
else
{
uint8_t v_tag_429_; 
lean_dec_ref(v_v_397_);
lean_dec_ref(v_t_396_);
lean_dec_ref(v_valueBackDeps_395_);
lean_dec_ref(v_typeBackDeps_394_);
lean_dec_ref(v_body_393_);
lean_dec(v_declName_390_);
lean_dec_ref(v_fvars_373_);
lean_dec_ref(v_lctx_372_);
lean_dec_ref(v_info_371_);
lean_dec(v_numHaves_370_);
v_tag_429_ = 1;
struct lean_results_1 _res = {v___y_399_, v_tag_429_};
return _res;
}
}
else
{
v___y_380_ = v_a_374_;
v___y_381_ = v_a_375_;
v___y_382_ = v_a_376_;
v___y_383_ = v_a_377_;
goto v___jp_379_;
}
}
else
{
v___y_380_ = v_a_374_;
v___y_381_ = v_a_375_;
v___y_382_ = v_a_376_;
v___y_383_ = v_a_377_;
goto v___jp_379_;
}
v___jp_379_:
{
lean_object* v_bodyDeps_384_; lean_object* v_body_385_; lean_object* v___f_386_; 
lean_inc_ref(v_e_369_);
v_bodyDeps_384_ = l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_getHaveTelescopeInfo_collect___lam__0(v_numHaves_370_, v_e_369_);
lean_dec(v_numHaves_370_);
v_body_385_ = lean_expr_instantiate_rev(v_e_369_, v_fvars_373_);
lean_dec_ref(v_e_369_);
v___f_386_ = lean_alloc_closure((void*)(l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_getHaveTelescopeInfo_collect___lam__1___boxed), 9, 4);
lean_closure_set(v___f_386_, 0, v_body_385_);
lean_closure_set(v___f_386_, 1, v_fvars_373_);
lean_closure_set(v___f_386_, 2, v_info_371_);
lean_closure_set(v___f_386_, 3, v_bodyDeps_384_);
return l_Lean_Meta_withLCtx_x27___at___00__private_Lean_Meta_HaveTelescope_0__Lean_Meta_getHaveTelescopeInfo_collect_spec__5___redArg(v_lctx_372_, v___f_386_, v___y_380_, v___y_381_, v___y_382_, v___y_383_);
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_getHaveTelescopeInfo_collect___boxed(lean_object* v_e_430_, lean_object* v_numHaves_431_, lean_object* v_info_432_, lean_object* v_lctx_433_, lean_object* v_fvars_434_, lean_object* v_a_435_, lean_object* v_a_436_, lean_object* v_a_437_, lean_object* v_a_438_, lean_object* v_a_439_){
_start:
{
lean_object* v_res_440_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_getHaveTelescopeInfo_collect(v_e_430_, v_numHaves_431_, v_info_432_, v_lctx_433_, v_fvars_434_, v_a_435_, v_a_436_, v_a_437_, v_a_438_);
v_res_440_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_440_, 0, _res.v0);
}
lean_dec(v_a_438_);
lean_dec_ref(v_a_437_);
lean_dec(v_a_436_);
lean_dec_ref(v_a_435_);
return v_res_440_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Meta_HaveTelescope_0__Lean_Meta_getHaveTelescopeInfo_collect_spec__0(lean_object* v_00_u03b2_441_, lean_object* v_m_442_, lean_object* v_a_443_, lean_object* v_b_444_){
_start:
{
lean_object* v___x_445_; 
v___x_445_ = l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Meta_HaveTelescope_0__Lean_Meta_getHaveTelescopeInfo_collect_spec__0___redArg(v_m_442_, v_a_443_, v_b_444_);
return v___x_445_;
}
}
LEAN_EXPORT uint8_t l_Std_DTreeMap_Internal_Impl_contains___at___00__private_Lean_Meta_HaveTelescope_0__Lean_Meta_getHaveTelescopeInfo_collect_spec__3(lean_object* v_00_u03b2_446_, lean_object* v_k_447_, lean_object* v_t_448_){
_start:
{
uint8_t v___x_449_; 
v___x_449_ = l_Std_DTreeMap_Internal_Impl_contains___at___00__private_Lean_Meta_HaveTelescope_0__Lean_Meta_getHaveTelescopeInfo_collect_spec__3___redArg(v_k_447_, v_t_448_);
return v___x_449_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_contains___at___00__private_Lean_Meta_HaveTelescope_0__Lean_Meta_getHaveTelescopeInfo_collect_spec__3___boxed(lean_object* v_00_u03b2_450_, lean_object* v_k_451_, lean_object* v_t_452_){
_start:
{
uint8_t v_res_453_; lean_object* v_r_454_; 
v_res_453_ = l_Std_DTreeMap_Internal_Impl_contains___at___00__private_Lean_Meta_HaveTelescope_0__Lean_Meta_getHaveTelescopeInfo_collect_spec__3(v_00_u03b2_450_, v_k_451_, v_t_452_);
lean_dec(v_t_452_);
lean_dec(v_k_451_);
v_r_454_ = lean_box(v_res_453_);
return v_r_454_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Nat_Fold_0__Nat_foldTR_loop___at___00__private_Lean_Meta_HaveTelescope_0__Lean_Meta_getHaveTelescopeInfo_collect_spec__4(lean_object* v_fvars_455_, lean_object* v___x_456_, lean_object* v_n_457_, lean_object* v_j_458_, lean_object* v_a_459_, lean_object* v_a_460_){
_start:
{
lean_object* v___x_461_; 
v___x_461_ = l___private_Init_Data_Nat_Fold_0__Nat_foldTR_loop___at___00__private_Lean_Meta_HaveTelescope_0__Lean_Meta_getHaveTelescopeInfo_collect_spec__4___redArg(v_fvars_455_, v___x_456_, v_n_457_, v_j_458_, v_a_460_);
return v___x_461_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Nat_Fold_0__Nat_foldTR_loop___at___00__private_Lean_Meta_HaveTelescope_0__Lean_Meta_getHaveTelescopeInfo_collect_spec__4___boxed(lean_object* v_fvars_462_, lean_object* v___x_463_, lean_object* v_n_464_, lean_object* v_j_465_, lean_object* v_a_466_, lean_object* v_a_467_){
_start:
{
lean_object* v_res_468_; 
v_res_468_ = l___private_Init_Data_Nat_Fold_0__Nat_foldTR_loop___at___00__private_Lean_Meta_HaveTelescope_0__Lean_Meta_getHaveTelescopeInfo_collect_spec__4(v_fvars_462_, v___x_463_, v_n_464_, v_j_465_, v_a_466_, v_a_467_);
lean_dec(v_n_464_);
lean_dec(v___x_463_);
lean_dec_ref(v_fvars_462_);
return v_res_468_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_mkFreshId___at___00Lean_mkFreshFVarId___at___00__private_Lean_Meta_HaveTelescope_0__Lean_Meta_getHaveTelescopeInfo_collect_spec__6_spec__8(lean_object* v___y_469_, lean_object* v___y_470_, lean_object* v___y_471_, lean_object* v___y_472_){
_start:
{
return l_Lean_mkFreshId___at___00Lean_mkFreshFVarId___at___00__private_Lean_Meta_HaveTelescope_0__Lean_Meta_getHaveTelescopeInfo_collect_spec__6_spec__8___redArg(v___y_472_);
}
}
LEAN_EXPORT lean_object* l_Lean_mkFreshId___at___00Lean_mkFreshFVarId___at___00__private_Lean_Meta_HaveTelescope_0__Lean_Meta_getHaveTelescopeInfo_collect_spec__6_spec__8___boxed(lean_object* v___y_476_, lean_object* v___y_477_, lean_object* v___y_478_, lean_object* v___y_479_, lean_object* v___y_480_){
_start:
{
lean_object* v_res_481_; 
{
struct lean_results_1 _res = l_Lean_mkFreshId___at___00Lean_mkFreshFVarId___at___00__private_Lean_Meta_HaveTelescope_0__Lean_Meta_getHaveTelescopeInfo_collect_spec__6_spec__8(v___y_476_, v___y_477_, v___y_478_, v___y_479_);
v_res_481_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_481_, 0, _res.v0);
}
lean_dec(v___y_479_);
lean_dec_ref(v___y_478_);
lean_dec(v___y_477_);
lean_dec_ref(v___y_476_);
return v_res_481_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Meta_HaveTelescope_0__Lean_Meta_getHaveTelescopeInfo_collect_spec__0_spec__0(lean_object* v_00_u03b2_482_, lean_object* v_a_483_, lean_object* v_x_484_){
_start:
{
uint8_t v___x_485_; 
v___x_485_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Meta_HaveTelescope_0__Lean_Meta_getHaveTelescopeInfo_collect_spec__0_spec__0___redArg(v_a_483_, v_x_484_);
return v___x_485_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Meta_HaveTelescope_0__Lean_Meta_getHaveTelescopeInfo_collect_spec__0_spec__0___boxed(lean_object* v_00_u03b2_486_, lean_object* v_a_487_, lean_object* v_x_488_){
_start:
{
uint8_t v_res_489_; lean_object* v_r_490_; 
v_res_489_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Meta_HaveTelescope_0__Lean_Meta_getHaveTelescopeInfo_collect_spec__0_spec__0(v_00_u03b2_486_, v_a_487_, v_x_488_);
lean_dec(v_x_488_);
lean_dec(v_a_487_);
v_r_490_ = lean_box(v_res_489_);
return v_r_490_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Meta_HaveTelescope_0__Lean_Meta_getHaveTelescopeInfo_collect_spec__0_spec__1(lean_object* v_00_u03b2_491_, lean_object* v_data_492_){
_start:
{
lean_object* v___x_493_; 
v___x_493_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Meta_HaveTelescope_0__Lean_Meta_getHaveTelescopeInfo_collect_spec__0_spec__1___redArg(v_data_492_);
return v___x_493_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Meta_HaveTelescope_0__Lean_Meta_getHaveTelescopeInfo_collect_spec__0_spec__1_spec__3(lean_object* v_00_u03b2_494_, lean_object* v_i_495_, lean_object* v_source_496_, lean_object* v_target_497_){
_start:
{
lean_object* v___x_498_; 
v___x_498_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Meta_HaveTelescope_0__Lean_Meta_getHaveTelescopeInfo_collect_spec__0_spec__1_spec__3___redArg(v_i_495_, v_source_496_, v_target_497_);
return v___x_498_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Meta_HaveTelescope_0__Lean_Meta_getHaveTelescopeInfo_collect_spec__0_spec__1_spec__3_spec__10(lean_object* v_00_u03b2_499_, lean_object* v_x_500_, lean_object* v_x_501_){
_start:
{
lean_object* v___x_502_; 
v___x_502_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Meta_HaveTelescope_0__Lean_Meta_getHaveTelescopeInfo_collect_spec__0_spec__1_spec__3_spec__10___redArg(v_x_500_, v_x_501_);
return v___x_502_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_getHaveTelescopeInfo(lean_object* v_e_503_, lean_object* v_a_504_, lean_object* v_a_505_, lean_object* v_a_506_, lean_object* v_a_507_){
_start:
{
lean_object* v_lctx_509_; lean_object* v___x_510_; lean_object* v___x_511_; lean_object* v___x_512_; 
v_lctx_509_ = lean_ctor_get(v_a_504_, 2);
v___x_510_ = lean_unsigned_to_nat(0u);
v___x_511_ = ((lean_object*)(l_Lean_Meta_instInhabitedHaveTelescopeInfo_default___closed__0));
v___x_512_ = lean_obj_once(&l_Lean_Meta_instInhabitedHaveTelescopeInfo_default___closed__5, &l_Lean_Meta_instInhabitedHaveTelescopeInfo_default___closed__5_once, _init_l_Lean_Meta_instInhabitedHaveTelescopeInfo_default___closed__5);
lean_inc_ref(v_lctx_509_);
return l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_getHaveTelescopeInfo_collect(v_e_503_, v___x_510_, v___x_512_, v_lctx_509_, v___x_511_, v_a_504_, v_a_505_, v_a_506_, v_a_507_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_getHaveTelescopeInfo___boxed(lean_object* v_e_515_, lean_object* v_a_516_, lean_object* v_a_517_, lean_object* v_a_518_, lean_object* v_a_519_, lean_object* v_a_520_){
_start:
{
lean_object* v_res_521_; 
{
struct lean_results_1 _res = l_Lean_Meta_getHaveTelescopeInfo(v_e_515_, v_a_516_, v_a_517_, v_a_518_, v_a_519_);
v_res_521_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_521_, 0, _res.v0);
}
lean_dec(v_a_519_);
lean_dec_ref(v_a_518_);
lean_dec(v_a_517_);
lean_dec_ref(v_a_516_);
return v_res_521_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Lean_Meta_HaveTelescope_0__Lean_Meta_HaveTelescopeInfo_computeFixedUsed_updateArrayFromBackDeps_spec__0(lean_object* v_x_522_, lean_object* v_x_523_){
_start:
{
if (!lean_is_scalar(v_x_523_))
{
lean_object* v_key_524_; lean_object* v_tail_525_; uint8_t v___x_526_; lean_object* v___x_527_; lean_object* v___x_528_; 
v_key_524_ = lean_ctor_get(v_x_523_, 0);
v_tail_525_ = lean_ctor_get(v_x_523_, 2);
v___x_526_ = 1;
v___x_527_ = lean_box(v___x_526_);
v___x_528_ = lean_array_set(v_x_522_, v_key_524_, v___x_527_);
v_x_522_ = v___x_528_;
v_x_523_ = v_tail_525_;
goto _start;
}
else
{
return v_x_522_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Lean_Meta_HaveTelescope_0__Lean_Meta_HaveTelescopeInfo_computeFixedUsed_updateArrayFromBackDeps_spec__0___boxed(lean_object* v_x_530_, lean_object* v_x_531_){
_start:
{
lean_object* v_res_532_; 
v_res_532_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Lean_Meta_HaveTelescope_0__Lean_Meta_HaveTelescopeInfo_computeFixedUsed_updateArrayFromBackDeps_spec__0(v_x_530_, v_x_531_);
lean_dec(v_x_531_);
return v_res_532_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Meta_HaveTelescope_0__Lean_Meta_HaveTelescopeInfo_computeFixedUsed_updateArrayFromBackDeps_spec__1(lean_object* v_as_533_, size_t v_i_534_, size_t v_stop_535_, lean_object* v_b_536_){
_start:
{
uint8_t v___x_537_; 
v___x_537_ = lean_usize_dec_eq(v_i_534_, v_stop_535_);
if (v___x_537_ == 0)
{
lean_object* v___x_538_; lean_object* v___x_539_; size_t v___x_540_; size_t v___x_541_; 
v___x_538_ = lean_array_uget_borrowed(v_as_533_, v_i_534_);
v___x_539_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Lean_Meta_HaveTelescope_0__Lean_Meta_HaveTelescopeInfo_computeFixedUsed_updateArrayFromBackDeps_spec__0(v_b_536_, v___x_538_);
v___x_540_ = ((size_t)1ULL);
v___x_541_ = lean_usize_add(v_i_534_, v___x_540_);
v_i_534_ = v___x_541_;
v_b_536_ = v___x_539_;
goto _start;
}
else
{
return v_b_536_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Meta_HaveTelescope_0__Lean_Meta_HaveTelescopeInfo_computeFixedUsed_updateArrayFromBackDeps_spec__1___boxed(lean_object* v_as_543_, lean_object* v_i_544_, lean_object* v_stop_545_, lean_object* v_b_546_){
_start:
{
size_t v_i_boxed_547_; size_t v_stop_boxed_548_; lean_object* v_res_549_; 
v_i_boxed_547_ = lean_unbox_usize(v_i_544_);
lean_dec(v_i_544_);
v_stop_boxed_548_ = lean_unbox_usize(v_stop_545_);
lean_dec(v_stop_545_);
v_res_549_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Meta_HaveTelescope_0__Lean_Meta_HaveTelescopeInfo_computeFixedUsed_updateArrayFromBackDeps_spec__1(v_as_543_, v_i_boxed_547_, v_stop_boxed_548_, v_b_546_);
lean_dec_ref(v_as_543_);
return v_res_549_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_HaveTelescopeInfo_computeFixedUsed_updateArrayFromBackDeps(lean_object* v_arr_550_, lean_object* v_s_551_){
_start:
{
lean_object* v_buckets_552_; lean_object* v___x_553_; lean_object* v___x_554_; uint8_t v___x_555_; 
v_buckets_552_ = lean_ctor_get(v_s_551_, 1);
v___x_553_ = lean_unsigned_to_nat(0u);
v___x_554_ = lean_array_get_size(v_buckets_552_);
v___x_555_ = lean_nat_dec_lt(v___x_553_, v___x_554_);
if (v___x_555_ == 0)
{
return v_arr_550_;
}
else
{
size_t v___x_556_; size_t v___x_557_; lean_object* v___x_558_; 
v___x_556_ = ((size_t)0ULL);
v___x_557_ = lean_usize_of_nat(v___x_554_);
v___x_558_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Meta_HaveTelescope_0__Lean_Meta_HaveTelescopeInfo_computeFixedUsed_updateArrayFromBackDeps_spec__1(v_buckets_552_, v___x_556_, v___x_557_, v_arr_550_);
return v___x_558_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_HaveTelescopeInfo_computeFixedUsed_updateArrayFromBackDeps___boxed(lean_object* v_arr_559_, lean_object* v_s_560_){
_start:
{
lean_object* v_res_561_; 
v_res_561_ = l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_HaveTelescopeInfo_computeFixedUsed_updateArrayFromBackDeps(v_arr_559_, v_s_560_);
lean_dec_ref(v_s_560_);
return v_res_561_;
}
}
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_HaveTelescope_0__Lean_Meta_HaveTelescopeInfo_computeFixedUsed_go_spec__0___redArg(lean_object* v_upperBound_562_, lean_object* v_numHaves_563_, lean_object* v___x_564_, lean_object* v_a_565_, lean_object* v_b_566_){
_start:
{
lean_object* v_a_569_; uint8_t v___x_574_; 
v___x_574_ = lean_nat_dec_lt(v_a_565_, v_upperBound_562_);
if (v___x_574_ == 0)
{
uint8_t v_tag_575_; 
lean_dec(v_a_565_);
v_tag_575_ = 0;
struct lean_results_1 _res = {v_b_566_, v_tag_575_};
return _res;
}
else
{
uint8_t v___x_576_; lean_object* v___x_577_; lean_object* v___x_578_; lean_object* v___x_579_; lean_object* v___x_580_; lean_object* v___x_581_; uint8_t v___x_582_; 
v___x_576_ = 0;
v___x_577_ = lean_nat_sub(v_numHaves_563_, v_a_565_);
v___x_578_ = lean_unsigned_to_nat(1u);
v___x_579_ = lean_nat_sub(v___x_577_, v___x_578_);
lean_dec(v___x_577_);
v___x_580_ = lean_box(v___x_576_);
v___x_581_ = lean_array_get(v___x_580_, v_b_566_, v___x_579_);
lean_dec(v___x_580_);
v___x_582_ = lean_unbox(v___x_581_);
lean_dec(v___x_581_);
if (v___x_582_ == 0)
{
lean_dec(v___x_579_);
v_a_569_ = v_b_566_;
goto v___jp_568_;
}
else
{
lean_object* v___x_583_; lean_object* v___x_584_; lean_object* v_typeBackDeps_585_; lean_object* v_valueBackDeps_586_; lean_object* v___x_587_; lean_object* v___x_588_; 
v___x_583_ = l_Lean_Meta_instInhabitedHaveInfo_default;
v___x_584_ = lean_array_get_borrowed(v___x_583_, v___x_564_, v___x_579_);
lean_dec(v___x_579_);
v_typeBackDeps_585_ = lean_ctor_get(v___x_584_, 0);
v_valueBackDeps_586_ = lean_ctor_get(v___x_584_, 1);
v___x_587_ = l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_HaveTelescopeInfo_computeFixedUsed_updateArrayFromBackDeps(v_b_566_, v_typeBackDeps_585_);
v___x_588_ = l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_HaveTelescopeInfo_computeFixedUsed_updateArrayFromBackDeps(v___x_587_, v_valueBackDeps_586_);
v_a_569_ = v___x_588_;
goto v___jp_568_;
}
}
v___jp_568_:
{
lean_object* v___x_570_; lean_object* v___x_571_; 
v___x_570_ = lean_unsigned_to_nat(1u);
v___x_571_ = lean_nat_add(v_a_565_, v___x_570_);
lean_dec(v_a_565_);
v_a_565_ = v___x_571_;
v_b_566_ = v_a_569_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_HaveTelescope_0__Lean_Meta_HaveTelescopeInfo_computeFixedUsed_go_spec__0___redArg___boxed(lean_object* v_upperBound_589_, lean_object* v_numHaves_590_, lean_object* v___x_591_, lean_object* v_a_592_, lean_object* v_b_593_, lean_object* v___y_594_){
_start:
{
lean_object* v_res_595_; 
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_HaveTelescope_0__Lean_Meta_HaveTelescopeInfo_computeFixedUsed_go_spec__0___redArg(v_upperBound_589_, v_numHaves_590_, v___x_591_, v_a_592_, v_b_593_);
v_res_595_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_595_, 0, _res.v0);
}
lean_dec_ref(v___x_591_);
lean_dec(v_numHaves_590_);
lean_dec(v_upperBound_589_);
return v_res_595_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_HaveTelescopeInfo_computeFixedUsed_go(lean_object* v_info_596_, lean_object* v_init_597_, lean_object* v_a_598_, lean_object* v_a_599_, lean_object* v_a_600_, lean_object* v_a_601_){
_start:
{
lean_object* v_haveInfo_603_; lean_object* v_numHaves_604_; uint8_t v___x_605_; lean_object* v___x_606_; lean_object* v_used_607_; lean_object* v___x_608_; lean_object* v_used_609_; 
v_haveInfo_603_ = lean_ctor_get(v_info_596_, 0);
v_numHaves_604_ = lean_array_get_size(v_haveInfo_603_);
v___x_605_ = 0;
v___x_606_ = lean_box(v___x_605_);
v_used_607_ = lean_mk_array(v_numHaves_604_, v___x_606_);
v___x_608_ = lean_unsigned_to_nat(0u);
v_used_609_ = l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_HaveTelescopeInfo_computeFixedUsed_updateArrayFromBackDeps(v_used_607_, v_init_597_);
return l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_HaveTelescope_0__Lean_Meta_HaveTelescopeInfo_computeFixedUsed_go_spec__0___redArg(v_numHaves_604_, v_numHaves_604_, v_haveInfo_603_, v___x_608_, v_used_609_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_HaveTelescopeInfo_computeFixedUsed_go___boxed(lean_object* v_info_612_, lean_object* v_init_613_, lean_object* v_a_614_, lean_object* v_a_615_, lean_object* v_a_616_, lean_object* v_a_617_, lean_object* v_a_618_){
_start:
{
lean_object* v_res_619_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_HaveTelescopeInfo_computeFixedUsed_go(v_info_612_, v_init_613_, v_a_614_, v_a_615_, v_a_616_, v_a_617_);
v_res_619_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_619_, 0, _res.v0);
}
lean_dec(v_a_617_);
lean_dec_ref(v_a_616_);
lean_dec(v_a_615_);
lean_dec_ref(v_a_614_);
lean_dec_ref(v_init_613_);
lean_dec_ref(v_info_612_);
return v_res_619_;
}
}
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_HaveTelescope_0__Lean_Meta_HaveTelescopeInfo_computeFixedUsed_go_spec__0(lean_object* v_upperBound_620_, lean_object* v_numHaves_621_, lean_object* v___x_622_, lean_object* v_inst_623_, lean_object* v_R_624_, lean_object* v_a_625_, lean_object* v_b_626_, lean_object* v_c_627_, lean_object* v___y_628_, lean_object* v___y_629_, lean_object* v___y_630_, lean_object* v___y_631_){
_start:
{
return l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_HaveTelescope_0__Lean_Meta_HaveTelescopeInfo_computeFixedUsed_go_spec__0___redArg(v_upperBound_620_, v_numHaves_621_, v___x_622_, v_a_625_, v_b_626_);
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_HaveTelescope_0__Lean_Meta_HaveTelescopeInfo_computeFixedUsed_go_spec__0___boxed(lean_object* v_upperBound_635_, lean_object* v_numHaves_636_, lean_object* v___x_637_, lean_object* v_inst_638_, lean_object* v_R_639_, lean_object* v_a_640_, lean_object* v_b_641_, lean_object* v_c_642_, lean_object* v___y_643_, lean_object* v___y_644_, lean_object* v___y_645_, lean_object* v___y_646_, lean_object* v___y_647_){
_start:
{
lean_object* v_res_648_; 
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_HaveTelescope_0__Lean_Meta_HaveTelescopeInfo_computeFixedUsed_go_spec__0(v_upperBound_635_, v_numHaves_636_, v___x_637_, v_inst_638_, v_R_639_, v_a_640_, v_b_641_, v_c_642_, v___y_643_, v___y_644_, v___y_645_, v___y_646_);
v_res_648_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_648_, 0, _res.v0);
}
lean_dec(v___y_646_);
lean_dec_ref(v___y_645_);
lean_dec(v___y_644_);
lean_dec_ref(v___y_643_);
lean_dec_ref(v___x_637_);
lean_dec(v_numHaves_636_);
lean_dec(v_upperBound_635_);
return v_res_648_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_HaveTelescopeInfo_computeFixedUsed(lean_object* v_info_651_, uint8_t v_keepUnused_652_, lean_object* v_a_653_, lean_object* v_a_654_, lean_object* v_a_655_, lean_object* v_a_656_){
_start:
{
lean_object* v_bodyDeps_658_; lean_object* v_bodyTypeDeps_659_; lean_object* v___y_660_; uint8_t v___y_661_; 
v_bodyDeps_658_ = lean_ctor_get(v_info_651_, 1);
v_bodyTypeDeps_659_ = lean_ctor_get(v_info_651_, 2);
{
struct lean_results_1 _res = l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_HaveTelescopeInfo_computeFixedUsed_go(v_info_651_, v_bodyTypeDeps_659_, v_a_653_, v_a_654_, v_a_655_, v_a_656_);
v___y_660_ = _res.v0;
v___y_661_ = _res.v1;
}
if (v___y_661_ == 0)
{
if (v_keepUnused_652_ == 0)
{
lean_object* v___y_662_; uint8_t v___y_663_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_HaveTelescopeInfo_computeFixedUsed_go(v_info_651_, v_bodyDeps_658_, v_a_653_, v_a_654_, v_a_655_, v_a_656_);
v___y_662_ = _res.v0;
v___y_663_ = _res.v1;
}
if (v___y_663_ == 0)
{
lean_object* v___x_664_; uint8_t v_tag_665_; 
v___x_664_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_664_, 0, v___y_660_);
lean_ctor_set(v___x_664_, 1, v___y_662_);
v_tag_665_ = 0;
struct lean_results_1 _res = {v___x_664_, v_tag_665_};
return _res;
}
else
{
uint8_t v_tag_666_; 
lean_dec(v___y_660_);
v_tag_666_ = 1;
struct lean_results_1 _res = {v___y_662_, v_tag_666_};
return _res;
}
}
else
{
lean_object* v___x_667_; lean_object* v___x_668_; uint8_t v_tag_669_; 
v___x_667_ = ((lean_object*)(l_Lean_Meta_HaveTelescopeInfo_computeFixedUsed___closed__0));
v___x_668_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_668_, 0, v___y_660_);
lean_ctor_set(v___x_668_, 1, v___x_667_);
v_tag_669_ = 0;
struct lean_results_1 _res = {v___x_668_, v_tag_669_};
return _res;
}
}
else
{
uint8_t v_tag_670_; 
v_tag_670_ = 1;
struct lean_results_1 _res = {v___y_660_, v_tag_670_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_HaveTelescopeInfo_computeFixedUsed___boxed(lean_object* v_info_671_, lean_object* v_keepUnused_672_, lean_object* v_a_673_, lean_object* v_a_674_, lean_object* v_a_675_, lean_object* v_a_676_, lean_object* v_a_677_){
_start:
{
uint8_t v_keepUnused_boxed_678_; lean_object* v_res_679_; 
v_keepUnused_boxed_678_ = lean_unbox(v_keepUnused_672_);
{
struct lean_results_1 _res = l_Lean_Meta_HaveTelescopeInfo_computeFixedUsed(v_info_671_, v_keepUnused_boxed_678_, v_a_673_, v_a_674_, v_a_675_, v_a_676_);
v_res_679_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_679_, 0, _res.v0);
}
lean_dec(v_a_676_);
lean_dec_ref(v_a_675_);
lean_dec(v_a_674_);
lean_dec_ref(v_a_673_);
lean_dec_ref(v_info_671_);
return v_res_679_;
}
}
static lean_object* _init_l_Lean_Meta_instInhabitedSimpHaveResult_default___closed__2(void){
_start:
{
lean_object* v___x_683_; lean_object* v___x_684_; lean_object* v___x_685_; 
v___x_683_ = lean_box(0);
v___x_684_ = ((lean_object*)(l_Lean_Meta_instInhabitedSimpHaveResult_default___closed__1));
v___x_685_ = l_Lean_Expr_const___override(v___x_684_, v___x_683_);
return v___x_685_;
}
}
static lean_object* _init_l_Lean_Meta_instInhabitedSimpHaveResult_default___closed__3(void){
_start:
{
uint8_t v___x_686_; lean_object* v___x_687_; lean_object* v___x_688_; 
v___x_686_ = 0;
v___x_687_ = lean_obj_once(&l_Lean_Meta_instInhabitedSimpHaveResult_default___closed__2, &l_Lean_Meta_instInhabitedSimpHaveResult_default___closed__2_once, _init_l_Lean_Meta_instInhabitedSimpHaveResult_default___closed__2);
v___x_688_ = lean_alloc_ctor(0, 5, 1);
lean_ctor_set(v___x_688_, 0, v___x_687_);
lean_ctor_set(v___x_688_, 1, v___x_687_);
lean_ctor_set(v___x_688_, 2, v___x_687_);
lean_ctor_set(v___x_688_, 3, v___x_687_);
lean_ctor_set(v___x_688_, 4, v___x_687_);
lean_ctor_set_uint8(v___x_688_, sizeof(void*)*5, v___x_686_);
return v___x_688_;
}
}
static lean_object* _init_l_Lean_Meta_instInhabitedSimpHaveResult_default(void){
_start:
{
lean_object* v___x_689_; 
v___x_689_ = lean_obj_once(&l_Lean_Meta_instInhabitedSimpHaveResult_default___closed__3, &l_Lean_Meta_instInhabitedSimpHaveResult_default___closed__3_once, _init_l_Lean_Meta_instInhabitedSimpHaveResult_default___closed__3);
return v___x_689_;
}
}
static lean_object* _init_l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_instInhabitedSimpHaveResult(void){
_start:
{
lean_object* v___x_690_; 
v___x_690_ = l_Lean_Meta_instInhabitedSimpHaveResult_default;
return v___x_690_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux___redArg___lam__0(lean_object* v_level_707_, lean_object* v_exprType_708_, lean_object* v_e_709_, uint8_t v___x_710_, lean_object* v_toPure_711_, lean_object* v_xs_712_, lean_object* v_____do__lift_713_){
_start:
{
if (!lean_is_scalar(v_____do__lift_713_))
{
lean_object* v_e_721_; lean_object* v_h_722_; lean_object* v_expr_723_; lean_object* v_proof_724_; lean_object* v___x_729_; uint8_t v___x_730_; 
lean_dec(v_level_707_);
v_e_721_ = lean_ctor_get(v_____do__lift_713_, 0);
v_h_722_ = lean_ctor_get(v_____do__lift_713_, 1);
v_expr_723_ = lean_expr_abstract(v_e_721_, v_xs_712_);
v_proof_724_ = lean_expr_abstract(v_h_722_, v_xs_712_);
v___x_729_ = l_Lean_Expr_cleanupAnnotations(v_proof_724_);
v___x_730_ = l_Lean_Expr_isApp(v___x_729_);
if (v___x_730_ == 0)
{
lean_dec_ref(v___x_729_);
goto v___jp_725_;
}
else
{
lean_object* v___x_731_; uint8_t v___x_732_; 
v___x_731_ = l_Lean_Expr_appFnCleanup___redArg(v___x_729_);
v___x_732_ = l_Lean_Expr_isApp(v___x_731_);
if (v___x_732_ == 0)
{
lean_dec_ref(v___x_731_);
lean_dec_ref(v___x_729_);
goto v___jp_725_;
}
else
{
lean_object* v___x_733_; lean_object* v___x_734_; uint8_t v___x_735_; 
v___x_733_ = l_Lean_Expr_appFnCleanup___redArg(v___x_731_);
v___x_734_ = ((lean_object*)(l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux___redArg___lam__0___closed__4));
v___x_735_ = l_Lean_Expr_isConstOf(v___x_733_, v___x_734_);
lean_dec_ref(v___x_733_);
if (v___x_735_ == 0)
{
lean_dec_ref(v___x_731_);
lean_dec_ref(v___x_729_);
goto v___jp_725_;
}
else
{
lean_object* v_arg_736_; lean_object* v___x_737_; lean_object* v___x_738_; uint8_t v___x_739_; 
v_arg_736_ = lean_ctor_get(v___x_731_, 1);
lean_inc_ref(v_arg_736_);
lean_dec_ref(v___x_731_);
v___x_737_ = ((lean_object*)(l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux___redArg___lam__0___closed__5));
v___x_738_ = lean_unsigned_to_nat(3u);
v___x_739_ = l_Lean_Expr_isAppOfArity(v_arg_736_, v___x_737_, v___x_738_);
lean_dec_ref(v_arg_736_);
if (v___x_739_ == 0)
{
lean_dec_ref(v___x_729_);
goto v___jp_725_;
}
else
{
lean_object* v_arg_740_; lean_object* v___x_741_; uint8_t v___x_742_; 
v_arg_740_ = lean_ctor_get(v___x_729_, 1);
lean_inc_ref(v_arg_740_);
lean_dec_ref(v___x_729_);
v___x_741_ = l_Lean_Expr_cleanupAnnotations(v_arg_740_);
lean_dec_ref(v_arg_740_);
v___x_742_ = l_Lean_Expr_isApp(v___x_741_);
if (v___x_742_ == 0)
{
lean_dec_ref(v___x_741_);
goto v___jp_725_;
}
else
{
lean_object* v___x_743_; uint8_t v___x_744_; 
v___x_743_ = l_Lean_Expr_appFnCleanup___redArg(v___x_741_);
v___x_744_ = l_Lean_Expr_isApp(v___x_743_);
if (v___x_744_ == 0)
{
lean_dec_ref(v___x_743_);
lean_dec_ref(v___x_741_);
goto v___jp_725_;
}
else
{
lean_object* v___x_745_; uint8_t v___x_746_; 
v___x_745_ = l_Lean_Expr_appFnCleanup___redArg(v___x_743_);
v___x_746_ = l_Lean_Expr_isConstOf(v___x_745_, v___x_734_);
lean_dec_ref(v___x_745_);
if (v___x_746_ == 0)
{
lean_dec_ref(v___x_743_);
lean_dec_ref(v___x_741_);
goto v___jp_725_;
}
else
{
lean_object* v_arg_747_; lean_object* v___x_748_; uint8_t v___x_749_; 
v_arg_747_ = lean_ctor_get(v___x_743_, 1);
lean_inc_ref(v_arg_747_);
lean_dec_ref(v___x_743_);
v___x_748_ = l_Lean_Expr_cleanupAnnotations(v_arg_747_);
lean_dec_ref(v_arg_747_);
v___x_749_ = l_Lean_Expr_isApp(v___x_748_);
if (v___x_749_ == 0)
{
lean_dec_ref(v___x_748_);
lean_dec_ref(v___x_741_);
goto v___jp_725_;
}
else
{
lean_object* v___x_750_; uint8_t v___x_751_; 
v___x_750_ = l_Lean_Expr_appFnCleanup___redArg(v___x_748_);
v___x_751_ = l_Lean_Expr_isApp(v___x_750_);
if (v___x_751_ == 0)
{
lean_dec_ref(v___x_750_);
lean_dec_ref(v___x_748_);
lean_dec_ref(v___x_741_);
goto v___jp_725_;
}
else
{
lean_object* v___x_752_; uint8_t v___x_753_; 
v___x_752_ = l_Lean_Expr_appFnCleanup___redArg(v___x_750_);
v___x_753_ = l_Lean_Expr_isApp(v___x_752_);
if (v___x_753_ == 0)
{
lean_dec_ref(v___x_752_);
lean_dec_ref(v___x_750_);
lean_dec_ref(v___x_748_);
lean_dec_ref(v___x_741_);
goto v___jp_725_;
}
else
{
lean_object* v___x_754_; uint8_t v___x_755_; 
v___x_754_ = l_Lean_Expr_appFnCleanup___redArg(v___x_752_);
lean_dec_ref(v___x_752_);
v___x_755_ = l_Lean_Expr_isConstOf(v___x_754_, v___x_737_);
lean_dec_ref(v___x_754_);
if (v___x_755_ == 0)
{
lean_dec_ref(v___x_750_);
lean_dec_ref(v___x_748_);
lean_dec_ref(v___x_741_);
goto v___jp_725_;
}
else
{
lean_object* v_arg_756_; lean_object* v___x_757_; 
v_arg_756_ = lean_ctor_get(v___x_741_, 1);
lean_inc_ref(v_arg_756_);
lean_dec_ref(v___x_741_);
v___x_757_ = l_Lean_Expr_getAppFn(v_arg_756_);
if (lean_ptr_tag(v___x_757_) == 4)
{
lean_object* v_declName_758_; 
v_declName_758_ = lean_ctor_get(v___x_757_, 0);
lean_inc(v_declName_758_);
lean_dec_ref_known(v___x_757_, 2);
if (lean_obj_tag(v_declName_758_) == 1)
{
lean_object* v_pre_759_; 
v_pre_759_ = lean_ctor_get(v_declName_758_, 0);
if (lean_obj_tag(v_pre_759_) == 0)
{
lean_object* v_str_760_; lean_object* v_arg_761_; lean_object* v_arg_762_; lean_object* v___x_766_; uint8_t v___x_767_; 
v_str_760_ = lean_ctor_get(v_declName_758_, 1);
lean_inc_ref(v_str_760_);
lean_dec_ref_known(v_declName_758_, 2);
v_arg_761_ = lean_ctor_get(v___x_748_, 1);
lean_inc_ref(v_arg_761_);
lean_dec_ref(v___x_748_);
v_arg_762_ = lean_ctor_get(v___x_750_, 1);
lean_inc_ref(v_arg_762_);
lean_dec_ref(v___x_750_);
v___x_766_ = ((lean_object*)(l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux___redArg___lam__0___closed__6));
v___x_767_ = lean_string_dec_eq(v_str_760_, v___x_766_);
if (v___x_767_ == 0)
{
lean_object* v___x_768_; uint8_t v___x_769_; 
v___x_768_ = ((lean_object*)(l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux___redArg___lam__0___closed__7));
v___x_769_ = lean_string_dec_eq(v_str_760_, v___x_768_);
if (v___x_769_ == 0)
{
lean_object* v___x_770_; uint8_t v___x_771_; 
v___x_770_ = ((lean_object*)(l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux___redArg___lam__0___closed__8));
v___x_771_ = lean_string_dec_eq(v_str_760_, v___x_770_);
if (v___x_771_ == 0)
{
lean_object* v___x_772_; uint8_t v___x_773_; 
v___x_772_ = ((lean_object*)(l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux___redArg___lam__0___closed__9));
v___x_773_ = lean_string_dec_eq(v_str_760_, v___x_772_);
if (v___x_773_ == 0)
{
lean_object* v___x_774_; uint8_t v___x_775_; 
v___x_774_ = ((lean_object*)(l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux___redArg___lam__0___closed__10));
v___x_775_ = lean_string_dec_eq(v_str_760_, v___x_774_);
if (v___x_775_ == 0)
{
lean_object* v___x_776_; uint8_t v___x_777_; 
v___x_776_ = ((lean_object*)(l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux___redArg___lam__0___closed__11));
v___x_777_ = lean_string_dec_eq(v_str_760_, v___x_776_);
lean_dec_ref(v_str_760_);
if (v___x_777_ == 0)
{
lean_dec_ref(v_arg_762_);
lean_dec_ref(v_arg_761_);
lean_dec_ref(v_arg_756_);
goto v___jp_725_;
}
else
{
lean_dec_ref(v_proof_724_);
lean_dec_ref(v_e_709_);
goto v___jp_763_;
}
}
else
{
lean_dec_ref(v_str_760_);
lean_dec_ref(v_proof_724_);
lean_dec_ref(v_e_709_);
goto v___jp_763_;
}
}
else
{
lean_dec_ref(v_str_760_);
lean_dec_ref(v_proof_724_);
lean_dec_ref(v_e_709_);
goto v___jp_763_;
}
}
else
{
lean_dec_ref(v_str_760_);
lean_dec_ref(v_proof_724_);
lean_dec_ref(v_e_709_);
goto v___jp_763_;
}
}
else
{
lean_dec_ref(v_str_760_);
lean_dec_ref(v_proof_724_);
lean_dec_ref(v_e_709_);
goto v___jp_763_;
}
}
else
{
lean_dec_ref(v_str_760_);
lean_dec_ref(v_proof_724_);
lean_dec_ref(v_e_709_);
goto v___jp_763_;
}
v___jp_763_:
{
lean_object* v___x_764_; lean_object* v___x_765_; 
v___x_764_ = lean_alloc_ctor(0, 5, 1);
lean_ctor_set(v___x_764_, 0, v_arg_761_);
lean_ctor_set(v___x_764_, 1, v_exprType_708_);
lean_ctor_set(v___x_764_, 2, v_arg_762_);
lean_ctor_set(v___x_764_, 3, v_expr_723_);
lean_ctor_set(v___x_764_, 4, v_arg_756_);
lean_ctor_set_uint8(v___x_764_, sizeof(void*)*5, v___x_735_);
v___x_765_ = lean_apply_2(v_toPure_711_, lean_box(0), v___x_764_);
return v___x_765_;
}
}
else
{
lean_dec_ref_known(v_declName_758_, 2);
lean_dec_ref(v_arg_756_);
lean_dec_ref(v___x_750_);
lean_dec_ref(v___x_748_);
goto v___jp_725_;
}
}
else
{
lean_dec(v_declName_758_);
lean_dec_ref(v_arg_756_);
lean_dec_ref(v___x_750_);
lean_dec_ref(v___x_748_);
goto v___jp_725_;
}
}
else
{
lean_dec_ref(v___x_757_);
lean_dec_ref(v_arg_756_);
lean_dec_ref(v___x_750_);
lean_dec_ref(v___x_748_);
goto v___jp_725_;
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
v___jp_725_:
{
uint8_t v___x_726_; lean_object* v___x_727_; lean_object* v___x_728_; 
v___x_726_ = 1;
lean_inc_ref(v_expr_723_);
v___x_727_ = lean_alloc_ctor(0, 5, 1);
lean_ctor_set(v___x_727_, 0, v_expr_723_);
lean_ctor_set(v___x_727_, 1, v_exprType_708_);
lean_ctor_set(v___x_727_, 2, v_e_709_);
lean_ctor_set(v___x_727_, 3, v_expr_723_);
lean_ctor_set(v___x_727_, 4, v_proof_724_);
lean_ctor_set_uint8(v___x_727_, sizeof(void*)*5, v___x_726_);
v___x_728_ = lean_apply_2(v_toPure_711_, lean_box(0), v___x_727_);
return v___x_728_;
}
}
else
{
lean_object* v___x_714_; lean_object* v___x_715_; lean_object* v___x_716_; lean_object* v___x_717_; lean_object* v_proof_718_; lean_object* v___x_719_; lean_object* v___x_720_; 
v___x_714_ = ((lean_object*)(l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux___redArg___lam__0___closed__2));
v___x_715_ = lean_box(0);
v___x_716_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_716_, 0, v_level_707_);
lean_ctor_set(v___x_716_, 1, v___x_715_);
v___x_717_ = l_Lean_mkConst(v___x_714_, v___x_716_);
lean_inc_ref_n(v_e_709_, 3);
lean_inc_ref(v_exprType_708_);
v_proof_718_ = l_Lean_mkAppB(v___x_717_, v_exprType_708_, v_e_709_);
v___x_719_ = lean_alloc_ctor(0, 5, 1);
lean_ctor_set(v___x_719_, 0, v_e_709_);
lean_ctor_set(v___x_719_, 1, v_exprType_708_);
lean_ctor_set(v___x_719_, 2, v_e_709_);
lean_ctor_set(v___x_719_, 3, v_e_709_);
lean_ctor_set(v___x_719_, 4, v_proof_718_);
lean_ctor_set_uint8(v___x_719_, sizeof(void*)*5, v___x_710_);
v___x_720_ = lean_apply_2(v_toPure_711_, lean_box(0), v___x_719_);
return v___x_720_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux___redArg___lam__0___boxed(lean_object* v_level_778_, lean_object* v_exprType_779_, lean_object* v_e_780_, lean_object* v___x_781_, lean_object* v_toPure_782_, lean_object* v_xs_783_, lean_object* v_____do__lift_784_){
_start:
{
uint8_t v___x_6864__boxed_785_; lean_object* v_res_786_; 
v___x_6864__boxed_785_ = lean_unbox(v___x_781_);
v_res_786_ = l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux___redArg___lam__0(v_level_778_, v_exprType_779_, v_e_780_, v___x_6864__boxed_785_, v_toPure_782_, v_xs_783_, v_____do__lift_784_);
lean_dec(v_____do__lift_784_);
lean_dec_ref(v_xs_783_);
return v_res_786_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux___redArg___lam__1(lean_object* v_inst_787_, lean_object* v_bodyType_788_, lean_object* v_xs_789_, lean_object* v_level_790_, lean_object* v_e_791_, uint8_t v___x_792_, lean_object* v_toPure_793_, lean_object* v_body_794_, lean_object* v_toBind_795_, lean_object* v_____r_796_){
_start:
{
lean_object* v_simp_797_; lean_object* v_exprType_798_; lean_object* v___x_799_; lean_object* v___f_800_; lean_object* v___x_801_; lean_object* v___x_802_; 
v_simp_797_ = lean_ctor_get(v_inst_787_, 2);
lean_inc(v_simp_797_);
lean_dec_ref(v_inst_787_);
v_exprType_798_ = lean_expr_abstract(v_bodyType_788_, v_xs_789_);
v___x_799_ = lean_box(v___x_792_);
v___f_800_ = lean_alloc_closure((void*)(l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux___redArg___lam__0___boxed), 7, 6);
lean_closure_set(v___f_800_, 0, v_level_790_);
lean_closure_set(v___f_800_, 1, v_exprType_798_);
lean_closure_set(v___f_800_, 2, v_e_791_);
lean_closure_set(v___f_800_, 3, v___x_799_);
lean_closure_set(v___f_800_, 4, v_toPure_793_);
lean_closure_set(v___f_800_, 5, v_xs_789_);
v___x_801_ = lean_apply_1(v_simp_797_, v_body_794_);
v___x_802_ = lean_apply_4(v_toBind_795_, lean_box(0), lean_box(0), v___x_801_, v___f_800_);
return v___x_802_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux___redArg___lam__1___boxed(lean_object* v_inst_803_, lean_object* v_bodyType_804_, lean_object* v_xs_805_, lean_object* v_level_806_, lean_object* v_e_807_, lean_object* v___x_808_, lean_object* v_toPure_809_, lean_object* v_body_810_, lean_object* v_toBind_811_, lean_object* v_____r_812_){
_start:
{
uint8_t v___x_7014__boxed_813_; lean_object* v_res_814_; 
v___x_7014__boxed_813_ = lean_unbox(v___x_808_);
v_res_814_ = l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux___redArg___lam__1(v_inst_803_, v_bodyType_804_, v_xs_805_, v_level_806_, v_e_807_, v___x_7014__boxed_813_, v_toPure_809_, v_body_810_, v_toBind_811_, v_____r_812_);
lean_dec_ref(v_bodyType_804_);
return v_res_814_;
}
}
static lean_object* _init_l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux___redArg___lam__2___closed__3(void){
_start:
{
lean_object* v___x_819_; lean_object* v___x_820_; 
v___x_819_ = ((lean_object*)(l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux___redArg___lam__2___closed__2));
v___x_820_ = l_Lean_stringToMessageData(v___x_819_);
return v___x_820_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux___redArg___lam__2(lean_object* v_cls_821_, lean_object* v_body_822_, lean_object* v___x_823_, lean_object* v___x_824_, lean_object* v_toMonadRef_825_, lean_object* v___x_826_, lean_object* v___y_827_, lean_object* v___y_828_, lean_object* v___y_829_, lean_object* v___y_830_){
_start:
{
lean_object* v_toCold_835_; lean_object* v_options_836_; uint8_t v_hasTrace_837_; 
v_toCold_835_ = lean_ctor_get(v___y_829_, 0);
v_options_836_ = lean_ctor_get(v_toCold_835_, 2);
v_hasTrace_837_ = lean_ctor_get_uint8(v_options_836_, sizeof(void*)*1);
if (v_hasTrace_837_ == 0)
{
lean_dec(v___y_830_);
lean_dec_ref(v___y_829_);
lean_dec(v___y_828_);
lean_dec_ref(v___y_827_);
lean_dec_ref(v___x_826_);
lean_dec_ref(v_toMonadRef_825_);
lean_dec_ref(v___x_824_);
lean_dec_ref(v___x_823_);
lean_dec_ref(v_body_822_);
lean_dec(v_cls_821_);
goto v___jp_832_;
}
else
{
lean_object* v_inheritedTraceOptions_838_; lean_object* v___x_839_; lean_object* v___x_840_; uint8_t v___x_841_; 
v_inheritedTraceOptions_838_ = lean_ctor_get(v_toCold_835_, 11);
v___x_839_ = ((lean_object*)(l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux___redArg___lam__2___closed__1));
lean_inc(v_cls_821_);
v___x_840_ = l_Lean_Name_append(v___x_839_, v_cls_821_);
v___x_841_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_838_, v_options_836_, v___x_840_);
lean_dec(v___x_840_);
if (v___x_841_ == 0)
{
lean_dec(v___y_830_);
lean_dec_ref(v___y_829_);
lean_dec(v___y_828_);
lean_dec_ref(v___y_827_);
lean_dec_ref(v___x_826_);
lean_dec_ref(v_toMonadRef_825_);
lean_dec_ref(v___x_824_);
lean_dec_ref(v___x_823_);
lean_dec_ref(v_body_822_);
lean_dec(v_cls_821_);
goto v___jp_832_;
}
else
{
lean_object* v___x_842_; lean_object* v___x_843_; lean_object* v___x_844_; lean_object* v___x_6486__overap_845_; lean_object* v___x_846_; 
v___x_842_ = lean_obj_once(&l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux___redArg___lam__2___closed__3, &l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux___redArg___lam__2___closed__3_once, _init_l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux___redArg___lam__2___closed__3);
v___x_843_ = l_Lean_MessageData_ofExpr(v_body_822_);
v___x_844_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_844_, 0, v___x_842_);
lean_ctor_set(v___x_844_, 1, v___x_843_);
v___x_6486__overap_845_ = l_Lean_addTrace___redArg(v___x_823_, v___x_824_, v_toMonadRef_825_, v___x_826_, v_cls_821_, v___x_844_);
v___x_846_ = lean_apply_5(v___x_6486__overap_845_, v___y_827_, v___y_828_, v___y_829_, v___y_830_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_846_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_846_);
lean_dec_ref(v___x_846_);
return _res;
}
}
v___jp_832_:
{
lean_object* v___x_833_; uint8_t v_tag_834_; 
v___x_833_ = lean_box(0);
v_tag_834_ = 0;
struct lean_results_1 _res = {v___x_833_, v_tag_834_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux___redArg___lam__2___boxed(lean_object* v_cls_847_, lean_object* v_body_848_, lean_object* v___x_849_, lean_object* v___x_850_, lean_object* v_toMonadRef_851_, lean_object* v___x_852_, lean_object* v___y_853_, lean_object* v___y_854_, lean_object* v___y_855_, lean_object* v___y_856_, lean_object* v___y_857_){
_start:
{
lean_object* v_res_858_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux___redArg___lam__2(v_cls_847_, v_body_848_, v___x_849_, v___x_850_, v_toMonadRef_851_, v___x_852_, v___y_853_, v___y_854_, v___y_855_, v___y_856_);
v_res_858_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_858_, 0, _res.v0);
}
return v_res_858_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux___redArg___lam__3(lean_object* v_declName_861_, lean_object* v_type_862_, lean_object* v___y_863_, lean_object* v_value_864_, uint8_t v___y_865_, lean_object* v___x_866_, uint8_t v___y_867_, lean_object* v_toPure_868_, lean_object* v_us_869_, uint8_t v___x_870_, lean_object* v_rb_871_){
_start:
{
lean_object* v_expr_872_; lean_object* v_exprType_873_; lean_object* v_exprInit_874_; lean_object* v_exprResult_875_; lean_object* v_proof_876_; uint8_t v_modified_877_; lean_object* v___x_879_; uint8_t v_isShared_880_; uint8_t v_isSharedCheck_904_; 
v_expr_872_ = lean_ctor_get(v_rb_871_, 0);
v_exprType_873_ = lean_ctor_get(v_rb_871_, 1);
v_exprInit_874_ = lean_ctor_get(v_rb_871_, 2);
v_exprResult_875_ = lean_ctor_get(v_rb_871_, 3);
v_proof_876_ = lean_ctor_get(v_rb_871_, 4);
v_modified_877_ = lean_ctor_get_uint8(v_rb_871_, sizeof(void*)*5);
v_isSharedCheck_904_ = !lean_is_exclusive(v_rb_871_);
if (v_isSharedCheck_904_ == 0)
{
v___x_879_ = v_rb_871_;
v_isShared_880_ = v_isSharedCheck_904_;
goto v_resetjp_878_;
}
else
{
lean_inc(v_proof_876_);
lean_inc(v_exprResult_875_);
lean_inc(v_exprInit_874_);
lean_inc(v_exprType_873_);
lean_inc(v_expr_872_);
lean_dec(v_rb_871_);
v___x_879_ = lean_box(0);
v_isShared_880_ = v_isSharedCheck_904_;
goto v_resetjp_878_;
}
v_resetjp_878_:
{
uint8_t v___x_881_; lean_object* v___x_882_; lean_object* v_expr_883_; lean_object* v___x_884_; lean_object* v_exprType_885_; lean_object* v___x_886_; lean_object* v_exprInit_887_; lean_object* v_exprResult_888_; 
v___x_881_ = 0;
lean_inc_ref_n(v_type_862_, 4);
lean_inc_n(v_declName_861_, 4);
v___x_882_ = l_Lean_mkLambda(v_declName_861_, v___x_881_, v_type_862_, v_expr_872_);
lean_inc_ref_n(v___y_863_, 3);
lean_inc_ref(v___x_882_);
v_expr_883_ = l_Lean_Expr_app___override(v___x_882_, v___y_863_);
v___x_884_ = l_Lean_mkLambda(v_declName_861_, v___x_881_, v_type_862_, v_exprType_873_);
lean_inc_ref(v___x_884_);
v_exprType_885_ = l_Lean_Expr_app___override(v___x_884_, v___y_863_);
v___x_886_ = l_Lean_mkLambda(v_declName_861_, v___x_881_, v_type_862_, v_exprInit_874_);
lean_inc_ref(v___x_886_);
v_exprInit_887_ = l_Lean_Expr_app___override(v___x_886_, v_value_864_);
v_exprResult_888_ = l_Lean_Expr_letE___override(v_declName_861_, v_type_862_, v___y_863_, v_exprResult_875_, v___y_865_);
if (v_modified_877_ == 0)
{
lean_object* v___x_889_; lean_object* v___x_890_; lean_object* v_proof_891_; lean_object* v___x_893_; 
lean_dec_ref(v___x_886_);
lean_dec_ref(v___x_884_);
lean_dec_ref(v___x_882_);
lean_dec_ref(v_proof_876_);
lean_dec(v_us_869_);
lean_dec_ref(v___y_863_);
lean_dec_ref(v_type_862_);
lean_dec(v_declName_861_);
v___x_889_ = ((lean_object*)(l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux___redArg___lam__0___closed__2));
v___x_890_ = l_Lean_mkConst(v___x_889_, v___x_866_);
lean_inc_ref(v_expr_883_);
lean_inc_ref(v_exprType_885_);
v_proof_891_ = l_Lean_mkAppB(v___x_890_, v_exprType_885_, v_expr_883_);
if (v_isShared_880_ == 0)
{
lean_ctor_set(v___x_879_, 4, v_proof_891_);
lean_ctor_set(v___x_879_, 3, v_exprResult_888_);
lean_ctor_set(v___x_879_, 2, v_exprInit_887_);
lean_ctor_set(v___x_879_, 1, v_exprType_885_);
lean_ctor_set(v___x_879_, 0, v_expr_883_);
v___x_893_ = v___x_879_;
goto v_reusejp_892_;
}
else
{
lean_object* v_reuseFailAlloc_895_; 
v_reuseFailAlloc_895_ = lean_alloc_ctor(0, 5, 1);
lean_ctor_set(v_reuseFailAlloc_895_, 0, v_expr_883_);
lean_ctor_set(v_reuseFailAlloc_895_, 1, v_exprType_885_);
lean_ctor_set(v_reuseFailAlloc_895_, 2, v_exprInit_887_);
lean_ctor_set(v_reuseFailAlloc_895_, 3, v_exprResult_888_);
lean_ctor_set(v_reuseFailAlloc_895_, 4, v_proof_891_);
v___x_893_ = v_reuseFailAlloc_895_;
goto v_reusejp_892_;
}
v_reusejp_892_:
{
lean_object* v___x_894_; 
lean_ctor_set_uint8(v___x_893_, sizeof(void*)*5, v___y_867_);
v___x_894_ = lean_apply_2(v_toPure_868_, lean_box(0), v___x_893_);
return v___x_894_;
}
}
else
{
lean_object* v___x_896_; lean_object* v___x_897_; lean_object* v___x_898_; lean_object* v_proof_899_; lean_object* v___x_901_; 
lean_dec(v___x_866_);
v___x_896_ = ((lean_object*)(l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux___redArg___lam__3___closed__0));
v___x_897_ = l_Lean_mkConst(v___x_896_, v_us_869_);
lean_inc_ref(v_type_862_);
v___x_898_ = l_Lean_mkLambda(v_declName_861_, v___x_881_, v_type_862_, v_proof_876_);
v_proof_899_ = l_Lean_mkApp6(v___x_897_, v_type_862_, v___x_884_, v___y_863_, v___x_886_, v___x_882_, v___x_898_);
if (v_isShared_880_ == 0)
{
lean_ctor_set(v___x_879_, 4, v_proof_899_);
lean_ctor_set(v___x_879_, 3, v_exprResult_888_);
lean_ctor_set(v___x_879_, 2, v_exprInit_887_);
lean_ctor_set(v___x_879_, 1, v_exprType_885_);
lean_ctor_set(v___x_879_, 0, v_expr_883_);
v___x_901_ = v___x_879_;
goto v_reusejp_900_;
}
else
{
lean_object* v_reuseFailAlloc_903_; 
v_reuseFailAlloc_903_ = lean_alloc_ctor(0, 5, 1);
lean_ctor_set(v_reuseFailAlloc_903_, 0, v_expr_883_);
lean_ctor_set(v_reuseFailAlloc_903_, 1, v_exprType_885_);
lean_ctor_set(v_reuseFailAlloc_903_, 2, v_exprInit_887_);
lean_ctor_set(v_reuseFailAlloc_903_, 3, v_exprResult_888_);
lean_ctor_set(v_reuseFailAlloc_903_, 4, v_proof_899_);
v___x_901_ = v_reuseFailAlloc_903_;
goto v_reusejp_900_;
}
v_reusejp_900_:
{
lean_object* v___x_902_; 
lean_ctor_set_uint8(v___x_901_, sizeof(void*)*5, v___x_870_);
v___x_902_ = lean_apply_2(v_toPure_868_, lean_box(0), v___x_901_);
return v___x_902_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux___redArg___lam__3___boxed(lean_object* v_declName_905_, lean_object* v_type_906_, lean_object* v___y_907_, lean_object* v_value_908_, lean_object* v___y_909_, lean_object* v___x_910_, lean_object* v___y_911_, lean_object* v_toPure_912_, lean_object* v_us_913_, lean_object* v___x_914_, lean_object* v_rb_915_){
_start:
{
uint8_t v___y_7110__boxed_916_; uint8_t v___y_7112__boxed_917_; uint8_t v___x_7113__boxed_918_; lean_object* v_res_919_; 
v___y_7110__boxed_916_ = lean_unbox(v___y_909_);
v___y_7112__boxed_917_ = lean_unbox(v___y_911_);
v___x_7113__boxed_918_ = lean_unbox(v___x_914_);
v_res_919_ = l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux___redArg___lam__3(v_declName_905_, v_type_906_, v___y_907_, v_value_908_, v___y_7110__boxed_916_, v___x_910_, v___y_7112__boxed_917_, v_toPure_912_, v_us_913_, v___x_7113__boxed_918_, v_rb_915_);
return v_res_919_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux___redArg___lam__9(lean_object* v___f_920_, lean_object* v_____x_921_){
_start:
{
lean_object* v___x_922_; 
v___x_922_ = lean_apply_1(v___f_920_, v_____x_921_);
return v___x_922_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux___redArg___lam__13(lean_object* v___x_927_, lean_object* v_declName_928_, lean_object* v_type_929_, lean_object* v_value_930_, lean_object* v_us_931_, lean_object* v___x_932_, uint8_t v___x_933_, lean_object* v_toPure_934_, lean_object* v_rb_935_){
_start:
{
lean_object* v_expr_936_; lean_object* v_exprType_937_; lean_object* v_exprInit_938_; lean_object* v_exprResult_939_; lean_object* v_proof_940_; uint8_t v_modified_941_; lean_object* v___x_943_; uint8_t v_isShared_944_; uint8_t v_isSharedCheck_969_; 
v_expr_936_ = lean_ctor_get(v_rb_935_, 0);
v_exprType_937_ = lean_ctor_get(v_rb_935_, 1);
v_exprInit_938_ = lean_ctor_get(v_rb_935_, 2);
v_exprResult_939_ = lean_ctor_get(v_rb_935_, 3);
v_proof_940_ = lean_ctor_get(v_rb_935_, 4);
v_modified_941_ = lean_ctor_get_uint8(v_rb_935_, sizeof(void*)*5);
v_isSharedCheck_969_ = !lean_is_exclusive(v_rb_935_);
if (v_isSharedCheck_969_ == 0)
{
v___x_943_ = v_rb_935_;
v_isShared_944_ = v_isSharedCheck_969_;
goto v_resetjp_942_;
}
else
{
lean_inc(v_proof_940_);
lean_inc(v_exprResult_939_);
lean_inc(v_exprInit_938_);
lean_inc(v_exprType_937_);
lean_inc(v_expr_936_);
lean_dec(v_rb_935_);
v___x_943_ = lean_box(0);
v_isShared_944_ = v_isSharedCheck_969_;
goto v_resetjp_942_;
}
v_resetjp_942_:
{
lean_object* v_expr_945_; lean_object* v_exprType_946_; uint8_t v___x_947_; lean_object* v___x_948_; lean_object* v_exprInit_949_; lean_object* v_exprResult_950_; 
v_expr_945_ = lean_expr_lower_loose_bvars(v_expr_936_, v___x_927_, v___x_927_);
lean_dec_ref(v_expr_936_);
v_exprType_946_ = lean_expr_lower_loose_bvars(v_exprType_937_, v___x_927_, v___x_927_);
lean_dec_ref(v_exprType_937_);
v___x_947_ = 0;
lean_inc_ref(v_type_929_);
lean_inc(v_declName_928_);
v___x_948_ = l_Lean_mkLambda(v_declName_928_, v___x_947_, v_type_929_, v_exprInit_938_);
lean_inc_ref(v_value_930_);
lean_inc_ref(v___x_948_);
v_exprInit_949_ = l_Lean_Expr_app___override(v___x_948_, v_value_930_);
v_exprResult_950_ = lean_expr_lower_loose_bvars(v_exprResult_939_, v___x_927_, v___x_927_);
lean_dec_ref(v_exprResult_939_);
if (v_modified_941_ == 0)
{
lean_object* v___x_951_; lean_object* v___x_952_; lean_object* v___x_953_; lean_object* v___x_954_; lean_object* v___x_955_; lean_object* v_proof_956_; lean_object* v___x_958_; 
lean_dec_ref(v___x_948_);
lean_dec_ref(v_proof_940_);
lean_dec(v_declName_928_);
v___x_951_ = ((lean_object*)(l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux___redArg___lam__13___closed__0));
v___x_952_ = l_Lean_mkConst(v___x_951_, v_us_931_);
v___x_953_ = ((lean_object*)(l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux___redArg___lam__0___closed__2));
v___x_954_ = l_Lean_mkConst(v___x_953_, v___x_932_);
lean_inc_ref_n(v_expr_945_, 3);
lean_inc_ref_n(v_exprType_946_, 2);
v___x_955_ = l_Lean_mkAppB(v___x_954_, v_exprType_946_, v_expr_945_);
v_proof_956_ = l_Lean_mkApp6(v___x_952_, v_type_929_, v_exprType_946_, v_value_930_, v_expr_945_, v_expr_945_, v___x_955_);
if (v_isShared_944_ == 0)
{
lean_ctor_set(v___x_943_, 4, v_proof_956_);
lean_ctor_set(v___x_943_, 3, v_exprResult_950_);
lean_ctor_set(v___x_943_, 2, v_exprInit_949_);
lean_ctor_set(v___x_943_, 1, v_exprType_946_);
lean_ctor_set(v___x_943_, 0, v_expr_945_);
v___x_958_ = v___x_943_;
goto v_reusejp_957_;
}
else
{
lean_object* v_reuseFailAlloc_960_; 
v_reuseFailAlloc_960_ = lean_alloc_ctor(0, 5, 1);
lean_ctor_set(v_reuseFailAlloc_960_, 0, v_expr_945_);
lean_ctor_set(v_reuseFailAlloc_960_, 1, v_exprType_946_);
lean_ctor_set(v_reuseFailAlloc_960_, 2, v_exprInit_949_);
lean_ctor_set(v_reuseFailAlloc_960_, 3, v_exprResult_950_);
lean_ctor_set(v_reuseFailAlloc_960_, 4, v_proof_956_);
v___x_958_ = v_reuseFailAlloc_960_;
goto v_reusejp_957_;
}
v_reusejp_957_:
{
lean_object* v___x_959_; 
lean_ctor_set_uint8(v___x_958_, sizeof(void*)*5, v___x_933_);
v___x_959_ = lean_apply_2(v_toPure_934_, lean_box(0), v___x_958_);
return v___x_959_;
}
}
else
{
lean_object* v___x_961_; lean_object* v___x_962_; lean_object* v___x_963_; lean_object* v_proof_964_; lean_object* v___x_966_; 
lean_dec(v___x_932_);
v___x_961_ = ((lean_object*)(l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux___redArg___lam__13___closed__1));
v___x_962_ = l_Lean_mkConst(v___x_961_, v_us_931_);
lean_inc_ref(v_type_929_);
v___x_963_ = l_Lean_mkLambda(v_declName_928_, v___x_947_, v_type_929_, v_proof_940_);
lean_inc_ref(v_expr_945_);
lean_inc_ref(v_exprType_946_);
v_proof_964_ = l_Lean_mkApp6(v___x_962_, v_type_929_, v_exprType_946_, v_value_930_, v___x_948_, v_expr_945_, v___x_963_);
if (v_isShared_944_ == 0)
{
lean_ctor_set(v___x_943_, 4, v_proof_964_);
lean_ctor_set(v___x_943_, 3, v_exprResult_950_);
lean_ctor_set(v___x_943_, 2, v_exprInit_949_);
lean_ctor_set(v___x_943_, 1, v_exprType_946_);
lean_ctor_set(v___x_943_, 0, v_expr_945_);
v___x_966_ = v___x_943_;
goto v_reusejp_965_;
}
else
{
lean_object* v_reuseFailAlloc_968_; 
v_reuseFailAlloc_968_ = lean_alloc_ctor(0, 5, 1);
lean_ctor_set(v_reuseFailAlloc_968_, 0, v_expr_945_);
lean_ctor_set(v_reuseFailAlloc_968_, 1, v_exprType_946_);
lean_ctor_set(v_reuseFailAlloc_968_, 2, v_exprInit_949_);
lean_ctor_set(v_reuseFailAlloc_968_, 3, v_exprResult_950_);
lean_ctor_set(v_reuseFailAlloc_968_, 4, v_proof_964_);
v___x_966_ = v_reuseFailAlloc_968_;
goto v_reusejp_965_;
}
v_reusejp_965_:
{
lean_object* v___x_967_; 
lean_ctor_set_uint8(v___x_966_, sizeof(void*)*5, v___x_933_);
v___x_967_ = lean_apply_2(v_toPure_934_, lean_box(0), v___x_966_);
return v___x_967_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux___redArg___lam__13___boxed(lean_object* v___x_970_, lean_object* v_declName_971_, lean_object* v_type_972_, lean_object* v_value_973_, lean_object* v_us_974_, lean_object* v___x_975_, lean_object* v___x_976_, lean_object* v_toPure_977_, lean_object* v_rb_978_){
_start:
{
uint8_t v___x_7200__boxed_979_; lean_object* v_res_980_; 
v___x_7200__boxed_979_ = lean_unbox(v___x_976_);
v_res_980_ = l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux___redArg___lam__13(v___x_970_, v_declName_971_, v_type_972_, v_value_973_, v_us_974_, v___x_975_, v___x_7200__boxed_979_, v_toPure_977_, v_rb_978_);
lean_dec(v___x_970_);
return v_res_980_;
}
}
static lean_object* _init_l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux___redArg___lam__15___closed__1(void){
_start:
{
lean_object* v___x_982_; lean_object* v___x_983_; 
v___x_982_ = ((lean_object*)(l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux___redArg___lam__15___closed__0));
v___x_983_ = l_Lean_stringToMessageData(v___x_982_);
return v___x_983_;
}
}
static lean_object* _init_l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux___redArg___lam__15___closed__3(void){
_start:
{
lean_object* v___x_985_; lean_object* v___x_986_; 
v___x_985_ = ((lean_object*)(l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux___redArg___lam__15___closed__2));
v___x_986_ = l_Lean_stringToMessageData(v___x_985_);
return v___x_986_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux___redArg___lam__15(lean_object* v_cls_987_, lean_object* v_declName_988_, lean_object* v_val_989_, lean_object* v___x_990_, lean_object* v___x_991_, lean_object* v_toMonadRef_992_, lean_object* v___x_993_, lean_object* v___y_994_, lean_object* v___y_995_, lean_object* v___y_996_, lean_object* v___y_997_){
_start:
{
lean_object* v_toCold_1002_; lean_object* v_options_1003_; uint8_t v_hasTrace_1004_; 
v_toCold_1002_ = lean_ctor_get(v___y_996_, 0);
v_options_1003_ = lean_ctor_get(v_toCold_1002_, 2);
v_hasTrace_1004_ = lean_ctor_get_uint8(v_options_1003_, sizeof(void*)*1);
if (v_hasTrace_1004_ == 0)
{
lean_dec(v___y_997_);
lean_dec_ref(v___y_996_);
lean_dec(v___y_995_);
lean_dec_ref(v___y_994_);
lean_dec_ref(v___x_993_);
lean_dec_ref(v_toMonadRef_992_);
lean_dec_ref(v___x_991_);
lean_dec_ref(v___x_990_);
lean_dec_ref(v_val_989_);
lean_dec(v_declName_988_);
lean_dec(v_cls_987_);
goto v___jp_999_;
}
else
{
lean_object* v_inheritedTraceOptions_1005_; lean_object* v___x_1006_; lean_object* v___x_1007_; uint8_t v___x_1008_; 
v_inheritedTraceOptions_1005_ = lean_ctor_get(v_toCold_1002_, 11);
v___x_1006_ = ((lean_object*)(l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux___redArg___lam__2___closed__1));
lean_inc(v_cls_987_);
v___x_1007_ = l_Lean_Name_append(v___x_1006_, v_cls_987_);
v___x_1008_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_1005_, v_options_1003_, v___x_1007_);
lean_dec(v___x_1007_);
if (v___x_1008_ == 0)
{
lean_dec(v___y_997_);
lean_dec_ref(v___y_996_);
lean_dec(v___y_995_);
lean_dec_ref(v___y_994_);
lean_dec_ref(v___x_993_);
lean_dec_ref(v_toMonadRef_992_);
lean_dec_ref(v___x_991_);
lean_dec_ref(v___x_990_);
lean_dec_ref(v_val_989_);
lean_dec(v_declName_988_);
lean_dec(v_cls_987_);
goto v___jp_999_;
}
else
{
lean_object* v___x_1009_; lean_object* v___x_1010_; lean_object* v___x_1011_; lean_object* v___x_1012_; lean_object* v___x_1013_; lean_object* v___x_1014_; lean_object* v___x_1015_; lean_object* v___x_6830__overap_1016_; lean_object* v___x_1017_; 
v___x_1009_ = lean_obj_once(&l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux___redArg___lam__15___closed__1, &l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux___redArg___lam__15___closed__1_once, _init_l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux___redArg___lam__15___closed__1);
v___x_1010_ = l_Lean_MessageData_ofName(v_declName_988_);
v___x_1011_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1011_, 0, v___x_1009_);
lean_ctor_set(v___x_1011_, 1, v___x_1010_);
v___x_1012_ = lean_obj_once(&l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux___redArg___lam__15___closed__3, &l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux___redArg___lam__15___closed__3_once, _init_l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux___redArg___lam__15___closed__3);
v___x_1013_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1013_, 0, v___x_1011_);
lean_ctor_set(v___x_1013_, 1, v___x_1012_);
v___x_1014_ = l_Lean_MessageData_ofExpr(v_val_989_);
v___x_1015_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1015_, 0, v___x_1013_);
lean_ctor_set(v___x_1015_, 1, v___x_1014_);
v___x_6830__overap_1016_ = l_Lean_addTrace___redArg(v___x_990_, v___x_991_, v_toMonadRef_992_, v___x_993_, v_cls_987_, v___x_1015_);
v___x_1017_ = lean_apply_5(v___x_6830__overap_1016_, v___y_994_, v___y_995_, v___y_996_, v___y_997_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_1017_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_1017_);
lean_dec_ref(v___x_1017_);
return _res;
}
}
v___jp_999_:
{
lean_object* v___x_1000_; uint8_t v_tag_1001_; 
v___x_1000_ = lean_box(0);
v_tag_1001_ = 0;
struct lean_results_1 _res = {v___x_1000_, v_tag_1001_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux___redArg___lam__15___boxed(lean_object* v_cls_1018_, lean_object* v_declName_1019_, lean_object* v_val_1020_, lean_object* v___x_1021_, lean_object* v___x_1022_, lean_object* v_toMonadRef_1023_, lean_object* v___x_1024_, lean_object* v___y_1025_, lean_object* v___y_1026_, lean_object* v___y_1027_, lean_object* v___y_1028_, lean_object* v___y_1029_){
_start:
{
lean_object* v_res_1030_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux___redArg___lam__15(v_cls_1018_, v_declName_1019_, v_val_1020_, v___x_1021_, v___x_1022_, v_toMonadRef_1023_, v___x_1024_, v___y_1025_, v___y_1026_, v___y_1027_, v___y_1028_);
v_res_1030_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1030_, 0, _res.v0);
}
return v_res_1030_;
}
}
static lean_object* _init_l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux___redArg___lam__5___closed__1(void){
_start:
{
lean_object* v___x_1032_; lean_object* v___x_1033_; 
v___x_1032_ = ((lean_object*)(l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux___redArg___lam__5___closed__0));
v___x_1033_ = l_Lean_stringToMessageData(v___x_1032_);
return v___x_1033_;
}
}
static lean_object* _init_l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux___redArg___lam__5___closed__3(void){
_start:
{
lean_object* v___x_1035_; lean_object* v___x_1036_; 
v___x_1035_ = ((lean_object*)(l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux___redArg___lam__5___closed__2));
v___x_1036_ = l_Lean_stringToMessageData(v___x_1035_);
return v___x_1036_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux___redArg___lam__5(lean_object* v_cls_1037_, lean_object* v_declName_1038_, lean_object* v_val_1039_, lean_object* v_val_x27_1040_, lean_object* v___x_1041_, lean_object* v___x_1042_, lean_object* v_toMonadRef_1043_, lean_object* v___x_1044_, lean_object* v___y_1045_, lean_object* v___y_1046_, lean_object* v___y_1047_, lean_object* v___y_1048_){
_start:
{
lean_object* v_toCold_1053_; lean_object* v_options_1054_; uint8_t v_hasTrace_1055_; 
v_toCold_1053_ = lean_ctor_get(v___y_1047_, 0);
v_options_1054_ = lean_ctor_get(v_toCold_1053_, 2);
v_hasTrace_1055_ = lean_ctor_get_uint8(v_options_1054_, sizeof(void*)*1);
if (v_hasTrace_1055_ == 0)
{
lean_dec(v___y_1048_);
lean_dec_ref(v___y_1047_);
lean_dec(v___y_1046_);
lean_dec_ref(v___y_1045_);
lean_dec_ref(v___x_1044_);
lean_dec_ref(v_toMonadRef_1043_);
lean_dec_ref(v___x_1042_);
lean_dec_ref(v___x_1041_);
lean_dec_ref(v_val_x27_1040_);
lean_dec_ref(v_val_1039_);
lean_dec(v_declName_1038_);
lean_dec(v_cls_1037_);
goto v___jp_1050_;
}
else
{
lean_object* v_inheritedTraceOptions_1056_; lean_object* v___x_1057_; lean_object* v___x_1058_; uint8_t v___x_1059_; 
v_inheritedTraceOptions_1056_ = lean_ctor_get(v_toCold_1053_, 11);
v___x_1057_ = ((lean_object*)(l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux___redArg___lam__2___closed__1));
lean_inc(v_cls_1037_);
v___x_1058_ = l_Lean_Name_append(v___x_1057_, v_cls_1037_);
v___x_1059_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_1056_, v_options_1054_, v___x_1058_);
lean_dec(v___x_1058_);
if (v___x_1059_ == 0)
{
lean_dec(v___y_1048_);
lean_dec_ref(v___y_1047_);
lean_dec(v___y_1046_);
lean_dec_ref(v___y_1045_);
lean_dec_ref(v___x_1044_);
lean_dec_ref(v_toMonadRef_1043_);
lean_dec_ref(v___x_1042_);
lean_dec_ref(v___x_1041_);
lean_dec_ref(v_val_x27_1040_);
lean_dec_ref(v_val_1039_);
lean_dec(v_declName_1038_);
lean_dec(v_cls_1037_);
goto v___jp_1050_;
}
else
{
lean_object* v___x_1060_; lean_object* v___x_1061_; lean_object* v___x_1062_; lean_object* v___x_1063_; lean_object* v___x_1064_; lean_object* v___x_1065_; lean_object* v___x_1066_; lean_object* v___x_1067_; lean_object* v___x_1068_; lean_object* v___x_1069_; lean_object* v___x_1070_; lean_object* v___x_6574__overap_1071_; lean_object* v___x_1072_; 
v___x_1060_ = lean_obj_once(&l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux___redArg___lam__5___closed__1, &l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux___redArg___lam__5___closed__1_once, _init_l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux___redArg___lam__5___closed__1);
v___x_1061_ = l_Lean_MessageData_ofName(v_declName_1038_);
v___x_1062_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1062_, 0, v___x_1060_);
lean_ctor_set(v___x_1062_, 1, v___x_1061_);
v___x_1063_ = lean_obj_once(&l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux___redArg___lam__15___closed__3, &l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux___redArg___lam__15___closed__3_once, _init_l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux___redArg___lam__15___closed__3);
v___x_1064_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1064_, 0, v___x_1062_);
lean_ctor_set(v___x_1064_, 1, v___x_1063_);
v___x_1065_ = l_Lean_MessageData_ofExpr(v_val_1039_);
v___x_1066_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1066_, 0, v___x_1064_);
lean_ctor_set(v___x_1066_, 1, v___x_1065_);
v___x_1067_ = lean_obj_once(&l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux___redArg___lam__5___closed__3, &l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux___redArg___lam__5___closed__3_once, _init_l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux___redArg___lam__5___closed__3);
v___x_1068_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1068_, 0, v___x_1066_);
lean_ctor_set(v___x_1068_, 1, v___x_1067_);
v___x_1069_ = l_Lean_MessageData_ofExpr(v_val_x27_1040_);
v___x_1070_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1070_, 0, v___x_1068_);
lean_ctor_set(v___x_1070_, 1, v___x_1069_);
v___x_6574__overap_1071_ = l_Lean_addTrace___redArg(v___x_1041_, v___x_1042_, v_toMonadRef_1043_, v___x_1044_, v_cls_1037_, v___x_1070_);
v___x_1072_ = lean_apply_5(v___x_6574__overap_1071_, v___y_1045_, v___y_1046_, v___y_1047_, v___y_1048_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_1072_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_1072_);
lean_dec_ref(v___x_1072_);
return _res;
}
}
v___jp_1050_:
{
lean_object* v___x_1051_; uint8_t v_tag_1052_; 
v___x_1051_ = lean_box(0);
v_tag_1052_ = 0;
struct lean_results_1 _res = {v___x_1051_, v_tag_1052_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux___redArg___lam__5___boxed(lean_object* v_cls_1073_, lean_object* v_declName_1074_, lean_object* v_val_1075_, lean_object* v_val_x27_1076_, lean_object* v___x_1077_, lean_object* v___x_1078_, lean_object* v_toMonadRef_1079_, lean_object* v___x_1080_, lean_object* v___y_1081_, lean_object* v___y_1082_, lean_object* v___y_1083_, lean_object* v___y_1084_, lean_object* v___y_1085_){
_start:
{
lean_object* v_res_1086_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux___redArg___lam__5(v_cls_1073_, v_declName_1074_, v_val_1075_, v_val_x27_1076_, v___x_1077_, v___x_1078_, v_toMonadRef_1079_, v___x_1080_, v___y_1081_, v___y_1082_, v___y_1083_, v___y_1084_);
v_res_1086_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1086_, 0, _res.v0);
}
return v_res_1086_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux___redArg___lam__11(lean_object* v_e_1087_, lean_object* v_xs_1088_, lean_object* v_h_1089_, uint8_t v___x_1090_, lean_object* v_toPure_1091_, lean_object* v_toBind_1092_, lean_object* v___f_1093_, lean_object* v_____r_1094_){
_start:
{
lean_object* v___x_1095_; lean_object* v___x_1096_; lean_object* v___x_1097_; lean_object* v___x_1098_; lean_object* v___x_1099_; lean_object* v___x_1100_; lean_object* v___x_1101_; 
v___x_1095_ = lean_expr_abstract(v_e_1087_, v_xs_1088_);
v___x_1096_ = lean_expr_abstract(v_h_1089_, v_xs_1088_);
v___x_1097_ = lean_box(v___x_1090_);
v___x_1098_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1098_, 0, v___x_1097_);
lean_ctor_set(v___x_1098_, 1, v___x_1096_);
v___x_1099_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1099_, 0, v___x_1095_);
lean_ctor_set(v___x_1099_, 1, v___x_1098_);
v___x_1100_ = lean_apply_2(v_toPure_1091_, lean_box(0), v___x_1099_);
v___x_1101_ = lean_apply_4(v_toBind_1092_, lean_box(0), lean_box(0), v___x_1100_, v___f_1093_);
return v___x_1101_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux___redArg___lam__11___boxed(lean_object* v_e_1102_, lean_object* v_xs_1103_, lean_object* v_h_1104_, lean_object* v___x_1105_, lean_object* v_toPure_1106_, lean_object* v_toBind_1107_, lean_object* v___f_1108_, lean_object* v_____r_1109_){
_start:
{
uint8_t v___x_7434__boxed_1110_; lean_object* v_res_1111_; 
v___x_7434__boxed_1110_ = lean_unbox(v___x_1105_);
v_res_1111_ = l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux___redArg___lam__11(v_e_1102_, v_xs_1103_, v_h_1104_, v___x_7434__boxed_1110_, v_toPure_1106_, v_toBind_1107_, v___f_1108_, v_____r_1109_);
lean_dec_ref(v_h_1104_);
lean_dec_ref(v_xs_1103_);
lean_dec_ref(v_e_1102_);
return v_res_1111_;
}
}
static lean_object* _init_l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux___redArg___lam__10___closed__1(void){
_start:
{
lean_object* v___x_1113_; lean_object* v___x_1114_; 
v___x_1113_ = ((lean_object*)(l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux___redArg___lam__10___closed__0));
v___x_1114_ = l_Lean_stringToMessageData(v___x_1113_);
return v___x_1114_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux___redArg___lam__10(lean_object* v_cls_1115_, lean_object* v_declName_1116_, lean_object* v_val_1117_, lean_object* v_e_1118_, lean_object* v___x_1119_, lean_object* v___x_1120_, lean_object* v_toMonadRef_1121_, lean_object* v___x_1122_, lean_object* v___y_1123_, lean_object* v___y_1124_, lean_object* v___y_1125_, lean_object* v___y_1126_){
_start:
{
lean_object* v_toCold_1131_; lean_object* v_options_1132_; uint8_t v_hasTrace_1133_; 
v_toCold_1131_ = lean_ctor_get(v___y_1125_, 0);
v_options_1132_ = lean_ctor_get(v_toCold_1131_, 2);
v_hasTrace_1133_ = lean_ctor_get_uint8(v_options_1132_, sizeof(void*)*1);
if (v_hasTrace_1133_ == 0)
{
lean_dec(v___y_1126_);
lean_dec_ref(v___y_1125_);
lean_dec(v___y_1124_);
lean_dec_ref(v___y_1123_);
lean_dec_ref(v___x_1122_);
lean_dec_ref(v_toMonadRef_1121_);
lean_dec_ref(v___x_1120_);
lean_dec_ref(v___x_1119_);
lean_dec_ref(v_e_1118_);
lean_dec_ref(v_val_1117_);
lean_dec(v_declName_1116_);
lean_dec(v_cls_1115_);
goto v___jp_1128_;
}
else
{
lean_object* v_inheritedTraceOptions_1134_; lean_object* v___x_1135_; lean_object* v___x_1136_; uint8_t v___x_1137_; 
v_inheritedTraceOptions_1134_ = lean_ctor_get(v_toCold_1131_, 11);
v___x_1135_ = ((lean_object*)(l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux___redArg___lam__2___closed__1));
lean_inc(v_cls_1115_);
v___x_1136_ = l_Lean_Name_append(v___x_1135_, v_cls_1115_);
v___x_1137_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_1134_, v_options_1132_, v___x_1136_);
lean_dec(v___x_1136_);
if (v___x_1137_ == 0)
{
lean_dec(v___y_1126_);
lean_dec_ref(v___y_1125_);
lean_dec(v___y_1124_);
lean_dec_ref(v___y_1123_);
lean_dec_ref(v___x_1122_);
lean_dec_ref(v_toMonadRef_1121_);
lean_dec_ref(v___x_1120_);
lean_dec_ref(v___x_1119_);
lean_dec_ref(v_e_1118_);
lean_dec_ref(v_val_1117_);
lean_dec(v_declName_1116_);
lean_dec(v_cls_1115_);
goto v___jp_1128_;
}
else
{
lean_object* v___x_1138_; lean_object* v___x_1139_; lean_object* v___x_1140_; lean_object* v___x_1141_; lean_object* v___x_1142_; lean_object* v___x_1143_; lean_object* v___x_1144_; lean_object* v___x_1145_; lean_object* v___x_1146_; lean_object* v___x_1147_; lean_object* v___x_1148_; lean_object* v___x_6724__overap_1149_; lean_object* v___x_1150_; 
v___x_1138_ = lean_obj_once(&l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux___redArg___lam__10___closed__1, &l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux___redArg___lam__10___closed__1_once, _init_l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux___redArg___lam__10___closed__1);
v___x_1139_ = l_Lean_MessageData_ofName(v_declName_1116_);
v___x_1140_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1140_, 0, v___x_1138_);
lean_ctor_set(v___x_1140_, 1, v___x_1139_);
v___x_1141_ = lean_obj_once(&l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux___redArg___lam__15___closed__3, &l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux___redArg___lam__15___closed__3_once, _init_l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux___redArg___lam__15___closed__3);
v___x_1142_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1142_, 0, v___x_1140_);
lean_ctor_set(v___x_1142_, 1, v___x_1141_);
v___x_1143_ = l_Lean_MessageData_ofExpr(v_val_1117_);
v___x_1144_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1144_, 0, v___x_1142_);
lean_ctor_set(v___x_1144_, 1, v___x_1143_);
v___x_1145_ = lean_obj_once(&l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux___redArg___lam__5___closed__3, &l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux___redArg___lam__5___closed__3_once, _init_l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux___redArg___lam__5___closed__3);
v___x_1146_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1146_, 0, v___x_1144_);
lean_ctor_set(v___x_1146_, 1, v___x_1145_);
v___x_1147_ = l_Lean_MessageData_ofExpr(v_e_1118_);
v___x_1148_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1148_, 0, v___x_1146_);
lean_ctor_set(v___x_1148_, 1, v___x_1147_);
v___x_6724__overap_1149_ = l_Lean_addTrace___redArg(v___x_1119_, v___x_1120_, v_toMonadRef_1121_, v___x_1122_, v_cls_1115_, v___x_1148_);
v___x_1150_ = lean_apply_5(v___x_6724__overap_1149_, v___y_1123_, v___y_1124_, v___y_1125_, v___y_1126_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_1150_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_1150_);
lean_dec_ref(v___x_1150_);
return _res;
}
}
v___jp_1128_:
{
lean_object* v___x_1129_; uint8_t v_tag_1130_; 
v___x_1129_ = lean_box(0);
v_tag_1130_ = 0;
struct lean_results_1 _res = {v___x_1129_, v_tag_1130_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux___redArg___lam__10___boxed(lean_object* v_cls_1151_, lean_object* v_declName_1152_, lean_object* v_val_1153_, lean_object* v_e_1154_, lean_object* v___x_1155_, lean_object* v___x_1156_, lean_object* v_toMonadRef_1157_, lean_object* v___x_1158_, lean_object* v___y_1159_, lean_object* v___y_1160_, lean_object* v___y_1161_, lean_object* v___y_1162_, lean_object* v___y_1163_){
_start:
{
lean_object* v_res_1164_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux___redArg___lam__10(v_cls_1151_, v_declName_1152_, v_val_1153_, v_e_1154_, v___x_1155_, v___x_1156_, v_toMonadRef_1157_, v___x_1158_, v___y_1159_, v___y_1160_, v___y_1161_, v___y_1162_);
v_res_1164_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1164_, 0, _res.v0);
}
return v_res_1164_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux___redArg___lam__12(lean_object* v_level_1174_, lean_object* v___x_1175_, lean_object* v_type_1176_, lean_object* v_value_1177_, uint8_t v___x_1178_, lean_object* v_toPure_1179_, lean_object* v_toBind_1180_, lean_object* v___f_1181_, lean_object* v_xs_1182_, uint8_t v___x_1183_, lean_object* v___f_1184_, lean_object* v_declName_1185_, lean_object* v_val_1186_, lean_object* v___x_1187_, lean_object* v___x_1188_, lean_object* v_toMonadRef_1189_, lean_object* v___x_1190_, lean_object* v_inst_1191_, lean_object* v_____do__lift_1192_){
_start:
{
if (!lean_is_scalar(v_____do__lift_1192_))
{
lean_object* v_e_1202_; lean_object* v_h_1203_; lean_object* v___x_1204_; lean_object* v___f_1205_; lean_object* v_cls_1206_; lean_object* v___f_1207_; lean_object* v___x_1208_; lean_object* v___x_1209_; 
lean_dec(v___f_1181_);
lean_dec_ref(v_value_1177_);
lean_dec_ref(v_type_1176_);
lean_dec(v___x_1175_);
lean_dec(v_level_1174_);
v_e_1202_ = lean_ctor_get(v_____do__lift_1192_, 0);
lean_inc_ref_n(v_e_1202_, 2);
v_h_1203_ = lean_ctor_get(v_____do__lift_1192_, 1);
lean_inc_ref(v_h_1203_);
lean_dec_ref_known(v_____do__lift_1192_, 2);
v___x_1204_ = lean_box(v___x_1183_);
lean_inc(v_toBind_1180_);
v___f_1205_ = lean_alloc_closure((void*)(l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux___redArg___lam__11___boxed), 8, 7);
lean_closure_set(v___f_1205_, 0, v_e_1202_);
lean_closure_set(v___f_1205_, 1, v_xs_1182_);
lean_closure_set(v___f_1205_, 2, v_h_1203_);
lean_closure_set(v___f_1205_, 3, v___x_1204_);
lean_closure_set(v___f_1205_, 4, v_toPure_1179_);
lean_closure_set(v___f_1205_, 5, v_toBind_1180_);
lean_closure_set(v___f_1205_, 6, v___f_1184_);
v_cls_1206_ = ((lean_object*)(l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux___redArg___lam__12___closed__4));
v___f_1207_ = lean_alloc_closure((void*)(l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux___redArg___lam__10___boxed), 13, 8);
lean_closure_set(v___f_1207_, 0, v_cls_1206_);
lean_closure_set(v___f_1207_, 1, v_declName_1185_);
lean_closure_set(v___f_1207_, 2, v_val_1186_);
lean_closure_set(v___f_1207_, 3, v_e_1202_);
lean_closure_set(v___f_1207_, 4, v___x_1187_);
lean_closure_set(v___f_1207_, 5, v___x_1188_);
lean_closure_set(v___f_1207_, 6, v_toMonadRef_1189_);
lean_closure_set(v___f_1207_, 7, v___x_1190_);
v___x_1208_ = lean_apply_2(v_inst_1191_, lean_box(0), v___f_1207_);
v___x_1209_ = lean_apply_4(v_toBind_1180_, lean_box(0), lean_box(0), v___x_1208_, v___f_1205_);
return v___x_1209_;
}
else
{
lean_object* v___x_1193_; lean_object* v___x_1194_; lean_object* v___x_1195_; lean_object* v___x_1196_; lean_object* v___x_1197_; lean_object* v___x_1198_; lean_object* v___x_1199_; lean_object* v___x_1200_; lean_object* v___x_1201_; 
lean_dec(v_inst_1191_);
lean_dec_ref(v___x_1190_);
lean_dec_ref(v_toMonadRef_1189_);
lean_dec_ref(v___x_1188_);
lean_dec_ref(v___x_1187_);
lean_dec_ref(v_val_1186_);
lean_dec(v_declName_1185_);
lean_dec(v___f_1184_);
lean_dec_ref(v_xs_1182_);
v___x_1193_ = ((lean_object*)(l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux___redArg___lam__0___closed__2));
v___x_1194_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1194_, 0, v_level_1174_);
lean_ctor_set(v___x_1194_, 1, v___x_1175_);
v___x_1195_ = l_Lean_mkConst(v___x_1193_, v___x_1194_);
lean_inc_ref(v_value_1177_);
v___x_1196_ = l_Lean_mkAppB(v___x_1195_, v_type_1176_, v_value_1177_);
v___x_1197_ = lean_box(v___x_1178_);
v___x_1198_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1198_, 0, v___x_1197_);
lean_ctor_set(v___x_1198_, 1, v___x_1196_);
v___x_1199_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1199_, 0, v_value_1177_);
lean_ctor_set(v___x_1199_, 1, v___x_1198_);
v___x_1200_ = lean_apply_2(v_toPure_1179_, lean_box(0), v___x_1199_);
v___x_1201_ = lean_apply_4(v_toBind_1180_, lean_box(0), lean_box(0), v___x_1200_, v___f_1181_);
return v___x_1201_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux___redArg___lam__12___boxed(lean_object** _args){
lean_object* v_level_1210_ = _args[0];
lean_object* v___x_1211_ = _args[1];
lean_object* v_type_1212_ = _args[2];
lean_object* v_value_1213_ = _args[3];
lean_object* v___x_1214_ = _args[4];
lean_object* v_toPure_1215_ = _args[5];
lean_object* v_toBind_1216_ = _args[6];
lean_object* v___f_1217_ = _args[7];
lean_object* v_xs_1218_ = _args[8];
lean_object* v___x_1219_ = _args[9];
lean_object* v___f_1220_ = _args[10];
lean_object* v_declName_1221_ = _args[11];
lean_object* v_val_1222_ = _args[12];
lean_object* v___x_1223_ = _args[13];
lean_object* v___x_1224_ = _args[14];
lean_object* v_toMonadRef_1225_ = _args[15];
lean_object* v___x_1226_ = _args[16];
lean_object* v_inst_1227_ = _args[17];
lean_object* v_____do__lift_1228_ = _args[18];
_start:
{
uint8_t v___x_7575__boxed_1229_; uint8_t v___x_7577__boxed_1230_; lean_object* v_res_1231_; 
v___x_7575__boxed_1229_ = lean_unbox(v___x_1214_);
v___x_7577__boxed_1230_ = lean_unbox(v___x_1219_);
v_res_1231_ = l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux___redArg___lam__12(v_level_1210_, v___x_1211_, v_type_1212_, v_value_1213_, v___x_7575__boxed_1229_, v_toPure_1215_, v_toBind_1216_, v___f_1217_, v_xs_1218_, v___x_7577__boxed_1230_, v___f_1220_, v_declName_1221_, v_val_1222_, v___x_1223_, v___x_1224_, v_toMonadRef_1225_, v___x_1226_, v_inst_1227_, v_____do__lift_1228_);
return v_res_1231_;
}
}
static lean_object* _init_l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux___redArg___lam__7___closed__6(void){
_start:
{
lean_object* v___x_1241_; lean_object* v___x_1242_; lean_object* v___x_1243_; lean_object* v___x_1244_; lean_object* v___x_1245_; lean_object* v___x_1246_; 
v___x_1241_ = ((lean_object*)(l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux___redArg___lam__7___closed__5));
v___x_1242_ = lean_unsigned_to_nat(8u);
v___x_1243_ = lean_unsigned_to_nat(287u);
v___x_1244_ = ((lean_object*)(l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux___redArg___lam__7___closed__4));
v___x_1245_ = ((lean_object*)(l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux___redArg___lam__7___closed__3));
v___x_1246_ = l_mkPanicMessageWithDecl(v___x_1245_, v___x_1244_, v___x_1243_, v___x_1242_, v___x_1241_);
return v___x_1246_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux___redArg___lam__7(lean_object* v_declName_1247_, lean_object* v_type_1248_, lean_object* v_fst_1249_, lean_object* v___x_1250_, lean_object* v_value_1251_, uint8_t v___x_1252_, uint8_t v_fst_1253_, lean_object* v___x_1254_, uint8_t v___x_1255_, lean_object* v_toPure_1256_, lean_object* v_us_1257_, lean_object* v_snd_1258_, lean_object* v___x_1259_, lean_object* v_rb_1260_){
_start:
{
lean_object* v_expr_1261_; lean_object* v_exprType_1262_; lean_object* v_exprInit_1263_; lean_object* v_exprResult_1264_; lean_object* v_proof_1265_; uint8_t v_modified_1266_; lean_object* v___x_1268_; uint8_t v_isShared_1269_; uint8_t v_isSharedCheck_1311_; 
v_expr_1261_ = lean_ctor_get(v_rb_1260_, 0);
v_exprType_1262_ = lean_ctor_get(v_rb_1260_, 1);
v_exprInit_1263_ = lean_ctor_get(v_rb_1260_, 2);
v_exprResult_1264_ = lean_ctor_get(v_rb_1260_, 3);
v_proof_1265_ = lean_ctor_get(v_rb_1260_, 4);
v_modified_1266_ = lean_ctor_get_uint8(v_rb_1260_, sizeof(void*)*5);
v_isSharedCheck_1311_ = !lean_is_exclusive(v_rb_1260_);
if (v_isSharedCheck_1311_ == 0)
{
v___x_1268_ = v_rb_1260_;
v_isShared_1269_ = v_isSharedCheck_1311_;
goto v_resetjp_1267_;
}
else
{
lean_inc(v_proof_1265_);
lean_inc(v_exprResult_1264_);
lean_inc(v_exprInit_1263_);
lean_inc(v_exprType_1262_);
lean_inc(v_expr_1261_);
lean_dec(v_rb_1260_);
v___x_1268_ = lean_box(0);
v_isShared_1269_ = v_isSharedCheck_1311_;
goto v_resetjp_1267_;
}
v_resetjp_1267_:
{
lean_object* v___x_1270_; uint8_t v___x_1271_; 
v___x_1270_ = lean_unsigned_to_nat(0u);
v___x_1271_ = lean_expr_has_loose_bvar(v_exprType_1262_, v___x_1270_);
if (v___x_1271_ == 0)
{
uint8_t v___x_1272_; lean_object* v___x_1273_; lean_object* v_expr_1274_; lean_object* v_exprType_1275_; lean_object* v___x_1276_; lean_object* v_exprInit_1277_; lean_object* v_exprResult_1278_; 
v___x_1272_ = 0;
lean_inc_ref_n(v_type_1248_, 3);
lean_inc_n(v_declName_1247_, 3);
v___x_1273_ = l_Lean_mkLambda(v_declName_1247_, v___x_1272_, v_type_1248_, v_expr_1261_);
lean_inc_ref_n(v_fst_1249_, 2);
lean_inc_ref(v___x_1273_);
v_expr_1274_ = l_Lean_Expr_app___override(v___x_1273_, v_fst_1249_);
v_exprType_1275_ = lean_expr_lower_loose_bvars(v_exprType_1262_, v___x_1250_, v___x_1250_);
lean_dec_ref(v_exprType_1262_);
v___x_1276_ = l_Lean_mkLambda(v_declName_1247_, v___x_1272_, v_type_1248_, v_exprInit_1263_);
lean_inc_ref(v_value_1251_);
lean_inc_ref(v___x_1276_);
v_exprInit_1277_ = l_Lean_Expr_app___override(v___x_1276_, v_value_1251_);
v_exprResult_1278_ = l_Lean_Expr_letE___override(v_declName_1247_, v_type_1248_, v_fst_1249_, v_exprResult_1264_, v___x_1252_);
if (v_fst_1253_ == 0)
{
lean_dec_ref(v_snd_1258_);
lean_dec_ref(v_fst_1249_);
if (v_modified_1266_ == 0)
{
lean_object* v___x_1279_; lean_object* v___x_1280_; lean_object* v_proof_1281_; lean_object* v___x_1283_; 
lean_dec_ref(v___x_1276_);
lean_dec_ref(v___x_1273_);
lean_dec_ref(v_proof_1265_);
lean_dec(v_us_1257_);
lean_dec_ref(v_value_1251_);
lean_dec_ref(v_type_1248_);
lean_dec(v_declName_1247_);
v___x_1279_ = ((lean_object*)(l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux___redArg___lam__0___closed__2));
v___x_1280_ = l_Lean_mkConst(v___x_1279_, v___x_1254_);
lean_inc_ref(v_expr_1274_);
lean_inc_ref(v_exprType_1275_);
v_proof_1281_ = l_Lean_mkAppB(v___x_1280_, v_exprType_1275_, v_expr_1274_);
if (v_isShared_1269_ == 0)
{
lean_ctor_set(v___x_1268_, 4, v_proof_1281_);
lean_ctor_set(v___x_1268_, 3, v_exprResult_1278_);
lean_ctor_set(v___x_1268_, 2, v_exprInit_1277_);
lean_ctor_set(v___x_1268_, 1, v_exprType_1275_);
lean_ctor_set(v___x_1268_, 0, v_expr_1274_);
v___x_1283_ = v___x_1268_;
goto v_reusejp_1282_;
}
else
{
lean_object* v_reuseFailAlloc_1285_; 
v_reuseFailAlloc_1285_ = lean_alloc_ctor(0, 5, 1);
lean_ctor_set(v_reuseFailAlloc_1285_, 0, v_expr_1274_);
lean_ctor_set(v_reuseFailAlloc_1285_, 1, v_exprType_1275_);
lean_ctor_set(v_reuseFailAlloc_1285_, 2, v_exprInit_1277_);
lean_ctor_set(v_reuseFailAlloc_1285_, 3, v_exprResult_1278_);
lean_ctor_set(v_reuseFailAlloc_1285_, 4, v_proof_1281_);
v___x_1283_ = v_reuseFailAlloc_1285_;
goto v_reusejp_1282_;
}
v_reusejp_1282_:
{
lean_object* v___x_1284_; 
lean_ctor_set_uint8(v___x_1283_, sizeof(void*)*5, v___x_1255_);
v___x_1284_ = lean_apply_2(v_toPure_1256_, lean_box(0), v___x_1283_);
return v___x_1284_;
}
}
else
{
lean_object* v___x_1286_; lean_object* v___x_1287_; lean_object* v___x_1288_; lean_object* v_proof_1289_; lean_object* v___x_1291_; 
lean_dec(v___x_1254_);
v___x_1286_ = ((lean_object*)(l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux___redArg___lam__7___closed__0));
v___x_1287_ = l_Lean_mkConst(v___x_1286_, v_us_1257_);
lean_inc_ref(v_type_1248_);
v___x_1288_ = l_Lean_mkLambda(v_declName_1247_, v___x_1272_, v_type_1248_, v_proof_1265_);
lean_inc_ref(v_exprType_1275_);
v_proof_1289_ = l_Lean_mkApp6(v___x_1287_, v_type_1248_, v_exprType_1275_, v_value_1251_, v___x_1276_, v___x_1273_, v___x_1288_);
if (v_isShared_1269_ == 0)
{
lean_ctor_set(v___x_1268_, 4, v_proof_1289_);
lean_ctor_set(v___x_1268_, 3, v_exprResult_1278_);
lean_ctor_set(v___x_1268_, 2, v_exprInit_1277_);
lean_ctor_set(v___x_1268_, 1, v_exprType_1275_);
lean_ctor_set(v___x_1268_, 0, v_expr_1274_);
v___x_1291_ = v___x_1268_;
goto v_reusejp_1290_;
}
else
{
lean_object* v_reuseFailAlloc_1293_; 
v_reuseFailAlloc_1293_ = lean_alloc_ctor(0, 5, 1);
lean_ctor_set(v_reuseFailAlloc_1293_, 0, v_expr_1274_);
lean_ctor_set(v_reuseFailAlloc_1293_, 1, v_exprType_1275_);
lean_ctor_set(v_reuseFailAlloc_1293_, 2, v_exprInit_1277_);
lean_ctor_set(v_reuseFailAlloc_1293_, 3, v_exprResult_1278_);
lean_ctor_set(v_reuseFailAlloc_1293_, 4, v_proof_1289_);
v___x_1291_ = v_reuseFailAlloc_1293_;
goto v_reusejp_1290_;
}
v_reusejp_1290_:
{
lean_object* v___x_1292_; 
lean_ctor_set_uint8(v___x_1291_, sizeof(void*)*5, v___x_1252_);
v___x_1292_ = lean_apply_2(v_toPure_1256_, lean_box(0), v___x_1291_);
return v___x_1292_;
}
}
}
else
{
lean_dec(v___x_1254_);
if (v_modified_1266_ == 0)
{
lean_object* v___x_1294_; lean_object* v___x_1295_; lean_object* v_proof_1296_; lean_object* v___x_1298_; 
lean_dec_ref(v___x_1273_);
lean_dec_ref(v_proof_1265_);
lean_dec(v_declName_1247_);
v___x_1294_ = ((lean_object*)(l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux___redArg___lam__7___closed__1));
v___x_1295_ = l_Lean_mkConst(v___x_1294_, v_us_1257_);
lean_inc_ref(v_exprType_1275_);
v_proof_1296_ = l_Lean_mkApp6(v___x_1295_, v_type_1248_, v_exprType_1275_, v_value_1251_, v_fst_1249_, v___x_1276_, v_snd_1258_);
if (v_isShared_1269_ == 0)
{
lean_ctor_set(v___x_1268_, 4, v_proof_1296_);
lean_ctor_set(v___x_1268_, 3, v_exprResult_1278_);
lean_ctor_set(v___x_1268_, 2, v_exprInit_1277_);
lean_ctor_set(v___x_1268_, 1, v_exprType_1275_);
lean_ctor_set(v___x_1268_, 0, v_expr_1274_);
v___x_1298_ = v___x_1268_;
goto v_reusejp_1297_;
}
else
{
lean_object* v_reuseFailAlloc_1300_; 
v_reuseFailAlloc_1300_ = lean_alloc_ctor(0, 5, 1);
lean_ctor_set(v_reuseFailAlloc_1300_, 0, v_expr_1274_);
lean_ctor_set(v_reuseFailAlloc_1300_, 1, v_exprType_1275_);
lean_ctor_set(v_reuseFailAlloc_1300_, 2, v_exprInit_1277_);
lean_ctor_set(v_reuseFailAlloc_1300_, 3, v_exprResult_1278_);
lean_ctor_set(v_reuseFailAlloc_1300_, 4, v_proof_1296_);
v___x_1298_ = v_reuseFailAlloc_1300_;
goto v_reusejp_1297_;
}
v_reusejp_1297_:
{
lean_object* v___x_1299_; 
lean_ctor_set_uint8(v___x_1298_, sizeof(void*)*5, v___x_1252_);
v___x_1299_ = lean_apply_2(v_toPure_1256_, lean_box(0), v___x_1298_);
return v___x_1299_;
}
}
else
{
lean_object* v___x_1301_; lean_object* v___x_1302_; lean_object* v___x_1303_; lean_object* v_proof_1304_; lean_object* v___x_1306_; 
v___x_1301_ = ((lean_object*)(l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux___redArg___lam__7___closed__2));
v___x_1302_ = l_Lean_mkConst(v___x_1301_, v_us_1257_);
lean_inc_ref(v_type_1248_);
v___x_1303_ = l_Lean_mkLambda(v_declName_1247_, v___x_1272_, v_type_1248_, v_proof_1265_);
lean_inc_ref(v_exprType_1275_);
v_proof_1304_ = l_Lean_mkApp8(v___x_1302_, v_type_1248_, v_exprType_1275_, v_value_1251_, v_fst_1249_, v___x_1276_, v___x_1273_, v_snd_1258_, v___x_1303_);
if (v_isShared_1269_ == 0)
{
lean_ctor_set(v___x_1268_, 4, v_proof_1304_);
lean_ctor_set(v___x_1268_, 3, v_exprResult_1278_);
lean_ctor_set(v___x_1268_, 2, v_exprInit_1277_);
lean_ctor_set(v___x_1268_, 1, v_exprType_1275_);
lean_ctor_set(v___x_1268_, 0, v_expr_1274_);
v___x_1306_ = v___x_1268_;
goto v_reusejp_1305_;
}
else
{
lean_object* v_reuseFailAlloc_1308_; 
v_reuseFailAlloc_1308_ = lean_alloc_ctor(0, 5, 1);
lean_ctor_set(v_reuseFailAlloc_1308_, 0, v_expr_1274_);
lean_ctor_set(v_reuseFailAlloc_1308_, 1, v_exprType_1275_);
lean_ctor_set(v_reuseFailAlloc_1308_, 2, v_exprInit_1277_);
lean_ctor_set(v_reuseFailAlloc_1308_, 3, v_exprResult_1278_);
lean_ctor_set(v_reuseFailAlloc_1308_, 4, v_proof_1304_);
v___x_1306_ = v_reuseFailAlloc_1308_;
goto v_reusejp_1305_;
}
v_reusejp_1305_:
{
lean_object* v___x_1307_; 
lean_ctor_set_uint8(v___x_1306_, sizeof(void*)*5, v___x_1252_);
v___x_1307_ = lean_apply_2(v_toPure_1256_, lean_box(0), v___x_1306_);
return v___x_1307_;
}
}
}
}
else
{
lean_object* v___x_1309_; lean_object* v___x_1310_; 
lean_del_object(v___x_1268_);
lean_dec_ref(v_proof_1265_);
lean_dec_ref(v_exprResult_1264_);
lean_dec_ref(v_exprInit_1263_);
lean_dec_ref(v_exprType_1262_);
lean_dec_ref(v_expr_1261_);
lean_dec_ref(v_snd_1258_);
lean_dec(v_us_1257_);
lean_dec(v_toPure_1256_);
lean_dec(v___x_1254_);
lean_dec_ref(v_value_1251_);
lean_dec_ref(v_fst_1249_);
lean_dec_ref(v_type_1248_);
lean_dec(v_declName_1247_);
v___x_1309_ = lean_obj_once(&l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux___redArg___lam__7___closed__6, &l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux___redArg___lam__7___closed__6_once, _init_l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux___redArg___lam__7___closed__6);
v___x_1310_ = l_panic___redArg(v___x_1259_, v___x_1309_);
return v___x_1310_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux___redArg___lam__7___boxed(lean_object* v_declName_1312_, lean_object* v_type_1313_, lean_object* v_fst_1314_, lean_object* v___x_1315_, lean_object* v_value_1316_, lean_object* v___x_1317_, lean_object* v_fst_1318_, lean_object* v___x_1319_, lean_object* v___x_1320_, lean_object* v_toPure_1321_, lean_object* v_us_1322_, lean_object* v_snd_1323_, lean_object* v___x_1324_, lean_object* v_rb_1325_){
_start:
{
uint8_t v___x_7697__boxed_1326_; uint8_t v_fst_7698__boxed_1327_; uint8_t v___x_7700__boxed_1328_; lean_object* v_res_1329_; 
v___x_7697__boxed_1326_ = lean_unbox(v___x_1317_);
v_fst_7698__boxed_1327_ = lean_unbox(v_fst_1318_);
v___x_7700__boxed_1328_ = lean_unbox(v___x_1320_);
v_res_1329_ = l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux___redArg___lam__7(v_declName_1312_, v_type_1313_, v_fst_1314_, v___x_1315_, v_value_1316_, v___x_7697__boxed_1326_, v_fst_7698__boxed_1327_, v___x_1319_, v___x_7700__boxed_1328_, v_toPure_1321_, v_us_1322_, v_snd_1323_, v___x_1324_, v_rb_1325_);
lean_dec(v___x_1324_);
lean_dec(v___x_1315_);
return v_res_1329_;
}
}
static lean_object* _init_l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux___redArg___closed__0(void){
_start:
{
lean_object* v___x_1333_; 
v___x_1333_ = l_instMonadEIO___redArg();
return v___x_1333_;
}
}
static lean_object* _init_l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux___redArg___closed__1(void){
_start:
{
lean_object* v___x_1334_; lean_object* v___x_1335_; 
v___x_1334_ = lean_obj_once(&l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux___redArg___closed__0, &l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux___redArg___closed__0_once, _init_l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux___redArg___closed__0);
v___x_1335_ = l_StateRefT_x27_instMonad___redArg(v___x_1334_);
return v___x_1335_;
}
}
static lean_object* _init_l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux___redArg___closed__8(void){
_start:
{
lean_object* v___x_1341_; lean_object* v___x_1342_; lean_object* v___x_1343_; 
v___x_1341_ = l_Lean_Core_instMonadTraceCoreM;
v___x_1342_ = ((lean_object*)(l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux___redArg___closed__7));
v___x_1343_ = l_Lean_instMonadTraceOfMonadLift___redArg(v___x_1342_, v___x_1341_);
return v___x_1343_;
}
}
static lean_object* _init_l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux___redArg___closed__9(void){
_start:
{
lean_object* v___x_1345_; lean_object* v___f_1346_; lean_object* v___x_1347_; 
v___x_1345_ = lean_obj_once(&l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux___redArg___closed__8, &l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux___redArg___closed__8_once, _init_l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux___redArg___closed__8);
v___f_1346_ = ((lean_object*)(l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux___redArg___closed__6));
v___x_1347_ = l_Lean_instMonadTraceOfMonadLift___redArg(v___f_1346_, v___x_1345_);
return v___x_1347_;
}
}
static lean_object* _init_l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux___redArg___closed__12(void){
_start:
{
lean_object* v___x_1349_; lean_object* v___x_1350_; lean_object* v___x_1351_; lean_object* v___x_1352_; 
v___x_1349_ = l_Lean_Core_instMonadQuotationCoreM;
v___x_1350_ = ((lean_object*)(l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux___redArg___closed__7));
v___x_1351_ = ((lean_object*)(l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux___redArg___closed__11));
v___x_1352_ = l_Lean_instMonadQuotationOfMonadFunctorOfMonadLift___redArg(v___x_1351_, v___x_1350_, v___x_1349_);
return v___x_1352_;
}
}
static lean_object* _init_l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux___redArg___closed__13(void){
_start:
{
lean_object* v___x_1354_; lean_object* v___f_1355_; lean_object* v___f_1356_; lean_object* v___x_1357_; 
v___x_1354_ = lean_obj_once(&l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux___redArg___closed__12, &l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux___redArg___closed__12_once, _init_l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux___redArg___closed__12);
v___f_1355_ = ((lean_object*)(l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux___redArg___closed__6));
v___f_1356_ = ((lean_object*)(l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux___redArg___closed__10));
v___x_1357_ = l_Lean_instMonadQuotationOfMonadFunctorOfMonadLift___redArg(v___f_1356_, v___f_1355_, v___x_1354_);
return v___x_1357_;
}
}
static lean_object* _init_l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux___redArg___closed__15(void){
_start:
{
lean_object* v___x_1359_; lean_object* v___x_1360_; lean_object* v___x_1361_; lean_object* v___x_1362_; lean_object* v___x_1363_; lean_object* v___x_1364_; 
v___x_1359_ = ((lean_object*)(l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux___redArg___closed__14));
v___x_1360_ = lean_unsigned_to_nat(34u);
v___x_1361_ = lean_unsigned_to_nat(217u);
v___x_1362_ = ((lean_object*)(l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux___redArg___lam__7___closed__4));
v___x_1363_ = ((lean_object*)(l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux___redArg___lam__7___closed__3));
v___x_1364_ = l_mkPanicMessageWithDecl(v___x_1363_, v___x_1362_, v___x_1361_, v___x_1360_, v___x_1359_);
return v___x_1364_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux___redArg___lam__4(lean_object* v_declName_1365_, lean_object* v_type_1366_, lean_object* v_value_1367_, uint8_t v___y_1368_, lean_object* v___x_1369_, lean_object* v_toPure_1370_, lean_object* v_us_1371_, uint8_t v___x_1372_, lean_object* v_decl_1373_, lean_object* v_x_1374_, lean_object* v_i_1375_, lean_object* v_xs_1376_, lean_object* v_inst_1377_, lean_object* v_inst_1378_, lean_object* v_inst_1379_, lean_object* v_inst_1380_, lean_object* v_info_1381_, lean_object* v_fixed_1382_, lean_object* v_used_1383_, lean_object* v_body_1384_, lean_object* v_toBind_1385_, lean_object* v_withNewLemmas_1386_, lean_object* v_val_x27_1387_, lean_object* v_val_1388_, uint8_t v___x_1389_, lean_object* v_____r_1390_){
_start:
{
uint8_t v___y_1392_; lean_object* v___y_1393_; uint8_t v___y_1410_; uint8_t v___x_1412_; 
v___x_1412_ = lean_expr_eqv(v_val_1388_, v_val_x27_1387_);
if (v___x_1412_ == 0)
{
v___y_1410_ = v___y_1368_;
goto v___jp_1409_;
}
else
{
v___y_1410_ = v___x_1389_;
goto v___jp_1409_;
}
v___jp_1391_:
{
lean_object* v___x_1394_; lean_object* v___x_1395_; lean_object* v___x_1396_; lean_object* v___f_1397_; lean_object* v___x_1398_; lean_object* v___x_1399_; lean_object* v___x_1400_; lean_object* v___x_1401_; lean_object* v___x_1402_; lean_object* v___x_1403_; lean_object* v___x_1404_; lean_object* v___x_1405_; lean_object* v___x_1406_; lean_object* v___x_1407_; lean_object* v___x_1408_; 
v___x_1394_ = lean_box(v___y_1368_);
v___x_1395_ = lean_box(v___y_1392_);
v___x_1396_ = lean_box(v___x_1372_);
v___f_1397_ = lean_alloc_closure((void*)(l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux___redArg___lam__3___boxed), 11, 10);
lean_closure_set(v___f_1397_, 0, v_declName_1365_);
lean_closure_set(v___f_1397_, 1, v_type_1366_);
lean_closure_set(v___f_1397_, 2, v___y_1393_);
lean_closure_set(v___f_1397_, 3, v_value_1367_);
lean_closure_set(v___f_1397_, 4, v___x_1394_);
lean_closure_set(v___f_1397_, 5, v___x_1369_);
lean_closure_set(v___f_1397_, 6, v___x_1395_);
lean_closure_set(v___f_1397_, 7, v_toPure_1370_);
lean_closure_set(v___f_1397_, 8, v_us_1371_);
lean_closure_set(v___f_1397_, 9, v___x_1396_);
v___x_1398_ = lean_box(0);
v___x_1399_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1399_, 0, v_decl_1373_);
lean_ctor_set(v___x_1399_, 1, v___x_1398_);
v___x_1400_ = lean_unsigned_to_nat(1u);
v___x_1401_ = lean_mk_empty_array_with_capacity(v___x_1400_);
lean_inc_ref(v_x_1374_);
v___x_1402_ = lean_array_push(v___x_1401_, v_x_1374_);
v___x_1403_ = lean_nat_add(v_i_1375_, v___x_1400_);
v___x_1404_ = lean_array_push(v_xs_1376_, v_x_1374_);
lean_inc_ref(v_inst_1379_);
lean_inc_ref(v_inst_1377_);
v___x_1405_ = l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux___redArg(v_inst_1377_, v_inst_1378_, v_inst_1379_, v_inst_1380_, v_info_1381_, v_fixed_1382_, v_used_1383_, v_body_1384_, v___x_1403_, v___x_1404_);
v___x_1406_ = lean_apply_4(v_toBind_1385_, lean_box(0), lean_box(0), v___x_1405_, v___f_1397_);
v___x_1407_ = lean_apply_3(v_withNewLemmas_1386_, lean_box(0), v___x_1402_, v___x_1406_);
v___x_1408_ = l_Lean_Meta_withExistingLocalDecls___redArg(v_inst_1379_, v_inst_1377_, v___x_1399_, v___x_1407_);
return v___x_1408_;
}
v___jp_1409_:
{
if (v___y_1410_ == 0)
{
lean_inc_ref(v_value_1367_);
v___y_1392_ = v___y_1410_;
v___y_1393_ = v_value_1367_;
goto v___jp_1391_;
}
else
{
lean_object* v___x_1411_; 
v___x_1411_ = lean_expr_abstract(v_val_x27_1387_, v_xs_1376_);
v___y_1392_ = v___y_1410_;
v___y_1393_ = v___x_1411_;
goto v___jp_1391_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux___redArg___lam__4___boxed(lean_object** _args){
lean_object* v_declName_1413_ = _args[0];
lean_object* v_type_1414_ = _args[1];
lean_object* v_value_1415_ = _args[2];
lean_object* v___y_1416_ = _args[3];
lean_object* v___x_1417_ = _args[4];
lean_object* v_toPure_1418_ = _args[5];
lean_object* v_us_1419_ = _args[6];
lean_object* v___x_1420_ = _args[7];
lean_object* v_decl_1421_ = _args[8];
lean_object* v_x_1422_ = _args[9];
lean_object* v_i_1423_ = _args[10];
lean_object* v_xs_1424_ = _args[11];
lean_object* v_inst_1425_ = _args[12];
lean_object* v_inst_1426_ = _args[13];
lean_object* v_inst_1427_ = _args[14];
lean_object* v_inst_1428_ = _args[15];
lean_object* v_info_1429_ = _args[16];
lean_object* v_fixed_1430_ = _args[17];
lean_object* v_used_1431_ = _args[18];
lean_object* v_body_1432_ = _args[19];
lean_object* v_toBind_1433_ = _args[20];
lean_object* v_withNewLemmas_1434_ = _args[21];
lean_object* v_val_x27_1435_ = _args[22];
lean_object* v_val_1436_ = _args[23];
lean_object* v___x_1437_ = _args[24];
lean_object* v_____r_1438_ = _args[25];
_start:
{
uint8_t v___y_7958__boxed_1439_; uint8_t v___x_7960__boxed_1440_; uint8_t v___x_7966__boxed_1441_; lean_object* v_res_1442_; 
v___y_7958__boxed_1439_ = lean_unbox(v___y_1416_);
v___x_7960__boxed_1440_ = lean_unbox(v___x_1420_);
v___x_7966__boxed_1441_ = lean_unbox(v___x_1437_);
v_res_1442_ = l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux___redArg___lam__4(v_declName_1413_, v_type_1414_, v_value_1415_, v___y_7958__boxed_1439_, v___x_1417_, v_toPure_1418_, v_us_1419_, v___x_7960__boxed_1440_, v_decl_1421_, v_x_1422_, v_i_1423_, v_xs_1424_, v_inst_1425_, v_inst_1426_, v_inst_1427_, v_inst_1428_, v_info_1429_, v_fixed_1430_, v_used_1431_, v_body_1432_, v_toBind_1433_, v_withNewLemmas_1434_, v_val_x27_1435_, v_val_1436_, v___x_7966__boxed_1441_, v_____r_1438_);
lean_dec_ref(v_val_1436_);
lean_dec_ref(v_val_x27_1435_);
lean_dec(v_i_1423_);
return v_res_1442_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux___redArg___lam__6(lean_object* v_declName_1443_, lean_object* v_type_1444_, lean_object* v_value_1445_, uint8_t v___y_1446_, lean_object* v___x_1447_, lean_object* v_toPure_1448_, lean_object* v_us_1449_, uint8_t v___x_1450_, lean_object* v_decl_1451_, lean_object* v_x_1452_, lean_object* v_i_1453_, lean_object* v_xs_1454_, lean_object* v_inst_1455_, lean_object* v_inst_1456_, lean_object* v_inst_1457_, lean_object* v_inst_1458_, lean_object* v_info_1459_, lean_object* v_fixed_1460_, lean_object* v_used_1461_, lean_object* v_body_1462_, lean_object* v_toBind_1463_, lean_object* v_withNewLemmas_1464_, lean_object* v_val_1465_, uint8_t v___x_1466_, lean_object* v___x_1467_, lean_object* v___x_1468_, lean_object* v_toMonadRef_1469_, lean_object* v___x_1470_, lean_object* v_val_x27_1471_){
_start:
{
lean_object* v___x_1472_; lean_object* v___x_1473_; lean_object* v___x_1474_; lean_object* v___f_1475_; lean_object* v_cls_1476_; lean_object* v___f_1477_; lean_object* v___x_1478_; lean_object* v___x_1479_; 
v___x_1472_ = lean_box(v___y_1446_);
v___x_1473_ = lean_box(v___x_1450_);
v___x_1474_ = lean_box(v___x_1466_);
lean_inc_ref(v_val_1465_);
lean_inc_ref(v_val_x27_1471_);
lean_inc(v_toBind_1463_);
lean_inc(v_inst_1456_);
lean_inc(v_declName_1443_);
v___f_1475_ = lean_alloc_closure((void*)(l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux___redArg___lam__4___boxed), 26, 25);
lean_closure_set(v___f_1475_, 0, v_declName_1443_);
lean_closure_set(v___f_1475_, 1, v_type_1444_);
lean_closure_set(v___f_1475_, 2, v_value_1445_);
lean_closure_set(v___f_1475_, 3, v___x_1472_);
lean_closure_set(v___f_1475_, 4, v___x_1447_);
lean_closure_set(v___f_1475_, 5, v_toPure_1448_);
lean_closure_set(v___f_1475_, 6, v_us_1449_);
lean_closure_set(v___f_1475_, 7, v___x_1473_);
lean_closure_set(v___f_1475_, 8, v_decl_1451_);
lean_closure_set(v___f_1475_, 9, v_x_1452_);
lean_closure_set(v___f_1475_, 10, v_i_1453_);
lean_closure_set(v___f_1475_, 11, v_xs_1454_);
lean_closure_set(v___f_1475_, 12, v_inst_1455_);
lean_closure_set(v___f_1475_, 13, v_inst_1456_);
lean_closure_set(v___f_1475_, 14, v_inst_1457_);
lean_closure_set(v___f_1475_, 15, v_inst_1458_);
lean_closure_set(v___f_1475_, 16, v_info_1459_);
lean_closure_set(v___f_1475_, 17, v_fixed_1460_);
lean_closure_set(v___f_1475_, 18, v_used_1461_);
lean_closure_set(v___f_1475_, 19, v_body_1462_);
lean_closure_set(v___f_1475_, 20, v_toBind_1463_);
lean_closure_set(v___f_1475_, 21, v_withNewLemmas_1464_);
lean_closure_set(v___f_1475_, 22, v_val_x27_1471_);
lean_closure_set(v___f_1475_, 23, v_val_1465_);
lean_closure_set(v___f_1475_, 24, v___x_1474_);
v_cls_1476_ = ((lean_object*)(l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux___redArg___lam__12___closed__4));
v___f_1477_ = lean_alloc_closure((void*)(l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux___redArg___lam__5___boxed), 13, 8);
lean_closure_set(v___f_1477_, 0, v_cls_1476_);
lean_closure_set(v___f_1477_, 1, v_declName_1443_);
lean_closure_set(v___f_1477_, 2, v_val_1465_);
lean_closure_set(v___f_1477_, 3, v_val_x27_1471_);
lean_closure_set(v___f_1477_, 4, v___x_1467_);
lean_closure_set(v___f_1477_, 5, v___x_1468_);
lean_closure_set(v___f_1477_, 6, v_toMonadRef_1469_);
lean_closure_set(v___f_1477_, 7, v___x_1470_);
v___x_1478_ = lean_apply_2(v_inst_1456_, lean_box(0), v___f_1477_);
v___x_1479_ = lean_apply_4(v_toBind_1463_, lean_box(0), lean_box(0), v___x_1478_, v___f_1475_);
return v___x_1479_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux___redArg___lam__6___boxed(lean_object** _args){
lean_object* v_declName_1480_ = _args[0];
lean_object* v_type_1481_ = _args[1];
lean_object* v_value_1482_ = _args[2];
lean_object* v___y_1483_ = _args[3];
lean_object* v___x_1484_ = _args[4];
lean_object* v_toPure_1485_ = _args[5];
lean_object* v_us_1486_ = _args[6];
lean_object* v___x_1487_ = _args[7];
lean_object* v_decl_1488_ = _args[8];
lean_object* v_x_1489_ = _args[9];
lean_object* v_i_1490_ = _args[10];
lean_object* v_xs_1491_ = _args[11];
lean_object* v_inst_1492_ = _args[12];
lean_object* v_inst_1493_ = _args[13];
lean_object* v_inst_1494_ = _args[14];
lean_object* v_inst_1495_ = _args[15];
lean_object* v_info_1496_ = _args[16];
lean_object* v_fixed_1497_ = _args[17];
lean_object* v_used_1498_ = _args[18];
lean_object* v_body_1499_ = _args[19];
lean_object* v_toBind_1500_ = _args[20];
lean_object* v_withNewLemmas_1501_ = _args[21];
lean_object* v_val_1502_ = _args[22];
lean_object* v___x_1503_ = _args[23];
lean_object* v___x_1504_ = _args[24];
lean_object* v___x_1505_ = _args[25];
lean_object* v_toMonadRef_1506_ = _args[26];
lean_object* v___x_1507_ = _args[27];
lean_object* v_val_x27_1508_ = _args[28];
_start:
{
uint8_t v___y_7905__boxed_1509_; uint8_t v___x_7907__boxed_1510_; uint8_t v___x_7913__boxed_1511_; lean_object* v_res_1512_; 
v___y_7905__boxed_1509_ = lean_unbox(v___y_1483_);
v___x_7907__boxed_1510_ = lean_unbox(v___x_1487_);
v___x_7913__boxed_1511_ = lean_unbox(v___x_1503_);
v_res_1512_ = l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux___redArg___lam__6(v_declName_1480_, v_type_1481_, v_value_1482_, v___y_7905__boxed_1509_, v___x_1484_, v_toPure_1485_, v_us_1486_, v___x_7907__boxed_1510_, v_decl_1488_, v_x_1489_, v_i_1490_, v_xs_1491_, v_inst_1492_, v_inst_1493_, v_inst_1494_, v_inst_1495_, v_info_1496_, v_fixed_1497_, v_used_1498_, v_body_1499_, v_toBind_1500_, v_withNewLemmas_1501_, v_val_1502_, v___x_7913__boxed_1511_, v___x_1504_, v___x_1505_, v_toMonadRef_1506_, v___x_1507_, v_val_x27_1508_);
return v_res_1512_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux___redArg___lam__8(lean_object* v_decl_1513_, lean_object* v_declName_1514_, lean_object* v_type_1515_, lean_object* v_value_1516_, uint8_t v___x_1517_, lean_object* v___x_1518_, uint8_t v___x_1519_, lean_object* v_toPure_1520_, lean_object* v_us_1521_, lean_object* v___x_1522_, lean_object* v_x_1523_, lean_object* v_i_1524_, lean_object* v_xs_1525_, lean_object* v_inst_1526_, lean_object* v_inst_1527_, lean_object* v_inst_1528_, lean_object* v_inst_1529_, lean_object* v_info_1530_, lean_object* v_fixed_1531_, lean_object* v_used_1532_, lean_object* v_body_1533_, lean_object* v_toBind_1534_, lean_object* v_withNewLemmas_1535_, lean_object* v_____x_1536_){
_start:
{
lean_object* v_snd_1537_; lean_object* v_fst_1538_; lean_object* v_fst_1539_; lean_object* v_snd_1540_; lean_object* v___x_1542_; uint8_t v_isShared_1543_; uint8_t v_isSharedCheck_1560_; 
v_snd_1537_ = lean_ctor_get(v_____x_1536_, 1);
lean_inc(v_snd_1537_);
v_fst_1538_ = lean_ctor_get(v_____x_1536_, 0);
lean_inc(v_fst_1538_);
lean_dec_ref(v_____x_1536_);
v_fst_1539_ = lean_ctor_get(v_snd_1537_, 0);
v_snd_1540_ = lean_ctor_get(v_snd_1537_, 1);
v_isSharedCheck_1560_ = !lean_is_exclusive(v_snd_1537_);
if (v_isSharedCheck_1560_ == 0)
{
v___x_1542_ = v_snd_1537_;
v_isShared_1543_ = v_isSharedCheck_1560_;
goto v_resetjp_1541_;
}
else
{
lean_inc(v_snd_1540_);
lean_inc(v_fst_1539_);
lean_dec(v_snd_1537_);
v___x_1542_ = lean_box(0);
v_isShared_1543_ = v_isSharedCheck_1560_;
goto v_resetjp_1541_;
}
v_resetjp_1541_:
{
lean_object* v___x_1544_; lean_object* v___x_1546_; 
v___x_1544_ = lean_box(0);
if (v_isShared_1543_ == 0)
{
lean_ctor_set_tag(v___x_1542_, 1);
lean_ctor_set(v___x_1542_, 1, v___x_1544_);
lean_ctor_set(v___x_1542_, 0, v_decl_1513_);
v___x_1546_ = v___x_1542_;
goto v_reusejp_1545_;
}
else
{
lean_object* v_reuseFailAlloc_1559_; 
v_reuseFailAlloc_1559_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1559_, 0, v_decl_1513_);
lean_ctor_set(v_reuseFailAlloc_1559_, 1, v___x_1544_);
v___x_1546_ = v_reuseFailAlloc_1559_;
goto v_reusejp_1545_;
}
v_reusejp_1545_:
{
lean_object* v___x_1547_; lean_object* v___x_1548_; lean_object* v___x_1549_; lean_object* v___f_1550_; lean_object* v___x_1551_; lean_object* v___x_1552_; lean_object* v___x_1553_; lean_object* v___x_1554_; lean_object* v___x_1555_; lean_object* v___x_1556_; lean_object* v___x_1557_; lean_object* v___x_1558_; 
v___x_1547_ = lean_unsigned_to_nat(1u);
v___x_1548_ = lean_box(v___x_1517_);
v___x_1549_ = lean_box(v___x_1519_);
v___f_1550_ = lean_alloc_closure((void*)(l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux___redArg___lam__7___boxed), 14, 13);
lean_closure_set(v___f_1550_, 0, v_declName_1514_);
lean_closure_set(v___f_1550_, 1, v_type_1515_);
lean_closure_set(v___f_1550_, 2, v_fst_1538_);
lean_closure_set(v___f_1550_, 3, v___x_1547_);
lean_closure_set(v___f_1550_, 4, v_value_1516_);
lean_closure_set(v___f_1550_, 5, v___x_1548_);
lean_closure_set(v___f_1550_, 6, v_fst_1539_);
lean_closure_set(v___f_1550_, 7, v___x_1518_);
lean_closure_set(v___f_1550_, 8, v___x_1549_);
lean_closure_set(v___f_1550_, 9, v_toPure_1520_);
lean_closure_set(v___f_1550_, 10, v_us_1521_);
lean_closure_set(v___f_1550_, 11, v_snd_1540_);
lean_closure_set(v___f_1550_, 12, v___x_1522_);
v___x_1551_ = lean_mk_empty_array_with_capacity(v___x_1547_);
lean_inc_ref(v_x_1523_);
v___x_1552_ = lean_array_push(v___x_1551_, v_x_1523_);
v___x_1553_ = lean_nat_add(v_i_1524_, v___x_1547_);
v___x_1554_ = lean_array_push(v_xs_1525_, v_x_1523_);
lean_inc_ref(v_inst_1528_);
lean_inc_ref(v_inst_1526_);
v___x_1555_ = l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux___redArg(v_inst_1526_, v_inst_1527_, v_inst_1528_, v_inst_1529_, v_info_1530_, v_fixed_1531_, v_used_1532_, v_body_1533_, v___x_1553_, v___x_1554_);
v___x_1556_ = lean_apply_4(v_toBind_1534_, lean_box(0), lean_box(0), v___x_1555_, v___f_1550_);
v___x_1557_ = lean_apply_3(v_withNewLemmas_1535_, lean_box(0), v___x_1552_, v___x_1556_);
v___x_1558_ = l_Lean_Meta_withExistingLocalDecls___redArg(v_inst_1528_, v_inst_1526_, v___x_1546_, v___x_1557_);
return v___x_1558_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux___redArg___lam__8___boxed(lean_object** _args){
lean_object* v_decl_1561_ = _args[0];
lean_object* v_declName_1562_ = _args[1];
lean_object* v_type_1563_ = _args[2];
lean_object* v_value_1564_ = _args[3];
lean_object* v___x_1565_ = _args[4];
lean_object* v___x_1566_ = _args[5];
lean_object* v___x_1567_ = _args[6];
lean_object* v_toPure_1568_ = _args[7];
lean_object* v_us_1569_ = _args[8];
lean_object* v___x_1570_ = _args[9];
lean_object* v_x_1571_ = _args[10];
lean_object* v_i_1572_ = _args[11];
lean_object* v_xs_1573_ = _args[12];
lean_object* v_inst_1574_ = _args[13];
lean_object* v_inst_1575_ = _args[14];
lean_object* v_inst_1576_ = _args[15];
lean_object* v_inst_1577_ = _args[16];
lean_object* v_info_1578_ = _args[17];
lean_object* v_fixed_1579_ = _args[18];
lean_object* v_used_1580_ = _args[19];
lean_object* v_body_1581_ = _args[20];
lean_object* v_toBind_1582_ = _args[21];
lean_object* v_withNewLemmas_1583_ = _args[22];
lean_object* v_____x_1584_ = _args[23];
_start:
{
uint8_t v___x_7929__boxed_1585_; uint8_t v___x_7931__boxed_1586_; lean_object* v_res_1587_; 
v___x_7929__boxed_1585_ = lean_unbox(v___x_1565_);
v___x_7931__boxed_1586_ = lean_unbox(v___x_1567_);
v_res_1587_ = l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux___redArg___lam__8(v_decl_1561_, v_declName_1562_, v_type_1563_, v_value_1564_, v___x_7929__boxed_1585_, v___x_1566_, v___x_7931__boxed_1586_, v_toPure_1568_, v_us_1569_, v___x_1570_, v_x_1571_, v_i_1572_, v_xs_1573_, v_inst_1574_, v_inst_1575_, v_inst_1576_, v_inst_1577_, v_info_1578_, v_fixed_1579_, v_used_1580_, v_body_1581_, v_toBind_1582_, v_withNewLemmas_1583_, v_____x_1584_);
lean_dec(v_i_1572_);
return v_res_1587_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux___redArg___lam__14___boxed(lean_object** _args){
lean_object* v___x_1588_ = _args[0];
lean_object* v_declName_1589_ = _args[1];
lean_object* v_type_1590_ = _args[2];
lean_object* v_value_1591_ = _args[3];
lean_object* v_us_1592_ = _args[4];
lean_object* v___x_1593_ = _args[5];
lean_object* v___x_1594_ = _args[6];
lean_object* v_toPure_1595_ = _args[7];
lean_object* v_i_1596_ = _args[8];
lean_object* v_xs_1597_ = _args[9];
lean_object* v_inst_1598_ = _args[10];
lean_object* v_inst_1599_ = _args[11];
lean_object* v_inst_1600_ = _args[12];
lean_object* v_inst_1601_ = _args[13];
lean_object* v_info_1602_ = _args[14];
lean_object* v_fixed_1603_ = _args[15];
lean_object* v_used_1604_ = _args[16];
lean_object* v_body_1605_ = _args[17];
lean_object* v_toBind_1606_ = _args[18];
lean_object* v_____r_1607_ = _args[19];
_start:
{
uint8_t v___x_7888__boxed_1608_; lean_object* v_res_1609_; 
v___x_7888__boxed_1608_ = lean_unbox(v___x_1594_);
v_res_1609_ = l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux___redArg___lam__14(v___x_1588_, v_declName_1589_, v_type_1590_, v_value_1591_, v_us_1592_, v___x_1593_, v___x_7888__boxed_1608_, v_toPure_1595_, v_i_1596_, v_xs_1597_, v_inst_1598_, v_inst_1599_, v_inst_1600_, v_inst_1601_, v_info_1602_, v_fixed_1603_, v_used_1604_, v_body_1605_, v_toBind_1606_, v_____r_1607_);
lean_dec(v_i_1596_);
return v_res_1609_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux___redArg(lean_object* v_inst_1610_, lean_object* v_inst_1611_, lean_object* v_inst_1612_, lean_object* v_inst_1613_, lean_object* v_info_1614_, lean_object* v_fixed_1615_, lean_object* v_used_1616_, lean_object* v_e_1617_, lean_object* v_i_1618_, lean_object* v_xs_1619_){
_start:
{
lean_object* v___x_1620_; lean_object* v_toApplicative_1621_; lean_object* v_toFunctor_1622_; lean_object* v_toSeq_1623_; lean_object* v_toSeqLeft_1624_; lean_object* v_toSeqRight_1625_; lean_object* v___f_1626_; lean_object* v___f_1627_; lean_object* v___f_1628_; lean_object* v___f_1629_; lean_object* v___x_1630_; lean_object* v___f_1631_; lean_object* v___f_1632_; lean_object* v___f_1633_; lean_object* v___x_1634_; lean_object* v___x_1635_; lean_object* v___x_1636_; lean_object* v_toApplicative_1637_; lean_object* v___x_1639_; uint8_t v_isShared_1640_; uint8_t v_isSharedCheck_1738_; 
v___x_1620_ = lean_obj_once(&l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux___redArg___closed__1, &l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux___redArg___closed__1_once, _init_l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux___redArg___closed__1);
v_toApplicative_1621_ = lean_ctor_get(v___x_1620_, 0);
v_toFunctor_1622_ = lean_ctor_get(v_toApplicative_1621_, 0);
v_toSeq_1623_ = lean_ctor_get(v_toApplicative_1621_, 2);
v_toSeqLeft_1624_ = lean_ctor_get(v_toApplicative_1621_, 3);
v_toSeqRight_1625_ = lean_ctor_get(v_toApplicative_1621_, 4);
v___f_1626_ = ((lean_object*)(l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux___redArg___closed__2));
v___f_1627_ = ((lean_object*)(l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux___redArg___closed__3));
lean_inc_ref_n(v_toFunctor_1622_, 2);
v___f_1628_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__0), 6, 1);
lean_closure_set(v___f_1628_, 0, v_toFunctor_1622_);
v___f_1629_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_1629_, 0, v_toFunctor_1622_);
v___x_1630_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1630_, 0, v___f_1628_);
lean_ctor_set(v___x_1630_, 1, v___f_1629_);
lean_inc(v_toSeqRight_1625_);
v___f_1631_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_1631_, 0, v_toSeqRight_1625_);
lean_inc(v_toSeqLeft_1624_);
v___f_1632_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__3), 6, 1);
lean_closure_set(v___f_1632_, 0, v_toSeqLeft_1624_);
lean_inc(v_toSeq_1623_);
v___f_1633_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__4), 6, 1);
lean_closure_set(v___f_1633_, 0, v_toSeq_1623_);
v___x_1634_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_1634_, 0, v___x_1630_);
lean_ctor_set(v___x_1634_, 1, v___f_1626_);
lean_ctor_set(v___x_1634_, 2, v___f_1633_);
lean_ctor_set(v___x_1634_, 3, v___f_1632_);
lean_ctor_set(v___x_1634_, 4, v___f_1631_);
v___x_1635_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1635_, 0, v___x_1634_);
lean_ctor_set(v___x_1635_, 1, v___f_1627_);
v___x_1636_ = l_StateRefT_x27_instMonad___redArg(v___x_1635_);
v_toApplicative_1637_ = lean_ctor_get(v___x_1636_, 0);
v_isSharedCheck_1738_ = !lean_is_exclusive(v___x_1636_);
if (v_isSharedCheck_1738_ == 0)
{
lean_object* v_unused_1739_; 
v_unused_1739_ = lean_ctor_get(v___x_1636_, 1);
lean_dec(v_unused_1739_);
v___x_1639_ = v___x_1636_;
v_isShared_1640_ = v_isSharedCheck_1738_;
goto v_resetjp_1638_;
}
else
{
lean_inc(v_toApplicative_1637_);
lean_dec(v___x_1636_);
v___x_1639_ = lean_box(0);
v_isShared_1640_ = v_isSharedCheck_1738_;
goto v_resetjp_1638_;
}
v_resetjp_1638_:
{
lean_object* v_toFunctor_1641_; lean_object* v_toSeq_1642_; lean_object* v_toSeqLeft_1643_; lean_object* v_toSeqRight_1644_; lean_object* v___x_1646_; uint8_t v_isShared_1647_; uint8_t v_isSharedCheck_1736_; 
v_toFunctor_1641_ = lean_ctor_get(v_toApplicative_1637_, 0);
v_toSeq_1642_ = lean_ctor_get(v_toApplicative_1637_, 2);
v_toSeqLeft_1643_ = lean_ctor_get(v_toApplicative_1637_, 3);
v_toSeqRight_1644_ = lean_ctor_get(v_toApplicative_1637_, 4);
v_isSharedCheck_1736_ = !lean_is_exclusive(v_toApplicative_1637_);
if (v_isSharedCheck_1736_ == 0)
{
lean_object* v_unused_1737_; 
v_unused_1737_ = lean_ctor_get(v_toApplicative_1637_, 1);
lean_dec(v_unused_1737_);
v___x_1646_ = v_toApplicative_1637_;
v_isShared_1647_ = v_isSharedCheck_1736_;
goto v_resetjp_1645_;
}
else
{
lean_inc(v_toSeqRight_1644_);
lean_inc(v_toSeqLeft_1643_);
lean_inc(v_toSeq_1642_);
lean_inc(v_toFunctor_1641_);
lean_dec(v_toApplicative_1637_);
v___x_1646_ = lean_box(0);
v_isShared_1647_ = v_isSharedCheck_1736_;
goto v_resetjp_1645_;
}
v_resetjp_1645_:
{
lean_object* v___f_1648_; lean_object* v___f_1649_; lean_object* v___f_1650_; lean_object* v___f_1651_; lean_object* v___x_1652_; lean_object* v___f_1653_; lean_object* v___f_1654_; lean_object* v___f_1655_; lean_object* v___x_1657_; 
v___f_1648_ = ((lean_object*)(l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux___redArg___closed__4));
v___f_1649_ = ((lean_object*)(l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux___redArg___closed__5));
lean_inc_ref(v_toFunctor_1641_);
v___f_1650_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__0), 6, 1);
lean_closure_set(v___f_1650_, 0, v_toFunctor_1641_);
v___f_1651_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_1651_, 0, v_toFunctor_1641_);
v___x_1652_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1652_, 0, v___f_1650_);
lean_ctor_set(v___x_1652_, 1, v___f_1651_);
v___f_1653_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_1653_, 0, v_toSeqRight_1644_);
v___f_1654_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__3), 6, 1);
lean_closure_set(v___f_1654_, 0, v_toSeqLeft_1643_);
v___f_1655_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__4), 6, 1);
lean_closure_set(v___f_1655_, 0, v_toSeq_1642_);
if (v_isShared_1647_ == 0)
{
lean_ctor_set(v___x_1646_, 4, v___f_1653_);
lean_ctor_set(v___x_1646_, 3, v___f_1654_);
lean_ctor_set(v___x_1646_, 2, v___f_1655_);
lean_ctor_set(v___x_1646_, 1, v___f_1648_);
lean_ctor_set(v___x_1646_, 0, v___x_1652_);
v___x_1657_ = v___x_1646_;
goto v_reusejp_1656_;
}
else
{
lean_object* v_reuseFailAlloc_1735_; 
v_reuseFailAlloc_1735_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1735_, 0, v___x_1652_);
lean_ctor_set(v_reuseFailAlloc_1735_, 1, v___f_1648_);
lean_ctor_set(v_reuseFailAlloc_1735_, 2, v___f_1655_);
lean_ctor_set(v_reuseFailAlloc_1735_, 3, v___f_1654_);
lean_ctor_set(v_reuseFailAlloc_1735_, 4, v___f_1653_);
v___x_1657_ = v_reuseFailAlloc_1735_;
goto v_reusejp_1656_;
}
v_reusejp_1656_:
{
lean_object* v___x_1659_; 
if (v_isShared_1640_ == 0)
{
lean_ctor_set(v___x_1639_, 1, v___f_1649_);
lean_ctor_set(v___x_1639_, 0, v___x_1657_);
v___x_1659_ = v___x_1639_;
goto v_reusejp_1658_;
}
else
{
lean_object* v_reuseFailAlloc_1734_; 
v_reuseFailAlloc_1734_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1734_, 0, v___x_1657_);
lean_ctor_set(v_reuseFailAlloc_1734_, 1, v___f_1649_);
v___x_1659_ = v_reuseFailAlloc_1734_;
goto v_reusejp_1658_;
}
v_reusejp_1658_:
{
lean_object* v___x_1660_; lean_object* v___x_1661_; lean_object* v_toApplicative_1662_; lean_object* v_toMonadRef_1663_; lean_object* v_haveInfo_1664_; lean_object* v_body_1665_; lean_object* v_bodyType_1666_; lean_object* v_level_1667_; lean_object* v_toBind_1668_; lean_object* v_toPure_1669_; lean_object* v___x_1670_; lean_object* v___x_1671_; uint8_t v___x_1672_; 
v___x_1660_ = lean_obj_once(&l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux___redArg___closed__9, &l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux___redArg___closed__9_once, _init_l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux___redArg___closed__9);
v___x_1661_ = lean_obj_once(&l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux___redArg___closed__13, &l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux___redArg___closed__13_once, _init_l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux___redArg___closed__13);
v_toApplicative_1662_ = lean_ctor_get(v_inst_1610_, 0);
v_toMonadRef_1663_ = lean_ctor_get(v___x_1661_, 0);
v_haveInfo_1664_ = lean_ctor_get(v_info_1614_, 0);
v_body_1665_ = lean_ctor_get(v_info_1614_, 3);
v_bodyType_1666_ = lean_ctor_get(v_info_1614_, 4);
v_level_1667_ = lean_ctor_get(v_info_1614_, 5);
v_toBind_1668_ = lean_ctor_get(v_inst_1610_, 1);
lean_inc(v_toBind_1668_);
v_toPure_1669_ = lean_ctor_get(v_toApplicative_1662_, 1);
lean_inc(v_toPure_1669_);
v___x_1670_ = l_Lean_Meta_instAddMessageContextMetaM;
v___x_1671_ = lean_array_get_size(v_haveInfo_1664_);
v___x_1672_ = lean_nat_dec_lt(v_i_1618_, v___x_1671_);
if (v___x_1672_ == 0)
{
lean_object* v___x_1673_; lean_object* v___f_1674_; lean_object* v_cls_1675_; lean_object* v___f_1676_; lean_object* v___x_1677_; lean_object* v___x_1678_; 
lean_inc(v_level_1667_);
lean_inc_ref(v_bodyType_1666_);
lean_inc_ref_n(v_body_1665_, 2);
lean_dec(v_i_1618_);
lean_dec_ref(v_used_1616_);
lean_dec_ref(v_fixed_1615_);
lean_dec_ref(v_info_1614_);
lean_dec_ref(v_inst_1612_);
lean_dec_ref(v_inst_1610_);
v___x_1673_ = lean_box(v___x_1672_);
lean_inc(v_toBind_1668_);
v___f_1674_ = lean_alloc_closure((void*)(l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux___redArg___lam__1___boxed), 10, 9);
lean_closure_set(v___f_1674_, 0, v_inst_1613_);
lean_closure_set(v___f_1674_, 1, v_bodyType_1666_);
lean_closure_set(v___f_1674_, 2, v_xs_1619_);
lean_closure_set(v___f_1674_, 3, v_level_1667_);
lean_closure_set(v___f_1674_, 4, v_e_1617_);
lean_closure_set(v___f_1674_, 5, v___x_1673_);
lean_closure_set(v___f_1674_, 6, v_toPure_1669_);
lean_closure_set(v___f_1674_, 7, v_body_1665_);
lean_closure_set(v___f_1674_, 8, v_toBind_1668_);
v_cls_1675_ = ((lean_object*)(l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux___redArg___lam__12___closed__4));
lean_inc_ref(v_toMonadRef_1663_);
v___f_1676_ = lean_alloc_closure((void*)(l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux___redArg___lam__2___boxed), 11, 6);
lean_closure_set(v___f_1676_, 0, v_cls_1675_);
lean_closure_set(v___f_1676_, 1, v_body_1665_);
lean_closure_set(v___f_1676_, 2, v___x_1659_);
lean_closure_set(v___f_1676_, 3, v___x_1660_);
lean_closure_set(v___f_1676_, 4, v_toMonadRef_1663_);
lean_closure_set(v___f_1676_, 5, v___x_1670_);
v___x_1677_ = lean_apply_2(v_inst_1611_, lean_box(0), v___f_1676_);
v___x_1678_ = lean_apply_4(v_toBind_1668_, lean_box(0), lean_box(0), v___x_1677_, v___f_1674_);
return v___x_1678_;
}
else
{
lean_object* v___x_1679_; lean_object* v___x_1680_; 
v___x_1679_ = l_Lean_Meta_instInhabitedSimpHaveResult_default;
lean_inc_ref(v_inst_1610_);
v___x_1680_ = l_instInhabitedOfMonad___redArg(v_inst_1610_, v___x_1679_);
if (lean_ptr_tag(v_e_1617_) == 8)
{
uint8_t v_nondep_1684_; 
v_nondep_1684_ = lean_ctor_get_uint8(v_e_1617_, sizeof(void*)*4 + 8);
if (v_nondep_1684_ == 1)
{
lean_object* v_declName_1685_; lean_object* v_type_1686_; lean_object* v_value_1687_; lean_object* v_body_1688_; lean_object* v_hinfo_1689_; lean_object* v_decl_1690_; lean_object* v_level_1691_; lean_object* v_x_1692_; lean_object* v_val_1693_; lean_object* v___x_1694_; lean_object* v___x_1695_; lean_object* v_us_1696_; uint8_t v___y_1698_; uint8_t v___y_1699_; lean_object* v___x_1724_; uint8_t v___x_1725_; 
v_declName_1685_ = lean_ctor_get(v_e_1617_, 0);
lean_inc(v_declName_1685_);
v_type_1686_ = lean_ctor_get(v_e_1617_, 1);
lean_inc_ref(v_type_1686_);
v_value_1687_ = lean_ctor_get(v_e_1617_, 2);
lean_inc_ref(v_value_1687_);
v_body_1688_ = lean_ctor_get(v_e_1617_, 3);
lean_inc_ref(v_body_1688_);
lean_dec_ref_known(v_e_1617_, 4);
v_hinfo_1689_ = lean_array_fget_borrowed(v_haveInfo_1664_, v_i_1618_);
v_decl_1690_ = lean_ctor_get(v_hinfo_1689_, 2);
v_level_1691_ = lean_ctor_get(v_hinfo_1689_, 3);
lean_inc_ref(v_decl_1690_);
v_x_1692_ = l_Lean_LocalDecl_toExpr(v_decl_1690_);
v_val_1693_ = l_Lean_LocalDecl_value(v_decl_1690_, v___x_1672_);
v___x_1694_ = lean_box(0);
lean_inc(v_level_1667_);
v___x_1695_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1695_, 0, v_level_1667_);
lean_ctor_set(v___x_1695_, 1, v___x_1694_);
lean_inc_ref(v___x_1695_);
lean_inc(v_level_1691_);
v_us_1696_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_us_1696_, 0, v_level_1691_);
lean_ctor_set(v_us_1696_, 1, v___x_1695_);
v___x_1724_ = lean_array_get_size(v_used_1616_);
v___x_1725_ = lean_nat_dec_lt(v_i_1618_, v___x_1724_);
if (v___x_1725_ == 0)
{
lean_inc_ref(v_decl_1690_);
goto v___jp_1708_;
}
else
{
lean_object* v___x_1726_; uint8_t v___x_1727_; 
v___x_1726_ = lean_array_fget_borrowed(v_used_1616_, v_i_1618_);
v___x_1727_ = lean_unbox(v___x_1726_);
if (v___x_1727_ == 0)
{
lean_object* v___x_1728_; lean_object* v___f_1729_; lean_object* v_cls_1730_; lean_object* v___f_1731_; lean_object* v___x_1732_; lean_object* v___x_1733_; 
lean_dec_ref(v_x_1692_);
lean_dec(v___x_1680_);
v___x_1728_ = lean_box(v___x_1672_);
lean_inc(v_toBind_1668_);
lean_inc(v_inst_1611_);
lean_inc(v_declName_1685_);
v___f_1729_ = lean_alloc_closure((void*)(l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux___redArg___lam__14___boxed), 20, 19);
lean_closure_set(v___f_1729_, 0, v___x_1694_);
lean_closure_set(v___f_1729_, 1, v_declName_1685_);
lean_closure_set(v___f_1729_, 2, v_type_1686_);
lean_closure_set(v___f_1729_, 3, v_value_1687_);
lean_closure_set(v___f_1729_, 4, v_us_1696_);
lean_closure_set(v___f_1729_, 5, v___x_1695_);
lean_closure_set(v___f_1729_, 6, v___x_1728_);
lean_closure_set(v___f_1729_, 7, v_toPure_1669_);
lean_closure_set(v___f_1729_, 8, v_i_1618_);
lean_closure_set(v___f_1729_, 9, v_xs_1619_);
lean_closure_set(v___f_1729_, 10, v_inst_1610_);
lean_closure_set(v___f_1729_, 11, v_inst_1611_);
lean_closure_set(v___f_1729_, 12, v_inst_1612_);
lean_closure_set(v___f_1729_, 13, v_inst_1613_);
lean_closure_set(v___f_1729_, 14, v_info_1614_);
lean_closure_set(v___f_1729_, 15, v_fixed_1615_);
lean_closure_set(v___f_1729_, 16, v_used_1616_);
lean_closure_set(v___f_1729_, 17, v_body_1688_);
lean_closure_set(v___f_1729_, 18, v_toBind_1668_);
v_cls_1730_ = ((lean_object*)(l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux___redArg___lam__12___closed__4));
lean_inc_ref(v_toMonadRef_1663_);
v___f_1731_ = lean_alloc_closure((void*)(l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux___redArg___lam__15___boxed), 12, 7);
lean_closure_set(v___f_1731_, 0, v_cls_1730_);
lean_closure_set(v___f_1731_, 1, v_declName_1685_);
lean_closure_set(v___f_1731_, 2, v_val_1693_);
lean_closure_set(v___f_1731_, 3, v___x_1659_);
lean_closure_set(v___f_1731_, 4, v___x_1660_);
lean_closure_set(v___f_1731_, 5, v_toMonadRef_1663_);
lean_closure_set(v___f_1731_, 6, v___x_1670_);
v___x_1732_ = lean_apply_2(v_inst_1611_, lean_box(0), v___f_1731_);
v___x_1733_ = lean_apply_4(v_toBind_1668_, lean_box(0), lean_box(0), v___x_1732_, v___f_1729_);
return v___x_1733_;
}
else
{
lean_inc_ref(v_decl_1690_);
goto v___jp_1708_;
}
}
v___jp_1697_:
{
lean_object* v_withNewLemmas_1700_; lean_object* v_dsimp_1701_; lean_object* v___x_1702_; lean_object* v___x_1703_; lean_object* v___x_1704_; lean_object* v___f_1705_; lean_object* v___x_1706_; lean_object* v___x_1707_; 
v_withNewLemmas_1700_ = lean_ctor_get(v_inst_1613_, 0);
lean_inc(v_withNewLemmas_1700_);
v_dsimp_1701_ = lean_ctor_get(v_inst_1613_, 1);
lean_inc(v_dsimp_1701_);
v___x_1702_ = lean_box(v___y_1699_);
v___x_1703_ = lean_box(v___x_1672_);
v___x_1704_ = lean_box(v___y_1698_);
lean_inc_ref(v_toMonadRef_1663_);
lean_inc_ref(v_val_1693_);
lean_inc(v_toBind_1668_);
v___f_1705_ = lean_alloc_closure((void*)(l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux___redArg___lam__6___boxed), 29, 28);
lean_closure_set(v___f_1705_, 0, v_declName_1685_);
lean_closure_set(v___f_1705_, 1, v_type_1686_);
lean_closure_set(v___f_1705_, 2, v_value_1687_);
lean_closure_set(v___f_1705_, 3, v___x_1702_);
lean_closure_set(v___f_1705_, 4, v___x_1695_);
lean_closure_set(v___f_1705_, 5, v_toPure_1669_);
lean_closure_set(v___f_1705_, 6, v_us_1696_);
lean_closure_set(v___f_1705_, 7, v___x_1703_);
lean_closure_set(v___f_1705_, 8, v_decl_1690_);
lean_closure_set(v___f_1705_, 9, v_x_1692_);
lean_closure_set(v___f_1705_, 10, v_i_1618_);
lean_closure_set(v___f_1705_, 11, v_xs_1619_);
lean_closure_set(v___f_1705_, 12, v_inst_1610_);
lean_closure_set(v___f_1705_, 13, v_inst_1611_);
lean_closure_set(v___f_1705_, 14, v_inst_1612_);
lean_closure_set(v___f_1705_, 15, v_inst_1613_);
lean_closure_set(v___f_1705_, 16, v_info_1614_);
lean_closure_set(v___f_1705_, 17, v_fixed_1615_);
lean_closure_set(v___f_1705_, 18, v_used_1616_);
lean_closure_set(v___f_1705_, 19, v_body_1688_);
lean_closure_set(v___f_1705_, 20, v_toBind_1668_);
lean_closure_set(v___f_1705_, 21, v_withNewLemmas_1700_);
lean_closure_set(v___f_1705_, 22, v_val_1693_);
lean_closure_set(v___f_1705_, 23, v___x_1704_);
lean_closure_set(v___f_1705_, 24, v___x_1659_);
lean_closure_set(v___f_1705_, 25, v___x_1660_);
lean_closure_set(v___f_1705_, 26, v_toMonadRef_1663_);
lean_closure_set(v___f_1705_, 27, v___x_1670_);
v___x_1706_ = lean_apply_1(v_dsimp_1701_, v_val_1693_);
v___x_1707_ = lean_apply_4(v_toBind_1668_, lean_box(0), lean_box(0), v___x_1706_, v___f_1705_);
return v___x_1707_;
}
v___jp_1708_:
{
uint8_t v___x_1709_; lean_object* v___x_1710_; uint8_t v___x_1711_; 
v___x_1709_ = 0;
v___x_1710_ = lean_array_get_size(v_fixed_1615_);
v___x_1711_ = lean_nat_dec_lt(v_i_1618_, v___x_1710_);
if (v___x_1711_ == 0)
{
lean_dec(v___x_1680_);
v___y_1698_ = v___x_1709_;
v___y_1699_ = v___x_1672_;
goto v___jp_1697_;
}
else
{
lean_object* v___x_1712_; uint8_t v___x_1713_; 
v___x_1712_ = lean_array_fget_borrowed(v_fixed_1615_, v_i_1618_);
v___x_1713_ = lean_unbox(v___x_1712_);
if (v___x_1713_ == 0)
{
lean_object* v_withNewLemmas_1714_; lean_object* v_simp_1715_; lean_object* v___x_1716_; lean_object* v___f_1717_; lean_object* v___f_1718_; lean_object* v___x_1719_; lean_object* v___f_1720_; lean_object* v___x_1721_; lean_object* v___x_1722_; 
lean_inc_n(v___x_1712_, 2);
lean_inc(v_level_1691_);
v_withNewLemmas_1714_ = lean_ctor_get(v_inst_1613_, 0);
lean_inc(v_withNewLemmas_1714_);
v_simp_1715_ = lean_ctor_get(v_inst_1613_, 2);
lean_inc(v_simp_1715_);
v___x_1716_ = lean_box(v___x_1672_);
lean_inc_n(v_toBind_1668_, 2);
lean_inc(v_inst_1611_);
lean_inc_ref(v_xs_1619_);
lean_inc(v_toPure_1669_);
lean_inc_ref(v_value_1687_);
lean_inc_ref(v_type_1686_);
lean_inc(v_declName_1685_);
v___f_1717_ = lean_alloc_closure((void*)(l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux___redArg___lam__8___boxed), 24, 23);
lean_closure_set(v___f_1717_, 0, v_decl_1690_);
lean_closure_set(v___f_1717_, 1, v_declName_1685_);
lean_closure_set(v___f_1717_, 2, v_type_1686_);
lean_closure_set(v___f_1717_, 3, v_value_1687_);
lean_closure_set(v___f_1717_, 4, v___x_1716_);
lean_closure_set(v___f_1717_, 5, v___x_1695_);
lean_closure_set(v___f_1717_, 6, v___x_1712_);
lean_closure_set(v___f_1717_, 7, v_toPure_1669_);
lean_closure_set(v___f_1717_, 8, v_us_1696_);
lean_closure_set(v___f_1717_, 9, v___x_1680_);
lean_closure_set(v___f_1717_, 10, v_x_1692_);
lean_closure_set(v___f_1717_, 11, v_i_1618_);
lean_closure_set(v___f_1717_, 12, v_xs_1619_);
lean_closure_set(v___f_1717_, 13, v_inst_1610_);
lean_closure_set(v___f_1717_, 14, v_inst_1611_);
lean_closure_set(v___f_1717_, 15, v_inst_1612_);
lean_closure_set(v___f_1717_, 16, v_inst_1613_);
lean_closure_set(v___f_1717_, 17, v_info_1614_);
lean_closure_set(v___f_1717_, 18, v_fixed_1615_);
lean_closure_set(v___f_1717_, 19, v_used_1616_);
lean_closure_set(v___f_1717_, 20, v_body_1688_);
lean_closure_set(v___f_1717_, 21, v_toBind_1668_);
lean_closure_set(v___f_1717_, 22, v_withNewLemmas_1714_);
v___f_1718_ = lean_alloc_closure((void*)(l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux___redArg___lam__9), 2, 1);
lean_closure_set(v___f_1718_, 0, v___f_1717_);
v___x_1719_ = lean_box(v___x_1672_);
lean_inc_ref(v_toMonadRef_1663_);
lean_inc_ref(v_val_1693_);
lean_inc_ref(v___f_1718_);
v___f_1720_ = lean_alloc_closure((void*)(l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux___redArg___lam__12___boxed), 19, 18);
lean_closure_set(v___f_1720_, 0, v_level_1691_);
lean_closure_set(v___f_1720_, 1, v___x_1694_);
lean_closure_set(v___f_1720_, 2, v_type_1686_);
lean_closure_set(v___f_1720_, 3, v_value_1687_);
lean_closure_set(v___f_1720_, 4, v___x_1712_);
lean_closure_set(v___f_1720_, 5, v_toPure_1669_);
lean_closure_set(v___f_1720_, 6, v_toBind_1668_);
lean_closure_set(v___f_1720_, 7, v___f_1718_);
lean_closure_set(v___f_1720_, 8, v_xs_1619_);
lean_closure_set(v___f_1720_, 9, v___x_1719_);
lean_closure_set(v___f_1720_, 10, v___f_1718_);
lean_closure_set(v___f_1720_, 11, v_declName_1685_);
lean_closure_set(v___f_1720_, 12, v_val_1693_);
lean_closure_set(v___f_1720_, 13, v___x_1659_);
lean_closure_set(v___f_1720_, 14, v___x_1660_);
lean_closure_set(v___f_1720_, 15, v_toMonadRef_1663_);
lean_closure_set(v___f_1720_, 16, v___x_1670_);
lean_closure_set(v___f_1720_, 17, v_inst_1611_);
v___x_1721_ = lean_apply_1(v_simp_1715_, v_val_1693_);
v___x_1722_ = lean_apply_4(v_toBind_1668_, lean_box(0), lean_box(0), v___x_1721_, v___f_1720_);
return v___x_1722_;
}
else
{
uint8_t v___x_1723_; 
lean_dec(v___x_1680_);
v___x_1723_ = lean_unbox(v___x_1712_);
v___y_1698_ = v___x_1709_;
v___y_1699_ = v___x_1723_;
goto v___jp_1697_;
}
}
}
}
else
{
lean_dec_ref_known(v_e_1617_, 4);
lean_dec(v_toPure_1669_);
lean_dec(v_toBind_1668_);
lean_dec_ref(v___x_1659_);
lean_dec_ref(v_xs_1619_);
lean_dec(v_i_1618_);
lean_dec_ref(v_used_1616_);
lean_dec_ref(v_fixed_1615_);
lean_dec_ref(v_info_1614_);
lean_dec_ref(v_inst_1613_);
lean_dec_ref(v_inst_1612_);
lean_dec(v_inst_1611_);
lean_dec_ref(v_inst_1610_);
goto v___jp_1681_;
}
}
else
{
lean_dec(v_toPure_1669_);
lean_dec(v_toBind_1668_);
lean_dec_ref(v___x_1659_);
lean_dec_ref(v_xs_1619_);
lean_dec(v_i_1618_);
lean_dec_ref(v_e_1617_);
lean_dec_ref(v_used_1616_);
lean_dec_ref(v_fixed_1615_);
lean_dec_ref(v_info_1614_);
lean_dec_ref(v_inst_1613_);
lean_dec_ref(v_inst_1612_);
lean_dec(v_inst_1611_);
lean_dec_ref(v_inst_1610_);
goto v___jp_1681_;
}
v___jp_1681_:
{
lean_object* v___x_1682_; lean_object* v___x_1683_; 
v___x_1682_ = lean_obj_once(&l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux___redArg___closed__15, &l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux___redArg___closed__15_once, _init_l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux___redArg___closed__15);
v___x_1683_ = l_panic___redArg(v___x_1680_, v___x_1682_);
lean_dec(v___x_1680_);
return v___x_1683_;
}
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux___redArg___lam__14(lean_object* v___x_1740_, lean_object* v_declName_1741_, lean_object* v_type_1742_, lean_object* v_value_1743_, lean_object* v_us_1744_, lean_object* v___x_1745_, uint8_t v___x_1746_, lean_object* v_toPure_1747_, lean_object* v_i_1748_, lean_object* v_xs_1749_, lean_object* v_inst_1750_, lean_object* v_inst_1751_, lean_object* v_inst_1752_, lean_object* v_inst_1753_, lean_object* v_info_1754_, lean_object* v_fixed_1755_, lean_object* v_used_1756_, lean_object* v_body_1757_, lean_object* v_toBind_1758_, lean_object* v_____r_1759_){
_start:
{
lean_object* v___x_1760_; lean_object* v_x_1761_; lean_object* v___x_1762_; lean_object* v___x_1763_; lean_object* v___f_1764_; lean_object* v___x_1765_; lean_object* v___x_1766_; lean_object* v___x_1767_; lean_object* v___x_1768_; 
v___x_1760_ = ((lean_object*)(l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux___redArg___lam__14___closed__1));
v_x_1761_ = l_Lean_mkConst(v___x_1760_, v___x_1740_);
v___x_1762_ = lean_unsigned_to_nat(1u);
v___x_1763_ = lean_box(v___x_1746_);
v___f_1764_ = lean_alloc_closure((void*)(l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux___redArg___lam__13___boxed), 9, 8);
lean_closure_set(v___f_1764_, 0, v___x_1762_);
lean_closure_set(v___f_1764_, 1, v_declName_1741_);
lean_closure_set(v___f_1764_, 2, v_type_1742_);
lean_closure_set(v___f_1764_, 3, v_value_1743_);
lean_closure_set(v___f_1764_, 4, v_us_1744_);
lean_closure_set(v___f_1764_, 5, v___x_1745_);
lean_closure_set(v___f_1764_, 6, v___x_1763_);
lean_closure_set(v___f_1764_, 7, v_toPure_1747_);
v___x_1765_ = lean_nat_add(v_i_1748_, v___x_1762_);
v___x_1766_ = lean_array_push(v_xs_1749_, v_x_1761_);
v___x_1767_ = l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux___redArg(v_inst_1750_, v_inst_1751_, v_inst_1752_, v_inst_1753_, v_info_1754_, v_fixed_1755_, v_used_1756_, v_body_1757_, v___x_1765_, v___x_1766_);
v___x_1768_ = lean_apply_4(v_toBind_1758_, lean_box(0), lean_box(0), v___x_1767_, v___f_1764_);
return v___x_1768_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux(lean_object* v_m_1769_, lean_object* v_inst_1770_, lean_object* v_inst_1771_, lean_object* v_inst_1772_, lean_object* v_inst_1773_, lean_object* v_info_1774_, lean_object* v_fixed_1775_, lean_object* v_used_1776_, lean_object* v_e_1777_, lean_object* v_i_1778_, lean_object* v_xs_1779_){
_start:
{
lean_object* v___x_1780_; 
v___x_1780_ = l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux___redArg(v_inst_1770_, v_inst_1771_, v_inst_1772_, v_inst_1773_, v_info_1774_, v_fixed_1775_, v_used_1776_, v_e_1777_, v_i_1778_, v_xs_1779_);
return v___x_1780_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_ZetaUnusedMode_ctorIdx___impl(uint8_t v_x_1781_){
_start:
{
lean_object* v___x_1782_; lean_object* v___x_1783_; 
v___x_1782_ = lean_box(v_x_1781_);
v___x_1783_ = lean_obj_tag_nat(v___x_1782_);
lean_dec(v___x_1782_);
return v___x_1783_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_ZetaUnusedMode_ctorIdx___impl___boxed(lean_object* v_x_1784_){
_start:
{
uint8_t v_x_4__boxed_1785_; lean_object* v_res_1786_; 
v_x_4__boxed_1785_ = lean_unbox(v_x_1784_);
v_res_1786_ = l_Lean_Meta_ZetaUnusedMode_ctorIdx___impl(v_x_4__boxed_1785_);
return v_res_1786_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_ZetaUnusedMode_ctorElim___redArg(lean_object* v_k_1787_){
_start:
{
lean_inc(v_k_1787_);
return v_k_1787_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_ZetaUnusedMode_ctorElim___redArg___boxed(lean_object* v_k_1788_){
_start:
{
lean_object* v_res_1789_; 
v_res_1789_ = l_Lean_Meta_ZetaUnusedMode_ctorElim___redArg(v_k_1788_);
lean_dec(v_k_1788_);
return v_res_1789_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_ZetaUnusedMode_ctorElim(lean_object* v_motive_1790_, lean_object* v_ctorIdx_1791_, uint8_t v_t_1792_, lean_object* v_h_1793_, lean_object* v_k_1794_){
_start:
{
lean_inc(v_k_1794_);
return v_k_1794_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_ZetaUnusedMode_ctorElim___boxed(lean_object* v_motive_1795_, lean_object* v_ctorIdx_1796_, lean_object* v_t_1797_, lean_object* v_h_1798_, lean_object* v_k_1799_){
_start:
{
uint8_t v_t_boxed_1800_; lean_object* v_res_1801_; 
v_t_boxed_1800_ = lean_unbox(v_t_1797_);
v_res_1801_ = l_Lean_Meta_ZetaUnusedMode_ctorElim(v_motive_1795_, v_ctorIdx_1796_, v_t_boxed_1800_, v_h_1798_, v_k_1799_);
lean_dec(v_k_1799_);
lean_dec(v_ctorIdx_1796_);
return v_res_1801_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_ZetaUnusedMode_no_elim___redArg(lean_object* v_no_1802_){
_start:
{
lean_inc(v_no_1802_);
return v_no_1802_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_ZetaUnusedMode_no_elim___redArg___boxed(lean_object* v_no_1803_){
_start:
{
lean_object* v_res_1804_; 
v_res_1804_ = l_Lean_Meta_ZetaUnusedMode_no_elim___redArg(v_no_1803_);
lean_dec(v_no_1803_);
return v_res_1804_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_ZetaUnusedMode_no_elim(lean_object* v_motive_1805_, uint8_t v_t_1806_, lean_object* v_h_1807_, lean_object* v_no_1808_){
_start:
{
lean_inc(v_no_1808_);
return v_no_1808_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_ZetaUnusedMode_no_elim___boxed(lean_object* v_motive_1809_, lean_object* v_t_1810_, lean_object* v_h_1811_, lean_object* v_no_1812_){
_start:
{
uint8_t v_t_boxed_1813_; lean_object* v_res_1814_; 
v_t_boxed_1813_ = lean_unbox(v_t_1810_);
v_res_1814_ = l_Lean_Meta_ZetaUnusedMode_no_elim(v_motive_1809_, v_t_boxed_1813_, v_h_1811_, v_no_1812_);
lean_dec(v_no_1812_);
return v_res_1814_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_ZetaUnusedMode_singlePass_elim___redArg(lean_object* v_singlePass_1815_){
_start:
{
lean_inc(v_singlePass_1815_);
return v_singlePass_1815_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_ZetaUnusedMode_singlePass_elim___redArg___boxed(lean_object* v_singlePass_1816_){
_start:
{
lean_object* v_res_1817_; 
v_res_1817_ = l_Lean_Meta_ZetaUnusedMode_singlePass_elim___redArg(v_singlePass_1816_);
lean_dec(v_singlePass_1816_);
return v_res_1817_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_ZetaUnusedMode_singlePass_elim(lean_object* v_motive_1818_, uint8_t v_t_1819_, lean_object* v_h_1820_, lean_object* v_singlePass_1821_){
_start:
{
lean_inc(v_singlePass_1821_);
return v_singlePass_1821_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_ZetaUnusedMode_singlePass_elim___boxed(lean_object* v_motive_1822_, lean_object* v_t_1823_, lean_object* v_h_1824_, lean_object* v_singlePass_1825_){
_start:
{
uint8_t v_t_boxed_1826_; lean_object* v_res_1827_; 
v_t_boxed_1826_ = lean_unbox(v_t_1823_);
v_res_1827_ = l_Lean_Meta_ZetaUnusedMode_singlePass_elim(v_motive_1822_, v_t_boxed_1826_, v_h_1824_, v_singlePass_1825_);
lean_dec(v_singlePass_1825_);
return v_res_1827_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_ZetaUnusedMode_twoPasses_elim___redArg(lean_object* v_twoPasses_1828_){
_start:
{
lean_inc(v_twoPasses_1828_);
return v_twoPasses_1828_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_ZetaUnusedMode_twoPasses_elim___redArg___boxed(lean_object* v_twoPasses_1829_){
_start:
{
lean_object* v_res_1830_; 
v_res_1830_ = l_Lean_Meta_ZetaUnusedMode_twoPasses_elim___redArg(v_twoPasses_1829_);
lean_dec(v_twoPasses_1829_);
return v_res_1830_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_ZetaUnusedMode_twoPasses_elim(lean_object* v_motive_1831_, uint8_t v_t_1832_, lean_object* v_h_1833_, lean_object* v_twoPasses_1834_){
_start:
{
lean_inc(v_twoPasses_1834_);
return v_twoPasses_1834_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_ZetaUnusedMode_twoPasses_elim___boxed(lean_object* v_motive_1835_, lean_object* v_t_1836_, lean_object* v_h_1837_, lean_object* v_twoPasses_1838_){
_start:
{
uint8_t v_t_boxed_1839_; lean_object* v_res_1840_; 
v_t_boxed_1839_ = lean_unbox(v_t_1836_);
v_res_1840_ = l_Lean_Meta_ZetaUnusedMode_twoPasses_elim(v_motive_1835_, v_t_boxed_1839_, v_h_1837_, v_twoPasses_1838_);
lean_dec(v_twoPasses_1838_);
return v_res_1840_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_letTelescope___at___00Lean_Meta_zetaUnused_spec__1___redArg___lam__0(lean_object* v_k_1841_, lean_object* v_b_1842_, lean_object* v_c_1843_, lean_object* v___y_1844_, lean_object* v___y_1845_, lean_object* v___y_1846_, lean_object* v___y_1847_){
_start:
{
lean_object* v___x_1849_; 
lean_inc(v___y_1847_);
lean_inc_ref(v___y_1846_);
lean_inc(v___y_1845_);
lean_inc_ref(v___y_1844_);
v___x_1849_ = lean_apply_7(v_k_1841_, v_b_1842_, v_c_1843_, v___y_1844_, v___y_1845_, v___y_1846_, v___y_1847_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_1849_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_1849_);
lean_dec_ref(v___x_1849_);
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_letTelescope___at___00Lean_Meta_zetaUnused_spec__1___redArg___lam__0___boxed(lean_object* v_k_1850_, lean_object* v_b_1851_, lean_object* v_c_1852_, lean_object* v___y_1853_, lean_object* v___y_1854_, lean_object* v___y_1855_, lean_object* v___y_1856_, lean_object* v___y_1857_){
_start:
{
lean_object* v_res_1858_; 
{
struct lean_results_1 _res = l_Lean_Meta_letTelescope___at___00Lean_Meta_zetaUnused_spec__1___redArg___lam__0(v_k_1850_, v_b_1851_, v_c_1852_, v___y_1853_, v___y_1854_, v___y_1855_, v___y_1856_);
v_res_1858_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1858_, 0, _res.v0);
}
lean_dec(v___y_1856_);
lean_dec_ref(v___y_1855_);
lean_dec(v___y_1854_);
lean_dec_ref(v___y_1853_);
return v_res_1858_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_letTelescope___at___00Lean_Meta_zetaUnused_spec__1___redArg(lean_object* v_e_1859_, lean_object* v_k_1860_, uint8_t v_cleanupAnnotations_1861_, uint8_t v_preserveNondepLet_1862_, uint8_t v_nondepLetOnly_1863_, lean_object* v___y_1864_, lean_object* v___y_1865_, lean_object* v___y_1866_, lean_object* v___y_1867_){
_start:
{
lean_object* v___f_1869_; uint8_t v___x_1870_; uint8_t v___x_1871_; lean_object* v___x_1872_; lean_object* v___y_1873_; uint8_t v___y_1874_; 
v___f_1869_ = lean_alloc_closure((void*)(l_Lean_Meta_letTelescope___at___00Lean_Meta_zetaUnused_spec__1___redArg___lam__0___boxed), 8, 1);
lean_closure_set(v___f_1869_, 0, v_k_1860_);
v___x_1870_ = 0;
v___x_1871_ = 1;
v___x_1872_ = lean_box(0);
{
struct lean_results_1 _res = l___private_Lean_Meta_Basic_0__Lean_Meta_lambdaTelescopeImp(lean_box(0), v_e_1859_, v___x_1870_, v___x_1871_, v_preserveNondepLet_1862_, v_nondepLetOnly_1863_, v___x_1872_, v___f_1869_, v_cleanupAnnotations_1861_, v___y_1864_, v___y_1865_, v___y_1866_, v___y_1867_);
v___y_1873_ = _res.v0;
v___y_1874_ = _res.v1;
}
if (v___y_1874_ == 0)
{
uint8_t v_tag_1875_; 
v_tag_1875_ = 0;
struct lean_results_1 _res = {v___y_1873_, v_tag_1875_};
return _res;
}
else
{
uint8_t v_tag_1876_; 
v_tag_1876_ = 1;
struct lean_results_1 _res = {v___y_1873_, v_tag_1876_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_letTelescope___at___00Lean_Meta_zetaUnused_spec__1___redArg___boxed(lean_object* v_e_1877_, lean_object* v_k_1878_, lean_object* v_cleanupAnnotations_1879_, lean_object* v_preserveNondepLet_1880_, lean_object* v_nondepLetOnly_1881_, lean_object* v___y_1882_, lean_object* v___y_1883_, lean_object* v___y_1884_, lean_object* v___y_1885_, lean_object* v___y_1886_){
_start:
{
uint8_t v_cleanupAnnotations_boxed_1887_; uint8_t v_preserveNondepLet_boxed_1888_; uint8_t v_nondepLetOnly_boxed_1889_; lean_object* v_res_1890_; 
v_cleanupAnnotations_boxed_1887_ = lean_unbox(v_cleanupAnnotations_1879_);
v_preserveNondepLet_boxed_1888_ = lean_unbox(v_preserveNondepLet_1880_);
v_nondepLetOnly_boxed_1889_ = lean_unbox(v_nondepLetOnly_1881_);
{
struct lean_results_1 _res = l_Lean_Meta_letTelescope___at___00Lean_Meta_zetaUnused_spec__1___redArg(v_e_1877_, v_k_1878_, v_cleanupAnnotations_boxed_1887_, v_preserveNondepLet_boxed_1888_, v_nondepLetOnly_boxed_1889_, v___y_1882_, v___y_1883_, v___y_1884_, v___y_1885_);
v_res_1890_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1890_, 0, _res.v0);
}
lean_dec(v___y_1885_);
lean_dec_ref(v___y_1884_);
lean_dec(v___y_1883_);
lean_dec_ref(v___y_1882_);
return v_res_1890_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_letTelescope___at___00Lean_Meta_zetaUnused_spec__1(lean_object* v_00_u03b1_1891_, lean_object* v_e_1892_, lean_object* v_k_1893_, uint8_t v_cleanupAnnotations_1894_, uint8_t v_preserveNondepLet_1895_, uint8_t v_nondepLetOnly_1896_, lean_object* v___y_1897_, lean_object* v___y_1898_, lean_object* v___y_1899_, lean_object* v___y_1900_){
_start:
{
return l_Lean_Meta_letTelescope___at___00Lean_Meta_zetaUnused_spec__1___redArg(v_e_1892_, v_k_1893_, v_cleanupAnnotations_1894_, v_preserveNondepLet_1895_, v_nondepLetOnly_1896_, v___y_1897_, v___y_1898_, v___y_1899_, v___y_1900_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_letTelescope___at___00Lean_Meta_zetaUnused_spec__1___boxed(lean_object* v_00_u03b1_1904_, lean_object* v_e_1905_, lean_object* v_k_1906_, lean_object* v_cleanupAnnotations_1907_, lean_object* v_preserveNondepLet_1908_, lean_object* v_nondepLetOnly_1909_, lean_object* v___y_1910_, lean_object* v___y_1911_, lean_object* v___y_1912_, lean_object* v___y_1913_, lean_object* v___y_1914_){
_start:
{
uint8_t v_cleanupAnnotations_boxed_1915_; uint8_t v_preserveNondepLet_boxed_1916_; uint8_t v_nondepLetOnly_boxed_1917_; lean_object* v_res_1918_; 
v_cleanupAnnotations_boxed_1915_ = lean_unbox(v_cleanupAnnotations_1907_);
v_preserveNondepLet_boxed_1916_ = lean_unbox(v_preserveNondepLet_1908_);
v_nondepLetOnly_boxed_1917_ = lean_unbox(v_nondepLetOnly_1909_);
{
struct lean_results_1 _res = l_Lean_Meta_letTelescope___at___00Lean_Meta_zetaUnused_spec__1(v_00_u03b1_1904_, v_e_1905_, v_k_1906_, v_cleanupAnnotations_boxed_1915_, v_preserveNondepLet_boxed_1916_, v_nondepLetOnly_boxed_1917_, v___y_1910_, v___y_1911_, v___y_1912_, v___y_1913_);
v_res_1918_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1918_, 0, _res.v0);
}
lean_dec(v___y_1913_);
lean_dec_ref(v___y_1912_);
lean_dec(v___y_1911_);
lean_dec_ref(v___y_1910_);
return v_res_1918_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_zetaUnused_spec__0___redArg(lean_object* v_xs_1919_, lean_object* v_a_1920_, lean_object* v___y_1921_, lean_object* v___y_1922_, lean_object* v___y_1923_){
_start:
{
lean_object* v_snd_1925_; lean_object* v_fst_1926_; lean_object* v___x_1928_; uint8_t v_isShared_1929_; uint8_t v_isSharedCheck_1976_; 
v_snd_1925_ = lean_ctor_get(v_a_1920_, 1);
v_fst_1926_ = lean_ctor_get(v_a_1920_, 0);
v_isSharedCheck_1976_ = !lean_is_exclusive(v_a_1920_);
if (v_isSharedCheck_1976_ == 0)
{
v___x_1928_ = v_a_1920_;
v_isShared_1929_ = v_isSharedCheck_1976_;
goto v_resetjp_1927_;
}
else
{
lean_inc(v_snd_1925_);
lean_inc(v_fst_1926_);
lean_dec(v_a_1920_);
v___x_1928_ = lean_box(0);
v_isShared_1929_ = v_isSharedCheck_1976_;
goto v_resetjp_1927_;
}
v_resetjp_1927_:
{
lean_object* v_fst_1930_; lean_object* v_snd_1931_; lean_object* v___x_1933_; uint8_t v_isShared_1934_; uint8_t v_isSharedCheck_1975_; 
v_fst_1930_ = lean_ctor_get(v_snd_1925_, 0);
v_snd_1931_ = lean_ctor_get(v_snd_1925_, 1);
v_isSharedCheck_1975_ = !lean_is_exclusive(v_snd_1925_);
if (v_isSharedCheck_1975_ == 0)
{
v___x_1933_ = v_snd_1925_;
v_isShared_1934_ = v_isSharedCheck_1975_;
goto v_resetjp_1932_;
}
else
{
lean_inc(v_snd_1931_);
lean_inc(v_fst_1930_);
lean_dec(v_snd_1925_);
v___x_1933_ = lean_box(0);
v_isShared_1934_ = v_isSharedCheck_1975_;
goto v_resetjp_1932_;
}
v_resetjp_1932_:
{
lean_object* v___x_1935_; uint8_t v___x_1936_; 
v___x_1935_ = lean_unsigned_to_nat(0u);
v___x_1936_ = lean_nat_dec_lt(v___x_1935_, v_snd_1931_);
if (v___x_1936_ == 0)
{
lean_object* v___x_1938_; 
if (v_isShared_1934_ == 0)
{
v___x_1938_ = v___x_1933_;
goto v_reusejp_1937_;
}
else
{
lean_object* v_reuseFailAlloc_1943_; 
v_reuseFailAlloc_1943_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1943_, 0, v_fst_1930_);
lean_ctor_set(v_reuseFailAlloc_1943_, 1, v_snd_1931_);
v___x_1938_ = v_reuseFailAlloc_1943_;
goto v_reusejp_1937_;
}
v_reusejp_1937_:
{
lean_object* v___x_1940_; 
if (v_isShared_1929_ == 0)
{
lean_ctor_set(v___x_1928_, 1, v___x_1938_);
v___x_1940_ = v___x_1928_;
goto v_reusejp_1939_;
}
else
{
lean_object* v_reuseFailAlloc_1942_; 
v_reuseFailAlloc_1942_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1942_, 0, v_fst_1926_);
lean_ctor_set(v_reuseFailAlloc_1942_, 1, v___x_1938_);
v___x_1940_ = v_reuseFailAlloc_1942_;
goto v_reusejp_1939_;
}
v_reusejp_1939_:
{
uint8_t v_tag_1941_; 
v_tag_1941_ = 0;
struct lean_results_1 _res = {v___x_1940_, v_tag_1941_};
return _res;
}
}
}
else
{
lean_object* v_fvarSet_1944_; lean_object* v___x_1945_; lean_object* v___x_1946_; lean_object* v___x_1947_; lean_object* v___x_1948_; lean_object* v___x_1949_; uint8_t v___x_1950_; 
v_fvarSet_1944_ = lean_ctor_get(v_fst_1926_, 1);
v___x_1945_ = l_Lean_instInhabitedExpr;
v___x_1946_ = lean_unsigned_to_nat(1u);
v___x_1947_ = lean_nat_sub(v_snd_1931_, v___x_1946_);
lean_dec(v_snd_1931_);
v___x_1948_ = lean_array_get_borrowed(v___x_1945_, v_xs_1919_, v___x_1947_);
v___x_1949_ = l_Lean_Expr_fvarId_x21(v___x_1948_);
v___x_1950_ = l_Std_DTreeMap_Internal_Impl_contains___at___00__private_Lean_Meta_HaveTelescope_0__Lean_Meta_getHaveTelescopeInfo_collect_spec__3___redArg(v___x_1949_, v_fvarSet_1944_);
if (v___x_1950_ == 0)
{
lean_object* v___x_1952_; 
lean_dec(v___x_1949_);
if (v_isShared_1934_ == 0)
{
lean_ctor_set(v___x_1933_, 1, v___x_1947_);
v___x_1952_ = v___x_1933_;
goto v_reusejp_1951_;
}
else
{
lean_object* v_reuseFailAlloc_1958_; 
v_reuseFailAlloc_1958_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1958_, 0, v_fst_1930_);
lean_ctor_set(v_reuseFailAlloc_1958_, 1, v___x_1947_);
v___x_1952_ = v_reuseFailAlloc_1958_;
goto v_reusejp_1951_;
}
v_reusejp_1951_:
{
lean_object* v___x_1954_; 
if (v_isShared_1929_ == 0)
{
lean_ctor_set(v___x_1928_, 1, v___x_1952_);
v___x_1954_ = v___x_1928_;
goto v_reusejp_1953_;
}
else
{
lean_object* v_reuseFailAlloc_1957_; 
v_reuseFailAlloc_1957_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1957_, 0, v_fst_1926_);
lean_ctor_set(v_reuseFailAlloc_1957_, 1, v___x_1952_);
v___x_1954_ = v_reuseFailAlloc_1957_;
goto v_reusejp_1953_;
}
v_reusejp_1953_:
{
v_a_1920_ = v___x_1954_;
goto _start;
}
}
}
else
{
lean_object* v___y_1959_; uint8_t v___y_1960_; 
{
struct lean_results_1 _res = l_Lean_FVarId_getDecl___redArg(v___x_1949_, v___y_1921_, v___y_1922_, v___y_1923_);
v___y_1959_ = _res.v0;
v___y_1960_ = _res.v1;
}
if (v___y_1960_ == 0)
{
lean_object* v___x_1961_; lean_object* v___x_1962_; lean_object* v___x_1963_; lean_object* v___x_1964_; lean_object* v___x_1965_; lean_object* v___x_1967_; 
v___x_1961_ = l_Lean_LocalDecl_type(v___y_1959_);
v___x_1962_ = l_Lean_collectFVars(v_fst_1926_, v___x_1961_);
v___x_1963_ = l_Lean_LocalDecl_value(v___y_1959_, v___x_1936_);
lean_dec(v___y_1959_);
v___x_1964_ = l_Lean_collectFVars(v___x_1962_, v___x_1963_);
lean_inc(v___x_1948_);
v___x_1965_ = lean_array_push(v_fst_1930_, v___x_1948_);
if (v_isShared_1934_ == 0)
{
lean_ctor_set(v___x_1933_, 1, v___x_1947_);
lean_ctor_set(v___x_1933_, 0, v___x_1965_);
v___x_1967_ = v___x_1933_;
goto v_reusejp_1966_;
}
else
{
lean_object* v_reuseFailAlloc_1973_; 
v_reuseFailAlloc_1973_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1973_, 0, v___x_1965_);
lean_ctor_set(v_reuseFailAlloc_1973_, 1, v___x_1947_);
v___x_1967_ = v_reuseFailAlloc_1973_;
goto v_reusejp_1966_;
}
v_reusejp_1966_:
{
lean_object* v___x_1969_; 
if (v_isShared_1929_ == 0)
{
lean_ctor_set(v___x_1928_, 1, v___x_1967_);
lean_ctor_set(v___x_1928_, 0, v___x_1964_);
v___x_1969_ = v___x_1928_;
goto v_reusejp_1968_;
}
else
{
lean_object* v_reuseFailAlloc_1972_; 
v_reuseFailAlloc_1972_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1972_, 0, v___x_1964_);
lean_ctor_set(v_reuseFailAlloc_1972_, 1, v___x_1967_);
v___x_1969_ = v_reuseFailAlloc_1972_;
goto v_reusejp_1968_;
}
v_reusejp_1968_:
{
v_a_1920_ = v___x_1969_;
goto _start;
}
}
}
else
{
uint8_t v_tag_1974_; 
lean_dec(v___x_1947_);
lean_del_object(v___x_1933_);
lean_dec(v_fst_1930_);
lean_del_object(v___x_1928_);
lean_dec(v_fst_1926_);
v_tag_1974_ = 1;
struct lean_results_1 _res = {v___y_1959_, v_tag_1974_};
return _res;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_zetaUnused_spec__0___redArg___boxed(lean_object* v_xs_1977_, lean_object* v_a_1978_, lean_object* v___y_1979_, lean_object* v___y_1980_, lean_object* v___y_1981_, lean_object* v___y_1982_){
_start:
{
lean_object* v_res_1983_; 
{
struct lean_results_1 _res = l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_zetaUnused_spec__0___redArg(v_xs_1977_, v_a_1978_, v___y_1979_, v___y_1980_, v___y_1981_);
v_res_1983_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1983_, 0, _res.v0);
}
lean_dec(v___y_1981_);
lean_dec_ref(v___y_1980_);
lean_dec_ref(v___y_1979_);
lean_dec_ref(v_xs_1977_);
return v_res_1983_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_zetaUnused___lam__0(lean_object* v_e_1984_, lean_object* v_xs_1985_, lean_object* v_body_1986_, lean_object* v___y_1987_, lean_object* v___y_1988_, lean_object* v___y_1989_, lean_object* v___y_1990_){
_start:
{
lean_object* v___x_1992_; lean_object* v___x_1993_; lean_object* v_s_1994_; lean_object* v_i_1995_; lean_object* v___x_1996_; lean_object* v___x_1997_; lean_object* v___y_1998_; uint8_t v___y_1999_; 
v___x_1992_ = ((lean_object*)(l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_getHaveTelescopeInfo_collect___lam__1___closed__0));
v___x_1993_ = lean_obj_once(&l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_getHaveTelescopeInfo_collect___lam__1___closed__1, &l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_getHaveTelescopeInfo_collect___lam__1___closed__1_once, _init_l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_getHaveTelescopeInfo_collect___lam__1___closed__1);
lean_inc_ref(v_body_1986_);
v_s_1994_ = l_Lean_collectFVars(v___x_1993_, v_body_1986_);
v_i_1995_ = lean_array_get_size(v_xs_1985_);
v___x_1996_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1996_, 0, v___x_1992_);
lean_ctor_set(v___x_1996_, 1, v_i_1995_);
v___x_1997_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1997_, 0, v_s_1994_);
lean_ctor_set(v___x_1997_, 1, v___x_1996_);
{
struct lean_results_1 _res = l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_zetaUnused_spec__0___redArg(v_xs_1985_, v___x_1997_, v___y_1987_, v___y_1989_, v___y_1990_);
v___y_1998_ = _res.v0;
v___y_1999_ = _res.v1;
}
if (v___y_1999_ == 0)
{
lean_object* v_snd_2000_; lean_object* v_fst_2001_; lean_object* v___x_2002_; uint8_t v___x_2003_; 
v_snd_2000_ = lean_ctor_get(v___y_1998_, 1);
lean_inc(v_snd_2000_);
lean_dec(v___y_1998_);
v_fst_2001_ = lean_ctor_get(v_snd_2000_, 0);
lean_inc(v_fst_2001_);
lean_dec(v_snd_2000_);
v___x_2002_ = lean_array_get_size(v_fst_2001_);
v___x_2003_ = lean_nat_dec_eq(v___x_2002_, v_i_1995_);
if (v___x_2003_ == 0)
{
uint8_t v___x_2004_; lean_object* v___x_2005_; uint8_t v___x_2006_; lean_object* v___y_2007_; uint8_t v___y_2008_; 
lean_dec_ref(v_e_1984_);
v___x_2004_ = 1;
v___x_2005_ = l_Array_reverse___redArg(v_fst_2001_);
v___x_2006_ = 1;
{
struct lean_results_1 _res = l_Lean_Meta_mkLetFVars(v___x_2005_, v_body_1986_, v___x_2004_, v___x_2003_, v___x_2006_, v___y_1987_, v___y_1988_, v___y_1989_, v___y_1990_);
v___y_2007_ = _res.v0;
v___y_2008_ = _res.v1;
}
lean_dec_ref(v___x_2005_);
struct lean_results_1 _res = {v___y_2007_, v___y_2008_};
return _res;
}
else
{
uint8_t v_tag_2009_; 
lean_dec(v_fst_2001_);
lean_dec_ref(v_body_1986_);
v_tag_2009_ = 0;
struct lean_results_1 _res = {v_e_1984_, v_tag_2009_};
return _res;
}
}
else
{
uint8_t v_tag_2010_; 
lean_dec_ref(v_body_1986_);
lean_dec_ref(v_e_1984_);
v_tag_2010_ = 1;
struct lean_results_1 _res = {v___y_1998_, v_tag_2010_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_zetaUnused___lam__0___boxed(lean_object* v_e_2011_, lean_object* v_xs_2012_, lean_object* v_body_2013_, lean_object* v___y_2014_, lean_object* v___y_2015_, lean_object* v___y_2016_, lean_object* v___y_2017_, lean_object* v___y_2018_){
_start:
{
lean_object* v_res_2019_; 
{
struct lean_results_1 _res = l_Lean_Meta_zetaUnused___lam__0(v_e_2011_, v_xs_2012_, v_body_2013_, v___y_2014_, v___y_2015_, v___y_2016_, v___y_2017_);
v_res_2019_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2019_, 0, _res.v0);
}
lean_dec(v___y_2017_);
lean_dec_ref(v___y_2016_);
lean_dec(v___y_2015_);
lean_dec_ref(v___y_2014_);
lean_dec_ref(v_xs_2012_);
return v_res_2019_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_zetaUnused(lean_object* v_e_2020_, lean_object* v_a_2021_, lean_object* v_a_2022_, lean_object* v_a_2023_, lean_object* v_a_2024_){
_start:
{
lean_object* v___f_2026_; uint8_t v___x_2027_; uint8_t v___x_2028_; 
lean_inc_ref(v_e_2020_);
v___f_2026_ = lean_alloc_closure((void*)(l_Lean_Meta_zetaUnused___lam__0___boxed), 8, 1);
lean_closure_set(v___f_2026_, 0, v_e_2020_);
v___x_2027_ = 0;
v___x_2028_ = 1;
return l_Lean_Meta_letTelescope___at___00Lean_Meta_zetaUnused_spec__1___redArg(v_e_2020_, v___f_2026_, v___x_2027_, v___x_2028_, v___x_2027_, v_a_2021_, v_a_2022_, v_a_2023_, v_a_2024_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_zetaUnused___boxed(lean_object* v_e_2031_, lean_object* v_a_2032_, lean_object* v_a_2033_, lean_object* v_a_2034_, lean_object* v_a_2035_, lean_object* v_a_2036_){
_start:
{
lean_object* v_res_2037_; 
{
struct lean_results_1 _res = l_Lean_Meta_zetaUnused(v_e_2031_, v_a_2032_, v_a_2033_, v_a_2034_, v_a_2035_);
v_res_2037_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2037_, 0, _res.v0);
}
lean_dec(v_a_2035_);
lean_dec_ref(v_a_2034_);
lean_dec(v_a_2033_);
lean_dec_ref(v_a_2032_);
return v_res_2037_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_zetaUnused_spec__0(lean_object* v_xs_2038_, lean_object* v_inst_2039_, lean_object* v_a_2040_, lean_object* v___y_2041_, lean_object* v___y_2042_, lean_object* v___y_2043_, lean_object* v___y_2044_){
_start:
{
return l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_zetaUnused_spec__0___redArg(v_xs_2038_, v_a_2040_, v___y_2041_, v___y_2043_, v___y_2044_);
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_zetaUnused_spec__0___boxed(lean_object* v_xs_2048_, lean_object* v_inst_2049_, lean_object* v_a_2050_, lean_object* v___y_2051_, lean_object* v___y_2052_, lean_object* v___y_2053_, lean_object* v___y_2054_, lean_object* v___y_2055_){
_start:
{
lean_object* v_res_2056_; 
{
struct lean_results_1 _res = l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_zetaUnused_spec__0(v_xs_2048_, v_inst_2049_, v_a_2050_, v___y_2051_, v___y_2052_, v___y_2053_, v___y_2054_);
v_res_2056_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2056_, 0, _res.v0);
}
lean_dec(v___y_2054_);
lean_dec_ref(v___y_2053_);
lean_dec(v___y_2052_);
lean_dec_ref(v___y_2051_);
lean_dec_ref(v_xs_2048_);
return v_res_2056_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_SimpHaveResult_toResult(lean_object* v_u_2061_, lean_object* v_source_2062_, lean_object* v_result_2063_, uint8_t v_keepUnused_2064_, lean_object* v_a_2065_, lean_object* v_a_2066_, lean_object* v_a_2067_, lean_object* v_a_2068_){
_start:
{
uint8_t v_modified_2070_; 
v_modified_2070_ = lean_ctor_get_uint8(v_result_2063_, sizeof(void*)*5);
if (v_modified_2070_ == 0)
{
if (v_keepUnused_2064_ == 0)
{
lean_object* v_exprType_2071_; lean_object* v___y_2072_; uint8_t v___y_2073_; 
v_exprType_2071_ = lean_ctor_get(v_result_2063_, 1);
lean_inc_ref(v_exprType_2071_);
lean_dec_ref(v_result_2063_);
lean_inc_ref(v_source_2062_);
{
struct lean_results_1 _res = l_Lean_Meta_zetaUnused(v_source_2062_, v_a_2065_, v_a_2066_, v_a_2067_, v_a_2068_);
v___y_2072_ = _res.v0;
v___y_2073_ = _res.v1;
}
if (v___y_2073_ == 0)
{
uint8_t v___x_2074_; 
v___x_2074_ = lean_expr_eqv(v___y_2072_, v_source_2062_);
lean_dec_ref(v_source_2062_);
if (v___x_2074_ == 0)
{
lean_object* v___x_2075_; lean_object* v___x_2076_; lean_object* v___x_2077_; lean_object* v___x_2078_; lean_object* v___x_2079_; lean_object* v___x_2080_; uint8_t v_tag_2081_; 
v___x_2075_ = ((lean_object*)(l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux___redArg___lam__0___closed__2));
v___x_2076_ = lean_box(0);
v___x_2077_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2077_, 0, v_u_2061_);
lean_ctor_set(v___x_2077_, 1, v___x_2076_);
v___x_2078_ = l_Lean_mkConst(v___x_2075_, v___x_2077_);
lean_inc(v___y_2072_);
v___x_2079_ = l_Lean_mkAppB(v___x_2078_, v_exprType_2071_, v___y_2072_);
v___x_2080_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2080_, 0, v___y_2072_);
lean_ctor_set(v___x_2080_, 1, v___x_2079_);
v_tag_2081_ = 0;
struct lean_results_1 _res = {v___x_2080_, v_tag_2081_};
return _res;
}
else
{
lean_object* v___x_2082_; uint8_t v_tag_2083_; 
lean_dec(v___y_2072_);
lean_dec_ref(v_exprType_2071_);
lean_dec(v_u_2061_);
v___x_2082_ = lean_box(0);
v_tag_2083_ = 0;
struct lean_results_1 _res = {v___x_2082_, v_tag_2083_};
return _res;
}
}
else
{
uint8_t v_tag_2084_; 
lean_dec_ref(v_exprType_2071_);
lean_dec_ref(v_source_2062_);
lean_dec(v_u_2061_);
v_tag_2084_ = 1;
struct lean_results_1 _res = {v___y_2072_, v_tag_2084_};
return _res;
}
}
else
{
lean_object* v___x_2085_; uint8_t v_tag_2086_; 
lean_dec_ref(v_result_2063_);
lean_dec_ref(v_source_2062_);
lean_dec(v_u_2061_);
v___x_2085_ = lean_box(0);
v_tag_2086_ = 0;
struct lean_results_1 _res = {v___x_2085_, v_tag_2086_};
return _res;
}
}
else
{
lean_object* v_expr_2087_; lean_object* v_exprType_2088_; lean_object* v_exprInit_2089_; lean_object* v_exprResult_2090_; lean_object* v_proof_2091_; lean_object* v___x_2092_; lean_object* v___x_2093_; lean_object* v___x_2094_; lean_object* v___x_2095_; lean_object* v___x_2096_; lean_object* v___x_2097_; lean_object* v___x_2098_; lean_object* v_proof_2099_; 
v_expr_2087_ = lean_ctor_get(v_result_2063_, 0);
lean_inc_ref(v_expr_2087_);
v_exprType_2088_ = lean_ctor_get(v_result_2063_, 1);
lean_inc_ref_n(v_exprType_2088_, 3);
v_exprInit_2089_ = lean_ctor_get(v_result_2063_, 2);
lean_inc_ref(v_exprInit_2089_);
v_exprResult_2090_ = lean_ctor_get(v_result_2063_, 3);
lean_inc_ref_n(v_exprResult_2090_, 2);
v_proof_2091_ = lean_ctor_get(v_result_2063_, 4);
lean_inc_ref(v_proof_2091_);
lean_dec_ref(v_result_2063_);
v___x_2092_ = ((lean_object*)(l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux___redArg___lam__0___closed__5));
v___x_2093_ = lean_box(0);
v___x_2094_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2094_, 0, v_u_2061_);
lean_ctor_set(v___x_2094_, 1, v___x_2093_);
lean_inc_ref(v___x_2094_);
v___x_2095_ = l_Lean_mkConst(v___x_2092_, v___x_2094_);
lean_inc_ref(v___x_2095_);
v___x_2096_ = l_Lean_mkApp3(v___x_2095_, v_exprType_2088_, v_exprInit_2089_, v_expr_2087_);
v___x_2097_ = l_Lean_Meta_mkExpectedPropHint(v_proof_2091_, v___x_2096_);
lean_inc_ref(v_source_2062_);
v___x_2098_ = l_Lean_mkApp3(v___x_2095_, v_exprType_2088_, v_source_2062_, v_exprResult_2090_);
v_proof_2099_ = l_Lean_Meta_mkExpectedPropHint(v___x_2097_, v___x_2098_);
if (v_keepUnused_2064_ == 0)
{
lean_object* v___y_2100_; uint8_t v___y_2101_; 
lean_inc_ref(v_exprResult_2090_);
{
struct lean_results_1 _res = l_Lean_Meta_zetaUnused(v_exprResult_2090_, v_a_2065_, v_a_2066_, v_a_2067_, v_a_2068_);
v___y_2100_ = _res.v0;
v___y_2101_ = _res.v1;
}
if (v___y_2101_ == 0)
{
uint8_t v___x_2102_; 
v___x_2102_ = lean_expr_eqv(v___y_2100_, v_exprResult_2090_);
if (v___x_2102_ == 0)
{
lean_object* v___x_2103_; lean_object* v___x_2104_; lean_object* v___x_2105_; lean_object* v___x_2106_; lean_object* v___x_2107_; lean_object* v___x_2108_; lean_object* v___x_2109_; uint8_t v_tag_2110_; 
v___x_2103_ = ((lean_object*)(l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_SimpHaveResult_toResult___closed__1));
lean_inc_ref(v___x_2094_);
v___x_2104_ = l_Lean_mkConst(v___x_2103_, v___x_2094_);
v___x_2105_ = ((lean_object*)(l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux___redArg___lam__0___closed__2));
v___x_2106_ = l_Lean_mkConst(v___x_2105_, v___x_2094_);
lean_inc_n(v___y_2100_, 2);
lean_inc_ref(v_exprType_2088_);
v___x_2107_ = l_Lean_mkAppB(v___x_2106_, v_exprType_2088_, v___y_2100_);
v___x_2108_ = l_Lean_mkApp6(v___x_2104_, v_exprType_2088_, v_source_2062_, v_exprResult_2090_, v___y_2100_, v_proof_2099_, v___x_2107_);
v___x_2109_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2109_, 0, v___y_2100_);
lean_ctor_set(v___x_2109_, 1, v___x_2108_);
v_tag_2110_ = 0;
struct lean_results_1 _res = {v___x_2109_, v_tag_2110_};
return _res;
}
else
{
lean_object* v___x_2111_; uint8_t v_tag_2112_; 
lean_dec(v___y_2100_);
lean_dec_ref_known(v___x_2094_, 2);
lean_dec_ref(v_exprType_2088_);
lean_dec_ref(v_source_2062_);
v___x_2111_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2111_, 0, v_exprResult_2090_);
lean_ctor_set(v___x_2111_, 1, v_proof_2099_);
v_tag_2112_ = 0;
struct lean_results_1 _res = {v___x_2111_, v_tag_2112_};
return _res;
}
}
else
{
uint8_t v_tag_2113_; 
lean_dec_ref(v_proof_2099_);
lean_dec_ref_known(v___x_2094_, 2);
lean_dec_ref(v_exprResult_2090_);
lean_dec_ref(v_exprType_2088_);
lean_dec_ref(v_source_2062_);
v_tag_2113_ = 1;
struct lean_results_1 _res = {v___y_2100_, v_tag_2113_};
return _res;
}
}
else
{
lean_object* v___x_2114_; uint8_t v_tag_2115_; 
lean_dec_ref_known(v___x_2094_, 2);
lean_dec_ref(v_exprType_2088_);
lean_dec_ref(v_source_2062_);
v___x_2114_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2114_, 0, v_exprResult_2090_);
lean_ctor_set(v___x_2114_, 1, v_proof_2099_);
v_tag_2115_ = 0;
struct lean_results_1 _res = {v___x_2114_, v_tag_2115_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_SimpHaveResult_toResult___boxed(lean_object* v_u_2116_, lean_object* v_source_2117_, lean_object* v_result_2118_, lean_object* v_keepUnused_2119_, lean_object* v_a_2120_, lean_object* v_a_2121_, lean_object* v_a_2122_, lean_object* v_a_2123_, lean_object* v_a_2124_){
_start:
{
uint8_t v_keepUnused_boxed_2125_; lean_object* v_res_2126_; 
v_keepUnused_boxed_2125_ = lean_unbox(v_keepUnused_2119_);
{
struct lean_results_1 _res = l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_SimpHaveResult_toResult(v_u_2116_, v_source_2117_, v_result_2118_, v_keepUnused_boxed_2125_, v_a_2120_, v_a_2121_, v_a_2122_, v_a_2123_);
v_res_2126_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2126_, 0, _res.v0);
}
lean_dec(v_a_2123_);
lean_dec_ref(v_a_2122_);
lean_dec(v_a_2121_);
lean_dec_ref(v_a_2120_);
return v_res_2126_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_simpHaveTelescope___redArg___lam__0(lean_object* v_level_2127_, lean_object* v_e_2128_, lean_object* v_inst_2129_, uint8_t v_zetaUnusedMode_2130_, uint8_t v___x_2131_, uint8_t v___x_2132_, lean_object* v_r_2133_){
_start:
{
uint8_t v___y_2135_; 
switch(v_zetaUnusedMode_2130_)
{
case 0:
{
v___y_2135_ = v___x_2131_;
goto v___jp_2134_;
}
case 1:
{
v___y_2135_ = v___x_2131_;
goto v___jp_2134_;
}
default: 
{
v___y_2135_ = v___x_2132_;
goto v___jp_2134_;
}
}
v___jp_2134_:
{
lean_object* v___x_2136_; lean_object* v___x_2137_; lean_object* v___x_2138_; 
v___x_2136_ = lean_box(v___y_2135_);
v___x_2137_ = lean_alloc_closure((void*)(l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_SimpHaveResult_toResult___boxed), 9, 4);
lean_closure_set(v___x_2137_, 0, v_level_2127_);
lean_closure_set(v___x_2137_, 1, v_e_2128_);
lean_closure_set(v___x_2137_, 2, v_r_2133_);
lean_closure_set(v___x_2137_, 3, v___x_2136_);
v___x_2138_ = lean_apply_2(v_inst_2129_, lean_box(0), v___x_2137_);
return v___x_2138_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_simpHaveTelescope___redArg___lam__0___boxed(lean_object* v_level_2139_, lean_object* v_e_2140_, lean_object* v_inst_2141_, lean_object* v_zetaUnusedMode_2142_, lean_object* v___x_2143_, lean_object* v___x_2144_, lean_object* v_r_2145_){
_start:
{
uint8_t v_zetaUnusedMode_boxed_2146_; uint8_t v___x_289__boxed_2147_; uint8_t v___x_290__boxed_2148_; lean_object* v_res_2149_; 
v_zetaUnusedMode_boxed_2146_ = lean_unbox(v_zetaUnusedMode_2142_);
v___x_289__boxed_2147_ = lean_unbox(v___x_2143_);
v___x_290__boxed_2148_ = lean_unbox(v___x_2144_);
v_res_2149_ = l_Lean_Meta_simpHaveTelescope___redArg___lam__0(v_level_2139_, v_e_2140_, v_inst_2141_, v_zetaUnusedMode_boxed_2146_, v___x_289__boxed_2147_, v___x_290__boxed_2148_, v_r_2145_);
return v_res_2149_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_simpHaveTelescope___redArg___lam__1(lean_object* v___x_2150_, lean_object* v_inst_2151_, lean_object* v_inst_2152_, lean_object* v_inst_2153_, lean_object* v_inst_2154_, lean_object* v_info_2155_, lean_object* v_e_2156_, lean_object* v___x_2157_, lean_object* v_toBind_2158_, lean_object* v___f_2159_, lean_object* v_____x_2160_){
_start:
{
lean_object* v_fst_2161_; lean_object* v_snd_2162_; lean_object* v___x_2163_; lean_object* v___x_2164_; lean_object* v___x_2165_; 
v_fst_2161_ = lean_ctor_get(v_____x_2160_, 0);
lean_inc(v_fst_2161_);
v_snd_2162_ = lean_ctor_get(v_____x_2160_, 1);
lean_inc(v_snd_2162_);
lean_dec_ref(v_____x_2160_);
v___x_2163_ = lean_mk_empty_array_with_capacity(v___x_2150_);
v___x_2164_ = l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux___redArg(v_inst_2151_, v_inst_2152_, v_inst_2153_, v_inst_2154_, v_info_2155_, v_fst_2161_, v_snd_2162_, v_e_2156_, v___x_2157_, v___x_2163_);
v___x_2165_ = lean_apply_4(v_toBind_2158_, lean_box(0), lean_box(0), v___x_2164_, v___f_2159_);
return v___x_2165_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_simpHaveTelescope___redArg___lam__1___boxed(lean_object* v___x_2166_, lean_object* v_inst_2167_, lean_object* v_inst_2168_, lean_object* v_inst_2169_, lean_object* v_inst_2170_, lean_object* v_info_2171_, lean_object* v_e_2172_, lean_object* v___x_2173_, lean_object* v_toBind_2174_, lean_object* v___f_2175_, lean_object* v_____x_2176_){
_start:
{
lean_object* v_res_2177_; 
v_res_2177_ = l_Lean_Meta_simpHaveTelescope___redArg___lam__1(v___x_2166_, v_inst_2167_, v_inst_2168_, v_inst_2169_, v_inst_2170_, v_info_2171_, v_e_2172_, v___x_2173_, v_toBind_2174_, v___f_2175_, v_____x_2176_);
lean_dec(v___x_2166_);
return v_res_2177_;
}
}
static lean_object* _init_l_Lean_Meta_simpHaveTelescope___redArg___lam__2___closed__2(void){
_start:
{
lean_object* v___x_2180_; lean_object* v___x_2181_; lean_object* v___x_2182_; lean_object* v___x_2183_; lean_object* v___x_2184_; lean_object* v___x_2185_; 
v___x_2180_ = ((lean_object*)(l_Lean_Meta_simpHaveTelescope___redArg___lam__2___closed__1));
v___x_2181_ = lean_unsigned_to_nat(2u);
v___x_2182_ = lean_unsigned_to_nat(456u);
v___x_2183_ = ((lean_object*)(l_Lean_Meta_simpHaveTelescope___redArg___lam__2___closed__0));
v___x_2184_ = ((lean_object*)(l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux___redArg___lam__7___closed__3));
v___x_2185_ = l_mkPanicMessageWithDecl(v___x_2184_, v___x_2183_, v___x_2182_, v___x_2181_, v___x_2180_);
return v___x_2185_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_simpHaveTelescope___redArg___lam__2(lean_object* v_e_2186_, lean_object* v_inst_2187_, uint8_t v_zetaUnusedMode_2188_, lean_object* v_inst_2189_, lean_object* v_inst_2190_, lean_object* v_inst_2191_, lean_object* v_toBind_2192_, lean_object* v___x_2193_, lean_object* v_info_2194_){
_start:
{
lean_object* v_haveInfo_2195_; lean_object* v_level_2196_; lean_object* v___x_2197_; lean_object* v___x_2198_; uint8_t v___x_2199_; 
v_haveInfo_2195_ = lean_ctor_get(v_info_2194_, 0);
v_level_2196_ = lean_ctor_get(v_info_2194_, 5);
v___x_2197_ = lean_array_get_size(v_haveInfo_2195_);
v___x_2198_ = lean_unsigned_to_nat(0u);
v___x_2199_ = lean_nat_dec_eq(v___x_2197_, v___x_2198_);
if (v___x_2199_ == 0)
{
uint8_t v___x_2200_; lean_object* v___x_2201_; lean_object* v___x_2202_; lean_object* v___x_2203_; lean_object* v___f_2204_; lean_object* v___f_2205_; uint8_t v___y_2207_; 
v___x_2200_ = 1;
v___x_2201_ = lean_box(v_zetaUnusedMode_2188_);
v___x_2202_ = lean_box(v___x_2200_);
v___x_2203_ = lean_box(v___x_2199_);
lean_inc_n(v_inst_2187_, 2);
lean_inc_ref(v_e_2186_);
lean_inc(v_level_2196_);
v___f_2204_ = lean_alloc_closure((void*)(l_Lean_Meta_simpHaveTelescope___redArg___lam__0___boxed), 7, 6);
lean_closure_set(v___f_2204_, 0, v_level_2196_);
lean_closure_set(v___f_2204_, 1, v_e_2186_);
lean_closure_set(v___f_2204_, 2, v_inst_2187_);
lean_closure_set(v___f_2204_, 3, v___x_2201_);
lean_closure_set(v___f_2204_, 4, v___x_2202_);
lean_closure_set(v___f_2204_, 5, v___x_2203_);
lean_inc(v_toBind_2192_);
lean_inc_ref(v_info_2194_);
v___f_2205_ = lean_alloc_closure((void*)(l_Lean_Meta_simpHaveTelescope___redArg___lam__1___boxed), 11, 10);
lean_closure_set(v___f_2205_, 0, v___x_2197_);
lean_closure_set(v___f_2205_, 1, v_inst_2189_);
lean_closure_set(v___f_2205_, 2, v_inst_2187_);
lean_closure_set(v___f_2205_, 3, v_inst_2190_);
lean_closure_set(v___f_2205_, 4, v_inst_2191_);
lean_closure_set(v___f_2205_, 5, v_info_2194_);
lean_closure_set(v___f_2205_, 6, v_e_2186_);
lean_closure_set(v___f_2205_, 7, v___x_2198_);
lean_closure_set(v___f_2205_, 8, v_toBind_2192_);
lean_closure_set(v___f_2205_, 9, v___f_2204_);
switch(v_zetaUnusedMode_2188_)
{
case 0:
{
v___y_2207_ = v___x_2200_;
goto v___jp_2206_;
}
case 2:
{
v___y_2207_ = v___x_2200_;
goto v___jp_2206_;
}
default: 
{
v___y_2207_ = v___x_2199_;
goto v___jp_2206_;
}
}
v___jp_2206_:
{
lean_object* v___x_2208_; lean_object* v___x_2209_; lean_object* v___x_2210_; lean_object* v___x_2211_; 
v___x_2208_ = lean_box(v___y_2207_);
v___x_2209_ = lean_alloc_closure((void*)(l_Lean_Meta_HaveTelescopeInfo_computeFixedUsed___boxed), 7, 2);
lean_closure_set(v___x_2209_, 0, v_info_2194_);
lean_closure_set(v___x_2209_, 1, v___x_2208_);
v___x_2210_ = lean_apply_2(v_inst_2187_, lean_box(0), v___x_2209_);
v___x_2211_ = lean_apply_4(v_toBind_2192_, lean_box(0), lean_box(0), v___x_2210_, v___f_2205_);
return v___x_2211_;
}
}
else
{
lean_object* v___x_2212_; lean_object* v___x_2213_; 
lean_dec_ref(v_info_2194_);
lean_dec(v_toBind_2192_);
lean_dec_ref(v_inst_2191_);
lean_dec_ref(v_inst_2190_);
lean_dec_ref(v_inst_2189_);
lean_dec(v_inst_2187_);
lean_dec_ref(v_e_2186_);
v___x_2212_ = lean_obj_once(&l_Lean_Meta_simpHaveTelescope___redArg___lam__2___closed__2, &l_Lean_Meta_simpHaveTelescope___redArg___lam__2___closed__2_once, _init_l_Lean_Meta_simpHaveTelescope___redArg___lam__2___closed__2);
v___x_2213_ = l_panic___redArg(v___x_2193_, v___x_2212_);
return v___x_2213_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_simpHaveTelescope___redArg___lam__2___boxed(lean_object* v_e_2214_, lean_object* v_inst_2215_, lean_object* v_zetaUnusedMode_2216_, lean_object* v_inst_2217_, lean_object* v_inst_2218_, lean_object* v_inst_2219_, lean_object* v_toBind_2220_, lean_object* v___x_2221_, lean_object* v_info_2222_){
_start:
{
uint8_t v_zetaUnusedMode_boxed_2223_; lean_object* v_res_2224_; 
v_zetaUnusedMode_boxed_2223_ = lean_unbox(v_zetaUnusedMode_2216_);
v_res_2224_ = l_Lean_Meta_simpHaveTelescope___redArg___lam__2(v_e_2214_, v_inst_2215_, v_zetaUnusedMode_boxed_2223_, v_inst_2217_, v_inst_2218_, v_inst_2219_, v_toBind_2220_, v___x_2221_, v_info_2222_);
lean_dec(v___x_2221_);
return v_res_2224_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_simpHaveTelescope___redArg(lean_object* v_inst_2225_, lean_object* v_inst_2226_, lean_object* v_inst_2227_, lean_object* v_inst_2228_, lean_object* v_e_2229_, uint8_t v_zetaUnusedMode_2230_){
_start:
{
lean_object* v_toBind_2231_; lean_object* v___x_2232_; lean_object* v___x_2233_; lean_object* v___x_2234_; lean_object* v___x_2235_; lean_object* v___x_2236_; lean_object* v___f_2237_; lean_object* v___x_2238_; 
v_toBind_2231_ = lean_ctor_get(v_inst_2225_, 1);
lean_inc_n(v_toBind_2231_, 2);
v___x_2232_ = lean_box(0);
lean_inc_ref(v_e_2229_);
v___x_2233_ = lean_alloc_closure((void*)(l_Lean_Meta_getHaveTelescopeInfo___boxed), 6, 1);
lean_closure_set(v___x_2233_, 0, v_e_2229_);
lean_inc(v_inst_2226_);
v___x_2234_ = lean_apply_2(v_inst_2226_, lean_box(0), v___x_2233_);
lean_inc_ref(v_inst_2225_);
v___x_2235_ = l_instInhabitedOfMonad___redArg(v_inst_2225_, v___x_2232_);
v___x_2236_ = lean_box(v_zetaUnusedMode_2230_);
v___f_2237_ = lean_alloc_closure((void*)(l_Lean_Meta_simpHaveTelescope___redArg___lam__2___boxed), 9, 8);
lean_closure_set(v___f_2237_, 0, v_e_2229_);
lean_closure_set(v___f_2237_, 1, v_inst_2226_);
lean_closure_set(v___f_2237_, 2, v___x_2236_);
lean_closure_set(v___f_2237_, 3, v_inst_2225_);
lean_closure_set(v___f_2237_, 4, v_inst_2227_);
lean_closure_set(v___f_2237_, 5, v_inst_2228_);
lean_closure_set(v___f_2237_, 6, v_toBind_2231_);
lean_closure_set(v___f_2237_, 7, v___x_2235_);
v___x_2238_ = lean_apply_4(v_toBind_2231_, lean_box(0), lean_box(0), v___x_2234_, v___f_2237_);
return v___x_2238_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_simpHaveTelescope___redArg___boxed(lean_object* v_inst_2239_, lean_object* v_inst_2240_, lean_object* v_inst_2241_, lean_object* v_inst_2242_, lean_object* v_e_2243_, lean_object* v_zetaUnusedMode_2244_){
_start:
{
uint8_t v_zetaUnusedMode_boxed_2245_; lean_object* v_res_2246_; 
v_zetaUnusedMode_boxed_2245_ = lean_unbox(v_zetaUnusedMode_2244_);
v_res_2246_ = l_Lean_Meta_simpHaveTelescope___redArg(v_inst_2239_, v_inst_2240_, v_inst_2241_, v_inst_2242_, v_e_2243_, v_zetaUnusedMode_boxed_2245_);
return v_res_2246_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_simpHaveTelescope(lean_object* v_m_2247_, lean_object* v_inst_2248_, lean_object* v_inst_2249_, lean_object* v_inst_2250_, lean_object* v_inst_2251_, lean_object* v_e_2252_, uint8_t v_zetaUnusedMode_2253_){
_start:
{
lean_object* v___x_2254_; 
v___x_2254_ = l_Lean_Meta_simpHaveTelescope___redArg(v_inst_2248_, v_inst_2249_, v_inst_2250_, v_inst_2251_, v_e_2252_, v_zetaUnusedMode_2253_);
return v___x_2254_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_simpHaveTelescope___boxed(lean_object* v_m_2255_, lean_object* v_inst_2256_, lean_object* v_inst_2257_, lean_object* v_inst_2258_, lean_object* v_inst_2259_, lean_object* v_e_2260_, lean_object* v_zetaUnusedMode_2261_){
_start:
{
uint8_t v_zetaUnusedMode_boxed_2262_; lean_object* v_res_2263_; 
v_zetaUnusedMode_boxed_2262_ = lean_unbox(v_zetaUnusedMode_2261_);
v_res_2263_ = l_Lean_Meta_simpHaveTelescope(v_m_2255_, v_inst_2256_, v_inst_2257_, v_inst_2258_, v_inst_2259_, v_e_2260_, v_zetaUnusedMode_boxed_2262_);
return v_res_2263_;
}
}
lean_object* runtime_initialize_Lean_Meta_Basic(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_MonadSimp(uint8_t builtin);
lean_object* runtime_initialize_Lean_Util_CollectFVars(uint8_t builtin);
lean_object* runtime_initialize_Lean_Util_CollectLooseBVars(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_AppBuilder(uint8_t builtin);
lean_object* runtime_initialize_Init_While(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lean_Meta_HaveTelescope(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Lean_Meta_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_MonadSimp(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Util_CollectFVars(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Util_CollectLooseBVars(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_AppBuilder(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_While(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
l_Lean_Meta_instInhabitedHaveInfo_default = _init_l_Lean_Meta_instInhabitedHaveInfo_default();
lean_mark_persistent(l_Lean_Meta_instInhabitedHaveInfo_default);
l_Lean_Meta_instInhabitedHaveInfo = _init_l_Lean_Meta_instInhabitedHaveInfo();
lean_mark_persistent(l_Lean_Meta_instInhabitedHaveInfo);
l_Lean_Meta_instInhabitedHaveTelescopeInfo_default = _init_l_Lean_Meta_instInhabitedHaveTelescopeInfo_default();
lean_mark_persistent(l_Lean_Meta_instInhabitedHaveTelescopeInfo_default);
l_Lean_Meta_instInhabitedHaveTelescopeInfo = _init_l_Lean_Meta_instInhabitedHaveTelescopeInfo();
lean_mark_persistent(l_Lean_Meta_instInhabitedHaveTelescopeInfo);
l_Lean_Meta_instInhabitedSimpHaveResult_default = _init_l_Lean_Meta_instInhabitedSimpHaveResult_default();
lean_mark_persistent(l_Lean_Meta_instInhabitedSimpHaveResult_default);
l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_instInhabitedSimpHaveResult = _init_l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_instInhabitedSimpHaveResult();
lean_mark_persistent(l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_instInhabitedSimpHaveResult);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lean_Meta_HaveTelescope(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Lean_Meta_Basic(uint8_t builtin);
lean_object* initialize_Lean_Meta_MonadSimp(uint8_t builtin);
lean_object* initialize_Lean_Util_CollectFVars(uint8_t builtin);
lean_object* initialize_Lean_Util_CollectLooseBVars(uint8_t builtin);
lean_object* initialize_Lean_Meta_AppBuilder(uint8_t builtin);
lean_object* initialize_Init_While(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lean_Meta_HaveTelescope(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Lean_Meta_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_MonadSimp(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Util_CollectFVars(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Util_CollectLooseBVars(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_AppBuilder(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_While(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_HaveTelescope(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lean_Meta_HaveTelescope(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lean_Meta_HaveTelescope(builtin);
}
#ifdef __cplusplus
}
#endif
