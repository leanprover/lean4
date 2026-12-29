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
lean_object* l_Lean_FVarId_getDecl___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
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
lean_object* l_Lean_Meta_getLevel(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
lean_object* l_Lean_Meta_mkLetFVars(lean_object*, lean_object*, uint8_t, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l___private_Lean_Meta_Basic_0__Lean_Meta_lambdaTelescopeImp(lean_object*, lean_object*, uint8_t, uint8_t, uint8_t, uint8_t, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l_Lean_Meta_withLCtx_x27___at___00__private_Lean_Meta_HaveTelescope_0__Lean_Meta_getHaveTelescopeInfo_collect_spec__5___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLCtx_x27___at___00__private_Lean_Meta_HaveTelescope_0__Lean_Meta_getHaveTelescopeInfo_collect_spec__5___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLCtx_x27___at___00__private_Lean_Meta_HaveTelescope_0__Lean_Meta_getHaveTelescopeInfo_collect_spec__5(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_getHaveTelescopeInfo_collect___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_getHaveTelescopeInfo_collect___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkFreshId___at___00Lean_mkFreshFVarId___at___00__private_Lean_Meta_HaveTelescope_0__Lean_Meta_getHaveTelescopeInfo_collect_spec__6_spec__8___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkFreshId___at___00Lean_mkFreshFVarId___at___00__private_Lean_Meta_HaveTelescope_0__Lean_Meta_getHaveTelescopeInfo_collect_spec__6_spec__8___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkFreshFVarId___at___00__private_Lean_Meta_HaveTelescope_0__Lean_Meta_getHaveTelescopeInfo_collect_spec__6(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkFreshFVarId___at___00__private_Lean_Meta_HaveTelescope_0__Lean_Meta_getHaveTelescopeInfo_collect_spec__6___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_getHaveTelescopeInfo_collect(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_getHaveTelescopeInfo_collect___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Meta_HaveTelescope_0__Lean_Meta_getHaveTelescopeInfo_collect_spec__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DTreeMap_Internal_Impl_contains___at___00__private_Lean_Meta_HaveTelescope_0__Lean_Meta_getHaveTelescopeInfo_collect_spec__3(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_contains___at___00__private_Lean_Meta_HaveTelescope_0__Lean_Meta_getHaveTelescopeInfo_collect_spec__3___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Nat_Fold_0__Nat_foldTR_loop___at___00__private_Lean_Meta_HaveTelescope_0__Lean_Meta_getHaveTelescopeInfo_collect_spec__4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Nat_Fold_0__Nat_foldTR_loop___at___00__private_Lean_Meta_HaveTelescope_0__Lean_Meta_getHaveTelescopeInfo_collect_spec__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkFreshId___at___00Lean_mkFreshFVarId___at___00__private_Lean_Meta_HaveTelescope_0__Lean_Meta_getHaveTelescopeInfo_collect_spec__6_spec__8(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkFreshId___at___00Lean_mkFreshFVarId___at___00__private_Lean_Meta_HaveTelescope_0__Lean_Meta_getHaveTelescopeInfo_collect_spec__6_spec__8___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Meta_HaveTelescope_0__Lean_Meta_getHaveTelescopeInfo_collect_spec__0_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Meta_HaveTelescope_0__Lean_Meta_getHaveTelescopeInfo_collect_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Meta_HaveTelescope_0__Lean_Meta_getHaveTelescopeInfo_collect_spec__0_spec__1(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Meta_HaveTelescope_0__Lean_Meta_getHaveTelescopeInfo_collect_spec__0_spec__1_spec__3(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Meta_HaveTelescope_0__Lean_Meta_getHaveTelescopeInfo_collect_spec__0_spec__1_spec__3_spec__10(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_getHaveTelescopeInfo(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_getHaveTelescopeInfo___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Lean_Meta_HaveTelescope_0__Lean_Meta_HaveTelescopeInfo_computeFixedUsed_updateArrayFromBackDeps_spec__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Lean_Meta_HaveTelescope_0__Lean_Meta_HaveTelescopeInfo_computeFixedUsed_updateArrayFromBackDeps_spec__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Meta_HaveTelescope_0__Lean_Meta_HaveTelescopeInfo_computeFixedUsed_updateArrayFromBackDeps_spec__1(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Meta_HaveTelescope_0__Lean_Meta_HaveTelescopeInfo_computeFixedUsed_updateArrayFromBackDeps_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_HaveTelescopeInfo_computeFixedUsed_updateArrayFromBackDeps(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_HaveTelescopeInfo_computeFixedUsed_updateArrayFromBackDeps___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_HaveTelescope_0__Lean_Meta_HaveTelescopeInfo_computeFixedUsed_go_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_HaveTelescope_0__Lean_Meta_HaveTelescopeInfo_computeFixedUsed_go_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_HaveTelescopeInfo_computeFixedUsed_go(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_HaveTelescopeInfo_computeFixedUsed_go___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_HaveTelescope_0__Lean_Meta_HaveTelescopeInfo_computeFixedUsed_go_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_HaveTelescope_0__Lean_Meta_HaveTelescopeInfo_computeFixedUsed_go_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_array_object l_Lean_Meta_HaveTelescopeInfo_computeFixedUsed___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_Meta_HaveTelescopeInfo_computeFixedUsed___closed__0 = (const lean_object*)&l_Lean_Meta_HaveTelescopeInfo_computeFixedUsed___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_Meta_HaveTelescopeInfo_computeFixedUsed(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux___redArg___lam__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux___redArg___lam__15(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux___redArg___lam__15___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux___redArg___lam__5___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 23, .m_capacity = 23, .m_length = 22, .m_data = "have telescope; fixed "};
static const lean_object* l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux___redArg___lam__5___closed__0 = (const lean_object*)&l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux___redArg___lam__5___closed__0_value;
static lean_once_cell_t l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux___redArg___lam__5___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux___redArg___lam__5___closed__1;
static const lean_string_object l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux___redArg___lam__5___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = " => "};
static const lean_object* l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux___redArg___lam__5___closed__2 = (const lean_object*)&l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux___redArg___lam__5___closed__2_value;
static lean_once_cell_t l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux___redArg___lam__5___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux___redArg___lam__5___closed__3;
LEAN_EXPORT lean_object* l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux___redArg___lam__5(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux___redArg___lam__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux___redArg___lam__11(lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux___redArg___lam__11___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux___redArg___lam__10___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 27, .m_capacity = 27, .m_length = 26, .m_data = "have telescope; non-fixed "};
static const lean_object* l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux___redArg___lam__10___closed__0 = (const lean_object*)&l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux___redArg___lam__10___closed__0_value;
static lean_once_cell_t l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux___redArg___lam__10___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux___redArg___lam__10___closed__1;
LEAN_EXPORT lean_object* l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux___redArg___lam__10(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l_Lean_Meta_letTelescope___at___00Lean_Meta_zetaUnused_spec__1___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_letTelescope___at___00Lean_Meta_zetaUnused_spec__1___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_letTelescope___at___00Lean_Meta_zetaUnused_spec__1___redArg(lean_object*, lean_object*, uint8_t, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_letTelescope___at___00Lean_Meta_zetaUnused_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_letTelescope___at___00Lean_Meta_zetaUnused_spec__1(lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_letTelescope___at___00Lean_Meta_zetaUnused_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_zetaUnused_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_zetaUnused_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_zetaUnused___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_zetaUnused___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_zetaUnused(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_zetaUnused___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_zetaUnused_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_zetaUnused_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_SimpHaveResult_toResult___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "trans"};
static const lean_object* l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_SimpHaveResult_toResult___closed__0 = (const lean_object*)&l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_SimpHaveResult_toResult___closed__0_value;
static const lean_ctor_object l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_SimpHaveResult_toResult___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux___redArg___lam__0___closed__0_value),LEAN_SCALAR_PTR_LITERAL(143, 37, 101, 248, 9, 246, 191, 223)}};
static const lean_ctor_object l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_SimpHaveResult_toResult___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_SimpHaveResult_toResult___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_SimpHaveResult_toResult___closed__0_value),LEAN_SCALAR_PTR_LITERAL(157, 40, 198, 234, 16, 168, 79, 243)}};
static const lean_object* l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_SimpHaveResult_toResult___closed__1 = (const lean_object*)&l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_SimpHaveResult_toResult___closed__1_value;
LEAN_EXPORT lean_object* l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_SimpHaveResult_toResult(lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l_Lean_Meta_withLCtx_x27___at___00__private_Lean_Meta_HaveTelescope_0__Lean_Meta_getHaveTelescopeInfo_collect_spec__5___redArg(lean_object* v_lctx_30_, lean_object* v_x_31_, lean_object* v___y_32_, lean_object* v___y_33_, lean_object* v___y_34_, lean_object* v___y_35_){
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
return v___x_48_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLCtx_x27___at___00__private_Lean_Meta_HaveTelescope_0__Lean_Meta_getHaveTelescopeInfo_collect_spec__5___redArg___boxed(lean_object* v_lctx_49_, lean_object* v_x_50_, lean_object* v___y_51_, lean_object* v___y_52_, lean_object* v___y_53_, lean_object* v___y_54_, lean_object* v___y_55_){
_start:
{
lean_object* v_res_56_; 
v_res_56_ = l_Lean_Meta_withLCtx_x27___at___00__private_Lean_Meta_HaveTelescope_0__Lean_Meta_getHaveTelescopeInfo_collect_spec__5___redArg(v_lctx_49_, v_x_50_, v___y_51_, v___y_52_, v___y_53_, v___y_54_);
lean_dec(v___y_54_);
lean_dec_ref(v___y_53_);
lean_dec(v___y_52_);
lean_dec_ref(v___y_51_);
return v_res_56_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLCtx_x27___at___00__private_Lean_Meta_HaveTelescope_0__Lean_Meta_getHaveTelescopeInfo_collect_spec__5(lean_object* v_00_u03b1_57_, lean_object* v_lctx_58_, lean_object* v_x_59_, lean_object* v___y_60_, lean_object* v___y_61_, lean_object* v___y_62_, lean_object* v___y_63_){
_start:
{
lean_object* v___x_65_; 
v___x_65_ = l_Lean_Meta_withLCtx_x27___at___00__private_Lean_Meta_HaveTelescope_0__Lean_Meta_getHaveTelescopeInfo_collect_spec__5___redArg(v_lctx_58_, v_x_59_, v___y_60_, v___y_61_, v___y_62_, v___y_63_);
return v___x_65_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLCtx_x27___at___00__private_Lean_Meta_HaveTelescope_0__Lean_Meta_getHaveTelescopeInfo_collect_spec__5___boxed(lean_object* v_00_u03b1_66_, lean_object* v_lctx_67_, lean_object* v_x_68_, lean_object* v___y_69_, lean_object* v___y_70_, lean_object* v___y_71_, lean_object* v___y_72_, lean_object* v___y_73_){
_start:
{
lean_object* v_res_74_; 
v_res_74_ = l_Lean_Meta_withLCtx_x27___at___00__private_Lean_Meta_HaveTelescope_0__Lean_Meta_getHaveTelescopeInfo_collect_spec__5(v_00_u03b1_66_, v_lctx_67_, v_x_68_, v___y_69_, v___y_70_, v___y_71_, v___y_72_);
lean_dec(v___y_72_);
lean_dec_ref(v___y_71_);
lean_dec(v___y_70_);
lean_dec_ref(v___y_69_);
return v_res_74_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Meta_HaveTelescope_0__Lean_Meta_getHaveTelescopeInfo_collect_spec__0_spec__1_spec__3_spec__10___redArg(lean_object* v_x_75_, lean_object* v_x_76_){
_start:
{
if (!lean_is_scalar(v_x_76_))
{
lean_object* v_key_77_; lean_object* v_value_78_; lean_object* v_tail_79_; lean_object* v___x_81_; uint8_t v_isShared_82_; uint8_t v_isSharedCheck_102_; 
v_key_77_ = lean_ctor_get(v_x_76_, 0);
v_value_78_ = lean_ctor_get(v_x_76_, 1);
v_tail_79_ = lean_ctor_get(v_x_76_, 2);
v_isSharedCheck_102_ = !lean_is_exclusive(v_x_76_);
if (v_isSharedCheck_102_ == 0)
{
v___x_81_ = v_x_76_;
v_isShared_82_ = v_isSharedCheck_102_;
goto v_resetjp_80_;
}
else
{
lean_inc(v_tail_79_);
lean_inc(v_value_78_);
lean_inc(v_key_77_);
lean_dec(v_x_76_);
v___x_81_ = lean_box(0);
v_isShared_82_ = v_isSharedCheck_102_;
goto v_resetjp_80_;
}
v_resetjp_80_:
{
lean_object* v___x_83_; uint64_t v___x_84_; uint64_t v___x_85_; uint64_t v___x_86_; uint64_t v_fold_87_; uint64_t v___x_88_; uint64_t v___x_89_; uint64_t v___x_90_; size_t v___x_91_; size_t v___x_92_; size_t v___x_93_; size_t v___x_94_; size_t v___x_95_; lean_object* v___x_96_; lean_object* v___x_98_; 
v___x_83_ = lean_array_get_size(v_x_75_);
v___x_84_ = lean_uint64_of_nat(v_key_77_);
v___x_85_ = 32ULL;
v___x_86_ = lean_uint64_shift_right(v___x_84_, v___x_85_);
v_fold_87_ = lean_uint64_xor(v___x_84_, v___x_86_);
v___x_88_ = 16ULL;
v___x_89_ = lean_uint64_shift_right(v_fold_87_, v___x_88_);
v___x_90_ = lean_uint64_xor(v_fold_87_, v___x_89_);
v___x_91_ = lean_uint64_to_usize(v___x_90_);
v___x_92_ = lean_usize_of_nat(v___x_83_);
v___x_93_ = ((size_t)1ULL);
v___x_94_ = lean_usize_sub(v___x_92_, v___x_93_);
v___x_95_ = lean_usize_land(v___x_91_, v___x_94_);
v___x_96_ = lean_array_uget_borrowed(v_x_75_, v___x_95_);
lean_inc(v___x_96_);
if (v_isShared_82_ == 0)
{
lean_ctor_set(v___x_81_, 2, v___x_96_);
v___x_98_ = v___x_81_;
goto v_reusejp_97_;
}
else
{
lean_object* v_reuseFailAlloc_101_; 
v_reuseFailAlloc_101_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_101_, 0, v_key_77_);
lean_ctor_set(v_reuseFailAlloc_101_, 1, v_value_78_);
lean_ctor_set(v_reuseFailAlloc_101_, 2, v___x_96_);
v___x_98_ = v_reuseFailAlloc_101_;
goto v_reusejp_97_;
}
v_reusejp_97_:
{
lean_object* v___x_99_; 
v___x_99_ = lean_array_uset(v_x_75_, v___x_95_, v___x_98_);
v_x_75_ = v___x_99_;
v_x_76_ = v_tail_79_;
goto _start;
}
}
}
else
{
return v_x_75_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Meta_HaveTelescope_0__Lean_Meta_getHaveTelescopeInfo_collect_spec__0_spec__1_spec__3___redArg(lean_object* v_i_103_, lean_object* v_source_104_, lean_object* v_target_105_){
_start:
{
lean_object* v___x_106_; uint8_t v___x_107_; 
v___x_106_ = lean_array_get_size(v_source_104_);
v___x_107_ = lean_nat_dec_lt(v_i_103_, v___x_106_);
if (v___x_107_ == 0)
{
lean_dec_ref(v_source_104_);
lean_dec(v_i_103_);
return v_target_105_;
}
else
{
lean_object* v_xs_108_; lean_object* v_es_109_; lean_object* v___x_110_; lean_object* v_source_111_; lean_object* v_target_112_; lean_object* v___x_113_; lean_object* v___x_114_; 
v_xs_108_ = lean_ensure_exclusive_array(v_source_104_);
v_es_109_ = lean_array_fget_borrowed(v_xs_108_, v_i_103_);
v___x_110_ = lean_box(0);
v_source_111_ = lean_array_fset_exclusive_no_dec(v_xs_108_, v_i_103_, v___x_110_);
v_target_112_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Meta_HaveTelescope_0__Lean_Meta_getHaveTelescopeInfo_collect_spec__0_spec__1_spec__3_spec__10___redArg(v_target_105_, v_es_109_);
v___x_113_ = lean_unsigned_to_nat(1u);
v___x_114_ = lean_nat_add(v_i_103_, v___x_113_);
lean_dec(v_i_103_);
v_i_103_ = v___x_114_;
v_source_104_ = v_source_111_;
v_target_105_ = v_target_112_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Meta_HaveTelescope_0__Lean_Meta_getHaveTelescopeInfo_collect_spec__0_spec__1___redArg(lean_object* v_data_116_){
_start:
{
lean_object* v___x_117_; lean_object* v___x_118_; lean_object* v_nbuckets_119_; lean_object* v___x_120_; lean_object* v___x_121_; lean_object* v___x_122_; lean_object* v___x_123_; lean_object* v___x_124_; 
v___x_117_ = lean_array_get_size(v_data_116_);
v___x_118_ = lean_unsigned_to_nat(2u);
v_nbuckets_119_ = lean_nat_mul(v___x_117_, v___x_118_);
v___x_120_ = lean_unsigned_to_nat(0u);
v___x_121_ = lean_box(0);
v___x_122_ = lean_mk_array(v_nbuckets_119_, v___x_121_);
v___x_123_ = lean_array_propagate_mark(v_data_116_, v___x_122_);
v___x_124_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Meta_HaveTelescope_0__Lean_Meta_getHaveTelescopeInfo_collect_spec__0_spec__1_spec__3___redArg(v___x_120_, v_data_116_, v___x_123_);
return v___x_124_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Meta_HaveTelescope_0__Lean_Meta_getHaveTelescopeInfo_collect_spec__0_spec__0___redArg(lean_object* v_a_125_, lean_object* v_x_126_){
_start:
{
if (!lean_is_scalar(v_x_126_))
{
lean_object* v_key_128_; lean_object* v_tail_129_; uint8_t v___x_130_; 
v_key_128_ = lean_ctor_get(v_x_126_, 0);
v_tail_129_ = lean_ctor_get(v_x_126_, 2);
v___x_130_ = lean_nat_dec_eq(v_key_128_, v_a_125_);
if (v___x_130_ == 0)
{
v_x_126_ = v_tail_129_;
goto _start;
}
else
{
return v___x_130_;
}
}
else
{
uint8_t v___x_127_; 
v___x_127_ = 0;
return v___x_127_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Meta_HaveTelescope_0__Lean_Meta_getHaveTelescopeInfo_collect_spec__0_spec__0___redArg___boxed(lean_object* v_a_132_, lean_object* v_x_133_){
_start:
{
uint8_t v_res_134_; lean_object* v_r_135_; 
v_res_134_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Meta_HaveTelescope_0__Lean_Meta_getHaveTelescopeInfo_collect_spec__0_spec__0___redArg(v_a_132_, v_x_133_);
lean_dec(v_x_133_);
lean_dec(v_a_132_);
v_r_135_ = lean_box(v_res_134_);
return v_r_135_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Meta_HaveTelescope_0__Lean_Meta_getHaveTelescopeInfo_collect_spec__0___redArg(lean_object* v_m_136_, lean_object* v_a_137_, lean_object* v_b_138_){
_start:
{
lean_object* v_size_139_; lean_object* v_buckets_140_; lean_object* v___x_141_; uint64_t v___x_142_; uint64_t v___x_143_; uint64_t v___x_144_; uint64_t v_fold_145_; uint64_t v___x_146_; uint64_t v___x_147_; uint64_t v___x_148_; size_t v___x_149_; size_t v___x_150_; size_t v___x_151_; size_t v___x_152_; size_t v___x_153_; lean_object* v_bkt_154_; uint8_t v___x_155_; 
v_size_139_ = lean_ctor_get(v_m_136_, 0);
v_buckets_140_ = lean_ctor_get(v_m_136_, 1);
v___x_141_ = lean_array_get_size(v_buckets_140_);
v___x_142_ = lean_uint64_of_nat(v_a_137_);
v___x_143_ = 32ULL;
v___x_144_ = lean_uint64_shift_right(v___x_142_, v___x_143_);
v_fold_145_ = lean_uint64_xor(v___x_142_, v___x_144_);
v___x_146_ = 16ULL;
v___x_147_ = lean_uint64_shift_right(v_fold_145_, v___x_146_);
v___x_148_ = lean_uint64_xor(v_fold_145_, v___x_147_);
v___x_149_ = lean_uint64_to_usize(v___x_148_);
v___x_150_ = lean_usize_of_nat(v___x_141_);
v___x_151_ = ((size_t)1ULL);
v___x_152_ = lean_usize_sub(v___x_150_, v___x_151_);
v___x_153_ = lean_usize_land(v___x_149_, v___x_152_);
v_bkt_154_ = lean_array_uget_borrowed(v_buckets_140_, v___x_153_);
v___x_155_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Meta_HaveTelescope_0__Lean_Meta_getHaveTelescopeInfo_collect_spec__0_spec__0___redArg(v_a_137_, v_bkt_154_);
if (v___x_155_ == 0)
{
lean_object* v___x_157_; uint8_t v_isShared_158_; uint8_t v_isSharedCheck_176_; 
lean_inc_ref(v_buckets_140_);
lean_inc(v_size_139_);
v_isSharedCheck_176_ = !lean_is_exclusive(v_m_136_);
if (v_isSharedCheck_176_ == 0)
{
lean_object* v_unused_177_; lean_object* v_unused_178_; 
v_unused_177_ = lean_ctor_get(v_m_136_, 1);
lean_dec(v_unused_177_);
v_unused_178_ = lean_ctor_get(v_m_136_, 0);
lean_dec(v_unused_178_);
v___x_157_ = v_m_136_;
v_isShared_158_ = v_isSharedCheck_176_;
goto v_resetjp_156_;
}
else
{
lean_dec(v_m_136_);
v___x_157_ = lean_box(0);
v_isShared_158_ = v_isSharedCheck_176_;
goto v_resetjp_156_;
}
v_resetjp_156_:
{
lean_object* v___x_159_; lean_object* v_size_x27_160_; lean_object* v___x_161_; lean_object* v_buckets_x27_162_; lean_object* v___x_163_; lean_object* v___x_164_; lean_object* v___x_165_; lean_object* v___x_166_; lean_object* v___x_167_; uint8_t v___x_168_; 
v___x_159_ = lean_unsigned_to_nat(1u);
v_size_x27_160_ = lean_nat_add(v_size_139_, v___x_159_);
lean_dec(v_size_139_);
lean_inc(v_bkt_154_);
v___x_161_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_161_, 0, v_a_137_);
lean_ctor_set(v___x_161_, 1, v_b_138_);
lean_ctor_set(v___x_161_, 2, v_bkt_154_);
v_buckets_x27_162_ = lean_array_uset(v_buckets_140_, v___x_153_, v___x_161_);
v___x_163_ = lean_unsigned_to_nat(4u);
v___x_164_ = lean_nat_mul(v_size_x27_160_, v___x_163_);
v___x_165_ = lean_unsigned_to_nat(3u);
v___x_166_ = lean_nat_div(v___x_164_, v___x_165_);
lean_dec(v___x_164_);
v___x_167_ = lean_array_get_size(v_buckets_x27_162_);
v___x_168_ = lean_nat_dec_le(v___x_166_, v___x_167_);
lean_dec(v___x_166_);
if (v___x_168_ == 0)
{
lean_object* v_val_169_; lean_object* v___x_171_; 
v_val_169_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Meta_HaveTelescope_0__Lean_Meta_getHaveTelescopeInfo_collect_spec__0_spec__1___redArg(v_buckets_x27_162_);
if (v_isShared_158_ == 0)
{
lean_ctor_set(v___x_157_, 1, v_val_169_);
lean_ctor_set(v___x_157_, 0, v_size_x27_160_);
v___x_171_ = v___x_157_;
goto v_reusejp_170_;
}
else
{
lean_object* v_reuseFailAlloc_172_; 
v_reuseFailAlloc_172_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_172_, 0, v_size_x27_160_);
lean_ctor_set(v_reuseFailAlloc_172_, 1, v_val_169_);
v___x_171_ = v_reuseFailAlloc_172_;
goto v_reusejp_170_;
}
v_reusejp_170_:
{
return v___x_171_;
}
}
else
{
lean_object* v___x_174_; 
if (v_isShared_158_ == 0)
{
lean_ctor_set(v___x_157_, 1, v_buckets_x27_162_);
lean_ctor_set(v___x_157_, 0, v_size_x27_160_);
v___x_174_ = v___x_157_;
goto v_reusejp_173_;
}
else
{
lean_object* v_reuseFailAlloc_175_; 
v_reuseFailAlloc_175_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_175_, 0, v_size_x27_160_);
lean_ctor_set(v_reuseFailAlloc_175_, 1, v_buckets_x27_162_);
v___x_174_ = v_reuseFailAlloc_175_;
goto v_reusejp_173_;
}
v_reusejp_173_:
{
return v___x_174_;
}
}
}
}
else
{
lean_dec(v_b_138_);
lean_dec(v_a_137_);
return v_m_136_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Lean_Meta_HaveTelescope_0__Lean_Meta_getHaveTelescopeInfo_collect_spec__1(lean_object* v_numHaves_179_, lean_object* v_x_180_, lean_object* v_x_181_){
_start:
{
if (!lean_is_scalar(v_x_181_))
{
lean_object* v_key_182_; lean_object* v_tail_183_; lean_object* v___x_184_; lean_object* v___x_185_; lean_object* v___x_186_; lean_object* v___x_187_; lean_object* v___x_188_; 
v_key_182_ = lean_ctor_get(v_x_181_, 0);
v_tail_183_ = lean_ctor_get(v_x_181_, 2);
v___x_184_ = lean_nat_sub(v_numHaves_179_, v_key_182_);
v___x_185_ = lean_unsigned_to_nat(1u);
v___x_186_ = lean_nat_sub(v___x_184_, v___x_185_);
lean_dec(v___x_184_);
v___x_187_ = lean_box(0);
v___x_188_ = l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Meta_HaveTelescope_0__Lean_Meta_getHaveTelescopeInfo_collect_spec__0___redArg(v_x_180_, v___x_186_, v___x_187_);
v_x_180_ = v___x_188_;
v_x_181_ = v_tail_183_;
goto _start;
}
else
{
return v_x_180_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Lean_Meta_HaveTelescope_0__Lean_Meta_getHaveTelescopeInfo_collect_spec__1___boxed(lean_object* v_numHaves_190_, lean_object* v_x_191_, lean_object* v_x_192_){
_start:
{
lean_object* v_res_193_; 
v_res_193_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Lean_Meta_HaveTelescope_0__Lean_Meta_getHaveTelescopeInfo_collect_spec__1(v_numHaves_190_, v_x_191_, v_x_192_);
lean_dec(v_x_192_);
lean_dec(v_numHaves_190_);
return v_res_193_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Meta_HaveTelescope_0__Lean_Meta_getHaveTelescopeInfo_collect_spec__2(lean_object* v_numHaves_194_, lean_object* v_as_195_, size_t v_i_196_, size_t v_stop_197_, lean_object* v_b_198_){
_start:
{
uint8_t v___x_199_; 
v___x_199_ = lean_usize_dec_eq(v_i_196_, v_stop_197_);
if (v___x_199_ == 0)
{
lean_object* v___x_200_; lean_object* v___x_201_; size_t v___x_202_; size_t v___x_203_; 
v___x_200_ = lean_array_uget_borrowed(v_as_195_, v_i_196_);
v___x_201_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Lean_Meta_HaveTelescope_0__Lean_Meta_getHaveTelescopeInfo_collect_spec__1(v_numHaves_194_, v_b_198_, v___x_200_);
v___x_202_ = ((size_t)1ULL);
v___x_203_ = lean_usize_add(v_i_196_, v___x_202_);
v_i_196_ = v___x_203_;
v_b_198_ = v___x_201_;
goto _start;
}
else
{
return v_b_198_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Meta_HaveTelescope_0__Lean_Meta_getHaveTelescopeInfo_collect_spec__2___boxed(lean_object* v_numHaves_205_, lean_object* v_as_206_, lean_object* v_i_207_, lean_object* v_stop_208_, lean_object* v_b_209_){
_start:
{
size_t v_i_boxed_210_; size_t v_stop_boxed_211_; lean_object* v_res_212_; 
v_i_boxed_210_ = lean_unbox_usize(v_i_207_);
lean_dec(v_i_207_);
v_stop_boxed_211_ = lean_unbox_usize(v_stop_208_);
lean_dec(v_stop_208_);
v_res_212_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Meta_HaveTelescope_0__Lean_Meta_getHaveTelescopeInfo_collect_spec__2(v_numHaves_205_, v_as_206_, v_i_boxed_210_, v_stop_boxed_211_, v_b_209_);
lean_dec_ref(v_as_206_);
lean_dec(v_numHaves_205_);
return v_res_212_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_getHaveTelescopeInfo_collect___lam__0(lean_object* v_numHaves_213_, lean_object* v_a_214_){
_start:
{
lean_object* v___x_215_; lean_object* v___x_216_; lean_object* v___x_217_; lean_object* v_buckets_218_; lean_object* v___x_219_; uint8_t v___x_220_; 
v___x_215_ = lean_unsigned_to_nat(0u);
v___x_216_ = lean_obj_once(&l_Lean_Meta_instInhabitedHaveInfo_default___closed__1, &l_Lean_Meta_instInhabitedHaveInfo_default___closed__1_once, _init_l_Lean_Meta_instInhabitedHaveInfo_default___closed__1);
v___x_217_ = l_Lean_Expr_collectLooseBVars(v_a_214_, v___x_215_);
v_buckets_218_ = lean_ctor_get(v___x_217_, 1);
lean_inc_ref(v_buckets_218_);
lean_dec_ref(v___x_217_);
v___x_219_ = lean_array_get_size(v_buckets_218_);
v___x_220_ = lean_nat_dec_lt(v___x_215_, v___x_219_);
if (v___x_220_ == 0)
{
lean_dec_ref(v_buckets_218_);
return v___x_216_;
}
else
{
size_t v___x_221_; size_t v___x_222_; lean_object* v___x_223_; 
v___x_221_ = ((size_t)0ULL);
v___x_222_ = lean_usize_of_nat(v___x_219_);
v___x_223_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Meta_HaveTelescope_0__Lean_Meta_getHaveTelescopeInfo_collect_spec__2(v_numHaves_213_, v_buckets_218_, v___x_221_, v___x_222_, v___x_216_);
lean_dec_ref(v_buckets_218_);
return v___x_223_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_getHaveTelescopeInfo_collect___lam__0___boxed(lean_object* v_numHaves_224_, lean_object* v_a_225_){
_start:
{
lean_object* v_res_226_; 
v_res_226_ = l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_getHaveTelescopeInfo_collect___lam__0(v_numHaves_224_, v_a_225_);
lean_dec(v_numHaves_224_);
return v_res_226_;
}
}
LEAN_EXPORT uint8_t l_Std_DTreeMap_Internal_Impl_contains___at___00__private_Lean_Meta_HaveTelescope_0__Lean_Meta_getHaveTelescopeInfo_collect_spec__3___redArg(lean_object* v_k_227_, lean_object* v_t_228_){
_start:
{
if (!lean_is_scalar(v_t_228_))
{
lean_object* v_k_229_; lean_object* v_l_230_; lean_object* v_r_231_; uint8_t v___x_232_; 
v_k_229_ = lean_ctor_get(v_t_228_, 1);
v_l_230_ = lean_ctor_get(v_t_228_, 3);
v_r_231_ = lean_ctor_get(v_t_228_, 4);
v___x_232_ = l___private_Lean_Data_Name_0__Lean_Name_quickCmpImpl(v_k_227_, v_k_229_);
switch(v___x_232_)
{
case 0:
{
v_t_228_ = v_l_230_;
goto _start;
}
case 1:
{
uint8_t v___x_234_; 
v___x_234_ = 1;
return v___x_234_;
}
case 2:
{
v_t_228_ = v_r_231_;
goto _start;
}
default: LEAN_UNREACHABLE();
}
}
else
{
uint8_t v___x_236_; 
v___x_236_ = 0;
return v___x_236_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_contains___at___00__private_Lean_Meta_HaveTelescope_0__Lean_Meta_getHaveTelescopeInfo_collect_spec__3___redArg___boxed(lean_object* v_k_237_, lean_object* v_t_238_){
_start:
{
uint8_t v_res_239_; lean_object* v_r_240_; 
v_res_239_ = l_Std_DTreeMap_Internal_Impl_contains___at___00__private_Lean_Meta_HaveTelescope_0__Lean_Meta_getHaveTelescopeInfo_collect_spec__3___redArg(v_k_237_, v_t_238_);
lean_dec(v_t_238_);
lean_dec(v_k_237_);
v_r_240_ = lean_box(v_res_239_);
return v_r_240_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Nat_Fold_0__Nat_foldTR_loop___at___00__private_Lean_Meta_HaveTelescope_0__Lean_Meta_getHaveTelescopeInfo_collect_spec__4___redArg(lean_object* v_fvars_241_, lean_object* v___x_242_, lean_object* v_n_243_, lean_object* v_j_244_, lean_object* v_a_245_){
_start:
{
lean_object* v_zero_246_; uint8_t v_isZero_247_; 
v_zero_246_ = lean_unsigned_to_nat(0u);
v_isZero_247_ = lean_nat_dec_eq(v_j_244_, v_zero_246_);
if (v_isZero_247_ == 1)
{
lean_dec(v_j_244_);
return v_a_245_;
}
else
{
lean_object* v_one_248_; lean_object* v_n_249_; lean_object* v___x_250_; lean_object* v___x_251_; lean_object* v___x_252_; uint8_t v___x_253_; 
v_one_248_ = lean_unsigned_to_nat(1u);
v_n_249_ = lean_nat_sub(v_j_244_, v_one_248_);
v___x_250_ = lean_nat_sub(v_n_243_, v_j_244_);
lean_dec(v_j_244_);
v___x_251_ = lean_array_fget_borrowed(v_fvars_241_, v___x_250_);
v___x_252_ = l_Lean_Expr_fvarId_x21(v___x_251_);
v___x_253_ = l_Std_DTreeMap_Internal_Impl_contains___at___00__private_Lean_Meta_HaveTelescope_0__Lean_Meta_getHaveTelescopeInfo_collect_spec__3___redArg(v___x_252_, v___x_242_);
lean_dec(v___x_252_);
if (v___x_253_ == 0)
{
lean_dec(v___x_250_);
v_j_244_ = v_n_249_;
goto _start;
}
else
{
lean_object* v___x_255_; lean_object* v___x_256_; 
v___x_255_ = lean_box(0);
v___x_256_ = l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Meta_HaveTelescope_0__Lean_Meta_getHaveTelescopeInfo_collect_spec__0___redArg(v_a_245_, v___x_250_, v___x_255_);
v_j_244_ = v_n_249_;
v_a_245_ = v___x_256_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Nat_Fold_0__Nat_foldTR_loop___at___00__private_Lean_Meta_HaveTelescope_0__Lean_Meta_getHaveTelescopeInfo_collect_spec__4___redArg___boxed(lean_object* v_fvars_258_, lean_object* v___x_259_, lean_object* v_n_260_, lean_object* v_j_261_, lean_object* v_a_262_){
_start:
{
lean_object* v_res_263_; 
v_res_263_ = l___private_Init_Data_Nat_Fold_0__Nat_foldTR_loop___at___00__private_Lean_Meta_HaveTelescope_0__Lean_Meta_getHaveTelescopeInfo_collect_spec__4___redArg(v_fvars_258_, v___x_259_, v_n_260_, v_j_261_, v_a_262_);
lean_dec(v_n_260_);
lean_dec(v___x_259_);
lean_dec_ref(v_fvars_258_);
return v_res_263_;
}
}
static lean_object* _init_l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_getHaveTelescopeInfo_collect___lam__1___closed__1(void){
_start:
{
lean_object* v___x_266_; lean_object* v___x_267_; lean_object* v___x_268_; 
v___x_266_ = ((lean_object*)(l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_getHaveTelescopeInfo_collect___lam__1___closed__0));
v___x_267_ = lean_box(1);
v___x_268_ = l_Lean_CollectFVars_State_ofFVarSet(v___x_267_, v___x_266_);
return v___x_268_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_getHaveTelescopeInfo_collect___lam__1(lean_object* v_body_269_, lean_object* v_fvars_270_, lean_object* v_info_271_, lean_object* v_bodyDeps_272_, lean_object* v___y_273_, lean_object* v___y_274_, lean_object* v___y_275_, lean_object* v___y_276_){
_start:
{
lean_object* v___x_278_; 
lean_inc_ref(v_body_269_);
v___x_278_ = lean_infer_type(v_body_269_, v___y_273_, v___y_274_, v___y_275_, v___y_276_);
if (lean_ptr_tag(v___x_278_) == 0)
{
lean_object* v_a_279_; lean_object* v___x_280_; 
v_a_279_ = lean_ctor_get(v___x_278_, 0);
lean_inc_n(v_a_279_, 2);
lean_dec_ref_known(v___x_278_, 1);
v___x_280_ = l_Lean_Meta_getLevel(v_a_279_, v___y_273_, v___y_274_, v___y_275_, v___y_276_);
if (lean_ptr_tag(v___x_280_) == 0)
{
lean_object* v_a_281_; lean_object* v___x_283_; uint8_t v_isShared_284_; uint8_t v_isSharedCheck_307_; 
v_a_281_ = lean_ctor_get(v___x_280_, 0);
v_isSharedCheck_307_ = !lean_is_exclusive(v___x_280_);
if (v_isSharedCheck_307_ == 0)
{
v___x_283_ = v___x_280_;
v_isShared_284_ = v_isSharedCheck_307_;
goto v_resetjp_282_;
}
else
{
lean_inc(v_a_281_);
lean_dec(v___x_280_);
v___x_283_ = lean_box(0);
v_isShared_284_ = v_isSharedCheck_307_;
goto v_resetjp_282_;
}
v_resetjp_282_:
{
lean_object* v___x_285_; lean_object* v___x_286_; lean_object* v_fvarSet_287_; lean_object* v___x_288_; lean_object* v___x_289_; lean_object* v___x_290_; lean_object* v_haveInfo_291_; lean_object* v___x_293_; uint8_t v_isShared_294_; uint8_t v_isSharedCheck_301_; 
v___x_285_ = lean_obj_once(&l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_getHaveTelescopeInfo_collect___lam__1___closed__1, &l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_getHaveTelescopeInfo_collect___lam__1___closed__1_once, _init_l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_getHaveTelescopeInfo_collect___lam__1___closed__1);
lean_inc(v_a_279_);
v___x_286_ = l_Lean_collectFVars(v___x_285_, v_a_279_);
v_fvarSet_287_ = lean_ctor_get(v___x_286_, 1);
lean_inc(v_fvarSet_287_);
lean_dec_ref(v___x_286_);
v___x_288_ = lean_array_get_size(v_fvars_270_);
v___x_289_ = lean_obj_once(&l_Lean_Meta_instInhabitedHaveInfo_default___closed__1, &l_Lean_Meta_instInhabitedHaveInfo_default___closed__1_once, _init_l_Lean_Meta_instInhabitedHaveInfo_default___closed__1);
v___x_290_ = l___private_Init_Data_Nat_Fold_0__Nat_foldTR_loop___at___00__private_Lean_Meta_HaveTelescope_0__Lean_Meta_getHaveTelescopeInfo_collect_spec__4___redArg(v_fvars_270_, v_fvarSet_287_, v___x_288_, v___x_288_, v___x_289_);
lean_dec(v_fvarSet_287_);
v_haveInfo_291_ = lean_ctor_get(v_info_271_, 0);
v_isSharedCheck_301_ = !lean_is_exclusive(v_info_271_);
if (v_isSharedCheck_301_ == 0)
{
lean_object* v_unused_302_; lean_object* v_unused_303_; lean_object* v_unused_304_; lean_object* v_unused_305_; lean_object* v_unused_306_; 
v_unused_302_ = lean_ctor_get(v_info_271_, 5);
lean_dec(v_unused_302_);
v_unused_303_ = lean_ctor_get(v_info_271_, 4);
lean_dec(v_unused_303_);
v_unused_304_ = lean_ctor_get(v_info_271_, 3);
lean_dec(v_unused_304_);
v_unused_305_ = lean_ctor_get(v_info_271_, 2);
lean_dec(v_unused_305_);
v_unused_306_ = lean_ctor_get(v_info_271_, 1);
lean_dec(v_unused_306_);
v___x_293_ = v_info_271_;
v_isShared_294_ = v_isSharedCheck_301_;
goto v_resetjp_292_;
}
else
{
lean_inc(v_haveInfo_291_);
lean_dec(v_info_271_);
v___x_293_ = lean_box(0);
v_isShared_294_ = v_isSharedCheck_301_;
goto v_resetjp_292_;
}
v_resetjp_292_:
{
lean_object* v___x_296_; 
if (v_isShared_294_ == 0)
{
lean_ctor_set(v___x_293_, 5, v_a_281_);
lean_ctor_set(v___x_293_, 4, v_a_279_);
lean_ctor_set(v___x_293_, 3, v_body_269_);
lean_ctor_set(v___x_293_, 2, v___x_290_);
lean_ctor_set(v___x_293_, 1, v_bodyDeps_272_);
v___x_296_ = v___x_293_;
goto v_reusejp_295_;
}
else
{
lean_object* v_reuseFailAlloc_300_; 
v_reuseFailAlloc_300_ = lean_alloc_ctor(0, 6, 0);
lean_ctor_set(v_reuseFailAlloc_300_, 0, v_haveInfo_291_);
lean_ctor_set(v_reuseFailAlloc_300_, 1, v_bodyDeps_272_);
lean_ctor_set(v_reuseFailAlloc_300_, 2, v___x_290_);
lean_ctor_set(v_reuseFailAlloc_300_, 3, v_body_269_);
lean_ctor_set(v_reuseFailAlloc_300_, 4, v_a_279_);
lean_ctor_set(v_reuseFailAlloc_300_, 5, v_a_281_);
v___x_296_ = v_reuseFailAlloc_300_;
goto v_reusejp_295_;
}
v_reusejp_295_:
{
lean_object* v___x_298_; 
if (v_isShared_284_ == 0)
{
lean_ctor_set(v___x_283_, 0, v___x_296_);
v___x_298_ = v___x_283_;
goto v_reusejp_297_;
}
else
{
lean_object* v_reuseFailAlloc_299_; 
v_reuseFailAlloc_299_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_299_, 0, v___x_296_);
v___x_298_ = v_reuseFailAlloc_299_;
goto v_reusejp_297_;
}
v_reusejp_297_:
{
return v___x_298_;
}
}
}
}
}
else
{
lean_object* v_a_308_; lean_object* v___x_310_; uint8_t v_isShared_311_; uint8_t v_isSharedCheck_315_; 
lean_dec(v_a_279_);
lean_dec_ref(v_bodyDeps_272_);
lean_dec_ref(v_info_271_);
lean_dec_ref(v_body_269_);
v_a_308_ = lean_ctor_get(v___x_280_, 0);
v_isSharedCheck_315_ = !lean_is_exclusive(v___x_280_);
if (v_isSharedCheck_315_ == 0)
{
v___x_310_ = v___x_280_;
v_isShared_311_ = v_isSharedCheck_315_;
goto v_resetjp_309_;
}
else
{
lean_inc(v_a_308_);
lean_dec(v___x_280_);
v___x_310_ = lean_box(0);
v_isShared_311_ = v_isSharedCheck_315_;
goto v_resetjp_309_;
}
v_resetjp_309_:
{
lean_object* v___x_313_; 
if (v_isShared_311_ == 0)
{
v___x_313_ = v___x_310_;
goto v_reusejp_312_;
}
else
{
lean_object* v_reuseFailAlloc_314_; 
v_reuseFailAlloc_314_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_314_, 0, v_a_308_);
v___x_313_ = v_reuseFailAlloc_314_;
goto v_reusejp_312_;
}
v_reusejp_312_:
{
return v___x_313_;
}
}
}
}
else
{
lean_object* v_a_316_; lean_object* v___x_318_; uint8_t v_isShared_319_; uint8_t v_isSharedCheck_323_; 
lean_dec_ref(v_bodyDeps_272_);
lean_dec_ref(v_info_271_);
lean_dec_ref(v_body_269_);
v_a_316_ = lean_ctor_get(v___x_278_, 0);
v_isSharedCheck_323_ = !lean_is_exclusive(v___x_278_);
if (v_isSharedCheck_323_ == 0)
{
v___x_318_ = v___x_278_;
v_isShared_319_ = v_isSharedCheck_323_;
goto v_resetjp_317_;
}
else
{
lean_inc(v_a_316_);
lean_dec(v___x_278_);
v___x_318_ = lean_box(0);
v_isShared_319_ = v_isSharedCheck_323_;
goto v_resetjp_317_;
}
v_resetjp_317_:
{
lean_object* v___x_321_; 
if (v_isShared_319_ == 0)
{
v___x_321_ = v___x_318_;
goto v_reusejp_320_;
}
else
{
lean_object* v_reuseFailAlloc_322_; 
v_reuseFailAlloc_322_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_322_, 0, v_a_316_);
v___x_321_ = v_reuseFailAlloc_322_;
goto v_reusejp_320_;
}
v_reusejp_320_:
{
return v___x_321_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_getHaveTelescopeInfo_collect___lam__1___boxed(lean_object* v_body_324_, lean_object* v_fvars_325_, lean_object* v_info_326_, lean_object* v_bodyDeps_327_, lean_object* v___y_328_, lean_object* v___y_329_, lean_object* v___y_330_, lean_object* v___y_331_, lean_object* v___y_332_){
_start:
{
lean_object* v_res_333_; 
v_res_333_ = l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_getHaveTelescopeInfo_collect___lam__1(v_body_324_, v_fvars_325_, v_info_326_, v_bodyDeps_327_, v___y_328_, v___y_329_, v___y_330_, v___y_331_);
lean_dec(v___y_331_);
lean_dec_ref(v___y_330_);
lean_dec(v___y_329_);
lean_dec_ref(v___y_328_);
lean_dec_ref(v_fvars_325_);
return v_res_333_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkFreshId___at___00Lean_mkFreshFVarId___at___00__private_Lean_Meta_HaveTelescope_0__Lean_Meta_getHaveTelescopeInfo_collect_spec__6_spec__8___redArg(lean_object* v___y_334_){
_start:
{
lean_object* v___x_336_; lean_object* v_ngen_337_; lean_object* v_namePrefix_338_; lean_object* v_idx_339_; lean_object* v___x_341_; uint8_t v_isShared_342_; uint8_t v_isSharedCheck_369_; 
v___x_336_ = lean_st_ref_get(v___y_334_);
v_ngen_337_ = lean_ctor_get(v___x_336_, 2);
lean_inc_ref(v_ngen_337_);
lean_dec(v___x_336_);
v_namePrefix_338_ = lean_ctor_get(v_ngen_337_, 0);
v_idx_339_ = lean_ctor_get(v_ngen_337_, 1);
v_isSharedCheck_369_ = !lean_is_exclusive(v_ngen_337_);
if (v_isSharedCheck_369_ == 0)
{
v___x_341_ = v_ngen_337_;
v_isShared_342_ = v_isSharedCheck_369_;
goto v_resetjp_340_;
}
else
{
lean_inc(v_idx_339_);
lean_inc(v_namePrefix_338_);
lean_dec(v_ngen_337_);
v___x_341_ = lean_box(0);
v_isShared_342_ = v_isSharedCheck_369_;
goto v_resetjp_340_;
}
v_resetjp_340_:
{
lean_object* v_r_343_; lean_object* v___x_344_; lean_object* v___x_345_; lean_object* v___x_347_; 
lean_inc(v_idx_339_);
lean_inc(v_namePrefix_338_);
v_r_343_ = l_Lean_Name_num___override(v_namePrefix_338_, v_idx_339_);
v___x_344_ = lean_unsigned_to_nat(1u);
v___x_345_ = lean_nat_add(v_idx_339_, v___x_344_);
lean_dec(v_idx_339_);
if (v_isShared_342_ == 0)
{
lean_ctor_set(v___x_341_, 1, v___x_345_);
v___x_347_ = v___x_341_;
goto v_reusejp_346_;
}
else
{
lean_object* v_reuseFailAlloc_368_; 
v_reuseFailAlloc_368_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_368_, 0, v_namePrefix_338_);
lean_ctor_set(v_reuseFailAlloc_368_, 1, v___x_345_);
v___x_347_ = v_reuseFailAlloc_368_;
goto v_reusejp_346_;
}
v_reusejp_346_:
{
lean_object* v___x_348_; lean_object* v_env_349_; lean_object* v_nextMacroScope_350_; lean_object* v_auxDeclNGen_351_; lean_object* v_traceState_352_; lean_object* v_cache_353_; lean_object* v_recordedDeps_354_; lean_object* v_messages_355_; lean_object* v_infoState_356_; lean_object* v_snapshotTasks_357_; lean_object* v___x_359_; uint8_t v_isShared_360_; uint8_t v_isSharedCheck_366_; 
v___x_348_ = lean_st_ref_take(v___y_334_);
v_env_349_ = lean_ctor_get(v___x_348_, 0);
v_nextMacroScope_350_ = lean_ctor_get(v___x_348_, 1);
v_auxDeclNGen_351_ = lean_ctor_get(v___x_348_, 3);
v_traceState_352_ = lean_ctor_get(v___x_348_, 4);
v_cache_353_ = lean_ctor_get(v___x_348_, 5);
v_recordedDeps_354_ = lean_ctor_get(v___x_348_, 6);
v_messages_355_ = lean_ctor_get(v___x_348_, 7);
v_infoState_356_ = lean_ctor_get(v___x_348_, 8);
v_snapshotTasks_357_ = lean_ctor_get(v___x_348_, 9);
v_isSharedCheck_366_ = !lean_is_exclusive(v___x_348_);
if (v_isSharedCheck_366_ == 0)
{
lean_object* v_unused_367_; 
v_unused_367_ = lean_ctor_get(v___x_348_, 2);
lean_dec(v_unused_367_);
v___x_359_ = v___x_348_;
v_isShared_360_ = v_isSharedCheck_366_;
goto v_resetjp_358_;
}
else
{
lean_inc(v_snapshotTasks_357_);
lean_inc(v_infoState_356_);
lean_inc(v_messages_355_);
lean_inc(v_recordedDeps_354_);
lean_inc(v_cache_353_);
lean_inc(v_traceState_352_);
lean_inc(v_auxDeclNGen_351_);
lean_inc(v_nextMacroScope_350_);
lean_inc(v_env_349_);
lean_dec(v___x_348_);
v___x_359_ = lean_box(0);
v_isShared_360_ = v_isSharedCheck_366_;
goto v_resetjp_358_;
}
v_resetjp_358_:
{
lean_object* v___x_362_; 
if (v_isShared_360_ == 0)
{
lean_ctor_set(v___x_359_, 2, v___x_347_);
v___x_362_ = v___x_359_;
goto v_reusejp_361_;
}
else
{
lean_object* v_reuseFailAlloc_365_; 
v_reuseFailAlloc_365_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_365_, 0, v_env_349_);
lean_ctor_set(v_reuseFailAlloc_365_, 1, v_nextMacroScope_350_);
lean_ctor_set(v_reuseFailAlloc_365_, 2, v___x_347_);
lean_ctor_set(v_reuseFailAlloc_365_, 3, v_auxDeclNGen_351_);
lean_ctor_set(v_reuseFailAlloc_365_, 4, v_traceState_352_);
lean_ctor_set(v_reuseFailAlloc_365_, 5, v_cache_353_);
lean_ctor_set(v_reuseFailAlloc_365_, 6, v_recordedDeps_354_);
lean_ctor_set(v_reuseFailAlloc_365_, 7, v_messages_355_);
lean_ctor_set(v_reuseFailAlloc_365_, 8, v_infoState_356_);
lean_ctor_set(v_reuseFailAlloc_365_, 9, v_snapshotTasks_357_);
v___x_362_ = v_reuseFailAlloc_365_;
goto v_reusejp_361_;
}
v_reusejp_361_:
{
lean_object* v___x_363_; lean_object* v___x_364_; 
v___x_363_ = lean_st_ref_put(v___y_334_, v___x_362_);
v___x_364_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_364_, 0, v_r_343_);
return v___x_364_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_mkFreshId___at___00Lean_mkFreshFVarId___at___00__private_Lean_Meta_HaveTelescope_0__Lean_Meta_getHaveTelescopeInfo_collect_spec__6_spec__8___redArg___boxed(lean_object* v___y_370_, lean_object* v___y_371_){
_start:
{
lean_object* v_res_372_; 
v_res_372_ = l_Lean_mkFreshId___at___00Lean_mkFreshFVarId___at___00__private_Lean_Meta_HaveTelescope_0__Lean_Meta_getHaveTelescopeInfo_collect_spec__6_spec__8___redArg(v___y_370_);
lean_dec(v___y_370_);
return v_res_372_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkFreshFVarId___at___00__private_Lean_Meta_HaveTelescope_0__Lean_Meta_getHaveTelescopeInfo_collect_spec__6(lean_object* v___y_373_, lean_object* v___y_374_, lean_object* v___y_375_, lean_object* v___y_376_){
_start:
{
lean_object* v___x_378_; lean_object* v_a_379_; lean_object* v___x_381_; uint8_t v_isShared_382_; uint8_t v_isSharedCheck_386_; 
v___x_378_ = l_Lean_mkFreshId___at___00Lean_mkFreshFVarId___at___00__private_Lean_Meta_HaveTelescope_0__Lean_Meta_getHaveTelescopeInfo_collect_spec__6_spec__8___redArg(v___y_376_);
v_a_379_ = lean_ctor_get(v___x_378_, 0);
v_isSharedCheck_386_ = !lean_is_exclusive(v___x_378_);
if (v_isSharedCheck_386_ == 0)
{
v___x_381_ = v___x_378_;
v_isShared_382_ = v_isSharedCheck_386_;
goto v_resetjp_380_;
}
else
{
lean_inc(v_a_379_);
lean_dec(v___x_378_);
v___x_381_ = lean_box(0);
v_isShared_382_ = v_isSharedCheck_386_;
goto v_resetjp_380_;
}
v_resetjp_380_:
{
lean_object* v___x_384_; 
if (v_isShared_382_ == 0)
{
v___x_384_ = v___x_381_;
goto v_reusejp_383_;
}
else
{
lean_object* v_reuseFailAlloc_385_; 
v_reuseFailAlloc_385_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_385_, 0, v_a_379_);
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
LEAN_EXPORT lean_object* l_Lean_mkFreshFVarId___at___00__private_Lean_Meta_HaveTelescope_0__Lean_Meta_getHaveTelescopeInfo_collect_spec__6___boxed(lean_object* v___y_387_, lean_object* v___y_388_, lean_object* v___y_389_, lean_object* v___y_390_, lean_object* v___y_391_){
_start:
{
lean_object* v_res_392_; 
v_res_392_ = l_Lean_mkFreshFVarId___at___00__private_Lean_Meta_HaveTelescope_0__Lean_Meta_getHaveTelescopeInfo_collect_spec__6(v___y_387_, v___y_388_, v___y_389_, v___y_390_);
lean_dec(v___y_390_);
lean_dec_ref(v___y_389_);
lean_dec(v___y_388_);
lean_dec_ref(v___y_387_);
return v_res_392_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_getHaveTelescopeInfo_collect(lean_object* v_e_393_, lean_object* v_numHaves_394_, lean_object* v_info_395_, lean_object* v_lctx_396_, lean_object* v_fvars_397_, lean_object* v_a_398_, lean_object* v_a_399_, lean_object* v_a_400_, lean_object* v_a_401_){
_start:
{
lean_object* v___y_404_; lean_object* v___y_405_; lean_object* v___y_406_; lean_object* v___y_407_; 
if (lean_ptr_tag(v_e_393_) == 8)
{
uint8_t v_nondep_412_; 
v_nondep_412_ = lean_ctor_get_uint8(v_e_393_, sizeof(void*)*4 + 8);
if (v_nondep_412_ == 1)
{
lean_object* v_declName_413_; lean_object* v_type_414_; lean_object* v_value_415_; lean_object* v_body_416_; lean_object* v_typeBackDeps_417_; lean_object* v_valueBackDeps_418_; lean_object* v_t_419_; lean_object* v_v_420_; lean_object* v___x_421_; lean_object* v___x_422_; 
v_declName_413_ = lean_ctor_get(v_e_393_, 0);
lean_inc(v_declName_413_);
v_type_414_ = lean_ctor_get(v_e_393_, 1);
lean_inc_ref_n(v_type_414_, 2);
v_value_415_ = lean_ctor_get(v_e_393_, 2);
lean_inc_ref_n(v_value_415_, 2);
v_body_416_ = lean_ctor_get(v_e_393_, 3);
lean_inc_ref(v_body_416_);
lean_dec_ref_known(v_e_393_, 4);
v_typeBackDeps_417_ = l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_getHaveTelescopeInfo_collect___lam__0(v_numHaves_394_, v_type_414_);
v_valueBackDeps_418_ = l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_getHaveTelescopeInfo_collect___lam__0(v_numHaves_394_, v_value_415_);
v_t_419_ = lean_expr_instantiate_rev(v_type_414_, v_fvars_397_);
lean_dec_ref(v_type_414_);
v_v_420_ = lean_expr_instantiate_rev(v_value_415_, v_fvars_397_);
lean_dec_ref(v_value_415_);
lean_inc_ref(v_t_419_);
v___x_421_ = lean_alloc_closure((void*)(l_Lean_Meta_getLevel___boxed), 6, 1);
lean_closure_set(v___x_421_, 0, v_t_419_);
lean_inc_ref(v_lctx_396_);
v___x_422_ = l_Lean_Meta_withLCtx_x27___at___00__private_Lean_Meta_HaveTelescope_0__Lean_Meta_getHaveTelescopeInfo_collect_spec__5___redArg(v_lctx_396_, v___x_421_, v_a_398_, v_a_399_, v_a_400_, v_a_401_);
if (lean_ptr_tag(v___x_422_) == 0)
{
lean_object* v_a_423_; lean_object* v___x_424_; 
v_a_423_ = lean_ctor_get(v___x_422_, 0);
lean_inc(v_a_423_);
lean_dec_ref_known(v___x_422_, 1);
v___x_424_ = l_Lean_mkFreshFVarId___at___00__private_Lean_Meta_HaveTelescope_0__Lean_Meta_getHaveTelescopeInfo_collect_spec__6(v_a_398_, v_a_399_, v_a_400_, v_a_401_);
if (lean_ptr_tag(v___x_424_) == 0)
{
lean_object* v_a_425_; lean_object* v_haveInfo_426_; lean_object* v_bodyDeps_427_; lean_object* v_bodyTypeDeps_428_; lean_object* v_body_429_; lean_object* v_bodyType_430_; lean_object* v_level_431_; lean_object* v___x_433_; uint8_t v_isShared_434_; uint8_t v_isSharedCheck_449_; 
v_a_425_ = lean_ctor_get(v___x_424_, 0);
lean_inc(v_a_425_);
lean_dec_ref_known(v___x_424_, 1);
v_haveInfo_426_ = lean_ctor_get(v_info_395_, 0);
v_bodyDeps_427_ = lean_ctor_get(v_info_395_, 1);
v_bodyTypeDeps_428_ = lean_ctor_get(v_info_395_, 2);
v_body_429_ = lean_ctor_get(v_info_395_, 3);
v_bodyType_430_ = lean_ctor_get(v_info_395_, 4);
v_level_431_ = lean_ctor_get(v_info_395_, 5);
v_isSharedCheck_449_ = !lean_is_exclusive(v_info_395_);
if (v_isSharedCheck_449_ == 0)
{
v___x_433_ = v_info_395_;
v_isShared_434_ = v_isSharedCheck_449_;
goto v_resetjp_432_;
}
else
{
lean_inc(v_level_431_);
lean_inc(v_bodyType_430_);
lean_inc(v_body_429_);
lean_inc(v_bodyTypeDeps_428_);
lean_inc(v_bodyDeps_427_);
lean_inc(v_haveInfo_426_);
lean_dec(v_info_395_);
v___x_433_ = lean_box(0);
v_isShared_434_ = v_isSharedCheck_449_;
goto v_resetjp_432_;
}
v_resetjp_432_:
{
lean_object* v___x_435_; uint8_t v___x_436_; lean_object* v___x_437_; lean_object* v___x_438_; lean_object* v___x_439_; lean_object* v___x_441_; 
v___x_435_ = lean_unsigned_to_nat(0u);
v___x_436_ = 0;
lean_inc(v_a_425_);
v___x_437_ = lean_alloc_ctor(1, 5, 2);
lean_ctor_set(v___x_437_, 0, v___x_435_);
lean_ctor_set(v___x_437_, 1, v_a_425_);
lean_ctor_set(v___x_437_, 2, v_declName_413_);
lean_ctor_set(v___x_437_, 3, v_t_419_);
lean_ctor_set(v___x_437_, 4, v_v_420_);
lean_ctor_set_uint8(v___x_437_, sizeof(void*)*5, v_nondep_412_);
lean_ctor_set_uint8(v___x_437_, sizeof(void*)*5 + 1, v___x_436_);
lean_inc_ref(v___x_437_);
v___x_438_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_438_, 0, v_typeBackDeps_417_);
lean_ctor_set(v___x_438_, 1, v_valueBackDeps_418_);
lean_ctor_set(v___x_438_, 2, v___x_437_);
lean_ctor_set(v___x_438_, 3, v_a_423_);
v___x_439_ = lean_array_push(v_haveInfo_426_, v___x_438_);
if (v_isShared_434_ == 0)
{
lean_ctor_set(v___x_433_, 0, v___x_439_);
v___x_441_ = v___x_433_;
goto v_reusejp_440_;
}
else
{
lean_object* v_reuseFailAlloc_448_; 
v_reuseFailAlloc_448_ = lean_alloc_ctor(0, 6, 0);
lean_ctor_set(v_reuseFailAlloc_448_, 0, v___x_439_);
lean_ctor_set(v_reuseFailAlloc_448_, 1, v_bodyDeps_427_);
lean_ctor_set(v_reuseFailAlloc_448_, 2, v_bodyTypeDeps_428_);
lean_ctor_set(v_reuseFailAlloc_448_, 3, v_body_429_);
lean_ctor_set(v_reuseFailAlloc_448_, 4, v_bodyType_430_);
lean_ctor_set(v_reuseFailAlloc_448_, 5, v_level_431_);
v___x_441_ = v_reuseFailAlloc_448_;
goto v_reusejp_440_;
}
v_reusejp_440_:
{
lean_object* v___x_442_; lean_object* v___x_443_; lean_object* v___x_444_; lean_object* v___x_445_; lean_object* v___x_446_; 
v___x_442_ = l_Lean_LocalContext_addDecl(v_lctx_396_, v___x_437_);
v___x_443_ = l_Lean_mkFVar(v_a_425_);
v___x_444_ = lean_array_push(v_fvars_397_, v___x_443_);
v___x_445_ = lean_unsigned_to_nat(1u);
v___x_446_ = lean_nat_add(v_numHaves_394_, v___x_445_);
lean_dec(v_numHaves_394_);
v_e_393_ = v_body_416_;
v_numHaves_394_ = v___x_446_;
v_info_395_ = v___x_441_;
v_lctx_396_ = v___x_442_;
v_fvars_397_ = v___x_444_;
goto _start;
}
}
}
else
{
lean_object* v_a_450_; lean_object* v___x_452_; uint8_t v_isShared_453_; uint8_t v_isSharedCheck_457_; 
lean_dec(v_a_423_);
lean_dec_ref(v_v_420_);
lean_dec_ref(v_t_419_);
lean_dec_ref(v_valueBackDeps_418_);
lean_dec_ref(v_typeBackDeps_417_);
lean_dec_ref(v_body_416_);
lean_dec(v_declName_413_);
lean_dec_ref(v_fvars_397_);
lean_dec_ref(v_lctx_396_);
lean_dec_ref(v_info_395_);
lean_dec(v_numHaves_394_);
v_a_450_ = lean_ctor_get(v___x_424_, 0);
v_isSharedCheck_457_ = !lean_is_exclusive(v___x_424_);
if (v_isSharedCheck_457_ == 0)
{
v___x_452_ = v___x_424_;
v_isShared_453_ = v_isSharedCheck_457_;
goto v_resetjp_451_;
}
else
{
lean_inc(v_a_450_);
lean_dec(v___x_424_);
v___x_452_ = lean_box(0);
v_isShared_453_ = v_isSharedCheck_457_;
goto v_resetjp_451_;
}
v_resetjp_451_:
{
lean_object* v___x_455_; 
if (v_isShared_453_ == 0)
{
v___x_455_ = v___x_452_;
goto v_reusejp_454_;
}
else
{
lean_object* v_reuseFailAlloc_456_; 
v_reuseFailAlloc_456_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_456_, 0, v_a_450_);
v___x_455_ = v_reuseFailAlloc_456_;
goto v_reusejp_454_;
}
v_reusejp_454_:
{
return v___x_455_;
}
}
}
}
else
{
lean_object* v_a_458_; lean_object* v___x_460_; uint8_t v_isShared_461_; uint8_t v_isSharedCheck_465_; 
lean_dec_ref(v_v_420_);
lean_dec_ref(v_t_419_);
lean_dec_ref(v_valueBackDeps_418_);
lean_dec_ref(v_typeBackDeps_417_);
lean_dec_ref(v_body_416_);
lean_dec(v_declName_413_);
lean_dec_ref(v_fvars_397_);
lean_dec_ref(v_lctx_396_);
lean_dec_ref(v_info_395_);
lean_dec(v_numHaves_394_);
v_a_458_ = lean_ctor_get(v___x_422_, 0);
v_isSharedCheck_465_ = !lean_is_exclusive(v___x_422_);
if (v_isSharedCheck_465_ == 0)
{
v___x_460_ = v___x_422_;
v_isShared_461_ = v_isSharedCheck_465_;
goto v_resetjp_459_;
}
else
{
lean_inc(v_a_458_);
lean_dec(v___x_422_);
v___x_460_ = lean_box(0);
v_isShared_461_ = v_isSharedCheck_465_;
goto v_resetjp_459_;
}
v_resetjp_459_:
{
lean_object* v___x_463_; 
if (v_isShared_461_ == 0)
{
v___x_463_ = v___x_460_;
goto v_reusejp_462_;
}
else
{
lean_object* v_reuseFailAlloc_464_; 
v_reuseFailAlloc_464_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_464_, 0, v_a_458_);
v___x_463_ = v_reuseFailAlloc_464_;
goto v_reusejp_462_;
}
v_reusejp_462_:
{
return v___x_463_;
}
}
}
}
else
{
v___y_404_ = v_a_398_;
v___y_405_ = v_a_399_;
v___y_406_ = v_a_400_;
v___y_407_ = v_a_401_;
goto v___jp_403_;
}
}
else
{
v___y_404_ = v_a_398_;
v___y_405_ = v_a_399_;
v___y_406_ = v_a_400_;
v___y_407_ = v_a_401_;
goto v___jp_403_;
}
v___jp_403_:
{
lean_object* v_bodyDeps_408_; lean_object* v_body_409_; lean_object* v___f_410_; lean_object* v___x_411_; 
lean_inc_ref(v_e_393_);
v_bodyDeps_408_ = l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_getHaveTelescopeInfo_collect___lam__0(v_numHaves_394_, v_e_393_);
lean_dec(v_numHaves_394_);
v_body_409_ = lean_expr_instantiate_rev(v_e_393_, v_fvars_397_);
lean_dec_ref(v_e_393_);
v___f_410_ = lean_alloc_closure((void*)(l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_getHaveTelescopeInfo_collect___lam__1___boxed), 9, 4);
lean_closure_set(v___f_410_, 0, v_body_409_);
lean_closure_set(v___f_410_, 1, v_fvars_397_);
lean_closure_set(v___f_410_, 2, v_info_395_);
lean_closure_set(v___f_410_, 3, v_bodyDeps_408_);
v___x_411_ = l_Lean_Meta_withLCtx_x27___at___00__private_Lean_Meta_HaveTelescope_0__Lean_Meta_getHaveTelescopeInfo_collect_spec__5___redArg(v_lctx_396_, v___f_410_, v___y_404_, v___y_405_, v___y_406_, v___y_407_);
return v___x_411_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_getHaveTelescopeInfo_collect___boxed(lean_object* v_e_466_, lean_object* v_numHaves_467_, lean_object* v_info_468_, lean_object* v_lctx_469_, lean_object* v_fvars_470_, lean_object* v_a_471_, lean_object* v_a_472_, lean_object* v_a_473_, lean_object* v_a_474_, lean_object* v_a_475_){
_start:
{
lean_object* v_res_476_; 
v_res_476_ = l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_getHaveTelescopeInfo_collect(v_e_466_, v_numHaves_467_, v_info_468_, v_lctx_469_, v_fvars_470_, v_a_471_, v_a_472_, v_a_473_, v_a_474_);
lean_dec(v_a_474_);
lean_dec_ref(v_a_473_);
lean_dec(v_a_472_);
lean_dec_ref(v_a_471_);
return v_res_476_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Meta_HaveTelescope_0__Lean_Meta_getHaveTelescopeInfo_collect_spec__0(lean_object* v_00_u03b2_477_, lean_object* v_m_478_, lean_object* v_a_479_, lean_object* v_b_480_){
_start:
{
lean_object* v___x_481_; 
v___x_481_ = l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Meta_HaveTelescope_0__Lean_Meta_getHaveTelescopeInfo_collect_spec__0___redArg(v_m_478_, v_a_479_, v_b_480_);
return v___x_481_;
}
}
LEAN_EXPORT uint8_t l_Std_DTreeMap_Internal_Impl_contains___at___00__private_Lean_Meta_HaveTelescope_0__Lean_Meta_getHaveTelescopeInfo_collect_spec__3(lean_object* v_00_u03b2_482_, lean_object* v_k_483_, lean_object* v_t_484_){
_start:
{
uint8_t v___x_485_; 
v___x_485_ = l_Std_DTreeMap_Internal_Impl_contains___at___00__private_Lean_Meta_HaveTelescope_0__Lean_Meta_getHaveTelescopeInfo_collect_spec__3___redArg(v_k_483_, v_t_484_);
return v___x_485_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_contains___at___00__private_Lean_Meta_HaveTelescope_0__Lean_Meta_getHaveTelescopeInfo_collect_spec__3___boxed(lean_object* v_00_u03b2_486_, lean_object* v_k_487_, lean_object* v_t_488_){
_start:
{
uint8_t v_res_489_; lean_object* v_r_490_; 
v_res_489_ = l_Std_DTreeMap_Internal_Impl_contains___at___00__private_Lean_Meta_HaveTelescope_0__Lean_Meta_getHaveTelescopeInfo_collect_spec__3(v_00_u03b2_486_, v_k_487_, v_t_488_);
lean_dec(v_t_488_);
lean_dec(v_k_487_);
v_r_490_ = lean_box(v_res_489_);
return v_r_490_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Nat_Fold_0__Nat_foldTR_loop___at___00__private_Lean_Meta_HaveTelescope_0__Lean_Meta_getHaveTelescopeInfo_collect_spec__4(lean_object* v_fvars_491_, lean_object* v___x_492_, lean_object* v_n_493_, lean_object* v_j_494_, lean_object* v_a_495_, lean_object* v_a_496_){
_start:
{
lean_object* v___x_497_; 
v___x_497_ = l___private_Init_Data_Nat_Fold_0__Nat_foldTR_loop___at___00__private_Lean_Meta_HaveTelescope_0__Lean_Meta_getHaveTelescopeInfo_collect_spec__4___redArg(v_fvars_491_, v___x_492_, v_n_493_, v_j_494_, v_a_496_);
return v___x_497_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Nat_Fold_0__Nat_foldTR_loop___at___00__private_Lean_Meta_HaveTelescope_0__Lean_Meta_getHaveTelescopeInfo_collect_spec__4___boxed(lean_object* v_fvars_498_, lean_object* v___x_499_, lean_object* v_n_500_, lean_object* v_j_501_, lean_object* v_a_502_, lean_object* v_a_503_){
_start:
{
lean_object* v_res_504_; 
v_res_504_ = l___private_Init_Data_Nat_Fold_0__Nat_foldTR_loop___at___00__private_Lean_Meta_HaveTelescope_0__Lean_Meta_getHaveTelescopeInfo_collect_spec__4(v_fvars_498_, v___x_499_, v_n_500_, v_j_501_, v_a_502_, v_a_503_);
lean_dec(v_n_500_);
lean_dec(v___x_499_);
lean_dec_ref(v_fvars_498_);
return v_res_504_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkFreshId___at___00Lean_mkFreshFVarId___at___00__private_Lean_Meta_HaveTelescope_0__Lean_Meta_getHaveTelescopeInfo_collect_spec__6_spec__8(lean_object* v___y_505_, lean_object* v___y_506_, lean_object* v___y_507_, lean_object* v___y_508_){
_start:
{
lean_object* v___x_510_; 
v___x_510_ = l_Lean_mkFreshId___at___00Lean_mkFreshFVarId___at___00__private_Lean_Meta_HaveTelescope_0__Lean_Meta_getHaveTelescopeInfo_collect_spec__6_spec__8___redArg(v___y_508_);
return v___x_510_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkFreshId___at___00Lean_mkFreshFVarId___at___00__private_Lean_Meta_HaveTelescope_0__Lean_Meta_getHaveTelescopeInfo_collect_spec__6_spec__8___boxed(lean_object* v___y_511_, lean_object* v___y_512_, lean_object* v___y_513_, lean_object* v___y_514_, lean_object* v___y_515_){
_start:
{
lean_object* v_res_516_; 
v_res_516_ = l_Lean_mkFreshId___at___00Lean_mkFreshFVarId___at___00__private_Lean_Meta_HaveTelescope_0__Lean_Meta_getHaveTelescopeInfo_collect_spec__6_spec__8(v___y_511_, v___y_512_, v___y_513_, v___y_514_);
lean_dec(v___y_514_);
lean_dec_ref(v___y_513_);
lean_dec(v___y_512_);
lean_dec_ref(v___y_511_);
return v_res_516_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Meta_HaveTelescope_0__Lean_Meta_getHaveTelescopeInfo_collect_spec__0_spec__0(lean_object* v_00_u03b2_517_, lean_object* v_a_518_, lean_object* v_x_519_){
_start:
{
uint8_t v___x_520_; 
v___x_520_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Meta_HaveTelescope_0__Lean_Meta_getHaveTelescopeInfo_collect_spec__0_spec__0___redArg(v_a_518_, v_x_519_);
return v___x_520_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Meta_HaveTelescope_0__Lean_Meta_getHaveTelescopeInfo_collect_spec__0_spec__0___boxed(lean_object* v_00_u03b2_521_, lean_object* v_a_522_, lean_object* v_x_523_){
_start:
{
uint8_t v_res_524_; lean_object* v_r_525_; 
v_res_524_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Meta_HaveTelescope_0__Lean_Meta_getHaveTelescopeInfo_collect_spec__0_spec__0(v_00_u03b2_521_, v_a_522_, v_x_523_);
lean_dec(v_x_523_);
lean_dec(v_a_522_);
v_r_525_ = lean_box(v_res_524_);
return v_r_525_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Meta_HaveTelescope_0__Lean_Meta_getHaveTelescopeInfo_collect_spec__0_spec__1(lean_object* v_00_u03b2_526_, lean_object* v_data_527_){
_start:
{
lean_object* v___x_528_; 
v___x_528_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Meta_HaveTelescope_0__Lean_Meta_getHaveTelescopeInfo_collect_spec__0_spec__1___redArg(v_data_527_);
return v___x_528_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Meta_HaveTelescope_0__Lean_Meta_getHaveTelescopeInfo_collect_spec__0_spec__1_spec__3(lean_object* v_00_u03b2_529_, lean_object* v_i_530_, lean_object* v_source_531_, lean_object* v_target_532_){
_start:
{
lean_object* v___x_533_; 
v___x_533_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Meta_HaveTelescope_0__Lean_Meta_getHaveTelescopeInfo_collect_spec__0_spec__1_spec__3___redArg(v_i_530_, v_source_531_, v_target_532_);
return v___x_533_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Meta_HaveTelescope_0__Lean_Meta_getHaveTelescopeInfo_collect_spec__0_spec__1_spec__3_spec__10(lean_object* v_00_u03b2_534_, lean_object* v_x_535_, lean_object* v_x_536_){
_start:
{
lean_object* v___x_537_; 
v___x_537_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Meta_HaveTelescope_0__Lean_Meta_getHaveTelescopeInfo_collect_spec__0_spec__1_spec__3_spec__10___redArg(v_x_535_, v_x_536_);
return v___x_537_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_getHaveTelescopeInfo(lean_object* v_e_538_, lean_object* v_a_539_, lean_object* v_a_540_, lean_object* v_a_541_, lean_object* v_a_542_){
_start:
{
lean_object* v_lctx_544_; lean_object* v___x_545_; lean_object* v___x_546_; lean_object* v___x_547_; lean_object* v___x_548_; 
v_lctx_544_ = lean_ctor_get(v_a_539_, 2);
v___x_545_ = lean_unsigned_to_nat(0u);
v___x_546_ = ((lean_object*)(l_Lean_Meta_instInhabitedHaveTelescopeInfo_default___closed__0));
v___x_547_ = lean_obj_once(&l_Lean_Meta_instInhabitedHaveTelescopeInfo_default___closed__5, &l_Lean_Meta_instInhabitedHaveTelescopeInfo_default___closed__5_once, _init_l_Lean_Meta_instInhabitedHaveTelescopeInfo_default___closed__5);
lean_inc_ref(v_lctx_544_);
v___x_548_ = l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_getHaveTelescopeInfo_collect(v_e_538_, v___x_545_, v___x_547_, v_lctx_544_, v___x_546_, v_a_539_, v_a_540_, v_a_541_, v_a_542_);
return v___x_548_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_getHaveTelescopeInfo___boxed(lean_object* v_e_549_, lean_object* v_a_550_, lean_object* v_a_551_, lean_object* v_a_552_, lean_object* v_a_553_, lean_object* v_a_554_){
_start:
{
lean_object* v_res_555_; 
v_res_555_ = l_Lean_Meta_getHaveTelescopeInfo(v_e_549_, v_a_550_, v_a_551_, v_a_552_, v_a_553_);
lean_dec(v_a_553_);
lean_dec_ref(v_a_552_);
lean_dec(v_a_551_);
lean_dec_ref(v_a_550_);
return v_res_555_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Lean_Meta_HaveTelescope_0__Lean_Meta_HaveTelescopeInfo_computeFixedUsed_updateArrayFromBackDeps_spec__0(lean_object* v_x_556_, lean_object* v_x_557_){
_start:
{
if (!lean_is_scalar(v_x_557_))
{
lean_object* v_key_558_; lean_object* v_tail_559_; uint8_t v___x_560_; lean_object* v___x_561_; lean_object* v___x_562_; 
v_key_558_ = lean_ctor_get(v_x_557_, 0);
v_tail_559_ = lean_ctor_get(v_x_557_, 2);
v___x_560_ = 1;
v___x_561_ = lean_box(v___x_560_);
v___x_562_ = lean_array_set(v_x_556_, v_key_558_, v___x_561_);
v_x_556_ = v___x_562_;
v_x_557_ = v_tail_559_;
goto _start;
}
else
{
return v_x_556_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Lean_Meta_HaveTelescope_0__Lean_Meta_HaveTelescopeInfo_computeFixedUsed_updateArrayFromBackDeps_spec__0___boxed(lean_object* v_x_564_, lean_object* v_x_565_){
_start:
{
lean_object* v_res_566_; 
v_res_566_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Lean_Meta_HaveTelescope_0__Lean_Meta_HaveTelescopeInfo_computeFixedUsed_updateArrayFromBackDeps_spec__0(v_x_564_, v_x_565_);
lean_dec(v_x_565_);
return v_res_566_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Meta_HaveTelescope_0__Lean_Meta_HaveTelescopeInfo_computeFixedUsed_updateArrayFromBackDeps_spec__1(lean_object* v_as_567_, size_t v_i_568_, size_t v_stop_569_, lean_object* v_b_570_){
_start:
{
uint8_t v___x_571_; 
v___x_571_ = lean_usize_dec_eq(v_i_568_, v_stop_569_);
if (v___x_571_ == 0)
{
lean_object* v___x_572_; lean_object* v___x_573_; size_t v___x_574_; size_t v___x_575_; 
v___x_572_ = lean_array_uget_borrowed(v_as_567_, v_i_568_);
v___x_573_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Lean_Meta_HaveTelescope_0__Lean_Meta_HaveTelescopeInfo_computeFixedUsed_updateArrayFromBackDeps_spec__0(v_b_570_, v___x_572_);
v___x_574_ = ((size_t)1ULL);
v___x_575_ = lean_usize_add(v_i_568_, v___x_574_);
v_i_568_ = v___x_575_;
v_b_570_ = v___x_573_;
goto _start;
}
else
{
return v_b_570_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Meta_HaveTelescope_0__Lean_Meta_HaveTelescopeInfo_computeFixedUsed_updateArrayFromBackDeps_spec__1___boxed(lean_object* v_as_577_, lean_object* v_i_578_, lean_object* v_stop_579_, lean_object* v_b_580_){
_start:
{
size_t v_i_boxed_581_; size_t v_stop_boxed_582_; lean_object* v_res_583_; 
v_i_boxed_581_ = lean_unbox_usize(v_i_578_);
lean_dec(v_i_578_);
v_stop_boxed_582_ = lean_unbox_usize(v_stop_579_);
lean_dec(v_stop_579_);
v_res_583_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Meta_HaveTelescope_0__Lean_Meta_HaveTelescopeInfo_computeFixedUsed_updateArrayFromBackDeps_spec__1(v_as_577_, v_i_boxed_581_, v_stop_boxed_582_, v_b_580_);
lean_dec_ref(v_as_577_);
return v_res_583_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_HaveTelescopeInfo_computeFixedUsed_updateArrayFromBackDeps(lean_object* v_arr_584_, lean_object* v_s_585_){
_start:
{
lean_object* v_buckets_586_; lean_object* v___x_587_; lean_object* v___x_588_; uint8_t v___x_589_; 
v_buckets_586_ = lean_ctor_get(v_s_585_, 1);
v___x_587_ = lean_unsigned_to_nat(0u);
v___x_588_ = lean_array_get_size(v_buckets_586_);
v___x_589_ = lean_nat_dec_lt(v___x_587_, v___x_588_);
if (v___x_589_ == 0)
{
return v_arr_584_;
}
else
{
size_t v___x_590_; size_t v___x_591_; lean_object* v___x_592_; 
v___x_590_ = ((size_t)0ULL);
v___x_591_ = lean_usize_of_nat(v___x_588_);
v___x_592_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Meta_HaveTelescope_0__Lean_Meta_HaveTelescopeInfo_computeFixedUsed_updateArrayFromBackDeps_spec__1(v_buckets_586_, v___x_590_, v___x_591_, v_arr_584_);
return v___x_592_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_HaveTelescopeInfo_computeFixedUsed_updateArrayFromBackDeps___boxed(lean_object* v_arr_593_, lean_object* v_s_594_){
_start:
{
lean_object* v_res_595_; 
v_res_595_ = l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_HaveTelescopeInfo_computeFixedUsed_updateArrayFromBackDeps(v_arr_593_, v_s_594_);
lean_dec_ref(v_s_594_);
return v_res_595_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_HaveTelescope_0__Lean_Meta_HaveTelescopeInfo_computeFixedUsed_go_spec__0___redArg(lean_object* v_upperBound_596_, lean_object* v_numHaves_597_, lean_object* v___x_598_, lean_object* v_a_599_, lean_object* v_b_600_){
_start:
{
lean_object* v_a_603_; uint8_t v___x_607_; 
v___x_607_ = lean_nat_dec_lt(v_a_599_, v_upperBound_596_);
if (v___x_607_ == 0)
{
lean_object* v___x_608_; 
lean_dec(v_a_599_);
v___x_608_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_608_, 0, v_b_600_);
return v___x_608_;
}
else
{
uint8_t v___x_609_; lean_object* v___x_610_; lean_object* v___x_611_; lean_object* v___x_612_; lean_object* v___x_613_; lean_object* v___x_614_; uint8_t v___x_615_; 
v___x_609_ = 0;
v___x_610_ = lean_nat_sub(v_numHaves_597_, v_a_599_);
v___x_611_ = lean_unsigned_to_nat(1u);
v___x_612_ = lean_nat_sub(v___x_610_, v___x_611_);
lean_dec(v___x_610_);
v___x_613_ = lean_box(v___x_609_);
v___x_614_ = lean_array_get(v___x_613_, v_b_600_, v___x_612_);
lean_dec(v___x_613_);
v___x_615_ = lean_unbox(v___x_614_);
lean_dec(v___x_614_);
if (v___x_615_ == 0)
{
lean_dec(v___x_612_);
v_a_603_ = v_b_600_;
goto v___jp_602_;
}
else
{
lean_object* v___x_616_; lean_object* v___x_617_; lean_object* v_typeBackDeps_618_; lean_object* v_valueBackDeps_619_; lean_object* v___x_620_; lean_object* v___x_621_; 
v___x_616_ = l_Lean_Meta_instInhabitedHaveInfo_default;
v___x_617_ = lean_array_get_borrowed(v___x_616_, v___x_598_, v___x_612_);
lean_dec(v___x_612_);
v_typeBackDeps_618_ = lean_ctor_get(v___x_617_, 0);
v_valueBackDeps_619_ = lean_ctor_get(v___x_617_, 1);
v___x_620_ = l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_HaveTelescopeInfo_computeFixedUsed_updateArrayFromBackDeps(v_b_600_, v_typeBackDeps_618_);
v___x_621_ = l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_HaveTelescopeInfo_computeFixedUsed_updateArrayFromBackDeps(v___x_620_, v_valueBackDeps_619_);
v_a_603_ = v___x_621_;
goto v___jp_602_;
}
}
v___jp_602_:
{
lean_object* v___x_604_; lean_object* v___x_605_; 
v___x_604_ = lean_unsigned_to_nat(1u);
v___x_605_ = lean_nat_add(v_a_599_, v___x_604_);
lean_dec(v_a_599_);
v_a_599_ = v___x_605_;
v_b_600_ = v_a_603_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_HaveTelescope_0__Lean_Meta_HaveTelescopeInfo_computeFixedUsed_go_spec__0___redArg___boxed(lean_object* v_upperBound_622_, lean_object* v_numHaves_623_, lean_object* v___x_624_, lean_object* v_a_625_, lean_object* v_b_626_, lean_object* v___y_627_){
_start:
{
lean_object* v_res_628_; 
v_res_628_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_HaveTelescope_0__Lean_Meta_HaveTelescopeInfo_computeFixedUsed_go_spec__0___redArg(v_upperBound_622_, v_numHaves_623_, v___x_624_, v_a_625_, v_b_626_);
lean_dec_ref(v___x_624_);
lean_dec(v_numHaves_623_);
lean_dec(v_upperBound_622_);
return v_res_628_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_HaveTelescopeInfo_computeFixedUsed_go(lean_object* v_info_629_, lean_object* v_init_630_, lean_object* v_a_631_, lean_object* v_a_632_, lean_object* v_a_633_, lean_object* v_a_634_){
_start:
{
lean_object* v_haveInfo_636_; lean_object* v_numHaves_637_; uint8_t v___x_638_; lean_object* v___x_639_; lean_object* v_used_640_; lean_object* v___x_641_; lean_object* v_used_642_; lean_object* v___x_643_; 
v_haveInfo_636_ = lean_ctor_get(v_info_629_, 0);
v_numHaves_637_ = lean_array_get_size(v_haveInfo_636_);
v___x_638_ = 0;
v___x_639_ = lean_box(v___x_638_);
v_used_640_ = lean_mk_array(v_numHaves_637_, v___x_639_);
v___x_641_ = lean_unsigned_to_nat(0u);
v_used_642_ = l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_HaveTelescopeInfo_computeFixedUsed_updateArrayFromBackDeps(v_used_640_, v_init_630_);
v___x_643_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_HaveTelescope_0__Lean_Meta_HaveTelescopeInfo_computeFixedUsed_go_spec__0___redArg(v_numHaves_637_, v_numHaves_637_, v_haveInfo_636_, v___x_641_, v_used_642_);
return v___x_643_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_HaveTelescopeInfo_computeFixedUsed_go___boxed(lean_object* v_info_644_, lean_object* v_init_645_, lean_object* v_a_646_, lean_object* v_a_647_, lean_object* v_a_648_, lean_object* v_a_649_, lean_object* v_a_650_){
_start:
{
lean_object* v_res_651_; 
v_res_651_ = l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_HaveTelescopeInfo_computeFixedUsed_go(v_info_644_, v_init_645_, v_a_646_, v_a_647_, v_a_648_, v_a_649_);
lean_dec(v_a_649_);
lean_dec_ref(v_a_648_);
lean_dec(v_a_647_);
lean_dec_ref(v_a_646_);
lean_dec_ref(v_init_645_);
lean_dec_ref(v_info_644_);
return v_res_651_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_HaveTelescope_0__Lean_Meta_HaveTelescopeInfo_computeFixedUsed_go_spec__0(lean_object* v_upperBound_652_, lean_object* v_numHaves_653_, lean_object* v___x_654_, lean_object* v_inst_655_, lean_object* v_R_656_, lean_object* v_a_657_, lean_object* v_b_658_, lean_object* v_c_659_, lean_object* v___y_660_, lean_object* v___y_661_, lean_object* v___y_662_, lean_object* v___y_663_){
_start:
{
lean_object* v___x_665_; 
v___x_665_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_HaveTelescope_0__Lean_Meta_HaveTelescopeInfo_computeFixedUsed_go_spec__0___redArg(v_upperBound_652_, v_numHaves_653_, v___x_654_, v_a_657_, v_b_658_);
return v___x_665_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_HaveTelescope_0__Lean_Meta_HaveTelescopeInfo_computeFixedUsed_go_spec__0___boxed(lean_object* v_upperBound_666_, lean_object* v_numHaves_667_, lean_object* v___x_668_, lean_object* v_inst_669_, lean_object* v_R_670_, lean_object* v_a_671_, lean_object* v_b_672_, lean_object* v_c_673_, lean_object* v___y_674_, lean_object* v___y_675_, lean_object* v___y_676_, lean_object* v___y_677_, lean_object* v___y_678_){
_start:
{
lean_object* v_res_679_; 
v_res_679_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_HaveTelescope_0__Lean_Meta_HaveTelescopeInfo_computeFixedUsed_go_spec__0(v_upperBound_666_, v_numHaves_667_, v___x_668_, v_inst_669_, v_R_670_, v_a_671_, v_b_672_, v_c_673_, v___y_674_, v___y_675_, v___y_676_, v___y_677_);
lean_dec(v___y_677_);
lean_dec_ref(v___y_676_);
lean_dec(v___y_675_);
lean_dec_ref(v___y_674_);
lean_dec_ref(v___x_668_);
lean_dec(v_numHaves_667_);
lean_dec(v_upperBound_666_);
return v_res_679_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_HaveTelescopeInfo_computeFixedUsed(lean_object* v_info_682_, uint8_t v_keepUnused_683_, lean_object* v_a_684_, lean_object* v_a_685_, lean_object* v_a_686_, lean_object* v_a_687_){
_start:
{
lean_object* v_bodyDeps_689_; lean_object* v_bodyTypeDeps_690_; lean_object* v___x_691_; 
v_bodyDeps_689_ = lean_ctor_get(v_info_682_, 1);
v_bodyTypeDeps_690_ = lean_ctor_get(v_info_682_, 2);
v___x_691_ = l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_HaveTelescopeInfo_computeFixedUsed_go(v_info_682_, v_bodyTypeDeps_690_, v_a_684_, v_a_685_, v_a_686_, v_a_687_);
if (lean_ptr_tag(v___x_691_) == 0)
{
if (v_keepUnused_683_ == 0)
{
lean_object* v_a_692_; lean_object* v___x_693_; 
v_a_692_ = lean_ctor_get(v___x_691_, 0);
lean_inc(v_a_692_);
lean_dec_ref_known(v___x_691_, 1);
v___x_693_ = l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_HaveTelescopeInfo_computeFixedUsed_go(v_info_682_, v_bodyDeps_689_, v_a_684_, v_a_685_, v_a_686_, v_a_687_);
if (lean_ptr_tag(v___x_693_) == 0)
{
lean_object* v_a_694_; lean_object* v___x_696_; uint8_t v_isShared_697_; uint8_t v_isSharedCheck_702_; 
v_a_694_ = lean_ctor_get(v___x_693_, 0);
v_isSharedCheck_702_ = !lean_is_exclusive(v___x_693_);
if (v_isSharedCheck_702_ == 0)
{
v___x_696_ = v___x_693_;
v_isShared_697_ = v_isSharedCheck_702_;
goto v_resetjp_695_;
}
else
{
lean_inc(v_a_694_);
lean_dec(v___x_693_);
v___x_696_ = lean_box(0);
v_isShared_697_ = v_isSharedCheck_702_;
goto v_resetjp_695_;
}
v_resetjp_695_:
{
lean_object* v___x_698_; lean_object* v___x_700_; 
v___x_698_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_698_, 0, v_a_692_);
lean_ctor_set(v___x_698_, 1, v_a_694_);
if (v_isShared_697_ == 0)
{
lean_ctor_set(v___x_696_, 0, v___x_698_);
v___x_700_ = v___x_696_;
goto v_reusejp_699_;
}
else
{
lean_object* v_reuseFailAlloc_701_; 
v_reuseFailAlloc_701_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_701_, 0, v___x_698_);
v___x_700_ = v_reuseFailAlloc_701_;
goto v_reusejp_699_;
}
v_reusejp_699_:
{
return v___x_700_;
}
}
}
else
{
lean_object* v_a_703_; lean_object* v___x_705_; uint8_t v_isShared_706_; uint8_t v_isSharedCheck_710_; 
lean_dec(v_a_692_);
v_a_703_ = lean_ctor_get(v___x_693_, 0);
v_isSharedCheck_710_ = !lean_is_exclusive(v___x_693_);
if (v_isSharedCheck_710_ == 0)
{
v___x_705_ = v___x_693_;
v_isShared_706_ = v_isSharedCheck_710_;
goto v_resetjp_704_;
}
else
{
lean_inc(v_a_703_);
lean_dec(v___x_693_);
v___x_705_ = lean_box(0);
v_isShared_706_ = v_isSharedCheck_710_;
goto v_resetjp_704_;
}
v_resetjp_704_:
{
lean_object* v___x_708_; 
if (v_isShared_706_ == 0)
{
v___x_708_ = v___x_705_;
goto v_reusejp_707_;
}
else
{
lean_object* v_reuseFailAlloc_709_; 
v_reuseFailAlloc_709_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_709_, 0, v_a_703_);
v___x_708_ = v_reuseFailAlloc_709_;
goto v_reusejp_707_;
}
v_reusejp_707_:
{
return v___x_708_;
}
}
}
}
else
{
lean_object* v_a_711_; lean_object* v___x_713_; uint8_t v_isShared_714_; uint8_t v_isSharedCheck_720_; 
v_a_711_ = lean_ctor_get(v___x_691_, 0);
v_isSharedCheck_720_ = !lean_is_exclusive(v___x_691_);
if (v_isSharedCheck_720_ == 0)
{
v___x_713_ = v___x_691_;
v_isShared_714_ = v_isSharedCheck_720_;
goto v_resetjp_712_;
}
else
{
lean_inc(v_a_711_);
lean_dec(v___x_691_);
v___x_713_ = lean_box(0);
v_isShared_714_ = v_isSharedCheck_720_;
goto v_resetjp_712_;
}
v_resetjp_712_:
{
lean_object* v___x_715_; lean_object* v___x_716_; lean_object* v___x_718_; 
v___x_715_ = ((lean_object*)(l_Lean_Meta_HaveTelescopeInfo_computeFixedUsed___closed__0));
v___x_716_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_716_, 0, v_a_711_);
lean_ctor_set(v___x_716_, 1, v___x_715_);
if (v_isShared_714_ == 0)
{
lean_ctor_set(v___x_713_, 0, v___x_716_);
v___x_718_ = v___x_713_;
goto v_reusejp_717_;
}
else
{
lean_object* v_reuseFailAlloc_719_; 
v_reuseFailAlloc_719_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_719_, 0, v___x_716_);
v___x_718_ = v_reuseFailAlloc_719_;
goto v_reusejp_717_;
}
v_reusejp_717_:
{
return v___x_718_;
}
}
}
}
else
{
lean_object* v_a_721_; lean_object* v___x_723_; uint8_t v_isShared_724_; uint8_t v_isSharedCheck_728_; 
v_a_721_ = lean_ctor_get(v___x_691_, 0);
v_isSharedCheck_728_ = !lean_is_exclusive(v___x_691_);
if (v_isSharedCheck_728_ == 0)
{
v___x_723_ = v___x_691_;
v_isShared_724_ = v_isSharedCheck_728_;
goto v_resetjp_722_;
}
else
{
lean_inc(v_a_721_);
lean_dec(v___x_691_);
v___x_723_ = lean_box(0);
v_isShared_724_ = v_isSharedCheck_728_;
goto v_resetjp_722_;
}
v_resetjp_722_:
{
lean_object* v___x_726_; 
if (v_isShared_724_ == 0)
{
v___x_726_ = v___x_723_;
goto v_reusejp_725_;
}
else
{
lean_object* v_reuseFailAlloc_727_; 
v_reuseFailAlloc_727_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_727_, 0, v_a_721_);
v___x_726_ = v_reuseFailAlloc_727_;
goto v_reusejp_725_;
}
v_reusejp_725_:
{
return v___x_726_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_HaveTelescopeInfo_computeFixedUsed___boxed(lean_object* v_info_729_, lean_object* v_keepUnused_730_, lean_object* v_a_731_, lean_object* v_a_732_, lean_object* v_a_733_, lean_object* v_a_734_, lean_object* v_a_735_){
_start:
{
uint8_t v_keepUnused_boxed_736_; lean_object* v_res_737_; 
v_keepUnused_boxed_736_ = lean_unbox(v_keepUnused_730_);
v_res_737_ = l_Lean_Meta_HaveTelescopeInfo_computeFixedUsed(v_info_729_, v_keepUnused_boxed_736_, v_a_731_, v_a_732_, v_a_733_, v_a_734_);
lean_dec(v_a_734_);
lean_dec_ref(v_a_733_);
lean_dec(v_a_732_);
lean_dec_ref(v_a_731_);
lean_dec_ref(v_info_729_);
return v_res_737_;
}
}
static lean_object* _init_l_Lean_Meta_instInhabitedSimpHaveResult_default___closed__2(void){
_start:
{
lean_object* v___x_741_; lean_object* v___x_742_; lean_object* v___x_743_; 
v___x_741_ = lean_box(0);
v___x_742_ = ((lean_object*)(l_Lean_Meta_instInhabitedSimpHaveResult_default___closed__1));
v___x_743_ = l_Lean_Expr_const___override(v___x_742_, v___x_741_);
return v___x_743_;
}
}
static lean_object* _init_l_Lean_Meta_instInhabitedSimpHaveResult_default___closed__3(void){
_start:
{
uint8_t v___x_744_; lean_object* v___x_745_; lean_object* v___x_746_; 
v___x_744_ = 0;
v___x_745_ = lean_obj_once(&l_Lean_Meta_instInhabitedSimpHaveResult_default___closed__2, &l_Lean_Meta_instInhabitedSimpHaveResult_default___closed__2_once, _init_l_Lean_Meta_instInhabitedSimpHaveResult_default___closed__2);
v___x_746_ = lean_alloc_ctor(0, 5, 1);
lean_ctor_set(v___x_746_, 0, v___x_745_);
lean_ctor_set(v___x_746_, 1, v___x_745_);
lean_ctor_set(v___x_746_, 2, v___x_745_);
lean_ctor_set(v___x_746_, 3, v___x_745_);
lean_ctor_set(v___x_746_, 4, v___x_745_);
lean_ctor_set_uint8(v___x_746_, sizeof(void*)*5, v___x_744_);
return v___x_746_;
}
}
static lean_object* _init_l_Lean_Meta_instInhabitedSimpHaveResult_default(void){
_start:
{
lean_object* v___x_747_; 
v___x_747_ = lean_obj_once(&l_Lean_Meta_instInhabitedSimpHaveResult_default___closed__3, &l_Lean_Meta_instInhabitedSimpHaveResult_default___closed__3_once, _init_l_Lean_Meta_instInhabitedSimpHaveResult_default___closed__3);
return v___x_747_;
}
}
static lean_object* _init_l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_instInhabitedSimpHaveResult(void){
_start:
{
lean_object* v___x_748_; 
v___x_748_ = l_Lean_Meta_instInhabitedSimpHaveResult_default;
return v___x_748_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux___redArg___lam__0(lean_object* v_level_765_, lean_object* v_exprType_766_, lean_object* v_e_767_, uint8_t v___x_768_, lean_object* v_toPure_769_, lean_object* v_xs_770_, lean_object* v_____do__lift_771_){
_start:
{
if (!lean_is_scalar(v_____do__lift_771_))
{
lean_object* v_e_779_; lean_object* v_h_780_; lean_object* v_expr_781_; lean_object* v_proof_782_; lean_object* v___x_787_; uint8_t v___x_788_; 
lean_dec(v_level_765_);
v_e_779_ = lean_ctor_get(v_____do__lift_771_, 0);
v_h_780_ = lean_ctor_get(v_____do__lift_771_, 1);
v_expr_781_ = lean_expr_abstract(v_e_779_, v_xs_770_);
v_proof_782_ = lean_expr_abstract(v_h_780_, v_xs_770_);
v___x_787_ = l_Lean_Expr_cleanupAnnotations(v_proof_782_);
v___x_788_ = l_Lean_Expr_isApp(v___x_787_);
if (v___x_788_ == 0)
{
lean_dec_ref(v___x_787_);
goto v___jp_783_;
}
else
{
lean_object* v___x_789_; uint8_t v___x_790_; 
v___x_789_ = l_Lean_Expr_appFnCleanup___redArg(v___x_787_);
v___x_790_ = l_Lean_Expr_isApp(v___x_789_);
if (v___x_790_ == 0)
{
lean_dec_ref(v___x_789_);
lean_dec_ref(v___x_787_);
goto v___jp_783_;
}
else
{
lean_object* v___x_791_; lean_object* v___x_792_; uint8_t v___x_793_; 
v___x_791_ = l_Lean_Expr_appFnCleanup___redArg(v___x_789_);
v___x_792_ = ((lean_object*)(l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux___redArg___lam__0___closed__4));
v___x_793_ = l_Lean_Expr_isConstOf(v___x_791_, v___x_792_);
lean_dec_ref(v___x_791_);
if (v___x_793_ == 0)
{
lean_dec_ref(v___x_789_);
lean_dec_ref(v___x_787_);
goto v___jp_783_;
}
else
{
lean_object* v_arg_794_; lean_object* v___x_795_; lean_object* v___x_796_; uint8_t v___x_797_; 
v_arg_794_ = lean_ctor_get(v___x_789_, 1);
lean_inc_ref(v_arg_794_);
lean_dec_ref(v___x_789_);
v___x_795_ = ((lean_object*)(l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux___redArg___lam__0___closed__5));
v___x_796_ = lean_unsigned_to_nat(3u);
v___x_797_ = l_Lean_Expr_isAppOfArity(v_arg_794_, v___x_795_, v___x_796_);
lean_dec_ref(v_arg_794_);
if (v___x_797_ == 0)
{
lean_dec_ref(v___x_787_);
goto v___jp_783_;
}
else
{
lean_object* v_arg_798_; lean_object* v___x_799_; uint8_t v___x_800_; 
v_arg_798_ = lean_ctor_get(v___x_787_, 1);
lean_inc_ref(v_arg_798_);
lean_dec_ref(v___x_787_);
v___x_799_ = l_Lean_Expr_cleanupAnnotations(v_arg_798_);
lean_dec_ref(v_arg_798_);
v___x_800_ = l_Lean_Expr_isApp(v___x_799_);
if (v___x_800_ == 0)
{
lean_dec_ref(v___x_799_);
goto v___jp_783_;
}
else
{
lean_object* v___x_801_; uint8_t v___x_802_; 
v___x_801_ = l_Lean_Expr_appFnCleanup___redArg(v___x_799_);
v___x_802_ = l_Lean_Expr_isApp(v___x_801_);
if (v___x_802_ == 0)
{
lean_dec_ref(v___x_801_);
lean_dec_ref(v___x_799_);
goto v___jp_783_;
}
else
{
lean_object* v___x_803_; uint8_t v___x_804_; 
v___x_803_ = l_Lean_Expr_appFnCleanup___redArg(v___x_801_);
v___x_804_ = l_Lean_Expr_isConstOf(v___x_803_, v___x_792_);
lean_dec_ref(v___x_803_);
if (v___x_804_ == 0)
{
lean_dec_ref(v___x_801_);
lean_dec_ref(v___x_799_);
goto v___jp_783_;
}
else
{
lean_object* v_arg_805_; lean_object* v___x_806_; uint8_t v___x_807_; 
v_arg_805_ = lean_ctor_get(v___x_801_, 1);
lean_inc_ref(v_arg_805_);
lean_dec_ref(v___x_801_);
v___x_806_ = l_Lean_Expr_cleanupAnnotations(v_arg_805_);
lean_dec_ref(v_arg_805_);
v___x_807_ = l_Lean_Expr_isApp(v___x_806_);
if (v___x_807_ == 0)
{
lean_dec_ref(v___x_806_);
lean_dec_ref(v___x_799_);
goto v___jp_783_;
}
else
{
lean_object* v___x_808_; uint8_t v___x_809_; 
v___x_808_ = l_Lean_Expr_appFnCleanup___redArg(v___x_806_);
v___x_809_ = l_Lean_Expr_isApp(v___x_808_);
if (v___x_809_ == 0)
{
lean_dec_ref(v___x_808_);
lean_dec_ref(v___x_806_);
lean_dec_ref(v___x_799_);
goto v___jp_783_;
}
else
{
lean_object* v___x_810_; uint8_t v___x_811_; 
v___x_810_ = l_Lean_Expr_appFnCleanup___redArg(v___x_808_);
v___x_811_ = l_Lean_Expr_isApp(v___x_810_);
if (v___x_811_ == 0)
{
lean_dec_ref(v___x_810_);
lean_dec_ref(v___x_808_);
lean_dec_ref(v___x_806_);
lean_dec_ref(v___x_799_);
goto v___jp_783_;
}
else
{
lean_object* v___x_812_; uint8_t v___x_813_; 
v___x_812_ = l_Lean_Expr_appFnCleanup___redArg(v___x_810_);
lean_dec_ref(v___x_810_);
v___x_813_ = l_Lean_Expr_isConstOf(v___x_812_, v___x_795_);
lean_dec_ref(v___x_812_);
if (v___x_813_ == 0)
{
lean_dec_ref(v___x_808_);
lean_dec_ref(v___x_806_);
lean_dec_ref(v___x_799_);
goto v___jp_783_;
}
else
{
lean_object* v_arg_814_; lean_object* v___x_815_; 
v_arg_814_ = lean_ctor_get(v___x_799_, 1);
lean_inc_ref(v_arg_814_);
lean_dec_ref(v___x_799_);
v___x_815_ = l_Lean_Expr_getAppFn(v_arg_814_);
if (lean_ptr_tag(v___x_815_) == 4)
{
lean_object* v_declName_816_; 
v_declName_816_ = lean_ctor_get(v___x_815_, 0);
lean_inc(v_declName_816_);
lean_dec_ref_known(v___x_815_, 2);
if (lean_obj_tag(v_declName_816_) == 1)
{
lean_object* v_pre_817_; 
v_pre_817_ = lean_ctor_get(v_declName_816_, 0);
if (lean_obj_tag(v_pre_817_) == 0)
{
lean_object* v_str_818_; lean_object* v_arg_819_; lean_object* v_arg_820_; lean_object* v___x_824_; uint8_t v___x_825_; 
v_str_818_ = lean_ctor_get(v_declName_816_, 1);
lean_inc_ref(v_str_818_);
lean_dec_ref_known(v_declName_816_, 2);
v_arg_819_ = lean_ctor_get(v___x_806_, 1);
lean_inc_ref(v_arg_819_);
lean_dec_ref(v___x_806_);
v_arg_820_ = lean_ctor_get(v___x_808_, 1);
lean_inc_ref(v_arg_820_);
lean_dec_ref(v___x_808_);
v___x_824_ = ((lean_object*)(l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux___redArg___lam__0___closed__6));
v___x_825_ = lean_string_dec_eq(v_str_818_, v___x_824_);
if (v___x_825_ == 0)
{
lean_object* v___x_826_; uint8_t v___x_827_; 
v___x_826_ = ((lean_object*)(l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux___redArg___lam__0___closed__7));
v___x_827_ = lean_string_dec_eq(v_str_818_, v___x_826_);
if (v___x_827_ == 0)
{
lean_object* v___x_828_; uint8_t v___x_829_; 
v___x_828_ = ((lean_object*)(l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux___redArg___lam__0___closed__8));
v___x_829_ = lean_string_dec_eq(v_str_818_, v___x_828_);
if (v___x_829_ == 0)
{
lean_object* v___x_830_; uint8_t v___x_831_; 
v___x_830_ = ((lean_object*)(l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux___redArg___lam__0___closed__9));
v___x_831_ = lean_string_dec_eq(v_str_818_, v___x_830_);
if (v___x_831_ == 0)
{
lean_object* v___x_832_; uint8_t v___x_833_; 
v___x_832_ = ((lean_object*)(l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux___redArg___lam__0___closed__10));
v___x_833_ = lean_string_dec_eq(v_str_818_, v___x_832_);
if (v___x_833_ == 0)
{
lean_object* v___x_834_; uint8_t v___x_835_; 
v___x_834_ = ((lean_object*)(l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux___redArg___lam__0___closed__11));
v___x_835_ = lean_string_dec_eq(v_str_818_, v___x_834_);
lean_dec_ref(v_str_818_);
if (v___x_835_ == 0)
{
lean_dec_ref(v_arg_820_);
lean_dec_ref(v_arg_819_);
lean_dec_ref(v_arg_814_);
goto v___jp_783_;
}
else
{
lean_dec_ref(v_proof_782_);
lean_dec_ref(v_e_767_);
goto v___jp_821_;
}
}
else
{
lean_dec_ref(v_str_818_);
lean_dec_ref(v_proof_782_);
lean_dec_ref(v_e_767_);
goto v___jp_821_;
}
}
else
{
lean_dec_ref(v_str_818_);
lean_dec_ref(v_proof_782_);
lean_dec_ref(v_e_767_);
goto v___jp_821_;
}
}
else
{
lean_dec_ref(v_str_818_);
lean_dec_ref(v_proof_782_);
lean_dec_ref(v_e_767_);
goto v___jp_821_;
}
}
else
{
lean_dec_ref(v_str_818_);
lean_dec_ref(v_proof_782_);
lean_dec_ref(v_e_767_);
goto v___jp_821_;
}
}
else
{
lean_dec_ref(v_str_818_);
lean_dec_ref(v_proof_782_);
lean_dec_ref(v_e_767_);
goto v___jp_821_;
}
v___jp_821_:
{
lean_object* v___x_822_; lean_object* v___x_823_; 
v___x_822_ = lean_alloc_ctor(0, 5, 1);
lean_ctor_set(v___x_822_, 0, v_arg_819_);
lean_ctor_set(v___x_822_, 1, v_exprType_766_);
lean_ctor_set(v___x_822_, 2, v_arg_820_);
lean_ctor_set(v___x_822_, 3, v_expr_781_);
lean_ctor_set(v___x_822_, 4, v_arg_814_);
lean_ctor_set_uint8(v___x_822_, sizeof(void*)*5, v___x_793_);
v___x_823_ = lean_apply_2(v_toPure_769_, lean_box(0), v___x_822_);
return v___x_823_;
}
}
else
{
lean_dec_ref_known(v_declName_816_, 2);
lean_dec_ref(v_arg_814_);
lean_dec_ref(v___x_808_);
lean_dec_ref(v___x_806_);
goto v___jp_783_;
}
}
else
{
lean_dec(v_declName_816_);
lean_dec_ref(v_arg_814_);
lean_dec_ref(v___x_808_);
lean_dec_ref(v___x_806_);
goto v___jp_783_;
}
}
else
{
lean_dec_ref(v___x_815_);
lean_dec_ref(v_arg_814_);
lean_dec_ref(v___x_808_);
lean_dec_ref(v___x_806_);
goto v___jp_783_;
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
v___jp_783_:
{
uint8_t v___x_784_; lean_object* v___x_785_; lean_object* v___x_786_; 
v___x_784_ = 1;
lean_inc_ref(v_expr_781_);
v___x_785_ = lean_alloc_ctor(0, 5, 1);
lean_ctor_set(v___x_785_, 0, v_expr_781_);
lean_ctor_set(v___x_785_, 1, v_exprType_766_);
lean_ctor_set(v___x_785_, 2, v_e_767_);
lean_ctor_set(v___x_785_, 3, v_expr_781_);
lean_ctor_set(v___x_785_, 4, v_proof_782_);
lean_ctor_set_uint8(v___x_785_, sizeof(void*)*5, v___x_784_);
v___x_786_ = lean_apply_2(v_toPure_769_, lean_box(0), v___x_785_);
return v___x_786_;
}
}
else
{
lean_object* v___x_772_; lean_object* v___x_773_; lean_object* v___x_774_; lean_object* v___x_775_; lean_object* v_proof_776_; lean_object* v___x_777_; lean_object* v___x_778_; 
v___x_772_ = ((lean_object*)(l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux___redArg___lam__0___closed__2));
v___x_773_ = lean_box(0);
v___x_774_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_774_, 0, v_level_765_);
lean_ctor_set(v___x_774_, 1, v___x_773_);
v___x_775_ = l_Lean_mkConst(v___x_772_, v___x_774_);
lean_inc_ref_n(v_e_767_, 3);
lean_inc_ref(v_exprType_766_);
v_proof_776_ = l_Lean_mkAppB(v___x_775_, v_exprType_766_, v_e_767_);
v___x_777_ = lean_alloc_ctor(0, 5, 1);
lean_ctor_set(v___x_777_, 0, v_e_767_);
lean_ctor_set(v___x_777_, 1, v_exprType_766_);
lean_ctor_set(v___x_777_, 2, v_e_767_);
lean_ctor_set(v___x_777_, 3, v_e_767_);
lean_ctor_set(v___x_777_, 4, v_proof_776_);
lean_ctor_set_uint8(v___x_777_, sizeof(void*)*5, v___x_768_);
v___x_778_ = lean_apply_2(v_toPure_769_, lean_box(0), v___x_777_);
return v___x_778_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux___redArg___lam__0___boxed(lean_object* v_level_836_, lean_object* v_exprType_837_, lean_object* v_e_838_, lean_object* v___x_839_, lean_object* v_toPure_840_, lean_object* v_xs_841_, lean_object* v_____do__lift_842_){
_start:
{
uint8_t v___x_6864__boxed_843_; lean_object* v_res_844_; 
v___x_6864__boxed_843_ = lean_unbox(v___x_839_);
v_res_844_ = l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux___redArg___lam__0(v_level_836_, v_exprType_837_, v_e_838_, v___x_6864__boxed_843_, v_toPure_840_, v_xs_841_, v_____do__lift_842_);
lean_dec(v_____do__lift_842_);
lean_dec_ref(v_xs_841_);
return v_res_844_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux___redArg___lam__1(lean_object* v_inst_845_, lean_object* v_bodyType_846_, lean_object* v_xs_847_, lean_object* v_level_848_, lean_object* v_e_849_, uint8_t v___x_850_, lean_object* v_toPure_851_, lean_object* v_body_852_, lean_object* v_toBind_853_, lean_object* v_____r_854_){
_start:
{
lean_object* v_simp_855_; lean_object* v_exprType_856_; lean_object* v___x_857_; lean_object* v___f_858_; lean_object* v___x_859_; lean_object* v___x_860_; 
v_simp_855_ = lean_ctor_get(v_inst_845_, 2);
lean_inc(v_simp_855_);
lean_dec_ref(v_inst_845_);
v_exprType_856_ = lean_expr_abstract(v_bodyType_846_, v_xs_847_);
v___x_857_ = lean_box(v___x_850_);
v___f_858_ = lean_alloc_closure((void*)(l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux___redArg___lam__0___boxed), 7, 6);
lean_closure_set(v___f_858_, 0, v_level_848_);
lean_closure_set(v___f_858_, 1, v_exprType_856_);
lean_closure_set(v___f_858_, 2, v_e_849_);
lean_closure_set(v___f_858_, 3, v___x_857_);
lean_closure_set(v___f_858_, 4, v_toPure_851_);
lean_closure_set(v___f_858_, 5, v_xs_847_);
v___x_859_ = lean_apply_1(v_simp_855_, v_body_852_);
v___x_860_ = lean_apply_4(v_toBind_853_, lean_box(0), lean_box(0), v___x_859_, v___f_858_);
return v___x_860_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux___redArg___lam__1___boxed(lean_object* v_inst_861_, lean_object* v_bodyType_862_, lean_object* v_xs_863_, lean_object* v_level_864_, lean_object* v_e_865_, lean_object* v___x_866_, lean_object* v_toPure_867_, lean_object* v_body_868_, lean_object* v_toBind_869_, lean_object* v_____r_870_){
_start:
{
uint8_t v___x_7014__boxed_871_; lean_object* v_res_872_; 
v___x_7014__boxed_871_ = lean_unbox(v___x_866_);
v_res_872_ = l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux___redArg___lam__1(v_inst_861_, v_bodyType_862_, v_xs_863_, v_level_864_, v_e_865_, v___x_7014__boxed_871_, v_toPure_867_, v_body_868_, v_toBind_869_, v_____r_870_);
lean_dec_ref(v_bodyType_862_);
return v_res_872_;
}
}
static lean_object* _init_l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux___redArg___lam__2___closed__3(void){
_start:
{
lean_object* v___x_877_; lean_object* v___x_878_; 
v___x_877_ = ((lean_object*)(l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux___redArg___lam__2___closed__2));
v___x_878_ = l_Lean_stringToMessageData(v___x_877_);
return v___x_878_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux___redArg___lam__2(lean_object* v_cls_879_, lean_object* v_body_880_, lean_object* v___x_881_, lean_object* v___x_882_, lean_object* v_toMonadRef_883_, lean_object* v___x_884_, lean_object* v___y_885_, lean_object* v___y_886_, lean_object* v___y_887_, lean_object* v___y_888_){
_start:
{
lean_object* v_toCold_893_; lean_object* v_options_894_; uint8_t v_hasTrace_895_; 
v_toCold_893_ = lean_ctor_get(v___y_887_, 0);
v_options_894_ = lean_ctor_get(v_toCold_893_, 2);
v_hasTrace_895_ = lean_ctor_get_uint8(v_options_894_, sizeof(void*)*1);
if (v_hasTrace_895_ == 0)
{
lean_dec(v___y_888_);
lean_dec_ref(v___y_887_);
lean_dec(v___y_886_);
lean_dec_ref(v___y_885_);
lean_dec_ref(v___x_884_);
lean_dec_ref(v_toMonadRef_883_);
lean_dec_ref(v___x_882_);
lean_dec_ref(v___x_881_);
lean_dec_ref(v_body_880_);
lean_dec(v_cls_879_);
goto v___jp_890_;
}
else
{
lean_object* v_inheritedTraceOptions_896_; lean_object* v___x_897_; lean_object* v___x_898_; uint8_t v___x_899_; 
v_inheritedTraceOptions_896_ = lean_ctor_get(v_toCold_893_, 11);
v___x_897_ = ((lean_object*)(l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux___redArg___lam__2___closed__1));
lean_inc(v_cls_879_);
v___x_898_ = l_Lean_Name_append(v___x_897_, v_cls_879_);
v___x_899_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_896_, v_options_894_, v___x_898_);
lean_dec(v___x_898_);
if (v___x_899_ == 0)
{
lean_dec(v___y_888_);
lean_dec_ref(v___y_887_);
lean_dec(v___y_886_);
lean_dec_ref(v___y_885_);
lean_dec_ref(v___x_884_);
lean_dec_ref(v_toMonadRef_883_);
lean_dec_ref(v___x_882_);
lean_dec_ref(v___x_881_);
lean_dec_ref(v_body_880_);
lean_dec(v_cls_879_);
goto v___jp_890_;
}
else
{
lean_object* v___x_900_; lean_object* v___x_901_; lean_object* v___x_902_; lean_object* v___x_6486__overap_903_; lean_object* v___x_904_; 
v___x_900_ = lean_obj_once(&l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux___redArg___lam__2___closed__3, &l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux___redArg___lam__2___closed__3_once, _init_l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux___redArg___lam__2___closed__3);
v___x_901_ = l_Lean_MessageData_ofExpr(v_body_880_);
v___x_902_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_902_, 0, v___x_900_);
lean_ctor_set(v___x_902_, 1, v___x_901_);
v___x_6486__overap_903_ = l_Lean_addTrace___redArg(v___x_881_, v___x_882_, v_toMonadRef_883_, v___x_884_, v_cls_879_, v___x_902_);
v___x_904_ = lean_apply_5(v___x_6486__overap_903_, v___y_885_, v___y_886_, v___y_887_, v___y_888_, lean_box(0));
return v___x_904_;
}
}
v___jp_890_:
{
lean_object* v___x_891_; lean_object* v___x_892_; 
v___x_891_ = lean_box(0);
v___x_892_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_892_, 0, v___x_891_);
return v___x_892_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux___redArg___lam__2___boxed(lean_object* v_cls_905_, lean_object* v_body_906_, lean_object* v___x_907_, lean_object* v___x_908_, lean_object* v_toMonadRef_909_, lean_object* v___x_910_, lean_object* v___y_911_, lean_object* v___y_912_, lean_object* v___y_913_, lean_object* v___y_914_, lean_object* v___y_915_){
_start:
{
lean_object* v_res_916_; 
v_res_916_ = l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux___redArg___lam__2(v_cls_905_, v_body_906_, v___x_907_, v___x_908_, v_toMonadRef_909_, v___x_910_, v___y_911_, v___y_912_, v___y_913_, v___y_914_);
return v_res_916_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux___redArg___lam__3(lean_object* v_declName_919_, lean_object* v_type_920_, lean_object* v___y_921_, lean_object* v_value_922_, uint8_t v___y_923_, lean_object* v___x_924_, uint8_t v___y_925_, lean_object* v_toPure_926_, lean_object* v_us_927_, uint8_t v___x_928_, lean_object* v_rb_929_){
_start:
{
lean_object* v_expr_930_; lean_object* v_exprType_931_; lean_object* v_exprInit_932_; lean_object* v_exprResult_933_; lean_object* v_proof_934_; uint8_t v_modified_935_; lean_object* v___x_937_; uint8_t v_isShared_938_; uint8_t v_isSharedCheck_962_; 
v_expr_930_ = lean_ctor_get(v_rb_929_, 0);
v_exprType_931_ = lean_ctor_get(v_rb_929_, 1);
v_exprInit_932_ = lean_ctor_get(v_rb_929_, 2);
v_exprResult_933_ = lean_ctor_get(v_rb_929_, 3);
v_proof_934_ = lean_ctor_get(v_rb_929_, 4);
v_modified_935_ = lean_ctor_get_uint8(v_rb_929_, sizeof(void*)*5);
v_isSharedCheck_962_ = !lean_is_exclusive(v_rb_929_);
if (v_isSharedCheck_962_ == 0)
{
v___x_937_ = v_rb_929_;
v_isShared_938_ = v_isSharedCheck_962_;
goto v_resetjp_936_;
}
else
{
lean_inc(v_proof_934_);
lean_inc(v_exprResult_933_);
lean_inc(v_exprInit_932_);
lean_inc(v_exprType_931_);
lean_inc(v_expr_930_);
lean_dec(v_rb_929_);
v___x_937_ = lean_box(0);
v_isShared_938_ = v_isSharedCheck_962_;
goto v_resetjp_936_;
}
v_resetjp_936_:
{
uint8_t v___x_939_; lean_object* v___x_940_; lean_object* v_expr_941_; lean_object* v___x_942_; lean_object* v_exprType_943_; lean_object* v___x_944_; lean_object* v_exprInit_945_; lean_object* v_exprResult_946_; 
v___x_939_ = 0;
lean_inc_ref_n(v_type_920_, 4);
lean_inc_n(v_declName_919_, 4);
v___x_940_ = l_Lean_mkLambda(v_declName_919_, v___x_939_, v_type_920_, v_expr_930_);
lean_inc_ref_n(v___y_921_, 3);
lean_inc_ref(v___x_940_);
v_expr_941_ = l_Lean_Expr_app___override(v___x_940_, v___y_921_);
v___x_942_ = l_Lean_mkLambda(v_declName_919_, v___x_939_, v_type_920_, v_exprType_931_);
lean_inc_ref(v___x_942_);
v_exprType_943_ = l_Lean_Expr_app___override(v___x_942_, v___y_921_);
v___x_944_ = l_Lean_mkLambda(v_declName_919_, v___x_939_, v_type_920_, v_exprInit_932_);
lean_inc_ref(v___x_944_);
v_exprInit_945_ = l_Lean_Expr_app___override(v___x_944_, v_value_922_);
v_exprResult_946_ = l_Lean_Expr_letE___override(v_declName_919_, v_type_920_, v___y_921_, v_exprResult_933_, v___y_923_);
if (v_modified_935_ == 0)
{
lean_object* v___x_947_; lean_object* v___x_948_; lean_object* v_proof_949_; lean_object* v___x_951_; 
lean_dec_ref(v___x_944_);
lean_dec_ref(v___x_942_);
lean_dec_ref(v___x_940_);
lean_dec_ref(v_proof_934_);
lean_dec(v_us_927_);
lean_dec_ref(v___y_921_);
lean_dec_ref(v_type_920_);
lean_dec(v_declName_919_);
v___x_947_ = ((lean_object*)(l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux___redArg___lam__0___closed__2));
v___x_948_ = l_Lean_mkConst(v___x_947_, v___x_924_);
lean_inc_ref(v_expr_941_);
lean_inc_ref(v_exprType_943_);
v_proof_949_ = l_Lean_mkAppB(v___x_948_, v_exprType_943_, v_expr_941_);
if (v_isShared_938_ == 0)
{
lean_ctor_set(v___x_937_, 4, v_proof_949_);
lean_ctor_set(v___x_937_, 3, v_exprResult_946_);
lean_ctor_set(v___x_937_, 2, v_exprInit_945_);
lean_ctor_set(v___x_937_, 1, v_exprType_943_);
lean_ctor_set(v___x_937_, 0, v_expr_941_);
v___x_951_ = v___x_937_;
goto v_reusejp_950_;
}
else
{
lean_object* v_reuseFailAlloc_953_; 
v_reuseFailAlloc_953_ = lean_alloc_ctor(0, 5, 1);
lean_ctor_set(v_reuseFailAlloc_953_, 0, v_expr_941_);
lean_ctor_set(v_reuseFailAlloc_953_, 1, v_exprType_943_);
lean_ctor_set(v_reuseFailAlloc_953_, 2, v_exprInit_945_);
lean_ctor_set(v_reuseFailAlloc_953_, 3, v_exprResult_946_);
lean_ctor_set(v_reuseFailAlloc_953_, 4, v_proof_949_);
v___x_951_ = v_reuseFailAlloc_953_;
goto v_reusejp_950_;
}
v_reusejp_950_:
{
lean_object* v___x_952_; 
lean_ctor_set_uint8(v___x_951_, sizeof(void*)*5, v___y_925_);
v___x_952_ = lean_apply_2(v_toPure_926_, lean_box(0), v___x_951_);
return v___x_952_;
}
}
else
{
lean_object* v___x_954_; lean_object* v___x_955_; lean_object* v___x_956_; lean_object* v_proof_957_; lean_object* v___x_959_; 
lean_dec(v___x_924_);
v___x_954_ = ((lean_object*)(l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux___redArg___lam__3___closed__0));
v___x_955_ = l_Lean_mkConst(v___x_954_, v_us_927_);
lean_inc_ref(v_type_920_);
v___x_956_ = l_Lean_mkLambda(v_declName_919_, v___x_939_, v_type_920_, v_proof_934_);
v_proof_957_ = l_Lean_mkApp6(v___x_955_, v_type_920_, v___x_942_, v___y_921_, v___x_944_, v___x_940_, v___x_956_);
if (v_isShared_938_ == 0)
{
lean_ctor_set(v___x_937_, 4, v_proof_957_);
lean_ctor_set(v___x_937_, 3, v_exprResult_946_);
lean_ctor_set(v___x_937_, 2, v_exprInit_945_);
lean_ctor_set(v___x_937_, 1, v_exprType_943_);
lean_ctor_set(v___x_937_, 0, v_expr_941_);
v___x_959_ = v___x_937_;
goto v_reusejp_958_;
}
else
{
lean_object* v_reuseFailAlloc_961_; 
v_reuseFailAlloc_961_ = lean_alloc_ctor(0, 5, 1);
lean_ctor_set(v_reuseFailAlloc_961_, 0, v_expr_941_);
lean_ctor_set(v_reuseFailAlloc_961_, 1, v_exprType_943_);
lean_ctor_set(v_reuseFailAlloc_961_, 2, v_exprInit_945_);
lean_ctor_set(v_reuseFailAlloc_961_, 3, v_exprResult_946_);
lean_ctor_set(v_reuseFailAlloc_961_, 4, v_proof_957_);
v___x_959_ = v_reuseFailAlloc_961_;
goto v_reusejp_958_;
}
v_reusejp_958_:
{
lean_object* v___x_960_; 
lean_ctor_set_uint8(v___x_959_, sizeof(void*)*5, v___x_928_);
v___x_960_ = lean_apply_2(v_toPure_926_, lean_box(0), v___x_959_);
return v___x_960_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux___redArg___lam__3___boxed(lean_object* v_declName_963_, lean_object* v_type_964_, lean_object* v___y_965_, lean_object* v_value_966_, lean_object* v___y_967_, lean_object* v___x_968_, lean_object* v___y_969_, lean_object* v_toPure_970_, lean_object* v_us_971_, lean_object* v___x_972_, lean_object* v_rb_973_){
_start:
{
uint8_t v___y_7109__boxed_974_; uint8_t v___y_7111__boxed_975_; uint8_t v___x_7112__boxed_976_; lean_object* v_res_977_; 
v___y_7109__boxed_974_ = lean_unbox(v___y_967_);
v___y_7111__boxed_975_ = lean_unbox(v___y_969_);
v___x_7112__boxed_976_ = lean_unbox(v___x_972_);
v_res_977_ = l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux___redArg___lam__3(v_declName_963_, v_type_964_, v___y_965_, v_value_966_, v___y_7109__boxed_974_, v___x_968_, v___y_7111__boxed_975_, v_toPure_970_, v_us_971_, v___x_7112__boxed_976_, v_rb_973_);
return v_res_977_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux___redArg___lam__9(lean_object* v___f_978_, lean_object* v_____x_979_){
_start:
{
lean_object* v___x_980_; 
v___x_980_ = lean_apply_1(v___f_978_, v_____x_979_);
return v___x_980_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux___redArg___lam__13(lean_object* v___x_985_, lean_object* v_declName_986_, lean_object* v_type_987_, lean_object* v_value_988_, lean_object* v_us_989_, lean_object* v___x_990_, uint8_t v___x_991_, lean_object* v_toPure_992_, lean_object* v_rb_993_){
_start:
{
lean_object* v_expr_994_; lean_object* v_exprType_995_; lean_object* v_exprInit_996_; lean_object* v_exprResult_997_; lean_object* v_proof_998_; uint8_t v_modified_999_; lean_object* v___x_1001_; uint8_t v_isShared_1002_; uint8_t v_isSharedCheck_1027_; 
v_expr_994_ = lean_ctor_get(v_rb_993_, 0);
v_exprType_995_ = lean_ctor_get(v_rb_993_, 1);
v_exprInit_996_ = lean_ctor_get(v_rb_993_, 2);
v_exprResult_997_ = lean_ctor_get(v_rb_993_, 3);
v_proof_998_ = lean_ctor_get(v_rb_993_, 4);
v_modified_999_ = lean_ctor_get_uint8(v_rb_993_, sizeof(void*)*5);
v_isSharedCheck_1027_ = !lean_is_exclusive(v_rb_993_);
if (v_isSharedCheck_1027_ == 0)
{
v___x_1001_ = v_rb_993_;
v_isShared_1002_ = v_isSharedCheck_1027_;
goto v_resetjp_1000_;
}
else
{
lean_inc(v_proof_998_);
lean_inc(v_exprResult_997_);
lean_inc(v_exprInit_996_);
lean_inc(v_exprType_995_);
lean_inc(v_expr_994_);
lean_dec(v_rb_993_);
v___x_1001_ = lean_box(0);
v_isShared_1002_ = v_isSharedCheck_1027_;
goto v_resetjp_1000_;
}
v_resetjp_1000_:
{
lean_object* v_expr_1003_; lean_object* v_exprType_1004_; uint8_t v___x_1005_; lean_object* v___x_1006_; lean_object* v_exprInit_1007_; lean_object* v_exprResult_1008_; 
v_expr_1003_ = lean_expr_lower_loose_bvars(v_expr_994_, v___x_985_, v___x_985_);
lean_dec_ref(v_expr_994_);
v_exprType_1004_ = lean_expr_lower_loose_bvars(v_exprType_995_, v___x_985_, v___x_985_);
lean_dec_ref(v_exprType_995_);
v___x_1005_ = 0;
lean_inc_ref(v_type_987_);
lean_inc(v_declName_986_);
v___x_1006_ = l_Lean_mkLambda(v_declName_986_, v___x_1005_, v_type_987_, v_exprInit_996_);
lean_inc_ref(v_value_988_);
lean_inc_ref(v___x_1006_);
v_exprInit_1007_ = l_Lean_Expr_app___override(v___x_1006_, v_value_988_);
v_exprResult_1008_ = lean_expr_lower_loose_bvars(v_exprResult_997_, v___x_985_, v___x_985_);
lean_dec_ref(v_exprResult_997_);
if (v_modified_999_ == 0)
{
lean_object* v___x_1009_; lean_object* v___x_1010_; lean_object* v___x_1011_; lean_object* v___x_1012_; lean_object* v___x_1013_; lean_object* v_proof_1014_; lean_object* v___x_1016_; 
lean_dec_ref(v___x_1006_);
lean_dec_ref(v_proof_998_);
lean_dec(v_declName_986_);
v___x_1009_ = ((lean_object*)(l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux___redArg___lam__13___closed__0));
v___x_1010_ = l_Lean_mkConst(v___x_1009_, v_us_989_);
v___x_1011_ = ((lean_object*)(l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux___redArg___lam__0___closed__2));
v___x_1012_ = l_Lean_mkConst(v___x_1011_, v___x_990_);
lean_inc_ref_n(v_expr_1003_, 3);
lean_inc_ref_n(v_exprType_1004_, 2);
v___x_1013_ = l_Lean_mkAppB(v___x_1012_, v_exprType_1004_, v_expr_1003_);
v_proof_1014_ = l_Lean_mkApp6(v___x_1010_, v_type_987_, v_exprType_1004_, v_value_988_, v_expr_1003_, v_expr_1003_, v___x_1013_);
if (v_isShared_1002_ == 0)
{
lean_ctor_set(v___x_1001_, 4, v_proof_1014_);
lean_ctor_set(v___x_1001_, 3, v_exprResult_1008_);
lean_ctor_set(v___x_1001_, 2, v_exprInit_1007_);
lean_ctor_set(v___x_1001_, 1, v_exprType_1004_);
lean_ctor_set(v___x_1001_, 0, v_expr_1003_);
v___x_1016_ = v___x_1001_;
goto v_reusejp_1015_;
}
else
{
lean_object* v_reuseFailAlloc_1018_; 
v_reuseFailAlloc_1018_ = lean_alloc_ctor(0, 5, 1);
lean_ctor_set(v_reuseFailAlloc_1018_, 0, v_expr_1003_);
lean_ctor_set(v_reuseFailAlloc_1018_, 1, v_exprType_1004_);
lean_ctor_set(v_reuseFailAlloc_1018_, 2, v_exprInit_1007_);
lean_ctor_set(v_reuseFailAlloc_1018_, 3, v_exprResult_1008_);
lean_ctor_set(v_reuseFailAlloc_1018_, 4, v_proof_1014_);
v___x_1016_ = v_reuseFailAlloc_1018_;
goto v_reusejp_1015_;
}
v_reusejp_1015_:
{
lean_object* v___x_1017_; 
lean_ctor_set_uint8(v___x_1016_, sizeof(void*)*5, v___x_991_);
v___x_1017_ = lean_apply_2(v_toPure_992_, lean_box(0), v___x_1016_);
return v___x_1017_;
}
}
else
{
lean_object* v___x_1019_; lean_object* v___x_1020_; lean_object* v___x_1021_; lean_object* v_proof_1022_; lean_object* v___x_1024_; 
lean_dec(v___x_990_);
v___x_1019_ = ((lean_object*)(l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux___redArg___lam__13___closed__1));
v___x_1020_ = l_Lean_mkConst(v___x_1019_, v_us_989_);
lean_inc_ref(v_type_987_);
v___x_1021_ = l_Lean_mkLambda(v_declName_986_, v___x_1005_, v_type_987_, v_proof_998_);
lean_inc_ref(v_expr_1003_);
lean_inc_ref(v_exprType_1004_);
v_proof_1022_ = l_Lean_mkApp6(v___x_1020_, v_type_987_, v_exprType_1004_, v_value_988_, v___x_1006_, v_expr_1003_, v___x_1021_);
if (v_isShared_1002_ == 0)
{
lean_ctor_set(v___x_1001_, 4, v_proof_1022_);
lean_ctor_set(v___x_1001_, 3, v_exprResult_1008_);
lean_ctor_set(v___x_1001_, 2, v_exprInit_1007_);
lean_ctor_set(v___x_1001_, 1, v_exprType_1004_);
lean_ctor_set(v___x_1001_, 0, v_expr_1003_);
v___x_1024_ = v___x_1001_;
goto v_reusejp_1023_;
}
else
{
lean_object* v_reuseFailAlloc_1026_; 
v_reuseFailAlloc_1026_ = lean_alloc_ctor(0, 5, 1);
lean_ctor_set(v_reuseFailAlloc_1026_, 0, v_expr_1003_);
lean_ctor_set(v_reuseFailAlloc_1026_, 1, v_exprType_1004_);
lean_ctor_set(v_reuseFailAlloc_1026_, 2, v_exprInit_1007_);
lean_ctor_set(v_reuseFailAlloc_1026_, 3, v_exprResult_1008_);
lean_ctor_set(v_reuseFailAlloc_1026_, 4, v_proof_1022_);
v___x_1024_ = v_reuseFailAlloc_1026_;
goto v_reusejp_1023_;
}
v_reusejp_1023_:
{
lean_object* v___x_1025_; 
lean_ctor_set_uint8(v___x_1024_, sizeof(void*)*5, v___x_991_);
v___x_1025_ = lean_apply_2(v_toPure_992_, lean_box(0), v___x_1024_);
return v___x_1025_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux___redArg___lam__13___boxed(lean_object* v___x_1028_, lean_object* v_declName_1029_, lean_object* v_type_1030_, lean_object* v_value_1031_, lean_object* v_us_1032_, lean_object* v___x_1033_, lean_object* v___x_1034_, lean_object* v_toPure_1035_, lean_object* v_rb_1036_){
_start:
{
uint8_t v___x_7199__boxed_1037_; lean_object* v_res_1038_; 
v___x_7199__boxed_1037_ = lean_unbox(v___x_1034_);
v_res_1038_ = l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux___redArg___lam__13(v___x_1028_, v_declName_1029_, v_type_1030_, v_value_1031_, v_us_1032_, v___x_1033_, v___x_7199__boxed_1037_, v_toPure_1035_, v_rb_1036_);
lean_dec(v___x_1028_);
return v_res_1038_;
}
}
static lean_object* _init_l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux___redArg___lam__15___closed__1(void){
_start:
{
lean_object* v___x_1040_; lean_object* v___x_1041_; 
v___x_1040_ = ((lean_object*)(l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux___redArg___lam__15___closed__0));
v___x_1041_ = l_Lean_stringToMessageData(v___x_1040_);
return v___x_1041_;
}
}
static lean_object* _init_l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux___redArg___lam__15___closed__3(void){
_start:
{
lean_object* v___x_1043_; lean_object* v___x_1044_; 
v___x_1043_ = ((lean_object*)(l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux___redArg___lam__15___closed__2));
v___x_1044_ = l_Lean_stringToMessageData(v___x_1043_);
return v___x_1044_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux___redArg___lam__15(lean_object* v_cls_1045_, lean_object* v_declName_1046_, lean_object* v_val_1047_, lean_object* v___x_1048_, lean_object* v___x_1049_, lean_object* v_toMonadRef_1050_, lean_object* v___x_1051_, lean_object* v___y_1052_, lean_object* v___y_1053_, lean_object* v___y_1054_, lean_object* v___y_1055_){
_start:
{
lean_object* v_toCold_1060_; lean_object* v_options_1061_; uint8_t v_hasTrace_1062_; 
v_toCold_1060_ = lean_ctor_get(v___y_1054_, 0);
v_options_1061_ = lean_ctor_get(v_toCold_1060_, 2);
v_hasTrace_1062_ = lean_ctor_get_uint8(v_options_1061_, sizeof(void*)*1);
if (v_hasTrace_1062_ == 0)
{
lean_dec(v___y_1055_);
lean_dec_ref(v___y_1054_);
lean_dec(v___y_1053_);
lean_dec_ref(v___y_1052_);
lean_dec_ref(v___x_1051_);
lean_dec_ref(v_toMonadRef_1050_);
lean_dec_ref(v___x_1049_);
lean_dec_ref(v___x_1048_);
lean_dec_ref(v_val_1047_);
lean_dec(v_declName_1046_);
lean_dec(v_cls_1045_);
goto v___jp_1057_;
}
else
{
lean_object* v_inheritedTraceOptions_1063_; lean_object* v___x_1064_; lean_object* v___x_1065_; uint8_t v___x_1066_; 
v_inheritedTraceOptions_1063_ = lean_ctor_get(v_toCold_1060_, 11);
v___x_1064_ = ((lean_object*)(l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux___redArg___lam__2___closed__1));
lean_inc(v_cls_1045_);
v___x_1065_ = l_Lean_Name_append(v___x_1064_, v_cls_1045_);
v___x_1066_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_1063_, v_options_1061_, v___x_1065_);
lean_dec(v___x_1065_);
if (v___x_1066_ == 0)
{
lean_dec(v___y_1055_);
lean_dec_ref(v___y_1054_);
lean_dec(v___y_1053_);
lean_dec_ref(v___y_1052_);
lean_dec_ref(v___x_1051_);
lean_dec_ref(v_toMonadRef_1050_);
lean_dec_ref(v___x_1049_);
lean_dec_ref(v___x_1048_);
lean_dec_ref(v_val_1047_);
lean_dec(v_declName_1046_);
lean_dec(v_cls_1045_);
goto v___jp_1057_;
}
else
{
lean_object* v___x_1067_; lean_object* v___x_1068_; lean_object* v___x_1069_; lean_object* v___x_1070_; lean_object* v___x_1071_; lean_object* v___x_1072_; lean_object* v___x_1073_; lean_object* v___x_6830__overap_1074_; lean_object* v___x_1075_; 
v___x_1067_ = lean_obj_once(&l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux___redArg___lam__15___closed__1, &l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux___redArg___lam__15___closed__1_once, _init_l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux___redArg___lam__15___closed__1);
v___x_1068_ = l_Lean_MessageData_ofName(v_declName_1046_);
v___x_1069_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_1069_, 0, v___x_1067_);
lean_ctor_set(v___x_1069_, 1, v___x_1068_);
v___x_1070_ = lean_obj_once(&l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux___redArg___lam__15___closed__3, &l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux___redArg___lam__15___closed__3_once, _init_l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux___redArg___lam__15___closed__3);
v___x_1071_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_1071_, 0, v___x_1069_);
lean_ctor_set(v___x_1071_, 1, v___x_1070_);
v___x_1072_ = l_Lean_MessageData_ofExpr(v_val_1047_);
v___x_1073_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_1073_, 0, v___x_1071_);
lean_ctor_set(v___x_1073_, 1, v___x_1072_);
v___x_6830__overap_1074_ = l_Lean_addTrace___redArg(v___x_1048_, v___x_1049_, v_toMonadRef_1050_, v___x_1051_, v_cls_1045_, v___x_1073_);
v___x_1075_ = lean_apply_5(v___x_6830__overap_1074_, v___y_1052_, v___y_1053_, v___y_1054_, v___y_1055_, lean_box(0));
return v___x_1075_;
}
}
v___jp_1057_:
{
lean_object* v___x_1058_; lean_object* v___x_1059_; 
v___x_1058_ = lean_box(0);
v___x_1059_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1059_, 0, v___x_1058_);
return v___x_1059_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux___redArg___lam__15___boxed(lean_object* v_cls_1076_, lean_object* v_declName_1077_, lean_object* v_val_1078_, lean_object* v___x_1079_, lean_object* v___x_1080_, lean_object* v_toMonadRef_1081_, lean_object* v___x_1082_, lean_object* v___y_1083_, lean_object* v___y_1084_, lean_object* v___y_1085_, lean_object* v___y_1086_, lean_object* v___y_1087_){
_start:
{
lean_object* v_res_1088_; 
v_res_1088_ = l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux___redArg___lam__15(v_cls_1076_, v_declName_1077_, v_val_1078_, v___x_1079_, v___x_1080_, v_toMonadRef_1081_, v___x_1082_, v___y_1083_, v___y_1084_, v___y_1085_, v___y_1086_);
return v_res_1088_;
}
}
static lean_object* _init_l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux___redArg___lam__5___closed__1(void){
_start:
{
lean_object* v___x_1090_; lean_object* v___x_1091_; 
v___x_1090_ = ((lean_object*)(l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux___redArg___lam__5___closed__0));
v___x_1091_ = l_Lean_stringToMessageData(v___x_1090_);
return v___x_1091_;
}
}
static lean_object* _init_l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux___redArg___lam__5___closed__3(void){
_start:
{
lean_object* v___x_1093_; lean_object* v___x_1094_; 
v___x_1093_ = ((lean_object*)(l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux___redArg___lam__5___closed__2));
v___x_1094_ = l_Lean_stringToMessageData(v___x_1093_);
return v___x_1094_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux___redArg___lam__5(lean_object* v_cls_1095_, lean_object* v_declName_1096_, lean_object* v_val_1097_, lean_object* v_val_x27_1098_, lean_object* v___x_1099_, lean_object* v___x_1100_, lean_object* v_toMonadRef_1101_, lean_object* v___x_1102_, lean_object* v___y_1103_, lean_object* v___y_1104_, lean_object* v___y_1105_, lean_object* v___y_1106_){
_start:
{
lean_object* v_toCold_1111_; lean_object* v_options_1112_; uint8_t v_hasTrace_1113_; 
v_toCold_1111_ = lean_ctor_get(v___y_1105_, 0);
v_options_1112_ = lean_ctor_get(v_toCold_1111_, 2);
v_hasTrace_1113_ = lean_ctor_get_uint8(v_options_1112_, sizeof(void*)*1);
if (v_hasTrace_1113_ == 0)
{
lean_dec(v___y_1106_);
lean_dec_ref(v___y_1105_);
lean_dec(v___y_1104_);
lean_dec_ref(v___y_1103_);
lean_dec_ref(v___x_1102_);
lean_dec_ref(v_toMonadRef_1101_);
lean_dec_ref(v___x_1100_);
lean_dec_ref(v___x_1099_);
lean_dec_ref(v_val_x27_1098_);
lean_dec_ref(v_val_1097_);
lean_dec(v_declName_1096_);
lean_dec(v_cls_1095_);
goto v___jp_1108_;
}
else
{
lean_object* v_inheritedTraceOptions_1114_; lean_object* v___x_1115_; lean_object* v___x_1116_; uint8_t v___x_1117_; 
v_inheritedTraceOptions_1114_ = lean_ctor_get(v_toCold_1111_, 11);
v___x_1115_ = ((lean_object*)(l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux___redArg___lam__2___closed__1));
lean_inc(v_cls_1095_);
v___x_1116_ = l_Lean_Name_append(v___x_1115_, v_cls_1095_);
v___x_1117_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_1114_, v_options_1112_, v___x_1116_);
lean_dec(v___x_1116_);
if (v___x_1117_ == 0)
{
lean_dec(v___y_1106_);
lean_dec_ref(v___y_1105_);
lean_dec(v___y_1104_);
lean_dec_ref(v___y_1103_);
lean_dec_ref(v___x_1102_);
lean_dec_ref(v_toMonadRef_1101_);
lean_dec_ref(v___x_1100_);
lean_dec_ref(v___x_1099_);
lean_dec_ref(v_val_x27_1098_);
lean_dec_ref(v_val_1097_);
lean_dec(v_declName_1096_);
lean_dec(v_cls_1095_);
goto v___jp_1108_;
}
else
{
lean_object* v___x_1118_; lean_object* v___x_1119_; lean_object* v___x_1120_; lean_object* v___x_1121_; lean_object* v___x_1122_; lean_object* v___x_1123_; lean_object* v___x_1124_; lean_object* v___x_1125_; lean_object* v___x_1126_; lean_object* v___x_1127_; lean_object* v___x_1128_; lean_object* v___x_6574__overap_1129_; lean_object* v___x_1130_; 
v___x_1118_ = lean_obj_once(&l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux___redArg___lam__5___closed__1, &l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux___redArg___lam__5___closed__1_once, _init_l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux___redArg___lam__5___closed__1);
v___x_1119_ = l_Lean_MessageData_ofName(v_declName_1096_);
v___x_1120_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_1120_, 0, v___x_1118_);
lean_ctor_set(v___x_1120_, 1, v___x_1119_);
v___x_1121_ = lean_obj_once(&l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux___redArg___lam__15___closed__3, &l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux___redArg___lam__15___closed__3_once, _init_l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux___redArg___lam__15___closed__3);
v___x_1122_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_1122_, 0, v___x_1120_);
lean_ctor_set(v___x_1122_, 1, v___x_1121_);
v___x_1123_ = l_Lean_MessageData_ofExpr(v_val_1097_);
v___x_1124_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_1124_, 0, v___x_1122_);
lean_ctor_set(v___x_1124_, 1, v___x_1123_);
v___x_1125_ = lean_obj_once(&l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux___redArg___lam__5___closed__3, &l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux___redArg___lam__5___closed__3_once, _init_l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux___redArg___lam__5___closed__3);
v___x_1126_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_1126_, 0, v___x_1124_);
lean_ctor_set(v___x_1126_, 1, v___x_1125_);
v___x_1127_ = l_Lean_MessageData_ofExpr(v_val_x27_1098_);
v___x_1128_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_1128_, 0, v___x_1126_);
lean_ctor_set(v___x_1128_, 1, v___x_1127_);
v___x_6574__overap_1129_ = l_Lean_addTrace___redArg(v___x_1099_, v___x_1100_, v_toMonadRef_1101_, v___x_1102_, v_cls_1095_, v___x_1128_);
v___x_1130_ = lean_apply_5(v___x_6574__overap_1129_, v___y_1103_, v___y_1104_, v___y_1105_, v___y_1106_, lean_box(0));
return v___x_1130_;
}
}
v___jp_1108_:
{
lean_object* v___x_1109_; lean_object* v___x_1110_; 
v___x_1109_ = lean_box(0);
v___x_1110_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1110_, 0, v___x_1109_);
return v___x_1110_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux___redArg___lam__5___boxed(lean_object* v_cls_1131_, lean_object* v_declName_1132_, lean_object* v_val_1133_, lean_object* v_val_x27_1134_, lean_object* v___x_1135_, lean_object* v___x_1136_, lean_object* v_toMonadRef_1137_, lean_object* v___x_1138_, lean_object* v___y_1139_, lean_object* v___y_1140_, lean_object* v___y_1141_, lean_object* v___y_1142_, lean_object* v___y_1143_){
_start:
{
lean_object* v_res_1144_; 
v_res_1144_ = l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux___redArg___lam__5(v_cls_1131_, v_declName_1132_, v_val_1133_, v_val_x27_1134_, v___x_1135_, v___x_1136_, v_toMonadRef_1137_, v___x_1138_, v___y_1139_, v___y_1140_, v___y_1141_, v___y_1142_);
return v_res_1144_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux___redArg___lam__11(lean_object* v_e_1145_, lean_object* v_xs_1146_, lean_object* v_h_1147_, uint8_t v___x_1148_, lean_object* v_toPure_1149_, lean_object* v_toBind_1150_, lean_object* v___f_1151_, lean_object* v_____r_1152_){
_start:
{
lean_object* v___x_1153_; lean_object* v___x_1154_; lean_object* v___x_1155_; lean_object* v___x_1156_; lean_object* v___x_1157_; lean_object* v___x_1158_; lean_object* v___x_1159_; 
v___x_1153_ = lean_expr_abstract(v_e_1145_, v_xs_1146_);
v___x_1154_ = lean_expr_abstract(v_h_1147_, v_xs_1146_);
v___x_1155_ = lean_box(v___x_1148_);
v___x_1156_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1156_, 0, v___x_1155_);
lean_ctor_set(v___x_1156_, 1, v___x_1154_);
v___x_1157_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1157_, 0, v___x_1153_);
lean_ctor_set(v___x_1157_, 1, v___x_1156_);
v___x_1158_ = lean_apply_2(v_toPure_1149_, lean_box(0), v___x_1157_);
v___x_1159_ = lean_apply_4(v_toBind_1150_, lean_box(0), lean_box(0), v___x_1158_, v___f_1151_);
return v___x_1159_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux___redArg___lam__11___boxed(lean_object* v_e_1160_, lean_object* v_xs_1161_, lean_object* v_h_1162_, lean_object* v___x_1163_, lean_object* v_toPure_1164_, lean_object* v_toBind_1165_, lean_object* v___f_1166_, lean_object* v_____r_1167_){
_start:
{
uint8_t v___x_7431__boxed_1168_; lean_object* v_res_1169_; 
v___x_7431__boxed_1168_ = lean_unbox(v___x_1163_);
v_res_1169_ = l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux___redArg___lam__11(v_e_1160_, v_xs_1161_, v_h_1162_, v___x_7431__boxed_1168_, v_toPure_1164_, v_toBind_1165_, v___f_1166_, v_____r_1167_);
lean_dec_ref(v_h_1162_);
lean_dec_ref(v_xs_1161_);
lean_dec_ref(v_e_1160_);
return v_res_1169_;
}
}
static lean_object* _init_l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux___redArg___lam__10___closed__1(void){
_start:
{
lean_object* v___x_1171_; lean_object* v___x_1172_; 
v___x_1171_ = ((lean_object*)(l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux___redArg___lam__10___closed__0));
v___x_1172_ = l_Lean_stringToMessageData(v___x_1171_);
return v___x_1172_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux___redArg___lam__10(lean_object* v_cls_1173_, lean_object* v_declName_1174_, lean_object* v_val_1175_, lean_object* v_e_1176_, lean_object* v___x_1177_, lean_object* v___x_1178_, lean_object* v_toMonadRef_1179_, lean_object* v___x_1180_, lean_object* v___y_1181_, lean_object* v___y_1182_, lean_object* v___y_1183_, lean_object* v___y_1184_){
_start:
{
lean_object* v_toCold_1189_; lean_object* v_options_1190_; uint8_t v_hasTrace_1191_; 
v_toCold_1189_ = lean_ctor_get(v___y_1183_, 0);
v_options_1190_ = lean_ctor_get(v_toCold_1189_, 2);
v_hasTrace_1191_ = lean_ctor_get_uint8(v_options_1190_, sizeof(void*)*1);
if (v_hasTrace_1191_ == 0)
{
lean_dec(v___y_1184_);
lean_dec_ref(v___y_1183_);
lean_dec(v___y_1182_);
lean_dec_ref(v___y_1181_);
lean_dec_ref(v___x_1180_);
lean_dec_ref(v_toMonadRef_1179_);
lean_dec_ref(v___x_1178_);
lean_dec_ref(v___x_1177_);
lean_dec_ref(v_e_1176_);
lean_dec_ref(v_val_1175_);
lean_dec(v_declName_1174_);
lean_dec(v_cls_1173_);
goto v___jp_1186_;
}
else
{
lean_object* v_inheritedTraceOptions_1192_; lean_object* v___x_1193_; lean_object* v___x_1194_; uint8_t v___x_1195_; 
v_inheritedTraceOptions_1192_ = lean_ctor_get(v_toCold_1189_, 11);
v___x_1193_ = ((lean_object*)(l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux___redArg___lam__2___closed__1));
lean_inc(v_cls_1173_);
v___x_1194_ = l_Lean_Name_append(v___x_1193_, v_cls_1173_);
v___x_1195_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_1192_, v_options_1190_, v___x_1194_);
lean_dec(v___x_1194_);
if (v___x_1195_ == 0)
{
lean_dec(v___y_1184_);
lean_dec_ref(v___y_1183_);
lean_dec(v___y_1182_);
lean_dec_ref(v___y_1181_);
lean_dec_ref(v___x_1180_);
lean_dec_ref(v_toMonadRef_1179_);
lean_dec_ref(v___x_1178_);
lean_dec_ref(v___x_1177_);
lean_dec_ref(v_e_1176_);
lean_dec_ref(v_val_1175_);
lean_dec(v_declName_1174_);
lean_dec(v_cls_1173_);
goto v___jp_1186_;
}
else
{
lean_object* v___x_1196_; lean_object* v___x_1197_; lean_object* v___x_1198_; lean_object* v___x_1199_; lean_object* v___x_1200_; lean_object* v___x_1201_; lean_object* v___x_1202_; lean_object* v___x_1203_; lean_object* v___x_1204_; lean_object* v___x_1205_; lean_object* v___x_1206_; lean_object* v___x_6724__overap_1207_; lean_object* v___x_1208_; 
v___x_1196_ = lean_obj_once(&l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux___redArg___lam__10___closed__1, &l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux___redArg___lam__10___closed__1_once, _init_l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux___redArg___lam__10___closed__1);
v___x_1197_ = l_Lean_MessageData_ofName(v_declName_1174_);
v___x_1198_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_1198_, 0, v___x_1196_);
lean_ctor_set(v___x_1198_, 1, v___x_1197_);
v___x_1199_ = lean_obj_once(&l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux___redArg___lam__15___closed__3, &l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux___redArg___lam__15___closed__3_once, _init_l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux___redArg___lam__15___closed__3);
v___x_1200_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_1200_, 0, v___x_1198_);
lean_ctor_set(v___x_1200_, 1, v___x_1199_);
v___x_1201_ = l_Lean_MessageData_ofExpr(v_val_1175_);
v___x_1202_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_1202_, 0, v___x_1200_);
lean_ctor_set(v___x_1202_, 1, v___x_1201_);
v___x_1203_ = lean_obj_once(&l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux___redArg___lam__5___closed__3, &l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux___redArg___lam__5___closed__3_once, _init_l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux___redArg___lam__5___closed__3);
v___x_1204_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_1204_, 0, v___x_1202_);
lean_ctor_set(v___x_1204_, 1, v___x_1203_);
v___x_1205_ = l_Lean_MessageData_ofExpr(v_e_1176_);
v___x_1206_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_1206_, 0, v___x_1204_);
lean_ctor_set(v___x_1206_, 1, v___x_1205_);
v___x_6724__overap_1207_ = l_Lean_addTrace___redArg(v___x_1177_, v___x_1178_, v_toMonadRef_1179_, v___x_1180_, v_cls_1173_, v___x_1206_);
v___x_1208_ = lean_apply_5(v___x_6724__overap_1207_, v___y_1181_, v___y_1182_, v___y_1183_, v___y_1184_, lean_box(0));
return v___x_1208_;
}
}
v___jp_1186_:
{
lean_object* v___x_1187_; lean_object* v___x_1188_; 
v___x_1187_ = lean_box(0);
v___x_1188_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1188_, 0, v___x_1187_);
return v___x_1188_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux___redArg___lam__10___boxed(lean_object* v_cls_1209_, lean_object* v_declName_1210_, lean_object* v_val_1211_, lean_object* v_e_1212_, lean_object* v___x_1213_, lean_object* v___x_1214_, lean_object* v_toMonadRef_1215_, lean_object* v___x_1216_, lean_object* v___y_1217_, lean_object* v___y_1218_, lean_object* v___y_1219_, lean_object* v___y_1220_, lean_object* v___y_1221_){
_start:
{
lean_object* v_res_1222_; 
v_res_1222_ = l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux___redArg___lam__10(v_cls_1209_, v_declName_1210_, v_val_1211_, v_e_1212_, v___x_1213_, v___x_1214_, v_toMonadRef_1215_, v___x_1216_, v___y_1217_, v___y_1218_, v___y_1219_, v___y_1220_);
return v_res_1222_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux___redArg___lam__12(lean_object* v_level_1232_, lean_object* v___x_1233_, lean_object* v_type_1234_, lean_object* v_value_1235_, uint8_t v___x_1236_, lean_object* v_toPure_1237_, lean_object* v_toBind_1238_, lean_object* v___f_1239_, lean_object* v_xs_1240_, uint8_t v___x_1241_, lean_object* v___f_1242_, lean_object* v_declName_1243_, lean_object* v_val_1244_, lean_object* v___x_1245_, lean_object* v___x_1246_, lean_object* v_toMonadRef_1247_, lean_object* v___x_1248_, lean_object* v_inst_1249_, lean_object* v_____do__lift_1250_){
_start:
{
if (!lean_is_scalar(v_____do__lift_1250_))
{
lean_object* v_e_1260_; lean_object* v_h_1261_; lean_object* v___x_1262_; lean_object* v___f_1263_; lean_object* v_cls_1264_; lean_object* v___f_1265_; lean_object* v___x_1266_; lean_object* v___x_1267_; 
lean_dec(v___f_1239_);
lean_dec_ref(v_value_1235_);
lean_dec_ref(v_type_1234_);
lean_dec(v___x_1233_);
lean_dec(v_level_1232_);
v_e_1260_ = lean_ctor_get(v_____do__lift_1250_, 0);
lean_inc_ref_n(v_e_1260_, 2);
v_h_1261_ = lean_ctor_get(v_____do__lift_1250_, 1);
lean_inc_ref(v_h_1261_);
lean_dec_ref_known(v_____do__lift_1250_, 2);
v___x_1262_ = lean_box(v___x_1241_);
lean_inc(v_toBind_1238_);
v___f_1263_ = lean_alloc_closure((void*)(l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux___redArg___lam__11___boxed), 8, 7);
lean_closure_set(v___f_1263_, 0, v_e_1260_);
lean_closure_set(v___f_1263_, 1, v_xs_1240_);
lean_closure_set(v___f_1263_, 2, v_h_1261_);
lean_closure_set(v___f_1263_, 3, v___x_1262_);
lean_closure_set(v___f_1263_, 4, v_toPure_1237_);
lean_closure_set(v___f_1263_, 5, v_toBind_1238_);
lean_closure_set(v___f_1263_, 6, v___f_1242_);
v_cls_1264_ = ((lean_object*)(l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux___redArg___lam__12___closed__4));
v___f_1265_ = lean_alloc_closure((void*)(l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux___redArg___lam__10___boxed), 13, 8);
lean_closure_set(v___f_1265_, 0, v_cls_1264_);
lean_closure_set(v___f_1265_, 1, v_declName_1243_);
lean_closure_set(v___f_1265_, 2, v_val_1244_);
lean_closure_set(v___f_1265_, 3, v_e_1260_);
lean_closure_set(v___f_1265_, 4, v___x_1245_);
lean_closure_set(v___f_1265_, 5, v___x_1246_);
lean_closure_set(v___f_1265_, 6, v_toMonadRef_1247_);
lean_closure_set(v___f_1265_, 7, v___x_1248_);
v___x_1266_ = lean_apply_2(v_inst_1249_, lean_box(0), v___f_1265_);
v___x_1267_ = lean_apply_4(v_toBind_1238_, lean_box(0), lean_box(0), v___x_1266_, v___f_1263_);
return v___x_1267_;
}
else
{
lean_object* v___x_1251_; lean_object* v___x_1252_; lean_object* v___x_1253_; lean_object* v___x_1254_; lean_object* v___x_1255_; lean_object* v___x_1256_; lean_object* v___x_1257_; lean_object* v___x_1258_; lean_object* v___x_1259_; 
lean_dec(v_inst_1249_);
lean_dec_ref(v___x_1248_);
lean_dec_ref(v_toMonadRef_1247_);
lean_dec_ref(v___x_1246_);
lean_dec_ref(v___x_1245_);
lean_dec_ref(v_val_1244_);
lean_dec(v_declName_1243_);
lean_dec(v___f_1242_);
lean_dec_ref(v_xs_1240_);
v___x_1251_ = ((lean_object*)(l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux___redArg___lam__0___closed__2));
v___x_1252_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1252_, 0, v_level_1232_);
lean_ctor_set(v___x_1252_, 1, v___x_1233_);
v___x_1253_ = l_Lean_mkConst(v___x_1251_, v___x_1252_);
lean_inc_ref(v_value_1235_);
v___x_1254_ = l_Lean_mkAppB(v___x_1253_, v_type_1234_, v_value_1235_);
v___x_1255_ = lean_box(v___x_1236_);
v___x_1256_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1256_, 0, v___x_1255_);
lean_ctor_set(v___x_1256_, 1, v___x_1254_);
v___x_1257_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1257_, 0, v_value_1235_);
lean_ctor_set(v___x_1257_, 1, v___x_1256_);
v___x_1258_ = lean_apply_2(v_toPure_1237_, lean_box(0), v___x_1257_);
v___x_1259_ = lean_apply_4(v_toBind_1238_, lean_box(0), lean_box(0), v___x_1258_, v___f_1239_);
return v___x_1259_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux___redArg___lam__12___boxed(lean_object** _args){
lean_object* v_level_1268_ = _args[0];
lean_object* v___x_1269_ = _args[1];
lean_object* v_type_1270_ = _args[2];
lean_object* v_value_1271_ = _args[3];
lean_object* v___x_1272_ = _args[4];
lean_object* v_toPure_1273_ = _args[5];
lean_object* v_toBind_1274_ = _args[6];
lean_object* v___f_1275_ = _args[7];
lean_object* v_xs_1276_ = _args[8];
lean_object* v___x_1277_ = _args[9];
lean_object* v___f_1278_ = _args[10];
lean_object* v_declName_1279_ = _args[11];
lean_object* v_val_1280_ = _args[12];
lean_object* v___x_1281_ = _args[13];
lean_object* v___x_1282_ = _args[14];
lean_object* v_toMonadRef_1283_ = _args[15];
lean_object* v___x_1284_ = _args[16];
lean_object* v_inst_1285_ = _args[17];
lean_object* v_____do__lift_1286_ = _args[18];
_start:
{
uint8_t v___x_7571__boxed_1287_; uint8_t v___x_7573__boxed_1288_; lean_object* v_res_1289_; 
v___x_7571__boxed_1287_ = lean_unbox(v___x_1272_);
v___x_7573__boxed_1288_ = lean_unbox(v___x_1277_);
v_res_1289_ = l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux___redArg___lam__12(v_level_1268_, v___x_1269_, v_type_1270_, v_value_1271_, v___x_7571__boxed_1287_, v_toPure_1273_, v_toBind_1274_, v___f_1275_, v_xs_1276_, v___x_7573__boxed_1288_, v___f_1278_, v_declName_1279_, v_val_1280_, v___x_1281_, v___x_1282_, v_toMonadRef_1283_, v___x_1284_, v_inst_1285_, v_____do__lift_1286_);
return v_res_1289_;
}
}
static lean_object* _init_l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux___redArg___lam__7___closed__6(void){
_start:
{
lean_object* v___x_1299_; lean_object* v___x_1300_; lean_object* v___x_1301_; lean_object* v___x_1302_; lean_object* v___x_1303_; lean_object* v___x_1304_; 
v___x_1299_ = ((lean_object*)(l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux___redArg___lam__7___closed__5));
v___x_1300_ = lean_unsigned_to_nat(8u);
v___x_1301_ = lean_unsigned_to_nat(287u);
v___x_1302_ = ((lean_object*)(l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux___redArg___lam__7___closed__4));
v___x_1303_ = ((lean_object*)(l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux___redArg___lam__7___closed__3));
v___x_1304_ = l_mkPanicMessageWithDecl(v___x_1303_, v___x_1302_, v___x_1301_, v___x_1300_, v___x_1299_);
return v___x_1304_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux___redArg___lam__7(lean_object* v_declName_1305_, lean_object* v_type_1306_, lean_object* v_fst_1307_, lean_object* v___x_1308_, lean_object* v_value_1309_, uint8_t v___x_1310_, uint8_t v_fst_1311_, lean_object* v___x_1312_, uint8_t v___x_1313_, lean_object* v_toPure_1314_, lean_object* v_us_1315_, lean_object* v_snd_1316_, lean_object* v___x_1317_, lean_object* v_rb_1318_){
_start:
{
lean_object* v_expr_1319_; lean_object* v_exprType_1320_; lean_object* v_exprInit_1321_; lean_object* v_exprResult_1322_; lean_object* v_proof_1323_; uint8_t v_modified_1324_; lean_object* v___x_1326_; uint8_t v_isShared_1327_; uint8_t v_isSharedCheck_1369_; 
v_expr_1319_ = lean_ctor_get(v_rb_1318_, 0);
v_exprType_1320_ = lean_ctor_get(v_rb_1318_, 1);
v_exprInit_1321_ = lean_ctor_get(v_rb_1318_, 2);
v_exprResult_1322_ = lean_ctor_get(v_rb_1318_, 3);
v_proof_1323_ = lean_ctor_get(v_rb_1318_, 4);
v_modified_1324_ = lean_ctor_get_uint8(v_rb_1318_, sizeof(void*)*5);
v_isSharedCheck_1369_ = !lean_is_exclusive(v_rb_1318_);
if (v_isSharedCheck_1369_ == 0)
{
v___x_1326_ = v_rb_1318_;
v_isShared_1327_ = v_isSharedCheck_1369_;
goto v_resetjp_1325_;
}
else
{
lean_inc(v_proof_1323_);
lean_inc(v_exprResult_1322_);
lean_inc(v_exprInit_1321_);
lean_inc(v_exprType_1320_);
lean_inc(v_expr_1319_);
lean_dec(v_rb_1318_);
v___x_1326_ = lean_box(0);
v_isShared_1327_ = v_isSharedCheck_1369_;
goto v_resetjp_1325_;
}
v_resetjp_1325_:
{
lean_object* v___x_1328_; uint8_t v___x_1329_; 
v___x_1328_ = lean_unsigned_to_nat(0u);
v___x_1329_ = lean_expr_has_loose_bvar(v_exprType_1320_, v___x_1328_);
if (v___x_1329_ == 0)
{
uint8_t v___x_1330_; lean_object* v___x_1331_; lean_object* v_expr_1332_; lean_object* v_exprType_1333_; lean_object* v___x_1334_; lean_object* v_exprInit_1335_; lean_object* v_exprResult_1336_; 
v___x_1330_ = 0;
lean_inc_ref_n(v_type_1306_, 3);
lean_inc_n(v_declName_1305_, 3);
v___x_1331_ = l_Lean_mkLambda(v_declName_1305_, v___x_1330_, v_type_1306_, v_expr_1319_);
lean_inc_ref_n(v_fst_1307_, 2);
lean_inc_ref(v___x_1331_);
v_expr_1332_ = l_Lean_Expr_app___override(v___x_1331_, v_fst_1307_);
v_exprType_1333_ = lean_expr_lower_loose_bvars(v_exprType_1320_, v___x_1308_, v___x_1308_);
lean_dec_ref(v_exprType_1320_);
v___x_1334_ = l_Lean_mkLambda(v_declName_1305_, v___x_1330_, v_type_1306_, v_exprInit_1321_);
lean_inc_ref(v_value_1309_);
lean_inc_ref(v___x_1334_);
v_exprInit_1335_ = l_Lean_Expr_app___override(v___x_1334_, v_value_1309_);
v_exprResult_1336_ = l_Lean_Expr_letE___override(v_declName_1305_, v_type_1306_, v_fst_1307_, v_exprResult_1322_, v___x_1310_);
if (v_fst_1311_ == 0)
{
lean_dec_ref(v_snd_1316_);
lean_dec_ref(v_fst_1307_);
if (v_modified_1324_ == 0)
{
lean_object* v___x_1337_; lean_object* v___x_1338_; lean_object* v_proof_1339_; lean_object* v___x_1341_; 
lean_dec_ref(v___x_1334_);
lean_dec_ref(v___x_1331_);
lean_dec_ref(v_proof_1323_);
lean_dec(v_us_1315_);
lean_dec_ref(v_value_1309_);
lean_dec_ref(v_type_1306_);
lean_dec(v_declName_1305_);
v___x_1337_ = ((lean_object*)(l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux___redArg___lam__0___closed__2));
v___x_1338_ = l_Lean_mkConst(v___x_1337_, v___x_1312_);
lean_inc_ref(v_expr_1332_);
lean_inc_ref(v_exprType_1333_);
v_proof_1339_ = l_Lean_mkAppB(v___x_1338_, v_exprType_1333_, v_expr_1332_);
if (v_isShared_1327_ == 0)
{
lean_ctor_set(v___x_1326_, 4, v_proof_1339_);
lean_ctor_set(v___x_1326_, 3, v_exprResult_1336_);
lean_ctor_set(v___x_1326_, 2, v_exprInit_1335_);
lean_ctor_set(v___x_1326_, 1, v_exprType_1333_);
lean_ctor_set(v___x_1326_, 0, v_expr_1332_);
v___x_1341_ = v___x_1326_;
goto v_reusejp_1340_;
}
else
{
lean_object* v_reuseFailAlloc_1343_; 
v_reuseFailAlloc_1343_ = lean_alloc_ctor(0, 5, 1);
lean_ctor_set(v_reuseFailAlloc_1343_, 0, v_expr_1332_);
lean_ctor_set(v_reuseFailAlloc_1343_, 1, v_exprType_1333_);
lean_ctor_set(v_reuseFailAlloc_1343_, 2, v_exprInit_1335_);
lean_ctor_set(v_reuseFailAlloc_1343_, 3, v_exprResult_1336_);
lean_ctor_set(v_reuseFailAlloc_1343_, 4, v_proof_1339_);
v___x_1341_ = v_reuseFailAlloc_1343_;
goto v_reusejp_1340_;
}
v_reusejp_1340_:
{
lean_object* v___x_1342_; 
lean_ctor_set_uint8(v___x_1341_, sizeof(void*)*5, v___x_1313_);
v___x_1342_ = lean_apply_2(v_toPure_1314_, lean_box(0), v___x_1341_);
return v___x_1342_;
}
}
else
{
lean_object* v___x_1344_; lean_object* v___x_1345_; lean_object* v___x_1346_; lean_object* v_proof_1347_; lean_object* v___x_1349_; 
lean_dec(v___x_1312_);
v___x_1344_ = ((lean_object*)(l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux___redArg___lam__7___closed__0));
v___x_1345_ = l_Lean_mkConst(v___x_1344_, v_us_1315_);
lean_inc_ref(v_type_1306_);
v___x_1346_ = l_Lean_mkLambda(v_declName_1305_, v___x_1330_, v_type_1306_, v_proof_1323_);
lean_inc_ref(v_exprType_1333_);
v_proof_1347_ = l_Lean_mkApp6(v___x_1345_, v_type_1306_, v_exprType_1333_, v_value_1309_, v___x_1334_, v___x_1331_, v___x_1346_);
if (v_isShared_1327_ == 0)
{
lean_ctor_set(v___x_1326_, 4, v_proof_1347_);
lean_ctor_set(v___x_1326_, 3, v_exprResult_1336_);
lean_ctor_set(v___x_1326_, 2, v_exprInit_1335_);
lean_ctor_set(v___x_1326_, 1, v_exprType_1333_);
lean_ctor_set(v___x_1326_, 0, v_expr_1332_);
v___x_1349_ = v___x_1326_;
goto v_reusejp_1348_;
}
else
{
lean_object* v_reuseFailAlloc_1351_; 
v_reuseFailAlloc_1351_ = lean_alloc_ctor(0, 5, 1);
lean_ctor_set(v_reuseFailAlloc_1351_, 0, v_expr_1332_);
lean_ctor_set(v_reuseFailAlloc_1351_, 1, v_exprType_1333_);
lean_ctor_set(v_reuseFailAlloc_1351_, 2, v_exprInit_1335_);
lean_ctor_set(v_reuseFailAlloc_1351_, 3, v_exprResult_1336_);
lean_ctor_set(v_reuseFailAlloc_1351_, 4, v_proof_1347_);
v___x_1349_ = v_reuseFailAlloc_1351_;
goto v_reusejp_1348_;
}
v_reusejp_1348_:
{
lean_object* v___x_1350_; 
lean_ctor_set_uint8(v___x_1349_, sizeof(void*)*5, v___x_1310_);
v___x_1350_ = lean_apply_2(v_toPure_1314_, lean_box(0), v___x_1349_);
return v___x_1350_;
}
}
}
else
{
lean_dec(v___x_1312_);
if (v_modified_1324_ == 0)
{
lean_object* v___x_1352_; lean_object* v___x_1353_; lean_object* v_proof_1354_; lean_object* v___x_1356_; 
lean_dec_ref(v___x_1331_);
lean_dec_ref(v_proof_1323_);
lean_dec(v_declName_1305_);
v___x_1352_ = ((lean_object*)(l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux___redArg___lam__7___closed__1));
v___x_1353_ = l_Lean_mkConst(v___x_1352_, v_us_1315_);
lean_inc_ref(v_exprType_1333_);
v_proof_1354_ = l_Lean_mkApp6(v___x_1353_, v_type_1306_, v_exprType_1333_, v_value_1309_, v_fst_1307_, v___x_1334_, v_snd_1316_);
if (v_isShared_1327_ == 0)
{
lean_ctor_set(v___x_1326_, 4, v_proof_1354_);
lean_ctor_set(v___x_1326_, 3, v_exprResult_1336_);
lean_ctor_set(v___x_1326_, 2, v_exprInit_1335_);
lean_ctor_set(v___x_1326_, 1, v_exprType_1333_);
lean_ctor_set(v___x_1326_, 0, v_expr_1332_);
v___x_1356_ = v___x_1326_;
goto v_reusejp_1355_;
}
else
{
lean_object* v_reuseFailAlloc_1358_; 
v_reuseFailAlloc_1358_ = lean_alloc_ctor(0, 5, 1);
lean_ctor_set(v_reuseFailAlloc_1358_, 0, v_expr_1332_);
lean_ctor_set(v_reuseFailAlloc_1358_, 1, v_exprType_1333_);
lean_ctor_set(v_reuseFailAlloc_1358_, 2, v_exprInit_1335_);
lean_ctor_set(v_reuseFailAlloc_1358_, 3, v_exprResult_1336_);
lean_ctor_set(v_reuseFailAlloc_1358_, 4, v_proof_1354_);
v___x_1356_ = v_reuseFailAlloc_1358_;
goto v_reusejp_1355_;
}
v_reusejp_1355_:
{
lean_object* v___x_1357_; 
lean_ctor_set_uint8(v___x_1356_, sizeof(void*)*5, v___x_1310_);
v___x_1357_ = lean_apply_2(v_toPure_1314_, lean_box(0), v___x_1356_);
return v___x_1357_;
}
}
else
{
lean_object* v___x_1359_; lean_object* v___x_1360_; lean_object* v___x_1361_; lean_object* v_proof_1362_; lean_object* v___x_1364_; 
v___x_1359_ = ((lean_object*)(l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux___redArg___lam__7___closed__2));
v___x_1360_ = l_Lean_mkConst(v___x_1359_, v_us_1315_);
lean_inc_ref(v_type_1306_);
v___x_1361_ = l_Lean_mkLambda(v_declName_1305_, v___x_1330_, v_type_1306_, v_proof_1323_);
lean_inc_ref(v_exprType_1333_);
v_proof_1362_ = l_Lean_mkApp8(v___x_1360_, v_type_1306_, v_exprType_1333_, v_value_1309_, v_fst_1307_, v___x_1334_, v___x_1331_, v_snd_1316_, v___x_1361_);
if (v_isShared_1327_ == 0)
{
lean_ctor_set(v___x_1326_, 4, v_proof_1362_);
lean_ctor_set(v___x_1326_, 3, v_exprResult_1336_);
lean_ctor_set(v___x_1326_, 2, v_exprInit_1335_);
lean_ctor_set(v___x_1326_, 1, v_exprType_1333_);
lean_ctor_set(v___x_1326_, 0, v_expr_1332_);
v___x_1364_ = v___x_1326_;
goto v_reusejp_1363_;
}
else
{
lean_object* v_reuseFailAlloc_1366_; 
v_reuseFailAlloc_1366_ = lean_alloc_ctor(0, 5, 1);
lean_ctor_set(v_reuseFailAlloc_1366_, 0, v_expr_1332_);
lean_ctor_set(v_reuseFailAlloc_1366_, 1, v_exprType_1333_);
lean_ctor_set(v_reuseFailAlloc_1366_, 2, v_exprInit_1335_);
lean_ctor_set(v_reuseFailAlloc_1366_, 3, v_exprResult_1336_);
lean_ctor_set(v_reuseFailAlloc_1366_, 4, v_proof_1362_);
v___x_1364_ = v_reuseFailAlloc_1366_;
goto v_reusejp_1363_;
}
v_reusejp_1363_:
{
lean_object* v___x_1365_; 
lean_ctor_set_uint8(v___x_1364_, sizeof(void*)*5, v___x_1310_);
v___x_1365_ = lean_apply_2(v_toPure_1314_, lean_box(0), v___x_1364_);
return v___x_1365_;
}
}
}
}
else
{
lean_object* v___x_1367_; lean_object* v___x_1368_; 
lean_del_object(v___x_1326_);
lean_dec_ref(v_proof_1323_);
lean_dec_ref(v_exprResult_1322_);
lean_dec_ref(v_exprInit_1321_);
lean_dec_ref(v_exprType_1320_);
lean_dec_ref(v_expr_1319_);
lean_dec_ref(v_snd_1316_);
lean_dec(v_us_1315_);
lean_dec(v_toPure_1314_);
lean_dec(v___x_1312_);
lean_dec_ref(v_value_1309_);
lean_dec_ref(v_fst_1307_);
lean_dec_ref(v_type_1306_);
lean_dec(v_declName_1305_);
v___x_1367_ = lean_obj_once(&l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux___redArg___lam__7___closed__6, &l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux___redArg___lam__7___closed__6_once, _init_l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux___redArg___lam__7___closed__6);
v___x_1368_ = l_panic___redArg(v___x_1317_, v___x_1367_);
return v___x_1368_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux___redArg___lam__7___boxed(lean_object* v_declName_1370_, lean_object* v_type_1371_, lean_object* v_fst_1372_, lean_object* v___x_1373_, lean_object* v_value_1374_, lean_object* v___x_1375_, lean_object* v_fst_1376_, lean_object* v___x_1377_, lean_object* v___x_1378_, lean_object* v_toPure_1379_, lean_object* v_us_1380_, lean_object* v_snd_1381_, lean_object* v___x_1382_, lean_object* v_rb_1383_){
_start:
{
uint8_t v___x_7693__boxed_1384_; uint8_t v_fst_7694__boxed_1385_; uint8_t v___x_7696__boxed_1386_; lean_object* v_res_1387_; 
v___x_7693__boxed_1384_ = lean_unbox(v___x_1375_);
v_fst_7694__boxed_1385_ = lean_unbox(v_fst_1376_);
v___x_7696__boxed_1386_ = lean_unbox(v___x_1378_);
v_res_1387_ = l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux___redArg___lam__7(v_declName_1370_, v_type_1371_, v_fst_1372_, v___x_1373_, v_value_1374_, v___x_7693__boxed_1384_, v_fst_7694__boxed_1385_, v___x_1377_, v___x_7696__boxed_1386_, v_toPure_1379_, v_us_1380_, v_snd_1381_, v___x_1382_, v_rb_1383_);
lean_dec(v___x_1382_);
lean_dec(v___x_1373_);
return v_res_1387_;
}
}
static lean_object* _init_l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux___redArg___closed__0(void){
_start:
{
lean_object* v___x_1391_; 
v___x_1391_ = l_instMonadEIO___redArg();
return v___x_1391_;
}
}
static lean_object* _init_l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux___redArg___closed__1(void){
_start:
{
lean_object* v___x_1392_; lean_object* v___x_1393_; 
v___x_1392_ = lean_obj_once(&l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux___redArg___closed__0, &l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux___redArg___closed__0_once, _init_l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux___redArg___closed__0);
v___x_1393_ = l_StateRefT_x27_instMonad___redArg(v___x_1392_);
return v___x_1393_;
}
}
static lean_object* _init_l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux___redArg___closed__8(void){
_start:
{
lean_object* v___x_1399_; lean_object* v___x_1400_; lean_object* v___x_1401_; 
v___x_1399_ = l_Lean_Core_instMonadTraceCoreM;
v___x_1400_ = ((lean_object*)(l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux___redArg___closed__7));
v___x_1401_ = l_Lean_instMonadTraceOfMonadLift___redArg(v___x_1400_, v___x_1399_);
return v___x_1401_;
}
}
static lean_object* _init_l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux___redArg___closed__9(void){
_start:
{
lean_object* v___x_1403_; lean_object* v___f_1404_; lean_object* v___x_1405_; 
v___x_1403_ = lean_obj_once(&l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux___redArg___closed__8, &l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux___redArg___closed__8_once, _init_l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux___redArg___closed__8);
v___f_1404_ = ((lean_object*)(l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux___redArg___closed__6));
v___x_1405_ = l_Lean_instMonadTraceOfMonadLift___redArg(v___f_1404_, v___x_1403_);
return v___x_1405_;
}
}
static lean_object* _init_l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux___redArg___closed__12(void){
_start:
{
lean_object* v___x_1407_; lean_object* v___x_1408_; lean_object* v___x_1409_; lean_object* v___x_1410_; 
v___x_1407_ = l_Lean_Core_instMonadQuotationCoreM;
v___x_1408_ = ((lean_object*)(l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux___redArg___closed__7));
v___x_1409_ = ((lean_object*)(l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux___redArg___closed__11));
v___x_1410_ = l_Lean_instMonadQuotationOfMonadFunctorOfMonadLift___redArg(v___x_1409_, v___x_1408_, v___x_1407_);
return v___x_1410_;
}
}
static lean_object* _init_l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux___redArg___closed__13(void){
_start:
{
lean_object* v___x_1412_; lean_object* v___f_1413_; lean_object* v___f_1414_; lean_object* v___x_1415_; 
v___x_1412_ = lean_obj_once(&l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux___redArg___closed__12, &l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux___redArg___closed__12_once, _init_l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux___redArg___closed__12);
v___f_1413_ = ((lean_object*)(l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux___redArg___closed__6));
v___f_1414_ = ((lean_object*)(l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux___redArg___closed__10));
v___x_1415_ = l_Lean_instMonadQuotationOfMonadFunctorOfMonadLift___redArg(v___f_1414_, v___f_1413_, v___x_1412_);
return v___x_1415_;
}
}
static lean_object* _init_l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux___redArg___closed__15(void){
_start:
{
lean_object* v___x_1417_; lean_object* v___x_1418_; lean_object* v___x_1419_; lean_object* v___x_1420_; lean_object* v___x_1421_; lean_object* v___x_1422_; 
v___x_1417_ = ((lean_object*)(l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux___redArg___closed__14));
v___x_1418_ = lean_unsigned_to_nat(34u);
v___x_1419_ = lean_unsigned_to_nat(217u);
v___x_1420_ = ((lean_object*)(l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux___redArg___lam__7___closed__4));
v___x_1421_ = ((lean_object*)(l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux___redArg___lam__7___closed__3));
v___x_1422_ = l_mkPanicMessageWithDecl(v___x_1421_, v___x_1420_, v___x_1419_, v___x_1418_, v___x_1417_);
return v___x_1422_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux___redArg___lam__4(lean_object* v_declName_1423_, lean_object* v_type_1424_, lean_object* v_value_1425_, uint8_t v___y_1426_, lean_object* v___x_1427_, lean_object* v_toPure_1428_, lean_object* v_us_1429_, uint8_t v___x_1430_, lean_object* v_decl_1431_, lean_object* v_x_1432_, lean_object* v_i_1433_, lean_object* v_xs_1434_, lean_object* v_inst_1435_, lean_object* v_inst_1436_, lean_object* v_inst_1437_, lean_object* v_inst_1438_, lean_object* v_info_1439_, lean_object* v_fixed_1440_, lean_object* v_used_1441_, lean_object* v_body_1442_, lean_object* v_toBind_1443_, lean_object* v_withNewLemmas_1444_, lean_object* v_val_x27_1445_, lean_object* v_val_1446_, uint8_t v___x_1447_, lean_object* v_____r_1448_){
_start:
{
uint8_t v___y_1450_; lean_object* v___y_1451_; uint8_t v___y_1468_; uint8_t v___x_1470_; 
v___x_1470_ = lean_expr_eqv(v_val_1446_, v_val_x27_1445_);
if (v___x_1470_ == 0)
{
v___y_1468_ = v___y_1426_;
goto v___jp_1467_;
}
else
{
v___y_1468_ = v___x_1447_;
goto v___jp_1467_;
}
v___jp_1449_:
{
lean_object* v___x_1452_; lean_object* v___x_1453_; lean_object* v___x_1454_; lean_object* v___f_1455_; lean_object* v___x_1456_; lean_object* v___x_1457_; lean_object* v___x_1458_; lean_object* v___x_1459_; lean_object* v___x_1460_; lean_object* v___x_1461_; lean_object* v___x_1462_; lean_object* v___x_1463_; lean_object* v___x_1464_; lean_object* v___x_1465_; lean_object* v___x_1466_; 
v___x_1452_ = lean_box(v___y_1426_);
v___x_1453_ = lean_box(v___y_1450_);
v___x_1454_ = lean_box(v___x_1430_);
v___f_1455_ = lean_alloc_closure((void*)(l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux___redArg___lam__3___boxed), 11, 10);
lean_closure_set(v___f_1455_, 0, v_declName_1423_);
lean_closure_set(v___f_1455_, 1, v_type_1424_);
lean_closure_set(v___f_1455_, 2, v___y_1451_);
lean_closure_set(v___f_1455_, 3, v_value_1425_);
lean_closure_set(v___f_1455_, 4, v___x_1452_);
lean_closure_set(v___f_1455_, 5, v___x_1427_);
lean_closure_set(v___f_1455_, 6, v___x_1453_);
lean_closure_set(v___f_1455_, 7, v_toPure_1428_);
lean_closure_set(v___f_1455_, 8, v_us_1429_);
lean_closure_set(v___f_1455_, 9, v___x_1454_);
v___x_1456_ = lean_box(0);
v___x_1457_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1457_, 0, v_decl_1431_);
lean_ctor_set(v___x_1457_, 1, v___x_1456_);
v___x_1458_ = lean_unsigned_to_nat(1u);
v___x_1459_ = lean_mk_empty_array_with_capacity(v___x_1458_);
lean_inc_ref(v_x_1432_);
v___x_1460_ = lean_array_push(v___x_1459_, v_x_1432_);
v___x_1461_ = lean_nat_add(v_i_1433_, v___x_1458_);
v___x_1462_ = lean_array_push(v_xs_1434_, v_x_1432_);
lean_inc_ref(v_inst_1437_);
lean_inc_ref(v_inst_1435_);
v___x_1463_ = l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux___redArg(v_inst_1435_, v_inst_1436_, v_inst_1437_, v_inst_1438_, v_info_1439_, v_fixed_1440_, v_used_1441_, v_body_1442_, v___x_1461_, v___x_1462_);
v___x_1464_ = lean_apply_4(v_toBind_1443_, lean_box(0), lean_box(0), v___x_1463_, v___f_1455_);
v___x_1465_ = lean_apply_3(v_withNewLemmas_1444_, lean_box(0), v___x_1460_, v___x_1464_);
v___x_1466_ = l_Lean_Meta_withExistingLocalDecls___redArg(v_inst_1437_, v_inst_1435_, v___x_1457_, v___x_1465_);
return v___x_1466_;
}
v___jp_1467_:
{
if (v___y_1468_ == 0)
{
lean_inc_ref(v_value_1425_);
v___y_1450_ = v___y_1468_;
v___y_1451_ = v_value_1425_;
goto v___jp_1449_;
}
else
{
lean_object* v___x_1469_; 
v___x_1469_ = lean_expr_abstract(v_val_x27_1445_, v_xs_1434_);
v___y_1450_ = v___y_1468_;
v___y_1451_ = v___x_1469_;
goto v___jp_1449_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux___redArg___lam__4___boxed(lean_object** _args){
lean_object* v_declName_1471_ = _args[0];
lean_object* v_type_1472_ = _args[1];
lean_object* v_value_1473_ = _args[2];
lean_object* v___y_1474_ = _args[3];
lean_object* v___x_1475_ = _args[4];
lean_object* v_toPure_1476_ = _args[5];
lean_object* v_us_1477_ = _args[6];
lean_object* v___x_1478_ = _args[7];
lean_object* v_decl_1479_ = _args[8];
lean_object* v_x_1480_ = _args[9];
lean_object* v_i_1481_ = _args[10];
lean_object* v_xs_1482_ = _args[11];
lean_object* v_inst_1483_ = _args[12];
lean_object* v_inst_1484_ = _args[13];
lean_object* v_inst_1485_ = _args[14];
lean_object* v_inst_1486_ = _args[15];
lean_object* v_info_1487_ = _args[16];
lean_object* v_fixed_1488_ = _args[17];
lean_object* v_used_1489_ = _args[18];
lean_object* v_body_1490_ = _args[19];
lean_object* v_toBind_1491_ = _args[20];
lean_object* v_withNewLemmas_1492_ = _args[21];
lean_object* v_val_x27_1493_ = _args[22];
lean_object* v_val_1494_ = _args[23];
lean_object* v___x_1495_ = _args[24];
lean_object* v_____r_1496_ = _args[25];
_start:
{
uint8_t v___y_7954__boxed_1497_; uint8_t v___x_7956__boxed_1498_; uint8_t v___x_7962__boxed_1499_; lean_object* v_res_1500_; 
v___y_7954__boxed_1497_ = lean_unbox(v___y_1474_);
v___x_7956__boxed_1498_ = lean_unbox(v___x_1478_);
v___x_7962__boxed_1499_ = lean_unbox(v___x_1495_);
v_res_1500_ = l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux___redArg___lam__4(v_declName_1471_, v_type_1472_, v_value_1473_, v___y_7954__boxed_1497_, v___x_1475_, v_toPure_1476_, v_us_1477_, v___x_7956__boxed_1498_, v_decl_1479_, v_x_1480_, v_i_1481_, v_xs_1482_, v_inst_1483_, v_inst_1484_, v_inst_1485_, v_inst_1486_, v_info_1487_, v_fixed_1488_, v_used_1489_, v_body_1490_, v_toBind_1491_, v_withNewLemmas_1492_, v_val_x27_1493_, v_val_1494_, v___x_7962__boxed_1499_, v_____r_1496_);
lean_dec_ref(v_val_1494_);
lean_dec_ref(v_val_x27_1493_);
lean_dec(v_i_1481_);
return v_res_1500_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux___redArg___lam__6(lean_object* v_declName_1501_, lean_object* v_type_1502_, lean_object* v_value_1503_, uint8_t v___y_1504_, lean_object* v___x_1505_, lean_object* v_toPure_1506_, lean_object* v_us_1507_, uint8_t v___x_1508_, lean_object* v_decl_1509_, lean_object* v_x_1510_, lean_object* v_i_1511_, lean_object* v_xs_1512_, lean_object* v_inst_1513_, lean_object* v_inst_1514_, lean_object* v_inst_1515_, lean_object* v_inst_1516_, lean_object* v_info_1517_, lean_object* v_fixed_1518_, lean_object* v_used_1519_, lean_object* v_body_1520_, lean_object* v_toBind_1521_, lean_object* v_withNewLemmas_1522_, lean_object* v_val_1523_, uint8_t v___x_1524_, lean_object* v___x_1525_, lean_object* v___x_1526_, lean_object* v_toMonadRef_1527_, lean_object* v___x_1528_, lean_object* v_val_x27_1529_){
_start:
{
lean_object* v___x_1530_; lean_object* v___x_1531_; lean_object* v___x_1532_; lean_object* v___f_1533_; lean_object* v_cls_1534_; lean_object* v___f_1535_; lean_object* v___x_1536_; lean_object* v___x_1537_; 
v___x_1530_ = lean_box(v___y_1504_);
v___x_1531_ = lean_box(v___x_1508_);
v___x_1532_ = lean_box(v___x_1524_);
lean_inc_ref(v_val_1523_);
lean_inc_ref(v_val_x27_1529_);
lean_inc(v_toBind_1521_);
lean_inc(v_inst_1514_);
lean_inc(v_declName_1501_);
v___f_1533_ = lean_alloc_closure((void*)(l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux___redArg___lam__4___boxed), 26, 25);
lean_closure_set(v___f_1533_, 0, v_declName_1501_);
lean_closure_set(v___f_1533_, 1, v_type_1502_);
lean_closure_set(v___f_1533_, 2, v_value_1503_);
lean_closure_set(v___f_1533_, 3, v___x_1530_);
lean_closure_set(v___f_1533_, 4, v___x_1505_);
lean_closure_set(v___f_1533_, 5, v_toPure_1506_);
lean_closure_set(v___f_1533_, 6, v_us_1507_);
lean_closure_set(v___f_1533_, 7, v___x_1531_);
lean_closure_set(v___f_1533_, 8, v_decl_1509_);
lean_closure_set(v___f_1533_, 9, v_x_1510_);
lean_closure_set(v___f_1533_, 10, v_i_1511_);
lean_closure_set(v___f_1533_, 11, v_xs_1512_);
lean_closure_set(v___f_1533_, 12, v_inst_1513_);
lean_closure_set(v___f_1533_, 13, v_inst_1514_);
lean_closure_set(v___f_1533_, 14, v_inst_1515_);
lean_closure_set(v___f_1533_, 15, v_inst_1516_);
lean_closure_set(v___f_1533_, 16, v_info_1517_);
lean_closure_set(v___f_1533_, 17, v_fixed_1518_);
lean_closure_set(v___f_1533_, 18, v_used_1519_);
lean_closure_set(v___f_1533_, 19, v_body_1520_);
lean_closure_set(v___f_1533_, 20, v_toBind_1521_);
lean_closure_set(v___f_1533_, 21, v_withNewLemmas_1522_);
lean_closure_set(v___f_1533_, 22, v_val_x27_1529_);
lean_closure_set(v___f_1533_, 23, v_val_1523_);
lean_closure_set(v___f_1533_, 24, v___x_1532_);
v_cls_1534_ = ((lean_object*)(l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux___redArg___lam__12___closed__4));
v___f_1535_ = lean_alloc_closure((void*)(l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux___redArg___lam__5___boxed), 13, 8);
lean_closure_set(v___f_1535_, 0, v_cls_1534_);
lean_closure_set(v___f_1535_, 1, v_declName_1501_);
lean_closure_set(v___f_1535_, 2, v_val_1523_);
lean_closure_set(v___f_1535_, 3, v_val_x27_1529_);
lean_closure_set(v___f_1535_, 4, v___x_1525_);
lean_closure_set(v___f_1535_, 5, v___x_1526_);
lean_closure_set(v___f_1535_, 6, v_toMonadRef_1527_);
lean_closure_set(v___f_1535_, 7, v___x_1528_);
v___x_1536_ = lean_apply_2(v_inst_1514_, lean_box(0), v___f_1535_);
v___x_1537_ = lean_apply_4(v_toBind_1521_, lean_box(0), lean_box(0), v___x_1536_, v___f_1533_);
return v___x_1537_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux___redArg___lam__6___boxed(lean_object** _args){
lean_object* v_declName_1538_ = _args[0];
lean_object* v_type_1539_ = _args[1];
lean_object* v_value_1540_ = _args[2];
lean_object* v___y_1541_ = _args[3];
lean_object* v___x_1542_ = _args[4];
lean_object* v_toPure_1543_ = _args[5];
lean_object* v_us_1544_ = _args[6];
lean_object* v___x_1545_ = _args[7];
lean_object* v_decl_1546_ = _args[8];
lean_object* v_x_1547_ = _args[9];
lean_object* v_i_1548_ = _args[10];
lean_object* v_xs_1549_ = _args[11];
lean_object* v_inst_1550_ = _args[12];
lean_object* v_inst_1551_ = _args[13];
lean_object* v_inst_1552_ = _args[14];
lean_object* v_inst_1553_ = _args[15];
lean_object* v_info_1554_ = _args[16];
lean_object* v_fixed_1555_ = _args[17];
lean_object* v_used_1556_ = _args[18];
lean_object* v_body_1557_ = _args[19];
lean_object* v_toBind_1558_ = _args[20];
lean_object* v_withNewLemmas_1559_ = _args[21];
lean_object* v_val_1560_ = _args[22];
lean_object* v___x_1561_ = _args[23];
lean_object* v___x_1562_ = _args[24];
lean_object* v___x_1563_ = _args[25];
lean_object* v_toMonadRef_1564_ = _args[26];
lean_object* v___x_1565_ = _args[27];
lean_object* v_val_x27_1566_ = _args[28];
_start:
{
uint8_t v___y_7901__boxed_1567_; uint8_t v___x_7903__boxed_1568_; uint8_t v___x_7909__boxed_1569_; lean_object* v_res_1570_; 
v___y_7901__boxed_1567_ = lean_unbox(v___y_1541_);
v___x_7903__boxed_1568_ = lean_unbox(v___x_1545_);
v___x_7909__boxed_1569_ = lean_unbox(v___x_1561_);
v_res_1570_ = l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux___redArg___lam__6(v_declName_1538_, v_type_1539_, v_value_1540_, v___y_7901__boxed_1567_, v___x_1542_, v_toPure_1543_, v_us_1544_, v___x_7903__boxed_1568_, v_decl_1546_, v_x_1547_, v_i_1548_, v_xs_1549_, v_inst_1550_, v_inst_1551_, v_inst_1552_, v_inst_1553_, v_info_1554_, v_fixed_1555_, v_used_1556_, v_body_1557_, v_toBind_1558_, v_withNewLemmas_1559_, v_val_1560_, v___x_7909__boxed_1569_, v___x_1562_, v___x_1563_, v_toMonadRef_1564_, v___x_1565_, v_val_x27_1566_);
return v_res_1570_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux___redArg___lam__8(lean_object* v_decl_1571_, lean_object* v_declName_1572_, lean_object* v_type_1573_, lean_object* v_value_1574_, uint8_t v___x_1575_, lean_object* v___x_1576_, uint8_t v___x_1577_, lean_object* v_toPure_1578_, lean_object* v_us_1579_, lean_object* v___x_1580_, lean_object* v_x_1581_, lean_object* v_i_1582_, lean_object* v_xs_1583_, lean_object* v_inst_1584_, lean_object* v_inst_1585_, lean_object* v_inst_1586_, lean_object* v_inst_1587_, lean_object* v_info_1588_, lean_object* v_fixed_1589_, lean_object* v_used_1590_, lean_object* v_body_1591_, lean_object* v_toBind_1592_, lean_object* v_withNewLemmas_1593_, lean_object* v_____x_1594_){
_start:
{
lean_object* v_snd_1595_; lean_object* v_fst_1596_; lean_object* v_fst_1597_; lean_object* v_snd_1598_; lean_object* v___x_1600_; uint8_t v_isShared_1601_; uint8_t v_isSharedCheck_1618_; 
v_snd_1595_ = lean_ctor_get(v_____x_1594_, 1);
lean_inc(v_snd_1595_);
v_fst_1596_ = lean_ctor_get(v_____x_1594_, 0);
lean_inc(v_fst_1596_);
lean_dec_ref(v_____x_1594_);
v_fst_1597_ = lean_ctor_get(v_snd_1595_, 0);
v_snd_1598_ = lean_ctor_get(v_snd_1595_, 1);
v_isSharedCheck_1618_ = !lean_is_exclusive(v_snd_1595_);
if (v_isSharedCheck_1618_ == 0)
{
v___x_1600_ = v_snd_1595_;
v_isShared_1601_ = v_isSharedCheck_1618_;
goto v_resetjp_1599_;
}
else
{
lean_inc(v_snd_1598_);
lean_inc(v_fst_1597_);
lean_dec(v_snd_1595_);
v___x_1600_ = lean_box(0);
v_isShared_1601_ = v_isSharedCheck_1618_;
goto v_resetjp_1599_;
}
v_resetjp_1599_:
{
lean_object* v___x_1602_; lean_object* v___x_1604_; 
v___x_1602_ = lean_box(0);
if (v_isShared_1601_ == 0)
{
lean_ctor_set_tag(v___x_1600_, 1);
lean_ctor_set(v___x_1600_, 1, v___x_1602_);
lean_ctor_set(v___x_1600_, 0, v_decl_1571_);
v___x_1604_ = v___x_1600_;
goto v_reusejp_1603_;
}
else
{
lean_object* v_reuseFailAlloc_1617_; 
v_reuseFailAlloc_1617_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1617_, 0, v_decl_1571_);
lean_ctor_set(v_reuseFailAlloc_1617_, 1, v___x_1602_);
v___x_1604_ = v_reuseFailAlloc_1617_;
goto v_reusejp_1603_;
}
v_reusejp_1603_:
{
lean_object* v___x_1605_; lean_object* v___x_1606_; lean_object* v___x_1607_; lean_object* v___f_1608_; lean_object* v___x_1609_; lean_object* v___x_1610_; lean_object* v___x_1611_; lean_object* v___x_1612_; lean_object* v___x_1613_; lean_object* v___x_1614_; lean_object* v___x_1615_; lean_object* v___x_1616_; 
v___x_1605_ = lean_unsigned_to_nat(1u);
v___x_1606_ = lean_box(v___x_1575_);
v___x_1607_ = lean_box(v___x_1577_);
v___f_1608_ = lean_alloc_closure((void*)(l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux___redArg___lam__7___boxed), 14, 13);
lean_closure_set(v___f_1608_, 0, v_declName_1572_);
lean_closure_set(v___f_1608_, 1, v_type_1573_);
lean_closure_set(v___f_1608_, 2, v_fst_1596_);
lean_closure_set(v___f_1608_, 3, v___x_1605_);
lean_closure_set(v___f_1608_, 4, v_value_1574_);
lean_closure_set(v___f_1608_, 5, v___x_1606_);
lean_closure_set(v___f_1608_, 6, v_fst_1597_);
lean_closure_set(v___f_1608_, 7, v___x_1576_);
lean_closure_set(v___f_1608_, 8, v___x_1607_);
lean_closure_set(v___f_1608_, 9, v_toPure_1578_);
lean_closure_set(v___f_1608_, 10, v_us_1579_);
lean_closure_set(v___f_1608_, 11, v_snd_1598_);
lean_closure_set(v___f_1608_, 12, v___x_1580_);
v___x_1609_ = lean_mk_empty_array_with_capacity(v___x_1605_);
lean_inc_ref(v_x_1581_);
v___x_1610_ = lean_array_push(v___x_1609_, v_x_1581_);
v___x_1611_ = lean_nat_add(v_i_1582_, v___x_1605_);
v___x_1612_ = lean_array_push(v_xs_1583_, v_x_1581_);
lean_inc_ref(v_inst_1586_);
lean_inc_ref(v_inst_1584_);
v___x_1613_ = l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux___redArg(v_inst_1584_, v_inst_1585_, v_inst_1586_, v_inst_1587_, v_info_1588_, v_fixed_1589_, v_used_1590_, v_body_1591_, v___x_1611_, v___x_1612_);
v___x_1614_ = lean_apply_4(v_toBind_1592_, lean_box(0), lean_box(0), v___x_1613_, v___f_1608_);
v___x_1615_ = lean_apply_3(v_withNewLemmas_1593_, lean_box(0), v___x_1610_, v___x_1614_);
v___x_1616_ = l_Lean_Meta_withExistingLocalDecls___redArg(v_inst_1586_, v_inst_1584_, v___x_1604_, v___x_1615_);
return v___x_1616_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux___redArg___lam__8___boxed(lean_object** _args){
lean_object* v_decl_1619_ = _args[0];
lean_object* v_declName_1620_ = _args[1];
lean_object* v_type_1621_ = _args[2];
lean_object* v_value_1622_ = _args[3];
lean_object* v___x_1623_ = _args[4];
lean_object* v___x_1624_ = _args[5];
lean_object* v___x_1625_ = _args[6];
lean_object* v_toPure_1626_ = _args[7];
lean_object* v_us_1627_ = _args[8];
lean_object* v___x_1628_ = _args[9];
lean_object* v_x_1629_ = _args[10];
lean_object* v_i_1630_ = _args[11];
lean_object* v_xs_1631_ = _args[12];
lean_object* v_inst_1632_ = _args[13];
lean_object* v_inst_1633_ = _args[14];
lean_object* v_inst_1634_ = _args[15];
lean_object* v_inst_1635_ = _args[16];
lean_object* v_info_1636_ = _args[17];
lean_object* v_fixed_1637_ = _args[18];
lean_object* v_used_1638_ = _args[19];
lean_object* v_body_1639_ = _args[20];
lean_object* v_toBind_1640_ = _args[21];
lean_object* v_withNewLemmas_1641_ = _args[22];
lean_object* v_____x_1642_ = _args[23];
_start:
{
uint8_t v___x_7925__boxed_1643_; uint8_t v___x_7927__boxed_1644_; lean_object* v_res_1645_; 
v___x_7925__boxed_1643_ = lean_unbox(v___x_1623_);
v___x_7927__boxed_1644_ = lean_unbox(v___x_1625_);
v_res_1645_ = l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux___redArg___lam__8(v_decl_1619_, v_declName_1620_, v_type_1621_, v_value_1622_, v___x_7925__boxed_1643_, v___x_1624_, v___x_7927__boxed_1644_, v_toPure_1626_, v_us_1627_, v___x_1628_, v_x_1629_, v_i_1630_, v_xs_1631_, v_inst_1632_, v_inst_1633_, v_inst_1634_, v_inst_1635_, v_info_1636_, v_fixed_1637_, v_used_1638_, v_body_1639_, v_toBind_1640_, v_withNewLemmas_1641_, v_____x_1642_);
lean_dec(v_i_1630_);
return v_res_1645_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux___redArg___lam__14___boxed(lean_object** _args){
lean_object* v___x_1646_ = _args[0];
lean_object* v_declName_1647_ = _args[1];
lean_object* v_type_1648_ = _args[2];
lean_object* v_value_1649_ = _args[3];
lean_object* v_us_1650_ = _args[4];
lean_object* v___x_1651_ = _args[5];
lean_object* v___x_1652_ = _args[6];
lean_object* v_toPure_1653_ = _args[7];
lean_object* v_i_1654_ = _args[8];
lean_object* v_xs_1655_ = _args[9];
lean_object* v_inst_1656_ = _args[10];
lean_object* v_inst_1657_ = _args[11];
lean_object* v_inst_1658_ = _args[12];
lean_object* v_inst_1659_ = _args[13];
lean_object* v_info_1660_ = _args[14];
lean_object* v_fixed_1661_ = _args[15];
lean_object* v_used_1662_ = _args[16];
lean_object* v_body_1663_ = _args[17];
lean_object* v_toBind_1664_ = _args[18];
lean_object* v_____r_1665_ = _args[19];
_start:
{
uint8_t v___x_7884__boxed_1666_; lean_object* v_res_1667_; 
v___x_7884__boxed_1666_ = lean_unbox(v___x_1652_);
v_res_1667_ = l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux___redArg___lam__14(v___x_1646_, v_declName_1647_, v_type_1648_, v_value_1649_, v_us_1650_, v___x_1651_, v___x_7884__boxed_1666_, v_toPure_1653_, v_i_1654_, v_xs_1655_, v_inst_1656_, v_inst_1657_, v_inst_1658_, v_inst_1659_, v_info_1660_, v_fixed_1661_, v_used_1662_, v_body_1663_, v_toBind_1664_, v_____r_1665_);
lean_dec(v_i_1654_);
return v_res_1667_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux___redArg(lean_object* v_inst_1668_, lean_object* v_inst_1669_, lean_object* v_inst_1670_, lean_object* v_inst_1671_, lean_object* v_info_1672_, lean_object* v_fixed_1673_, lean_object* v_used_1674_, lean_object* v_e_1675_, lean_object* v_i_1676_, lean_object* v_xs_1677_){
_start:
{
lean_object* v___x_1678_; lean_object* v_toApplicative_1679_; lean_object* v_toFunctor_1680_; lean_object* v_toSeq_1681_; lean_object* v_toSeqLeft_1682_; lean_object* v_toSeqRight_1683_; lean_object* v___f_1684_; lean_object* v___f_1685_; lean_object* v___f_1686_; lean_object* v___f_1687_; lean_object* v___x_1688_; lean_object* v___f_1689_; lean_object* v___f_1690_; lean_object* v___f_1691_; lean_object* v___x_1692_; lean_object* v___x_1693_; lean_object* v___x_1694_; lean_object* v_toApplicative_1695_; lean_object* v___x_1697_; uint8_t v_isShared_1698_; uint8_t v_isSharedCheck_1796_; 
v___x_1678_ = lean_obj_once(&l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux___redArg___closed__1, &l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux___redArg___closed__1_once, _init_l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux___redArg___closed__1);
v_toApplicative_1679_ = lean_ctor_get(v___x_1678_, 0);
v_toFunctor_1680_ = lean_ctor_get(v_toApplicative_1679_, 0);
v_toSeq_1681_ = lean_ctor_get(v_toApplicative_1679_, 2);
v_toSeqLeft_1682_ = lean_ctor_get(v_toApplicative_1679_, 3);
v_toSeqRight_1683_ = lean_ctor_get(v_toApplicative_1679_, 4);
v___f_1684_ = ((lean_object*)(l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux___redArg___closed__2));
v___f_1685_ = ((lean_object*)(l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux___redArg___closed__3));
lean_inc_ref_n(v_toFunctor_1680_, 2);
v___f_1686_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__0), 6, 1);
lean_closure_set(v___f_1686_, 0, v_toFunctor_1680_);
v___f_1687_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_1687_, 0, v_toFunctor_1680_);
v___x_1688_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1688_, 0, v___f_1686_);
lean_ctor_set(v___x_1688_, 1, v___f_1687_);
lean_inc(v_toSeqRight_1683_);
v___f_1689_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_1689_, 0, v_toSeqRight_1683_);
lean_inc(v_toSeqLeft_1682_);
v___f_1690_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__3), 6, 1);
lean_closure_set(v___f_1690_, 0, v_toSeqLeft_1682_);
lean_inc(v_toSeq_1681_);
v___f_1691_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__4), 6, 1);
lean_closure_set(v___f_1691_, 0, v_toSeq_1681_);
v___x_1692_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_1692_, 0, v___x_1688_);
lean_ctor_set(v___x_1692_, 1, v___f_1684_);
lean_ctor_set(v___x_1692_, 2, v___f_1691_);
lean_ctor_set(v___x_1692_, 3, v___f_1690_);
lean_ctor_set(v___x_1692_, 4, v___f_1689_);
v___x_1693_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1693_, 0, v___x_1692_);
lean_ctor_set(v___x_1693_, 1, v___f_1685_);
v___x_1694_ = l_StateRefT_x27_instMonad___redArg(v___x_1693_);
v_toApplicative_1695_ = lean_ctor_get(v___x_1694_, 0);
v_isSharedCheck_1796_ = !lean_is_exclusive(v___x_1694_);
if (v_isSharedCheck_1796_ == 0)
{
lean_object* v_unused_1797_; 
v_unused_1797_ = lean_ctor_get(v___x_1694_, 1);
lean_dec(v_unused_1797_);
v___x_1697_ = v___x_1694_;
v_isShared_1698_ = v_isSharedCheck_1796_;
goto v_resetjp_1696_;
}
else
{
lean_inc(v_toApplicative_1695_);
lean_dec(v___x_1694_);
v___x_1697_ = lean_box(0);
v_isShared_1698_ = v_isSharedCheck_1796_;
goto v_resetjp_1696_;
}
v_resetjp_1696_:
{
lean_object* v_toFunctor_1699_; lean_object* v_toSeq_1700_; lean_object* v_toSeqLeft_1701_; lean_object* v_toSeqRight_1702_; lean_object* v___x_1704_; uint8_t v_isShared_1705_; uint8_t v_isSharedCheck_1794_; 
v_toFunctor_1699_ = lean_ctor_get(v_toApplicative_1695_, 0);
v_toSeq_1700_ = lean_ctor_get(v_toApplicative_1695_, 2);
v_toSeqLeft_1701_ = lean_ctor_get(v_toApplicative_1695_, 3);
v_toSeqRight_1702_ = lean_ctor_get(v_toApplicative_1695_, 4);
v_isSharedCheck_1794_ = !lean_is_exclusive(v_toApplicative_1695_);
if (v_isSharedCheck_1794_ == 0)
{
lean_object* v_unused_1795_; 
v_unused_1795_ = lean_ctor_get(v_toApplicative_1695_, 1);
lean_dec(v_unused_1795_);
v___x_1704_ = v_toApplicative_1695_;
v_isShared_1705_ = v_isSharedCheck_1794_;
goto v_resetjp_1703_;
}
else
{
lean_inc(v_toSeqRight_1702_);
lean_inc(v_toSeqLeft_1701_);
lean_inc(v_toSeq_1700_);
lean_inc(v_toFunctor_1699_);
lean_dec(v_toApplicative_1695_);
v___x_1704_ = lean_box(0);
v_isShared_1705_ = v_isSharedCheck_1794_;
goto v_resetjp_1703_;
}
v_resetjp_1703_:
{
lean_object* v___f_1706_; lean_object* v___f_1707_; lean_object* v___f_1708_; lean_object* v___f_1709_; lean_object* v___x_1710_; lean_object* v___f_1711_; lean_object* v___f_1712_; lean_object* v___f_1713_; lean_object* v___x_1715_; 
v___f_1706_ = ((lean_object*)(l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux___redArg___closed__4));
v___f_1707_ = ((lean_object*)(l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux___redArg___closed__5));
lean_inc_ref(v_toFunctor_1699_);
v___f_1708_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__0), 6, 1);
lean_closure_set(v___f_1708_, 0, v_toFunctor_1699_);
v___f_1709_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_1709_, 0, v_toFunctor_1699_);
v___x_1710_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1710_, 0, v___f_1708_);
lean_ctor_set(v___x_1710_, 1, v___f_1709_);
v___f_1711_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_1711_, 0, v_toSeqRight_1702_);
v___f_1712_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__3), 6, 1);
lean_closure_set(v___f_1712_, 0, v_toSeqLeft_1701_);
v___f_1713_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__4), 6, 1);
lean_closure_set(v___f_1713_, 0, v_toSeq_1700_);
if (v_isShared_1705_ == 0)
{
lean_ctor_set(v___x_1704_, 4, v___f_1711_);
lean_ctor_set(v___x_1704_, 3, v___f_1712_);
lean_ctor_set(v___x_1704_, 2, v___f_1713_);
lean_ctor_set(v___x_1704_, 1, v___f_1706_);
lean_ctor_set(v___x_1704_, 0, v___x_1710_);
v___x_1715_ = v___x_1704_;
goto v_reusejp_1714_;
}
else
{
lean_object* v_reuseFailAlloc_1793_; 
v_reuseFailAlloc_1793_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1793_, 0, v___x_1710_);
lean_ctor_set(v_reuseFailAlloc_1793_, 1, v___f_1706_);
lean_ctor_set(v_reuseFailAlloc_1793_, 2, v___f_1713_);
lean_ctor_set(v_reuseFailAlloc_1793_, 3, v___f_1712_);
lean_ctor_set(v_reuseFailAlloc_1793_, 4, v___f_1711_);
v___x_1715_ = v_reuseFailAlloc_1793_;
goto v_reusejp_1714_;
}
v_reusejp_1714_:
{
lean_object* v___x_1717_; 
if (v_isShared_1698_ == 0)
{
lean_ctor_set(v___x_1697_, 1, v___f_1707_);
lean_ctor_set(v___x_1697_, 0, v___x_1715_);
v___x_1717_ = v___x_1697_;
goto v_reusejp_1716_;
}
else
{
lean_object* v_reuseFailAlloc_1792_; 
v_reuseFailAlloc_1792_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1792_, 0, v___x_1715_);
lean_ctor_set(v_reuseFailAlloc_1792_, 1, v___f_1707_);
v___x_1717_ = v_reuseFailAlloc_1792_;
goto v_reusejp_1716_;
}
v_reusejp_1716_:
{
lean_object* v___x_1718_; lean_object* v___x_1719_; lean_object* v_toApplicative_1720_; lean_object* v_toMonadRef_1721_; lean_object* v_haveInfo_1722_; lean_object* v_body_1723_; lean_object* v_bodyType_1724_; lean_object* v_level_1725_; lean_object* v_toBind_1726_; lean_object* v_toPure_1727_; lean_object* v___x_1728_; lean_object* v___x_1729_; uint8_t v___x_1730_; 
v___x_1718_ = lean_obj_once(&l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux___redArg___closed__9, &l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux___redArg___closed__9_once, _init_l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux___redArg___closed__9);
v___x_1719_ = lean_obj_once(&l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux___redArg___closed__13, &l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux___redArg___closed__13_once, _init_l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux___redArg___closed__13);
v_toApplicative_1720_ = lean_ctor_get(v_inst_1668_, 0);
v_toMonadRef_1721_ = lean_ctor_get(v___x_1719_, 0);
v_haveInfo_1722_ = lean_ctor_get(v_info_1672_, 0);
v_body_1723_ = lean_ctor_get(v_info_1672_, 3);
v_bodyType_1724_ = lean_ctor_get(v_info_1672_, 4);
v_level_1725_ = lean_ctor_get(v_info_1672_, 5);
v_toBind_1726_ = lean_ctor_get(v_inst_1668_, 1);
lean_inc(v_toBind_1726_);
v_toPure_1727_ = lean_ctor_get(v_toApplicative_1720_, 1);
lean_inc(v_toPure_1727_);
v___x_1728_ = l_Lean_Meta_instAddMessageContextMetaM;
v___x_1729_ = lean_array_get_size(v_haveInfo_1722_);
v___x_1730_ = lean_nat_dec_lt(v_i_1676_, v___x_1729_);
if (v___x_1730_ == 0)
{
lean_object* v___x_1731_; lean_object* v___f_1732_; lean_object* v_cls_1733_; lean_object* v___f_1734_; lean_object* v___x_1735_; lean_object* v___x_1736_; 
lean_inc(v_level_1725_);
lean_inc_ref(v_bodyType_1724_);
lean_inc_ref_n(v_body_1723_, 2);
lean_dec(v_i_1676_);
lean_dec_ref(v_used_1674_);
lean_dec_ref(v_fixed_1673_);
lean_dec_ref(v_info_1672_);
lean_dec_ref(v_inst_1670_);
lean_dec_ref(v_inst_1668_);
v___x_1731_ = lean_box(v___x_1730_);
lean_inc(v_toBind_1726_);
v___f_1732_ = lean_alloc_closure((void*)(l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux___redArg___lam__1___boxed), 10, 9);
lean_closure_set(v___f_1732_, 0, v_inst_1671_);
lean_closure_set(v___f_1732_, 1, v_bodyType_1724_);
lean_closure_set(v___f_1732_, 2, v_xs_1677_);
lean_closure_set(v___f_1732_, 3, v_level_1725_);
lean_closure_set(v___f_1732_, 4, v_e_1675_);
lean_closure_set(v___f_1732_, 5, v___x_1731_);
lean_closure_set(v___f_1732_, 6, v_toPure_1727_);
lean_closure_set(v___f_1732_, 7, v_body_1723_);
lean_closure_set(v___f_1732_, 8, v_toBind_1726_);
v_cls_1733_ = ((lean_object*)(l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux___redArg___lam__12___closed__4));
lean_inc_ref(v_toMonadRef_1721_);
v___f_1734_ = lean_alloc_closure((void*)(l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux___redArg___lam__2___boxed), 11, 6);
lean_closure_set(v___f_1734_, 0, v_cls_1733_);
lean_closure_set(v___f_1734_, 1, v_body_1723_);
lean_closure_set(v___f_1734_, 2, v___x_1717_);
lean_closure_set(v___f_1734_, 3, v___x_1718_);
lean_closure_set(v___f_1734_, 4, v_toMonadRef_1721_);
lean_closure_set(v___f_1734_, 5, v___x_1728_);
v___x_1735_ = lean_apply_2(v_inst_1669_, lean_box(0), v___f_1734_);
v___x_1736_ = lean_apply_4(v_toBind_1726_, lean_box(0), lean_box(0), v___x_1735_, v___f_1732_);
return v___x_1736_;
}
else
{
lean_object* v___x_1737_; lean_object* v___x_1738_; 
v___x_1737_ = l_Lean_Meta_instInhabitedSimpHaveResult_default;
lean_inc_ref(v_inst_1668_);
v___x_1738_ = l_instInhabitedOfMonad___redArg(v_inst_1668_, v___x_1737_);
if (lean_ptr_tag(v_e_1675_) == 8)
{
uint8_t v_nondep_1742_; 
v_nondep_1742_ = lean_ctor_get_uint8(v_e_1675_, sizeof(void*)*4 + 8);
if (v_nondep_1742_ == 1)
{
lean_object* v_declName_1743_; lean_object* v_type_1744_; lean_object* v_value_1745_; lean_object* v_body_1746_; lean_object* v_hinfo_1747_; lean_object* v_decl_1748_; lean_object* v_level_1749_; lean_object* v_x_1750_; lean_object* v_val_1751_; lean_object* v___x_1752_; lean_object* v___x_1753_; lean_object* v_us_1754_; uint8_t v___y_1756_; uint8_t v___y_1757_; lean_object* v___x_1782_; uint8_t v___x_1783_; 
v_declName_1743_ = lean_ctor_get(v_e_1675_, 0);
lean_inc(v_declName_1743_);
v_type_1744_ = lean_ctor_get(v_e_1675_, 1);
lean_inc_ref(v_type_1744_);
v_value_1745_ = lean_ctor_get(v_e_1675_, 2);
lean_inc_ref(v_value_1745_);
v_body_1746_ = lean_ctor_get(v_e_1675_, 3);
lean_inc_ref(v_body_1746_);
lean_dec_ref_known(v_e_1675_, 4);
v_hinfo_1747_ = lean_array_fget_borrowed(v_haveInfo_1722_, v_i_1676_);
v_decl_1748_ = lean_ctor_get(v_hinfo_1747_, 2);
v_level_1749_ = lean_ctor_get(v_hinfo_1747_, 3);
lean_inc_ref(v_decl_1748_);
v_x_1750_ = l_Lean_LocalDecl_toExpr(v_decl_1748_);
v_val_1751_ = l_Lean_LocalDecl_value(v_decl_1748_, v___x_1730_);
v___x_1752_ = lean_box(0);
lean_inc(v_level_1725_);
v___x_1753_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1753_, 0, v_level_1725_);
lean_ctor_set(v___x_1753_, 1, v___x_1752_);
lean_inc_ref(v___x_1753_);
lean_inc(v_level_1749_);
v_us_1754_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_us_1754_, 0, v_level_1749_);
lean_ctor_set(v_us_1754_, 1, v___x_1753_);
v___x_1782_ = lean_array_get_size(v_used_1674_);
v___x_1783_ = lean_nat_dec_lt(v_i_1676_, v___x_1782_);
if (v___x_1783_ == 0)
{
lean_inc_ref(v_decl_1748_);
goto v___jp_1766_;
}
else
{
lean_object* v___x_1784_; uint8_t v___x_1785_; 
v___x_1784_ = lean_array_fget_borrowed(v_used_1674_, v_i_1676_);
v___x_1785_ = lean_unbox(v___x_1784_);
if (v___x_1785_ == 0)
{
lean_object* v___x_1786_; lean_object* v___f_1787_; lean_object* v_cls_1788_; lean_object* v___f_1789_; lean_object* v___x_1790_; lean_object* v___x_1791_; 
lean_dec_ref(v_x_1750_);
lean_dec(v___x_1738_);
v___x_1786_ = lean_box(v___x_1730_);
lean_inc(v_toBind_1726_);
lean_inc(v_inst_1669_);
lean_inc(v_declName_1743_);
v___f_1787_ = lean_alloc_closure((void*)(l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux___redArg___lam__14___boxed), 20, 19);
lean_closure_set(v___f_1787_, 0, v___x_1752_);
lean_closure_set(v___f_1787_, 1, v_declName_1743_);
lean_closure_set(v___f_1787_, 2, v_type_1744_);
lean_closure_set(v___f_1787_, 3, v_value_1745_);
lean_closure_set(v___f_1787_, 4, v_us_1754_);
lean_closure_set(v___f_1787_, 5, v___x_1753_);
lean_closure_set(v___f_1787_, 6, v___x_1786_);
lean_closure_set(v___f_1787_, 7, v_toPure_1727_);
lean_closure_set(v___f_1787_, 8, v_i_1676_);
lean_closure_set(v___f_1787_, 9, v_xs_1677_);
lean_closure_set(v___f_1787_, 10, v_inst_1668_);
lean_closure_set(v___f_1787_, 11, v_inst_1669_);
lean_closure_set(v___f_1787_, 12, v_inst_1670_);
lean_closure_set(v___f_1787_, 13, v_inst_1671_);
lean_closure_set(v___f_1787_, 14, v_info_1672_);
lean_closure_set(v___f_1787_, 15, v_fixed_1673_);
lean_closure_set(v___f_1787_, 16, v_used_1674_);
lean_closure_set(v___f_1787_, 17, v_body_1746_);
lean_closure_set(v___f_1787_, 18, v_toBind_1726_);
v_cls_1788_ = ((lean_object*)(l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux___redArg___lam__12___closed__4));
lean_inc_ref(v_toMonadRef_1721_);
v___f_1789_ = lean_alloc_closure((void*)(l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux___redArg___lam__15___boxed), 12, 7);
lean_closure_set(v___f_1789_, 0, v_cls_1788_);
lean_closure_set(v___f_1789_, 1, v_declName_1743_);
lean_closure_set(v___f_1789_, 2, v_val_1751_);
lean_closure_set(v___f_1789_, 3, v___x_1717_);
lean_closure_set(v___f_1789_, 4, v___x_1718_);
lean_closure_set(v___f_1789_, 5, v_toMonadRef_1721_);
lean_closure_set(v___f_1789_, 6, v___x_1728_);
v___x_1790_ = lean_apply_2(v_inst_1669_, lean_box(0), v___f_1789_);
v___x_1791_ = lean_apply_4(v_toBind_1726_, lean_box(0), lean_box(0), v___x_1790_, v___f_1787_);
return v___x_1791_;
}
else
{
lean_inc_ref(v_decl_1748_);
goto v___jp_1766_;
}
}
v___jp_1755_:
{
lean_object* v_withNewLemmas_1758_; lean_object* v_dsimp_1759_; lean_object* v___x_1760_; lean_object* v___x_1761_; lean_object* v___x_1762_; lean_object* v___f_1763_; lean_object* v___x_1764_; lean_object* v___x_1765_; 
v_withNewLemmas_1758_ = lean_ctor_get(v_inst_1671_, 0);
lean_inc(v_withNewLemmas_1758_);
v_dsimp_1759_ = lean_ctor_get(v_inst_1671_, 1);
lean_inc(v_dsimp_1759_);
v___x_1760_ = lean_box(v___y_1757_);
v___x_1761_ = lean_box(v___x_1730_);
v___x_1762_ = lean_box(v___y_1756_);
lean_inc_ref(v_toMonadRef_1721_);
lean_inc_ref(v_val_1751_);
lean_inc(v_toBind_1726_);
v___f_1763_ = lean_alloc_closure((void*)(l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux___redArg___lam__6___boxed), 29, 28);
lean_closure_set(v___f_1763_, 0, v_declName_1743_);
lean_closure_set(v___f_1763_, 1, v_type_1744_);
lean_closure_set(v___f_1763_, 2, v_value_1745_);
lean_closure_set(v___f_1763_, 3, v___x_1760_);
lean_closure_set(v___f_1763_, 4, v___x_1753_);
lean_closure_set(v___f_1763_, 5, v_toPure_1727_);
lean_closure_set(v___f_1763_, 6, v_us_1754_);
lean_closure_set(v___f_1763_, 7, v___x_1761_);
lean_closure_set(v___f_1763_, 8, v_decl_1748_);
lean_closure_set(v___f_1763_, 9, v_x_1750_);
lean_closure_set(v___f_1763_, 10, v_i_1676_);
lean_closure_set(v___f_1763_, 11, v_xs_1677_);
lean_closure_set(v___f_1763_, 12, v_inst_1668_);
lean_closure_set(v___f_1763_, 13, v_inst_1669_);
lean_closure_set(v___f_1763_, 14, v_inst_1670_);
lean_closure_set(v___f_1763_, 15, v_inst_1671_);
lean_closure_set(v___f_1763_, 16, v_info_1672_);
lean_closure_set(v___f_1763_, 17, v_fixed_1673_);
lean_closure_set(v___f_1763_, 18, v_used_1674_);
lean_closure_set(v___f_1763_, 19, v_body_1746_);
lean_closure_set(v___f_1763_, 20, v_toBind_1726_);
lean_closure_set(v___f_1763_, 21, v_withNewLemmas_1758_);
lean_closure_set(v___f_1763_, 22, v_val_1751_);
lean_closure_set(v___f_1763_, 23, v___x_1762_);
lean_closure_set(v___f_1763_, 24, v___x_1717_);
lean_closure_set(v___f_1763_, 25, v___x_1718_);
lean_closure_set(v___f_1763_, 26, v_toMonadRef_1721_);
lean_closure_set(v___f_1763_, 27, v___x_1728_);
v___x_1764_ = lean_apply_1(v_dsimp_1759_, v_val_1751_);
v___x_1765_ = lean_apply_4(v_toBind_1726_, lean_box(0), lean_box(0), v___x_1764_, v___f_1763_);
return v___x_1765_;
}
v___jp_1766_:
{
uint8_t v___x_1767_; lean_object* v___x_1768_; uint8_t v___x_1769_; 
v___x_1767_ = 0;
v___x_1768_ = lean_array_get_size(v_fixed_1673_);
v___x_1769_ = lean_nat_dec_lt(v_i_1676_, v___x_1768_);
if (v___x_1769_ == 0)
{
lean_dec(v___x_1738_);
v___y_1756_ = v___x_1767_;
v___y_1757_ = v___x_1730_;
goto v___jp_1755_;
}
else
{
lean_object* v___x_1770_; uint8_t v___x_1771_; 
v___x_1770_ = lean_array_fget_borrowed(v_fixed_1673_, v_i_1676_);
v___x_1771_ = lean_unbox(v___x_1770_);
if (v___x_1771_ == 0)
{
lean_object* v_withNewLemmas_1772_; lean_object* v_simp_1773_; lean_object* v___x_1774_; lean_object* v___f_1775_; lean_object* v___f_1776_; lean_object* v___x_1777_; lean_object* v___f_1778_; lean_object* v___x_1779_; lean_object* v___x_1780_; 
lean_inc_n(v___x_1770_, 2);
lean_inc(v_level_1749_);
v_withNewLemmas_1772_ = lean_ctor_get(v_inst_1671_, 0);
lean_inc(v_withNewLemmas_1772_);
v_simp_1773_ = lean_ctor_get(v_inst_1671_, 2);
lean_inc(v_simp_1773_);
v___x_1774_ = lean_box(v___x_1730_);
lean_inc_n(v_toBind_1726_, 2);
lean_inc(v_inst_1669_);
lean_inc_ref(v_xs_1677_);
lean_inc(v_toPure_1727_);
lean_inc_ref(v_value_1745_);
lean_inc_ref(v_type_1744_);
lean_inc(v_declName_1743_);
v___f_1775_ = lean_alloc_closure((void*)(l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux___redArg___lam__8___boxed), 24, 23);
lean_closure_set(v___f_1775_, 0, v_decl_1748_);
lean_closure_set(v___f_1775_, 1, v_declName_1743_);
lean_closure_set(v___f_1775_, 2, v_type_1744_);
lean_closure_set(v___f_1775_, 3, v_value_1745_);
lean_closure_set(v___f_1775_, 4, v___x_1774_);
lean_closure_set(v___f_1775_, 5, v___x_1753_);
lean_closure_set(v___f_1775_, 6, v___x_1770_);
lean_closure_set(v___f_1775_, 7, v_toPure_1727_);
lean_closure_set(v___f_1775_, 8, v_us_1754_);
lean_closure_set(v___f_1775_, 9, v___x_1738_);
lean_closure_set(v___f_1775_, 10, v_x_1750_);
lean_closure_set(v___f_1775_, 11, v_i_1676_);
lean_closure_set(v___f_1775_, 12, v_xs_1677_);
lean_closure_set(v___f_1775_, 13, v_inst_1668_);
lean_closure_set(v___f_1775_, 14, v_inst_1669_);
lean_closure_set(v___f_1775_, 15, v_inst_1670_);
lean_closure_set(v___f_1775_, 16, v_inst_1671_);
lean_closure_set(v___f_1775_, 17, v_info_1672_);
lean_closure_set(v___f_1775_, 18, v_fixed_1673_);
lean_closure_set(v___f_1775_, 19, v_used_1674_);
lean_closure_set(v___f_1775_, 20, v_body_1746_);
lean_closure_set(v___f_1775_, 21, v_toBind_1726_);
lean_closure_set(v___f_1775_, 22, v_withNewLemmas_1772_);
v___f_1776_ = lean_alloc_closure((void*)(l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux___redArg___lam__9), 2, 1);
lean_closure_set(v___f_1776_, 0, v___f_1775_);
v___x_1777_ = lean_box(v___x_1730_);
lean_inc_ref(v_toMonadRef_1721_);
lean_inc_ref(v_val_1751_);
lean_inc_ref(v___f_1776_);
v___f_1778_ = lean_alloc_closure((void*)(l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux___redArg___lam__12___boxed), 19, 18);
lean_closure_set(v___f_1778_, 0, v_level_1749_);
lean_closure_set(v___f_1778_, 1, v___x_1752_);
lean_closure_set(v___f_1778_, 2, v_type_1744_);
lean_closure_set(v___f_1778_, 3, v_value_1745_);
lean_closure_set(v___f_1778_, 4, v___x_1770_);
lean_closure_set(v___f_1778_, 5, v_toPure_1727_);
lean_closure_set(v___f_1778_, 6, v_toBind_1726_);
lean_closure_set(v___f_1778_, 7, v___f_1776_);
lean_closure_set(v___f_1778_, 8, v_xs_1677_);
lean_closure_set(v___f_1778_, 9, v___x_1777_);
lean_closure_set(v___f_1778_, 10, v___f_1776_);
lean_closure_set(v___f_1778_, 11, v_declName_1743_);
lean_closure_set(v___f_1778_, 12, v_val_1751_);
lean_closure_set(v___f_1778_, 13, v___x_1717_);
lean_closure_set(v___f_1778_, 14, v___x_1718_);
lean_closure_set(v___f_1778_, 15, v_toMonadRef_1721_);
lean_closure_set(v___f_1778_, 16, v___x_1728_);
lean_closure_set(v___f_1778_, 17, v_inst_1669_);
v___x_1779_ = lean_apply_1(v_simp_1773_, v_val_1751_);
v___x_1780_ = lean_apply_4(v_toBind_1726_, lean_box(0), lean_box(0), v___x_1779_, v___f_1778_);
return v___x_1780_;
}
else
{
uint8_t v___x_1781_; 
lean_dec(v___x_1738_);
v___x_1781_ = lean_unbox(v___x_1770_);
v___y_1756_ = v___x_1767_;
v___y_1757_ = v___x_1781_;
goto v___jp_1755_;
}
}
}
}
else
{
lean_dec_ref_known(v_e_1675_, 4);
lean_dec(v_toPure_1727_);
lean_dec(v_toBind_1726_);
lean_dec_ref(v___x_1717_);
lean_dec_ref(v_xs_1677_);
lean_dec(v_i_1676_);
lean_dec_ref(v_used_1674_);
lean_dec_ref(v_fixed_1673_);
lean_dec_ref(v_info_1672_);
lean_dec_ref(v_inst_1671_);
lean_dec_ref(v_inst_1670_);
lean_dec(v_inst_1669_);
lean_dec_ref(v_inst_1668_);
goto v___jp_1739_;
}
}
else
{
lean_dec(v_toPure_1727_);
lean_dec(v_toBind_1726_);
lean_dec_ref(v___x_1717_);
lean_dec_ref(v_xs_1677_);
lean_dec(v_i_1676_);
lean_dec_ref(v_e_1675_);
lean_dec_ref(v_used_1674_);
lean_dec_ref(v_fixed_1673_);
lean_dec_ref(v_info_1672_);
lean_dec_ref(v_inst_1671_);
lean_dec_ref(v_inst_1670_);
lean_dec(v_inst_1669_);
lean_dec_ref(v_inst_1668_);
goto v___jp_1739_;
}
v___jp_1739_:
{
lean_object* v___x_1740_; lean_object* v___x_1741_; 
v___x_1740_ = lean_obj_once(&l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux___redArg___closed__15, &l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux___redArg___closed__15_once, _init_l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux___redArg___closed__15);
v___x_1741_ = l_panic___redArg(v___x_1738_, v___x_1740_);
lean_dec(v___x_1738_);
return v___x_1741_;
}
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux___redArg___lam__14(lean_object* v___x_1798_, lean_object* v_declName_1799_, lean_object* v_type_1800_, lean_object* v_value_1801_, lean_object* v_us_1802_, lean_object* v___x_1803_, uint8_t v___x_1804_, lean_object* v_toPure_1805_, lean_object* v_i_1806_, lean_object* v_xs_1807_, lean_object* v_inst_1808_, lean_object* v_inst_1809_, lean_object* v_inst_1810_, lean_object* v_inst_1811_, lean_object* v_info_1812_, lean_object* v_fixed_1813_, lean_object* v_used_1814_, lean_object* v_body_1815_, lean_object* v_toBind_1816_, lean_object* v_____r_1817_){
_start:
{
lean_object* v___x_1818_; lean_object* v_x_1819_; lean_object* v___x_1820_; lean_object* v___x_1821_; lean_object* v___f_1822_; lean_object* v___x_1823_; lean_object* v___x_1824_; lean_object* v___x_1825_; lean_object* v___x_1826_; 
v___x_1818_ = ((lean_object*)(l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux___redArg___lam__14___closed__1));
v_x_1819_ = l_Lean_mkConst(v___x_1818_, v___x_1798_);
v___x_1820_ = lean_unsigned_to_nat(1u);
v___x_1821_ = lean_box(v___x_1804_);
v___f_1822_ = lean_alloc_closure((void*)(l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux___redArg___lam__13___boxed), 9, 8);
lean_closure_set(v___f_1822_, 0, v___x_1820_);
lean_closure_set(v___f_1822_, 1, v_declName_1799_);
lean_closure_set(v___f_1822_, 2, v_type_1800_);
lean_closure_set(v___f_1822_, 3, v_value_1801_);
lean_closure_set(v___f_1822_, 4, v_us_1802_);
lean_closure_set(v___f_1822_, 5, v___x_1803_);
lean_closure_set(v___f_1822_, 6, v___x_1821_);
lean_closure_set(v___f_1822_, 7, v_toPure_1805_);
v___x_1823_ = lean_nat_add(v_i_1806_, v___x_1820_);
v___x_1824_ = lean_array_push(v_xs_1807_, v_x_1819_);
v___x_1825_ = l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux___redArg(v_inst_1808_, v_inst_1809_, v_inst_1810_, v_inst_1811_, v_info_1812_, v_fixed_1813_, v_used_1814_, v_body_1815_, v___x_1823_, v___x_1824_);
v___x_1826_ = lean_apply_4(v_toBind_1816_, lean_box(0), lean_box(0), v___x_1825_, v___f_1822_);
return v___x_1826_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux(lean_object* v_m_1827_, lean_object* v_inst_1828_, lean_object* v_inst_1829_, lean_object* v_inst_1830_, lean_object* v_inst_1831_, lean_object* v_info_1832_, lean_object* v_fixed_1833_, lean_object* v_used_1834_, lean_object* v_e_1835_, lean_object* v_i_1836_, lean_object* v_xs_1837_){
_start:
{
lean_object* v___x_1838_; 
v___x_1838_ = l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux___redArg(v_inst_1828_, v_inst_1829_, v_inst_1830_, v_inst_1831_, v_info_1832_, v_fixed_1833_, v_used_1834_, v_e_1835_, v_i_1836_, v_xs_1837_);
return v___x_1838_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_ZetaUnusedMode_ctorIdx___impl(uint8_t v_x_1839_){
_start:
{
lean_object* v___x_1840_; lean_object* v___x_1841_; 
v___x_1840_ = lean_box(v_x_1839_);
v___x_1841_ = lean_obj_tag_nat(v___x_1840_);
lean_dec(v___x_1840_);
return v___x_1841_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_ZetaUnusedMode_ctorIdx___impl___boxed(lean_object* v_x_1842_){
_start:
{
uint8_t v_x_4__boxed_1843_; lean_object* v_res_1844_; 
v_x_4__boxed_1843_ = lean_unbox(v_x_1842_);
v_res_1844_ = l_Lean_Meta_ZetaUnusedMode_ctorIdx___impl(v_x_4__boxed_1843_);
return v_res_1844_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_ZetaUnusedMode_ctorElim___redArg(lean_object* v_k_1845_){
_start:
{
lean_inc(v_k_1845_);
return v_k_1845_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_ZetaUnusedMode_ctorElim___redArg___boxed(lean_object* v_k_1846_){
_start:
{
lean_object* v_res_1847_; 
v_res_1847_ = l_Lean_Meta_ZetaUnusedMode_ctorElim___redArg(v_k_1846_);
lean_dec(v_k_1846_);
return v_res_1847_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_ZetaUnusedMode_ctorElim(lean_object* v_motive_1848_, lean_object* v_ctorIdx_1849_, uint8_t v_t_1850_, lean_object* v_h_1851_, lean_object* v_k_1852_){
_start:
{
lean_inc(v_k_1852_);
return v_k_1852_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_ZetaUnusedMode_ctorElim___boxed(lean_object* v_motive_1853_, lean_object* v_ctorIdx_1854_, lean_object* v_t_1855_, lean_object* v_h_1856_, lean_object* v_k_1857_){
_start:
{
uint8_t v_t_boxed_1858_; lean_object* v_res_1859_; 
v_t_boxed_1858_ = lean_unbox(v_t_1855_);
v_res_1859_ = l_Lean_Meta_ZetaUnusedMode_ctorElim(v_motive_1853_, v_ctorIdx_1854_, v_t_boxed_1858_, v_h_1856_, v_k_1857_);
lean_dec(v_k_1857_);
lean_dec(v_ctorIdx_1854_);
return v_res_1859_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_ZetaUnusedMode_no_elim___redArg(lean_object* v_no_1860_){
_start:
{
lean_inc(v_no_1860_);
return v_no_1860_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_ZetaUnusedMode_no_elim___redArg___boxed(lean_object* v_no_1861_){
_start:
{
lean_object* v_res_1862_; 
v_res_1862_ = l_Lean_Meta_ZetaUnusedMode_no_elim___redArg(v_no_1861_);
lean_dec(v_no_1861_);
return v_res_1862_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_ZetaUnusedMode_no_elim(lean_object* v_motive_1863_, uint8_t v_t_1864_, lean_object* v_h_1865_, lean_object* v_no_1866_){
_start:
{
lean_inc(v_no_1866_);
return v_no_1866_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_ZetaUnusedMode_no_elim___boxed(lean_object* v_motive_1867_, lean_object* v_t_1868_, lean_object* v_h_1869_, lean_object* v_no_1870_){
_start:
{
uint8_t v_t_boxed_1871_; lean_object* v_res_1872_; 
v_t_boxed_1871_ = lean_unbox(v_t_1868_);
v_res_1872_ = l_Lean_Meta_ZetaUnusedMode_no_elim(v_motive_1867_, v_t_boxed_1871_, v_h_1869_, v_no_1870_);
lean_dec(v_no_1870_);
return v_res_1872_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_ZetaUnusedMode_singlePass_elim___redArg(lean_object* v_singlePass_1873_){
_start:
{
lean_inc(v_singlePass_1873_);
return v_singlePass_1873_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_ZetaUnusedMode_singlePass_elim___redArg___boxed(lean_object* v_singlePass_1874_){
_start:
{
lean_object* v_res_1875_; 
v_res_1875_ = l_Lean_Meta_ZetaUnusedMode_singlePass_elim___redArg(v_singlePass_1874_);
lean_dec(v_singlePass_1874_);
return v_res_1875_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_ZetaUnusedMode_singlePass_elim(lean_object* v_motive_1876_, uint8_t v_t_1877_, lean_object* v_h_1878_, lean_object* v_singlePass_1879_){
_start:
{
lean_inc(v_singlePass_1879_);
return v_singlePass_1879_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_ZetaUnusedMode_singlePass_elim___boxed(lean_object* v_motive_1880_, lean_object* v_t_1881_, lean_object* v_h_1882_, lean_object* v_singlePass_1883_){
_start:
{
uint8_t v_t_boxed_1884_; lean_object* v_res_1885_; 
v_t_boxed_1884_ = lean_unbox(v_t_1881_);
v_res_1885_ = l_Lean_Meta_ZetaUnusedMode_singlePass_elim(v_motive_1880_, v_t_boxed_1884_, v_h_1882_, v_singlePass_1883_);
lean_dec(v_singlePass_1883_);
return v_res_1885_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_ZetaUnusedMode_twoPasses_elim___redArg(lean_object* v_twoPasses_1886_){
_start:
{
lean_inc(v_twoPasses_1886_);
return v_twoPasses_1886_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_ZetaUnusedMode_twoPasses_elim___redArg___boxed(lean_object* v_twoPasses_1887_){
_start:
{
lean_object* v_res_1888_; 
v_res_1888_ = l_Lean_Meta_ZetaUnusedMode_twoPasses_elim___redArg(v_twoPasses_1887_);
lean_dec(v_twoPasses_1887_);
return v_res_1888_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_ZetaUnusedMode_twoPasses_elim(lean_object* v_motive_1889_, uint8_t v_t_1890_, lean_object* v_h_1891_, lean_object* v_twoPasses_1892_){
_start:
{
lean_inc(v_twoPasses_1892_);
return v_twoPasses_1892_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_ZetaUnusedMode_twoPasses_elim___boxed(lean_object* v_motive_1893_, lean_object* v_t_1894_, lean_object* v_h_1895_, lean_object* v_twoPasses_1896_){
_start:
{
uint8_t v_t_boxed_1897_; lean_object* v_res_1898_; 
v_t_boxed_1897_ = lean_unbox(v_t_1894_);
v_res_1898_ = l_Lean_Meta_ZetaUnusedMode_twoPasses_elim(v_motive_1893_, v_t_boxed_1897_, v_h_1895_, v_twoPasses_1896_);
lean_dec(v_twoPasses_1896_);
return v_res_1898_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_letTelescope___at___00Lean_Meta_zetaUnused_spec__1___redArg___lam__0(lean_object* v_k_1899_, lean_object* v_b_1900_, lean_object* v_c_1901_, lean_object* v___y_1902_, lean_object* v___y_1903_, lean_object* v___y_1904_, lean_object* v___y_1905_){
_start:
{
lean_object* v___x_1907_; 
lean_inc(v___y_1905_);
lean_inc_ref(v___y_1904_);
lean_inc(v___y_1903_);
lean_inc_ref(v___y_1902_);
v___x_1907_ = lean_apply_7(v_k_1899_, v_b_1900_, v_c_1901_, v___y_1902_, v___y_1903_, v___y_1904_, v___y_1905_, lean_box(0));
return v___x_1907_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_letTelescope___at___00Lean_Meta_zetaUnused_spec__1___redArg___lam__0___boxed(lean_object* v_k_1908_, lean_object* v_b_1909_, lean_object* v_c_1910_, lean_object* v___y_1911_, lean_object* v___y_1912_, lean_object* v___y_1913_, lean_object* v___y_1914_, lean_object* v___y_1915_){
_start:
{
lean_object* v_res_1916_; 
v_res_1916_ = l_Lean_Meta_letTelescope___at___00Lean_Meta_zetaUnused_spec__1___redArg___lam__0(v_k_1908_, v_b_1909_, v_c_1910_, v___y_1911_, v___y_1912_, v___y_1913_, v___y_1914_);
lean_dec(v___y_1914_);
lean_dec_ref(v___y_1913_);
lean_dec(v___y_1912_);
lean_dec_ref(v___y_1911_);
return v_res_1916_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_letTelescope___at___00Lean_Meta_zetaUnused_spec__1___redArg(lean_object* v_e_1917_, lean_object* v_k_1918_, uint8_t v_cleanupAnnotations_1919_, uint8_t v_preserveNondepLet_1920_, uint8_t v_nondepLetOnly_1921_, lean_object* v___y_1922_, lean_object* v___y_1923_, lean_object* v___y_1924_, lean_object* v___y_1925_){
_start:
{
lean_object* v___f_1927_; uint8_t v___x_1928_; uint8_t v___x_1929_; lean_object* v___x_1930_; lean_object* v___x_1931_; 
v___f_1927_ = lean_alloc_closure((void*)(l_Lean_Meta_letTelescope___at___00Lean_Meta_zetaUnused_spec__1___redArg___lam__0___boxed), 8, 1);
lean_closure_set(v___f_1927_, 0, v_k_1918_);
v___x_1928_ = 0;
v___x_1929_ = 1;
v___x_1930_ = lean_box(0);
v___x_1931_ = l___private_Lean_Meta_Basic_0__Lean_Meta_lambdaTelescopeImp(lean_box(0), v_e_1917_, v___x_1928_, v___x_1929_, v_preserveNondepLet_1920_, v_nondepLetOnly_1921_, v___x_1930_, v___f_1927_, v_cleanupAnnotations_1919_, v___y_1922_, v___y_1923_, v___y_1924_, v___y_1925_);
if (lean_ptr_tag(v___x_1931_) == 0)
{
lean_object* v_a_1932_; lean_object* v___x_1934_; uint8_t v_isShared_1935_; uint8_t v_isSharedCheck_1939_; 
v_a_1932_ = lean_ctor_get(v___x_1931_, 0);
v_isSharedCheck_1939_ = !lean_is_exclusive(v___x_1931_);
if (v_isSharedCheck_1939_ == 0)
{
v___x_1934_ = v___x_1931_;
v_isShared_1935_ = v_isSharedCheck_1939_;
goto v_resetjp_1933_;
}
else
{
lean_inc(v_a_1932_);
lean_dec(v___x_1931_);
v___x_1934_ = lean_box(0);
v_isShared_1935_ = v_isSharedCheck_1939_;
goto v_resetjp_1933_;
}
v_resetjp_1933_:
{
lean_object* v___x_1937_; 
if (v_isShared_1935_ == 0)
{
v___x_1937_ = v___x_1934_;
goto v_reusejp_1936_;
}
else
{
lean_object* v_reuseFailAlloc_1938_; 
v_reuseFailAlloc_1938_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1938_, 0, v_a_1932_);
v___x_1937_ = v_reuseFailAlloc_1938_;
goto v_reusejp_1936_;
}
v_reusejp_1936_:
{
return v___x_1937_;
}
}
}
else
{
lean_object* v_a_1940_; lean_object* v___x_1942_; uint8_t v_isShared_1943_; uint8_t v_isSharedCheck_1947_; 
v_a_1940_ = lean_ctor_get(v___x_1931_, 0);
v_isSharedCheck_1947_ = !lean_is_exclusive(v___x_1931_);
if (v_isSharedCheck_1947_ == 0)
{
v___x_1942_ = v___x_1931_;
v_isShared_1943_ = v_isSharedCheck_1947_;
goto v_resetjp_1941_;
}
else
{
lean_inc(v_a_1940_);
lean_dec(v___x_1931_);
v___x_1942_ = lean_box(0);
v_isShared_1943_ = v_isSharedCheck_1947_;
goto v_resetjp_1941_;
}
v_resetjp_1941_:
{
lean_object* v___x_1945_; 
if (v_isShared_1943_ == 0)
{
v___x_1945_ = v___x_1942_;
goto v_reusejp_1944_;
}
else
{
lean_object* v_reuseFailAlloc_1946_; 
v_reuseFailAlloc_1946_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1946_, 0, v_a_1940_);
v___x_1945_ = v_reuseFailAlloc_1946_;
goto v_reusejp_1944_;
}
v_reusejp_1944_:
{
return v___x_1945_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_letTelescope___at___00Lean_Meta_zetaUnused_spec__1___redArg___boxed(lean_object* v_e_1948_, lean_object* v_k_1949_, lean_object* v_cleanupAnnotations_1950_, lean_object* v_preserveNondepLet_1951_, lean_object* v_nondepLetOnly_1952_, lean_object* v___y_1953_, lean_object* v___y_1954_, lean_object* v___y_1955_, lean_object* v___y_1956_, lean_object* v___y_1957_){
_start:
{
uint8_t v_cleanupAnnotations_boxed_1958_; uint8_t v_preserveNondepLet_boxed_1959_; uint8_t v_nondepLetOnly_boxed_1960_; lean_object* v_res_1961_; 
v_cleanupAnnotations_boxed_1958_ = lean_unbox(v_cleanupAnnotations_1950_);
v_preserveNondepLet_boxed_1959_ = lean_unbox(v_preserveNondepLet_1951_);
v_nondepLetOnly_boxed_1960_ = lean_unbox(v_nondepLetOnly_1952_);
v_res_1961_ = l_Lean_Meta_letTelescope___at___00Lean_Meta_zetaUnused_spec__1___redArg(v_e_1948_, v_k_1949_, v_cleanupAnnotations_boxed_1958_, v_preserveNondepLet_boxed_1959_, v_nondepLetOnly_boxed_1960_, v___y_1953_, v___y_1954_, v___y_1955_, v___y_1956_);
lean_dec(v___y_1956_);
lean_dec_ref(v___y_1955_);
lean_dec(v___y_1954_);
lean_dec_ref(v___y_1953_);
return v_res_1961_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_letTelescope___at___00Lean_Meta_zetaUnused_spec__1(lean_object* v_00_u03b1_1962_, lean_object* v_e_1963_, lean_object* v_k_1964_, uint8_t v_cleanupAnnotations_1965_, uint8_t v_preserveNondepLet_1966_, uint8_t v_nondepLetOnly_1967_, lean_object* v___y_1968_, lean_object* v___y_1969_, lean_object* v___y_1970_, lean_object* v___y_1971_){
_start:
{
lean_object* v___x_1973_; 
v___x_1973_ = l_Lean_Meta_letTelescope___at___00Lean_Meta_zetaUnused_spec__1___redArg(v_e_1963_, v_k_1964_, v_cleanupAnnotations_1965_, v_preserveNondepLet_1966_, v_nondepLetOnly_1967_, v___y_1968_, v___y_1969_, v___y_1970_, v___y_1971_);
return v___x_1973_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_letTelescope___at___00Lean_Meta_zetaUnused_spec__1___boxed(lean_object* v_00_u03b1_1974_, lean_object* v_e_1975_, lean_object* v_k_1976_, lean_object* v_cleanupAnnotations_1977_, lean_object* v_preserveNondepLet_1978_, lean_object* v_nondepLetOnly_1979_, lean_object* v___y_1980_, lean_object* v___y_1981_, lean_object* v___y_1982_, lean_object* v___y_1983_, lean_object* v___y_1984_){
_start:
{
uint8_t v_cleanupAnnotations_boxed_1985_; uint8_t v_preserveNondepLet_boxed_1986_; uint8_t v_nondepLetOnly_boxed_1987_; lean_object* v_res_1988_; 
v_cleanupAnnotations_boxed_1985_ = lean_unbox(v_cleanupAnnotations_1977_);
v_preserveNondepLet_boxed_1986_ = lean_unbox(v_preserveNondepLet_1978_);
v_nondepLetOnly_boxed_1987_ = lean_unbox(v_nondepLetOnly_1979_);
v_res_1988_ = l_Lean_Meta_letTelescope___at___00Lean_Meta_zetaUnused_spec__1(v_00_u03b1_1974_, v_e_1975_, v_k_1976_, v_cleanupAnnotations_boxed_1985_, v_preserveNondepLet_boxed_1986_, v_nondepLetOnly_boxed_1987_, v___y_1980_, v___y_1981_, v___y_1982_, v___y_1983_);
lean_dec(v___y_1983_);
lean_dec_ref(v___y_1982_);
lean_dec(v___y_1981_);
lean_dec_ref(v___y_1980_);
return v_res_1988_;
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_zetaUnused_spec__0___redArg(lean_object* v_xs_1989_, lean_object* v_a_1990_, lean_object* v___y_1991_, lean_object* v___y_1992_, lean_object* v___y_1993_){
_start:
{
lean_object* v_snd_1995_; lean_object* v_fst_1996_; lean_object* v___x_1998_; uint8_t v_isShared_1999_; uint8_t v_isSharedCheck_2051_; 
v_snd_1995_ = lean_ctor_get(v_a_1990_, 1);
v_fst_1996_ = lean_ctor_get(v_a_1990_, 0);
v_isSharedCheck_2051_ = !lean_is_exclusive(v_a_1990_);
if (v_isSharedCheck_2051_ == 0)
{
v___x_1998_ = v_a_1990_;
v_isShared_1999_ = v_isSharedCheck_2051_;
goto v_resetjp_1997_;
}
else
{
lean_inc(v_snd_1995_);
lean_inc(v_fst_1996_);
lean_dec(v_a_1990_);
v___x_1998_ = lean_box(0);
v_isShared_1999_ = v_isSharedCheck_2051_;
goto v_resetjp_1997_;
}
v_resetjp_1997_:
{
lean_object* v_fst_2000_; lean_object* v_snd_2001_; lean_object* v___x_2003_; uint8_t v_isShared_2004_; uint8_t v_isSharedCheck_2050_; 
v_fst_2000_ = lean_ctor_get(v_snd_1995_, 0);
v_snd_2001_ = lean_ctor_get(v_snd_1995_, 1);
v_isSharedCheck_2050_ = !lean_is_exclusive(v_snd_1995_);
if (v_isSharedCheck_2050_ == 0)
{
v___x_2003_ = v_snd_1995_;
v_isShared_2004_ = v_isSharedCheck_2050_;
goto v_resetjp_2002_;
}
else
{
lean_inc(v_snd_2001_);
lean_inc(v_fst_2000_);
lean_dec(v_snd_1995_);
v___x_2003_ = lean_box(0);
v_isShared_2004_ = v_isSharedCheck_2050_;
goto v_resetjp_2002_;
}
v_resetjp_2002_:
{
lean_object* v___x_2005_; uint8_t v___x_2006_; 
v___x_2005_ = lean_unsigned_to_nat(0u);
v___x_2006_ = lean_nat_dec_lt(v___x_2005_, v_snd_2001_);
if (v___x_2006_ == 0)
{
lean_object* v___x_2008_; 
if (v_isShared_2004_ == 0)
{
v___x_2008_ = v___x_2003_;
goto v_reusejp_2007_;
}
else
{
lean_object* v_reuseFailAlloc_2013_; 
v_reuseFailAlloc_2013_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2013_, 0, v_fst_2000_);
lean_ctor_set(v_reuseFailAlloc_2013_, 1, v_snd_2001_);
v___x_2008_ = v_reuseFailAlloc_2013_;
goto v_reusejp_2007_;
}
v_reusejp_2007_:
{
lean_object* v___x_2010_; 
if (v_isShared_1999_ == 0)
{
lean_ctor_set(v___x_1998_, 1, v___x_2008_);
v___x_2010_ = v___x_1998_;
goto v_reusejp_2009_;
}
else
{
lean_object* v_reuseFailAlloc_2012_; 
v_reuseFailAlloc_2012_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2012_, 0, v_fst_1996_);
lean_ctor_set(v_reuseFailAlloc_2012_, 1, v___x_2008_);
v___x_2010_ = v_reuseFailAlloc_2012_;
goto v_reusejp_2009_;
}
v_reusejp_2009_:
{
lean_object* v___x_2011_; 
v___x_2011_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2011_, 0, v___x_2010_);
return v___x_2011_;
}
}
}
else
{
lean_object* v_fvarSet_2014_; lean_object* v___x_2015_; lean_object* v___x_2016_; lean_object* v___x_2017_; lean_object* v___x_2018_; lean_object* v___x_2019_; uint8_t v___x_2020_; 
v_fvarSet_2014_ = lean_ctor_get(v_fst_1996_, 1);
v___x_2015_ = l_Lean_instInhabitedExpr;
v___x_2016_ = lean_unsigned_to_nat(1u);
v___x_2017_ = lean_nat_sub(v_snd_2001_, v___x_2016_);
lean_dec(v_snd_2001_);
v___x_2018_ = lean_array_get_borrowed(v___x_2015_, v_xs_1989_, v___x_2017_);
v___x_2019_ = l_Lean_Expr_fvarId_x21(v___x_2018_);
v___x_2020_ = l_Std_DTreeMap_Internal_Impl_contains___at___00__private_Lean_Meta_HaveTelescope_0__Lean_Meta_getHaveTelescopeInfo_collect_spec__3___redArg(v___x_2019_, v_fvarSet_2014_);
if (v___x_2020_ == 0)
{
lean_object* v___x_2022_; 
lean_dec(v___x_2019_);
if (v_isShared_2004_ == 0)
{
lean_ctor_set(v___x_2003_, 1, v___x_2017_);
v___x_2022_ = v___x_2003_;
goto v_reusejp_2021_;
}
else
{
lean_object* v_reuseFailAlloc_2027_; 
v_reuseFailAlloc_2027_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2027_, 0, v_fst_2000_);
lean_ctor_set(v_reuseFailAlloc_2027_, 1, v___x_2017_);
v___x_2022_ = v_reuseFailAlloc_2027_;
goto v_reusejp_2021_;
}
v_reusejp_2021_:
{
lean_object* v___x_2024_; 
if (v_isShared_1999_ == 0)
{
lean_ctor_set(v___x_1998_, 1, v___x_2022_);
v___x_2024_ = v___x_1998_;
goto v_reusejp_2023_;
}
else
{
lean_object* v_reuseFailAlloc_2026_; 
v_reuseFailAlloc_2026_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2026_, 0, v_fst_1996_);
lean_ctor_set(v_reuseFailAlloc_2026_, 1, v___x_2022_);
v___x_2024_ = v_reuseFailAlloc_2026_;
goto v_reusejp_2023_;
}
v_reusejp_2023_:
{
v_a_1990_ = v___x_2024_;
goto _start;
}
}
}
else
{
lean_object* v___x_2028_; 
v___x_2028_ = l_Lean_FVarId_getDecl___redArg(v___x_2019_, v___y_1991_, v___y_1992_, v___y_1993_);
if (lean_ptr_tag(v___x_2028_) == 0)
{
lean_object* v_a_2029_; lean_object* v___x_2030_; lean_object* v___x_2031_; lean_object* v___x_2032_; lean_object* v___x_2033_; lean_object* v___x_2034_; lean_object* v___x_2036_; 
v_a_2029_ = lean_ctor_get(v___x_2028_, 0);
lean_inc(v_a_2029_);
lean_dec_ref_known(v___x_2028_, 1);
v___x_2030_ = l_Lean_LocalDecl_type(v_a_2029_);
v___x_2031_ = l_Lean_collectFVars(v_fst_1996_, v___x_2030_);
v___x_2032_ = l_Lean_LocalDecl_value(v_a_2029_, v___x_2006_);
lean_dec(v_a_2029_);
v___x_2033_ = l_Lean_collectFVars(v___x_2031_, v___x_2032_);
lean_inc(v___x_2018_);
v___x_2034_ = lean_array_push(v_fst_2000_, v___x_2018_);
if (v_isShared_2004_ == 0)
{
lean_ctor_set(v___x_2003_, 1, v___x_2017_);
lean_ctor_set(v___x_2003_, 0, v___x_2034_);
v___x_2036_ = v___x_2003_;
goto v_reusejp_2035_;
}
else
{
lean_object* v_reuseFailAlloc_2041_; 
v_reuseFailAlloc_2041_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2041_, 0, v___x_2034_);
lean_ctor_set(v_reuseFailAlloc_2041_, 1, v___x_2017_);
v___x_2036_ = v_reuseFailAlloc_2041_;
goto v_reusejp_2035_;
}
v_reusejp_2035_:
{
lean_object* v___x_2038_; 
if (v_isShared_1999_ == 0)
{
lean_ctor_set(v___x_1998_, 1, v___x_2036_);
lean_ctor_set(v___x_1998_, 0, v___x_2033_);
v___x_2038_ = v___x_1998_;
goto v_reusejp_2037_;
}
else
{
lean_object* v_reuseFailAlloc_2040_; 
v_reuseFailAlloc_2040_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2040_, 0, v___x_2033_);
lean_ctor_set(v_reuseFailAlloc_2040_, 1, v___x_2036_);
v___x_2038_ = v_reuseFailAlloc_2040_;
goto v_reusejp_2037_;
}
v_reusejp_2037_:
{
v_a_1990_ = v___x_2038_;
goto _start;
}
}
}
else
{
lean_object* v_a_2042_; lean_object* v___x_2044_; uint8_t v_isShared_2045_; uint8_t v_isSharedCheck_2049_; 
lean_dec(v___x_2017_);
lean_del_object(v___x_2003_);
lean_dec(v_fst_2000_);
lean_del_object(v___x_1998_);
lean_dec(v_fst_1996_);
v_a_2042_ = lean_ctor_get(v___x_2028_, 0);
v_isSharedCheck_2049_ = !lean_is_exclusive(v___x_2028_);
if (v_isSharedCheck_2049_ == 0)
{
v___x_2044_ = v___x_2028_;
v_isShared_2045_ = v_isSharedCheck_2049_;
goto v_resetjp_2043_;
}
else
{
lean_inc(v_a_2042_);
lean_dec(v___x_2028_);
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
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_zetaUnused_spec__0___redArg___boxed(lean_object* v_xs_2052_, lean_object* v_a_2053_, lean_object* v___y_2054_, lean_object* v___y_2055_, lean_object* v___y_2056_, lean_object* v___y_2057_){
_start:
{
lean_object* v_res_2058_; 
v_res_2058_ = l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_zetaUnused_spec__0___redArg(v_xs_2052_, v_a_2053_, v___y_2054_, v___y_2055_, v___y_2056_);
lean_dec(v___y_2056_);
lean_dec_ref(v___y_2055_);
lean_dec_ref(v___y_2054_);
lean_dec_ref(v_xs_2052_);
return v_res_2058_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_zetaUnused___lam__0(lean_object* v_e_2059_, lean_object* v_xs_2060_, lean_object* v_body_2061_, lean_object* v___y_2062_, lean_object* v___y_2063_, lean_object* v___y_2064_, lean_object* v___y_2065_){
_start:
{
lean_object* v___x_2067_; lean_object* v___x_2068_; lean_object* v_s_2069_; lean_object* v_i_2070_; lean_object* v___x_2071_; lean_object* v___x_2072_; lean_object* v___x_2073_; 
v___x_2067_ = ((lean_object*)(l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_getHaveTelescopeInfo_collect___lam__1___closed__0));
v___x_2068_ = lean_obj_once(&l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_getHaveTelescopeInfo_collect___lam__1___closed__1, &l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_getHaveTelescopeInfo_collect___lam__1___closed__1_once, _init_l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_getHaveTelescopeInfo_collect___lam__1___closed__1);
lean_inc_ref(v_body_2061_);
v_s_2069_ = l_Lean_collectFVars(v___x_2068_, v_body_2061_);
v_i_2070_ = lean_array_get_size(v_xs_2060_);
v___x_2071_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2071_, 0, v___x_2067_);
lean_ctor_set(v___x_2071_, 1, v_i_2070_);
v___x_2072_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2072_, 0, v_s_2069_);
lean_ctor_set(v___x_2072_, 1, v___x_2071_);
v___x_2073_ = l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_zetaUnused_spec__0___redArg(v_xs_2060_, v___x_2072_, v___y_2062_, v___y_2064_, v___y_2065_);
if (lean_ptr_tag(v___x_2073_) == 0)
{
lean_object* v_a_2074_; lean_object* v___x_2076_; uint8_t v_isShared_2077_; uint8_t v_isSharedCheck_2089_; 
v_a_2074_ = lean_ctor_get(v___x_2073_, 0);
v_isSharedCheck_2089_ = !lean_is_exclusive(v___x_2073_);
if (v_isSharedCheck_2089_ == 0)
{
v___x_2076_ = v___x_2073_;
v_isShared_2077_ = v_isSharedCheck_2089_;
goto v_resetjp_2075_;
}
else
{
lean_inc(v_a_2074_);
lean_dec(v___x_2073_);
v___x_2076_ = lean_box(0);
v_isShared_2077_ = v_isSharedCheck_2089_;
goto v_resetjp_2075_;
}
v_resetjp_2075_:
{
lean_object* v_snd_2078_; lean_object* v_fst_2079_; lean_object* v___x_2080_; uint8_t v___x_2081_; 
v_snd_2078_ = lean_ctor_get(v_a_2074_, 1);
lean_inc(v_snd_2078_);
lean_dec(v_a_2074_);
v_fst_2079_ = lean_ctor_get(v_snd_2078_, 0);
lean_inc(v_fst_2079_);
lean_dec(v_snd_2078_);
v___x_2080_ = lean_array_get_size(v_fst_2079_);
v___x_2081_ = lean_nat_dec_eq(v___x_2080_, v_i_2070_);
if (v___x_2081_ == 0)
{
uint8_t v___x_2082_; lean_object* v___x_2083_; uint8_t v___x_2084_; lean_object* v___x_2085_; 
lean_del_object(v___x_2076_);
lean_dec_ref(v_e_2059_);
v___x_2082_ = 1;
v___x_2083_ = l_Array_reverse___redArg(v_fst_2079_);
v___x_2084_ = 1;
v___x_2085_ = l_Lean_Meta_mkLetFVars(v___x_2083_, v_body_2061_, v___x_2082_, v___x_2081_, v___x_2084_, v___y_2062_, v___y_2063_, v___y_2064_, v___y_2065_);
lean_dec_ref(v___x_2083_);
return v___x_2085_;
}
else
{
lean_object* v___x_2087_; 
lean_dec(v_fst_2079_);
lean_dec_ref(v_body_2061_);
if (v_isShared_2077_ == 0)
{
lean_ctor_set(v___x_2076_, 0, v_e_2059_);
v___x_2087_ = v___x_2076_;
goto v_reusejp_2086_;
}
else
{
lean_object* v_reuseFailAlloc_2088_; 
v_reuseFailAlloc_2088_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2088_, 0, v_e_2059_);
v___x_2087_ = v_reuseFailAlloc_2088_;
goto v_reusejp_2086_;
}
v_reusejp_2086_:
{
return v___x_2087_;
}
}
}
}
else
{
lean_object* v_a_2090_; lean_object* v___x_2092_; uint8_t v_isShared_2093_; uint8_t v_isSharedCheck_2097_; 
lean_dec_ref(v_body_2061_);
lean_dec_ref(v_e_2059_);
v_a_2090_ = lean_ctor_get(v___x_2073_, 0);
v_isSharedCheck_2097_ = !lean_is_exclusive(v___x_2073_);
if (v_isSharedCheck_2097_ == 0)
{
v___x_2092_ = v___x_2073_;
v_isShared_2093_ = v_isSharedCheck_2097_;
goto v_resetjp_2091_;
}
else
{
lean_inc(v_a_2090_);
lean_dec(v___x_2073_);
v___x_2092_ = lean_box(0);
v_isShared_2093_ = v_isSharedCheck_2097_;
goto v_resetjp_2091_;
}
v_resetjp_2091_:
{
lean_object* v___x_2095_; 
if (v_isShared_2093_ == 0)
{
v___x_2095_ = v___x_2092_;
goto v_reusejp_2094_;
}
else
{
lean_object* v_reuseFailAlloc_2096_; 
v_reuseFailAlloc_2096_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2096_, 0, v_a_2090_);
v___x_2095_ = v_reuseFailAlloc_2096_;
goto v_reusejp_2094_;
}
v_reusejp_2094_:
{
return v___x_2095_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_zetaUnused___lam__0___boxed(lean_object* v_e_2098_, lean_object* v_xs_2099_, lean_object* v_body_2100_, lean_object* v___y_2101_, lean_object* v___y_2102_, lean_object* v___y_2103_, lean_object* v___y_2104_, lean_object* v___y_2105_){
_start:
{
lean_object* v_res_2106_; 
v_res_2106_ = l_Lean_Meta_zetaUnused___lam__0(v_e_2098_, v_xs_2099_, v_body_2100_, v___y_2101_, v___y_2102_, v___y_2103_, v___y_2104_);
lean_dec(v___y_2104_);
lean_dec_ref(v___y_2103_);
lean_dec(v___y_2102_);
lean_dec_ref(v___y_2101_);
lean_dec_ref(v_xs_2099_);
return v_res_2106_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_zetaUnused(lean_object* v_e_2107_, lean_object* v_a_2108_, lean_object* v_a_2109_, lean_object* v_a_2110_, lean_object* v_a_2111_){
_start:
{
lean_object* v___f_2113_; uint8_t v___x_2114_; uint8_t v___x_2115_; lean_object* v___x_2116_; 
lean_inc_ref(v_e_2107_);
v___f_2113_ = lean_alloc_closure((void*)(l_Lean_Meta_zetaUnused___lam__0___boxed), 8, 1);
lean_closure_set(v___f_2113_, 0, v_e_2107_);
v___x_2114_ = 0;
v___x_2115_ = 1;
v___x_2116_ = l_Lean_Meta_letTelescope___at___00Lean_Meta_zetaUnused_spec__1___redArg(v_e_2107_, v___f_2113_, v___x_2114_, v___x_2115_, v___x_2114_, v_a_2108_, v_a_2109_, v_a_2110_, v_a_2111_);
return v___x_2116_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_zetaUnused___boxed(lean_object* v_e_2117_, lean_object* v_a_2118_, lean_object* v_a_2119_, lean_object* v_a_2120_, lean_object* v_a_2121_, lean_object* v_a_2122_){
_start:
{
lean_object* v_res_2123_; 
v_res_2123_ = l_Lean_Meta_zetaUnused(v_e_2117_, v_a_2118_, v_a_2119_, v_a_2120_, v_a_2121_);
lean_dec(v_a_2121_);
lean_dec_ref(v_a_2120_);
lean_dec(v_a_2119_);
lean_dec_ref(v_a_2118_);
return v_res_2123_;
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_zetaUnused_spec__0(lean_object* v_xs_2124_, lean_object* v_inst_2125_, lean_object* v_a_2126_, lean_object* v___y_2127_, lean_object* v___y_2128_, lean_object* v___y_2129_, lean_object* v___y_2130_){
_start:
{
lean_object* v___x_2132_; 
v___x_2132_ = l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_zetaUnused_spec__0___redArg(v_xs_2124_, v_a_2126_, v___y_2127_, v___y_2129_, v___y_2130_);
return v___x_2132_;
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_zetaUnused_spec__0___boxed(lean_object* v_xs_2133_, lean_object* v_inst_2134_, lean_object* v_a_2135_, lean_object* v___y_2136_, lean_object* v___y_2137_, lean_object* v___y_2138_, lean_object* v___y_2139_, lean_object* v___y_2140_){
_start:
{
lean_object* v_res_2141_; 
v_res_2141_ = l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_zetaUnused_spec__0(v_xs_2133_, v_inst_2134_, v_a_2135_, v___y_2136_, v___y_2137_, v___y_2138_, v___y_2139_);
lean_dec(v___y_2139_);
lean_dec_ref(v___y_2138_);
lean_dec(v___y_2137_);
lean_dec_ref(v___y_2136_);
lean_dec_ref(v_xs_2133_);
return v_res_2141_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_SimpHaveResult_toResult(lean_object* v_u_2146_, lean_object* v_source_2147_, lean_object* v_result_2148_, uint8_t v_keepUnused_2149_, lean_object* v_a_2150_, lean_object* v_a_2151_, lean_object* v_a_2152_, lean_object* v_a_2153_){
_start:
{
uint8_t v_modified_2155_; 
v_modified_2155_ = lean_ctor_get_uint8(v_result_2148_, sizeof(void*)*5);
if (v_modified_2155_ == 0)
{
if (v_keepUnused_2149_ == 0)
{
lean_object* v_exprType_2156_; lean_object* v___x_2157_; 
v_exprType_2156_ = lean_ctor_get(v_result_2148_, 1);
lean_inc_ref(v_exprType_2156_);
lean_dec_ref(v_result_2148_);
lean_inc_ref(v_source_2147_);
v___x_2157_ = l_Lean_Meta_zetaUnused(v_source_2147_, v_a_2150_, v_a_2151_, v_a_2152_, v_a_2153_);
if (lean_ptr_tag(v___x_2157_) == 0)
{
lean_object* v_a_2158_; lean_object* v___x_2160_; uint8_t v_isShared_2161_; uint8_t v_isSharedCheck_2176_; 
v_a_2158_ = lean_ctor_get(v___x_2157_, 0);
v_isSharedCheck_2176_ = !lean_is_exclusive(v___x_2157_);
if (v_isSharedCheck_2176_ == 0)
{
v___x_2160_ = v___x_2157_;
v_isShared_2161_ = v_isSharedCheck_2176_;
goto v_resetjp_2159_;
}
else
{
lean_inc(v_a_2158_);
lean_dec(v___x_2157_);
v___x_2160_ = lean_box(0);
v_isShared_2161_ = v_isSharedCheck_2176_;
goto v_resetjp_2159_;
}
v_resetjp_2159_:
{
uint8_t v___x_2162_; 
v___x_2162_ = lean_expr_eqv(v_a_2158_, v_source_2147_);
lean_dec_ref(v_source_2147_);
if (v___x_2162_ == 0)
{
lean_object* v___x_2163_; lean_object* v___x_2164_; lean_object* v___x_2165_; lean_object* v___x_2166_; lean_object* v___x_2167_; lean_object* v___x_2168_; lean_object* v___x_2170_; 
v___x_2163_ = ((lean_object*)(l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux___redArg___lam__0___closed__2));
v___x_2164_ = lean_box(0);
v___x_2165_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2165_, 0, v_u_2146_);
lean_ctor_set(v___x_2165_, 1, v___x_2164_);
v___x_2166_ = l_Lean_mkConst(v___x_2163_, v___x_2165_);
lean_inc(v_a_2158_);
v___x_2167_ = l_Lean_mkAppB(v___x_2166_, v_exprType_2156_, v_a_2158_);
v___x_2168_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2168_, 0, v_a_2158_);
lean_ctor_set(v___x_2168_, 1, v___x_2167_);
if (v_isShared_2161_ == 0)
{
lean_ctor_set(v___x_2160_, 0, v___x_2168_);
v___x_2170_ = v___x_2160_;
goto v_reusejp_2169_;
}
else
{
lean_object* v_reuseFailAlloc_2171_; 
v_reuseFailAlloc_2171_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2171_, 0, v___x_2168_);
v___x_2170_ = v_reuseFailAlloc_2171_;
goto v_reusejp_2169_;
}
v_reusejp_2169_:
{
return v___x_2170_;
}
}
else
{
lean_object* v___x_2172_; lean_object* v___x_2174_; 
lean_dec(v_a_2158_);
lean_dec_ref(v_exprType_2156_);
lean_dec(v_u_2146_);
v___x_2172_ = lean_box(0);
if (v_isShared_2161_ == 0)
{
lean_ctor_set(v___x_2160_, 0, v___x_2172_);
v___x_2174_ = v___x_2160_;
goto v_reusejp_2173_;
}
else
{
lean_object* v_reuseFailAlloc_2175_; 
v_reuseFailAlloc_2175_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2175_, 0, v___x_2172_);
v___x_2174_ = v_reuseFailAlloc_2175_;
goto v_reusejp_2173_;
}
v_reusejp_2173_:
{
return v___x_2174_;
}
}
}
}
else
{
lean_object* v_a_2177_; lean_object* v___x_2179_; uint8_t v_isShared_2180_; uint8_t v_isSharedCheck_2184_; 
lean_dec_ref(v_exprType_2156_);
lean_dec_ref(v_source_2147_);
lean_dec(v_u_2146_);
v_a_2177_ = lean_ctor_get(v___x_2157_, 0);
v_isSharedCheck_2184_ = !lean_is_exclusive(v___x_2157_);
if (v_isSharedCheck_2184_ == 0)
{
v___x_2179_ = v___x_2157_;
v_isShared_2180_ = v_isSharedCheck_2184_;
goto v_resetjp_2178_;
}
else
{
lean_inc(v_a_2177_);
lean_dec(v___x_2157_);
v___x_2179_ = lean_box(0);
v_isShared_2180_ = v_isSharedCheck_2184_;
goto v_resetjp_2178_;
}
v_resetjp_2178_:
{
lean_object* v___x_2182_; 
if (v_isShared_2180_ == 0)
{
v___x_2182_ = v___x_2179_;
goto v_reusejp_2181_;
}
else
{
lean_object* v_reuseFailAlloc_2183_; 
v_reuseFailAlloc_2183_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2183_, 0, v_a_2177_);
v___x_2182_ = v_reuseFailAlloc_2183_;
goto v_reusejp_2181_;
}
v_reusejp_2181_:
{
return v___x_2182_;
}
}
}
}
else
{
lean_object* v___x_2185_; lean_object* v___x_2186_; 
lean_dec_ref(v_result_2148_);
lean_dec_ref(v_source_2147_);
lean_dec(v_u_2146_);
v___x_2185_ = lean_box(0);
v___x_2186_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2186_, 0, v___x_2185_);
return v___x_2186_;
}
}
else
{
lean_object* v_expr_2187_; lean_object* v_exprType_2188_; lean_object* v_exprInit_2189_; lean_object* v_exprResult_2190_; lean_object* v_proof_2191_; lean_object* v___x_2192_; lean_object* v___x_2193_; lean_object* v___x_2194_; lean_object* v___x_2195_; lean_object* v___x_2196_; lean_object* v___x_2197_; lean_object* v___x_2198_; lean_object* v_proof_2199_; 
v_expr_2187_ = lean_ctor_get(v_result_2148_, 0);
lean_inc_ref(v_expr_2187_);
v_exprType_2188_ = lean_ctor_get(v_result_2148_, 1);
lean_inc_ref_n(v_exprType_2188_, 3);
v_exprInit_2189_ = lean_ctor_get(v_result_2148_, 2);
lean_inc_ref(v_exprInit_2189_);
v_exprResult_2190_ = lean_ctor_get(v_result_2148_, 3);
lean_inc_ref_n(v_exprResult_2190_, 2);
v_proof_2191_ = lean_ctor_get(v_result_2148_, 4);
lean_inc_ref(v_proof_2191_);
lean_dec_ref(v_result_2148_);
v___x_2192_ = ((lean_object*)(l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux___redArg___lam__0___closed__5));
v___x_2193_ = lean_box(0);
v___x_2194_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2194_, 0, v_u_2146_);
lean_ctor_set(v___x_2194_, 1, v___x_2193_);
lean_inc_ref(v___x_2194_);
v___x_2195_ = l_Lean_mkConst(v___x_2192_, v___x_2194_);
lean_inc_ref(v___x_2195_);
v___x_2196_ = l_Lean_mkApp3(v___x_2195_, v_exprType_2188_, v_exprInit_2189_, v_expr_2187_);
v___x_2197_ = l_Lean_Meta_mkExpectedPropHint(v_proof_2191_, v___x_2196_);
lean_inc_ref(v_source_2147_);
v___x_2198_ = l_Lean_mkApp3(v___x_2195_, v_exprType_2188_, v_source_2147_, v_exprResult_2190_);
v_proof_2199_ = l_Lean_Meta_mkExpectedPropHint(v___x_2197_, v___x_2198_);
if (v_keepUnused_2149_ == 0)
{
lean_object* v___x_2200_; 
lean_inc_ref(v_exprResult_2190_);
v___x_2200_ = l_Lean_Meta_zetaUnused(v_exprResult_2190_, v_a_2150_, v_a_2151_, v_a_2152_, v_a_2153_);
if (lean_ptr_tag(v___x_2200_) == 0)
{
lean_object* v_a_2201_; lean_object* v___x_2203_; uint8_t v_isShared_2204_; uint8_t v_isSharedCheck_2220_; 
v_a_2201_ = lean_ctor_get(v___x_2200_, 0);
v_isSharedCheck_2220_ = !lean_is_exclusive(v___x_2200_);
if (v_isSharedCheck_2220_ == 0)
{
v___x_2203_ = v___x_2200_;
v_isShared_2204_ = v_isSharedCheck_2220_;
goto v_resetjp_2202_;
}
else
{
lean_inc(v_a_2201_);
lean_dec(v___x_2200_);
v___x_2203_ = lean_box(0);
v_isShared_2204_ = v_isSharedCheck_2220_;
goto v_resetjp_2202_;
}
v_resetjp_2202_:
{
uint8_t v___x_2205_; 
v___x_2205_ = lean_expr_eqv(v_a_2201_, v_exprResult_2190_);
if (v___x_2205_ == 0)
{
lean_object* v___x_2206_; lean_object* v___x_2207_; lean_object* v___x_2208_; lean_object* v___x_2209_; lean_object* v___x_2210_; lean_object* v___x_2211_; lean_object* v___x_2212_; lean_object* v___x_2214_; 
v___x_2206_ = ((lean_object*)(l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_SimpHaveResult_toResult___closed__1));
lean_inc_ref(v___x_2194_);
v___x_2207_ = l_Lean_mkConst(v___x_2206_, v___x_2194_);
v___x_2208_ = ((lean_object*)(l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux___redArg___lam__0___closed__2));
v___x_2209_ = l_Lean_mkConst(v___x_2208_, v___x_2194_);
lean_inc_n(v_a_2201_, 2);
lean_inc_ref(v_exprType_2188_);
v___x_2210_ = l_Lean_mkAppB(v___x_2209_, v_exprType_2188_, v_a_2201_);
v___x_2211_ = l_Lean_mkApp6(v___x_2207_, v_exprType_2188_, v_source_2147_, v_exprResult_2190_, v_a_2201_, v_proof_2199_, v___x_2210_);
v___x_2212_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2212_, 0, v_a_2201_);
lean_ctor_set(v___x_2212_, 1, v___x_2211_);
if (v_isShared_2204_ == 0)
{
lean_ctor_set(v___x_2203_, 0, v___x_2212_);
v___x_2214_ = v___x_2203_;
goto v_reusejp_2213_;
}
else
{
lean_object* v_reuseFailAlloc_2215_; 
v_reuseFailAlloc_2215_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2215_, 0, v___x_2212_);
v___x_2214_ = v_reuseFailAlloc_2215_;
goto v_reusejp_2213_;
}
v_reusejp_2213_:
{
return v___x_2214_;
}
}
else
{
lean_object* v___x_2216_; lean_object* v___x_2218_; 
lean_dec(v_a_2201_);
lean_dec_ref_known(v___x_2194_, 2);
lean_dec_ref(v_exprType_2188_);
lean_dec_ref(v_source_2147_);
v___x_2216_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2216_, 0, v_exprResult_2190_);
lean_ctor_set(v___x_2216_, 1, v_proof_2199_);
if (v_isShared_2204_ == 0)
{
lean_ctor_set(v___x_2203_, 0, v___x_2216_);
v___x_2218_ = v___x_2203_;
goto v_reusejp_2217_;
}
else
{
lean_object* v_reuseFailAlloc_2219_; 
v_reuseFailAlloc_2219_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2219_, 0, v___x_2216_);
v___x_2218_ = v_reuseFailAlloc_2219_;
goto v_reusejp_2217_;
}
v_reusejp_2217_:
{
return v___x_2218_;
}
}
}
}
else
{
lean_object* v_a_2221_; lean_object* v___x_2223_; uint8_t v_isShared_2224_; uint8_t v_isSharedCheck_2228_; 
lean_dec_ref(v_proof_2199_);
lean_dec_ref_known(v___x_2194_, 2);
lean_dec_ref(v_exprResult_2190_);
lean_dec_ref(v_exprType_2188_);
lean_dec_ref(v_source_2147_);
v_a_2221_ = lean_ctor_get(v___x_2200_, 0);
v_isSharedCheck_2228_ = !lean_is_exclusive(v___x_2200_);
if (v_isSharedCheck_2228_ == 0)
{
v___x_2223_ = v___x_2200_;
v_isShared_2224_ = v_isSharedCheck_2228_;
goto v_resetjp_2222_;
}
else
{
lean_inc(v_a_2221_);
lean_dec(v___x_2200_);
v___x_2223_ = lean_box(0);
v_isShared_2224_ = v_isSharedCheck_2228_;
goto v_resetjp_2222_;
}
v_resetjp_2222_:
{
lean_object* v___x_2226_; 
if (v_isShared_2224_ == 0)
{
v___x_2226_ = v___x_2223_;
goto v_reusejp_2225_;
}
else
{
lean_object* v_reuseFailAlloc_2227_; 
v_reuseFailAlloc_2227_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2227_, 0, v_a_2221_);
v___x_2226_ = v_reuseFailAlloc_2227_;
goto v_reusejp_2225_;
}
v_reusejp_2225_:
{
return v___x_2226_;
}
}
}
}
else
{
lean_object* v___x_2229_; lean_object* v___x_2230_; 
lean_dec_ref_known(v___x_2194_, 2);
lean_dec_ref(v_exprType_2188_);
lean_dec_ref(v_source_2147_);
v___x_2229_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2229_, 0, v_exprResult_2190_);
lean_ctor_set(v___x_2229_, 1, v_proof_2199_);
v___x_2230_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2230_, 0, v___x_2229_);
return v___x_2230_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_SimpHaveResult_toResult___boxed(lean_object* v_u_2231_, lean_object* v_source_2232_, lean_object* v_result_2233_, lean_object* v_keepUnused_2234_, lean_object* v_a_2235_, lean_object* v_a_2236_, lean_object* v_a_2237_, lean_object* v_a_2238_, lean_object* v_a_2239_){
_start:
{
uint8_t v_keepUnused_boxed_2240_; lean_object* v_res_2241_; 
v_keepUnused_boxed_2240_ = lean_unbox(v_keepUnused_2234_);
v_res_2241_ = l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_SimpHaveResult_toResult(v_u_2231_, v_source_2232_, v_result_2233_, v_keepUnused_boxed_2240_, v_a_2235_, v_a_2236_, v_a_2237_, v_a_2238_);
lean_dec(v_a_2238_);
lean_dec_ref(v_a_2237_);
lean_dec(v_a_2236_);
lean_dec_ref(v_a_2235_);
return v_res_2241_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_simpHaveTelescope___redArg___lam__0(lean_object* v_level_2242_, lean_object* v_e_2243_, lean_object* v_inst_2244_, uint8_t v_zetaUnusedMode_2245_, uint8_t v___x_2246_, uint8_t v___x_2247_, lean_object* v_r_2248_){
_start:
{
uint8_t v___y_2250_; 
switch(v_zetaUnusedMode_2245_)
{
case 0:
{
v___y_2250_ = v___x_2246_;
goto v___jp_2249_;
}
case 1:
{
v___y_2250_ = v___x_2246_;
goto v___jp_2249_;
}
default: 
{
v___y_2250_ = v___x_2247_;
goto v___jp_2249_;
}
}
v___jp_2249_:
{
lean_object* v___x_2251_; lean_object* v___x_2252_; lean_object* v___x_2253_; 
v___x_2251_ = lean_box(v___y_2250_);
v___x_2252_ = lean_alloc_closure((void*)(l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_SimpHaveResult_toResult___boxed), 9, 4);
lean_closure_set(v___x_2252_, 0, v_level_2242_);
lean_closure_set(v___x_2252_, 1, v_e_2243_);
lean_closure_set(v___x_2252_, 2, v_r_2248_);
lean_closure_set(v___x_2252_, 3, v___x_2251_);
v___x_2253_ = lean_apply_2(v_inst_2244_, lean_box(0), v___x_2252_);
return v___x_2253_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_simpHaveTelescope___redArg___lam__0___boxed(lean_object* v_level_2254_, lean_object* v_e_2255_, lean_object* v_inst_2256_, lean_object* v_zetaUnusedMode_2257_, lean_object* v___x_2258_, lean_object* v___x_2259_, lean_object* v_r_2260_){
_start:
{
uint8_t v_zetaUnusedMode_boxed_2261_; uint8_t v___x_289__boxed_2262_; uint8_t v___x_290__boxed_2263_; lean_object* v_res_2264_; 
v_zetaUnusedMode_boxed_2261_ = lean_unbox(v_zetaUnusedMode_2257_);
v___x_289__boxed_2262_ = lean_unbox(v___x_2258_);
v___x_290__boxed_2263_ = lean_unbox(v___x_2259_);
v_res_2264_ = l_Lean_Meta_simpHaveTelescope___redArg___lam__0(v_level_2254_, v_e_2255_, v_inst_2256_, v_zetaUnusedMode_boxed_2261_, v___x_289__boxed_2262_, v___x_290__boxed_2263_, v_r_2260_);
return v_res_2264_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_simpHaveTelescope___redArg___lam__1(lean_object* v___x_2265_, lean_object* v_inst_2266_, lean_object* v_inst_2267_, lean_object* v_inst_2268_, lean_object* v_inst_2269_, lean_object* v_info_2270_, lean_object* v_e_2271_, lean_object* v___x_2272_, lean_object* v_toBind_2273_, lean_object* v___f_2274_, lean_object* v_____x_2275_){
_start:
{
lean_object* v_fst_2276_; lean_object* v_snd_2277_; lean_object* v___x_2278_; lean_object* v___x_2279_; lean_object* v___x_2280_; 
v_fst_2276_ = lean_ctor_get(v_____x_2275_, 0);
lean_inc(v_fst_2276_);
v_snd_2277_ = lean_ctor_get(v_____x_2275_, 1);
lean_inc(v_snd_2277_);
lean_dec_ref(v_____x_2275_);
v___x_2278_ = lean_mk_empty_array_with_capacity(v___x_2265_);
v___x_2279_ = l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux___redArg(v_inst_2266_, v_inst_2267_, v_inst_2268_, v_inst_2269_, v_info_2270_, v_fst_2276_, v_snd_2277_, v_e_2271_, v___x_2272_, v___x_2278_);
v___x_2280_ = lean_apply_4(v_toBind_2273_, lean_box(0), lean_box(0), v___x_2279_, v___f_2274_);
return v___x_2280_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_simpHaveTelescope___redArg___lam__1___boxed(lean_object* v___x_2281_, lean_object* v_inst_2282_, lean_object* v_inst_2283_, lean_object* v_inst_2284_, lean_object* v_inst_2285_, lean_object* v_info_2286_, lean_object* v_e_2287_, lean_object* v___x_2288_, lean_object* v_toBind_2289_, lean_object* v___f_2290_, lean_object* v_____x_2291_){
_start:
{
lean_object* v_res_2292_; 
v_res_2292_ = l_Lean_Meta_simpHaveTelescope___redArg___lam__1(v___x_2281_, v_inst_2282_, v_inst_2283_, v_inst_2284_, v_inst_2285_, v_info_2286_, v_e_2287_, v___x_2288_, v_toBind_2289_, v___f_2290_, v_____x_2291_);
lean_dec(v___x_2281_);
return v_res_2292_;
}
}
static lean_object* _init_l_Lean_Meta_simpHaveTelescope___redArg___lam__2___closed__2(void){
_start:
{
lean_object* v___x_2295_; lean_object* v___x_2296_; lean_object* v___x_2297_; lean_object* v___x_2298_; lean_object* v___x_2299_; lean_object* v___x_2300_; 
v___x_2295_ = ((lean_object*)(l_Lean_Meta_simpHaveTelescope___redArg___lam__2___closed__1));
v___x_2296_ = lean_unsigned_to_nat(2u);
v___x_2297_ = lean_unsigned_to_nat(456u);
v___x_2298_ = ((lean_object*)(l_Lean_Meta_simpHaveTelescope___redArg___lam__2___closed__0));
v___x_2299_ = ((lean_object*)(l___private_Lean_Meta_HaveTelescope_0__Lean_Meta_simpHaveTelescopeAux___redArg___lam__7___closed__3));
v___x_2300_ = l_mkPanicMessageWithDecl(v___x_2299_, v___x_2298_, v___x_2297_, v___x_2296_, v___x_2295_);
return v___x_2300_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_simpHaveTelescope___redArg___lam__2(lean_object* v_e_2301_, lean_object* v_inst_2302_, uint8_t v_zetaUnusedMode_2303_, lean_object* v_inst_2304_, lean_object* v_inst_2305_, lean_object* v_inst_2306_, lean_object* v_toBind_2307_, lean_object* v___x_2308_, lean_object* v_info_2309_){
_start:
{
lean_object* v_haveInfo_2310_; lean_object* v_level_2311_; lean_object* v___x_2312_; lean_object* v___x_2313_; uint8_t v___x_2314_; 
v_haveInfo_2310_ = lean_ctor_get(v_info_2309_, 0);
v_level_2311_ = lean_ctor_get(v_info_2309_, 5);
v___x_2312_ = lean_array_get_size(v_haveInfo_2310_);
v___x_2313_ = lean_unsigned_to_nat(0u);
v___x_2314_ = lean_nat_dec_eq(v___x_2312_, v___x_2313_);
if (v___x_2314_ == 0)
{
uint8_t v___x_2315_; lean_object* v___x_2316_; lean_object* v___x_2317_; lean_object* v___x_2318_; lean_object* v___f_2319_; lean_object* v___f_2320_; uint8_t v___y_2322_; 
v___x_2315_ = 1;
v___x_2316_ = lean_box(v_zetaUnusedMode_2303_);
v___x_2317_ = lean_box(v___x_2315_);
v___x_2318_ = lean_box(v___x_2314_);
lean_inc_n(v_inst_2302_, 2);
lean_inc_ref(v_e_2301_);
lean_inc(v_level_2311_);
v___f_2319_ = lean_alloc_closure((void*)(l_Lean_Meta_simpHaveTelescope___redArg___lam__0___boxed), 7, 6);
lean_closure_set(v___f_2319_, 0, v_level_2311_);
lean_closure_set(v___f_2319_, 1, v_e_2301_);
lean_closure_set(v___f_2319_, 2, v_inst_2302_);
lean_closure_set(v___f_2319_, 3, v___x_2316_);
lean_closure_set(v___f_2319_, 4, v___x_2317_);
lean_closure_set(v___f_2319_, 5, v___x_2318_);
lean_inc(v_toBind_2307_);
lean_inc_ref(v_info_2309_);
v___f_2320_ = lean_alloc_closure((void*)(l_Lean_Meta_simpHaveTelescope___redArg___lam__1___boxed), 11, 10);
lean_closure_set(v___f_2320_, 0, v___x_2312_);
lean_closure_set(v___f_2320_, 1, v_inst_2304_);
lean_closure_set(v___f_2320_, 2, v_inst_2302_);
lean_closure_set(v___f_2320_, 3, v_inst_2305_);
lean_closure_set(v___f_2320_, 4, v_inst_2306_);
lean_closure_set(v___f_2320_, 5, v_info_2309_);
lean_closure_set(v___f_2320_, 6, v_e_2301_);
lean_closure_set(v___f_2320_, 7, v___x_2313_);
lean_closure_set(v___f_2320_, 8, v_toBind_2307_);
lean_closure_set(v___f_2320_, 9, v___f_2319_);
switch(v_zetaUnusedMode_2303_)
{
case 0:
{
v___y_2322_ = v___x_2315_;
goto v___jp_2321_;
}
case 2:
{
v___y_2322_ = v___x_2315_;
goto v___jp_2321_;
}
default: 
{
v___y_2322_ = v___x_2314_;
goto v___jp_2321_;
}
}
v___jp_2321_:
{
lean_object* v___x_2323_; lean_object* v___x_2324_; lean_object* v___x_2325_; lean_object* v___x_2326_; 
v___x_2323_ = lean_box(v___y_2322_);
v___x_2324_ = lean_alloc_closure((void*)(l_Lean_Meta_HaveTelescopeInfo_computeFixedUsed___boxed), 7, 2);
lean_closure_set(v___x_2324_, 0, v_info_2309_);
lean_closure_set(v___x_2324_, 1, v___x_2323_);
v___x_2325_ = lean_apply_2(v_inst_2302_, lean_box(0), v___x_2324_);
v___x_2326_ = lean_apply_4(v_toBind_2307_, lean_box(0), lean_box(0), v___x_2325_, v___f_2320_);
return v___x_2326_;
}
}
else
{
lean_object* v___x_2327_; lean_object* v___x_2328_; 
lean_dec_ref(v_info_2309_);
lean_dec(v_toBind_2307_);
lean_dec_ref(v_inst_2306_);
lean_dec_ref(v_inst_2305_);
lean_dec_ref(v_inst_2304_);
lean_dec(v_inst_2302_);
lean_dec_ref(v_e_2301_);
v___x_2327_ = lean_obj_once(&l_Lean_Meta_simpHaveTelescope___redArg___lam__2___closed__2, &l_Lean_Meta_simpHaveTelescope___redArg___lam__2___closed__2_once, _init_l_Lean_Meta_simpHaveTelescope___redArg___lam__2___closed__2);
v___x_2328_ = l_panic___redArg(v___x_2308_, v___x_2327_);
return v___x_2328_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_simpHaveTelescope___redArg___lam__2___boxed(lean_object* v_e_2329_, lean_object* v_inst_2330_, lean_object* v_zetaUnusedMode_2331_, lean_object* v_inst_2332_, lean_object* v_inst_2333_, lean_object* v_inst_2334_, lean_object* v_toBind_2335_, lean_object* v___x_2336_, lean_object* v_info_2337_){
_start:
{
uint8_t v_zetaUnusedMode_boxed_2338_; lean_object* v_res_2339_; 
v_zetaUnusedMode_boxed_2338_ = lean_unbox(v_zetaUnusedMode_2331_);
v_res_2339_ = l_Lean_Meta_simpHaveTelescope___redArg___lam__2(v_e_2329_, v_inst_2330_, v_zetaUnusedMode_boxed_2338_, v_inst_2332_, v_inst_2333_, v_inst_2334_, v_toBind_2335_, v___x_2336_, v_info_2337_);
lean_dec(v___x_2336_);
return v_res_2339_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_simpHaveTelescope___redArg(lean_object* v_inst_2340_, lean_object* v_inst_2341_, lean_object* v_inst_2342_, lean_object* v_inst_2343_, lean_object* v_e_2344_, uint8_t v_zetaUnusedMode_2345_){
_start:
{
lean_object* v_toBind_2346_; lean_object* v___x_2347_; lean_object* v___x_2348_; lean_object* v___x_2349_; lean_object* v___x_2350_; lean_object* v___x_2351_; lean_object* v___f_2352_; lean_object* v___x_2353_; 
v_toBind_2346_ = lean_ctor_get(v_inst_2340_, 1);
lean_inc_n(v_toBind_2346_, 2);
v___x_2347_ = lean_box(0);
lean_inc_ref(v_e_2344_);
v___x_2348_ = lean_alloc_closure((void*)(l_Lean_Meta_getHaveTelescopeInfo___boxed), 6, 1);
lean_closure_set(v___x_2348_, 0, v_e_2344_);
lean_inc(v_inst_2341_);
v___x_2349_ = lean_apply_2(v_inst_2341_, lean_box(0), v___x_2348_);
lean_inc_ref(v_inst_2340_);
v___x_2350_ = l_instInhabitedOfMonad___redArg(v_inst_2340_, v___x_2347_);
v___x_2351_ = lean_box(v_zetaUnusedMode_2345_);
v___f_2352_ = lean_alloc_closure((void*)(l_Lean_Meta_simpHaveTelescope___redArg___lam__2___boxed), 9, 8);
lean_closure_set(v___f_2352_, 0, v_e_2344_);
lean_closure_set(v___f_2352_, 1, v_inst_2341_);
lean_closure_set(v___f_2352_, 2, v___x_2351_);
lean_closure_set(v___f_2352_, 3, v_inst_2340_);
lean_closure_set(v___f_2352_, 4, v_inst_2342_);
lean_closure_set(v___f_2352_, 5, v_inst_2343_);
lean_closure_set(v___f_2352_, 6, v_toBind_2346_);
lean_closure_set(v___f_2352_, 7, v___x_2350_);
v___x_2353_ = lean_apply_4(v_toBind_2346_, lean_box(0), lean_box(0), v___x_2349_, v___f_2352_);
return v___x_2353_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_simpHaveTelescope___redArg___boxed(lean_object* v_inst_2354_, lean_object* v_inst_2355_, lean_object* v_inst_2356_, lean_object* v_inst_2357_, lean_object* v_e_2358_, lean_object* v_zetaUnusedMode_2359_){
_start:
{
uint8_t v_zetaUnusedMode_boxed_2360_; lean_object* v_res_2361_; 
v_zetaUnusedMode_boxed_2360_ = lean_unbox(v_zetaUnusedMode_2359_);
v_res_2361_ = l_Lean_Meta_simpHaveTelescope___redArg(v_inst_2354_, v_inst_2355_, v_inst_2356_, v_inst_2357_, v_e_2358_, v_zetaUnusedMode_boxed_2360_);
return v_res_2361_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_simpHaveTelescope(lean_object* v_m_2362_, lean_object* v_inst_2363_, lean_object* v_inst_2364_, lean_object* v_inst_2365_, lean_object* v_inst_2366_, lean_object* v_e_2367_, uint8_t v_zetaUnusedMode_2368_){
_start:
{
lean_object* v___x_2369_; 
v___x_2369_ = l_Lean_Meta_simpHaveTelescope___redArg(v_inst_2363_, v_inst_2364_, v_inst_2365_, v_inst_2366_, v_e_2367_, v_zetaUnusedMode_2368_);
return v___x_2369_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_simpHaveTelescope___boxed(lean_object* v_m_2370_, lean_object* v_inst_2371_, lean_object* v_inst_2372_, lean_object* v_inst_2373_, lean_object* v_inst_2374_, lean_object* v_e_2375_, lean_object* v_zetaUnusedMode_2376_){
_start:
{
uint8_t v_zetaUnusedMode_boxed_2377_; lean_object* v_res_2378_; 
v_zetaUnusedMode_boxed_2377_ = lean_unbox(v_zetaUnusedMode_2376_);
v_res_2378_ = l_Lean_Meta_simpHaveTelescope(v_m_2370_, v_inst_2371_, v_inst_2372_, v_inst_2373_, v_inst_2374_, v_e_2375_, v_zetaUnusedMode_boxed_2377_);
return v_res_2378_;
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
